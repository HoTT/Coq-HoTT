#!/usr/bin/env bash
# Export PROFILE as a file:// binary cache, keeping only the store paths
# unavailable from cache.nixos.org. Include any extra store paths outside
# the profile closure (e.g. locked flake sources). DEST must not exist.
set -euo pipefail
export LC_ALL=C

profile=$1
dest=$2
shift 2
if [[ -e "$dest" || -L "$dest" ]]; then
  echo "::error::Nix cache destination already exists: $dest"
  exit 1
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

closure=$(nix path-info -r "$profile")
mapfile -t paths <<< "$closure"
# Query the whole closure in parallel. A missing path is null; a lookup
# error fails the script rather than uploading the entire store.
nix path-info --store https://cache.nixos.org --json --json-format 2 "${paths[@]}" > "$tmp/public.json"
if ! jq -e --argjson total "${#paths[@]}" '
  .info | length == $total and (map(select(. != null)) | length * 5 >= $total)
' "$tmp/public.json" > /dev/null; then
  echo "::error::cache.nixos.org did not answer for the full closure or serves less than 20% of it"
  exit 1
fi

# Nix needs all references present while exporting, so copy the closure
# first, then remove public narinfo files and any NARs no longer referenced.
nix copy --to "file://$dest?compression=zstd" "$profile" "$@"
cd "$dest"
jq -r '.info | to_entries[] | select(.value != null) | .key[:32]' "$tmp/public.json" |
  while read -r hash; do
    rm -f -- "$hash.narinfo"
  done
find . -maxdepth 1 -name '*.narinfo' -exec sed -n 's/^URL: //p' {} + |
  sort -u > "$tmp/kept"
find nar -type f | sort | comm -23 - "$tmp/kept" |
  while read -r nar; do
    rm -- "$nar"
  done

size=$(du -sm . | cut -f1)
echo "Nix dev shell cache: $size MiB"
if (( size > 600 )); then
  echo "::error::Nix dev shell cache exceeds 600 MiB; not saving it"
  exit 1
fi
