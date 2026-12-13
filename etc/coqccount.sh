#!/usr/bin/env bash

# Diagnose bottlenecks in parallel builds by reporting Rocq compiler concurrency.
#
# To use this wrapper, run for example:
#   make -j8 ROCQ=etc/coqccount.sh theories/HoTT.vo
# Alternatively, export ROCQ=etc/coqccount.sh before running make, and unset
# ROCQ when done.
#
# For each compiled .v file, "-> N FILE" reports the number of compilation
# workers shortly after launch, and "<- N FILE" reports the count at exit,
# including the job that just finished. The counts are snapshots, not exact:
# short-lived or nearly simultaneous starts may not show up in the first
# count. The count includes other Rocq compilation workers visible to this
# process, not just those from this build. Version queries and other
# non-compilation calls are passed through without reporting.
#
# In a busy -j8 build, expect many counts near 8. If the count stays low and
# then rises, compare the files that finished just before that transition
# with those that started after it to identify possible dependency bottlenecks.
#
# The reports go to standard error. Use "make ... > build.log 2>&1" to
# save both streams, or "make ... 2>&1 | command" to filter them.
#
# Requires pgrep and ps to identify rocqworker processes with --kind=compile,
# excluding Rocq workers for checking or interactive sessions.

ARGS=("$@")
CURFILE=
for arg in "$@"; do
    case "$arg" in
        --version|--print-version|-v|--help|-help|-h|-where|-config|-list-tags)
            exec rocq "$@" ;;
    esac
    [[ "$arg" == *.v ]] && CURFILE="$arg"
done

FIRST=0
while [[ "${ARGS[FIRST]-}" == -debug-shim ]]; do
    ((FIRST+=1))
done
case "${ARGS[FIRST]-}" in
    compile|c) ;;
    -*|*.v)
        [[ -n "$CURFILE" ]] || exec rocq "$@"
        ARGS=("${ARGS[@]:0:FIRST}" compile "${ARGS[@]:FIRST}")
        ;;
    *) exec rocq "$@" ;;
esac

# Do not count or annotate non-file calls.
[[ -n "$CURFILE" ]] || exec rocq "${ARGS[@]}"

# Select real workers first, then exclude check/repl workers by their arguments.
# Checking the process name also handles executable paths containing spaces.
count_compilers() {
    local pids
    pids=$(pgrep -x rocqworker) || true
    if [[ -z "$pids" ]]; then
        printf '0\n'
        return
    fi
    ps -ww -p "${pids//$'\n'/,}" -o command= 2>/dev/null |
        grep -Ec -- '(^|[[:space:]])--kind=compile([[:space:]]|$)' || true
}
rocq "${ARGS[@]}" &
PID=$!
sleep 0.001
CNT=$(count_compilers)
echo "-> $CNT $CURFILE" >&2

wait "$PID"
RET=$?
CNT=$(( $(count_compilers) + 1 ))
echo "<- $CNT $CURFILE" >&2
exit "$RET"
