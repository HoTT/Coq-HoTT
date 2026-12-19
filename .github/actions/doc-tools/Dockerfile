ARG ROCQ_TAG=latest
FROM rocq/rocq-prover:${ROCQ_TAG}

# The Rocq image already provides Python 3 and GNU time. Keep its user,
# opam switch and entrypoint for docker-coq-action.
ARG TOOL
ARG APT_WEEK
RUN sudo apt-get update \
 && sudo apt-get install -y --no-install-recommends "$TOOL" \
 && sudo rm -rf /var/lib/apt/lists/*
