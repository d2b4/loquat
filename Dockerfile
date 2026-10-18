# Clean-machine reference build. Not the primary development path: use
# `make setup` locally. `docker build .` proves the repository builds
# from nothing but the pinned sources.
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        build-essential bubblewrap ca-certificates curl git libgmp-dev \
        m4 make opam patch pkg-config rsync unzip \
    && rm -rf /var/lib/apt/lists/*

RUN useradd --create-home loquat
USER loquat
ENV OPAMROOT=/home/loquat/.opam \
    LOQUAT_DISABLE_OPAM_SANDBOXING=1

COPY --chown=loquat:loquat . /home/loquat/loquat
WORKDIR /home/loquat/loquat

RUN make setup
RUN make verify

CMD ["make", "verify"]
