FROM haskell:9.10.3-slim-bookworm@sha256:9e58e85759574c042d9b7d4b2b688c00a75a07216bc959f699546c3299dffd37

ARG DEBIAN_FRONTEND=noninteractive
ARG LLVM_KEY_SHA256=8b2a587ffd672c4687e7581dad4b2f6c1bb2ad6b480cd9771ba2ff48e0b8c75d
RUN apt-get update \
    && apt-get install --yes --no-install-recommends \
        ca-certificates \
        curl \
        gcc \
        git \
        gnupg \
        libc6-dev \
        libgmp-dev \
        make \
    && curl --fail --location --silent --show-error \
        https://apt.llvm.org/llvm-snapshot.gpg.key \
        --output /tmp/llvm-snapshot.gpg.key \
    && echo "${LLVM_KEY_SHA256}  /tmp/llvm-snapshot.gpg.key" | sha256sum --check --strict \
    && gpg --dearmor --output /usr/share/keyrings/apt.llvm.org.gpg /tmp/llvm-snapshot.gpg.key \
    && echo "deb [signed-by=/usr/share/keyrings/apt.llvm.org.gpg] https://apt.llvm.org/bookworm/ llvm-toolchain-bookworm-21 main" \
        > /etc/apt/sources.list.d/llvm.list \
    && apt-get update \
    && apt-get install --yes --no-install-recommends clang-21 libclang-rt-21-dev llvm-21 \
    && ln --symbolic /usr/bin/clang-21 /usr/local/bin/clang \
    && ln --symbolic /usr/bin/opt-21 /usr/local/bin/opt \
    && rm -rf /var/lib/apt/lists/* /tmp/llvm-snapshot.gpg.key

WORKDIR /workspace
