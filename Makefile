CARGO ?= cargo
AXILOOM ?= axiloom
RUST_TEST ?= rust-test
RUST_TEST_REMOTE ?=
PROOF_TREE_REMOTE ?= $(RUST_TEST_REMOTE)
RUST_TEST_REV ?=
PROOF_TREE_REV ?=
APPROVED_RUST_TEST_SHA256 ?= fac3b1540b4358ec53bf70e05c3ce2c7fdc482a16c185afe51ac7963dcd4d6d7
RUST_TEST_WORKER_SHA ?=
RUST_TEST_TIMEOUT ?= 300
PROOF_TREE_TIMEOUT ?= 900

.PHONY: spec-sync spec-sync-dry-run rust-lint rust-test rust-prop rust-security rust-proof rust-verify verify-proof-tree

define require_remote
	@if [ -z "$(strip $(1))" ]; then \
		echo "ERROR: set RUST_TEST_REMOTE or PROOF_TREE_REMOTE to your bound build host alias" >&2; \
		exit 2; \
	fi
endef

spec-sync:
	$(AXILOOM) spec sync --commit

spec-sync-dry-run:
	$(AXILOOM) spec sync --dry-run

rust-lint:
	$(call require_remote,$(RUST_TEST_REMOTE))
	$(RUST_TEST) --project . --remote "$(RUST_TEST_REMOTE)" --worker-sha256 "$(APPROVED_RUST_TEST_SHA256)" --timeout "$(RUST_TEST_TIMEOUT)" lint

rust-test:
	$(call require_remote,$(RUST_TEST_REMOTE))
	$(RUST_TEST) --project . --remote "$(RUST_TEST_REMOTE)" --worker-sha256 "$(APPROVED_RUST_TEST_SHA256)" --timeout "$(RUST_TEST_TIMEOUT)" test

rust-prop:
	$(call require_remote,$(RUST_TEST_REMOTE))
	$(RUST_TEST) --project . --remote "$(RUST_TEST_REMOTE)" --worker-sha256 "$(APPROVED_RUST_TEST_SHA256)" --timeout "$(RUST_TEST_TIMEOUT)" prop

rust-security:
	$(call require_remote,$(RUST_TEST_REMOTE))
	$(RUST_TEST) --project . --remote "$(RUST_TEST_REMOTE)" --worker-sha256 "$(APPROVED_RUST_TEST_SHA256)" --timeout "$(RUST_TEST_TIMEOUT)" security

rust-proof:
	$(call require_remote,$(RUST_TEST_REMOTE))
	$(RUST_TEST) --project . --remote "$(RUST_TEST_REMOTE)" --worker-sha256 "$(APPROVED_RUST_TEST_SHA256)" --timeout "$(RUST_TEST_TIMEOUT)" proof

rust-verify: rust-lint rust-test rust-security rust-prop rust-proof

verify-proof-tree:
	$(call require_remote,$(PROOF_TREE_REMOTE))
	@test -n "$(strip $(PROOF_TREE_REV))" || { echo "ERROR: set PROOF_TREE_REV=<source-commit-oid>" >&2; exit 2; }
	$(RUST_TEST) --project . --remote "$(PROOF_TREE_REMOTE)" --rev "$(PROOF_TREE_REV)" --worker-sha256 "$(APPROVED_RUST_TEST_SHA256)" --timeout "$(PROOF_TREE_TIMEOUT)" proof-tree --strict-fspec --strict-shell-seam --compare-attestation lean/proof-attestation.json
