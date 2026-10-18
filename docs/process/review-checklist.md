# Review checklist

Before a commit to `main`:

- `make verify` exits 0: toolchain pins, full build, standards script,
  assumption audit.
- Each new or changed `.v` file's header credits the work it follows
  or adapts, names its system and dependencies, and matches its ledger
  row.
- Each new judgment has an `Example`.
- Each new headline theorem is in `audit/Assumptions.v`.
- No `Admitted` without the `TODO: stuck` marker and a backlog line.
- The map cells the change fills have their states updated.
- An adapted file's source has passed the license gate.
