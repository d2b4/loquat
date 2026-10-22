# Source ledger: Certificates

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## LibCert

The certificates of the system map's columns: a `Decider` for Dec.
Written here, for the owner's request of 2026-10-22
(`docs/process/backlog.md`). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibCert/Decider.v` | written | The Stdlib's `reflect` (`Bool`), for a boolean decision procedure |

## Certificates

One certificate for each `present` cell of the columns `LibCert`
covers, built from the cell's own theorems. Written here. No code is
adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `Certificates/DecNonDependent.v` | written | The `check_correct` theorem of each system of map sections 1 to 5 |
