# Process

Loquat grows by adding systems and proving their properties, following
the [system map](../system-map.md). This directory says how work is
chosen, written, reviewed and recorded, and what each step leaves
behind.

| Step | Document | Leaves behind |
| --- | --- | --- |
| Choose the next gap in the map | [selecting-work.md](selecting-work.md) | A plan in `GOAL.md` under "Current batch" |
| Write a system or a proof | [writing-workflow.md](writing-workflow.md) | `.v` files, headers, ledger rows, audit lines |
| Review before merge | [review-checklist.md](review-checklist.md) | A green `make verify` and a commit |

Neither the standards nor this directory is a work queue: open work is
the map's `absent` cells and the dated lines in
[backlog.md](backlog.md).
