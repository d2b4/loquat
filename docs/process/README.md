# Process

Loquat grows by adding systems and proving their properties, following
the [system map](../system-map.md). Work happens in batches: a batch is
one plan, the files that carry it out, and one commit to `main`. This
directory says how a batch is chosen, written, checked and recorded,
and what each step leaves behind.

| Step | Document | Leaves behind |
| --- | --- | --- |
| Choose the next gap in the map | [selecting-work.md](selecting-work.md) | A plan in `GOAL.md` under "Current batch" |
| Write a system or a proof | [writing-workflow.md](writing-workflow.md) | `.v` files, headers, ledger rows, audit lines |
| Review one part of the collection, when due | [reviewing.md](reviewing.md) | Entries in the map's "Coherence defects" and a `Review:` commit |
| Check before committing | [review-checklist.md](review-checklist.md) | A passing `make verify` and a commit |
| Record the batch | [`GOAL.md`](../../GOAL.md), step 3 | Updated map cells, "Current batch" cleared, and one commit whose message carries the plan |

Open work is the map's `absent` cells and the dated lines in
[backlog.md](backlog.md), which holds only blocked work, open
questions and pending checks. A plan of more than a few parts has its
own file under [`../plans/`](../plans/), or in its experiment's file
under [`../experiments/`](../experiments/); the file is deleted in the
batch that lands its last part, and `git log` keeps it for the file
headers that cite its parts. Decisions made under the
reversible-decision rule, and the owner's decisions and requests that
stand as rules, are dated entries in [decisions.md](decisions.md),
newest first. The standards and this directory say how to do work,
not which work to do. Traps met in proofs and tools are dated lines in
[pitfalls.md](pitfalls.md).
