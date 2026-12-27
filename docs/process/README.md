# Process

Loquat grows by adding systems and proving their properties, following
the [system map](../system-map.md). Work happens in batches: a batch is
one plan, the files that carry it out, and one commit to `main`. This
directory says how a batch is chosen, written, checked and recorded.

| Step | Document | Leaves behind |
| --- | --- | --- |
| Choose the next batch | [selecting-work.md](selecting-work.md) | A plan in `GOAL.md` under "Current batch" |
| Write a system or a proof | [writing-workflow.md](writing-workflow.md) | `.v` files, headers, ledger rows, audit lines |
| Review one part of the collection, when due | [reviewing.md](reviewing.md) | Entries in the map's "Coherence defects" and a `Review:` commit |
| Check before committing | [review-checklist.md](review-checklist.md) | A passing `make verify` and a commit |
| Record the batch | [`GOAL.md`](../../GOAL.md), step 3 | Updated map cells, "Current batch" cleared, and one commit whose message carries the plan |

The standards and this directory say how to do work, not which work to
do; the map and the backlog's queues say which.

## Where things go

Each kind of record has one home. A session starts from the
repository and sees nothing of the session before it, so what the next
one needs is written here and not only in a final message.

| Record | Home | Leaves when |
| --- | --- | --- |
| What landed | The commit message, which carries the batch's plan | Never; `git log` is the history |
| A cell's state, and what an `absent` cell waits on | [`../system-map.md`](../system-map.md) | The cell changes |
| Slot queues, blocked work, open questions, pending checks, defects in the repository's scripts | [backlog.md](backlog.md) | The work lands or the question is answered |
| A split of more than a few parts | A file under [`../plans/`](../plans/), or its experiment's file under [`../experiments/`](../experiments/), with one backlog line pointing to it | Each part's bullet when the part lands; the file with its last part |
| An open decision, with its options and reasons | [decisions.md](decisions.md) | The work it concerns lands, or a rule or plan states it |
| A rule | The standard or process file where it applies, once, with its reason | Its condition passes, or a check makes it redundant (below) |
| A trap met in a proof or a tool | [pitfalls.md](pitfalls.md), under its tool | The tool problem no longer occurs |

Nothing in a standing document says what landed, and no document keeps
a count or a list that a command can print. History kept in a document
is read again by every session and goes stale; `git log` is free until
someone asks.

## An owner's message

These four rules are the owner's (2026-11-20). The owner's decisions
and requests arrive in the session, relayed by another session. A
message that is not written into the repository is lost when the
session ends, and the next session cannot know it came.

1. **Record it before anything else,** even mid-batch: write it where
   [decisions.md](decisions.md), "Where a decision is written", puts
   it, then commit and push those files alone, with a subject beginning
   "Decision:". Name the files to `git commit`, which then commits them
   and nothing else, whatever the batch has staged or changed:

   ```bash
   git commit -m 'Decision: <subject>' -- <files>
   ```

   A file that also holds unlanded edits of the batch cannot go alone:
   write the message as an entry in `decisions.md` instead, and move it
   to its rule when the batch lands. A "Decision:" commit is not a
   batch, so the slots and the review interval do not count it
   ([selecting-work.md](selecting-work.md), "The slots";
   [reviewing.md](reviewing.md), "When a review is due"). If the push
   is rejected and the tree is dirty, run `git stash push
   --include-untracked`, `git pull --rebase origin main`, push, then
   `git stash pop`; if any step conflicts, stop and keep the local
   state. Then go on with the batch.
2. **Say what the owner approved, in the owner's words where the relay
   gives them.** Attribute nothing else to the owner. A relay's own
   proposal, estimate or reading is labelled as the relay's.
3. **If the message conflicts with the batch in progress,** do what it
   says about that batch. If it does not say, stop the conflicting
   work, drop it or checkpoint it by the goal's partial-batch exit,
   and record the question in the backlog.
4. **Where you must read the decision one way or another,** choose
   under rule 3 of [selecting-work.md](selecting-work.md), and record
   the reading as yours.

## How the guidelines change

The guidelines are `AGENTS.md`, `GOAL.md`, this directory and
`../standards/`. They change in four ways, and only these (owner,
2026-11-20).

- **The owner decides.** The session that receives the decision writes
  it into the rule it changes, as above.
- **A session decides a reversible question about process** under rule
  3, records the entry, and reports it in its final message.
- **A finding repeats.** When a review records a kind of defect that
  an earlier review also recorded (the same check would have caught
  both), it says so in the defect's entry, and the batch that fixes
  that entry also stops the third. In order of preference it adds:
  1. a check in `scripts/`, with a fixture, when a script can tell;
  2. one line in [review-checklist.md](review-checklist.md), when only
     judgment can tell;
  3. a sentence in the standard the defect breaks, with its reason,
     when the rule itself was missing or unclear.

  One occurrence is fixed and no more: a rule written for a single
  case is usually a rule about that case. The commit message names
  both findings' commits.
- **A rule is pruned.** The batch that makes a rule's condition true
  deletes the rule's clause, as it deletes a plan's bullet: "until
  C5's Norm" goes when C5's Norm is present. The batch that adds a
  check deletes the prose the check replaces, keeping one line that
  names the check. A session that finds one rule stated in two files
  keeps the statement in the file where the rule applies and makes the
  other a pointer.

**The form of a rule.** State the rule, then why, in the file where a
session will be when it applies. A rule the owner decided ends with
"(owner, date)", so that a session can tell a decision from a habit;
give no other date. The decision's text is the archive's entry of that
date, or the message of the commit that recorded it. Write a rule as
what to do; put an example only where the rule is easy to read too
widely.

**What a session does not change by itself:** the four commitments,
the list of what stays with the owner (rule 4), and the substance of a
rule the owner decided, which its "(owner, date)" marks. A session may
reword or merge such a rule, keeping the tag; removing or weakening it
is a question for the owner, or for a procedure accepted as rule 4
describes.
