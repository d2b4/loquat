# Selecting work

Each cycle takes the first item of "The order" that can be started
(`GOAL.md`, step 1). This file holds the rules of selection. The work
that the slots are queued with is working state, so it lives in
[backlog.md](backlog.md) under "Slot queues": an owner decision on the
order of work then changes a backlog line and no rule.

## The order

1. **A batch in progress.** If `GOAL.md`'s "Current batch" names one,
   finish it.
2. **A review, when one is due** ([reviewing.md](reviewing.md), "When
   a review is due").
3. **A coherence defect** listed in the system map's "Coherence
   defects" section. Reviews and their fixes come before the slots
   (owner, 2026-11-16 and 2026-11-20), and the small findings of one
   review share one fix batch ([reviewing.md](reviewing.md), "Fixing a
   finding").
4. **The refactoring slot, when it is due** (below).
5. **The features slot, when it is due** (below).
6. **Work the owner has placed first**, listed under "Owner's first"
   in the backlog's slot queues.
7. **An experiment that informs a coming decision**, listed in the
   map's "Experiments" section with the decision it informs. Run it
   before the work that depends on the decision, so the choice rests on
   evidence.
8. **A property that a started system's other work depends on.**
   Normalization needs the stability lemmas it uses, and a checker
   needs a tested specification, so these come first. Properties that
   do not depend on each other may come in any order.
9. **The next property of the first unfinished row**, in map order.
   Finishing a row before starting another keeps every system usable as
   a reference.
10. **The first row of the next section**, when every started row is
    finished or blocked.

When nothing can be started, record the reason as a dated line in the
backlog and stop (`GOAL.md`, stopping clause (a)).

Cite an item by its name, not its number, so that a later insertion
breaks no reference. Map order is not rank: the dependent ladder (map
section 6) is the collection's goal, the other sections are practice
for it and not prerequisites, and the owner may start or advance a
later section ahead of an earlier one.

## The slots

A slot interleaves a kind of work with the rest, one batch in three.
Work that fills no cell of the map would otherwise never be the first
item that can be started: the D-ladder's deduplication waited from
2026-10-19 to 2026-11-13 for that reason. A batch is one commit on
`main`, and a slot counts batches by the first word of their subjects.
A commit whose subject begins "Decision:" records an owner's message
and is not a batch; a slot does not count it (owner, 2026-11-20).

- **The refactoring slot** (owner, 2026-11-13) is due when neither of
  the last two batches on `main` is a refactoring batch (subject
  beginning "Reuse") and its queue has an item that can be started. It
  takes the queue's first such item. The subject begins "Reuse (p6):"
  for an item of part (p6) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), "Reuse
  (restated):" for a restated feature, and "Reuse (unslotted):" for
  the queue's last entry: when no cell needs refactoring, the slot
  takes the first item that can be started of the backlog's list "Work
  that fills no cell", such as a tool defect or a pending check, which
  would otherwise wait until nothing else can start (owner,
  2026-11-20).
- **The features slot** is due when neither of the last two batches on
  `main` is a features batch (subject beginning "Feature") and its
  queue has an item that can be started. It takes the queue's first
  such item, and its subject begins "Feature (D5):" for a feature over
  D5.

When both are due, the refactoring slot goes first, by the order above.
A slot whose queue has nothing that can be started is not due.

**A restated feature** (owner, 2026-11-16) is a feature restated in
two or more systems with no library file: a row of the map's "Features and their
libraries" whose library cell is "—" and whose "Restated in" cell
gives no reason. It is a gap. Its batch moves the feature's shared
part into a library, or records in the map's row why the feature stays
restated. Only statements that hold unchanged in two systems move
([`../standards/systems-and-layers.md`](../standards/systems-and-layers.md),
"Extract at the second user").

## Blocked, and too large

A cell is blocked only for two reasons: it needs a dependency not yet
added (Flocq for NumFuzz), or it needs a decision that rule 4 below
reserves to the owner and that the owner has not made (owner,
2026-10-21). Record the block as a dated line in the backlog and take
the next item.

**Work too large for one batch is not blocked.** Write its split into
`GOAL.md`'s "Current batch" and land the first part; later cycles land
the others, in order, each leaving `make verify` green. A split of
more than a few parts is kept in its own file under
[`../plans/`](../plans/), or in its experiment's file, with one
backlog line pointing to it. A plan holds only its open parts: the
batch that lands a part deletes its bullet, the commit message records
it, and the batch that lands the last part deletes the file (owner,
2026-10-23 and 2026-11-05).
`scripts/check_standards.py` fails on a plan line that says a part
landed. A plan that carried its history would be re-read by every
session that takes a part.

## Choosing a technique

Each system chooses its own technique ([`../vision.md`](../vision.md),
"Discovery over uniformity"). When a batch uses a technique the
collection has not used, or drops one that earlier systems used, its
plan says so. If the comparison is worth recording, the batch also
adds a line to the map's "Experiments" section. The batch that closes
an experiment deletes its line there, since its note under
`../experiments/` holds the result (owner, 2026-11-20).

## Evidence first, and decide what can be undone

These six rules keep a session moving without the owner and keep the
owner's decisions for what cannot be undone. Other documents cite them
by number.

1. **Prefer the smallest experiment that could change the plan.**
   Before a long effort, ask what result would make you do it
   differently. If an open question could, test it first on the
   smallest system that shows it, in its own directory, as the map's
   "Experiments" section describes. An experiment's plan states:
   - the question;
   - which decision each outcome would select;
   - what the small system leaves out, which the result therefore does
     not show;
   - a budget of at most six batches (owner, 2026-10-23).

   If the budget runs out, stop and record the experiment as
   inconclusive, with what was learned. Do not extend it silently.
2. **Defer long work that no decision waits on.** Work whose outcome
   is already predictable and that no open decision waits on comes
   after experiments and after work on the path to the target.
   Restating a proof that works on one rung onto the next is an
   example. It is not blocked; it is later.
3. **Decide reversible questions yourself.** A question is reversible
   when changing course later costs only work inside Loquat and leaves
   every landed headline theorem true as stated. Typical examples:
   proof technique, binder or domain representation, the order and
   split of parts, and which option of a design question to try. For
   such a question:
   - choose, using the evidence at hand and any owner preference that
     a rule, a plan or the backlog records;
   - prefer the option that is cheaper to undo when the evidence is
     even;
   - record an entry in [decisions.md](decisions.md), in the form its
     "Where a decision is written" gives;
   - then proceed.

   A split of a part already in a plan file is no such entry: the
   plan's new sub-bullets and the commit message record it (owner,
   2026-11-05). A change
   of route or technique still gets an entry. Reversal gets dearer as
   work builds on a choice, so the entry says when it stops being
   cheap, for example "once C3's Dec builds on it".
4. **Ask only for what cannot be undone or is not Loquat's to
   decide.** These stay with the owner:
   - the vision and the target system;
   - the four commitments: closed theorems, the audit, licensing and
     the build;
   - a new external dependency or source;
   - removing or weakening a present cell or headline theorem;
   - anything outside the repository.

   A choice whose reversal would reopen present cells across several
   systems is also the owner's. Run an experiment first if one would
   inform it. When asking, record an entry in
   [decisions.md](decisions.md) with the options and a recommendation,
   leave one line under the backlog's "Questions for the owner"
   pointing to it, and take the next unblocked item meanwhile.

   Instead of asking, a session may settle one of these questions with
   a procedure accepted under Danblick's
   [Accepting a procedure that replaces asking Dan](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/review/accepting-a-procedure.md).
   That page lists what always stays with the owner, which includes
   the vision, the target system, the four commitments and anything
   outside the repository (owner, 2026-12-26).
5. **Report what you decided.** The session's final message lists
   every decision made under rule 3 since the last report, so the
   owner sees each one within a day.
6. **Prune the backlog as part of finishing a batch.** A batch removes
   the backlog lines whose work it landed or whose question it
   answered, and moves anything there that is not open work to where
   [README.md](README.md), "Where things go", puts it. Before the STOP
   line, the final message lists the backlog lines the batch removed,
   next to its rule-3 decisions; if it removed none, it writes
   "Backlog lines removed: none."
