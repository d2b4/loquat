# Selecting work

**Interleaved refactoring** (owner decision of 2026-11-13). Once part
(p3) of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) is
done, and while its part (p6) has an item that can be started: when
the last two batches on `main` are not (p6) batches (whose commit
messages begin "Reuse (p6):"), the next batch is (p6)'s first open
item, ahead of the list below, but after a review that is due (item
0). (p6)'s item 1, the D-ladder's file folds, was stopped by the owner
on 2026-11-19 ([decisions.md](decisions.md)), and its item 2 waits on
(p5), so (p6) has no item that can be started and the refactoring slot
takes restated features, as the next paragraph says. Remove this
paragraph when (p6) is done.

**Restated features** (owner recommendations of 2026-11-16, R6). A
feature restated in two or more systems with no library file (a row of
the map's "Features and their libraries" whose library cell is "—")
is a gap, taken in the refactoring slot: when the last two batches on
`main` are not refactoring batches (commit messages beginning
"Reuse"), the next batch, after a review that is due, is a refactoring
batch. While (p6) has an item that can be started, the slot takes it,
as the paragraph above says; otherwise, until its two batches are
done, it takes the experiment "Generic files on the D-ladder" (owner
decision of 2026-11-19, item 7, in [decisions.md](decisions.md); the
map's "Experiments" section), whose commit messages begin "Reuse
(experiment):"; otherwise it takes one such gap, in map order, and its
commit message begins "Reuse (restated):". The batch
moves the feature's shared part into a library, or records in the
map's row why the feature stays restated.
The second-user condition of
[`../standards/systems-and-layers.md`](../standards/systems-and-layers.md)
("Extract at the second user") applies: only statements that hold
unchanged in two systems move.

**Owner priorities and features for D5** (owner decision of
2026-11-16, in [decisions.md](decisions.md), with how it is read).
Items 4 and 6 of that decision, D5's consistency and canonicity in
the empty context and the experiment timing D5's deciders, come after
a review that is due, the refactoring slot and a coherence defect
(items 0 and 1 below), and ahead of the list's other items. Its items
5, 7, 8 and 9 (function extensionality as a D5 type, a global
signature, inductive families, two higher inductive types) take a
features slot, open once items 4 and 6 are done: when neither of the last two batches on `main` is a
features batch (commit messages beginning "Feature (D5):"), the next
batch, after a review that is due and the refactoring slot, is the
first of those items, in that order, that can be started. Once part
(i6) of item 8 ([`../plans/d5-families.md`](../plans/d5-families.md))
lands, the slot takes, before (i7), the lemma `LEM l -> Resize l` in
D5, then parts (l1) to (l4) of
[`../plans/d5-levels.md`](../plans/d5-levels.md) (owner decision of
2026-11-18, in [decisions.md](decisions.md)). Remove this
paragraph when item 9 lands.

Take the first item in this list that can be started:

0. **A review, when one is due** ([reviewing.md](reviewing.md)).
1. **A coherence defect** listed in the system map's "Coherence
   defects" section.
2. **An experiment that informs a coming decision**, listed in the map's
   "Experiments" section with the decision it informs. Run it before the
   work that depends on the decision, so the choice rests on evidence.
3. **A property that a started system's other work depends on.**
   Normalization needs the stability lemmas it uses, and a checker
   needs a tested specification, so these come first. Properties that
   do not depend on each other may come in any order.
4. **The next property of the first unfinished row**, in map order.
   Finishing a row before starting another keeps every system usable as
   a reference.
5. **The first row of the next section**, when every started row is
   finished or blocked.

A cell is blocked when it needs a dependency not yet added (Flocq for
NumFuzz) or a decision that rule 4 of "Evidence first, and decide what
can be undone" below reserves to the owner, and that the owner has not
made. Record the block
as a dated line in [backlog.md](backlog.md) and take the next item.

**Work too large for one batch is not blocked.** Write its split into
GOAL.md's "Current batch" and land the first part; later cycles land
the others, in order, each leaving `make verify` green. A split of
more than a few parts is kept in its own file under
[`../plans/`](../plans/), or in its experiment's file, with one
backlog line pointing to it, and the file is deleted in the batch that
lands its last part (owner decision of 2026-10-23). A plan holds only
its open parts: the batch that lands a part deletes its bullet, and the
commit message records it (owner request of 2026-11-05;
`scripts/check_standards.py` checks it). A cell is
blocked only for the two reasons above: a missing dependency, or an
owner decision, reserved to the owner by rule 4 below, not yet made (owner decision of 2026-10-21).

**Choosing a technique.** Each system chooses its own technique
([`../vision.md`](../vision.md), "Discovery over uniformity"). When a
batch uses a technique the collection has not used, or drops one that
earlier systems used, its plan says so. If the comparison is worth
recording, the batch also adds a line to the map's "Experiments"
section.

**Evidence first, and decide what can be undone.** (Owner decision of 2026-10-22.)

1. **Prefer the smallest experiment that could change the plan.** Before a long effort, ask what result would make you do it differently. If an open question could, test it first on the smallest system that shows it, in its own directory, as the map's "Experiments" section describes. An experiment's plan states:
   - the question;
   - which decision each outcome would select;
   - what the small system leaves out, which the result therefore does not show;
   - a budget of at most six batches (owner decision of 2026-10-23, raised from three).

   If the budget runs out, stop and record the experiment as inconclusive, with what was learned. Don't extend it silently.
2. **Defer long work that no decision waits on.** Work whose outcome is already predictable and that no open decision waits on comes after experiments and after work on the path to the target. Restating a proof that works on one rung onto the next is an example. It is not blocked; it is later.
3. **Decide reversible questions yourself.** A question is reversible when changing course later costs only work inside Loquat and leaves every landed headline theorem true as stated. Typical examples: proof technique, binder or domain representation, the order and split of parts, and which option of a design question to try. For such a question:
   - choose, using the evidence at hand and any owner preference recorded in [decisions.md](decisions.md) or the backlog;
   - prefer the option that is cheaper to undo when the evidence is even;
   - record a dated entry in [decisions.md](decisions.md): the options, the choice, why, what reversing it would cost, and "decided under the reversible-decision rule; the owner may overturn it". A split of a part already in a plan file under [`../plans/`](../plans/) is no such entry: it is recorded as the plan's new sub-bullets and in the commit message. A change of route or technique still gets an entry (owner request of 2026-11-05);
   - then proceed.

   Reversal gets dearer as work builds on a choice, so the entry also says when it stops being cheap, for example "once C3's Dec builds on it".
4. **Ask only for what can't be undone or isn't Loquat's to decide.** These stay with the owner:
   - the vision and the target system;
   - the four commitments: closed theorems, the audit, licensing and the build;
   - a new external dependency or source;
   - removing or weakening a present cell or headline theorem;
   - anything outside the repository.

   A choice whose reversal would reopen present cells across several systems is also the owner's. Run an experiment first if one would inform it. When asking, record a dated entry in [decisions.md](decisions.md) with the options and a recommendation, leave one line in [backlog.md](backlog.md) pointing to it until the owner decides, and take the next unblocked item meanwhile.
5. **Report what you decided.** The session's final message lists every decision made under rule 3 since the last report, so the owner sees each one within a day.
6. **Prune the backlog as part of finishing a batch.** The backlog holds only open work: blocked work, open questions and pending checks. A batch removes the lines whose work it landed or whose question it answered, and anything there that is not open work goes where it belongs: a decision to [decisions.md](decisions.md), a plan of more than a few parts to its own file under [`../plans/`](../plans/) (or its experiment's file), a pitfall to [pitfalls.md](pitfalls.md). Before the STOP line, the final message lists the backlog lines the batch removed, next to its rule-3 decisions; if it removed none, it writes "Backlog lines removed: none." (Owner decision of 2026-10-23.)

The dependent ladder (map section 6) may start before sections 2 to 5
finish, when the repository's owner asks for it. The ladder is the
collection's goal; the other sections are practice for it, not
prerequisites.
