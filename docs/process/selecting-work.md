# Selecting work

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
NumFuzz) or a design decision the owner has not made. Record the block
as a dated line in [backlog.md](backlog.md) and take the next item.

**Work too large for one batch is not blocked.** Write its split into
GOAL.md's "Current batch" and land the first part; later cycles land
the others, in order, each leaving `make verify` green. A cell is
blocked only for the two reasons above: a missing dependency, or an
owner decision not yet made (owner decision of 2026-10-21).

**Choosing a technique.** Each system chooses its own technique
([`../vision.md`](../vision.md), "Discovery over uniformity"). When a
batch uses a technique the collection has not used, or drops one that
earlier systems used, its plan says so. If the comparison is worth
recording, the batch also adds a line to the map's "Experiments"
section.

The dependent ladder (map section 6) may start before sections 2 to 5
finish, when the repository's owner asks for it. The ladder is the
collection's goal; the other sections are practice for it, not
prerequisites.
