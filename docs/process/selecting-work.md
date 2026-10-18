# Selecting work

Take the highest item that can be started:

1. **A coherence defect** listed at the end of the system map.
2. **An experiment that informs a coming decision**, listed in the map's
   "Experiments" section with the decision it informs. Run it before the
   work that depends on the decision, so the choice rests on evidence.
3. **A missing earlier property of a started system.** Normalization
   needs the stability lemmas it uses; a checker needs a tested
   specification. Properties that do not depend on each other may come
   in any order.
4. **The next property of the first unfinished row**, in map order.
   Finishing a row before starting another keeps every system usable as
   a reference.
5. **The first row of the next section**, when every started row is
   finished or blocked.

A cell is blocked when it needs a dependency not yet admitted (Flocq for
NumFuzz) or a decision the map marks open (D5's judgmental J). Record
the block as a dated line in [backlog.md](backlog.md) and move on.

**Choosing a technique.** Each system picks the technique that seems
best for it; nothing requires it to match the systems before it. When a
batch picks a technique the collection has not used, or drops one that
earlier systems used, it says so in its plan and adds a line to the
map's "Experiments" section if the comparison is worth recording.

The dependent ladder (map section 6) may be started before sections 2
to 5 finish, when the owner asks for it: it is the collection's goal,
and the other sections are practice for it, not prerequisites.
