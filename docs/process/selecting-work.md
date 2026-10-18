# Selecting work

Take the highest item that can be started:

1. **A coherence defect** listed at the end of the system map.
2. **A missing lower-layer property of a started system.** Layers are
   proved in order: no semantic result before the stability lemmas it
   uses, no checker before the specification is tested.
3. **The next property of the first unfinished row**, in map order.
   Finishing a row before starting another keeps every system usable as
   a reference.
4. **The first row of the next section**, when every started row is
   finished or blocked.

A cell is blocked when it needs a dependency not yet admitted (Flocq for
NumFuzz) or a decision the map marks open (D5's judgmental J). Record
the block as a dated line in [backlog.md](backlog.md) and move on.

The dependent ladder (map section 6) may be started before sections 2
to 5 finish, when the owner asks for it: it is the collection's goal,
and the other sections are practice for it, not prerequisites.
