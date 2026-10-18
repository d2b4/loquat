# Experiments

An experiment compares two or more ways of doing the same thing: two
binder representations for one system, two normalization proofs, typed
against untyped conversion. Each experiment gets a note here, so that
what was learned outlasts the session that learned it. A technique
earns a recommendation in `docs/standards/` only from these notes.

## A note's contents

One file, `docs/experiments/<short-name>.md`, written when the
experiment's last variant lands:

1. **Question.** What was compared, and which decision it informs.
2. **Variants.** The directories under `theories/`, one per variant, and
   the properties each proves. The variants should prove the same
   properties, or the note says which differ.
3. **Measures.** For each variant: lines of specification, of lemmas
   about binders, and of the metatheory proper (`wc -l`, saying which
   files count as which); proof-script effort where it is known (batches
   or sessions taken, stuck points); and the readability of the typing
   rules, judged against the paper's presentation.
4. **What broke or surprised.** Lemmas one variant needed and the other
   did not; automation that failed; places the technique fought the
   system.
5. **Verdict.** Which variant to prefer for which kind of system, how
   confident the verdict is, and what evidence would change it.

## Index

None yet. The planned experiments are listed in the "Experiments"
section of the [system map](../system-map.md).
