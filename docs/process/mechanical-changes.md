# Mechanical changes across many files

A change is mechanical when it applies one rewrite to many files: a
rename, a fold, a conversion to a convention, a clause added to or
removed from every header. Such a change can take a day of batches and
leave what Rocq checks as it was. This file points to the rules about
such changes that are stated elsewhere, and states the guard rails.

## Stated elsewhere

These are stated where they apply; this is a list of pointers.

- **No conversion for uniformity.** An existing file is converted to a
  convention when a batch touches it for another reason, unless the
  owner decides a conversion on a stated cost
  (`../standards/systems-and-layers.md`, "One mechanism per file").
- **No sweep for derivable references.** A batch that edits a file
  removes that file's derivable cross-references and hand-kept counts;
  no batch is spent on a sweep (`../standards/file-layout.md`, "A file
  states facts about itself").
- **No batch runs only to rename** the files of a frozen pair
  (`../standards/systems-and-layers.md`, "No copies").
- **No fold that merges one file of an identical pair into another
  file of a pair** within each system: it lowers the count of pairs
  and removes no copy (`../plans/cubical-reuse.md`, part (p6), item 1).
- **A fix for a duplicate greps every sibling** and fixes every
  instance in the same batch ([reviewing.md](reviewing.md), "Fixing a
  finding").
- **An experiment has a budget** of at most six batches, and stops
  when it runs out ([selecting-work.md](selecting-work.md), rule 1).

## Guard rails

These rules are the owner's (2026-11-20). They answer two cases. In
another repository on 2026-11-19, a rule about source text took 49
batches and 14.7 hours, over 1,388 blocks, and changed nothing that
Rocq checks; its rule changed twice, each time after hundreds of files
had been edited, and its last 156 files took 31 batches. In Loquat, 31 `Reuse (p6)` fold batches from
2026-11-17 to 2026-11-19 (17 of them folding a single pair) merged
files within each system, until the owner stopped them because they
lowered a count without removing a copy.

A change comes under these rules when one rule or rewrite would edit
more than about 20 files, callers included.

1. **Say what it changes before the first edit.** The plan states
   whether the change alters what Rocq checks (the closed statements
   `About` prints for audited names, the assumption audit, a count
   that a script checks) or only source text. The test is whether a
   theorem's statement, hypotheses or axioms change: a change whose
   only effect on `About` is argument order or implicit status counts
   as source text. A change to source text
   only applies to new files and files a batch touches anyway, with no
   sweep, unless the owner asks for the sweep knowing its size. The
   plan also names the measure the change is meant to move: copies
   removed, not pairs merged.
2. **Count before starting.** A dry run over every file gives how many
   files the rule fits as stated and how many fall under each
   exception. The plan records the counts and the command that
   produced them. When the request came from the owner without a
   count, the session records the count as a question and takes other
   work until the owner answers.
3. **Commit the script first.** The rewrite is a script under
   `scripts/`, committed before the first batch that uses it, so that
   a later session reruns it and does not rewrite by hand. The batch
   that finishes the change deletes the script; git history keeps it.
   The files the script cannot handle are listed in the plan and done
   together, not one per batch.
4. **Try the narrow reading first.** When a rule can be met in two
   ways that change different numbers of declarations, land a trial of
   at most 20 files in the narrower way, record the question, and take
   other work. Do not make an unchanged `About`, or any other
   condition nobody asked for, a requirement of the change.
5. **Use few, large batches for the scripted part.** A batch is as
   many files as one `make verify` covers. Small batches multiply the
   fixed cost of planning, verifying and committing.
6. **Count the change once toward reviews.** However many commits a
   mechanical change takes, it counts as one commit toward the
   interval of [reviewing.md](reviewing.md), "When a review is due".
