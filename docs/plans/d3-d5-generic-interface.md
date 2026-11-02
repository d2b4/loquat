# Plan: part (r5) of D3's and D5's generic interface onto LibLogRel

Part (r5) of the work the review of D3 recorded (backlog, 2026-10-20;
the deduplication of the ladder, owner decision of 2026-10-19): D3's
and D5's `GenericConsequences.v` and `GenericDerived.v` reduced to what
`LibLogRel` lacks. Parts (r1) to (r4c) moved the classes that name no
term constructor, and (r5a) those of type formation and type
conversion at Π, Σ and identity types; `git log --grep='part (r'`
lists them. The library's lemmas that D3 and D5 restate (`SigIdGenericConsequences.v`,
`SigIdGenericDerived.v`) take the library's classes for Π, Σ and
identity types, which name one universe `U`, where D3 and D5 have a
hierarchy `U l` and codes. So the library's classes are split first,
each part leaving `make verify` green. Split decided 2026-11-02. Delete
this file in the batch that lands (r5e).

- (r5b) The library's `SigIdTypingProperties.TypingProperties` loses
  its fields that name the universe (`ty_prod`, `ty_nat`, `ty_empty`,
  `ty_sig`, `ty_Id`) to a class of their own, as (r4b) did for the base
  classes; D3 and D5 take the rest, keeping their fields at codes as
  `TypingLevelProperties`.
- (r5c) The same for `SigIdConvTermProperties` (`convtm_prod`,
  `convtm_sig`, `convtm_nat`, `convtm_empty`, `convtm_Id`).
- (r5d) `SigIdConvNeuProperties` and `SigIdRedTermProperties` taken by
  D3 and D5, whose classes keep the fields the library lacks
  (identity elimination, lifts of codes).
- (r5e) The sections of `SigIdGenericConsequences.v` and
  `SigIdGenericDerived.v` take only the classes their lemmas use, so
  that D3 and D5 instantiate them; D3's and D5's `GenericConsequences.v`
  and `GenericDerived.v` drop their restatements and re-export them.
