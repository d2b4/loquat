# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
  - Readback at the circle, C4's `NbeRbS1.v`, in a new
    `NbeRbS1.v` (route from an owner-approved consult relayed on
    2026-11-11, unverified; decisions.md, 2026-11-11). C5 reads a
    composition's tube at each clause `C` of `nf (cshift (ccanon a))`
    by `vshift (face_mgu C)`, where C4 read it at `dup (face_mgu e)`,
    which `s1per`'s clause at `dscons x sigma` matched by conversion.
    Keep C4's `rbs1` and `s1per` unchanged and close the gap with the
    fuel order `vle` and the tube's regularity (`creg`), which
    `s1_rel` carries: no readback invariance under pointwise-equal
    stages, no `vrel_shift`, no `eval_vrel`. Also: C4 uses
    `faces_iff`, C5 has only `faces_equiv`; bridge by
    `entails_complete` (Decision.v). Lemmas, in order:
    1. `ccanon_sat_iff a a' : (forall sigma, sat sigma a <-> sat sigma
       a') -> ccanon a = ccanon a'` (`entails_complete` both ways, then
       `faces_equiv`).
    2. `clause_tail_sat a C : In C (nf (cshift (ccanon a))) ->
       clause_ok C = true -> sat (fun n => face_mgu C (S n)) a`
       (`face_mgu_sat`, `sat_conj_iff`, `sat_nf`, `sat_csubst` at
       `dshift`, then `entails_sound` on `entails [ccanon a] a`, stated
       unconditionally as its own lemma: `ccanon_entails`' second half
       does not use its decide premise). Most of the work; over Conj go
       through `sat_csubst`, as `sat_cshift` is only C1a's.
    3. `rbs1`, `rbs1_nf`, `tube_le`: C4's text.
    4. `rsys_rbs1` over C5's `rsys`, skipping clauses not `clause_ok`:
       from `forall C, In C Cs -> clause_ok C = true -> exists T,
       rbs1 (X C) T /\ rbs1 (X' C) T`, some `S`, `m0` such that for
       `m >= m0` and any `rho`, `delta`, `f` with `vle (X C m) (f C)`
       at every ok clause, `rsys Cs (fun C => readback m TS1 rho delta
       (f C)) = Some S`, and the same for `X'` (induction on `Cs`,
       `destruct (clause_ok C) eqn:_` before `cbn [rsys]`).
    5. `vle_shift_seq d m t tau tau' : creg d -> seq tau' tau ->
       vle (d m) t -> vle (vshift tau' (d m)) (vshift tau t)` (at `s`:
       `rle_trans` of `creg_rle d m _ _ R (dcomp_seq ...)` and
       `V (dcomp s tau)`).
    6. `s1per_rb c c' : s1per c c' -> creg c -> creg c' -> exists t,
       rbs1 c t /\ rbs1 c' t`: step 4 at `X C := comp_shift (dscons
       (face_mgu C 0) (fun n => face_mgu C (S n))) (chtube c)`, `f C :=
       vshift (face_mgu C) t'`; the induction hypothesis at `sigma :=
       fun n => face_mgu C (S n)`, `x := face_mgu C 0`, by step 2; the
       `vle` premise by step 5 at `d := chtube c`. On the second side
       rewrite `ccanon a'` to `ccanon a` by step 1 first (it occurs in
       the clause list and in the `com`). Use `cbn [readback]` and
       spell `f` as readback leaves it (pitfalls.md, 2026-10-31); the
       hypotheses change from `cmono` to `creg` (`tube_le` and
       `cmono_tube_base` take `proj1`).
    7. `crb_s1`, `crbty_s1`: C4's text, passing `Rc`, `Rc'` whole.
    Estimate: C4's 137 lines and about 40. If a caller of `s1per_rb`
    has only `cmono`, fall back to a circle-only `vrel v v' ->
    readback n TS1 rho delta v = readback n TS1 rho' delta' v'`
    (induction on `n`) with regular `v` in `rbs1`; if several (n5)
    users need `s1per`'s tube at a stage not a `dscons`, derive it once
    (`s1per_shift_seq`, from `s1per_move_l`, `s1per_move_r`,
    `creg_rle`); if step 1 fails, carry `ccanon a = ccanon a'` as a
    premise through `s1per_hcom_inv2`. The commit landing it says
    whether the route held and its length.
- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line.
  C4's `GluingReifyS1.v` breaks under clauses here, whatever (n4)'s
  route: `rsys_nfsys` needs a `clause_ok C = false` case giving
  `nfs_absurd` (check `NormalForms.v`'s `clause_absurd` against
  `clause_not_ok`'s `entails [conj C] cbot`); `decide_face_shift` uses
  the dup-specific `csubst_up_shift`, to restate as `decide []
  (csubst (face_mgu C) (cshift a)) = true` for consistent `C` from
  (n4)'s step 2 (check for a Conj analogue of C4's
  `InstanceLaws.sat_entails_nil`); `nf_fhcom`'s entailments by
  `ccanon_entails`, whose premise `gs1_hcom` supplies (it quantifies
  over every `sigma`); and the `dup (face_mgu e)` sites of
  `GluingComBool.v` and `GluingKanEl.v`, restated alike.
