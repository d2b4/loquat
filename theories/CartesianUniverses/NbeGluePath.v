(** Reflection and gluing in C4's completeness model at path types
    (C4's Norm, part (n3d7b3c4c2c), docs/plans/c4-norm.md): with the
    endpoints of NbePathEnds.v, reflection at path types follows from
    NbeReflectPath.v's [crefl_path_ends], and gluing from gluing at the
    line, which at a stage that sends the dimension to an end is the
    endpoint, shifted, and at one that sends it to a variable reads the
    neutral applied to it.

    Source: Written here, following C3's NbeGluePath.v
    (CartesianCircle), whose [crefl_path] and [cglue_path] it
    restates. Departure: C3's statements at a type take every closure
    equal to it; C4's are at a derivation of [teq_] at a path type,
    from the statements at its premises.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePathEnds, CartesianUniverses.NbeReflectPath,
    CartesianUniverses.Fuel,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeRbPi, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbePerExt NbePerSym NbeShiftLaws NbeRbPi.
From Loquat.CartesianUniverses Require Export NbePathEnds NbeReflectPath.

Section Path.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * Reflection at path types *)

(** Reflection at a path type, from reflection at its line under every
    stage and dimension and gluing at its line at the ends. *)
Lemma crefl_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA : stage -> dim -> crel)
  (RA0 RA1 : crel) R : cereg rho -> cereg rho' ->
  teq_ l U A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
  teq_ l U A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
  RA0 (ceval a0 rho delta) (ceval a0' rho' delta') ->
  RA1 (ceval a1 rho delta) (ceval a1' rho' delta') ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  (forall sigma r, crefl_at l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r)) ->
  cglue_at l U A rho (dscons d0 delta) RA0 -> cglue_at l U A rho (dscons d1 delta) RA1 ->
  crefl_at l U (TPath A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA0 DA1 E0 E1 HR FA G0 G1 c c' Rc Rc' H.
  assert (Hc : cpath_at l U A a0 a1 rho delta c).
  { intros sigma; destruct (H sigma) as [(e & _ & N & _) | (R2 & D2 & P2)]; [left; exists e; exact N |].
    right; exists (comp_shift sigma c), (comp_shift sigma c'), R2;
      split; [exact D2 | split; [exact P2 | apply rcof_shift_id, Rc]]. }
  assert (Hc' : cpath_at l U A a0 a1 rho delta c').
  { intros sigma; destruct (H sigma) as [(e & _ & _ & N) | (R2 & D2 & P2)]; [left; exists e; exact N |].
    pose proof (cereg_mono _ (cereg_shift sigma _ Gr)) as M.
    destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 M M) as (_ & Sy & _).
    right; exists (comp_shift sigma c'), (comp_shift sigma c), R2;
      split; [exact D2 | split; [exact (Sy _ _ P2) | apply rcof_shift_id, Rc']]. }
  exact (crefl_path_ends l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr' DA0 DA1 HR FA
           c c' Rc Rc' H
           (cend l U U_creg U_per U_ext false A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA0 E0 G0 Rc Hc)
           (cend l U U_creg U_per U_ext false A a0 a1 rho delta A' a0' a1' rho' delta' _ c' Gr Gr' DA0 E0 G0 Rc' Hc')
           (cend l U U_creg U_per U_ext true A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA1 E1 G1 Rc Hc)
           (cend l U U_creg U_per U_ext true A a0 a1 rho delta A' a0' a1' rho' delta' _ c' Gr Gr' DA1 E1 G1 Rc' Hc')).
Qed.

(** * Gluing at path types *)

(** Gluing at a path type, from gluing at its line under every stage
    and dimension and at its ends. *)
Lemma cglue_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA : stage -> dim -> crel)
  (RA0 RA1 : crel) R : cereg rho -> cereg rho' ->
  teq_ l U A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
  teq_ l U A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
  RA0 (ceval a0 rho delta) (ceval a0' rho' delta') ->
  RA1 (ceval a1 rho delta) (ceval a1' rho' delta') ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  (forall sigma r, cglue_at l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r)) ->
  cglue_at l U A rho (dscons d0 delta) RA0 -> cglue_at l U A rho (dscons d1 delta) RA1 ->
  cglue_at l U (TPath A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA0 DA1 E0 E1 HR GA G0 G1 c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Ld & Ed0 & _ & Ed1 & _).
  assert (Hc : cpath_at l U A a0 a1 rho delta c).
  { intros sigma; destruct (H sigma) as (x & R2 & D2 & P2 & [Ag | (e & N & _)]);
      [right; exists x, (comp_shift sigma d), R2; split; [exact D2 | split; [exact P2 | exact Ag]]
      | left; exists e; exact N]. }
  pose proof (cend l U U_creg U_per U_ext false A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA0 E0 G0 Rc Hc) as Ec0.
  pose proof (cend l U U_creg U_per U_ext true A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA1 E1 G1 Rc Hc) as Ec1.
  pose proof (cereg_mono _ Gr) as M; pose proof (cereg_mono _ Gr') as M'.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA0 M M') as (_ & Sy0 & Tr0).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA1 M M') as (_ & Sy1 & Tr1).
  apply HR; split; [exact Rc | split; [exact Rd | split; [| exact (conj Ec0 (conj Ed0 (conj Ec1 Ed1)))]]].
  intros sigma r.
  apply GA; [apply creg_papp, creg_shift, Rc | apply Ld |].
  intros tau.
  destruct (dsubst tau r) as [| | j] eqn:Er.
  1, 2: refine ((fun P => match P with ex_intro _ R' (conj D' P') =>
           ex_intro _ (comp_shift tau (cpapp (comp_shift sigma c) r))
             (ex_intro _ R' (conj D' (conj P' (or_introl _)))) end) _);
    [apply rcof_shift_id, creg_papp, creg_shift, Rc |].
  1: exact (line_end_rel l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ Gr Rc Rd (fun s => eq_refl) Er
              (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M' DA0) (Tr0 _ _ _ Ec0 (Sy0 _ _ Ed0))).
  1: exact (line_end_rel l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ Gr Rc Rd (fun s => eq_refl) Er
              (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M' DA1) (Tr1 _ _ _ Ec1 (Sy1 _ _ Ed1))).
  (* At a stage that sends the dimension to a variable, the line of the
     computation related at [τ ∘ σ], read at the identity stage. *)
  destruct (H (dcomp tau sigma)) as (x & R2 & D2 & P2 & Ag).
  destruct (teq_path_rel l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & ? & ? & DA2 & _ & _ & HP).
  pose proof (cereg_shift (dcomp tau sigma) _ Gr) as Gs1.
  pose proof (cereg_shift tau _ (cereg_shift sigma _ Gr)) as Gs2.
  pose proof (cereg_shift dvar _ Gs1) as Gs3.
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 dvar (dvar j)) Gs3 Gs3) as (Mv & X).
  assert (Ee0 : ceenv (cenv_shift (dcomp tau sigma) rho) (cenv_shift tau (cenv_shift sigma rho)))
    by (apply ceenv_sym, ceenv_shift_comp, Gr).
  assert (Ee : ceenv (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho))
                 (cenv_shift tau (cenv_shift sigma rho)))
    by (intros k; exact (comp_eq_trans _ _ _ (ceenv_shift_dvar _ Gs1 k) (Ee0 k))).
  assert (Es : seq (dscons (dvar j) (dcomp dvar (dcomp (dcomp tau sigma) delta)))
                 (dcomp tau (dscons r (dcomp sigma delta))))
    by (apply (seq_trans _ (dscons (dvar j) (dcomp (dcomp tau sigma) delta)));
        [apply dscons_seq, dcomp_id_l | apply seq_line, Er]).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ P2) as (Rx & _).
  exists (cpapp x (dvar j)), (RA2 dvar (dvar j)); split; [apply Mv; assumption |].
  split.
  { assert (Ed : comp_eq (cpapp (comp_shift dvar (comp_shift (dcomp tau sigma) d)) (dvar j))
                   (comp_shift tau (cpapp (comp_shift sigma d) r))).
    { pose proof (comp_eq_shift_papp tau (comp_shift sigma d) r) as E2; rewrite Er in E2.
      exact (comp_eq_trans _ _ _ (comp_eq_papp _ _ _ (comp_eq_trans _ _ _
               (comp_eq_shift_dvar _ (creg_shift _ _ Rd)) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rd))))
               (comp_eq_sym _ _ E2)). }
    exact (X _ _ _ _ (proj1 (HP _ _ P2) dvar (dvar j)) (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rx)) Ed
             (creg_papp _ _ Rx) (creg_shift _ _ (creg_papp _ _ (creg_shift _ _ Rd)))). }
  destruct Ag as [Ag | (e & N & Nx)].
  - left.
    change (rcof (fun m => vpapp m (c m (dcomp tau sigma)) (dsubst tau r))
                 (fun m => vpapp m (x m dvar) (dvar j))).
    rewrite Er; apply rcof_papp; [intros m m' Hl; apply (proj1 Rc _ _ Hl)
                                 | intros m m' Hl; apply (proj1 Rx _ _ Hl) | exact Ag].
  - right; exists (papp e (dvar j)); split.
    + exact (cneu_line l U U_creg U_ext A a0 a1 _ _ _ _ (comp_shift sigma c) tau r j e
               Gs1 Gs2 (creg_shift _ _ Rc) Er Ee0 (seq_line _ _ _ _ _ Er) N).
    + exact (cneu_line l U U_creg U_ext A a0 a1 _ _ _ _ x dvar (dvar j) j e
               Gs1 Gs2 Rx eq_refl Ee0 (seq_line _ _ _ _ _ Er) Nx).
Qed.

End Path.
