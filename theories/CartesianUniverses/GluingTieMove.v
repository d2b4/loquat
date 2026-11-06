(** What moving C4's relation of a term to a computation ([gtie], GluingTie.v)
    along the agreement of the gluing family ([glu_agree], GluingAgreeFamily.v)
    asks. A clause holding [gtie] reads a type that the relation at a closure
    must decide: [gty_rel] relates that type to the closure at every later stage
    and renaming. [gtie] then moves to a computation related to the first at
    every later stage and renaming; a derivation that holds its type at every
    renaming, as [teq_pi]'s and [teq_sigma]'s parts do, gives that relation from
    the relation at the identity ([cteq_fam], [cper_every_fam]). A Glue type's
    function moves so through the Σ type of its equivalence, whose first part
    [teq_sigma] holds at every renaming ([gequiv_fun_agree]). Part (n4d2b) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, by the decisions of 2026-11-05 in
    docs/process/decisions.md on how gluing supplies a type's reading and on
    what a Glue type's parts hold for it.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingTie,
    CartesianUniverses.GluingAgreeParts, CartesianUniverses.Equivalences,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSemComplete,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeSigmaRel,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.Renaming, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianUniverses Require Export GluingTie.
From Loquat.CartesianUniverses Require Import GluingAgreeParts Equivalences NbeCperStat NbeCtx NbeSemDsubst NbeSemComplete NbeNeApp NbeRbPi
  NbeRenLaws NbeSigmaRel NbeSubstWk Renaming.
Import ListNotations.

(** * A type related to a closure *)

(** [T], read in the environment of each later context, is equal to the closure
    at that stage and renaming. *)
Definition gty_rel (Gamma : list ty) (T : ty) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall tau xi Delta, ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta ->
    exists l, cteq l (ty_ren xi (ty_dsubst tau T)) (cenv_id Delta) dvar
      A (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta).

(** Two closures equal at every later stage and renaming. *)
Definition cteq_fam (l : nat) (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv) (delta' : stage) : Prop :=
  forall xi sigma, cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta').

(** Computations related at every later stage and renaming. *)
Definition cper_every (A : ty) (rho : cenv) (delta : stage) (c c' : comp) : Prop :=
  forall tau xi, cper A (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta)
    (cren xi (comp_shift tau c)) (cren xi (comp_shift tau c')).

(** A later stage and renaming of a later stage and renaming. *)
Lemma ceenv_ren_later xi tau xi0 tau0 rho : cereg rho ->
  ceenv (cenv_ren (fun n => xi (xi0 n)) (cenv_shift (dcomp tau tau0) rho))
    (cenv_ren xi (cenv_shift tau (cenv_ren xi0 (cenv_shift tau0 rho)))).
Proof.
  intros Gr k.
  refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (ceenv_ren_comp xi xi0 _ k)) _).
  exact (ceenv_ren _ _ _ (ceenv_ren_shift xi0 tau tau0 rho Gr) k).
Qed.

(** At a later stage and renaming. *)
Lemma gty_rel_later tau0 xi0 Gamma Delta0 T A rho delta : cereg rho -> ren_ok xi0 (dctx tau0 Gamma) Delta0 ->
  gty_rel Gamma T A rho delta ->
  gty_rel Delta0 (ty_ren xi0 (ty_dsubst tau0 T)) A (cenv_ren xi0 (cenv_shift tau0 rho)) (dcomp tau0 delta).
Proof.
  intros Gr H0 H tau xi Delta Hxi HD.
  pose proof (ren_ok_dsubst tau _ _ _ H0) as H1; rewrite dctx_comp in H1.
  destruct (H (dcomp tau tau0) (fun k => xi (xi0 k)) Delta (ren_ok_comp _ _ _ _ _ H1 Hxi) HD) as (l & C).
  exists l.
  rewrite ty_dsubst_ren, ty_ren_comp, ty_dsubst_comp.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE _ GE _ (ceenv_refl _) (seq_refl _) (ceenv_ren_later xi tau xi0 tau0 rho Gr)
    (dcomp_assoc _ _ _) C).
  - exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
  - exact (cereg_ren _ _ (cereg_shift _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)))).
Qed.

(** * Closures equal at every later stage and renaming *)

Lemma cteq_fam_later l A rho delta A' rho' delta' xi0 tau0 : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' ->
  cteq_fam l A (cenv_ren xi0 (cenv_shift tau0 rho)) (dcomp tau0 delta)
    A' (cenv_ren xi0 (cenv_shift tau0 rho')) (dcomp tau0 delta').
Proof.
  intros Gr Gr' F xi tau.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_ren_later xi tau xi0 tau0 rho Gr) (dcomp_assoc _ _ _)
    (ceenv_ren_later xi tau xi0 tau0 rho' Gr') (dcomp_assoc _ _ _) (F _ _)); apply cereg_ren, cereg_shift;
    first [apply cereg_ren, cereg_shift; assumption | assumption].
Qed.

Lemma cteq_fam_sym l A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' -> cteq_fam l A' rho' delta' A rho delta.
Proof.
  intros Gr Gr' F xi sigma.
  exact (cteq_sym _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_ren _ _ (cereg_shift _ _ Gr')) (F xi sigma)).
Qed.

(** The relation at a closure holds at every later stage and renaming, given a
    derivation at each. *)
Theorem cper_every_fam l A rho delta A' rho' delta' c c' : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' -> cper A rho delta c c' -> cper_every A rho delta c c'.
Proof.
  intros Gr Gr' F P tau xi.
  assert (Rr := fun x => cereg_ren x _ (cereg_shift tau _ Gr)).
  assert (Rr' := fun x => cereg_ren x _ (cereg_shift tau _ Gr')).
  destruct (F (fun n => n) tau) as (R1 & D1); destruct (F xi tau) as (R2 & D2).
  assert (P1 : cper A (cenv_ren (fun n => n) (cenv_shift tau rho)) (dcomp tau delta) (comp_shift tau c) (comp_shift tau c')).
  { refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (Rr _) _ (seq_refl _) (cper_shift _ _ _ _ _ tau Gr P)).
    intros k; exact (comp_eq_sym _ _ (ceenv_ren_id _ k)). }
  apply (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ (Rr _) (Rr' _) D1)) in P1.
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ (Rr _) (Rr' _) D2)).
  exact (teq_rel_ren_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D1 D2 (Rr _) (Rr' _) (Rr _) (Rr' _)
    (ceenv_ren_comp _ _ _) (seq_refl _) (ceenv_ren_comp _ _ _) (seq_refl _) P1).
Qed.

Lemma cper_every_sym A rho delta c c' : cereg rho -> cper_every A rho delta c c' -> cper_every A rho delta c' c.
Proof. intros Gr H tau xi; exact (cper_sym _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (H tau xi)). Qed.

(** * Moving the relations *)

Lemma gty_rel_move l Gamma T A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' -> gty_rel Gamma T A rho delta -> gty_rel Gamma T A' rho' delta'.
Proof.
  intros Gr Gr' F H tau xi Delta Hxi HD.
  destruct (H tau xi Delta Hxi HD) as (k & C); exists (max k l).
  refine (cteq_trans _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx Delta (fun n => n)) (cereg_ren _ _ (cereg_shift _ _ Gr))
    (cereg_ren _ _ (cereg_shift _ _ Gr')) (cteq_cumu _ _ _ _ _ _ _ _ _ C) (cteq_cumu _ _ _ _ _ _ _ _ _ (F xi tau)));
    apply Nat.le_max_l || apply Nat.le_max_r.
Qed.

(** [gtie] moves to a computation related at every later stage and renaming. *)
Theorem gtie_move Gamma T A rho delta u c c' : cereg rho ->
  gty_rel Gamma T A rho delta -> cper_every A rho delta c c' -> gtie Gamma T u c -> gtie Gamma T u c'.
Proof.
  intros Gr Ht Hc H tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun n => n)) as GE.
  destruct (Ht tau xi Delta Hxi HD) as (l & C).
  exact (cper_trans _ _ _ _ _ _ GE (H tau xi Delta Hxi HD)
    (proj2 (cper_teq _ _ _ _ _ _ _ _ _ GE (cereg_ren _ _ (cereg_shift _ _ Gr)) C) (Hc tau xi))).
Qed.

(** The two relations together, along closures equal at every later stage and
    renaming: what a clause holding them asks of [glu_agree]. *)
Theorem gty_tie_agree l Gamma T A rho delta A' rho' delta' u c c' : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A' rho' delta' c c' ->
  (gty_rel Gamma T A rho delta /\ gtie Gamma T u c) <-> (gty_rel Gamma T A' rho' delta' /\ gtie Gamma T u c').
Proof.
  intros Gr Gr' F P P'.
  pose proof (cper_every_fam _ _ _ _ _ _ _ _ _ Gr Gr' F P) as Ev.
  pose proof (cteq_fam_sym _ _ _ _ _ _ _ Gr Gr' F) as F'.
  pose proof (cper_every_fam _ _ _ _ _ _ _ _ _ Gr' Gr F' P') as Ev'.
  split; intros (Ht & H); split.
  - exact (gty_rel_move _ _ _ _ _ _ _ _ _ Gr Gr' F Ht).
  - exact (gtie_move _ _ _ _ _ _ _ _ Gr Ht Ev H).
  - exact (gty_rel_move _ _ _ _ _ _ _ _ _ Gr' Gr F' Ht).
  - exact (gtie_move _ _ _ _ _ _ _ _ Gr' Ht (cper_every_sym _ _ _ _ _ Gr' Ev') H).
Qed.

(** At a part read at a later stage and renaming, as a Σ type's first projection
    is: [gtie] moves between computations related there. *)
Corollary gtie_part_move l A rho delta A' rho' delta' xi0 tau0 Gamma T u x y : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' ->
  cper A (cenv_ren xi0 (cenv_shift tau0 rho)) (dcomp tau0 delta) x y ->
  gty_rel Gamma T A (cenv_ren xi0 (cenv_shift tau0 rho)) (dcomp tau0 delta) ->
  gtie Gamma T u x -> gtie Gamma T u y.
Proof.
  intros Gr Gr' F P Ht.
  assert (Rr := cereg_ren xi0 _ (cereg_shift tau0 _ Gr)); assert (Rr' := cereg_ren xi0 _ (cereg_shift tau0 _ Gr')).
  exact (gtie_move _ _ _ _ _ _ _ _ Rr Ht (cper_every_fam _ _ _ _ _ _ _ _ _ Rr Rr' (cteq_fam_later _ _ _ _ _ _ _ _ _ Gr Gr' F) P)).
Qed.

(** * The function of an equivalence *)

(** The function type of an equivalence, at every later stage and renaming:
    [teq_sigma] holds its first part there, where [teq_glue] holds its parts at
    later stages only. *)
Lemma teq_equiv_fun_fam l T B E D T' B' E' D' R :
  teq l (equiv T B) E D (equiv T' B') E' D' R ->
  cteq_fam l (TPi T (ty_ren S B)) E D (TPi T' (ty_ren S B')) E' D'.
Proof.
  intros X xi sigma; unfold equiv in X.
  destruct (teq_sigma_fam _ _ _ _ _ _ _ _ _ _ _ X) as (RA & RB & DA & _).
  exact (ex_intro _ _ (DA xi sigma)).
Qed.

(** The functions of related equivalences are related, on each side. *)
Lemma cper_equiv_fun l T B E D T' B' E' D' R c c' : cereg E -> cereg E' ->
  teq l (equiv T B) E D (equiv T' B') E' D' R -> R c c' ->
  cper (TPi T (ty_ren S B)) E D (cfst c) (cfst c') /\ cper (TPi T' (ty_ren S B')) E' D' (cfst c) (cfst c').
Proof.
  intros G G' X Hc; unfold equiv in X.
  destruct (teq_sigma_rel _ _ _ _ _ _ _ _ _ _ _ X) as (RA0 & RB0 & DA & _ & H).
  pose proof (proj1 (H _ _ Hc)) as Hf.
  split.
  - exact (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G G' DA) Hf).
  - exact (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G' G (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ DA (cereg_mono _ G) (cereg_mono _ G')))) Hf).
Qed.

(** A Glue type's function moves along related equivalences, as [gglue_parts]
    holds it: its type related to the closure's, and [gtie] of it. *)
Theorem gequiv_fun_agree l T B E D T' B' E' D' R c c' Gamma X u : cereg E -> cereg E' ->
  teq l (equiv T B) E D (equiv T' B') E' D' R -> R c c' ->
  (gty_rel Gamma X (TPi T (ty_ren S B)) E D /\ gtie Gamma X u (cfst c)) <->
  (gty_rel Gamma X (TPi T' (ty_ren S B')) E' D' /\ gtie Gamma X u (cfst c')).
Proof.
  intros G G' Y Hc.
  destruct (cper_equiv_fun _ _ _ _ _ _ _ _ _ _ _ _ G G' Y Hc) as [P P'].
  exact (gty_tie_agree _ _ _ _ _ _ _ _ _ _ _ _ G G' (teq_equiv_fun_fam _ _ _ _ _ _ _ _ _ _ Y) P P').
Qed.

(** * Examples *)

(** [bool] is related to its closure in any environment. *)
Example gty_rel_bool Gamma rho delta : gty_rel Gamma TBool TBool rho delta.
Proof. intros tau xi Delta _ _; exists 0; exact (ex_intro _ _ (teq_bool_any 0 _ _ _ _)). Qed.
