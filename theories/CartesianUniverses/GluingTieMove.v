(** What moving C4's relation of a term to a computation ([gtie], GluingTie.v)
    along the agreement of the gluing family ([glu_agree], GluingAgreeFamily.v)
    asks. A clause holding [gtie] reads a type that the relation at a closure
    must decide: [gty_rel] (GluingTyRel.v) relates that type to the closure at
    every later stage and renaming. [gtie] then moves to a computation related to the first at
    every later stage and renaming; a derivation that holds its type at every
    renaming, as [teq_pi]'s and [teq_sigma]'s parts do, gives that relation from
    the relation at the identity ([cteq_fam], [cper_every_fam]). A Glue type's
    equivalence moves so, a Σ type whose parts [teq_sigma] holds at every renaming
    ([teq_sigma_cteq_fam], [gequiv_tie_agree]). Part (n4d2b) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, by the decisions of 2026-11-05 in
    docs/process/decisions.md on how gluing supplies a type's reading and on
    what a Glue type's parts hold for it.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianUniverses Require Export GluingTyRel.
From Loquat.CartesianUniverses Require Import GluingAgreeParts NbePerLeft NbeSemComplete NbeRenLaws NbeSigmaRel.
Import ListNotations.

(** * Closures and computations at every later stage and renaming *)

(** Two closures equal at every later stage and renaming. *)
Definition cteq_fam (l : nat) (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv) (delta' : stage) : Prop :=
  forall xi sigma, cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta').

(** Computations related at every later stage and renaming. *)
Definition cper_every (A : ty) (rho : cenv) (delta : stage) (c c' : comp) : Prop :=
  forall tau xi, cper A (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta)
    (cren xi (comp_shift tau c)) (cren xi (comp_shift tau c')).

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

(** At the identity stage and every renaming, as a clause's guard reads it. *)
Lemma cper_every_dvar l A rho delta A' rho' delta' c c' : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' -> cper A rho delta c c' -> forall xi,
  cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) (cren xi c) (cren xi c').
Proof.
  intros Gr Gr' F P xi.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & Rc').
  exact (cper_ext _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr))
    (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ Rc)) (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ Rc'))
    (creg_ren _ _ Rc) (creg_ren _ _ Rc') (cper_every_fam _ _ _ _ _ _ _ _ _ Gr Gr' F P dvar xi)).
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

Lemma gty_rel_agree l Gamma T A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq_fam l A rho delta A' rho' delta' -> gty_rel Gamma T A rho delta <-> gty_rel Gamma T A' rho' delta'.
Proof.
  intros Gr Gr' F; split.
  - exact (gty_rel_move _ _ _ _ _ _ _ _ _ Gr Gr' F).
  - exact (gty_rel_move _ _ _ _ _ _ _ _ _ Gr' Gr (cteq_fam_sym _ _ _ _ _ _ _ Gr Gr' F)).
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

(** Along one relation in the model: the instance's relation to its closure gives the closure at
    each renaming the tie reads, so no family over every renaming is asked, as [gtie_move] asks. *)
Theorem gtie_along Gamma T A rho delta u c c' : cereg rho ->
  gty_rel Gamma T A rho delta -> cper A rho delta c c' -> gtie Gamma T u c -> gtie Gamma T u c'.
Proof.
  intros Gr Ht P H tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun n => n)) as GE.
  pose proof (cereg_shift tau _ Gr) as Gs.
  pose proof (cereg_ren xi _ Gs) as Gx.
  destruct (Ht tau xi Delta Hxi HD) as (l & C).
  refine (cper_trans _ _ _ _ _ _ GE (H tau xi Delta Hxi HD) (proj2 (cper_teq _ _ _ _ _ _ _ _ _ GE Gx C) _)).
  destruct (cper_shift _ _ _ _ _ tau Gr P) as (k & R1 & D1 & H1).
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gx GE Gx (cteq_sym _ _ _ _ _ _ _ GE Gx C) C) as Cs.
  destruct (cteq_cumu _ (max k l) _ _ _ _ _ _ (Nat.le_max_r k l) Cs) as (R2 & D2).
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gx Gx D2)).
  exact (teq_rel_ren_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (teq_cumu_max_l _ _ _ _ _ _ _ _ _ D1) D2 Gs Gs Gx Gx
    (fun _ => comp_eq_refl _) (seq_refl _) (fun _ => comp_eq_refl _) (seq_refl _) H1).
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

(** * An equivalence *)

(** A Σ type at every later stage and renaming: [teq_sigma] holds its parts there,
    so their own later stages and renamings, where [teq_glue] holds a Glue type's
    parts at later stages only. *)
Theorem teq_sigma_cteq_fam l A B E D A' B' E' D' R : cereg E -> cereg E' ->
  teq l (TSigma A B) E D (TSigma A' B') E' D' R ->
  cteq_fam l (TSigma A B) E D (TSigma A' B') E' D'.
Proof.
  intros G G' X xi sigma.
  destruct (teq_sigma_fam _ _ _ _ _ _ _ _ _ _ _ X) as (RA & RB & DA & DB).
  assert (GK : forall x s E0, cereg E0 -> cereg (cenv_ren x (cenv_shift s E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  pose (E1 := cenv_ren xi (cenv_shift sigma E)); pose (E1' := cenv_ren xi (cenv_shift sigma E')).
  assert (G1 : cereg E1) by exact (GK _ _ _ G); assert (G1' : cereg E1') by exact (GK _ _ _ G').
  assert (HA : forall x s, cteq l A (cenv_ren x (cenv_shift s E1)) (dcomp s (dcomp sigma D))
    A' (cenv_ren x (cenv_shift s E1')) (dcomp s (dcomp sigma D'))).
  { intros x s; exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G') (GK _ _ _ G1) (GK _ _ _ G1')
      (ceenv_ren_later _ _ _ _ _ G) (dcomp_assoc _ _ _) (ceenv_ren_later _ _ _ _ _ G') (dcomp_assoc _ _ _)
      (ex_intro _ _ (DA (fun n => x (xi n)) (dcomp s sigma)))). }
  assert (HB : forall x s a a', cper A (cenv_ren x (cenv_shift s E1)) (dcomp s (dcomp sigma D)) a a' ->
    cteq l B (ccons a (cenv_ren x (cenv_shift s E1))) (dcomp s (dcomp sigma D))
      B' (ccons a' (cenv_ren x (cenv_shift s E1'))) (dcomp s (dcomp sigma D'))).
  { intros x s a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    pose proof (ceenv_ren_later x s xi sigma E G) as Ee.
    pose proof (ceenv_ren_later x s xi sigma E' G') as Ee'.
    pose proof (cper_eenv _ _ _ _ _ _ _ (GK _ _ _ G1) (GK _ _ _ G) (ceenv_sym _ _ Ee)
      (seq_sym _ _ (dcomp_assoc _ _ _)) Ha) as Ha0.
    pose proof (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G') (DA (fun n => x (xi n)) (dcomp s sigma))) Ha0) as Hr.
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (GK _ _ _ G)) (cereg_ccons _ _ Ra' (GK _ _ _ G'))
      (cereg_ccons _ _ Ra (GK _ _ _ G1)) (cereg_ccons _ _ Ra' (GK _ _ _ G1'))
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) Ee) (dcomp_assoc _ _ _)
      (ceenv_ccons _ _ _ _ (comp_eq_refl a') Ee') (dcomp_assoc _ _ _) (ex_intro _ _ (DB _ _ _ _ Hr))). }
  assert (Gc : forall x s a, creg a -> cereg (ccons a (cenv_ren x (cenv_shift s E1)))) by (intros; apply cereg_ccons; [assumption | exact (GK _ _ _ G1)]).
  assert (Gc' : forall x s a, creg a -> cereg (ccons a (cenv_ren x (cenv_shift s E1')))) by (intros; apply cereg_ccons; [assumption | exact (GK _ _ _ G1')]).
  assert (DB1 : forall x s a a', cper A (cenv_ren x (cenv_shift s E1)) (dcomp s (dcomp sigma D)) a a' ->
    teq l B (ccons a (cenv_ren x (cenv_shift s E1))) (dcomp s (dcomp sigma D))
      B' (ccons a' (cenv_ren x (cenv_shift s E1'))) (dcomp s (dcomp sigma D'))
      (cper B (ccons a (cenv_ren x (cenv_shift s E1))) (dcomp s (dcomp sigma D)))).
  { intros x s a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    exact (cteq_cper _ _ _ _ _ _ _ (Gc _ _ _ Ra) (Gc' _ _ _ Ra') (HB _ _ _ _ Ha)). }
  assert (H0 := HA (fun n => n) dvar).
  (* the parts at the identity of [E1], from a later stage and renaming equal to it *)
  assert (C0 : cteq l A E1 (dcomp sigma D) A' E1' (dcomp sigma D')).
  { exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GK _ _ _ G1) (GK _ _ _ G1') G1 G1' (ceenv_ren_id_shift _ G1) (dcomp_id_l _)
      (ceenv_ren_id_shift _ G1') (dcomp_id_l _) H0). }
  eexists; eapply teq_sigma with
    (RA0 := cper A E1 (dcomp sigma D)) (RB0 := fun a a' => cper B (ccons a E1) (dcomp sigma D))
    (RA := fun x s => cper A (cenv_ren x (cenv_shift s E1)) (dcomp s (dcomp sigma D)))
    (RB := fun x s a a' => cper B (ccons a (cenv_ren x (cenv_shift s E1))) (dcomp s (dcomp sigma D))).
  - exact (cteq_cper _ _ _ _ _ _ _ G1 G1' C0).
  - intros a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    pose proof (cper_eenv _ _ _ _ _ _ _ G1 (GK _ _ _ G1) (ceenv_sym _ _ (ceenv_ren_id_shift _ G1)) (seq_sym _ _ (dcomp_id_l _)) Ha) as Ha1.
    assert (Eg : forall F0 : cenv, cereg F0 -> ceenv (ccons a (cenv_ren (fun n => n) (cenv_shift dvar F0))) (ccons a F0))
      by (intros F0 GF; exact (ceenv_ccons _ _ _ _ (comp_eq_refl a) (ceenv_ren_id_shift _ GF))).
    assert (Eg' : ceenv (ccons a' (cenv_ren (fun n => n) (cenv_shift dvar E1'))) (ccons a' E1'))
      by exact (ceenv_ccons _ _ _ _ (comp_eq_refl a') (ceenv_ren_id_shift _ G1')).
    apply cteq_cper; [apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (Gc _ _ _ Ra) (Gc' _ _ _ Ra') (cereg_ccons _ _ Ra G1) (cereg_ccons _ _ Ra' G1')
      (Eg _ G1) (dcomp_id_l _) Eg' (dcomp_id_l _) (HB _ _ _ _ Ha1)).
  - intros x s; exact (cteq_cper _ _ _ _ _ _ _ (GK _ _ _ G1) (GK _ _ _ G1') (HA x s)).
  - exact DB1.
  - intros x s a a' Ha e' He; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (Gc _ _ _ Ra) (Gc' _ _ _ Ra') He (DB1 _ _ _ _ Ha)).
  - apply releq_refl.
Qed.

(** An equivalence moves along related equivalences, as [gglue_parts] holds it: its
    type related to the closure's, and [gtie] of it. *)
Theorem gequiv_tie_agree l T B E D T' B' E' D' R f f' Gamma X u : cereg E -> cereg E' ->
  teq l (equiv T B) E D (equiv T' B') E' D' R -> R (ceval f E D) (ceval f' E' D') ->
  gequiv_tie T f B E D Gamma X u <-> gequiv_tie T' f' B' E' D' Gamma X u.
Proof.
  intros G G' Y Hc; unfold gequiv_tie.
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ Y (cereg_mono _ G) (cereg_mono _ G'))) as Y'.
  exact (gty_tie_agree _ _ _ _ _ _ _ _ _ _ _ _ G G' (teq_sigma_cteq_fam _ _ _ _ _ _ _ _ _ _ G G' Y)
    (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G G' Y) Hc) (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G' G Y') Hc)).
Qed.

(** * Examples *)

(** [bool] is related to its closure in any environment. *)
Example gty_rel_bool Gamma rho delta : gty_rel Gamma TBool TBool rho delta.
Proof. intros tau xi Delta _ _; exists 0; exact (ex_intro _ _ (teq_bool_any 0 _ _ _ _)). Qed.
