(** The relation in C4's completeness model between a type and a closure, at every
    later stage and renaming: [gty_rel Γ T A ρ δ] says that [T], read in the
    environment of [Γ], is equal to [A] under [ρ] and [δ], which decides the relation
    a clause reads; and what a Glue type's clause holds of its equivalence and its function
    ([gequiv_tie], [gfun_tie]), the relation of GluingTie.v at a type so related. Part (n4d2c1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, by the decision of 2026-11-05 in
    docs/process/decisions.md on how gluing supplies a type's reading.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingTie.
From Loquat.CartesianUniverses Require Import Equivalences NbeSemComplete NbeNeApp NbeRenLaws Renaming.
Import ListNotations.

(** * A type related to a closure *)

(** [T], read in the environment of each later context, is equal to the closure
    at that stage and renaming. *)
Definition gty_rel (Gamma : list ty) (T : ty) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall tau xi Delta, ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta ->
    exists l, cteq l (ty_ren xi (ty_dsubst tau T)) (cenv_id Delta) dvar
      A (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta).

(** A later stage and renaming of a later stage and renaming. *)
Lemma ceenv_ren_later xi tau xi0 tau0 rho : cereg rho ->
  ceenv (cenv_ren (fun n => xi (xi0 n)) (cenv_shift (dcomp tau tau0) rho))
    (cenv_ren xi (cenv_shift tau (cenv_ren xi0 (cenv_shift tau0 rho)))).
Proof.
  intros Gr k.
  refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (ceenv_ren_comp xi xi0 _ k)) _).
  exact (ceenv_ren _ _ _ (ceenv_ren_shift xi0 tau tau0 rho Gr) k).
Qed.

(** Along equal environments and stages. *)
Lemma gty_rel_eenv Gamma T A rho rho' delta delta' : cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  gty_rel Gamma T A rho delta -> gty_rel Gamma T A rho' delta'.
Proof.
  intros Gr Gr' Er Ed H tau xi Delta Hxi HD.
  destruct (H tau xi Delta Hxi HD) as (l & C); exists l.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE (cereg_ren _ _ (cereg_shift _ _ Gr)) GE (cereg_ren _ _ (cereg_shift _ _ Gr'))
    (ceenv_refl _) (seq_refl _) (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er)) (dcomp_seq _ _ _ _ (seq_refl _) Ed) C).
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

(** Along an equality of the instance's types. *)
Lemma gty_rel_conv Gamma T T' A rho delta : cereg rho -> ty_eq [] Gamma T T' ->
  gty_rel Gamma T A rho delta -> gty_rel Gamma T' A rho delta.
Proof.
  intros Gr EX H tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  destruct (cteq_at_env _ _ _ (ty_eq_later _ _ _ _ _ _ Hxi HD EX)) as (l1 & C1).
  destruct (H tau xi Delta Hxi HD) as (l2 & C2).
  exists (max l1 l2).
  refine (cteq_trans _ _ _ _ _ _ _ _ _ _ GE GE (cereg_ren _ _ (cereg_shift _ _ Gr))
    (cteq_cumu _ _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ _ GE GE C1)) (cteq_cumu _ _ _ _ _ _ _ _ _ C2));
    apply Nat.le_max_l || apply Nat.le_max_r.
Qed.

Lemma gty_rel_ren xi Gamma Delta T A rho delta : cereg rho -> ren_ok xi Gamma Delta ->
  gty_rel Gamma T A rho delta -> gty_rel Delta (ty_ren xi T) A (cenv_ren xi rho) delta.
Proof.
  intros Gr Hxi H.
  assert (H0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
  pose proof (gty_rel_later _ _ _ _ _ _ _ _ Gr H0 H) as P; rewrite ty_dsubst_id in P.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_ren _ _ Gr)
    (ceenv_ren _ _ _ (ceenv_shift_dvar _ Gr)) (dcomp_id_l _) P).
Qed.

Lemma gty_rel_dsubst tau Gamma T A rho delta : cereg rho ->
  gty_rel Gamma T A rho delta -> gty_rel (dctx tau Gamma) (ty_dsubst tau T) A (cenv_shift tau rho) (dcomp tau delta).
Proof.
  intros Gr H.
  pose proof (gty_rel_later tau (fun n => n) _ _ _ _ _ _ Gr (ren_ok_id _) H) as P; rewrite ty_ren_id in P.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_shift _ _ Gr)
    (ceenv_ren_id _) (seq_refl _) P).
Qed.

(** At a renaming of the identity stage, as a clause reads its parts. *)
Lemma gty_rel_at xi Gamma Delta T A rho delta : cereg rho -> ren_ok xi Gamma Delta ->
  gty_rel Gamma T A rho delta -> gty_rel Delta (ty_ren xi T) A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta).
Proof.
  intros Gr Hxi H.
  assert (H0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
  pose proof (gty_rel_later _ _ _ _ _ _ _ _ Gr H0 H) as P; rewrite ty_dsubst_id in P; exact P.
Qed.

(** * A Glue type's function *)

(** The function type of an equivalence, at a later stage and renaming. *)
Lemma ty_dsubst_fun sigma T B :
  ty_dsubst sigma (TPi T (ty_ren S B)) = TPi (ty_dsubst sigma T) (ty_ren S (ty_dsubst sigma B)).
Proof. cbn [ty_dsubst]; rewrite ty_dsubst_ren; reflexivity. Qed.

Lemma ty_ren_fun xi T B :
  ty_ren xi (TPi T (ty_ren S B)) = TPi (ty_ren xi T) (ty_ren S (ty_ren xi B)).
Proof.
  cbn [ty_ren]; f_equal; rewrite !ty_ren_comp; apply ty_ren_ext; reflexivity.
Qed.

(** What a Glue type's clause holds of its function where its cofibration holds:
    [X], the type of the term [u], is related to the function type of the
    closure, and [u] to the closure's function. *)
Definition gfun_tie (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (X : ty) (u : tm) : Prop :=
  gty_rel Gamma X (TPi T (ty_ren S B)) rho delta /\ gtie Gamma X u (cfst (ceval f rho delta)).

(** What it holds of the whole equivalence there: [X], the type of the term [u], is
    related to the closure's [equiv T B], and [u] to the closure's equivalence. The
    function's follows ([gglue_parts_fun], GluingTieGlue.v). *)
Definition gequiv_tie (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (X : ty) (u : tm) : Prop :=
  gty_rel Gamma X (equiv T B) rho delta /\ gtie Gamma X u (ceval f rho delta).

Lemma gequiv_tie_eenv T f B rho rho' delta delta' Gamma X u : cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  gequiv_tie T f B rho delta Gamma X u -> gequiv_tie T f B rho' delta' Gamma X u.
Proof.
  intros Gr Gr' Er Ed [Ht Hf]; split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr Gr' Er Ed Ht) |].
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ Gr') (comp_eq_eval _ _ _ _ _ Er Ed) Hf).
Qed.

Lemma gequiv_tie_ren xi T f B rho delta Gamma Delta X u : cereg rho -> ren_ok xi Gamma Delta ->
  gequiv_tie T f B rho delta Gamma X u -> gequiv_tie T f B (cenv_ren xi rho) delta Delta (ty_ren xi X) (tm_ren xi u).
Proof.
  intros Gr Hxi [Ht Hf]; split; [exact (gty_rel_ren _ _ _ _ _ _ _ Gr Hxi Ht) |].
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (cereg_ren _ _ Gr)) (comp_eq_ren_eval _ _ _ _)
    (gtie_ren _ _ _ _ _ _ (creg_eval _ _ _ Gr) Hxi Hf)).
Qed.
