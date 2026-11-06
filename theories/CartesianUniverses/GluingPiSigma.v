(** The semantic formation rules of C4's Π and Σ types (GluingSemantic.v), from
    their parts at a glued substitution (GluingPiParts.v) and their clauses.
    Part (n4d4a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPiSigma.v (CartesianCircle).
    Departures: levels stand where C3 has shapes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPiParts, CartesianUniverses.Inversion,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingPiParts.
Import ListNotations.

(** * Formation *)

(** A type former's semantic formation, from its parts at a glued substitution
    and its clause over them. *)
Lemma gsem_W_of_at K phi Gamma A B l : wf_ty phi Gamma (K A B) ->
  (forall tau delta, ty_subst tau (ty_dsubst delta (K A B)) =
    K (ty_subst tau (ty_dsubst delta A)) (ty_subst (up tau) (ty_dsubst delta B))) ->
  (forall rho delta PA EA PB EB,
    (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
    exists E, glu l (K A B) rho delta (gpair_ty K A rho delta PA EA PB (K A B)) E) ->
  gbind_at K phi Gamma A B l -> gsem_ty phi Gamma (K A B).
Proof.
  intros HT K_inst K_glu H.
  apply (gsem_ty_intro _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TB & Hf & Hy).
  destruct (K_glu _ _ _ _ _ _ TA TB) as (E & Dg).
  exists (gpair_ty K A rho delta (gpa l A rho delta) (gea l A rho delta) (gpb l B rho delta) (K A B)), E; split; [exact Dg |].
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'.
  rewrite K_inst in HT' |- *; split; [exact Hy |].
  do 2 eexists; split; [exact (TE_refl _ _ _ HT') | exact Hf].
Qed.

Theorem gsem_W_pi phi Gamma A B : wf_ty phi Gamma (TPi A B) ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B -> gsem_ty phi Gamma (TPi A B).
Proof.
  intros HT IA IB; destruct (gpi_at _ _ _ _ HT IA IB) as (l & H).
  refine (gsem_W_of_at _ _ _ _ _ l HT _ _ H); [reflexivity |].
  intros rho delta PA EA PB EB DA DB.
  eexists; exact (glu_pi _ _ _ _ _ _ _ _ _ _ _ _ DA DB (gty_same_refl _) (gtm_same_refl _)).
Qed.

Theorem gsem_W_sigma phi Gamma A B : wf_ty phi Gamma (TSigma A B) ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B -> gsem_ty phi Gamma (TSigma A B).
Proof.
  intros HT IA IB; destruct (gsigma_at _ _ _ _ HT IA IB) as (l & H).
  refine (gsem_W_of_at _ _ _ _ _ l HT _ _ H); [reflexivity |].
  intros rho delta PA EA PB EB DA DB.
  eexists; exact (glu_sigma _ _ _ _ _ _ _ _ _ _ _ _ DA DB (gty_same_refl _) (gtm_same_refl _)).
Qed.

(** * Examples *)

(** [bool → bool] is glued at the empty context. *)
Example gty_pi_bool_nil rho : cereg rho ->
  exists l, gty l (TPi TBool TBool) rho dvar [] (TPi TBool TBool).
Proof.
  intros Gr.
  assert (HT : wf_ty [] [] (TPi TBool TBool)).
  { pose proof (W_bool [] [] (C_nil [])) as HB.
    exact (W_pi _ _ _ _ HB (W_bool _ _ (C_cons _ _ _ (C_nil []) HB))). }
  destruct (gsem_W_pi [] [] TBool TBool HT (gsem_W_bool _ _) (gsem_W_bool _ _)) as (l & H).
  exists l; exact (H _ _ _ _ (genv_nil _ Gr)).
Qed.
