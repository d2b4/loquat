(** Closed computable substitutions of C1c's terms, for the fundamental
    lemma of closed terms: a substitution that sends each variable of a
    context to a closed computable term of its type's image, its laws
    under a substitution of dimensions, under extension and under a
    judgment's binder of a dimension, and the family of a Π or a Σ type
    whose parts are computable at every instance and closed computable
    substitution.

    Source: Written here, following C1c's OpenSubst.v and
    OpenInstances.v, whose computable substitutions these restate with
    the empty context as target, so that no renaming and no reflected
    variable is needed; and through them Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Definition 4.1 (p. 16), whose
    [Γ ⊨ J] quantifies over the computable substitutions [I ⊩ σ : Γ]
    from a context of dimension names [I], and Remark 4.2 (5)
    (p. 17), by which the premises of the rules for Π and Σ come down
    to the computability of the family's parts at every instance. C1b
    needs no such substitutions, having no binder of terms but the
    motive of [if] (C1b's Fundamental.v).

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ClosedKanPi,
    CartesianPiSigma.OpenInstances, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.Injectivity, CartesianPiSigma.Functionality,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ClosedKanPi.
From Loquat.CartesianPiSigma Require Import OpenInstances ContextLaws Injectivity Functionality.
Import ListNotations.

(** * Closed computable substitutions *)

(** [csub τ Γ]: [τ] sends each variable of [Γ] to a closed computable
    term of its type's image. *)
Definition csub (tau : nat -> tm) (Gamma : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> ccomp (ty_subst tau A) (tau n).

Lemma csub_ok tau Gamma : csub tau Gamma -> subst_ok [] tau Gamma [].
Proof. intros H n A Hn; exact (ccomp_typed _ _ (H n A Hn)). Qed.

Lemma csub_dsubst sigma tau Gamma :
  csub tau Gamma -> csub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma).
Proof.
  intros H n B Hn; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  rewrite <- ty_dsubst_subst; exact (ccomp_dsubst sigma _ _ (H n A HA)).
Qed.

Lemma csub_scons tau Gamma B u :
  csub tau Gamma -> ccomp (ty_subst tau B) u -> csub (scons u tau) (B :: Gamma).
Proof.
  intros H Hu n A Hn;
    inversion Hn as [? ? | ? ? A' ? Hn']; subst; rewrite ty_subst_ren; simpl;
    (erewrite ty_subst_ext; [| reflexivity]); [exact Hu | now apply H].
Qed.

Lemma csub_tail tau A Gamma : csub tau (A :: Gamma) -> csub (fun n => tau (S n)) Gamma.
Proof.
  intros H n B Hn; pose proof (H _ _ (in_there _ _ A _ Hn)) as H'.
  rewrite ty_subst_ren in H'; exact H'.
Qed.

(** * A stage of an instance and a substitution *)

(** After an instance [ρ] and a closed substitution [τ], a substitution
    of dimensions [ρ'] gives the instance [ρ'∘ρ] and the substitution
    [ρ'∘τ]. *)
Lemma ty_cstage rho' tau rho A :
  ty_dsubst rho' (ty_subst tau (ty_dsubst rho A))
  = ty_subst (fun n => tm_dsubst rho' (tau n)) (ty_dsubst (fun m => dsubst rho' (rho m)) A).
Proof. now rewrite ty_dsubst_subst, ty_dsubst_comp. Qed.

Lemma tm_cstage rho' tau rho t :
  tm_dsubst rho' (tm_subst tau (tm_dsubst rho t))
  = tm_subst (fun n => tm_dsubst rho' (tau n)) (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. now rewrite tm_dsubst_subst, tm_dsubst_comp. Qed.

Lemma up_cstage rho' tau n :
  tm_dsubst rho' (up tau n) = up (fun n => tm_dsubst rho' (tau n)) n.
Proof. destruct n as [|n]; [reflexivity |]; cbn [up scons]; apply tm_dsubst_ren. Qed.

Lemma ty_cstage_up rho' tau rho B :
  ty_dsubst rho' (ty_subst (up tau) (ty_dsubst rho B))
  = ty_subst (up (fun n => tm_dsubst rho' (tau n))) (ty_dsubst (fun m => dsubst rho' (rho m)) B).
Proof. rewrite ty_cstage; apply ty_subst_ext, up_cstage. Qed.

Lemma tm_cstage_up rho' tau rho t :
  tm_dsubst rho' (tm_subst (up tau) (tm_dsubst rho t))
  = tm_subst (up (fun n => tm_dsubst rho' (tau n))) (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. rewrite tm_cstage; apply tm_subst_ext, up_cstage. Qed.

Lemma csub_stage rho tau Gamma rho' :
  csub tau (dctx rho Gamma) ->
  csub (fun n => tm_dsubst rho' (tau n)) (dctx (fun m => dsubst rho' (rho m)) Gamma).
Proof. intros H; rewrite <- dctx_comp; exact (csub_dsubst rho' _ _ H). Qed.

(** * Going under a binder of a dimension *)

Lemma cbinder_inst phi Gamma rho tau rho' r :
  sat rho phi -> csub tau (dctx rho Gamma) ->
  sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
  csub (fun n => tm_dsubst rho' (tau n))
    (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)).
Proof.
  intros Hs Hc; split; [now apply sat_shift, sat_comp |].
  rewrite dctx_dscons_dshift; exact (csub_stage _ _ _ _ Hc).
Qed.

(** * The family of a Π or a Σ type *)

(** Computability of a type at every instance and closed computable
    substitution, the statement of the fundamental lemma for types. *)
Definition cfund_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall rho tau, sat rho phi -> csub tau (dctx rho Gamma) ->
  ccompty (ty_subst tau (ty_dsubst rho A)).

(** A family whose parts are computable at every instance is
    computable, the equality of its instances at equal arguments
    coming from its well-formedness. *)
Lemma ccompfam_inst phi Gamma A B rho tau :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  cfund_ty phi Gamma A -> cfund_ty phi (A :: Gamma) B ->
  sat rho phi -> csub tau (dctx rho Gamma) ->
  ccompfam (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B)).
Proof.
  intros HA HB IHA IHB Hs Hc rho'.
  pose proof (csub_stage _ _ _ rho' Hc) as Hc'.
  pose proof (sat_comp _ rho' _ Hs) as Hs'.
  pose proof (wf_ty_os _ _ _ _ _ Hs' (csub_ok _ _ Hc') (C_nil []) _ (W_pi _ _ _ _ HA HB)) as Hw.
  cbn [ty_subst ty_dsubst] in Hw; apply wf_pi_inv in Hw as [_ HB'].
  rewrite ty_cstage, ty_cstage_up; split; [| split].
  - exact (IHA _ _ Hs' Hc').
  - intros a Ha; rewrite ty_subst1_up; exact (IHB _ _ Hs' (csub_scons _ _ _ _ Hc' Ha)).
  - intros a a' Ha _ Haa.
    exact (ty_eq_subst1_arg _ _ _ _ _ _ (C_nil []) HB' (ccomp_typed _ _ Ha) Haa).
Qed.

(** * Examples *)

(** The identity substitution of the empty context is computable. *)
Example csub_nil : csub var [].
Proof. intros n A Hn; inversion Hn. Qed.
