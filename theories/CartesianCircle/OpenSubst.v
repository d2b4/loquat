(** Substitutions of terms whose values are computable, for the
    fundamental lemma of open terms of C3: they are stable under
    substitution of dimensions and renaming, extend under a binder of
    any computable type and by a computable term, and a judgment holds
    of its image under an instance of dimensions that satisfies its
    cofibrations followed by a well-typed substitution.

    Source: Written here, following C2's OpenSubst.v (CartesianGlue),
    and through it C1c's OpenSubst.v (CartesianPiSigma), whose
    definitions and proofs hold unchanged over C3's judgments, and
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §4,
    the definition of [Γ ⊨ J] (Definition 4.1, p. 16), which
    quantifies over pairs of substitutions forced equal,
    [I ⊩ σ = τ : Γ]; the substitutions here are single ones, since the
    predicates are unary. The
    judgments at an instance of dimensions alone are in OpenGlue.v.
    The proofs of the lemmas on computable substitutions and at an
    instance and a typed substitution are LibCubical.OpenSubst's, taken
    at this row's judgments.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export ReflectionTypes Functionality.
From Loquat.LibCubical Require OpenSubst.
Import ListNotations.

(** * Computable substitutions *)

(** [osub τ Γ Δ]: [τ] sends each variable of [Γ] to a computable term
    of its type's image in [Δ]. *)
Definition osub (tau : nat -> tm) (Gamma Delta : list ty) : Prop :=
  wf_ctx [] Delta /\
  forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n).

(** The lemmas below are proved by LibCubical.OpenSubst's, taken at C1a's
    and this row's syntax, judgments, computability, definitions and
    rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dshift sat ty tm var ty_dsubst tm_dsubst ty_ren tm_ren
  ty_subst tm_subst dshift_ctx dlift up scons in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq
  subst_ok ren_ok ocompty ocomp osub
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  in_here in_ctx_ind in_ctx_dsubst_inv dctx_dshift ren_ok_shift ty_dsubst_subst
  ty_ren_subst ty_subst_ren ty_subst_ext ty_subst_up_shift
  C_cons T_var wf_ctx_dsubst wf_ty_inst has_ty_inst ty_eq_inst tm_eq_inst
  wf_ty_subst has_ty_subst ty_eq_subst (proj2 (proj2 (proj2 (proj2 judg_subst))))
  ocompty_wf ocomp_typed reflect_var ocomp_dsubst ocomp_ren ocompty_ren).

Lemma osub_ok tau Gamma Delta : osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
Proof. apply (gen LibCubical.OpenSubst.osub_ok). Qed.

Lemma osub_dsubst sigma tau Gamma Delta :
  osub tau Gamma Delta ->
  osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta).
Proof. apply (gen LibCubical.OpenSubst.osub_dsubst). Qed.

Lemma osub_dlift tau Gamma Delta :
  osub tau Gamma Delta -> osub (dlift tau) (dshift_ctx Gamma) (dshift_ctx Delta).
Proof. apply (gen LibCubical.OpenSubst.osub_dlift). Qed.

Lemma osub_ren xi tau Gamma Delta Delta' :
  osub tau Gamma Delta -> ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  osub (fun n => tm_ren xi (tau n)) Gamma Delta'.
Proof. apply (gen LibCubical.OpenSubst.osub_ren). Qed.

(** Under a binder of a computable type, whose variable is reflected. *)
Lemma osub_up tau Gamma Delta B :
  osub tau Gamma Delta -> ocompty Delta (ty_subst tau B) ->
  osub (up tau) (B :: Gamma) (ty_subst tau B :: Delta).
Proof. apply (gen LibCubical.OpenSubst.osub_up). Qed.

Lemma osub_scons tau Gamma Delta B u :
  osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u ->
  osub (scons u tau) (B :: Gamma) Delta.
Proof. apply (gen LibCubical.OpenSubst.osub_scons). Qed.

(** * Judgments at an instance and a typed substitution *)

(** Only the typing of the substitution is used. *)
Section Instances.

Variables (phi : list cof) (Gamma : list ty) (rho : nat -> dim) (tau : nat -> tm)
  (Delta : list ty).
Hypotheses (Hs : sat rho phi) (Hok : subst_ok [] tau (dctx rho Gamma) Delta)
  (HD : wf_ctx [] Delta).

Lemma wf_ty_os A :
  wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
Proof. apply (gen LibCubical.OpenSubst.wf_ty_os phi Gamma rho tau Delta Hs Hok HD). Qed.

Lemma has_ty_os t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
Proof. apply (gen LibCubical.OpenSubst.has_ty_os phi Gamma rho tau Delta Hs Hok HD). Qed.

Lemma ty_eq_os A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
Proof. apply (gen LibCubical.OpenSubst.ty_eq_os phi Gamma rho tau Delta Hs Hok HD). Qed.

Lemma tm_eq_os t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
    (ty_subst tau (ty_dsubst rho A)).
Proof. apply (gen LibCubical.OpenSubst.tm_eq_os phi Gamma rho tau Delta Hs Hok HD). Qed.

End Instances.

(** * Examples *)

(** The identity substitution of [[bool]] is computable. *)
Example osub_id_bool : osub var [TBool] [TBool].
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  split; [exact HG |]; intros n A Hn; inversion Hn as [? ? | ? ? ? ? Hn']; subst; [| inversion Hn'].
  change (ocomp [TBool] TBool (var 0)); apply reflect_var.
  - apply ocompty_bool; split; [exact HG | split; [now apply W_bool | exact I]].
  - apply T_var; [exact HG | exact (in_here [] TBool)].
Qed.
