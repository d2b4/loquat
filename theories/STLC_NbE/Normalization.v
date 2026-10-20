(** Normalization of the simply typed λ-calculus with booleans by
    evaluation: every typed open term converts to an η-long β-normal
    form, computed by evaluating its typing derivation and reifying the
    value.

    Source: Written here, following Berger and Schwichtenberg (An
    Inverse of the Evaluation Functional for Typed λ-calculus, LICS
    1991) for the algorithm, and the soundness proof of Abel
    (Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU Munich, 2013, chapter 2): the fundamental
    lemma of the Kripke relation of `LogicalRelation.v`, at the
    environment that reflects the variables.

    System: STLC_NbE. Layer: semantic metatheory.
    Dependencies: STLC.Syntax, STLC.Sigma, STLC.Typing,
    STLC.Substitution, STLC_NbE.Sigma, STLC_NbE.Conversion,
    STLC_NbE.Normal, STLC_NbE.Semantics, STLC_NbE.LogicalRelation,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.STLC Require Import Syntax Sigma Typing Substitution.
From Loquat.STLC_NbE Require Import
  Sigma Conversion Normal Semantics LogicalRelation.
Import ListNotations.

(** * Related environments *)

(** [R_env D G sigma rho]: each term of [sigma] is related, in [D], to
    the value [rho] gives the same variable of [G]. *)
Fixpoint R_env (D : ctx) (G : ctx) : (nat -> tm) -> env G -> Prop :=
  match G with
  | [] => fun _ _ => True
  | A :: G => fun sigma rho =>
      R A D (sigma 0) (fst rho) /\ R_env D G (fun x => sigma (S x)) (snd rho)
  end.

Lemma R_env_ok D G : forall sigma rho, R_env D G sigma rho -> subst_ok G D sigma.
Proof.
  induction G as [|A G IH]; intros sigma rho H [|x] B Hx; simpl in *;
    try discriminate.
  - injection Hx as <-. eapply R_typed, (proj1 H).
  - exact (IH _ _ (proj2 H) x B Hx).
Qed.

Lemma R_env_ren D E xi G : forall sigma rho,
  R_env D G sigma rho -> ren_ok D E xi ->
  R_env E G (fun x => ren xi (sigma x)) (env_ren G xi rho).
Proof.
  induction G as [|A G IH]; intros sigma rho H Hxi; simpl in *; [exact I |].
  split; [eapply R_ren; [apply H | exact Hxi] | apply IH; [apply H | exact Hxi]].
Qed.

Lemma lookup_R D G x A (m : mem G x A) : forall sigma rho,
  R_env D G sigma rho -> R A D (sigma x) (lookup m rho).
Proof.
  induction m; intros sigma rho H; simpl in *; [apply H |].
  exact (IHm _ _ (proj2 H)).
Qed.

(** * Substitution equations *)

Lemma ren_id t : ren (fun x => x) t = t.
Proof.
  rewrite <- (subst_id t) at 2. rewrite <- (subst_id (ren _ t)).
  rewrite subst_ren. reflexivity.
Qed.

Lemma ren_ok_id D : ren_ok D D (fun x => x).
Proof. intros x A H; exact H. Qed.

(** The body of a substituted abstraction, renamed and then
    instantiated, is the body under the extended substitution. *)
Lemma subst1_ren_up u xi sigma t :
  subst1 u (ren (up_ren xi) (subst (up sigma) t)) =
  subst (scons u (fun x => ren xi (sigma x))) t.
Proof.
  unfold subst1. rewrite ren_subst, subst_subst.
  apply subst_ext. intros [|x]; simpl; [reflexivity |].
  rewrite ren_up_shift, subst_ren. apply subst_var. reflexivity.
Qed.

(** * The fundamental lemma *)

Theorem fundamental G t A (d : der G t A) : forall D sigma rho,
  R_env D G sigma rho -> R A D (subst sigma t) (eval d rho).
Proof.
  induction d; intros D sigma rho H; simpl.
  - now apply lookup_R.
  - split.
    + exact (typing_subst _ _ _ (der_typed _ _ _ (D_lam _ _ _ _ d)) _ _
               (R_env_ok _ _ _ _ H)).
    + intros E xi u a Hxi Hu. simpl.
      eapply R_conv; [apply C_beta |].
      * eapply typing_ren; [eapply typing_subst |].
        -- apply der_typed, d.
        -- apply subst_ok_up. eapply R_env_ok, H.
        -- now apply ren_ok_up.
      * eapply R_typed, Hu.
      * rewrite subst1_ren_up. apply IHd. simpl.
        split; [exact Hu |]. eapply R_env_ren; eassumption.
  - destruct (IHd1 _ _ _ H) as [_ Hf].
    pose proof (Hf D (fun x => x) _ _ (ren_ok_id D) (IHd2 _ _ _ H)) as Hr.
    now rewrite ren_id in Hr.
  - split; [constructor | apply C_tru].
  - split; [constructor | apply C_fls].
  - apply R_ite; auto.
Qed.

(** * Soundness of the algorithm *)

(** The reflected variables are related to the variables. *)
Lemma R_env_vars D G : forall k sigma,
  (forall x A, nth_error G x = Some A -> nth_error D (k + x) = Some A) ->
  (forall x, sigma x = var (k + x)) ->
  R_env D G sigma (env_vars k G).
Proof.
  induction G as [|A G IH]; intros k sigma HG Hs; simpl; [exact I |].
  assert (Hk : nth_error D k = Some A).
  { rewrite <- (Nat.add_0_r k). now apply (HG 0). }
  split.
  - rewrite Hs, Nat.add_0_r. apply reflect_R; [now constructor |].
    apply conv_refl. now constructor.
  - apply IH.
    + intros x B Hx. rewrite Nat.add_succ_comm. now apply (HG (S x)).
    + intros x. rewrite Hs. now rewrite <- Nat.add_succ_comm.
Qed.

Theorem nbe_sound G t A (d : der G t A) :
  nf_ty G (nbe d) A /\ conv G t (emb_nf (nbe d)) A.
Proof.
  assert (H : R_env G G var (env_vars 0 G)).
  { apply R_env_vars; [intros x B Hx; exact Hx | reflexivity]. }
  pose proof (fundamental G t A d G var _ H) as Hf.
  rewrite subst_id in Hf. exact (reify_R _ _ _ _ Hf).
Qed.

(** Every typed term converts to an η-long β-normal form. *)
Theorem normalization G t A :
  has_type G t A -> exists n, nf_ty G n A /\ conv G t (emb_nf n) A.
Proof.
  intros Ht. destruct (typed_der _ _ _ Ht) as [d].
  exists (nbe d). apply nbe_sound.
Qed.
