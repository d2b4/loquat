(** The Kripke logical relation between terms and semantic values that
    proves normalization by evaluation sound: related terms are
    convertible to the reification of their value, which is an η-long
    β-normal form.

    Source: Written here, following the glueing relation of Altenkirch,
    Hofmann and Streicher (Categorical Reconstruction of a Reduction
    Free Normalization Proof, CTCS 1995, LNCS 953) in the syntactic form
    of Abel (Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU Munich, 2013, chapter 2):
    the relation is closed under renaming and conversion, and reflection
    and reification preserve it, by induction on types. The thesis's
    relation (§2.6, p. 15) is for System T, with natural numbers, and
    quantifies over extensions of the context, its values built from
    liftable neutrals (§2.5); here the base type is the booleans, a
    function is related at every renaming, and a boolean term converts
    to its value's normal form in its own context, closure under
    renaming being a lemma ([R_ren]).

    System: STLC_NbE. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC Require Import Syntax Sigma Typing Substitution.
From Loquat.STLC_NbE Require Import
  Sigma Conversion ConvStability Normal Semantics.
Import ListNotations.

(** * The relation *)

(** [R A D t a]: in context [D], the term [t] of type [A] is related to
    the value [a]. A boolean term converts to the normal form of its
    value; a function term sends related arguments, in any context its
    own renames into, to related results. *)
Fixpoint R (A : ty) (D : ctx) (t : tm) : sem A -> Prop :=
  match A with
  | TBool => fun b =>
      nf_ty D (reify TBool b) TBool /\
      conv D t (emb_nf (reify TBool b)) TBool
  | TArr A B => fun f =>
      has_type D t (TArr A B) /\
      forall E xi u a, ren_ok D E xi -> R A E u a ->
        R B E (app (ren xi t) u) (f xi a)
  end.

Lemma R_typed A D t a : R A D t a -> has_type D t A.
Proof.
  destruct A; simpl.
  - intros [_ H]. exact (proj1 (conv_typed _ _ _ _ H)).
  - tauto.
Qed.

(** * Closure under renaming and conversion *)

Lemma reify_bool_ren xi b :
  reify TBool (sem_ren TBool xi b) = ren_nf xi (reify TBool b).
Proof. now destruct b. Qed.

Lemma ren_ok_comp G D E xi zeta :
  ren_ok G D xi -> ren_ok D E zeta -> ren_ok G E (fun x => zeta (xi x)).
Proof. intros H1 H2 x A Hx. auto. Qed.

Lemma R_ren A D E xi t a :
  R A D t a -> ren_ok D E xi -> R A E (ren xi t) (sem_ren A xi a).
Proof.
  destruct A as [|A B]; cbn [R].
  - intros [Hn Hc] Hxi. rewrite reify_bool_ren, emb_nf_ren. split.
    + eapply nf_ty_ren; eassumption.
    + eapply conv_ren; eassumption.
  - intros [Ht Hf] Hxi. split; [eapply typing_ren; eassumption |].
    intros E' zeta u a' Hzeta Hu. rewrite ren_ren.
    apply Hf; [eapply ren_ok_comp |]; eassumption.
Qed.

Lemma R_conv A : forall D t t' a, conv D t t' A -> R A D t' a -> R A D t a.
Proof.
  induction A as [|A _ B IHB]; simpl.
  - intros D t t' a Hc [Hn Hc']. split; [exact Hn | eapply C_trans; eassumption].
  - intros D t t' f Hc [_ Hf]. split; [exact (proj1 (conv_typed _ _ _ _ Hc)) |].
    intros E xi u a Hxi Hu. eapply IHB; [| apply Hf; eassumption].
    econstructor; [eapply conv_ren; eassumption |].
    apply conv_refl. eapply R_typed; eassumption.
Qed.

(** * Reflection and reification *)

(** Reflection sends a neutral to a value related to every term that
    converts to it; reification sends a related value to an η-long
    normal form the term converts to. *)
Lemma reflect_reify A :
  (forall D t n, ne_ty D n A -> conv D t (emb_ne n) A ->
     R A D t (reflect A n)) /\
  (forall D t a, R A D t a ->
     nf_ty D (reify A a) A /\ conv D t (emb_nf (reify A a)) A).
Proof.
  induction A as [|A [IHrA IHqA] B [IHrB IHqB]]; simpl; split.
  - intros D t n Hn Hc. split; [now constructor | exact Hc].
  - tauto.
  - intros D t n Hn Hc. split; [exact (proj1 (conv_typed _ _ _ _ Hc)) |].
    intros E xi u a Hxi Hu. destruct (IHqA _ _ _ Hu) as [Hm Hcu].
    apply IHrB.
    + econstructor; [eapply ne_ty_ren |]; eassumption.
    + simpl. rewrite emb_ne_ren.
      econstructor; [eapply conv_ren |]; eassumption.
  - intros D t f [Ht Hf].
    assert (H0 : R A (A :: D) (var 0) (reflect A (NVar 0))).
    { apply IHrA; [now constructor |]. apply conv_refl. now constructor. }
    destruct (IHqB _ _ _ (Hf _ _ _ _ (ren_ok_shift D A) H0)) as [Hm Hc].
    split; [now constructor |].
    eapply C_trans; [apply C_eta; exact Ht |].
    simpl. now constructor.
Qed.

Lemma reflect_R A D t n :
  ne_ty D n A -> conv D t (emb_ne n) A -> R A D t (reflect A n).
Proof. apply reflect_reify. Qed.

Lemma reify_R A D t a :
  R A D t a -> nf_ty D (reify A a) A /\ conv D t (emb_nf (reify A a)) A.
Proof. apply reflect_reify. Qed.

(** * The conditional *)

Lemma R_ite A D c t e b x y :
  R TBool D c b -> R A D t x -> R A D e y ->
  R A D (ite c t e) (sem_ite A b x y).
Proof.
  intros [Hn Hc] Ht He.
  pose proof (R_typed _ _ _ _ Ht) as Tt.
  pose proof (R_typed _ _ _ _ He) as Te.
  destruct b as [| |n]; simpl in *.
  - eapply R_conv; [| exact Ht].
    eapply C_trans; [apply C_ite; [exact Hc | apply conv_refl ..]; assumption |].
    now apply C_ite_tru.
  - eapply R_conv; [| exact He].
    eapply C_trans; [apply C_ite; [exact Hc | apply conv_refl ..]; assumption |].
    now apply C_ite_fls.
  - inversion Hn; subst.
    destruct (reify_R _ _ _ _ Ht) as [Hmt Hct].
    destruct (reify_R _ _ _ _ He) as [Hme Hce].
    apply reflect_R; [now constructor |].
    simpl. now apply C_ite.
Qed.
