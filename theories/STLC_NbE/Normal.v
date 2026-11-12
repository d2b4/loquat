(** Normal and neutral terms of the simply typed λ-calculus with
    booleans, as a syntax of their own: their renaming, their embedding
    into terms, and the typing judgment of η-long β-normal forms.

    Source: Written here, following the normal and neutral forms of
    Berger and Schwichtenberg (An Inverse of the Evaluation Functional
    for Typed λ-calculus, LICS 1991) and Abel (Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU Munich, 2013, chapter 2, Figure 2.3, p. 11). The
    thesis's chapter is for System T, whose neutrals include a recursor
    stuck on a neutral and whose normal forms are neutral only at the
    natural numbers; here are the booleans and a conditional instead. A
    neutral term is a variable applied to normal forms, or a conditional
    stuck on a neutral; a normal form is neutral only at the boolean
    type.

    System: STLC_NbE. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC Require Import Syntax Typing Substitution.
Import ListNotations.

(** * Neutral and normal terms *)

Inductive ne : Type :=
| NVar : nat -> ne
| NApp : ne -> nf -> ne
| NIte : ne -> nf -> nf -> ne
with nf : Type :=
| NNe : ne -> nf
| NLam : ty -> nf -> nf
| NTru : nf
| NFls : nf.

Scheme ne_mut := Induction for ne Sort Prop
  with nf_mut := Induction for nf Sort Prop.
Combined Scheme ne_nf_mut from ne_mut, nf_mut.

(** * Embedding into terms *)

Fixpoint emb_ne (n : ne) : tm :=
  match n with
  | NVar x => var x
  | NApp n m => app (emb_ne n) (emb_nf m)
  | NIte n m k => ite (emb_ne n) (emb_nf m) (emb_nf k)
  end
with emb_nf (m : nf) : tm :=
  match m with
  | NNe n => emb_ne n
  | NLam A m => lam A (emb_nf m)
  | NTru => tru
  | NFls => fls
  end.

(** * Renaming *)

Fixpoint ren_ne (xi : nat -> nat) (n : ne) : ne :=
  match n with
  | NVar x => NVar (xi x)
  | NApp n m => NApp (ren_ne xi n) (ren_nf xi m)
  | NIte n m k => NIte (ren_ne xi n) (ren_nf xi m) (ren_nf xi k)
  end
with ren_nf (xi : nat -> nat) (m : nf) : nf :=
  match m with
  | NNe n => NNe (ren_ne xi n)
  | NLam A m => NLam A (ren_nf (up_ren xi) m)
  | NTru => NTru
  | NFls => NFls
  end.

(** Embedding commutes with renaming. *)
Lemma emb_ren :
  (forall n xi, emb_ne (ren_ne xi n) = ren xi (emb_ne n)) /\
  (forall m xi, emb_nf (ren_nf xi m) = ren xi (emb_nf m)).
Proof.
  apply ne_nf_mut; intros; simpl; f_equal; auto.
Qed.

Lemma emb_ne_ren n xi : emb_ne (ren_ne xi n) = ren xi (emb_ne n).
Proof. apply emb_ren. Qed.

Lemma emb_nf_ren m xi : emb_nf (ren_nf xi m) = ren xi (emb_nf m).
Proof. apply emb_ren. Qed.

(** * η-long β-normal forms *)

(** [ne_ty G n A] and [nf_ty G m A]: [n] is a neutral and [m] a normal
    form of type [A] in [G]. A neutral is a normal form only at
    [TBool], so normal forms of function type are abstractions: they
    are η-long. *)
Inductive ne_ty (G : ctx) : ne -> ty -> Prop :=
| NT_var x A :
    nth_error G x = Some A ->
    ne_ty G (NVar x) A
| NT_app A B n m :
    ne_ty G n (TArr A B) ->
    nf_ty G m A ->
    ne_ty G (NApp n m) B
| NT_ite A n m k :
    ne_ty G n TBool ->
    nf_ty G m A ->
    nf_ty G k A ->
    ne_ty G (NIte n m k) A
with nf_ty (G : ctx) : nf -> ty -> Prop :=
| NT_ne n :
    ne_ty G n TBool ->
    nf_ty G (NNe n) TBool
| NT_lam A B m :
    nf_ty (A :: G) m B ->
    nf_ty G (NLam A m) (TArr A B)
| NT_tru :
    nf_ty G NTru TBool
| NT_fls :
    nf_ty G NFls TBool.

Scheme ne_ty_mut := Induction for ne_ty Sort Prop
  with nf_ty_mut := Induction for nf_ty Sort Prop.
Combined Scheme ne_nf_ty_mut from ne_ty_mut, nf_ty_mut.

(** The η-long form of a variable of type [TBool -> TBool]. *)
Example nf_ty_example :
  nf_ty [TArr TBool TBool]
    (NLam TBool (NNe (NApp (NVar 1) (NNe (NVar 0)))))
    (TArr TBool TBool).
Proof. repeat econstructor. Qed.

(** The variable itself is neutral but not a normal form. *)
Example nf_ty_not_eta :
  ~ nf_ty [TArr TBool TBool] (NNe (NVar 0)) (TArr TBool TBool).
Proof. inversion 1. Qed.

(** Normal forms are typed terms. *)
Lemma nf_ty_typed G :
  (forall n A, ne_ty G n A -> has_type G (emb_ne n) A) /\
  (forall m A, nf_ty G m A -> has_type G (emb_nf m) A).
Proof.
  apply (ne_nf_ty_mut (fun G n A _ => has_type G (emb_ne n) A)
                      (fun G m A _ => has_type G (emb_nf m) A));
    intros; simpl; first [assumption | econstructor; eauto].
Qed.

(** * Renaming normal forms *)

Lemma nf_ty_ren_mut G :
  (forall n A, ne_ty G n A ->
     forall D xi, ren_ok G D xi -> ne_ty D (ren_ne xi n) A) /\
  (forall m A, nf_ty G m A ->
     forall D xi, ren_ok G D xi -> nf_ty D (ren_nf xi m) A).
Proof.
  apply (ne_nf_ty_mut
           (fun G n A _ => forall D xi, ren_ok G D xi -> ne_ty D (ren_ne xi n) A)
           (fun G m A _ => forall D xi, ren_ok G D xi -> nf_ty D (ren_nf xi m) A));
    intros; simpl; econstructor; eauto using ren_ok_up.
Qed.

Lemma ne_ty_ren G n A D xi :
  ne_ty G n A -> ren_ok G D xi -> ne_ty D (ren_ne xi n) A.
Proof. intros; eapply nf_ty_ren_mut; eauto. Qed.

Lemma nf_ty_ren G m A D xi :
  nf_ty G m A -> ren_ok G D xi -> nf_ty D (ren_nf xi m) A.
Proof. intros; eapply nf_ty_ren_mut; eauto. Qed.
