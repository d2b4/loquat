(** Boolean tests of the plainness of Plain.v, for types free of Glue
    types and for plain types, terms and contexts, each with its
    specification, so that a procedure can test the hypotheses of
    plainness under which C3's decisions are stated. Part (d8d) of C3's
    Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's [PlainDec.v] (CartesianGlue),
    with the circle, [base], [loop] and [s1ind], which is written here
    after the Stdlib's [forallb_forall] (List).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Plain, CartesianCircle.Syntax,
    CartesianCircle.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianCircle Require Import Syntax SyntaxLaws Plain.
Import ListNotations.

(** * Types free of Glue types *)

Fixpoint gfreeb (A : ty) : bool :=
  match A with
  | TBool | TS1 => true
  | TPi A B | TSigma A B => gfreeb A && gfreeb B
  | TPath A _ _ => gfreeb A
  | TGlue _ _ _ _ => false
  end.

Lemma gfreeb_spec A : gfreeb A = true <-> gfree A.
Proof.
  induction A; cbn; rewrite ?andb_true_iff; intuition (auto; discriminate).
Qed.

(** * Plain types and terms *)

Fixpoint plain_tyb (A : ty) : bool :=
  match A with
  | TBool | TS1 => true
  | TPi A B | TSigma A B => plain_tyb A && plain_tyb B
  | TPath A a0 a1 => plain_tyb A && plain_tmb a0 && plain_tmb a1
  | TGlue _ T f B => plain_tyb T && plain_tmb f && plain_tyb B
  end
with plain_tmb (t : tm) : bool :=
  match t with
  | var _ | ttrue | tfalse | abort | tbase | tloop _ => true
  | tif C u v1 v2 | s1ind C u v1 v2 =>
      gfreeb C && plain_tyb C && plain_tmb u && plain_tmb v1 && plain_tmb v2
  | lam t | fst t | snd t | plam t | papp t _ => plain_tmb t
  | app t u | pair t u | tsplit _ t _ u | glue _ t u | unglue _ t u =>
      plain_tmb t && plain_tmb u
  | com A _ _ _ t b => plain_tyb A && plain_tmb t && plain_tmb b
  end.

Lemma plainb_spec_all :
  (forall A, plain_tyb A = true <-> plain_ty A) /\
  (forall t, plain_tmb t = true <-> plain_tm t).
Proof.
  apply ty_tm_mut; intros; cbn; rewrite ?andb_true_iff, ?gfreeb_spec; intuition auto.
Qed.

Definition plain_tyb_spec A := proj1 plainb_spec_all A.
Definition plain_tmb_spec t := proj2 plainb_spec_all t.

(** * Plain contexts *)

Definition plain_ctxb (Gamma : list ty) : bool := forallb plain_tyb Gamma.

Lemma plain_ctxb_spec Gamma : plain_ctxb Gamma = true <-> plain_ctx Gamma.
Proof.
  unfold plain_ctxb, plain_ctx; rewrite forallb_forall, Forall_forall.
  split; intros H A HA; apply plain_tyb_spec; auto.
Qed.

(** * Examples *)

(** An [if] whose motive is a Glue type is not plain. *)
Example plain_tmb_glue_motive phi :
  plain_tmb (tif (TGlue phi TBool abort TBool) ttrue ttrue ttrue) = false.
Proof. reflexivity. Qed.

(** An [s1ind] into the circle is plain. *)
Example plain_tmb_s1ind :
  plain_tmb (s1ind TS1 tbase (tloop (dvar 0)) (var 0)) = true.
Proof. reflexivity. Qed.
