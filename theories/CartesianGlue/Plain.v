(** Plain terms of C2: those all of whose [if] motives are free of Glue
    types in their type structure, and plain types and contexts, whose
    terms are plain. Part (d6a) of C2's Dec (backlog, 2026-10-23):
    until part (l2) of docs/plans/c2-plainness.md (2026-11-01),
    readback wrote a Glue type off its cofibration with placeholders
    for its partial type and equivalence, so an [if] whose motive has
    such a type was read back without them, and two terms whose motives
    differ only there read back alike although no rule makes them
    equal; the decision of term equality is stated for plain terms,
    types and contexts, until that plan lifts the hypothesis. Kan composition, the only computation that
    writes new syntax (Syntax.v's [com_pi] and the others), writes no
    [if], so plain terms evaluate to plain neutrals. Plainness is
    closed under renaming, substitution of dimensions and substitution
    by plain terms, which the gluing of the soundness half uses.

    The counterexample (finding of 2026-10-23, planning part (d6) of
    C2's Dec): with [x : Bool -> Bool] and [p : isEquiv (fun z => z)]
    in the context and [i] free, let
    [C(y) = Glue [i = 0 |-> Bool, (fun z => z, if y p p)] Bool],
    [C'(y) = Glue [i = 0 |-> Bool, (fun z => z, if (x true) p p)] Bool],
    [b = glue [i = 0 |-> true] true], [t = if_C (x true) b b] and
    [u = if_C' (x true) b b]. Both have type [C(x true)], and
    [unglue t] and [unglue u] read back alike, the motives then read as
    [TGlue (ccanon (i = 0)) TBool abort TBool], but [E_if] asks for
    [C = C'], which [glue_eq_inv] refutes. Reading a motive's partial
    type and equivalence at the faces needs [cteq] to relate the
    equivalences as elements of their types, which its Glue clause did
    not (it related their functions only) until part (l1) of that plan
    ([ceqv]); readback reads them so since part (l2).

    Source: Written here. No source treats the restriction: Sterling
    and Angiuli, Normalization for Cubical Type Theory, LICS 2021,
    arXiv 2101.11479v2, write the partial type and equivalence of a
    normal Glue type as partial elements (Fig. 7, p. 9), which C2's
    syntax of types, without systems, cannot.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.Syntax, CartesianGlue.SyntaxLaws,
    CartesianGlue.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Import Syntax SyntaxLaws Equivalences.
Import ListNotations.

(** * Types free of Glue types *)

(** A type whose type structure has no Glue type; the terms it
    mentions, which readback evaluates, may have any. *)
Fixpoint gfree (A : ty) : Prop :=
  match A with
  | TBool => True
  | TPi A B | TSigma A B => gfree A /\ gfree B
  | TPath A _ _ => gfree A
  | TGlue _ _ _ _ => False
  end.

Lemma gfree_dsubst sigma A : gfree (ty_dsubst sigma A) = gfree A.
Proof. revert sigma; induction A; intros sigma; cbn; congruence. Qed.

Lemma gfree_ren xi A : gfree (ty_ren xi A) = gfree A.
Proof. revert xi; induction A; intros xi; cbn; congruence. Qed.

Lemma gfree_subst tau A : gfree (ty_subst tau A) = gfree A.
Proof. revert tau; induction A; intros tau; cbn; congruence. Qed.

(** * Plain terms and types *)

Fixpoint plain_ty (A : ty) : Prop :=
  match A with
  | TBool => True
  | TPi A B | TSigma A B => plain_ty A /\ plain_ty B
  | TPath A a0 a1 => plain_ty A /\ plain_tm a0 /\ plain_tm a1
  | TGlue _ T f B => plain_ty T /\ plain_tm f /\ plain_ty B
  end
with plain_tm (t : tm) : Prop :=
  match t with
  | var _ | ttrue | tfalse | abort => True
  | tif C u v1 v2 => gfree C /\ plain_ty C /\ plain_tm u /\ plain_tm v1 /\ plain_tm v2
  | lam t | fst t | snd t | plam t | papp t _ => plain_tm t
  | app t u | pair t u | tsplit _ t _ u | glue _ t u | unglue _ t u =>
      plain_tm t /\ plain_tm u
  | com A _ _ _ t b => plain_ty A /\ plain_tm t /\ plain_tm b
  end.

Definition plain_ctx (Gamma : list ty) : Prop := Forall plain_ty Gamma.

Lemma plain_dsubst_all :
  (forall A sigma, plain_ty A -> plain_ty (ty_dsubst sigma A)) /\
  (forall t sigma, plain_tm t -> plain_tm (tm_dsubst sigma t)).
Proof. apply ty_tm_mut; intros; cbn in *; rewrite ?gfree_dsubst; intuition auto. Qed.

Definition plain_ty_dsubst A sigma := proj1 plain_dsubst_all A sigma.
Definition plain_tm_dsubst t sigma := proj2 plain_dsubst_all t sigma.

Lemma plain_ren_all :
  (forall A xi, plain_ty A -> plain_ty (ty_ren xi A)) /\
  (forall t xi, plain_tm t -> plain_tm (tm_ren xi t)).
Proof. apply ty_tm_mut; intros; cbn in *; rewrite ?gfree_ren; intuition auto. Qed.

Definition plain_ty_ren A xi := proj1 plain_ren_all A xi.
Definition plain_tm_ren t xi := proj2 plain_ren_all t xi.

(** A substitution all of whose terms are plain. *)
Definition plain_sub (tau : nat -> tm) : Prop := forall n, plain_tm (tau n).

Lemma plain_sub_up tau : plain_sub tau -> plain_sub (up tau).
Proof. intros H [| n]; cbn; [exact I | exact (plain_tm_ren _ _ (H n))]. Qed.

Lemma plain_sub_dlift tau : plain_sub tau -> plain_sub (dlift tau).
Proof. intros H n; exact (plain_tm_dsubst _ _ (H n)). Qed.

Lemma plain_sub_scons u tau : plain_tm u -> plain_sub tau -> plain_sub (scons u tau).
Proof. intros Hu H [| n]; [exact Hu | exact (H n)]. Qed.

Lemma plain_subst_all :
  (forall A tau, plain_sub tau -> plain_ty A -> plain_ty (ty_subst tau A)) /\
  (forall t tau, plain_sub tau -> plain_tm t -> plain_tm (tm_subst tau t)).
Proof.
  apply ty_tm_mut; intros; cbn in *; rewrite ?gfree_subst;
    intuition auto using plain_sub_up, plain_sub_dlift.
Qed.

Definition plain_ty_subst A tau := proj1 plain_subst_all A tau.
Definition plain_tm_subst t tau := proj2 plain_subst_all t tau.

Lemma plain_sub_var : plain_sub var.
Proof. intros n; exact I. Qed.

Corollary plain_ty_subst1 u C : plain_tm u -> plain_ty C -> plain_ty (ty_subst1 u C).
Proof. intros Hu HC; exact (plain_ty_subst _ _ (plain_sub_scons _ _ Hu plain_sub_var) HC). Qed.

Corollary plain_tm_subst1 u t : plain_tm u -> plain_tm t -> plain_tm (tm_subst1 u t).
Proof. intros Hu Ht; exact (plain_tm_subst _ _ (plain_sub_scons _ _ Hu plain_sub_var) Ht). Qed.

Lemma plain_ctx_dsubst sigma Gamma :
  plain_ctx Gamma -> plain_ctx (map (ty_dsubst sigma) Gamma).
Proof.
  intros H; unfold plain_ctx; apply Forall_map.
  eapply Forall_impl; [| exact H]; intros A; apply plain_ty_dsubst.
Qed.

(** The type of the equivalences between two plain types is plain. *)
Lemma plain_equiv T B : plain_ty T -> plain_ty B -> plain_ty (equiv T B).
Proof.
  intros PT PB; unfold equiv, contractible, hfiber, ty_dshift; cbn.
  repeat split; auto; repeat (apply plain_ty_ren || apply plain_ty_dsubst); assumption.
Qed.

(** * Examples *)

(** An [if] whose motive is a Glue type is not plain, though its
    motive is a plain type. *)
Example plain_if_glue a f :
  plain_tm f -> plain_ty (TGlue a TBool f TBool) /\
  ~ plain_tm (tif (TGlue a TBool f TBool) (var 0) ttrue ttrue).
Proof. intros Hf; split; [cbn; auto | cbn; tauto]. Qed.

(** An [if] at a Glue type inside a path type's endpoint is plain when
    its motive is free of Glue types. *)
Example plain_if_path :
  plain_tm (tif (TPath TBool ttrue ttrue) (var 0) (plam ttrue) (plam ttrue)).
Proof. cbn; tauto. Qed.
