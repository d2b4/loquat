(** Laws that the uniqueness of C3's normal forms as a relation
    (NfOfUnique.v) and equality from the instances at a system's faces
    (SysFaces.v) read: what a system's entries need of the cofibrations
    they are written with and of the unifiers of their faces, and that
    a [glue]'s part and a stuck composition's tube have it
    ([sys_ok_glue], [sys_ok_tube]); a variable has one type in a
    context, the disjunction of a list of equations determines the
    list, and instances of equal families at equal terms are equal.
    Part (d6b) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following the sections of C2's
    Representatives.v and Uniqueness.v (CartesianGlue) that its
    SysFaces.v and NfOfUnique.v read. Departure: C2's representatives
    of readings and their uniqueness, off C2's route since its normal
    forms became a relation (decisions.md, 2026-10-23, "normal forms
    as a relation"), are not restated; only these laws are.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.SyntaxLaws,
    CartesianCircle.TypingInversion, CartesianCircle.CofStability,
    CartesianCircle.Restriction, CartesianCircle.Injectivity,
    CartesianCircle.Presupposition, CartesianCircle.Functionality,
    CartesianInterval.Faces, CartesianInterval.Unifiers,
    CartesianInterval.Decision, CartesianInterval.Stability,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Unifiers Decision Stability.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Import SyntaxLaws TypingInversion CofStability Restriction
  Injectivity Presupposition Functionality.
Import ListNotations.

(** * The unifiers of systems *)

(** What a system's entries need of [k] and [u]: at a proper equation,
    [u e] is a unifier entailed by [e] written by [k], at which that
    cofibration holds; and [e] written by [k] entails the disjunction
    of a list it is in, written by [k]. *)
Definition sys_ok (k : cof -> cof) (u : eqn -> nat -> dim) : Prop :=
  (forall e, proper e = true ->
     Unify.entails_unifier [k (eqc e)] (u e) /\ Instances.sat (u e) [k (eqc e)]) /\
  (forall e es, In e es -> entails [k (eqc e)] (k (disj es))).

Lemma eqc_disj e es : In e es -> entails [eqc e] (disj es).
Proof.
  intros He; apply entails_complete; intros sigma Hs.
  apply sat_disj; exists e; split; [exact He | exact (Hs _ (or_introl eq_refl))].
Qed.

Lemma face_mgu_inst e : proper e = true -> Instances.sat (face_mgu e) [eqc e].
Proof.
  intros He c [<- | []]; apply entails_complete; intros sigma _.
  apply sat_csubst; pose proof (face_mgu_sat e He) as Hs; unfold eqc in *; cbn in *.
  now rewrite <- !dsubst_comp, Hs.
Qed.

Lemma sys_ok_glue : sys_ok (fun c => c) face_mgu.
Proof.
  split; [| exact eqc_disj]; intros e He; split; [| exact (face_mgu_inst e He)].
  intros k; apply entails_complete; intros sigma Hs.
  exact (eq_sym (face_mgu_factor e _ He (Hs _ (or_introl eq_refl)) k)).
Qed.

Lemma sys_ok_tube : sys_ok cshift (fun e => dup (face_mgu e)).
Proof.
  split.
  - intros e He; split.
    + intros k; apply entails_complete; intros sigma Hs.
      specialize (Hs _ (or_introl eq_refl)); apply sat_csubst in Hs.
      destruct k as [|k]; cbn; [reflexivity |].
      rewrite dsubst_comp; exact (eq_sym (face_mgu_factor e _ He Hs k)).
    + exact (Instances.sat_up _ _ (face_mgu_inst e He)).
  - intros e es He; exact (entails_shift _ _ (eqc_disj e es He)).
Qed.

(** * Contexts, lists of equations and families *)

Lemma in_ctx_fun Gamma n A B : in_ctx Gamma n A -> in_ctx Gamma n B -> A = B.
Proof.
  intros H; revert B; induction H as [| Gamma n A C H IH]; intros B' H'; inversion H'; subst;
    [reflexivity |]; now rewrite (IH _ ltac:(eassumption)).
Qed.

Lemma disj_inj es es' : disj es = disj es' -> es = es'.
Proof.
  revert es'; induction es as [| [r s] es IH]; intros [| [r' s'] es'] H; cbn in H;
    try discriminate; [reflexivity |].
  injection H as -> -> H; now rewrite (IH _ H).
Qed.

(** An equality of instances of two equal families at equal terms. *)
Lemma ty_eq_subst1_both phi Gamma A B B' u u' :
  ty_eq phi (A :: Gamma) B B' -> tm_eq phi Gamma u u' A ->
  ty_eq phi Gamma (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  intros EB Eu; pose proof (tm_eq_has_ty _ _ _ _ _ Eu) as [Hu Hu'].
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  apply (TE_trans _ _ _ (ty_subst1 u' B)).
  - exact (ty_eq_subst1_arg _ _ _ _ _ _ HG (proj1 (ty_eq_wf_ty _ _ _ _ EB)) Hu Eu).
  - exact (ty_eq_subst1 _ _ _ _ _ _ HG EB Hu').
Qed.
