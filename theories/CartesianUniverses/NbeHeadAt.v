(** The head of a type under hypotheses ([ty_head_at]: Glue types
    whose cofibration [φ] entails are stripped) and the equality of two
    types at every substitution of dimensions ([csv]) in C4's
    completeness model, for the validity of a pair (NbeKanValid.v) and
    the Kan predicate at every valid line (C4's Norm, part (n3d8g7b1),
    docs/plans/c4-norm.md). [csv] is an equivalence, monotone in [φ];
    a valid Glue type whose cofibration [φ] entails is its [T], and a
    valid type is its head.

    Source: Written here, following C3's NbeKanValid.v
    (CartesianCircle), whose first two sections it restates; split from
    C4's NbeKanValid.v by subject, to keep that file within the line
    guideline. C3's file follows C2's NbeKanValid.v (CartesianGlue), for
    the Glue types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (p. 448), read in the completeness model of NbePer.v
    at judgment level (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemGlueTy,
    CartesianUniverses.ContextLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeSemGlueTy.
From Loquat.CartesianUniverses Require Import ContextLaws.
Import ListNotations.

(** * The head under hypotheses *)

(** [ty_head_at φ A]: [A] with the Glue types whose cofibration [φ]
    entails stripped. *)
Fixpoint ty_head_at (phi : list cof) (A : ty) : ty :=
  match A with
  | TGlue a T _ _ => if decide phi a then ty_head_at phi T else A
  | _ => A
  end.

(** A Glue type along [0 = 0] is stripped under no hypotheses, one
    along a line's end only where that end is assumed; a decoding is
    its own head. *)
Example ty_head_at_refl f : ty_head_at [] (TGlue (ceq d0 d0) (TU 0) f TBool) = TU 0.
Proof. reflexivity. Qed.

Example ty_head_at_end f t :
  ty_head_at [] (TGlue (ceq (dvar 0) d0) (TEl t) f TBool) = TGlue (ceq (dvar 0) d0) (TEl t) f TBool /\
  ty_head_at [ceq (dvar 0) d0] (TGlue (ceq (dvar 0) d0) (TEl t) f TBool) = TEl t.
Proof. split; reflexivity. Qed.

(** Stronger hypotheses strip what weaker ones strip. *)
Lemma ty_head_at_le psi phi A : cof_le psi phi ->
  ty_head_at psi (ty_head_at phi A) = ty_head_at psi A.
Proof.
  intros Hle; induction A as [| | | | a T IHT f B _ | | |]; cbn [ty_head_at]; try reflexivity.
  destruct (decide phi a) eqn:Ha; [| reflexivity].
  rewrite IHT, (decide_complete _ _ (entails_le _ _ _ (decide_sound _ _ Ha) Hle)); reflexivity.
Qed.

(** * Equality at every substitution of dimensions *)

Definition csv (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').

Lemma csv_sym phi Gamma A A' : csv phi Gamma A A' -> csv phi Gamma A' A.
Proof. intros H zeta; exact (csem_ty_sym _ _ _ _ (H zeta)). Qed.

Lemma csv_trans phi Gamma A A' A'' : csv phi Gamma A A' -> csv phi Gamma A' A'' -> csv phi Gamma A A''.
Proof. intros H H' zeta; exact (csem_ty_trans _ _ _ _ _ (H zeta) (H' zeta)). Qed.

Lemma csv_wf_l phi Gamma A A' : csv phi Gamma A A' -> csv phi Gamma A A.
Proof. intros H zeta; exact (csem_ty_wf_l _ _ _ _ (H zeta)). Qed.

Lemma csv_wf_r phi Gamma A A' : csv phi Gamma A A' -> csv phi Gamma A' A'.
Proof. intros H zeta; exact (csem_ty_wf_r _ _ _ _ (H zeta)). Qed.

Lemma csv_le psi phi Gamma A A' : cof_le psi phi -> csv phi Gamma A A' -> csv psi Gamma A A'.
Proof. intros Hle H zeta; exact (csem_ty_le _ _ _ _ _ (cof_le_csubst _ _ zeta Hle) (H zeta)). Qed.

(** A valid Glue type whose cofibration [φ] entails is its [T]. *)
Lemma csv_glue_face phi Gamma a T f B : csv phi Gamma (TGlue a T f B) (TGlue a T f B) ->
  entails phi a -> csv phi Gamma (TGlue a T f B) T.
Proof.
  intros H Ha zeta; specialize (H zeta); cbn [ty_dsubst] in H |- *.
  exact (csem_ty_glue_face _ _ _ _ _ _ H (entails_subst _ _ Ha zeta)).
Qed.

(** A valid type is its head. *)
Lemma csv_head phi Gamma A : csv phi Gamma A A -> csv phi Gamma A (ty_head_at phi A).
Proof.
  induction A as [| | | | a T IHT f B _ | | |]; cbn [ty_head_at]; try exact (fun H => H).
  intros H; destruct (decide phi a) eqn:Ha; [| exact H].
  pose proof (csv_glue_face _ _ _ _ _ _ H (decide_sound _ _ Ha)) as HF.
  exact (csv_trans _ _ _ _ _ HF (IHT (csv_wf_r _ _ _ _ HF))).
Qed.
