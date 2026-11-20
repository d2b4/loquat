(** Π's case of the fundamental lemma of the feature pilot at stage 1,
    stated over the model as a parameter. A model gives the five
    semantic judgments, under a context of cofibrations and a context
    of types like the syntactic ones, and the laws of the base that Π's
    case reads: an equality of terms types its left side, a type's
    family stays valid at the substitution of a valid term and in a
    context whose last entry is replaced by an equal type. Π's model
    gives its semantic rules. The motives are C5's: a context and a type
    are valid, a typing and an equality of terms hold with their type
    valid, an equality of types holds with both sides valid. Each case
    takes the motives of a rule's premises to its conclusion's.
    C5's semantic judgments hold at every substitution of dimensions,
    with a Kan predicate at an equality of types, and its motive of a
    typing carries the premises other formers read; a model here may
    build these into its judgments, and Π reads none of the premises.

    Source: Written here, following C5's [NbeFundamental.v] (its cases
    at Π's rules), [NbeFundMotive.v] (the motives), [NbeFundTyEq.v]
    ([cv_tyeq_pi]) and [NbeValidDeep.v] ([cv_ty_pi], [cv_ty_pi_inv])
    (CartesianTarget), and Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.9 (Π types, p. 445). Part (p4) of the reuse
    plan, version (iii): one syntax indexed by a feature record;
    the model and Π's model are records, and Π's rules take its guard.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureIndexed Require Export Typing.
Import ListNotations Ops.

(** In a module of its own, since version (i)'s and (ii)'s modules
    state lemmas of the same names. *)
Module IndexFund.

(** * The model

    In a module of its own, since the section of Π's case names its
    judgments by notations at the model. *)

Module Model.
Section Model.
Context (F : Features).
Local Notation ty := (ty F).
Local Notation tm := (tm F).
Local Notation var := (var F).
Local Notation cof := (fcof F).
Local Notation Pi := (On (has_pi F)).
Local Notation TPi := (TPi F).
Local Notation lam := (lam F).
Local Notation app := (app F).

Record BaseModel := {
  sctx : list cof -> list ty -> Prop;
  sty : list cof -> list ty -> ty -> Prop;
  shas : list cof -> list ty -> tm -> ty -> Prop;
  steq : list cof -> list ty -> ty -> ty -> Prop;
  stmeq : list cof -> list ty -> tm -> tm -> ty -> Prop;
  stmeq_l : forall phi Gamma t u A,
      stmeq phi Gamma t u A -> shas phi Gamma t A;
  sty_subst1 : forall phi Gamma A B u,
      shas phi Gamma u A -> sty phi (A :: Gamma) B -> sty phi Gamma (ty_subst1 u B);
  sty_ctx_conv : forall phi Gamma A A' B,
      steq phi Gamma A A' -> sty phi (A :: Gamma) B -> sty phi (A' :: Gamma) B }.

Context (M : BaseModel).

Record PiModel := {
  sty_pi : forall (gp : Pi) phi Gamma A B,
      sty M phi Gamma A -> sty M phi (A :: Gamma) B -> sty M phi Gamma (TPi gp A B);
  sty_pi_inv : forall (gp : Pi) phi Gamma A B,
      sty M phi Gamma (TPi gp A B) -> sty M phi Gamma A /\ sty M phi (A :: Gamma) B;
  steq_pi : forall (gp : Pi) phi Gamma A A' B B',
      steq M phi Gamma A A' -> steq M phi (A :: Gamma) B B' ->
      steq M phi Gamma (TPi gp A B) (TPi gp A' B');
  shas_lam : forall (gp : Pi) phi Gamma A B t,
      sty M phi Gamma A -> sty M phi (A :: Gamma) B -> shas M phi (A :: Gamma) t B ->
      shas M phi Gamma (lam gp t) (TPi gp A B);
  shas_app : forall (gp : Pi) phi Gamma A B t u,
      sty M phi (A :: Gamma) B -> shas M phi Gamma t (TPi gp A B) -> shas M phi Gamma u A ->
      shas M phi Gamma (app gp t u) (ty_subst1 u B);
  stmeq_lam : forall (gp : Pi) phi Gamma A B t t',
      sty M phi Gamma A -> sty M phi (A :: Gamma) B -> stmeq M phi (A :: Gamma) t t' B ->
      stmeq M phi Gamma (lam gp t) (lam gp t') (TPi gp A B);
  stmeq_app : forall (gp : Pi) phi Gamma A B t t' u u',
      sty M phi (A :: Gamma) B -> stmeq M phi Gamma t t' (TPi gp A B) ->
      stmeq M phi Gamma u u' A ->
      stmeq M phi Gamma (app gp t u) (app gp t' u') (ty_subst1 u B);
  stmeq_beta : forall (gp : Pi) phi Gamma A B t u,
      sty M phi Gamma A -> sty M phi (A :: Gamma) B -> shas M phi (A :: Gamma) t B ->
      shas M phi Gamma u A ->
      stmeq M phi Gamma (app gp (lam gp t) u) (tm_subst1 u t) (ty_subst1 u B);
  stmeq_eta : forall (gp : Pi) phi Gamma A B t,
      sty M phi Gamma A -> sty M phi (A :: Gamma) B -> shas M phi Gamma t (TPi gp A B) ->
      stmeq M phi Gamma t (lam gp (app gp (tm_ren S t) (var 0))) (TPi gp A B) }.

(** * The motives *)

Definition fv_has phi Gamma t A := shas M phi Gamma t A /\ sty M phi Gamma A.
Definition fv_tyeq phi Gamma A A1 :=
  steq M phi Gamma A A1 /\ sty M phi Gamma A /\ sty M phi Gamma A1.
Definition fv_tmeq phi Gamma t u A := stmeq M phi Gamma t u A /\ sty M phi Gamma A.
End Model.
End Model.
Import Model.

(** * Π's case *)

Section PiFund.
Context {F : Features} (M : BaseModel F) (PM : PiModel F M).
Local Notation Pi := (On (has_pi F)).
Local Notation var := (var F).
Local Notation TPi := (TPi F).
Local Notation lam := (lam F).
Local Notation app := (app F).
Local Notation sty := (sty F M).
Local Notation shas := (shas F M).
Local Notation steq := (steq F M).
Local Notation stmeq := (stmeq F M).
Local Notation fv_has := (fv_has F M).
Local Notation fv_tyeq := (fv_tyeq F M).
Local Notation fv_tmeq := (fv_tmeq F M).

Lemma fund_W_pi (gp : Pi) phi Gamma A B0 :
  sty phi Gamma A -> sty phi (A :: Gamma) B0 -> sty phi Gamma (TPi gp A B0).
Proof. exact (sty_pi F M PM gp phi Gamma A B0). Qed.
Lemma fund_T_lam (gp : Pi) phi Gamma A B0 t :
  sty phi Gamma A -> sty phi (A :: Gamma) B0 -> fv_has phi (A :: Gamma) t B0 ->
  fv_has phi Gamma (lam gp t) (TPi gp A B0).
Proof.
  intros HA HB [Ht _]; split.
  - exact (shas_lam F M PM gp _ _ _ _ _ HA HB Ht).
  - exact (sty_pi F M PM gp _ _ _ _ HA HB).
Qed.
Lemma fund_T_app (gp : Pi) phi Gamma A B0 t u :
  fv_has phi Gamma t (TPi gp A B0) -> fv_has phi Gamma u A ->
  fv_has phi Gamma (app gp t u) (ty_subst1 u B0).
Proof.
  intros [Ht KP] [Hu _]; destruct (sty_pi_inv F M PM gp _ _ _ _ KP) as [_ KB]; split.
  - exact (shas_app F M PM gp _ _ _ _ _ _ KB Ht Hu).
  - exact (sty_subst1 F M _ _ _ _ _ Hu KB).
Qed.
Lemma fund_TE_pi (gp : Pi) phi Gamma A A' B0 B0' :
  sty phi Gamma A -> fv_tyeq phi Gamma A A' -> fv_tyeq phi (A :: Gamma) B0 B0' ->
  fv_tyeq phi Gamma (TPi gp A B0) (TPi gp A' B0').
Proof.
  intros _ (HA & LA & RA) (HB & LB & RB); split; [exact (steq_pi F M PM gp _ _ _ _ _ _ HA HB) |].
  split; [exact (sty_pi F M PM gp _ _ _ _ LA LB) |].
  exact (sty_pi F M PM gp _ _ _ _ RA (sty_ctx_conv F M _ _ _ _ _ HA RB)).
Qed.
Lemma fund_E_lam (gp : Pi) phi Gamma A B0 t t' :
  sty phi Gamma A -> fv_tmeq phi (A :: Gamma) t t' B0 ->
  fv_tmeq phi Gamma (lam gp t) (lam gp t') (TPi gp A B0).
Proof.
  intros HA [Ht KB]; split.
  - exact (stmeq_lam F M PM gp _ _ _ _ _ _ HA KB Ht).
  - exact (sty_pi F M PM gp _ _ _ _ HA KB).
Qed.
Lemma fund_E_app (gp : Pi) phi Gamma A B0 t t' u u' :
  fv_tmeq phi Gamma t t' (TPi gp A B0) -> fv_tmeq phi Gamma u u' A ->
  fv_tmeq phi Gamma (app gp t u) (app gp t' u') (ty_subst1 u B0).
Proof.
  intros [Ht KP] [Hu _]; destruct (sty_pi_inv F M PM gp _ _ _ _ KP) as [_ KB]; split.
  - exact (stmeq_app F M PM gp _ _ _ _ _ _ _ _ KB Ht Hu).
  - exact (sty_subst1 F M _ _ _ _ _ (stmeq_l F M _ _ _ _ _ Hu) KB).
Qed.
Lemma fund_E_app_beta (gp : Pi) phi Gamma A B0 t u :
  sty phi Gamma A -> fv_has phi (A :: Gamma) t B0 -> fv_has phi Gamma u A ->
  fv_tmeq phi Gamma (app gp (lam gp t) u) (tm_subst1 u t) (ty_subst1 u B0).
Proof.
  intros HA [Ht KB] [Hu _]; split.
  - exact (stmeq_beta F M PM gp _ _ _ _ _ _ HA KB Ht Hu).
  - exact (sty_subst1 F M _ _ _ _ _ Hu KB).
Qed.
Lemma fund_E_lam_eta (gp : Pi) phi Gamma A B0 t :
  fv_has phi Gamma t (TPi gp A B0) ->
  fv_tmeq phi Gamma t (lam gp (app gp (tm_ren S t) (var 0))) (TPi gp A B0).
Proof.
  intros [Ht KP]; destruct (sty_pi_inv F M PM gp _ _ _ _ KP) as [KA KB].
  split; [exact (stmeq_eta F M PM gp _ _ _ _ _ KA KB Ht) | exact KP].
Qed.
End PiFund.

End IndexFund.
