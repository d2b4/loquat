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
    plan, version (ii): one module type per former.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Typing.

(** * The model *)

Module Type BaseModel (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B).
  Parameter Inline sctx : list cof -> list ty -> Prop.
  Parameter Inline sty : list cof -> list ty -> ty -> Prop.
  Parameter Inline shas : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline steq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline stmeq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline stmeq_l : forall phi Gamma t u A,
    stmeq phi Gamma t u A -> shas phi Gamma t A.
  Parameter Inline sty_subst1 : forall phi Gamma A B u,
    shas phi Gamma u A -> sty phi (A :: Gamma) B -> sty phi Gamma (ty_subst1 u B).
  Parameter Inline sty_ctx_conv : forall phi Gamma A A' B,
    steq phi Gamma A A' -> sty phi (A :: Gamma) B -> sty phi (A' :: Gamma) B.
End BaseModel.

Module Type PiModel (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import M : BaseModel I D B BD) (Import P : PiSyntax I B).
  Parameter Inline sty_pi : forall phi Gamma A B,
    sty phi Gamma A -> sty phi (A :: Gamma) B -> sty phi Gamma (TPi A B).
  Parameter Inline sty_pi_inv : forall phi Gamma A B,
    sty phi Gamma (TPi A B) -> sty phi Gamma A /\ sty phi (A :: Gamma) B.
  Parameter Inline steq_pi : forall phi Gamma A A' B B',
    steq phi Gamma A A' -> steq phi (A :: Gamma) B B' ->
    steq phi Gamma (TPi A B) (TPi A' B').
  Parameter Inline shas_lam : forall phi Gamma A B t,
    sty phi Gamma A -> sty phi (A :: Gamma) B -> shas phi (A :: Gamma) t B ->
    shas phi Gamma (lam t) (TPi A B).
  Parameter Inline shas_app : forall phi Gamma A B t u,
    sty phi (A :: Gamma) B -> shas phi Gamma t (TPi A B) -> shas phi Gamma u A ->
    shas phi Gamma (app t u) (ty_subst1 u B).
  Parameter Inline stmeq_lam : forall phi Gamma A B t t',
    sty phi Gamma A -> sty phi (A :: Gamma) B -> stmeq phi (A :: Gamma) t t' B ->
    stmeq phi Gamma (lam t) (lam t') (TPi A B).
  Parameter Inline stmeq_app : forall phi Gamma A B t t' u u',
    sty phi (A :: Gamma) B -> stmeq phi Gamma t t' (TPi A B) -> stmeq phi Gamma u u' A ->
    stmeq phi Gamma (app t u) (app t' u') (ty_subst1 u B).
  Parameter Inline stmeq_beta : forall phi Gamma A B t u,
    sty phi Gamma A -> sty phi (A :: Gamma) B -> shas phi (A :: Gamma) t B ->
    shas phi Gamma u A ->
    stmeq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B).
  Parameter Inline stmeq_eta : forall phi Gamma A B t,
    sty phi Gamma A -> sty phi (A :: Gamma) B -> shas phi Gamma t (TPi A B) ->
    stmeq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B).
End PiModel.

(** * The motives *)

Module BaseMotives (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import M : BaseModel I D B BD).
  Definition fv_has phi Gamma t A := shas phi Gamma t A /\ sty phi Gamma A.
  Definition fv_tyeq phi Gamma A A1 :=
    steq phi Gamma A A1 /\ sty phi Gamma A /\ sty phi Gamma A1.
  Definition fv_tmeq phi Gamma t u A := stmeq phi Gamma t u A /\ sty phi Gamma A.
End BaseMotives.

Module Type BaseMotivesT (I : Interval) (D : IntervalDefsT I) (B : Base I)
    (BD : BaseDefsT I D B) (M : BaseModel I D B BD).
  Include BaseMotives I D B BD M.
End BaseMotivesT.

(** * Π's case *)

Module PiFund (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import M : BaseModel I D B BD)
    (Import FM : BaseMotivesT I D B BD M) (Import P : PiSyntax I B)
    (Import PM : PiModel I D B BD M P).

  Lemma fund_W_pi phi Gamma A B0 :
    sty phi Gamma A -> sty phi (A :: Gamma) B0 -> sty phi Gamma (TPi A B0).
  Proof. exact (sty_pi phi Gamma A B0). Qed.
  Lemma fund_T_lam phi Gamma A B0 t :
    sty phi Gamma A -> sty phi (A :: Gamma) B0 -> fv_has phi (A :: Gamma) t B0 ->
    fv_has phi Gamma (lam t) (TPi A B0).
  Proof.
    intros HA HB [Ht _]; split; [exact (shas_lam _ _ _ _ _ HA HB Ht) | exact (sty_pi _ _ _ _ HA HB)].
  Qed.
  Lemma fund_T_app phi Gamma A B0 t u :
    fv_has phi Gamma t (TPi A B0) -> fv_has phi Gamma u A ->
    fv_has phi Gamma (app t u) (ty_subst1 u B0).
  Proof.
    intros [Ht KP] [Hu _]; destruct (sty_pi_inv _ _ _ _ KP) as [_ KB]; split.
    - exact (shas_app _ _ _ _ _ _ KB Ht Hu).
    - exact (sty_subst1 _ _ _ _ _ Hu KB).
  Qed.
  Lemma fund_TE_pi phi Gamma A A' B0 B0' :
    sty phi Gamma A -> fv_tyeq phi Gamma A A' -> fv_tyeq phi (A :: Gamma) B0 B0' ->
    fv_tyeq phi Gamma (TPi A B0) (TPi A' B0').
  Proof.
    intros _ (HA & LA & RA) (HB & LB & RB); split; [exact (steq_pi _ _ _ _ _ _ HA HB) |].
    split; [exact (sty_pi _ _ _ _ LA LB) |].
    exact (sty_pi _ _ _ _ RA (sty_ctx_conv _ _ _ _ _ HA RB)).
  Qed.
  Lemma fund_E_lam phi Gamma A B0 t t' :
    sty phi Gamma A -> fv_tmeq phi (A :: Gamma) t t' B0 ->
    fv_tmeq phi Gamma (lam t) (lam t') (TPi A B0).
  Proof.
    intros HA [Ht KB]; split; [exact (stmeq_lam _ _ _ _ _ _ HA KB Ht) | exact (sty_pi _ _ _ _ HA KB)].
  Qed.
  Lemma fund_E_app phi Gamma A B0 t t' u u' :
    fv_tmeq phi Gamma t t' (TPi A B0) -> fv_tmeq phi Gamma u u' A ->
    fv_tmeq phi Gamma (app t u) (app t' u') (ty_subst1 u B0).
  Proof.
    intros [Ht KP] [Hu _]; destruct (sty_pi_inv _ _ _ _ KP) as [_ KB]; split.
    - exact (stmeq_app _ _ _ _ _ _ _ _ KB Ht Hu).
    - exact (sty_subst1 _ _ _ _ _ (stmeq_l _ _ _ _ _ Hu) KB).
  Qed.
  Lemma fund_E_app_beta phi Gamma A B0 t u :
    sty phi Gamma A -> fv_has phi (A :: Gamma) t B0 -> fv_has phi Gamma u A ->
    fv_tmeq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B0).
  Proof.
    intros HA [Ht KB] [Hu _]; split.
    - exact (stmeq_beta _ _ _ _ _ _ HA KB Ht Hu).
    - exact (sty_subst1 _ _ _ _ _ Hu KB).
  Qed.
  Lemma fund_E_lam_eta phi Gamma A B0 t :
    fv_has phi Gamma t (TPi A B0) ->
    fv_tmeq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B0).
  Proof.
    intros [Ht KP]; destruct (sty_pi_inv _ _ _ _ KP) as [KA KB].
    split; [exact (stmeq_eta _ _ _ _ _ KA KB Ht) | exact KP].
  Qed.
End PiFund.
