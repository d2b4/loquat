(** Kan composition in the model of [Model.v], first part: what [com]
    in a line asks and gives, between two points and from a point to
    itself ([com_ok]); the cases of a tube whose cofibration holds and
    of [bool]; and coercion from [com_ok]. The cases of Π, Σ and path
    types are in ModelComPi.v, ModelComSigma.v and ModelComPath.v, and
    the induction over every line in ModelComAll.v.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Theorem 4.19 (p. 23), that
    compositions are computable, proved by induction on the type through
    the reduction rules of composition in Π, Σ and path types; here for
    C1c's Cartesian [com], whose reducts are the right sides of the
    equations of Angiuli et al., MSCS 2021, §§2.8–2.10, at the points 0
    and 1 only. Over two points a path is its endpoints, so [com] in a
    path type needs no induction, and a cofibration either holds, when
    [com] is its tube, or fails, when the tube plays no part. Departure
    from Huber's theorem: [com_goal] also relates [com] from a point to
    itself to its base, which the theorem, composing from 0 to 1, has no
    counterpart of (it is Angiuli et al.'s equation at [r = r'], §2.7,
    p. 442); and it relates the compositions of related data in
    related lines, as Theorem 4.19 (2) and (3) do, but not a composition
    to its reduct, as (1) does.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPiSigma Require Export ModelPer ModelReducts.
Import ListNotations.

(** * Kan composition *)

(** Two lines equal at both points. *)
Definition lineq (A A' : ty) : Prop :=
  forall z, teq (ty_dsubst1 (bdim z) A) (ty_dsubst1 (bdim z) A').

(** What [com] in the line [A] satisfies: from [z] to [z'], given
    tubes related at each point when the cofibration holds, related
    bases, and the tube equal to the base at [z]; and from [z] to
    itself. *)
Definition com_goal (A A' : ty) (a a' : cof) (t t' b b' : tm) (z z' : bool) :
  Prop :=
  lineq A A' -> (sat dvar a <-> sat dvar a') ->
  (sat dvar a -> forall w,
     sty (ty_dsubst1 (bdim w) A) (tm_dsubst1 (bdim w) t) (tm_dsubst1 (bdim w) t')) ->
  sty (ty_dsubst1 (bdim z) A) b b' ->
  (sat dvar a -> sty (ty_dsubst1 (bdim z) A) (tm_dsubst1 (bdim z) t) b) ->
  sty (ty_dsubst1 (bdim z') A) (com A (bdim z) (bdim z') a t b)
    (com A' (bdim z) (bdim z') a' t' b') /\
  sty (ty_dsubst1 (bdim z) A) (com A (bdim z) (bdim z) a t b) b.

Definition com_ok (A : ty) : Prop :=
  forall A' a a' t t' b b' z z', com_goal A A' a a' t t' b b' z z'.

Lemma whs1 t u : whstep t u -> whsteps t u.
Proof. intros H; eauto using whsteps. Qed.

Lemma com_ok_tube A A' a a' t t' b b' z z' :
  sat dvar a -> com_goal A A' a a' t t' b b' z z'.
Proof.
  intros Ha HL Eaa Ht Hb Hab; split.
  - eapply sty_expand_l; [apply whs1, WH_com_tube, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_tube, Eaa, Ha |].
    apply Ht, Ha.
  - eapply sty_expand_l; [apply whs1, WH_com_tube, Ha |]; apply Hab, Ha.
Qed.

Lemma com_ok_bool A' a a' t t' b b' z z' :
  ~ sat dvar a -> com_goal TBool A' a a' t t' b b' z z'.
Proof.
  intros Ha HL Eaa _ Hb _; assert (Ha' : ~ sat dvar a') by tauto.
  specialize (HL z); destruct A'; no_mixed HL; split.
  - eapply sty_expand_l; [apply whs1, WH_com_bool, Ha |].
    eapply sty_expand_r; [apply whs1, WH_com_bool, Ha' |]; exact Hb.
  - eapply sty_expand_l; [apply whs1, WH_com_bool, Ha |].
    exact (sty_refl_l _ _ _ (teq_per _ _ teq_bool) Hb).
Qed.

(** Coercion, from [com_ok]. *)
Lemma coe_ok A A' u u' z w :
  com_ok A -> lineq A A' -> sty (ty_dsubst1 (bdim z) A) u u' ->
  sty (ty_dsubst1 (bdim w) A) (coe A (bdim z) (bdim w) u)
    (coe A' (bdim z) (bdim w) u') /\
  sty (ty_dsubst1 (bdim z) A) (coe A (bdim z) (bdim z) u) u.
Proof.
  intros IH HL Hu.
  apply (IH A' cbot cbot abort abort u u' z w HL (iff_refl _));
    [intros H; contradiction (sat_cbot H) | exact Hu |
     intros H; contradiction (sat_cbot H)].
Qed.
