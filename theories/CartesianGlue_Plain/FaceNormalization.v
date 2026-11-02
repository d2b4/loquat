(** Normalization for C2-Plain under cofibration hypotheses, face by
    face: on each face of the hypotheses' normal forms that is
    consistent, the instance of a typed term at the face's unifier,
    which satisfies the hypotheses, is related to its normal form by
    evaluation and readback, and terms equal under the hypotheses share
    the normal form of their instances there; likewise for types. A
    face that unification does not solve is inconsistent. C2's normal
    forms are terms judgmentally equal to the term normalized, which
    gives C2 its normal trees (NormalTrees.v); the normal forms of
    (a′) are not, since a neutral [unglue] reads back with a
    placeholder (NfOf.v), so here each face keeps its own relation, as
    C2 keeps a type's.

    Source: Written here, following C2's NormalTrees.v (CartesianGlue),
    its faces [face_nf] and [face_nf_ty] without the trees built from
    them, and through it Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Remark 4.18 (p. 23), where a judgment under a
    cofibration follows from the judgment at each irreducible face
    below it, obtained at the face's substitution. The faces are the
    choices of CartesianInterval's Decision.v, and their unifiers those
    of its Unifiers.v.

    System: CartesianGlue_Plain. Layer: semantic metatheory.
    Dependencies: CartesianGlue_Plain.Soundness,
    CartesianGlue_Plain.NbeCompleteness, CartesianGlue_Plain.GluingEnv,
    CartesianInterval.Unify, CartesianInterval.Unifiers,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify Unifiers Decision.
From Loquat.CartesianGlue_Plain Require Import NbeCompleteness Soundness GluingEnv.
Import ListNotations.

(** * Terms *)

(** Terms equal under [φ] share, on each consistent face of [φ], the
    normal form of their instances at the face's unifier. *)
Theorem face_complete phi Gamma t u A C :
  tm_eq phi Gamma t u A -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta v, Instances.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta /\
    nf_of (dctx theta Gamma) (ty_dsubst theta A) (tm_dsubst theta t) v /\
    nf_of (dctx theta Gamma) (ty_dsubst theta A) (tm_dsubst theta u) v.
Proof.
  intros H HC.
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  destruct (nbe_common _ _ _ _ (tm_eq_inst _ _ _ Hsat _ _ _ H)) as (v & Ht & Hu).
  now exists theta, v.
Qed.

(** A term typed under [φ] has, on each consistent face of [φ], a
    normal form of its instance at the face's unifier, computed by
    evaluation and readback. *)
Theorem face_nf phi Gamma t A C :
  has_ty phi Gamma t A -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta v, Instances.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta /\
    (exists n, norm n (dctx theta Gamma) (ty_dsubst theta A) (tm_dsubst theta t) = Some v) /\
    nf_of (dctx theta Gamma) (ty_dsubst theta A) (tm_dsubst theta t) v.
Proof.
  intros H HC.
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  pose proof (has_ty_inst _ _ _ Hsat _ _ H) as Hi.
  destruct (nbe_norm _ _ _ Hi) as (v & n & Hn).
  exists theta, v; repeat split; [exact Hsat | exact Hth | now exists n |].
  exact (nbe_sound _ _ _ _ _ Hi Hn).
Qed.

(** * Types *)

Theorem face_complete_ty phi Gamma A B C :
  ty_eq phi Gamma A B -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta N, Instances.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta /\
    nfty_of (dctx theta Gamma) (ty_dsubst theta A) N /\
    nfty_of (dctx theta Gamma) (ty_dsubst theta B) N.
Proof.
  intros H HC.
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  destruct (nbe_common_ty _ _ _ (ty_eq_inst _ _ _ Hsat _ _ H)) as (N & HA & HB).
  now exists theta, N.
Qed.

Theorem face_nf_ty phi Gamma A C :
  wf_ty phi Gamma A -> In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta N, Instances.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta /\
    (exists n, normty n (dctx theta Gamma) (ty_dsubst theta A) = Some N) /\
    nfty_of (dctx theta Gamma) (ty_dsubst theta A) N.
Proof.
  intros H HC.
  destruct (face_unifier phi C HC) as [Hbot | (theta & Hsat & Hth)]; [now left | right].
  pose proof (wf_ty_inst _ _ _ Hsat _ H) as Hi.
  destruct (nbe_norm_ty _ _ Hi) as (N & n & Hn).
  exists theta, N; repeat split; [exact Hsat | exact Hth | now exists n |].
  exact (nbe_sound_ty _ _ _ _ Hi Hn).
Qed.

(** * Examples *)

(** Under [i = 0 ∨ i = 1], the system [true] where [i = 0] and [false]
    where [i = 1] has a normal form on each face: [i] is index 0. *)
Example face_nf_split C :
  let phi := [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] in
  In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta v, Instances.sat theta phi /\ entails_unifier (map eqc C ++ phi) theta /\
    (exists n, norm n [] TBool (tm_dsubst theta (tsplit (ceq (dvar 0) d0) ttrue (ceq (dvar 0) d1) tfalse)) = Some v) /\
    nf_of [] TBool (tm_dsubst theta (tsplit (ceq (dvar 0) d0) ttrue (ceq (dvar 0) d1) tfalse)) v.
Proof.
  intros phi; apply (face_nf phi [] _ TBool).
  apply T_split; [apply E_hyp; now left | apply W_bool, C_nil |
    apply T_true, C_nil | apply T_false, C_nil |].
  apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd;
    solve [apply decide_sound; reflexivity | apply T_true, C_nil | apply T_false, C_nil].
Qed.
