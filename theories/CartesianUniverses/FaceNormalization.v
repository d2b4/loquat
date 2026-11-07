(** Normalization for C4 under cofibration hypotheses, face by face:
    on each face of the hypotheses' normal forms that is consistent,
    the instance of a typed term at the face's unifier, which satisfies
    the hypotheses, is related by [nf_of] (NfOf.v) to its normalization,
    and terms equal under the hypotheses share the normalization of
    their instances there; likewise for types, by [nfty_of]. A face
    that unification does not solve is inconsistent. C3's normal forms
    are terms judgmentally equal to the term normalized, which gives C3
    its normal trees (NormalTrees.v); C4's are related to it by [nf_of]
    and are not, since a normal Glue type is not well typed (NfOf.v),
    so here each face keeps its own relation, as in C2-Plain. Part
    (n4f3) of C4's Norm, its last.

    Source: Written here, following C2-Plain's FaceNormalization.v
    (CartesianGlue_Plain), and through it C2's NormalTrees.v
    (CartesianGlue), its faces [face_nf] and [face_nf_ty] without the
    trees built from them, and Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), where a judgment
    under a cofibration follows from the judgment at each irreducible
    face below it, obtained at the face's substitution. Difference: of
    the remark's argument this states only its first step, the judgment
    at each face's substitution, and does not substitute back, since
    [nf_of] holds under no hypotheses. The faces are the choices of
    CartesianInterval's Decision.v, and their unifiers those of its
    Unifiers.v.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import GluingEnvModel Presupposition NbeCompleteness Soundness.
Import ListNotations.

(** * Shared normal forms *)

(** Equal terms are related to one normal form, their normalization. *)
Corollary nbe_common Gamma t u A :
  tm_eq [] Gamma t u A -> exists v, nf_of Gamma A t v /\ nf_of Gamma A u v.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & (n & Hn) & (m & Hm)).
  destruct (tm_eq_has_ty _ _ _ _ _ H) as [Ht Hu].
  destruct (nf_of_norm _ _ _ Ht) as (v1 & (n1 & H1) & N1).
  destruct (nf_of_norm _ _ _ Hu) as (v2 & (n2 & H2) & N2).
  rewrite (norm_fuel_irrel _ _ _ _ _ _ _ H1 Hn) in N1.
  rewrite (norm_fuel_irrel _ _ _ _ _ _ _ H2 Hm) in N2.
  now exists v.
Qed.

Corollary nbe_common_ty Gamma A B :
  ty_eq [] Gamma A B -> exists N, nfty_of Gamma A N /\ nfty_of Gamma B N.
Proof.
  intros H; destruct (nbe_complete_ty _ _ _ H) as (N & (n & Hn) & (m & Hm)).
  destruct (ty_eq_wf_ty _ _ _ _ H) as [HA HB].
  destruct (nfty_of_normty _ _ HA) as (N1 & (n1 & H1) & N1').
  destruct (nfty_of_normty _ _ HB) as (N2 & (n2 & H2) & N2').
  rewrite (normty_fuel_irrel _ _ _ _ _ _ H1 Hn) in N1'.
  rewrite (normty_fuel_irrel _ _ _ _ _ _ H2 Hm) in N2'.
  now exists N.
Qed.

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
  destruct (nbe_common _ _ _ _ (tm_eq_inst _ _ _ _ _ _ H Hsat)) as (v & Ht & Hu).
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
  destruct (nf_of_norm _ _ _ (has_ty_inst _ _ _ _ _ H Hsat)) as (v & Hn & Hv).
  now exists theta, v.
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
  destruct (nbe_common_ty _ _ _ (ty_eq_inst _ _ _ _ _ H Hsat)) as (N & HA & HB).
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
  destruct (nfty_of_normty _ _ (wf_ty_inst _ _ _ _ H Hsat)) as (N & Hn & HN).
  now exists theta, N.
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
  apply (E_trans _ _ _ abort); [| apply E_sym]; apply Typing.E_absurd;
    solve [apply decide_sound; reflexivity | apply T_true, C_nil | apply T_false, C_nil].
Qed.
