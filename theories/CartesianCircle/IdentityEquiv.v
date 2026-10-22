(** The identity equivalence of [bool], typed in C3: the identity
    function with the contraction of each of its homotopy fibers, from
    [IdentityFibers.v]; and the line of Glue types along it, in which
    coercion computes by the equation of [com] in Glue types.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (equivalences, pp. 442–443) and §2.11
    (Glue types and their Kan operation, pp. 447–449); C2's
    [IdentityEquiv.v] (CartesianGlue).

    System: CartesianCircle. Layer: specification.
    Dependencies: CartesianCircle.IdentityFibers, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Import IdentityFibers.
Import ListNotations.

(** * The equivalence *)

Definition id_equiv : tm := pair id_bool (lam (pair centre contraction)).

Example id_equiv_typed phi : has_ty phi [] id_equiv (equiv TBool TBool).
Proof.
  unfold id_equiv, equiv, contractible, hfiber. apply T_pair; cbn.
  - wf_id.
  - wf_id.
  - apply id_bool_typed, C_nil.
  - apply T_lam; [wf_id |]. cbn.
    apply T_pair; [wf_id | wf_id | exact (centre_typed _) | exact (contraction_typed _)].
Qed.

(** * Glue along the identity equivalence *)

Lemma glue_id_typed phi a : wf_ty phi [] (TGlue a TBool id_equiv TBool).
Proof. apply W_glue; [wf_id | wf_id | apply id_equiv_typed]. Qed.

(** The line [z ↦ Glue (z = 0 ↦ (bool, id)) (bool)], and the coercion
    of [true] along it, computed by the equation of [com] in Glue
    types. *)
Definition ua_id : ty := TGlue (ceq (dvar 0) d0) TBool id_equiv TBool.

Example coe_ua_id_typed :
  has_ty [] [] (coe ua_id d0 d1 ttrue) (ty_dsubst1 d1 ua_id).
Proof.
  assert (Hface : forall phi, entails phi (ceq d0 d0) ->
    ty_eq phi [] TBool (ty_dsubst1 d0 ua_id)).
  { intros phi H; apply TE_sym, TE_glue_face; [apply glue_id_typed | exact H]. }
  apply T_com; [apply glue_id_typed | | |].
  - apply T_abort; [apply entails_head | apply glue_id_typed].
  - eapply T_conv; [apply T_true, C_nil | apply Hface, Entailment.E_refl].
  - apply tm_eq_absurd; [apply entails_head | apply T_abort; [apply entails_head | apply glue_id_typed] |].
    eapply T_conv; [apply T_true, C_nil | apply Hface, Entailment.E_refl].
Qed.

Example coe_ua_id_com :
  tm_eq [] [] (coe ua_id d0 d1 ttrue)
    (com_glue (ceq (dvar 0) d0) TBool id_equiv TBool d0 d1 cbot abort ttrue)
    (ty_dsubst1 d1 ua_id).
Proof. exact (E_com_glue _ _ _ _ _ _ _ _ _ _ _ coe_ua_id_typed). Qed.
