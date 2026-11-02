(** The faces of a system and their unifiers: a face entails the
    disjunction of a list of faces it is in, and a proper face's most
    general unifier is entailed by the face and satisfies it. Systems
    over faces (a [glue]'s part, a normal form's entries) use these to
    relate their entries at the faces' instances to the whole under
    the disjunction.

    Source: Written here, after C2's Representatives.v (CartesianGlue)
    and C3's SysLaws.v (CartesianCircle), which state [eqc_disj] and
    [face_mgu_inst] over their own judgments' imports; stated here once
    for the interval, for the systems that come after them.

    System: CartesianInterval. Layer: syntactic metatheory.
    Dependencies: CartesianInterval.Faces, CartesianInterval.Unify,
    CartesianInterval.Instances, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Unify Decision Stability.
From Loquat.CartesianInterval Require Instances.
Import ListNotations.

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

Lemma face_mgu_unifier e : proper e = true -> entails_unifier [eqc e] (face_mgu e).
Proof.
  intros He k; apply entails_complete; intros sigma Hs.
  exact (eq_sym (face_mgu_factor e _ He (Hs _ (or_introl eq_refl)) k)).
Qed.

(** * Examples *)

(** The face [i = 0] entails the disjunction of the faces of [∂i]. *)
Example eqc_disj_bd :
  entails [eqc (dvar 0, d0)] (disj [(dvar 0, d0); (dvar 0, d1)]).
Proof. apply eqc_disj; now left. Qed.
