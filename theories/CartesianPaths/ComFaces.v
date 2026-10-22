(** The faces of a stuck composition at [bool] in C1b: two terms
    equal on each face of a disjunction weakened by the direction of
    composition are equal; and a term equal on each face to the face's
    term equals the system of those terms (Evaluation.v's [rsys]), the
    tube of the stuck composition that evaluation reads.

    Source: Written here; moved from C1b's GluingComBool.v, since they
    mention no gluing, as C1c's ComFaces.v (CartesianPiSigma) holds
    its own. The unifier of a face weakened by the direction,
    [face_unifier_shift], is CartesianInterval's (Unifiers.v).

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Restriction, CartesianPaths.CofStability,
    CartesianPaths.Evaluation, CartesianInterval.NormalEquiv,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import NormalEquiv Faces.
From Loquat.CartesianPaths Require Import Restriction CofStability Evaluation.
Import ListNotations.

(** Two terms equal on each face of a disjunction weakened by the
    direction of composition are equal. *)
Lemma tm_eq_faces F psi Gamma t u :
  entails psi (cshift (disj F)) -> wf_ctx psi Gamma ->
  has_ty psi Gamma t TBool -> has_ty psi Gamma u TBool ->
  (forall e, In e F -> tm_eq (cshift (eqc e) :: psi) Gamma t u TBool) ->
  tm_eq psi Gamma t u TBool.
Proof.
  intros HF HG Ht Hu H; rewrite cshift_disj in HF.
  apply (tm_eq_disj _ _ _ _ _ _ HF (W_bool _ _ HG) Ht Hu).
  intros e' He'; apply in_map_iff in He' as (e & <- & He); exact (H e He).
Qed.

(** A term equal to [f e] on each face [e] equals the system of the
    [f e]. *)
Lemma tm_eq_rsys F f psi Gamma t :
  entails psi (cshift (disj F)) -> wf_ctx psi Gamma -> has_ty psi Gamma t TBool ->
  (forall e, In e F -> tm_eq (cshift (eqc e) :: psi) Gamma t (f e) TBool) ->
  tm_eq psi Gamma t (rsys F f) TBool.
Proof.
  revert psi; induction F as [| e F IH]; intros psi HF HG Ht H; cbn [rsys disj] in HF |- *.
  - now apply E_absurd.
  - apply (E_trans _ _ _ (tsplit (cshift (eqc e)) t (cshift (disj F)) t));
      [now apply E_split_eta |].
    apply E_split; try (apply E_hyp; now left).
    + apply T_split; [exact HF | now apply W_bool | now apply has_ty_cof_weaken
        | now apply has_ty_cof_weaken |].
      now apply E_refl, has_ty_cof_weaken, has_ty_cof_weaken.
    + apply H, in_eq.
    + apply IH; [apply E_hyp; now left | | now apply has_ty_cof_weaken |].
      * apply (proj1 judg_cof_le _ _ HG), cof_le_tl.
      * intros e' He'; apply (tm_eq_cof_le _ _ _ _ _ _ (H e' (in_cons _ _ _ He'))).
        apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.
