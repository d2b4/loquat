(** The faces of a stuck composition at [bool] in C1c: under a face of
    its cofibration, weakened by the direction of composition, the
    face's unifier is entailed; two terms equal on each face of a
    disjunction so weakened are equal; and a term equal on each face
    to the face's term equals the system of those terms (Domain.v's
    [rsys]), the tube of the stuck composition that evaluation reads.

    Source: Written here, following the lemmas of C1b's GluingComBool.v
    (CartesianPaths) that mention no gluing, with [rsys] partial as
    C1c's readings are.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.Restriction, CartesianPiSigma.CtxConv,
    CartesianPiSigma.CofStability, CartesianPiSigma.Domain,
    CartesianInterval.Semantics, CartesianInterval.Stability,
    CartesianInterval.NormalEquiv, CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Semantics Stability NormalEquiv Faces.
From Loquat.CartesianPiSigma Require Import Restriction CtxConv CofStability Domain.
Import ListNotations.

(** Under a face of [α], weakened by the direction of composition, the
    face's unifier, which leaves the direction alone, is entailed. *)
Lemma face_unifier_shift a e :
  In e (faces a) -> entails_unifier [cshift (eqc e)] (dup (face_mgu e)).
Proof.
  intros He k; apply entails_complete; intros sigma Hs.
  specialize (Hs _ (or_introl eq_refl)); apply sat_csubst in Hs.
  destruct k as [|k]; cbn; [reflexivity |].
  rewrite dsubst_comp; exact (eq_sym (face_mgu_factor e _ (faces_proper _ _ He) Hs k)).
Qed.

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

(** A term equal to the term [f e] of each face [e] equals their
    system, where it is defined. *)
Lemma tm_eq_rsys F f psi Gamma t T :
  rsys F f = Some T -> entails psi (cshift (disj F)) -> wf_ctx psi Gamma ->
  has_ty psi Gamma t TBool ->
  (forall e u, In e F -> f e = Some u -> tm_eq (cshift (eqc e) :: psi) Gamma t u TBool) ->
  tm_eq psi Gamma t T TBool.
Proof.
  revert psi T; induction F as [| e F IH]; intros psi T ET HF HG Ht H;
    cbn [rsys disj] in ET, HF.
  - injection ET as <-; now apply E_absurd.
  - destruct (f e) as [u |] eqn:Ef; [| discriminate].
    destruct (rsys F f) as [T' |] eqn:ET'; [| discriminate]; injection ET as <-.
    apply (E_trans _ _ _ (tsplit (cshift (eqc e)) t (cshift (disj F)) t));
      [now apply E_split_eta |].
    apply E_split; try (apply E_hyp; now left).
    + apply T_split; [exact HF | now apply W_bool | now apply has_ty_cof_weaken
        | now apply has_ty_cof_weaken |].
      now apply E_refl, has_ty_cof_weaken, has_ty_cof_weaken.
    + apply H; [apply in_eq | exact Ef].
    + apply IH; [reflexivity | apply E_hyp; now left | | now apply has_ty_cof_weaken |].
      * apply (proj1 judg_cof_le _ _ HG), cof_le_tl.
      * intros e' u' He' Eu; apply (tm_eq_cof_le _ _ _ _ _ _ (H e' u' (in_cons _ _ _ He') Eu)).
        apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.
