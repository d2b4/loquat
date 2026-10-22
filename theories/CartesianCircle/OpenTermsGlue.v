(** The term clause of C3's fundamental lemma of open terms for the
    rules of Glue types: computability at every instance and computable
    substitution of a Glue type, of [glue] and of [unglue], from that
    of the premises; with the premises judged under the type's
    cofibration taken to an instance and substitution, under the
    cofibration's instance.

    Source: Written here, following C2's OpenTermsGlue.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments; through it, beside Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), and
    OpenTerms.v, whose cases these complete; each rule is answered by
    the computability of its former, in OpenTypeEqGlue.v and
    OpenGlueRules.v.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenTermsPiSigma, CartesianCircle.IdentityEquiv,
    CartesianInterval.Stability,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianCircle Require Export OpenTermsPiSigma.
From Loquat.CartesianCircle Require Import IdentityEquiv.
Import ListNotations.

(** * Judgments under a cofibration *)

(** A judgment under [a] and [φ] holds, at an instance satisfying [φ]
    and a computable substitution, under the instance of [a]. *)
Section UnderCof.

Variables (phi : list cof) (a : cof) (Gamma : list ty).
Variables (rho : nat -> dim) (tau : nat -> tm) (Delta : list ty).
Hypotheses (Hs : sat rho phi) (Hos : osub tau (dctx rho Gamma) Delta).

Lemma cof_le_inst : cof_le [csubst rho a] (map (csubst rho) (a :: phi)).
Proof. exact (cof_le_cons _ _ _ (Instances.sat_le _ _ Hs)). Qed.

Lemma has_ty_os_cof t A :
  has_ty (a :: phi) Gamma t A ->
  has_ty [csubst rho a] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros H.
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
                (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H rho) _ cof_le_inst) as H'.
  exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ H' _ _
           (subst_ok_cof _ _ _ _ _ (osub_ok _ _ _ Hos)) (wf_ctx_cof_weaken _ _ _ (proj1 Hos))).
Qed.

Lemma tm_eq_os_cof t u A :
  tm_eq (a :: phi) Gamma t u A ->
  tm_eq [csubst rho a] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
    (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros H.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
                (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) _ cof_le_inst) as H'.
  exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ H' _ _
           (subst_ok_cof _ _ _ _ _ (osub_ok _ _ _ Hos)) (wf_ctx_cof_weaken _ _ _ (proj1 Hos))).
Qed.

(** At a stage where the instance of [a] holds, the instance satisfies
    [a] and [φ]. *)
Lemma sat_stage_cof rho' :
  entails [] (csubst rho' (csubst rho a)) -> sat (fun m => dsubst rho' (rho m)) (a :: phi).
Proof.
  intros Ha; apply sat_cons; [exact (sat_comp _ _ _ Hs) |].
  rewrite <- csubst_comp; exact Ha.
Qed.

End UnderCof.

(** * Formation *)

Lemma ofund_ty_glue phi Gamma a T f B :
  wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T -> has_ty (a :: phi) Gamma f (equiv T B) ->
  ofund_ty phi Gamma B -> ofund_ty (a :: phi) Gamma T -> ofund_tm (a :: phi) Gamma f (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B).
Proof.
  intros HB HT Hf IHB IHT IHf rho tau Delta Hs Hos.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ (W_glue _ _ _ _ _ _ HB HT Hf))
    as Hw.
  cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_glue.
  split; [exact (proj1 Hos) | split; [exact Hw | split]].
  - intros rho'; apply ocompty_dsubst; exact (IHB rho tau Delta Hs Hos).
  - intros rho' Ha.
    pose proof (sat_stage_cof _ _ _ Hs rho' Ha) as Hs'.
    split; [exact (ofund_ty_stage _ _ _ _ _ _ _ IHT Hs' Hos) |].
    destruct (IHf _ _ _ Hs' (osub_dstage _ _ _ _ rho' Hos)) as [_ K].
    rewrite !ty_dsubst_subst, !ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
    rewrite ty_dsubst_equiv, ty_subst_equiv in K; exact K.
Qed.

(** * Introduction and elimination *)

Lemma ofund_tm_glue phi Gamma a T f B t u :
  wf_ty phi Gamma (TGlue a T f B) -> has_ty (a :: phi) Gamma t T ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  ofund_ty phi Gamma (TGlue a T f B) -> ofund_tm phi Gamma u B -> ofund_tm (a :: phi) Gamma t T ->
  ofund_tm phi Gamma (glue a t u) (TGlue a T f B).
Proof.
  intros Hw Ht Htu IHG IHu IHt rho tau Delta Hs Hos.
  pose proof (IHG _ _ _ Hs Hos) as HG.
  split; [exact HG |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in HG |- *.
  apply ocomp_glue_intro; [exact HG | exact (has_ty_os_cof _ _ _ _ _ _ Hs Hos _ _ Ht) | | |
    exact (proj2 (IHu _ _ _ Hs Hos))].
  - exact (tm_eq_os_cof _ _ _ _ _ _ Hs Hos _ _ _ Htu).
  - intros rho' Ha.
    pose proof (sat_stage_cof _ _ _ Hs rho' Ha) as Hs'.
    destruct (IHt _ _ _ Hs' (osub_dstage _ _ _ _ rho' Hos)) as [_ K].
    rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp; exact K.
Qed.

Lemma ofund_tm_unglue phi Gamma a T f B g :
  has_ty (a :: phi) Gamma f (equiv T B) -> ofund_tm phi Gamma g (TGlue a T f B) ->
  ofund_tm phi Gamma (unglue a f g) B.
Proof.
  intros Hf IHg rho tau Delta Hs Hos.
  destruct (IHg _ _ _ Hs Hos) as [HG Hg].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in HG, Hg |- *.
  split.
  - destruct (proj1 (ocompty_glue _ _ _ _ _) HG) as (_ & _ & HB & _).
    specialize (HB dvar); rewrite dctx_id, ty_dsubst_id in HB; exact HB.
  - apply (ocomp_unglue_any _ _ _ _ _ _ HG Hg).
    pose proof (has_ty_os_cof _ _ _ _ _ _ Hs Hos _ _ Hf) as H.
    rewrite ty_dsubst_equiv, ty_subst_equiv in H; exact H.
Qed.

(** * Examples *)

(** Ungluing a computable element of the Glue type of [bool] along the
    identity equivalence gives a computable boolean. *)
Example ofund_tm_unglue_id a g :
  ofund_tm [] [] g (TGlue a TBool id_equiv TBool) ->
  ofund_tm [] [] (unglue a id_equiv g) TBool.
Proof.
  destruct (wf_glue_inv _ _ _ _ _ _ (glue_id_typed [] a)) as (_ & _ & Hf).
  exact (ofund_tm_unglue _ _ _ _ _ _ _ Hf).
Qed.
