(** Computability of C1c's Kan operation at Π types, for open terms,
    given it at smaller types: [com] is [com_pi], a λ whose body,
    applied to a computable argument [u], is a [com] in the codomain at
    the filler of the coercion of [u], with the tube and the base
    applied to that filler and to the coercion of [u] to [r]. Coercion
    is a [com] with the empty tube, so it is computable when [com] is.
    With the cases of [bool], paths and Σ, [com] is computable at every
    type, by induction on the size of the line.

    Source: Written here, for the equation of [com] in Π types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.9 (p. 446),
    after Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1), case Pi-C (p. 25), and C1b's [ocomp_com]
    (CartesianPaths, OpenKan.v) for the induction.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.OpenKanPath, CartesianPiSigma.OpenKanSigma,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianPiSigma Require Export OpenKanPath OpenKanSigma.
Import ListNotations.

(** * Coercion *)

(** No stage satisfies the empty cofibration. *)
Lemma ocomp_on_cbot Gamma A t : ocomp_on cbot Gamma A t.
Proof. intros rho H; exfalso; exact (Semantics.consistent H). Qed.

Lemma ocomp_coe Gamma A r r' u :
  kan_comp A -> wf_ctx [] Gamma -> ocompty (dshift_ctx Gamma) A ->
  ocomp Gamma (ty_dsubst1 r A) u -> ocomp Gamma (ty_dsubst1 r' A) (coe A r r' u).
Proof.
  intros IH HG HA Hu; apply IH; [exact HG | | exact HA | apply ocomp_on_cbot | exact Hu].
  apply kan_ok_coe; [exact (proj2 (ocompty_wf _ _ HA)) | exact (ocomp_typed _ _ _ Hu)].
Qed.

(** * Application and renaming *)

Lemma tm_ren_id u : tm_ren (fun n => n) u = u.
Proof. rewrite <- (tm_subst_id (tm_ren _ u)), tm_subst_ren; apply tm_subst_id. Qed.

(** Application at the stage itself. *)
Lemma ocomp_app_here Gamma A B u a :
  wf_ctx [] Gamma -> ocomp Gamma (TPi A B) u -> ocomp Gamma A a ->
  ocomp Gamma (ty_subst1 a B) (app u a).
Proof.
  intros HG Hu Ha.
  pose proof (ocomp_app _ _ _ _ _ (fun n => n) a Hu (ren_ok_id _) HG) as H.
  rewrite ty_ren_id, (ty_ren_ext B _ (fun n => n)), ty_ren_id, tm_ren_id in H;
    [exact (H Ha) | intros [|n]; reflexivity].
Qed.

Lemma ocomp_on_ren xi a Gamma Delta A t :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  ocomp_on a Gamma A t -> ocomp_on a Delta (ty_ren xi A) (tm_ren xi t).
Proof.
  intros Hxi HD H rho Hr; rewrite ty_dsubst_ren, tm_dsubst_ren.
  exact (ocomp_ren _ _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi) (wf_ctx_dsubst rho _ HD) (H rho Hr)).
Qed.

(** * [com_pi] applied, at one stage *)

Lemma com_pi_app_ocomp Gamma A B r r' a t b u :
  (forall C, ty_size C < ty_size (TPi A B) -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TPi A B) r r' a t b ->
  ocompty (dshift_ctx Gamma) (TPi A B) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TPi A B) t ->
  ocomp Gamma (ty_dsubst1 r (TPi A B)) b ->
  ocomp Gamma (ty_dsubst1 r' A) u ->
  ocomp Gamma (ty_subst1 u (ty_dsubst1 r' B)) (app (com_pi A B r r' a t b) u).
Proof.
  intros IH HG HK HtyA Hton Hb Hu.
  pose proof (wf_ctx_dshift _ _ HG) as HG1.
  pose proof HtyA as Hfam; rewrite ocompty_pi in Hfam; destruct Hfam as (_ & _ & Hfam).
  pose proof (ocompfam_stage _ _ _ dvar Hfam) as Hid; rewrite dctx_id, !ty_dsubst_id in Hid.
  destruct (Hid HG1) as (HA & HBf & _).
  pose proof (ocompfam_stage _ _ _ (dscons r' dvar) Hfam) as Hr';
    rewrite dctx_dscons_dshift, dctx_id in Hr'.
  destruct (Hr' HG) as (_ & HBr & HBreq);
    fold (ty_dsubst1 r' A) (ty_dsubst1 r' B) in HBr, HBreq.
  assert (HIA : kan_comp A) by (apply IH; simpl; lia).
  pose proof (ocomp_typed _ _ _ Hu) as Hu'.
  pose proof (kan_ok_coe [] _ _ r' r _ (proj2 (ocompty_wf _ _ HA)) Hu') as HKc.
  pose proof (kan_ok_pi_app _ _ _ _ _ _ _ _ _ u HG HK Hu') as HK1.
  (* The filler [F] of the coercion of [u] from [r'], and the coercion
     to [r] and to [r'], are computable. *)
  pose proof (ocomp_fill Gamma A r' r cbot abort u
    (IH (ty_dsubst (dup dshift) A) ltac:(rewrite ty_size_dsubst; simpl; lia))
    HG HKc HA (ocomp_on_cbot _ _ _) Hu) as HF.
  pose proof (ocomp_coe _ _ r' r _ HIA HG HA Hu) as Hc.
  pose proof (ocomp_coe _ _ r' r' _ HIA HG HA Hu) as Hc'.
  set (F := fill A r' cbot abort u) in *.
  (* The tube applied to [F], computable where [α] holds. *)
  assert (Hon : ocomp_on (cshift a) (dshift_ctx Gamma) (ty_subst1 F B) (app t F)).
  { intros theta Hth; specialize (Hton theta Hth); cbn [ty_dsubst] in Hton.
    rewrite ty_dsubst_subst1; cbn [tm_dsubst].
    exact (ocomp_app_here _ _ _ _ _ (wf_ctx_dsubst theta _ HG1) Hton
             (ocomp_dsubst theta _ _ _ HF)). }
  (* The base applied to the coercion of [u] to [r], at which [F] is
     that coercion. *)
  assert (Hb' : ocomp Gamma (ty_dsubst1 r (ty_subst1 F B)) (app b (coe A r' r u))).
  { unfold F; rewrite ty_dsubst1_subst1, fill_dsubst1.
    unfold ty_dsubst1 in Hb; cbn [ty_dsubst] in Hb; fold (ty_dsubst1 r A) (ty_dsubst1 r B) in Hb.
    exact (ocomp_app_here _ _ _ _ _ HG Hb Hc). }
  pose proof (IH (ty_subst1 F B) ltac:(rewrite ty_size_subst1; simpl; lia) Gamma r r' a
    (app t F) (app b (coe A r' r u)) HG HK1 (HBf _ HF) Hon Hb') as Hcom.
  unfold F in Hcom; rewrite ty_dsubst1_subst1, fill_dsubst1 in Hcom.
  (* At [r'], [F] is [u]. *)
  pose proof (E_com_refl _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ r' _ _ _ HKc)
    (Entailment.E_refl _ r')) as Hrefl.
  pose proof (HBreq _ _ Hc' Hu Hrefl) as HBe.
  pose proof (has_ty_com_pi _ _ _ _ _ _ _ _ _ HG HK) as Hcp.
  unfold ty_dsubst1 in Hcp; cbn [ty_dsubst] in Hcp.
  apply ocomp_tm_eq with (com (ty_subst1 F B) r r' a (app t F) (app b (coe A r' r u))).
  - exact (HBr _ Hu).
  - exact (ocomp_conv _ _ _ _ HG HBe Hcom).
  - apply E_sym, com_pi_app; assumption.
  - exact (T_app _ _ _ _ _ _ Hcp Hu').
Qed.

(** * [com] at a Π type *)

Theorem kan_comp_pi A B :
  (forall C, ty_size C < ty_size (TPi A B) -> kan_comp C) -> kan_comp (TPi A B).
Proof.
  intros IH Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  (* A Π type: [com] is [com_pi], whose applications the lemma above
     makes computable at every stage. *)
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HtyA) as HtyR.
  rewrite dctx_dscons_dshift, dctx_id in HtyR.
  apply ocomp_tm_eq with (com_pi A B r r' a t b);
    [exact HtyR | | apply E_sym, E_com_pi, Hcom | exact Hcom].
  pose proof (has_ty_com_pi _ _ _ _ _ _ _ _ _ HG HK) as Hcp.
  unfold ty_dsubst1 in Hcp |- *; cbn [ty_dsubst] in Hcp |- *.
  apply ocomp_pi; split; [exact Hcp |]; intros rho xi Delta Hxi HD u Hu.
  rewrite tm_dsubst_com_pi, tm_ren_com_pi.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  apply (kan_ok_ren xi _ _ _ _ _ _ _ _ _ Hxi HD) in Kr; cbn [ty_ren] in Kr.
  pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
  rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
  apply (ocomp_on_ren xi _ _ (dshift_ctx Delta)) in Hr;
    [| apply ren_ok_dshift, Hxi | exact (wf_ctx_dshift _ _ HD)].
  pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hty; rewrite <- dshift_ctx_dsubst in Hty.
  apply (ocompty_ren xi _ (dshift_ctx Delta)) in Hty;
    [| apply ren_ok_dshift, Hxi | exact (wf_ctx_dshift _ _ HD)].
  pose proof (ocomp_ren xi _ _ _ _ Hxi HD (ocomp_dsubst rho _ _ _ Hb)) as Hbr.
  cbn [ty_dsubst ty_ren] in Hr, Hty.
  assert (Hc : forall s C, ty_dsubst rho (ty_dsubst (dscons s dvar) C)
                         = ty_dsubst1 (dsubst rho s) (ty_dsubst (dup rho) C))
    by (intros s C; rewrite ty_dsubst1_dup, ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|n]; reflexivity).
  unfold ty_dsubst1 at 1 in Hbr; rewrite Hc, ty_ren_dsubst1 in Hbr.
  rewrite !Hc, ty_ren_dsubst1 in Hu |- *.
  apply com_pi_app_ocomp; [| exact HD | exact Kr | exact Hty | exact Hr | exact Hbr | exact Hu].
  intros C HC; apply IH; cbn [ty_size] in HC |- *; rewrite !ty_size_ren, !ty_size_dsubst in HC.
  exact HC.
Qed.

(** * Computability of [com] *)

(** By induction on the size of the line, from the cases of each type
    former. *)
Theorem ocomp_com Gamma A r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert Gamma r r' a t b; change (kan_comp A).
  induction A as [[| A B | A B | B a0 a1] IH] using ty_size_ind.
  - exact kan_comp_bool.
  - exact (kan_comp_pi A B IH).
  - exact (kan_comp_sigma A B IH).
  - exact (kan_comp_path B a0 a1 IH).
Qed.
