(** Instances and computable substitutions under binders, for the
    fundamental lemma of open terms of C1c (OpenFundamental.v): a
    judgment's binder of a dimension or of a term, after an instance of
    dimensions and a computable substitution, followed by a further
    substitution of dimensions and a renaming, is again an instance
    and a computable substitution; the premises of [com] hold at an
    instance; and the family of a Π or a Σ type whose parts are
    computable at every instance is computable.

    Source: Written here, following C1b's OpenFundamental.v
    (CartesianPaths), whose lemmas for the binder of a dimension and
    for the premises of [com] these restate for C1c's syntax, and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Remark 4.2 (5) (p. 17), by which the premises of the
    rules for Π and Σ come down to the computability of the family's
    parts at every instance.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.OpenSubst,
    CartesianPiSigma.CofStability, CartesianPiSigma.Injectivity,
    CartesianPiSigma.KanTyping,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export OpenSubst.
From Loquat.CartesianPiSigma Require Import CofStability Injectivity KanTyping.
Import ListNotations.

(** * Going under a binder of a dimension *)

(** An instance of a judgment's binder of a dimension, after an
    instance [ρ] and a computable substitution [τ], is an instance
    and a computable substitution of the judgment under the binder. *)
Lemma binder_inst phi Gamma rho tau Delta rho' r :
  sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  sat (dscons r (fun m => dsubst rho' (rho m))) (cshift_ctx phi) /\
  osub (fun n => tm_dsubst rho' (tau n))
    (dctx (dscons r (fun m => dsubst rho' (rho m))) (dshift_ctx Gamma)) (dctx rho' Delta).
Proof.
  intros Hs Hos; split; [now apply sat_shift, sat_comp |].
  rewrite dctx_dscons_dshift, <- dctx_comp; now apply osub_dsubst.
Qed.

Lemma ty_binder_inst r rho' tau rho A :
  ty_dsubst (dscons r rho') (ty_subst (dlift tau) (ty_dsubst (dup rho) A))
  = ty_subst (fun n => tm_dsubst rho' (tau n))
      (ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) A).
Proof.
  rewrite ty_dsubst_subst, ty_dsubst_dup_dscons; apply ty_subst_ext; intros n.
  apply tm_dsubst_dscons_dshift.
Qed.

Lemma tm_binder_inst r rho' tau rho t :
  tm_dsubst (dscons r rho') (tm_subst (dlift tau) (tm_dsubst (dup rho) t))
  = tm_subst (fun n => tm_dsubst rho' (tau n))
      (tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t).
Proof.
  rewrite tm_dsubst_subst, tm_dsubst_comp, (tm_dsubst_ext t _ _ (dup_dscons rho rho' r)).
  apply tm_subst_ext; intros n; apply tm_dsubst_dscons_dshift.
Qed.

(** * A stage of an instance and a substitution *)

(** After an instance [ρ] and a substitution [τ], a substitution of
    dimensions [ρ'] and a renaming [ξ] give the instance [ρ'∘ρ] and the
    substitution [ξ∘ρ'∘τ]. *)
Lemma ty_stage xi rho' tau rho A :
  ty_ren xi (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A)))
  = ty_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (ty_dsubst (fun m => dsubst rho' (rho m)) A).
Proof. now rewrite ty_dsubst_subst, ty_dsubst_comp, ty_ren_subst. Qed.

Lemma tm_stage xi rho' tau rho t :
  tm_ren xi (tm_dsubst rho' (tm_subst tau (tm_dsubst rho t)))
  = tm_subst (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
      (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. now rewrite tm_dsubst_subst, tm_dsubst_comp, tm_ren_subst. Qed.

Lemma up_stage xi rho' tau n :
  tm_ren (up_ren xi) (tm_dsubst rho' (up tau n))
  = up (fun n => tm_ren xi (tm_dsubst rho' (tau n))) n.
Proof.
  destruct n as [|n]; [reflexivity |]; cbn [up scons].
  rewrite tm_dsubst_ren, !tm_ren_comp; apply tm_ren_ext; now intros [|m].
Qed.

Lemma ty_stage_up xi rho' tau rho B :
  ty_ren (up_ren xi) (ty_dsubst rho' (ty_subst (up tau) (ty_dsubst rho B)))
  = ty_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
      (ty_dsubst (fun m => dsubst rho' (rho m)) B).
Proof. rewrite ty_stage; apply ty_subst_ext, up_stage. Qed.

Lemma tm_stage_up xi rho' tau rho t :
  tm_ren (up_ren xi) (tm_dsubst rho' (tm_subst (up tau) (tm_dsubst rho t)))
  = tm_subst (up (fun n => tm_ren xi (tm_dsubst rho' (tau n))))
      (tm_dsubst (fun m => dsubst rho' (rho m)) t).
Proof. rewrite tm_stage; apply tm_subst_ext, up_stage. Qed.

Lemma osub_stage rho tau Gamma Delta rho' xi Delta' :
  osub tau (dctx rho Gamma) Delta -> ren_ok xi (dctx rho' Delta) Delta' ->
  wf_ctx [] Delta' ->
  osub (fun n => tm_ren xi (tm_dsubst rho' (tau n)))
    (dctx (fun m => dsubst rho' (rho m)) Gamma) Delta'.
Proof.
  intros Hos Hxi HD; rewrite <- dctx_comp.
  exact (osub_ren _ _ _ _ _ (osub_dsubst rho' _ _ _ Hos) Hxi HD).
Qed.

(** A computable substitution restricted to the tail of its context. *)
Lemma osub_tail tau A Gamma Delta :
  osub tau (A :: Gamma) Delta -> osub (fun n => tau (S n)) Gamma Delta.
Proof.
  intros [HD H]; split; [exact HD |]; intros n B Hn.
  pose proof (H _ _ (in_there _ _ A _ Hn)) as H'.
  rewrite ty_subst_ren in H'; exact H'.
Qed.

(** * The premises of [com] at an instance and a substitution *)

Lemma kan_ok_inst_ctx phi Gamma A r r' a t b rho :
  kan_ok phi Gamma A r r' a t b -> sat rho phi ->
  kan_ok [] (dctx rho Gamma) (ty_dsubst (dup rho) A) (dsubst rho r) (dsubst rho r')
    (csubst rho a) (tm_dsubst (dup rho) t) (tm_dsubst rho b).
Proof.
  intros HK Hs; destruct (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as (HA & Ht & Hb & Htb).
  pose proof (sat_le _ _ Hs) as Hle.
  split; [| split; [| split]].
  - exact (proj1 (proj2 judg_cof_le) _ _ _ HA _ (cof_le_shift _ _ Hle)).
  - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht _
      (cof_le_cons _ _ _ (cof_le_shift _ _ Hle))).
  - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hb _ Hle).
  - exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Htb _ (cof_le_cons _ _ _ Hle)).
Qed.

Lemma kan_ok_subst Gamma Delta tau A r r' a t b :
  kan_ok [] Gamma A r r' a t b -> subst_ok [] tau Gamma Delta -> wf_ctx [] Delta ->
  kan_ok [] Delta (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t)
    (tm_subst tau b).
Proof.
  intros (HA & Ht & Hb & Htb) Hsub HD.
  pose proof (subst_ok_dshift _ _ _ _ Hsub) as Hsub'.
  pose proof (wf_ctx_dshift _ _ HD) as HD'.
  split; [| split; [| split]].
  - exact (proj1 (proj2 judg_subst) _ _ _ HA _ _ Hsub' HD').
  - exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Ht _ _ (subst_ok_cof _ _ _ _ _ Hsub')
             (wf_ctx_cof_weaken _ _ _ HD')).
  - rewrite <- ty_subst_dsubst1; exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Hb _ _ Hsub HD).
  - rewrite <- ty_subst_dsubst1, <- tm_subst_dsubst1.
    exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ Htb _ _
             (subst_ok_cof _ _ _ _ _ Hsub) (wf_ctx_cof_weaken _ _ _ HD)).
Qed.

(** * The family of a Π or a Σ type *)

(** Computability of a type at every instance and computable
    substitution, the statement of the fundamental lemma for types. *)
Definition ofund_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompty Delta (ty_subst tau (ty_dsubst rho A)).

(** A family whose parts are computable at every instance is
    computable, the equality of its instances at equal arguments
    coming from its well-formedness. *)
Lemma ocompfam_inst phi Gamma A B rho tau Delta :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B ->
  sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B)).
Proof.
  intros HA HB IHA IHB Hs Hos rho' xi Delta' Hxi HD.
  pose proof (osub_stage _ _ _ _ _ _ _ Hos Hxi HD) as Hos'.
  pose proof (sat_comp _ rho' _ Hs) as Hs'.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ (W_pi _ _ _ _ HA HB))
    as Hw.
  pose proof (wf_ty_ren _ _ _ xi _ Hxi HD (wf_ty_dsubst rho' _ _ Hw)) as Hw'.
  cbn [ty_subst ty_dsubst ty_ren] in Hw'; apply wf_pi_inv in Hw' as [_ HB'].
  split; [| split].
  - rewrite ty_stage; exact (IHA _ _ _ Hs' Hos').
  - intros a Ha; rewrite ty_stage_up, ty_subst1_up.
    rewrite ty_stage in Ha; exact (IHB _ _ _ Hs' (osub_scons _ _ _ _ _ Hos' Ha)).
  - intros a a' Ha _ Haa.
    exact (ty_eq_subst1_arg _ _ _ _ _ _ HD HB' (ocomp_typed _ _ _ Ha) Haa).
Qed.

Lemma ocompty_bool_wf Delta : wf_ctx [] Delta -> ocompty Delta TBool.
Proof. intros HD; apply ocompty_bool; split; [exact HD | split; [now apply W_bool | exact I]]. Qed.

(** A computable family at the stage itself. *)
Lemma ocompfam_here Gamma A B :
  ocompfam Gamma A B -> wf_ctx [] Gamma ->
  ocompty Gamma A /\ (forall a, ocomp Gamma A a -> ocompty Gamma (ty_subst1 a B)).
Proof.
  intros H HG; pose proof (ocompfam_stage _ _ _ dvar H) as H'.
  rewrite dctx_id, !ty_dsubst_id in H'; destruct (H' HG) as (H1 & H2 & _); now split.
Qed.

(** * Examples *)

(** The identity substitution of the empty context is computable. *)
Example osub_nil : osub var [] [].
Proof. split; [apply C_nil | intros n A Hn; inversion Hn]. Qed.
