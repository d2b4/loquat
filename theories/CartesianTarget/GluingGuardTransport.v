(** [transport] in the guarded gluing judgments of C5 (GluingGuard.v):
    a term glued at guarded instances and judged at a type in the
    guarded model is glued at an equal type ([ggsem_tm_conv]); a
    guarded path's application under the binder ([ggsem_papp_shift])
    and its ends ([cgv_path_ends]); and [transport] along a guarded
    path from [u] to [v], its tube and base glued, by
    GluingGuardComLine.v's [ggsem_com_subst1] ([ggsem_transport]).
    Part (n5d5e4c3g4) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardTransport.v
    ([cgsem_transport_cong]), restated over guarded glued
    substitutions, and C5's GluingSemantic.v ([gsem_conv]); the
    instance typed by TransportTyping.v's [has_ty_transport].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingGuardSigma GluingGuardPath GluingGuardComLine
  TransportTyping NfOfUniqueLaws GluingWeaken NbePathEnds NbeKanPair.
From Loquat.CartesianTarget Require Export GluingGuardScontr.
Import ListNotations.

(** * Conversion *)

(** A term glued at guarded instances of [A], judged at [B] in the
    guarded model, with [A] and [B] equal there, is glued at [B]. *)
Lemma ggsem_tm_conv phi Gamma P a k t A B : cgsem_ty_eq phi Gamma P a k A B ->
  cgsem_tm_eq phi Gamma P a k t t B -> ggsem_tm phi Gamma P a k t A -> ggsem_tm phi Gamma P a k t B.
Proof.
  intros EAB Ct H Delta tau rho delta Hg; pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  destruct (H _ _ _ _ Hg) as (l & T & Hl).
  destruct (ggenv_cteq _ _ _ _ _ _ _ _ _ _ _ EAB Hg) as (l' & C).
  pose proof (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Ct Hg) as Pb.
  exists (max l l'), T; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pb Hl).
Qed.

(** * A guarded path *)

Section Path.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm) (S : ty) (q u v : tm).
Hypothesis Vq : cgv_eq phi Gamma P c k q q (TPath (ty_dshift S) u v).

Lemma cgv_path_ends b : cgv_eq phi Gamma P c k (tend b u v) (tend b u v) S.
Proof.
  intros zeta; pose proof (Vq zeta) as H; cbn [ty_dsubst] in H; rewrite ty_dsubst_up_shift in H.
  pose proof (cgsem_papp_end b _ _ _ _ _ _ _ _ _ H) as E; rewrite ty_dsubst1_shift in E.
  replace (tm_dsubst zeta (tend b u v)) with (tend b (tm_dsubst zeta u) (tm_dsubst zeta v))
    by (destruct b; reflexivity).
  exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_tm_sym _ _ _ _ _ _ _ _ E) E).
Qed.

(** The path's application at the bound dimension. *)
Lemma cgv_papp_shift :
  cgv_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift c) (tm_dshift k)
    (papp (tm_dshift q) (dvar 0)) (papp (tm_dshift q) (dvar 0)) (ty_dshift S).
Proof.
  intros zeta; pose proof (cgv_dsubst dshift _ _ _ _ _ _ _ _ Vq zeta) as H.
  change (ty_dsubst dshift (TPath (ty_dshift S) u v)) with (ty_dshift (TPath (ty_dshift S) u v)) in H.
  rewrite ty_dshift_path in H; cbn [ty_dsubst] in H; rewrite ty_dsubst_up_shift in H.
  pose proof (cgsem_papp _ _ _ _ _ _ _ _ _ _ (zeta 0) (zeta 0) H (CartesianInterval_Conj.Entailment.E_refl _ _))
    as E.
  rewrite ty_dsubst1_shift in E; exact E.
Qed.

Hypothesis Iq : ggsem_tm phi Gamma P c k q (TPath (ty_dshift S) u v).
Hypothesis HG : wf_ctx phi (P :: Gamma).

Lemma ggsem_papp_shift :
  ggsem_tm (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift c) (tm_dshift k)
    (papp (tm_dshift q) (dvar 0)) (ty_dshift S).
Proof.
  pose proof (ggsem_tm_dshift _ _ _ _ _ _ _ HG (cgv_at _ _ _ _ _ _ _ _ Vq) Iq) as H.
  pose proof (cgv_dshift _ _ _ _ _ _ _ _ Vq) as C.
  rewrite ty_dshift_path in H, C.
  pose proof (ggsem_T_papp _ _ _ _ _ _ _ _ _ (dvar 0) C H) as E; rewrite ty_dsubst1_shift in E; exact E.
Qed.

End Path.

(** * Transport *)

Section Transport.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (S C : ty) (a : cof) (q u v b : tm).
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckp (cshift_ctx phi) (dshift_ctx (S :: PT :: Gamma)) (ty_dshift C) (ty_dshift C).
Hypothesis WS : wf_ty phi (PT :: Gamma) S.
Hypothesis WC : wf_ty phi (S :: PT :: Gamma) C.
Hypothesis IS : gsem_ty phi (PT :: Gamma) S.
Hypothesis IC : gsem_ty phi (S :: PT :: Gamma) C.
Hypothesis Vq : cgv_eq phi Gamma PT cg kg q q (TPath (ty_dshift S) u v).
Hypothesis Iq : ggsem_tm phi Gamma PT cg kg q (TPath (ty_dshift S) u v).
Hypothesis Iu : ggsem_tm phi Gamma PT cg kg u S.
Hypothesis Iv : ggsem_tm phi Gamma PT cg kg v S.
(** Under [α], the path is constant at [u], at each guarded instance. *)
Hypothesis Eu : forall Delta tau rho delta, ggenv phi Gamma PT cg kg Delta tau rho delta ->
  tm_eq [cshift (csubst delta a)] (dshift_ctx Delta) (papp (tm_dshift (tm_subst tau (tm_dsubst delta q))) (dvar 0))
    (tm_dshift (tm_subst tau (tm_dsubst delta u))) (ty_dshift (ty_subst tau (ty_dsubst delta S))).
Hypothesis It : ggsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
  (tm_dshift b) (ty_subst1 (papp (tm_dshift q) (dvar 0)) (ty_dshift C)).
Hypothesis Vt : cgv_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
  (tm_dshift b) (tm_dshift b) (ty_subst1 (papp (tm_dshift q) (dvar 0)) (ty_dshift C)).
Hypothesis Ib : ggsem_tm phi Gamma PT cg kg b (ty_subst1 u C).
Hypothesis Vb : cgv_eq phi Gamma PT cg kg b b (ty_subst1 u C).

Local Notation w := (papp (tm_dshift q) (dvar 0)).

(** The motive at the path's start, at every substitution of
    dimensions. *)
Lemma cgv_transport_start : forall zeta,
  cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta PT) (csubst zeta cg) (tm_dsubst zeta kg)
    (ty_dsubst zeta (ty_subst1 u C)) (ty_dsubst zeta (ty_subst1 (papp q d0) C)).
Proof.
  intros zeta; pose proof (Vq zeta) as H; cbn [ty_dsubst] in H; rewrite ty_dsubst_up_shift in H.
  pose proof (cgsem_papp_end false _ _ _ _ _ _ _ _ _ H) as E; rewrite ty_dsubst1_shift in E.
  rewrite !ty_dsubst_subst1.
  exact (cgsem_ty_subst1 _ _ _ _ _ _ _ _ _ _
    (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ (proj1 (proj2 judg_dsubst) _ _ _ WC zeta)))
    (cgsem_tm_sym _ _ _ _ _ _ _ _ E)).
Qed.

(** The typing of the transport's instance at the path's end. *)
Lemma ggtm_eq_transport :
  ggtm_eq phi Gamma PT cg kg (transport C a q b) (transport C a q b) (ty_subst1 (papp q d1) C).
Proof.
  pose proof (wf_ty_wf_ctx _ _ _ WS) as HG.
  pose proof (cgv_path_ends _ _ _ _ _ _ _ _ _ Vq false) as Vu; cbn [tend] in Vu.
  assert (IP : ggsem_ty phi Gamma PT cg kg (TPath (ty_dshift S) u v)).
  { apply ggsem_W_path; [exact (fun zeta => proj1 (Vq zeta)) | exact (ggsem_ty_of _ _ _ _ _ _ (gsem_ty_dshift _ _ _ WS IS))
      | intros bb; rewrite ty_dsubst1_shift; exact (cgv_path_ends _ _ _ _ _ _ _ _ _ Vq bb)
      | intros bb; rewrite ty_dsubst1_shift; destruct bb; assumption]. }
  pose proof (ggsem_ty_subst1 _ _ _ _ _ _ _ _ WS WC IS IC Vu Iu) as IB.
  intros Delta tau rho delta Hg.
  pose proof (genv_wf_ty _ _ _ _ _ _ (proj1 Hg) _ (W_sigma _ _ _ _ WS WC)) as HSg.
  cbn [ty_dsubst ty_subst] in HSg; destruct (wf_sigma_inv _ _ _ _ HSg) as (_ & WC0).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ IP Iq _ _ _ _ Hg) as (lq & Gq).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ (ggsem_ty_of _ _ _ _ _ _ IS) Iu _ _ _ _ Hg) as (lu & Gu).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ IB Ib _ _ _ _ Hg) as (lb & Gb).
  pose proof (gl_typed _ _ _ _ _ _ _ _ Gq) as Tq; cbn [ty_dsubst ty_subst] in Tq.
  rewrite ty_dsubst_up_shift, ty_subst_dshift in Tq.
  pose proof (gl_typed _ _ _ _ _ _ _ _ Gb) as Tb; rewrite ty_dsubst_subst1, ty_subst_subst1 in Tb.
  pose proof (has_ty_transport _ _ _ _ _ _ _ _ _ WC0 Tq (gl_typed _ _ _ _ _ _ _ _ Gu) (Eu _ _ _ _ Hg) Tb) as Tt.
  pose proof (E_papp1 _ _ _ _ _ _ Tq) as E1; rewrite ty_dsubst1_shift in E1.
  rewrite tm_dsubst_transport, tm_subst_transport, ty_dsubst_subst1, ty_subst_subst1.
  apply Typing.E_refl, (T_conv _ _ _ _ _ Tt).
  exact (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ WC0) (E_sym _ _ _ _ _ E1)).
Qed.

Theorem ggsem_transport_line :
  ggsem_tm phi Gamma PT cg kg (transport C a q b) (ty_subst1 (papp q d1) C).
Proof.
  pose proof (wf_ty_wf_ctx _ _ _ WS) as HG.
  destruct (ckp_eq _ _ _ _ K) as (_ & l & HCl).
  pose proof (cgv_papp_shift _ _ _ _ _ _ _ _ _ Vq) as Vw.
  assert (E0 := cgv_transport_start dvar).
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
    csubst_id, !tm_dsubst_id, !ty_dsubst_id in E0.
  pose proof (cgsem_tm_conv _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ Vb) E0) as Cb0.
  rewrite <- ty_dsubst1_transport_line; unfold transport.
  apply (ggsem_com_subst1 l _ _ _ _ _ (ty_dshift S) (ty_dshift C) w).
  - rewrite ty_dsubst1_transport_line; exact ggtm_eq_transport.
  - exact (wf_ty_dshift _ _ _ WS).
  - exact (wf_ty_dshift _ _ _ WC).
  - exact (gsem_ty_dshift _ _ _ WS IS).
  - exact (gsem_ty_dshift _ _ _ WC IC).
  - exact HCl.
  - exact (ckan_line_ckp _ _ l _ _ K).
  - exact Vw.
  - exact (ggsem_papp_shift _ _ _ _ _ _ _ _ _ Vq Iq HG).
  - intros zeta; rewrite ty_dsubst_subst1.
    exact (cgsem_ty_subst1 _ _ _ _ _ _ _ _ _ _ (ckp_eq _ _ _ _ (ckp_dsubst zeta _ _ _ _ K)) (Vw zeta)).
  - exact It.
  - exact Vt.
  - rewrite ty_dsubst1_transport_line; exact (ggsem_tm_conv _ _ _ _ _ _ _ _ E0 Cb0 Ib).
  - rewrite ty_dsubst1_transport_line; intros zeta.
    exact (cgsem_tm_conv _ _ _ _ _ _ _ _ _ (Vb zeta) (cgv_transport_start zeta)).
  - rewrite tm_dsubst1_shift, ty_dsubst1_transport_line.
    refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ Cb0); intros z Hz; apply E_hyp; now right.
Qed.

(** [transport] along the path, glued at the path's end [v]. *)
Theorem ggsem_transport : ggsem_tm phi Gamma PT cg kg (transport C a q b) (ty_subst1 v C).
Proof.
  pose proof (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WC)) as HC.
  pose proof (cgsem_papp_end true _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ Vq)) as E1.
  cbn [dend tend] in E1; rewrite ty_dsubst1_shift in E1.
  refine (ggsem_tm_conv _ _ _ _ _ _ _ _ (cgsem_ty_subst1 _ _ _ _ _ _ _ _ _ _ HC E1) _ ggsem_transport_line).
  exact (cgsem_transport_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HU K HC (E_hyp _ _ (in_eq _ _))
    (E_hyp _ _ (in_eq _ _)) (cgv_at _ _ _ _ _ _ _ _ Vq) (cgv_at _ _ _ _ _ _ _ _ (cgv_papp_shift _ _ _ _ _ _ _ _ _ Vq))
    (cgv_at _ _ _ _ _ _ _ _ Vt) (cgv_at _ _ _ _ _ _ _ _ Vb)).
Qed.

End Transport.
