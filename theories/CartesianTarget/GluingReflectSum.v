(** Reflection and reification for C5's gluing family
    (GluingReflectBase.v) at a sum, given them at its parts. Reflection
    of a neutral: its computation reads the neutral, which the clause
    holds as a neutral form of the term. Reification of an injection:
    its payload, glued at every later stage, related to its computation
    in the completeness model ([gtie_out]) and reified at the part,
    gives the normal form of the injection; of a neutral, the clause's
    neutral form, a normal form at the sum. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following the case at Σ of C4's
    GluingReflectSigma.v (CartesianUniverses), for the clause of
    GluingClauses.v at sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingReflectPath.
From Loquat.CartesianTarget Require Import GluingPartsStage NbeSumPart NbeSumComInj NbeRbSum NbeRegularRead
  NbeKanSumInj NbeSemComplete Presupposition.
Import ListNotations.

(** * Payloads *)

(** An injection's payload is related to its computation's in the
    completeness model, as the injection is. *)
Lemma gtie_out bp Gamma T T1 T2 u v c : ty_eq [] Gamma T (TSum T1 T2) ->
  tm_eq [] Gamma u (sinj bp v) (TSum T1 T2) -> creg c -> gtie Gamma T u c ->
  gtie Gamma (spart bp T1 T2) v (cout c).
Proof.
  intros EX Eu Rc Hu tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  pose proof (gtie_conv _ _ _ _ _ _ EX (E_conv _ _ _ _ _ _ Eu (TE_sym _ _ _ _ EX)) Hu tau xi Delta Hxi HD) as P.
  assert (Rd := creg_ren xi _ (creg_shift tau _ Rc)).
  destruct bp; cbn [ty_dsubst ty_ren tm_dsubst tm_ren sinj spart] in P |- *; [set (b := true) | set (b := false)];
    (destruct (cper_sum_part_r b _ _ _ _ _ _ Gr (cper_sym _ _ _ _ _ Gr P) (cpart_sinj b _ _ _)) as [_ P1];
     refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) (cout_ren xi (comp_shift tau c)) (creg_eval _ _ _ Gr)
       (creg_ren _ _ (creg_shift _ _ (creg_out _ Rc))) _);
     exact (cper_ccof _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_out _ Rd) (ccof_out_sinj b _ _ _ Gr)
       (ccof_refl _) (cper_sym _ _ _ _ _ Gr P1))).
Qed.

(** A part's term glued at every later stage, related to its computation
    in the completeness model, reads back to a normal form of it, by
    the part's reification. *)
Lemma gpart_reify l X rho delta PX EX Gamma TX v c : cereg rho ->
  (forall xi s, glu l X (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PX xi s) (EX xi s)) ->
  (forall xi s, grr X (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PX xi s) (EX xi s)) ->
  creg c -> gout EX (fun n => n) dvar Gamma TX v c -> gtie Gamma TX v c -> cper X rho delta c c ->
  exists t, crb X rho delta c t /\ nf_of Gamma TX v t.
Proof.
  intros Gr HX RX Rc Hv Hy Hc.
  assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
  pose proof (cper_eenv _ _ _ _ _ _ _ Gr Gi (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) (seq_sym _ _ (dcomp_id_l _)) Hc)
    as C1.
  destruct (cper_crb_self _ _ _ _ Gi C1) as (t & Ct).
  pose proof (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr HX Hv) as F.
  pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ Gi Rc (HX _ dvar) F) as E1.
  exists t; split.
  - exact (crb_move _ _ _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) (comp_eq_refl _) Ct).
  - exact (proj2 (RX _ dvar) l _ _ _ _ _ E1 F Hy C1 Ct).
Qed.

(** * Normal types and neutrals *)

(** The parts' normal types, read at the identity renaming and stage. *)
Lemma gsum_parts_nfty l A B rho delta PA EA PB EB Gamma T T1 T2 : cereg rho -> wf_ctx [] Gamma ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, glu l B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PB xi s) (EB xi s)) ->
  tyof (TSum A B) rho delta Gamma T -> ty_eq [] Gamma T (TSum T1 T2) -> gsum_parts A B rho delta PA PB Gamma T1 T2 ->
  exists NA NB, nfty_of Gamma T1 NA /\ nfty_of Gamma T2 NB /\ nbety Gamma (TSum T1 T2) (TSum NA NB).
Proof.
  intros Gr Wc HA HB Ht EqT (_ & _ & H).
  assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
  assert (Hxi0 : ren_ok (fun n => n) (dctx dvar Gamma) Gamma) by (rewrite dctx_id; apply ren_ok_id).
  destruct (H dvar _ _ Hxi0 Wc) as [Pa Pb]; rewrite ty_ren_id, ty_dsubst_id in Pa, Pb.
  destruct (glu_tyof _ _ _ _ _ _ _ (HA _ dvar) Gi _ _ Pa) as (NA & Ra & Na & _).
  destruct (glu_tyof _ _ _ _ _ _ _ (HB _ dvar) Gi _ _ Pb) as (NB & Rb & Nb & _).
  exists NA, NB; split; [exact Na | split; [exact Nb |]].
  refine (proj2 (tyof_read _ _ _ _ _ _ Gr (tyof_conv _ _ _ _ _ _ Ht EqT) _)).
  exact (crbty_sum_of _ _ _ _ _ _ (cereg_mono _ Gr)
    (crbty_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) Ra)
    (crbty_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) Rb)).
Qed.

(** A computation cofinal with a neutral's reflection at a sum reads the
    neutral. *)
Lemma reflect_sum_neut A B rho delta c e : cereg rho ->
  rcof (fun m => c m dvar) (fun m => reflect m (TSum A B) (cat rho m) delta e) -> cneut_sum c e.
Proof.
  intros Gr Hq.
  pose proof (rcof_trans _ _ _ Hq (rcof_reflect_sum A B rho delta e (cereg_mono _ Gr))) as C.
  destruct (proj2 C 0) as (m & L).
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho' & delta' & E & _).
  exists m, A, B, rho', delta'; exact E.
Qed.

(** * The case at sums *)

Lemma grr_sum l A B rho delta PA EA PB EB : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, glu l B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PB xi s) (EB xi s)) ->
  (forall xi s, grr A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, grr B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PB xi s) (EB xi s)) ->
  grr (TSum A B) rho delta (gsum_ty A B rho delta PA PB) (gsum_tm A B rho delta PA EA PB EB).
Proof.
  intros Gr HA HB RA RB; split.
  - intros Gamma T u e c (Ht & T1 & T2 & EqT & Hp) He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    split; [exact (Logic.conj Rc (Logic.conj (ne_of_typed _ _ _ _ He) Ht)) |].
    exists T1, T2; split; [exact EqT | split; [exact Hp |]].
    right; right; exists e; split; [exact (reflect_sum_neut _ _ _ _ _ _ Gr Hq) | exact He].
  - intros l' Gamma T u c t0 ((Rc & Tu & Ht) & T1 & T2 & EqT & Hp & H) Gc Hy Hc Hd.
    pose proof (has_ty_wf_ctx _ _ _ _ Tu) as Wc.
    destruct (gsum_parts_nfty _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Wc HA HB Ht EqT Hp) as (NA & NB & Na & Nb & Nq).
    destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | (e & Hn & Hf)]].
    + destruct (cper_sum_part_r true _ _ _ _ _ _ Gr Hc Hl) as [_ C1].
      destruct (gpart_reify _ _ _ _ _ _ _ _ _ _ Gr HA RA (creg_out _ Rc) Hv
        (gtie_out true _ _ _ _ _ _ _ EqT Ev Rc Hy) C1) as (t1 & Ct & N1).
      rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd
        (crb_part true _ _ _ _ _ _ (cereg_mono _ Gr) Rc Hl Ct)).
      exact (nf_of_ty _ _ _ _ _ (nf_inl _ _ _ _ _ _ _ _ Ev Na Nb Nq N1) (TE_sym _ _ _ _ EqT)).
    + destruct (cper_sum_part_r false _ _ _ _ _ _ Gr Hc Hl) as [_ C1].
      destruct (gpart_reify _ _ _ _ _ _ _ _ _ _ Gr HB RB (creg_out _ Rc) Hv
        (gtie_out false _ _ _ _ _ _ _ EqT Ev Rc Hy) C1) as (t1 & Ct & N1).
      rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd
        (crb_part false _ _ _ _ _ _ (cereg_mono _ Gr) Rc Hl Ct)).
      exact (nf_of_ty _ _ _ _ _ (nf_inr _ _ _ _ _ _ _ _ Ev Na Nb Nq N1) (TE_sym _ _ _ _ EqT)).
    + rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd
        (crb_neut _ _ _ _ _ _ Rc (cneut_sum_cneut _ _ Hn))).
      exact (nf_of_ty _ _ _ _ _ (nf_ne_sum _ _ _ _ _ (ne_of_ty _ _ _ _ _ Hf EqT)) (TE_sym _ _ _ _ EqT)).
Qed.

(** * Examples *)

(** A left injection's payload is related to its computation's at the
    left part. *)
Example gtie_out_inl Gamma T1 T2 v c : ty_eq [] Gamma (TSum T1 T2) (TSum T1 T2) ->
  tm_eq [] Gamma (tinl v) (tinl v) (TSum T1 T2) -> creg c -> gtie Gamma (TSum T1 T2) (tinl v) c ->
  gtie Gamma T1 v (cout c).
Proof. exact (gtie_out true Gamma (TSum T1 T2) T1 T2 (tinl v) v c). Qed.
