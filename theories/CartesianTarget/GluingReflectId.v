(** Reflection and reification for C5's gluing family
    (GluingReflectBase.v) at an identity type, given them at its type
    and its path type. Reflection of a neutral: its computation reads
    the neutral, which the clause holds as a neutral form of the term.
    Reification of a pair: its path, glued at every later stage and
    related to its computation in the completeness model
    ([gtie_idpath]), is reified at the path type; the endpoints, which
    the clause holds alike, at the type; the pair's cofibration is
    equivalent to its reading ([cread_entails]). Of a neutral, the
    clause's neutral form, a normal form at the identity type. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following the case at Σ of C4's
    GluingReflectSigma.v (CartesianUniverses), for the clause of
    GluingClauses.v at identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Faces.
From Loquat.CartesianTarget Require Export GluingReflectSum.
From Loquat.CartesianTarget Require Import NbeCofSumId GluingS1Per NbeIdPart NbeIdComPair NbeSemId NbeKanIdPair NbeRbId
  NbeSemIdJRead Presupposition NbeSemComplete NbeRegularRead.
Import ListNotations.

(** * Paths and endpoints *)

(** A pair's path is related to its computation's in the completeness
    model, as the pair is. *)
Lemma gtie_idpath Gamma T T1 t0 t1 u cf p c : ty_eq [] Gamma T (TId T1 t0 t1) ->
  tm_eq [] Gamma u (idpair cf p) (TId T1 t0 t1) -> creg c -> gtie Gamma T u c ->
  gtie Gamma (TPath (ty_dshift T1) t0 t1) p (cidpath c).
Proof.
  intros EX Eu Rc Hu tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  pose proof (gtie_conv _ _ _ _ _ _ EX (E_conv _ _ _ _ _ _ Eu (TE_sym _ _ _ _ EX)) Hu tau xi Delta Hxi HD) as P.
  cbn [ty_dsubst ty_ren tm_dsubst tm_ren] in P.
  rewrite ty_dsubst_tpath_shift; cbn [ty_ren]; rewrite ty_ren_dshift.
  assert (Rd := creg_ren xi _ (creg_shift tau _ Rc)).
  pose proof (proj2 (cper_id_path_r _ _ _ _ _ _ _ _ Gr (cper_sym _ _ _ _ _ Gr P) (idpair_cidp0 _ _ _ _))) as P1.
  refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) (cidpath_ren xi (comp_shift tau c)) (creg_eval _ _ _ Gr)
    (creg_ren _ _ (creg_shift _ _ (creg_idpath _ Rc))) _).
  exact (cper_ccof _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_idpath _ Rd) (ccof_eval_idpath _ _ _ _ Gr)
    (ccof_refl _) (cper_sym _ _ _ _ _ Gr P1)).
Qed.

(** The endpoints of a type related to itself are related to
    themselves. *)
Lemma cper_id_ends A a0 a1 rho delta c : cereg rho -> cper (TId A a0 a1) rho delta c c ->
  cper A rho delta (ceval a0 rho delta) (ceval a0 rho delta) /\
  cper A rho delta (ceval a1 rho delta) (ceval a1 rho delta).
Proof.
  intros Gr (l & R & D & _).
  destruct (teq_id_inv _ _ _ _ _ _ _ _ _ _ _ _ _ D) as (RA & RP & HA & _ & _ & H0 & H1).
  assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
  assert (Ei := ceenv_ren_id_shift _ Gr).
  split; refine (cper_move _ _ _ _ _ _ _ _ _ Gi Gr Ei (dcomp_id_l _) (comp_eq_eval _ _ _ _ _ Ei (dcomp_id_l _))
    (comp_eq_eval _ _ _ _ _ Ei (dcomp_id_l _)) (creg_eval _ _ _ Gr) (creg_eval _ _ _ Gr) _);
    apply (cper_iff l _ _ _ _ _ _ _ _ _ Gi Gi (HA _ _)); [exact (H0 _ _) | exact (H1 _ _)].
Qed.

(** The type's normal type and the endpoints' normal forms, the
    endpoints reified at the type. *)
Lemma gid_parts_nf l A a0 a1 rho delta PA EA PP Gamma T T1 t0 t1 c : cereg rho -> wf_ctx [] Gamma ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, grr A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  cper (TId A a0 a1) rho delta c c -> tyof (TId A a0 a1) rho delta Gamma T -> ty_eq [] Gamma T (TId T1 t0 t1) ->
  gid_parts A a0 a1 rho delta PA EA PP Gamma T1 t0 t1 ->
  exists NA n0 n1, nfty_of Gamma T1 NA /\ nf_of Gamma T1 t0 n0 /\ nf_of Gamma T1 t1 n1 /\
    nbety Gamma (TId T1 t0 t1) (TId NA n0 n1).
Proof.
  intros Gr Wc HA RA Hc Ht EqT (_ & H & K0 & K1).
  assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
  assert (Hxi0 : ren_ok (fun n => n) (dctx dvar Gamma) Gamma) by (rewrite dctx_id; apply ren_ok_id).
  destruct (H dvar _ _ Hxi0 Wc) as [Pa _]; rewrite ty_ren_id, ty_dsubst_id in Pa.
  destruct (glu_tyof _ _ _ _ _ _ _ (HA _ dvar) Gi _ _ Pa) as (NA & Ra & Na & _).
  destruct (cper_id_ends _ _ _ _ _ _ Gr Hc) as [C0 C1].
  destruct (gpart_reify _ _ _ _ _ _ _ _ _ _ Gr HA RA (creg_eval _ _ _ Gr) (proj1 K0) (proj2 K0) C0) as (n0 & R0 & N0).
  destruct (gpart_reify _ _ _ _ _ _ _ _ _ _ Gr HA RA (creg_eval _ _ _ Gr) (proj1 K1) (proj2 K1) C1) as (n1 & R1 & N1).
  exists NA, n0, n1; split; [exact Na | split; [exact N0 | split; [exact N1 |]]].
  refine (proj2 (tyof_read _ _ _ _ _ _ Gr (tyof_conv _ _ _ _ _ _ Ht EqT) _)).
  exact (crbty_id_of _ _ _ _ _ _ _ _ Gr (crbty_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) Ra) R0 R1).
Qed.

(** A cofibration's reading is equivalent to it. *)
Lemma cread_entails a : entails [cread a] a /\ entails [a] (cread a).
Proof.
  unfold cread; destruct (decide [] a) eqn:D.
  - pose proof (Decision.decide_sound _ _ D) as H; split; apply entails_complete; intros s _.
    + exact (entails_sound _ _ H s (fun c (Hc : In c []) => match Hc with end)).
    + unfold ctop; cbn; reflexivity.
  - destruct (Faces.ccanon_entails a D) as [H1 H2]; exact (Logic.conj H2 H1).
Qed.

(** A computation cofinal with a neutral's reflection at an identity type
    reads the neutral. *)
Lemma reflect_id_neut A a0 a1 rho delta c e : cereg rho ->
  rcof (fun m => c m dvar) (fun m => reflect m (TId A a0 a1) (cat rho m) delta e) -> cneut_id c e.
Proof.
  intros Gr Hq.
  pose proof (rcof_trans _ _ _ Hq (rcof_reflect_id A a0 a1 rho delta e (cereg_mono _ Gr))) as C.
  destruct (proj2 C 0) as (m & L).
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho' & delta' & E & _).
  exists m, A, a0, a1, rho', delta'; exact E.
Qed.

(** * The case at identity types *)

Lemma grr_id l A a0 a1 rho delta PA EA PP EP : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, glu l (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
     (PP xi s) (EP xi s)) ->
  (forall xi s, grr A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s, grr (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
     (PP xi s) (EP xi s)) ->
  grr (TId A a0 a1) rho delta (gid_ty A a0 a1 rho delta PA EA PP) (gid_tm A a0 a1 rho delta PA EA PP EP).
Proof.
  intros Gr HA HP RA RP; split.
  - intros Gamma T u e c (Ht & T1 & t0 & t1 & EqT & Hp) He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    split; [exact (Logic.conj Rc (Logic.conj (ne_of_typed _ _ _ _ He) Ht)) |].
    exists T1, t0, t1; split; [exact EqT | split; [exact Hp |]].
    right; exists e; split; [exact (reflect_id_neut _ _ _ _ _ _ _ Gr Hq) | exact He].
  - intros l' Gamma T u c t' ((Rc & Tu & Ht) & T1 & t0 & t1 & EqT & Hp & H) Gc Hy Hc Hd.
    destruct H as [(cf & cf' & p & Hcp & F1 & F2 & Eu & Ep & Hw) | (e & Hn & Hf)].
    + pose proof (has_ty_wf_ctx _ _ _ _ Tu) as Wc.
      destruct (gid_parts_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Wc HA RA Hc Ht EqT Hp)
        as (NA & n0 & n1 & Na & N0 & N1 & Nq).
      pose proof (proj2 (cper_id_path_r _ _ _ _ _ _ _ _ Gr Hc Hcp)) as C1.
      destruct (gpart_reify _ _ _ _ _ _ _ _ _ _ Gr HP RP (creg_idpath _ Rc) Hw
        (gtie_idpath _ _ _ _ _ _ _ _ _ EqT Eu Rc Hy) C1) as (tp & Ctp & Np).
      rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd
        (crb_idpair _ _ _ _ _ _ _ _ (cereg_mono _ Gr) Rc Hcp Ctp)).
      destruct (cread_entails cf') as [R1 R2].
      pose proof (entails_one_trans _ _ _ F1 R2) as Q1; pose proof (entails_one_trans _ _ _ R1 F2) as Q2.
      refine (nf_of_ty _ _ _ _ _ (nf_idpair _ _ _ _ _ _ _ _ _ _ _ _ _ Na Nq N0 N1 Np) (TE_sym _ _ _ _ EqT)).
      * refine (E_trans _ _ _ _ _ _ Eu (E_idpair _ _ _ _ _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Eu))
          (Logic.conj Q1 Q2) (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ Np)) Ep)).
      * refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Ep _ _).
        intros c0 [<- | []]; exact Q2.
    + rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd
        (crb_neut_id _ _ _ _ _ _ _ Rc (cneut_id_cneut _ _ Hn))).
      exact (nf_of_ty _ _ _ _ _ (nf_ne_id _ _ _ _ _ _ (ne_of_ty _ _ _ _ _ Hf EqT)) (TE_sym _ _ _ _ EqT)).
Qed.

(** * Examples *)

(** A cofibration that always holds reads as the true cofibration, which
    entails it. *)
Example cread_entails_top a : decide [] a = true -> entails [ctop] a.
Proof. intros D; pose proof (proj1 (cread_entails a)) as H; unfold cread in H; rewrite D in H; exact H. Qed.
