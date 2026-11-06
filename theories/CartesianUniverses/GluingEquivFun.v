(** A term of C4's gluing family (Gluing.v) along closures the completeness
    model relates, and the function of an equivalence glued at C4's gluing
    family: what a Glue type's [unglue] reads as where its cofibration
    holds. [gl] holds along pairs the model relates ([glu_agree]), so along
    cofinal computations, where [unglue] reads [T]'s value through the
    function of the equivalence at another fuel. Part (n4c4c) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflectionLaws.v
    (CartesianCircle), whose [rglued_unglue_at] applies [glued_ty_equiv]'s
    function, over the clauses of GluingClauses.v. C3's reading [rglued_req]
    is along equal readings; here the model relates the computations.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingAgreeFamily,
    CartesianUniverses.GluingPartsElim, CartesianUniverses.NbeFiberEq,
    CartesianUniverses.NbeGlueCodes, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeUnglueCross, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianUniverses Require Export GluingAgreeFamily GluingPartsElim.
From Loquat.CartesianUniverses Require Import NbeFiberEq NbeRbPi NbeUnglueCross NbeGlueCodes.
Import ListNotations.

(** * Along the model *)

(** A term glued at a closure is glued at a closure the model relates it
    to, with a derivation at each stage there, to the computations the model
    relates. *)
Theorem gl_along l l' A rho delta A' rho' delta' Gamma T u c c' : cereg rho -> cereg rho' ->
  cteq l' A rho delta A' rho' delta' -> cper A' rho' delta' c c' ->
  (forall s, exists P E, glu l A' (cenv_shift s rho') (dcomp s delta') P E) ->
  gl l A rho delta Gamma T u c -> gl l A' rho' delta' Gamma T u c'.
Proof.
  intros Gr Gr' (R & D) Hc Hd H s.
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr' s) as (R' & D' & Tr).
  destruct (H s) as (P & E & D1 & He); destruct (Hd s) as (P' & E' & D2).
  exists P', E'; split; [exact D2 |].
  destruct (glu_agree (Nat.max l l') _ _ _ _ _ _ R' P E P' E' (teq_cumu_max_r _ _ _ _ _ _ _ _ _ D')
    (cereg_shift _ _ Gr) (cereg_shift _ _ Gr')
    (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l _ _) D1) (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l _ _) D2)) as [_ Ag].
  exact (proj1 (Ag _ _ _ _ _ (Tr _ _ (proj1 (cper_iff_r _ _ _ _ _ _ _ _ _ _ Gr Gr' D) Hc))) He).
Qed.

(** * What [gl] and [gty] say at the identity stage *)

Lemma gl_tyof l A rho delta Gamma T u c : cereg rho -> gl l A rho delta Gamma T u c -> tyof A rho delta Gamma T.
Proof.
  intros Gr H; destruct (H dvar) as (P & E & D & He); rewrite dctx_id, ty_dsubst_id in He.
  refine (proj1 (tyof_iff _ _ _ _ _ _ _ (ceenv_shift_dvar _ Gr) (dcomp_id_l _))
    (glu_tm_tyof _ _ _ _ _ _ _ D (cereg_shift _ _ Gr) _ _ _ _ He)).
Qed.

Lemma gl_typed l A rho delta Gamma T u c : gl l A rho delta Gamma T u c -> has_ty [] Gamma u T.
Proof.
  intros H; destruct (H dvar) as (P & E & D & He); rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  exact (glu_tm_typed _ _ _ _ _ _ _ D _ _ _ _ He).
Qed.

Lemma gty_tyof l A rho delta Gamma T : cereg rho -> gty l A rho delta Gamma T -> tyof A rho delta Gamma T.
Proof.
  intros Gr H; destruct (H dvar) as (P & E & D & He); rewrite dctx_id, ty_dsubst_id in He.
  refine (proj1 (tyof_iff _ _ _ _ _ _ _ (ceenv_shift_dvar _ Gr) (dcomp_id_l _))
    (glu_tyof _ _ _ _ _ _ _ D (cereg_shift _ _ Gr) _ _ He)).
Qed.

(** * The function of an equivalence *)

(** The function of an equivalence glued at [equiv T B], applied to a term
    glued at [T], is glued at [B]. Each projection reads the parts named at
    the identity stage, [gl_fst] and [gl_pi_app] relating them to those of
    the later stages; the second part is [B] past a binder, equal to [B] in
    the model. *)
Lemma gl_equiv_app l T B rho delta Gamma T' B' f' u F c : cereg rho -> creg F -> creg c -> wf_ctx [] Gamma ->
  cper (equiv T B) rho delta F F -> cper T rho delta c c ->
  (forall s, exists P E, glu l B (cenv_shift s rho) (dcomp s delta) P E) ->
  gl l (equiv T B) rho delta Gamma (equiv T' B') f' F ->
  gl l T rho delta Gamma T' u c ->
  gtie Gamma T' u c ->
  gty l B rho delta Gamma B' ->
  gl l B rho delta Gamma B' (app (equiv_fun f') u) (capp (cfst F) c).
Proof.
  intros Gr RF Rc Wd HF Hc HdB Hf Hu Hy HB'.
  (* The first projection. *)
  pose proof (cereg_shift dvar _ Gr) as G0.
  assert (E0 := ceenv_shift_dvar _ Gr).
  destruct (Hf dvar) as (P & E & Dg & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ Dg) as (PA & EA & PB & EB & HA & HBc & _ & HE).
  apply HE in He; destruct He as (Hb & T1 & T2 & _ & Hg & _).
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 (ceenv_sym _ _ E0) (seq_sym _ _ (dcomp_id_l _)) RF
    (comp_eq_refl _) Hf) as Hf0.
  pose proof (gl_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0 RF HA HBc Hg Hf0) as H1.
  (* The second part's parts. *)
  set (R1 := cenv_ren (fun n => n) (cenv_shift dvar (cenv_shift dvar rho))) in H1.
  set (D1 := dcomp dvar (dcomp dvar delta)) in H1.
  assert (G1 : cereg R1) by exact (cereg_ren _ _ (cereg_shift dvar _ G0)).
  pose proof (cereg_shift dvar _ G1) as G2.
  pose proof (creg_fst _ RF) as RF1.
  destruct (H1 dvar) as (P1 & E1 & Dp & He1).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He1.
  destruct (glu_pi_inv _ _ _ _ _ _ _ _ Dp) as (PA' & EA' & PB' & EB' & HA' & HB1 & _ & HE').
  apply HE' in He1; destruct He1 as (Hb1 & T11 & T12 & _ & Hg1 & _).
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ G1 G2 (ceenv_sym _ _ (ceenv_shift_dvar _ G1))
    (seq_sym _ _ (dcomp_id_l _)) RF1 (comp_eq_refl _) H1) as H2.
  (* The argument. *)
  set (R3 := cenv_ren (fun n => n) (cenv_shift dvar (cenv_shift dvar R1))).
  set (D3 := dcomp dvar (dcomp dvar D1)).
  assert (G3 : cereg R3) by exact (cereg_ren _ _ (cereg_shift dvar _ G2)).
  assert (Er : ceenv R3 rho).
  { refine (ceenv_trans _ _ _ (ceenv_ren_id_shift _ (cereg_shift dvar _ G1)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_dvar _ G1) _).
    exact (ceenv_trans _ _ _ (ceenv_ren_id_shift _ G0) E0). }
  assert (Sd : seq D3 delta).
  { refine (seq_trans _ _ _ (dcomp_id_l _) _); refine (seq_trans _ _ _ (dcomp_id_l _) _).
    exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)). }
  assert (Hc3 : cper T R3 D3 c c)
    by exact (cper_eenv _ _ _ _ _ _ _ Gr G3 (ceenv_sym _ _ Er) (seq_sym _ _ Sd) Hc).
  pose proof (proj2 Hg1 dvar (fun n => n) Gamma) as H11.
  rewrite dctx_id in H11; destruct (H11 (ren_ok_id _) Wd) as [H12 _].
  rewrite ty_ren_id, ty_dsubst_id in H12.
  pose proof (glu_tyof _ _ _ _ _ _ _ (HA' _ dvar) G3 _ _ H12) as Ty11.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr Er Sd (gl_tyof _ _ _ _ _ _ _ _ Gr Hu) Ty11) as Eq1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G3 (ceenv_sym _ _ Er) (seq_sym _ _ Sd) Rc (comp_eq_refl _)
    (gl_conv _ _ _ _ _ _ _ _ _ _ Gr Hu Eq1 (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Hu)))) as Hu3.
  assert (Hout : gout EA' (fun n => n) dvar Gamma (ty_ren (fun n => n) T11) u c).
  { rewrite ty_ren_id; exact (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ G2 HA' Hu3). }
  assert (Hy1 : gtie Gamma (ty_ren (fun n => n) T11) u c) by (rewrite ty_ren_id; exact (gtie_ty _ _ _ _ _ Eq1 Hy)).
  pose proof (gl_pi_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G2 RF1 HA' HB1 Hg1 H2 _ _ (ren_ok_id _) Wd u c Hc3 Hout Hy1) as H3.
  rewrite tm_ren_id in H3.
  (* Along the model to [B]. *)
  assert (HA0 := cper_equiv_app _ _ _ _ _ _ _ _ Gr HF Hc).
  assert (Rca : creg (capp (cfst F) c)) by exact (creg_app _ _ RF1 Rc).
  assert (Hcp : cper B rho delta (capp (cren (fun n => n) (cfst F)) c) (capp (cfst F) c)).
  { refine (cper_ext _ _ _ _ _ _ _ Gr _ (comp_eq_refl _) _ Rca HA0).
    - exact (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_id _)) (comp_eq_refl _)).
    - exact (creg_app _ _ (creg_ren _ _ RF1) Rc). }
  destruct HA0 as (l' & R & DB & _).
  assert (Gc3 : cereg (ccons c R3)) by exact (cereg_ccons _ _ Rc G3).
  assert (Hm : cteq l' (ty_ren S B) (ccons c R3) D3 B rho delta).
  { apply (proj2 (cteq_ty_ren_l _ _ _ _ _ _ _ _ Gc3 Gr)); exists R.
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ DB Gr Gr) _ _ _ _ G3 Gr (ceenv_sym _ _ Er) (seq_sym _ _ Sd) (ceenv_refl _) (seq_refl _)). }
  pose proof (gl_along _ _ _ _ _ _ _ _ _ _ _ _ _ Gc3 Gr Hm Hcp HdB H3) as H4.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) (gl_tyof _ _ _ _ _ _ _ _ Gr H4)
    (gty_tyof _ _ _ _ _ _ Gr HB')) as Eq2.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr H4 Eq2 (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ H4))).
Qed.

(** * Examples *)

(** The type of a term glued at [bool] is related to [bool]'s closure. *)
Example gl_true_tyof : tyof TBool (fun _ _ _ => RBot) dvar [] TBool.
Proof.
  refine (gl_tyof 0 _ _ _ _ _ ttrue _ _ (gl_true 0)).
  intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
