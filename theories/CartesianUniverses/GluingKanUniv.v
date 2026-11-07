(** A composition at a universe in C4's gluing family. Given a composition's premises at [TU j], it is
    tied to its value at the closure ([gtie_com_univ], so [gkan_tie_univ]), by the completeness model's Kan
    predicate at the universe between the context's environment and the closure, whose premises are the
    ties of the tube and of the base. Off its cofibration the composition reads as [com_u], whose parts are
    GluingComUGiven.v's [gglue_given_com_u] and whose code GluingCodeGlueGiven.v's [gcode_glue_given] glues,
    the Glue type's relation to its closure coming from the tie ([gcom_univ_off]). So the Kan predicate at a
    universe holds, given it at the level below ([gkan_univ]). Part (n4e6d4) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeKanUniv.v's [ckan_at_univ], the same case in the completeness
    model, and the paper's composition in the universe by way of [com_u] (ComU.v). C3 (CartesianCircle) has
    no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Import GluingCodeGlue GluingCoeFunTy GluingComUGiven GluingComUParts GluingEnvStage GluingFillAt GluingPathConst GluingTieMove NbeKanLeftSubst NbeKanUGlueOff NbeNeApp NbeSemCodesGlue NbeSemComplete NbeSimClo NfOfUnique Presupposition.
Import ListNotations.

(** * A tube's tie *)

(** A tube's reading in the environment of a context, from its tie at a later stage. *)
Lemma cper_univ_tube_read j Theta u U E0 D0 s x rho1 d1 : wf_ctx [] Theta -> cereg E0 ->
  has_ty [] (dctx s Theta) (tm_dsubst (dscons x s) u) (TU j) ->
  gtie (dctx s Theta) (TU j) (tm_dsubst (dscons x s) u) (ctube U E0 D0 s x) ->
  cper (TU j) rho1 d1 (ctube u (cenv_id Theta) dvar s x) (ctube U E0 D0 s x).
Proof.
  intros HT G0 Ht Y.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Theta (fun n => n))) as Gs.
  pose proof (cereg_shift s _ G0) as G1.
  pose proof (cereg_cenv_ctx (dctx s Theta) (fun n => n)) as GS.
  pose proof (cper_trans _ _ _ _ _ _ GS (cper_sym _ _ _ _ _ GS (cper_env_stage s Theta _ _ HT Ht))
    (gtie_id _ _ _ _ (proj1 judg_dsubst _ _ HT s) (creg_eval _ _ _ G1) Y)) as R.
  apply (cper_univ_move _ (cenv_id (dctx s Theta)) dvar).
  assert (Ql : seq (dcomp dvar (dscons x s)) (dscons x (dcomp s dvar))).
  { intros [| i]; [exact (dsubst_id _) | exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _)) i)]. }
  pose proof (cper_csim_r _ _ _ _ _ _ _ GS (creg_eval _ _ _ Gs) (creg_eval _ _ _ G1) (csim_dsubst_at (dscons x s) u _ dvar) (csim_refl _) R) as R1.
  exact (cper_l_eq _ _ _ _ _ _ GS (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Ql) R1).
Qed.


(** A tube's value at a closure moved to the tube of its instance at the identity stage. *)
Lemma cper_tube_stage X E F c U E0 D0 s x : cereg E -> cereg E0 ->
  cper X E F c (ctube U E0 D0 s x) -> cper X E F c (ctube (tm_dsubst (dup D0) U) E0 dvar s x).
Proof.
  intros GE G0 P; pose proof (cereg_shift s _ G0) as G1.
  assert (Qr : seq (dscons x (dcomp s D0)) (dcomp (dscons x (dcomp s dvar)) (dup D0))).
  { intros [| i]; [reflexivity |]; unfold dup, dcomp; cbn [dscons]; rewrite dsubst_comp; apply dsubst_ext; intros k; reflexivity. }
  refine (cper_r_sim _ _ _ _ _ _ GE (creg_eval _ _ _ G1) (csim_dsubst_at (dup D0) U _ _) _).
  exact (cper_r_eq _ _ _ _ _ _ GE (creg_eval _ _ _ G1) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Qr) P).
Qed.

Section Tie.
Variables (l j : nat) (rho : cenv) (delta : stage) (Delta : list ty) (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TU j) rho delta Delta (TU j) r r' a t b T B).

Theorem gtie_com_univ : gtie Delta (TU j) (com (TU j) (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
  (ceval (com (TU j) r r' a T B) rho delta).
Proof.
  apply gtie_of_stage; [exact G |]; intros tau xi Theta Hxi HT.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  cbn [ty_ren ty_dsubst tm_ren tm_dsubst].
  rewrite ?dsubst_dcomp, ?csubst_comp.
  assert (Sa : forall sigma, sat (dcomp sigma dvar) (csubst (dcomp tau delta) a) -> sat (dcomp (dcomp sigma tau) delta) a).
  { intros sigma Ha; exact (proj1 (sat_csubst_dcomp a delta tau sigma) (proj1 (sat_ext _ _ _ (dcomp_id_r sigma)) Ha)). }
  assert (Hs : forall s, ren_ok xi (dctx (dcomp s tau) Delta) (dctx s Theta)).
  { intros s; pose proof (ren_ok_dsubst s _ _ _ Hxi) as Hk; rewrite dctx_comp in Hk; exact Hk. }
  assert (Tub : forall sigma x, sat (dcomp sigma dvar) (csubst (dcomp tau delta) a) ->
    cper (TU j) (cenv_id Theta) dvar (ctube (tm_ren xi (tm_dsubst (dup tau) t)) (cenv_id Theta) dvar sigma x)
      (ctube T (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta) sigma x)).
  { intros sigma x Ha; pose proof (Sa _ Ha) as S1.
    destruct (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H (dcomp sigma tau) x S1) as (P & Q & D & He).
    pose proof (glu_tm_typed _ _ _ _ _ _ _ D _ _ _ _ He) as Ty.
    apply (cper_univ_tube_read j _ _ _ _ _ _ _ _ _ HT Gx).
    - rewrite tm_inst_later; exact (has_ty_ren _ _ _ _ _ _ (Hs sigma) (wf_ctx_dsubst _ _ HT) Ty).
    - rewrite tm_inst_later.
      refine (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (cereg_shift sigma _ Gx)) (comp_eq_tube_later _ _ _ _ _ _ _ G) _).
      exact (gtie_ren xi _ _ _ _ _ (creg_eval _ _ _ (cereg_shift _ _ G)) (Hs sigma) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x S1)). }
  pose proof (gtie_stage _ _ _ B _ _ _ _ _ G Hxi HT (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hb.
  pose proof (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H tau xi Theta Hxi HT) as Yb.
  cbn [ty_ren ty_dsubst ty_dsubst1] in Hb, Yb.
  pose proof (creg_eval B _ delta G) as RB.
  assert (Ln : forall sigma x, cteq (S j) (TU j) (cenv_shift sigma (cenv_id Theta)) (dscons x (dcomp sigma dvar))
      (TU j) (cenv_shift sigma (cenv_ren xi (cenv_shift tau rho))) (dscons x (dcomp sigma dvar))).
  { intros sigma x; eexists; exact (teq_univ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r j) (fun _ _ => iff_refl _)). }
  pose proof (ckan_at_univ (S j) j _ _ dvar GT Gx (cuniv_all_el j _ _ dvar GT Gx) (cuhyps_kan_all j _ _ dvar GT Gx)
    (dsubst tau (dsubst delta r)) (dsubst tau (dsubst delta r)) (dsubst tau (dsubst delta r')) (dsubst tau (dsubst delta r'))
    (csubst (dcomp tau delta) a) (csubst (dcomp tau delta) a) (tm_ren xi (tm_dsubst (dup tau) t)) (tm_dsubst (dup (dcomp tau delta)) T)
    (tm_ren xi (tm_dsubst tau b)) (tm_dsubst (dcomp tau delta) B) eq_refl eq_refl (fun _ => iff_refl _) Ln) as K.
  destruct K as (K & _).
  - exact (cper_univ_move _ _ _ _ _ _ _ Hb).
  - intros sigma x Ha; apply (cper_univ_move _ (cenv_id Theta) dvar).
    exact (cper_tube_stage _ _ _ _ _ _ _ _ _ GT Gx (Tub sigma x Ha)).
  - intros sigma Ha; apply (cper_univ_move _ (cenv_id Theta) dvar).
    pose proof (Tub sigma (dsubst (dcomp sigma dvar) (dsubst tau (dsubst delta r))) Ha) as L1.
    pose proof (Sa _ Ha) as S1.
    pose proof (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & _ & _ & Ptb).
    pose proof (cper_univ_ren j _ _ _ dvar _ _ xi (cereg_shift (dcomp sigma tau) _ G) GT (Ptb (dcomp sigma tau) S1)) as L2.
    assert (Ex : dsubst (dcomp (dcomp sigma tau) delta) r = dsubst (dcomp sigma dvar) (dsubst tau (dsubst delta r))).
    { rewrite !dsubst_dcomp, dsubst_id; reflexivity. }
    rewrite Ex in L2.
    pose proof (cper_l_eq _ _ _ _ _ _ GT (creg_eval _ _ _ (cereg_shift sigma _ Gx)) (comp_eq_tube_later _ _ _ _ _ _ _ G) L2) as L3.
    pose proof (cper_shift _ _ _ _ _ sigma GT Yb) as L4.
    assert (E4 : comp_eq (comp_shift sigma (cren xi (comp_shift tau (ceval B rho delta)))) (cren xi (comp_shift (dcomp sigma tau) (ceval B rho delta)))).
    { refine (comp_eq_trans _ _ _ (comp_eq_shift _ _ _ (comp_eq_later B xi tau rho delta G)) _).
      refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ Gx) _).
      refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_later B xi (dcomp sigma tau) rho delta G) _)).
      exact (comp_eq_eval _ _ _ _ _ (ceenv_ren_shift xi sigma tau rho G) (dcomp_assoc _ _ _)). }
    pose proof (cper_r_eq _ _ _ _ _ _ (cereg_shift sigma _ GT) (creg_ren _ _ (creg_shift _ _ RB)) E4 L4) as L5.
    exact (cper_trans _ _ _ _ _ _ GT L1 (cper_trans _ _ _ _ _ _ GT L3 (cper_univ_move _ _ _ _ _ _ _ (cper_sym _ _ _ _ _ (cereg_shift sigma _ GT) L5)))).
  - exact (cper_univ_move _ _ _ _ _ _ _ K).
Qed.

End Tie.

(** * The case *)

(** A line glued at a universe equals it. *)
Lemma gty_one_eq_univ l j rho delta Gamma X : wf_ctx [] Gamma -> gty_one l (TU j) rho delta Gamma X -> ty_eq [] Gamma X (TU j).
Proof.
  intros HD (P & E & D & Hp).
  destruct (proj1 (proj1 (glu_univ_inv _ _ _ _ _ _ _ D) _ _) Hp) as (N & ([| m] & Hm) & HN & _); cbn in Hm; try discriminate.
  injection Hm as <-; exact (nfty_of_unique _ _ _ _ HN (nt_U _ _ HD)).
Qed.

(** The tie of a composition at a universe, along any line glued there. *)
Theorem gkan_tie_univ j rho delta : cereg rho -> gkan_tie (TU j) rho delta.
Proof.
  intros G l Delta A' r r' a t b T B H.
  destruct (gcom_line_closed l (TU j) _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ HW Hg => gty_one_eq_univ _ _ _ _ _ _ HW Hg) H) as (_ & Q & HK).
  pose proof (gcom_prem_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Q) as H0.
  exact (gtie_conv _ _ _ _ _ _ (ty_eq_dsubst1 [] _ _ _ _ (TE_sym _ _ _ _ Q)) (kan_ok_com_eq _ _ _ _ _ _ _ _ HK (TE_sym _ _ _ _ Q))
    (gtie_com_univ _ _ _ _ _ _ _ _ _ _ _ _ G H0)).
Qed.

Section Off.
Variables (l j : nat) (rho : cenv) (delta : stage) (Delta : list ty) (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TU j) rho delta Delta (TU j) r r' a t b T B)
  (GK : forall X rho delta, cereg rho -> gkan j X rho delta)
  (Er : dsubst delta r <> dsubst delta r') (Sa : ~ sat delta a).

Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation a1 := (csubst delta a).
Local Notation Zi := (com_u r1 r2 a1 t b).
Local Notation Zc := (com_u r r' a T B).

Let HK : kan_ok [] Delta (TU j) r1 r2 a1 t b := gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H.
Let Ti : has_ty [] Delta Zi (TU j) := has_ty_com_u _ _ _ _ _ _ _ _ HK.
Let HD : wf_ctx [] Delta := has_ty_wf_ctx _ _ _ _ Ti.
Let Hc : has_ty [] Delta (com (TU j) r1 r2 a1 t b) (TU j) := has_ty_kan _ _ _ _ _ _ _ _ HK.
Let Eq : tm_eq [] Delta (com (TU j) r1 r2 a1 t b) Zi (TU j) := E_com_U _ _ _ _ _ _ _ _ Hc.

Let Cc : ccof (ceval (com (TU j) r r' a T B) rho delta) (ceval Zc rho delta).
Proof. apply ccof_unfold; [exact G | intros n e sigma; reflexivity]. Qed.

Let Yu : gtie Delta (TU j) Zi (ceval Zc rho delta) :=
  gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ (W_U _ _ _ HD)) Eq
    (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G) Cc (gtie_com_univ _ _ _ _ _ _ _ _ _ _ _ _ G H)).

Let Pz E0 D0 : cper (TU j) E0 D0 (ceval Zc rho delta) (ceval Zc rho delta) :=
  gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) Yu.

Let Hd : decide [] (csubst delta (cor a (ceq r r'))) = false.
Proof.
  destruct (decide [] (csubst delta (cor a (ceq r r')))) eqn:Ed; [| reflexivity].
  destruct (proj1 (decide_csubst _ _) Ed) as [Ha | Hr]; [destruct (Sa Ha) | destruct (Er Hr)].
Qed.

(** The Glue type's relation to its closure, from the tie of its code. *)
Let HR : gty_rel Delta (TGlue (csubst delta (cor a (ceq r r')))
      (TEl (tsplit a1 (tm_dsubst1 r2 t) (ceq r1 r2) b))
      (tsplit a1 (pair (coe_fun t r2 r1) (coe_is_equiv t r1 r2)) (ceq r1 r2) (id_equiv (TEl b))) (TEl b))
    (TGlue (cor a (ceq r r')) (TEl (tsplit a (tm_dsubst1 r' T) (ceq r r') B))
      (tsplit a (pair (coe_fun T r' r) (coe_is_equiv T r r')) (ceq r r') (id_equiv (TEl B))) (TEl B)) rho delta.
Proof.
  refine (gty_rel_conv _ _ _ _ _ _ G (TE_El_glue _ _ _ _ _ _ _ Ti) _).
  refine (gty_rel_move j _ _ _ _ _ _ _ _ G G _ (gty_rel_el _ _ _ _ _ _ G Yu)).
  intros xi sigma.
  pose proof (cereg_ren xi _ (cereg_shift sigma _ G)) as Gx.
  apply (cteq_el_glue _ _ _ _ _ _ _ _ _ Gx Gx).
  refine (cper_r_eq _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) (comp_eq_later _ _ _ _ _ G) _).
  refine (cper_l_eq _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) (comp_eq_later _ _ _ _ _ G) _).
  exact (cper_univ_ren _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) Gx (cper_shift _ _ _ _ _ sigma G (Pz rho delta))).
Qed.

(** The composition, glued at the universe, at the target. *)
Theorem gcom_univ_off :
  gl_one l (TU j) rho (dscons r2 delta) Delta (TU j) (com (TU j) r1 r2 a1 t b) (ceval (com (TU j) r r' a T B) rho delta).
Proof.
  pose proof H as [L _ _ _ _ _ _ _ _ _ _].
  destruct (L dvar r2) as (P0 & E0 & D0 & _).
  assert (Hj : j < l) by (inversion D0; subst; assumption).
  pose proof (gcode_glue_given j j (cor a (ceq r r')) (tsplit a (tm_dsubst1 r' T) (ceq r r') B)
    (tsplit a (pair (coe_fun T r' r) (coe_is_equiv T r r')) (ceq r r') (id_equiv (TEl B))) B rho delta Delta
    (tsplit a1 (tm_dsubst1 r2 t) (ceq r1 r2) b) (tsplit a1 (pair (coe_fun t r2 r1) (coe_is_equiv t r1 r2)) (ceq r1 r2) (id_equiv (TEl b))) b G Ti (gglue_given_com_u _ _ _ _ _ _ _ _ _ _ _ _ G H GK)
    (gcode_nf_com_u_base _ _ _ _ _ _ _ _ _ _ _ _ G H) (gcode_nf_com_u_given _ _ _ _ _ _ _ _ _ _ _ _ G H) Hd (Pz _ _)
    (gty_com_u_base _ _ _ _ _ _ _ _ _ _ _ _ G H) HR) as U.
  pose proof (guniv_tm_lvl _ _ l _ _ _ _ _ _ (Nat.lt_succ_diag_r j) Hj U) as U1.
  pose proof (gl_one_conv l (TU j) rho delta Delta (TU j) (TU j) Zi (com (TU j) r1 r2 a1 t b) (ceval Zc rho delta) G
    (ex_intro _ _ (ex_intro _ _ (conj (glu_univ _ _ _ _ _ _ _ Hj (gty_same_refl _) (gtm_same_refl _)) U1)))
    (TE_refl _ _ _ (W_U _ _ _ HD)) (E_sym _ _ _ _ _ Eq)) as O.
  exact (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ G G (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ Cc) (Pz _ _)) O).
Qed.

End Off.

(** The Kan predicate at a universe, given it at the level below. *)
Theorem gkan_univ l j rho delta : cereg rho -> (forall X rho delta, cereg rho -> gkan j X rho delta) -> gkan l (TU j) rho delta.
Proof.
  intros G GK; apply gkan_of_off; [exact G |]; intros Delta A' r r' a t b T B H Er Sa.
  destruct (gcom_line_closed l (TU j) _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ HW Hg => gty_one_eq_univ _ _ _ _ _ _ HW Hg) H) as (_ & Q & HK).
  pose proof (gcom_prem_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Q) as H0.
  exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ G (gcom_univ_off _ _ _ _ _ _ _ _ _ _ _ _ G H0 GK Er Sa)
    (ty_eq_dsubst1 [] _ _ _ _ (TE_sym _ _ _ _ Q)) (kan_ok_com_eq _ _ _ _ _ _ _ _ HK (TE_sym _ _ _ _ Q))).
Qed.

(** * Examples *)

(** At the universe's successor level. *)
Example gkan_univ_succ j rho delta : cereg rho -> (forall X rho delta, cereg rho -> gkan j X rho delta) ->
  gkan (S j) (TU j) rho delta.
Proof. intros G GK; exact (gkan_univ _ _ _ _ G GK). Qed.

(** A coercion in a universe is tied to its value. *)
Example gcoe_tie_univ l j rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l (TU j) rho delta Delta A' r r' cbot abort u abort U ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe (TU j) r r' U) rho delta).
Proof. intros G H; exact (gcoe_tie _ _ _ _ _ _ _ _ _ _ (gkan_tie_univ _ _ _ G) H). Qed.
