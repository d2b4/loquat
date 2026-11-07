(** A composition's tie in C4's gluing family from the completeness model: given a composition's
    premises at a line, and the Kan predicate between the instance's line in the environment of each
    later context and the closure's line there, the composition is related to its value at the closure
    ([gtie_com_of_ckan]). The predicate's premises come from the premises at hand: the line from [gp_rel],
    its level by [teq_lower] from the instance's own, the tube and the base from their ties, and the tube at
    the base's dimension from the typing of the instance. Part (n4e8a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, by the decision of 2026-11-06 in docs/process/decisions.md on an argument's tie.
    C3's GluingComAtLine.v (CartesianCircle) has no such relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import InstanceLaws Semantics.
From Loquat.CartesianUniverses Require Import GluingCoeFunTy GluingEnvStage GluingFiberRel GluingKanGlueLine GluingPathParts NbeKanLeftSubst NbeNeApp NbeSemComplete NbeSimClo Presupposition.
Import ListNotations.

(** * The instance's line at a later stage *)

Lemma ty_inst_later (x : dim) s s0 xi X :
  ty_dsubst (dscons x s) (ty_ren xi (ty_dsubst (dup s0) X)) = ty_ren xi (ty_dsubst (dscons x (dcomp s s0)) X).
Proof.
  rewrite ty_dsubst_ren, ty_dsubst_comp; f_equal; apply ty_dsubst_ext.
  intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

Lemma ty_point_later xi s X r :
  ty_ren xi (ty_dsubst s (ty_dsubst1 r X)) = ty_dsubst1 (dsubst s r) (ty_ren xi (ty_dsubst (dup s) X)).
Proof. rewrite ty_dsubst_dsubst1; unfold ty_dsubst1; rewrite ty_dsubst_ren; reflexivity. Qed.

(** A value of a tube at the identity stage's instance. *)
Lemma cper_tube_stage X E F c U E0 D0 s x : cereg E -> cereg E0 ->
  cper X E F c (ctube U E0 D0 s x) -> cper X E F c (ctube (tm_dsubst (dup D0) U) E0 dvar s x).
Proof.
  intros GE G0 P; pose proof (cereg_shift s _ G0) as G1.
  assert (Qr : seq (dscons x (dcomp s D0)) (dcomp (dscons x (dcomp s dvar)) (dup D0))).
  { intros [| i]; [reflexivity |]; unfold dup, dcomp; cbn [dscons]; rewrite dsubst_comp; apply dsubst_ext; intros k; reflexivity. }
  refine (cper_r_sim _ _ _ _ _ _ GE (creg_eval _ _ _ G1) (csim_dsubst_at (dup D0) U _ _) _).
  exact (cper_r_eq _ _ _ _ _ _ GE (creg_eval _ _ _ G1) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Qr) P).
Qed.

Lemma seq_point_dvar x s : seq (dcomp dvar (dscons x s)) (dscons x (dcomp s dvar)).
Proof. intros [| i]; [exact (dsubst_id _) | exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _)) i)]. Qed.

Section Tie.
Variables (l : nat) (A : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty) (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l A rho delta Delta A' r r' a t b T B).
Variables (tau : stage) (xi : nat -> nat) (Theta : list ty).
Hypotheses (Hxi : ren_ok xi (dctx tau Delta) Theta) (HT : wf_ctx [] Theta).

Local Notation GE := (cenv_id Theta).
Local Notation Ex := (cenv_ren xi (cenv_shift tau rho)).
Local Notation Ds := (dcomp tau delta).
Local Notation L := (ty_ren xi (ty_dsubst (dup tau) A')).
Local Notation Tl := (tm_ren xi (tm_dsubst (dup tau) t)).
Local Notation Bl := (tm_ren xi (tm_dsubst tau b)).

Let GT : cereg GE := cereg_cenv_ctx Theta (fun n => n).
Let Gx : cereg Ex := cereg_ren xi _ (cereg_shift tau _ G).
Let Hs s : ren_ok xi (dctx (dcomp s tau) Delta) (dctx s Theta).
Proof. pose proof (ren_ok_dsubst s _ _ _ Hxi) as Hk; rewrite dctx_comp in Hk; exact Hk. Qed.
Let HTs s : wf_ctx [] (dctx s Theta) := wf_ctx_dsubst s _ HT.

Let Sa sigma (Ha : sat (dcomp sigma dvar) (csubst Ds a)) : sat (dcomp (dcomp sigma tau) delta) a :=
  proj1 (sat_csubst_dcomp a delta tau sigma) (proj1 (sat_ext _ _ _ (dcomp_id_r sigma)) Ha).

(** The instance's line at the context of [dshift]. *)
Let Rd : ren_ok xi (dctx (dup tau) (dshift_ctx Delta)) (dshift_ctx Theta).
Proof.
  pose proof (ren_ok_dsubst dshift _ _ _ Hxi) as Hk; rewrite dctx_comp in Hk.
  assert (Ec : dctx (dup tau) (dshift_ctx Delta) = dctx (dcomp dshift tau) Delta).
  { rewrite <- (dctx_dshift Delta), dctx_comp; apply map_ext; intros X; apply ty_dsubst_ext; intros i; reflexivity. }
  rewrite Ec, <- (dctx_dshift Theta); exact Hk.
Qed.

Let W0 : wf_ty [] (dshift_ctx Delta) A'.
Proof. pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (W & _); exact W. Qed.

Let WL : wf_ty [] (dshift_ctx Theta) L.
Proof.
  exact (proj1 (ty_eq_wf_ty _ _ _ _ (ty_eq_later _ _ _ _ _ _ Rd (proj1 judg_dsubst _ _ HT dshift) (TE_refl _ _ _ W0)))).
Qed.

Let WY sigma x : wf_ty [] (dctx sigma Theta) (ty_dsubst (dscons x sigma) L).
Proof.
  pose proof (ty_eq_dsubst (dscons x sigma) _ _ _ (TE_refl _ _ _ WL)) as Q; rewrite dctx_dscons_dshift in Q.
  exact (proj1 (ty_eq_wf_ty _ _ _ _ Q)).
Qed.

(** The instance's line is equal to itself at one level, at each point. *)
Let Sf : exists k, forall sigma x, cteq k L (cenv_shift sigma GE) (dscons x (dcomp sigma dvar)) L (cenv_shift sigma GE) (dscons x (dcomp sigma dvar)).
Proof.
  destruct (csem_of_wf _ _ WL) as (_ & k & Hl); exists k; intros sigma x.
  pose proof (csem_ctx_of _ _ HT) as HG.
  pose proof (csub_per_env _ (csem_ctx_csctx _ _ _ HG (Instances.sat_nil dvar))) as E0.
  pose proof (com_line_sub _ _ _ _ _ _ _ HG (Instances.sat_nil dvar) GT GT E0 sigma x) as E1.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil _) (cereg_shift _ _ GT) (cereg_shift _ _ GT) E1) as D.
  rewrite (ty_subst_ext L (dlift var) var), ty_subst_id in D by (intros n; reflexivity); exact D.
Qed.

(** The line's relation to the closure at each point. *)
Let Ln sigma x : exists k, cteq k L (cenv_shift sigma GE) (dscons x (dcomp sigma dvar))
    (ty_dsubst (dup Ds) A) (cenv_shift sigma Ex) (dscons x (dcomp sigma dvar)).
Proof.
  pose proof (cereg_shift dshift _ G) as G1.
  pose proof (gty_rel_dsubst (dscons x (dcomp sigma tau)) _ _ _ _ _ G1 (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as H1.
  rewrite dctx_dscons_dshift in H1.
  assert (H0 : ren_ok xi (dctx dvar (dctx (dcomp sigma tau) Delta)) (dctx sigma Theta)) by (rewrite dctx_id; exact (Hs sigma)).
  destruct (H1 dvar xi _ H0 (HTs sigma)) as (k & C).
  rewrite ty_dsubst_id, <- ty_inst_later in C.
  destruct (cteq_env_stage sigma Theta _ HT (WY sigma x)) as (k' & C').
  pose proof (cereg_cenv_ctx (dctx sigma Theta) (fun n => n)) as GS.
  pose proof (cereg_shift sigma _ GT) as Gs.
  pose proof (cereg_shift sigma _ Gx) as Gv.
  pose proof (cereg_ren xi _ (cereg_shift dvar _ (cereg_shift (dscons x (dcomp sigma tau)) _ G1))) as Gy.
  assert (Ee : ceenv (cenv_ren xi (cenv_shift dvar (cenv_shift (dscons x (dcomp sigma tau)) (cenv_shift dshift rho)))) (cenv_shift sigma Ex)).
  { refine (ceenv_trans _ _ _ (ceenv_ren xi _ _ (ceenv_trans _ _ _ (ceenv_shift_dvar _ (cereg_shift _ _ G1)) (gu_env rho G (dcomp sigma tau) x))) _).
    exact (ceenv_ren_shift xi sigma tau rho G). }
  assert (Qs : seq (dcomp dvar (dcomp (dscons x (dcomp sigma tau)) (dup delta))) (dcomp (dscons x (dcomp sigma dvar)) (dup Ds))).
  { refine (seq_trans _ _ _ (dcomp_id_l _) _).
    assert (Hd : forall (y : dim) s d, dsubst (dscons y s) (dsubst dshift d) = dsubst s d)
      by (intros y s d; rewrite dsubst_comp; apply dsubst_ext; intros j; reflexivity).
    intros [| i]; [reflexivity |].
    change (dsubst (dscons x (dcomp sigma tau)) (dsubst dshift (delta i)) = dsubst (dscons x (dcomp sigma dvar)) (dsubst dshift (dsubst tau (delta i)))).
    rewrite !Hd, !dsubst_dcomp, dsubst_id; reflexivity. }
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GS Gy GS Gv (ceenv_refl _) (seq_refl _) Ee Qs C) as C1.
  assert (C2 : cteq (max k k') (ty_dsubst (dscons x sigma) L) (cenv_shift sigma GE) dvar A (cenv_shift sigma Ex) (dcomp (dscons x (dcomp sigma dvar)) (dup Ds))).
  { refine (cteq_trans _ _ _ _ _ _ _ _ _ _ Gs GS Gv (cteq_cumu _ _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ _ GS Gs C')) (cteq_cumu _ _ _ _ _ _ _ _ _ C1));
      apply Nat.le_max_l || apply Nat.le_max_r. }
  pose proof (cteq_undsubst_r _ _ _ _ _ _ _ _ Gv Gs (cteq_sym _ _ _ _ _ _ _ Gs Gv C2)) as C3.
  exists (max k k'); apply (cteq_dsubst_r _ _ _ _ _ _ _ _ Gs Gv).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gv Gs Gv (ceenv_refl _) (seq_point_dvar x sigma) (ceenv_refl _) (seq_refl _) (cteq_sym _ _ _ _ _ _ _ Gv Gs C3)).
Qed.

(** So at one level at each point. *)
Let Lk : exists k, forall sigma x, cteq k L (cenv_shift sigma GE) (dscons x (dcomp sigma dvar))
    (ty_dsubst (dup Ds) A) (cenv_shift sigma Ex) (dscons x (dcomp sigma dvar)).
Proof.
  destruct Sf as (k & Hk); exists k; intros sigma x.
  destruct (Ln sigma x) as (k1 & R & D); exists R.
  exact (teq_lower _ _ _ _ _ _ _ _ _ D (cereg_shift _ _ GT) (cereg_shift _ _ Gx) (or_introl (Hk sigma x))).
Qed.

(** The tube at each point where its cofibration holds. *)
Let Tb sigma x (Ha : sat (dcomp sigma dvar) (csubst Ds a)) :
  cper L (cenv_shift sigma GE) (dscons x (dcomp sigma dvar)) (ctube Tl GE dvar sigma x) (ctube T Ex Ds sigma x).
Proof.
  pose proof (Sa _ Ha) as S1.
  pose proof (cereg_shift sigma _ GT) as Gs.
  pose proof (cereg_shift sigma _ Gx) as Gv.
  destruct (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H (dcomp sigma tau) x S1) as (P & Q & D & He).
  pose proof (glu_tm_typed _ _ _ _ _ _ _ D _ _ _ _ He) as Ty.
  pose proof (has_ty_ren _ _ _ _ _ _ (Hs sigma) (HTs sigma) Ty) as Ty1.
  pose proof (gtie_ren xi _ _ _ _ _ (creg_eval _ _ _ (cereg_shift _ _ G)) (Hs sigma) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x S1)) as Y.
  pose proof (gtie_ext _ _ _ _ _ (creg_eval _ _ _ Gv) (comp_eq_tube_later _ _ _ _ _ _ _ G) Y) as Y1.
  rewrite <- tm_inst_later, <- ty_inst_later in Ty1, Y1.
  pose proof (gtie_id _ _ _ _ (HTs sigma) (creg_eval _ _ _ Gv) Y1) as P1.
  pose proof (cper_stage_env_at _ _ _ _ _ _ HT Ty1 P1) as P2.
  pose proof (cper_eenv _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_point_dvar x sigma) P2) as P3.
  exact (cper_l_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_point_dvar x sigma)) P3).
Qed.

(** The tube at the base's dimension, by the instance's typing. *)
Let Tt sigma (Ha : sat (dcomp sigma dvar) (csubst Ds a)) :
  cper L (cenv_shift sigma GE) (dscons (dsubst (dcomp sigma dvar) (dsubst Ds r)) (dcomp sigma dvar))
    (ctube Tl GE dvar sigma (dsubst (dcomp sigma dvar) (dsubst Ds r))) (comp_shift sigma (ceval Bl GE dvar)).
Proof.
  pose proof (Sa _ Ha) as S1.
  pose proof (cereg_shift sigma _ GT) as Gs.
  pose proof (cereg_cenv_ctx (dctx sigma Theta) (fun n => n)) as GS.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & Etb).
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Etb (dcomp sigma tau)) as E1; cbn [map] in E1.
  assert (Ea : entails [] (csubst (dcomp sigma tau) (csubst delta a))) by (rewrite csubst_comp; exact (sat_entails_nil _ _ S1)).
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E1 _ (Stability.cof_le_cut _ _ Ea)) as E2.
  pose proof (tm_eq_ren _ _ _ _ _ _ _ (Hs sigma) (HTs sigma) E2) as E3.
  assert (Ex1 : dsubst (dcomp sigma dvar) (dsubst Ds r) = dsubst (dcomp sigma tau) (dsubst delta r)).
  { rewrite !dsubst_dcomp, dsubst_id; reflexivity. }
  rewrite Ex1; rewrite (tm_dsubst_at _ _ _ _ eq_refl), (ty_dsubst_at _ _ _ _ eq_refl), <- tm_inst_later, <- ty_inst_later in E3.
  assert (Eb : tm_ren xi (tm_dsubst (dcomp sigma tau) b) = tm_dsubst sigma Bl)
    by (rewrite tm_dsubst_ren, tm_dsubst_comp; reflexivity).
  rewrite Eb in E3.
  set (x1 := dsubst (dcomp sigma tau) (dsubst delta r)) in *.
  pose proof (cper_trans _ _ _ _ _ _ GS (csem_at_env _ _ _ _ E3)
    (cper_env_stage sigma Theta _ _ HT (proj2 (tm_eq_has_ty _ _ _ _ _ E3)))) as R.
  pose proof (cper_stage_env_at _ _ _ _ _ _ HT (proj1 (tm_eq_has_ty _ _ _ _ _ E3)) R) as S2.
  pose proof (cper_eenv _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_point_dvar x1 sigma) S2) as S3.
  pose proof (cper_l_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_point_dvar x1 sigma)) S3) as S4.
  pose proof (cper_csim_r _ _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (creg_eval _ _ _ Gs) (csim_refl _) (csim_dsubst_at sigma Bl _ dvar) S4) as S5.
  assert (Sd : seq (dcomp dvar sigma) (dcomp sigma dvar))
    by exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _))).
  pose proof (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Sd) S5) as S6.
  exact (cper_r_eq _ _ _ _ _ _ Gs (creg_shift _ _ (creg_eval _ _ _ GT)) (comp_eq_sym _ _ (comp_eq_shift_eval sigma Bl _ dvar GT)) S6).
Qed.

(** The composition at one stage and renaming, from the Kan predicate there. *)
Theorem gtie_com_stage :
  (forall k, ckan_at k L (ty_dsubst (dup Ds) A) GE Ex dvar) ->
  cper (ty_ren xi (ty_dsubst tau (ty_dsubst1 (dsubst delta r') A'))) GE dvar
    (ceval (tm_ren xi (tm_dsubst tau (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b))) GE dvar)
    (ceval (tm_dsubst Ds (com A r r' a T B)) Ex dvar).
Proof.
  intros KA; destruct Lk as (k & Hk).
  assert (Hr : forall d, dsubst tau (dsubst delta d) = dsubst Ds d) by (intros d; rewrite dsubst_dcomp; reflexivity).
  assert (Ca : csubst tau (csubst delta a) = csubst Ds a) by (rewrite csubst_comp; reflexivity).
  pose proof (gtie_stage _ _ _ B _ _ _ _ _ G Hxi HT (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hb.
  rewrite ty_point_later, Hr in Hb.
  rewrite ty_point_later; cbn [tm_ren tm_dsubst]; rewrite !Hr, Ca.
  apply (proj2 (cper_ty1 _ _ _ _ _ _ GT)).
  exact (proj1 (KA k (dsubst Ds r) (dsubst Ds r) (dsubst Ds r') (dsubst Ds r') (csubst Ds a) (csubst Ds a) Tl (tm_dsubst (dup Ds) T)
    Bl (tm_dsubst Ds B) eq_refl eq_refl (fun _ => iff_refl _) Hk (proj1 (cper_ty1 _ _ _ _ _ _ GT) Hb)
    (fun sigma x Ha => cper_tube_stage _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GT) Gx (Tb sigma x Ha)) Tt)).
Qed.

End Tie.

(** A composition is tied to its value, given the Kan predicate between the instance's line in the
    environment of each later context and the closure's line. *)
Theorem gtie_com_of_ckan l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  (forall tau xi Theta, ren_ok xi (dctx tau Delta) Theta -> wf_ctx [] Theta -> forall k,
    ckan_at k (ty_ren xi (ty_dsubst (dup tau) A')) (ty_dsubst (dup (dcomp tau delta)) A) (cenv_id Theta)
      (cenv_ren xi (cenv_shift tau rho)) dvar) ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (com A r r' a T B) rho delta).
Proof.
  intros G H KA; apply gtie_of_stage; [exact G |]; intros tau xi Theta Hxi HT.
  exact (gtie_com_stage _ _ _ _ _ _ _ _ _ _ _ _ _ G H _ _ _ Hxi HT (KA _ _ _ Hxi HT)).
Qed.

(** * Examples *)

(** A coercion is tied to its value from the same predicate. *)
Example gtie_coe_of_ckan l A rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' cbot abort u abort U ->
  (forall tau xi Theta, ren_ok xi (dctx tau Delta) Theta -> wf_ctx [] Theta -> forall k,
    ckan_at k (ty_ren xi (ty_dsubst (dup tau) A')) (ty_dsubst (dup (dcomp tau delta)) A) (cenv_id Theta)
      (cenv_ren xi (cenv_shift tau rho)) dvar) ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe A r r' U) rho delta).
Proof. intros G H KA; exact (gtie_com_of_ckan _ _ _ _ _ _ _ _ _ _ _ _ _ G H KA). Qed.
