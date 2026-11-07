(** The composition that [s1ind] reads at a stuck composition in the circle ([s1ind_comt],
    NbeHcomS1ind.v), in C4's gluing family (Gluing.v): given the [s1ind]s of its tube and its
    base glued and tied at their own types under [s1ind_comt]'s environment, as a glued [s1ind]
    of a variable gives them, the composition's premises hold ([gcom_prem_s1ind_comt]), and so
    the composition is glued at the end of its line by the Kan predicate at every level
    ([gl_s1ind_comt], GluingKanAll.v's [gkan_all]). The line is glued and valid by
    GluingS1indLine.v under a glued substitution moved to the stage that [s1ind] reads
    ([genv_eenv]), its model's premises are NbeS1indComPrem.v's, and the line is equal in the
    model to the tube's type where the cofibration holds and to the base's at the source, at
    one level ([s1com_teq_tube], [s1com_teq_base]). Part (n4d7b3c2) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after C3's GluingS1indHcomCase.v ([rglued_s1ind_comt],
    CartesianCircle), which glues the composition by its composition rule at every line; here
    by the Kan predicate, from its premises.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingS1indLine NbeS1indComPrem.
From Loquat.CartesianUniverses Require Import GluingKanAll NbeSbS1 CircleTyping.
Import ListNotations.

(** * A glued substitution along equal environments and stages *)

Lemma genv_eenv phi Gamma Delta tau rho rho' delta delta' : cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  genv phi Gamma Delta tau rho delta -> genv phi Gamma Delta tau rho' delta'.
Proof.
  intros G' Q S (Hs & HG & HD & G & Hp & H).
  split; [exact (sat_seq _ _ _ S Hs) |].
  split; [exact HG | split; [exact HD | split; [exact G' | split]]].
  - exact (csub_per_ext _ _ _ _ _ _ _ _ _ G G' G G' Q Q S Hp).
  - intros n A Hn; destruct (H n A Hn) as (Y & k & Gl).
    rewrite (ty_dsubst_ext _ _ _ S) in Y, Gl.
    split; [exact (gtie_ext _ _ _ _ _ (G' n) (Q n) Y) |].
    exists k; exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ G G' Q S (G' n) (Q n) Gl).
Qed.

Section Com.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (b0 l0 : tm) (tau : nat -> tm) (delta : stage)
  (Delta : list ty) (u : tm) (X : comp) (rho : cenv) (r r' : dim) (a : cof) (t b : tm) (l : nat).
Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C) (IC : gsem_ty phi (TS1 :: Gamma) C)
  (Tb : has_ty phi Gamma b0 (ty_subst1 tbase C))
  (Tp : has_ty phi Gamma (plam l0) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b0 b0))
  (Hg : genv phi Gamma Delta tau rho delta)
  (RX : creg X) (Hc : chcom X r r' a) (Y : gtie Delta TS1 u X)
  (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).

Local Notation d := (dcomp dvar delta).
Local Notation zeta := (dcomp dshift (dcomp dvar delta)).
Local Notation wb := (comp_shift dvar (ceval b0 rho delta)).
Local Notation wl := (comp_shift dvar (ceval (plam l0) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation Cr := (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C)).
Local Notation L := (ty_subst1 F (ty_dshift Cr)).
Local Notation Tt := (s1ind (ty_dshift Cr) (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) tube).
Local Notation Bt := (s1ind Cr (var 2) (papp (var 3) (dvar 0)) (var 0)).
Local Notation TT := (ty_subst (scons tube (s1sub tube zeta var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst zeta C))).
Local Notation TB := (ty_subst (scons (var 0) (s1sub (var 0) d var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst d C))).
Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
Local Notation b0' := (tm_subst tau (tm_dsubst delta b0)).
Local Notation l0' := (tm_subst (dlift tau) (tm_dsubst (dup delta) l0)).
Local Notation A' := (ty_subst1 (fill TS1 r a t b) (ty_dshift C0)).
Local Notation ti := (s1ind (ty_dshift C0) (tm_dshift b0') (tm_dsubst (dup dshift) l0') t).
Local Notation bi := (s1ind C0 b0' l0' b).

Let G : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
Let Rb : creg wb := creg_shift _ _ (creg_eval _ _ _ G).
Let Rl : creg wl := creg_shift _ _ (creg_eval _ _ _ G).
Let E1 : cereg env := cereg_cs1env _ _ _ _ RX Rb Rl (cereg_shift _ _ G).

Let Hs : Instances.sat delta phi := proj1 Hg.
Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
Let Hp : csub_per Gamma delta var rho var rho := proj1 (proj2 (proj2 (proj2 (proj2 Hg)))).
Let HGc : csem_ctx phi Gamma := csem_ctx_of _ _ (proj1 (proj2 Hg)).
Let HCv : csv phi (TS1 :: Gamma) C C := ckv_csv _ _ _ _ (proj1 (proj1 (proj2 cfundamental) _ _ _ HC)).
Let PS : s1parts X r a (chtube X) (chbase X) a := stuck_self Delta u X r r' a HD RX Hc Y.
Let Rt : creg (chtube X) := proj1 (creg_tube_base _ RX).
Let Ru : creg (chbase X) := proj2 (creg_tube_base _ RX).
Let E1' : cereg (cs1envp (chtube X) (chbase X) wb wl (cenv_shift dvar rho)) :=
  cereg_cs1envp _ _ _ _ _ Rt Ru Rb Rl (cereg_shift _ _ G).

(** The glued substitution at the stage [s1ind] reads. *)
Let Hg1 : genv phi Gamma Delta tau (cenv_shift dvar rho) d :=
  genv_eenv _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (dcomp_id_l _)) Hg.

Lemma ty_dsubst_d : ty_dsubst d C = ty_dsubst delta C.
Proof. apply ty_dsubst_ext, dcomp_id_l. Qed.

(** * The line in the model at the tube and at the base *)

Lemma s1com_teq_tube : exists k, forall s x, Semantics.sat (dcomp s dvar) a ->
  cteq k L (cenv_shift s env) (dscons x (dcomp s dvar)) TT (cenv_shift s env) (dscons x (dcomp s dvar)).
Proof.
  assert (EL : L = ty_subst1 F (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up var) C)))))
    by (rewrite ty_subst_up_var; reflexivity).
  rewrite EL, s1line_eq, s1var_ty.
  destruct (HCv zeta) as (_ & k & Kl); exists k; intros s x Hs1.
  assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
  assert (Es' : cereg (cenv_shift s (cs1envp (chtube X) (chbase X) wb wl (cenv_shift dvar rho))))
    by apply cereg_shift, E1'.
  pose proof (s1line_rest_sub phi Gamma delta dvar var var rho rho HGc Hs G G Hp X (chtube X) (chbase X)
    wb wb wl wl RX Rt Ru Rb Rb Rl Rl s x) as RL.
  apply (cteq_trans k _ _ _ (ty_subst (scons tube (s1line_rest zeta var)) (ty_dsubst zeta C))
    (cenv_shift s (cs1envp (chtube X) (chbase X) wb wl (cenv_shift dvar rho))) (dscons x (dcomp s dvar)));
    [exact Es | exact Es' | exact Es | |].
  - apply Kl; [apply s1line_sat, Hs | exact Es | exact Es' |].
    split; [exact RL |].
    exact (proj1 (proj2 (fill_s1 _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G)
      RX Rt Ru Rb Rb Rl Rl PS s x)) Hs1).
  - apply (cteq_sym k); [exact Es | exact Es' |].
    apply Kl; [apply s1line_sat, Hs | exact Es | exact Es' |].
    split; [exact RL |].
    exact (fill_s1_tube _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G)
      RX Rt Ru Rb Rb Rl Rl PS s x Hs1).
Qed.

Lemma s1com_teq_base : exists k, cteq k L env (dscons (dsubst dvar r) dvar) TB env dvar.
Proof.
  destruct (s1v_com_teq_base phi Gamma delta dvar var var rho rho HGc Hs G G Hp C C HCv X (chtube X) (chbase X)
    wb wb wl wl RX Rt Ru Rb Rb Rl Rl r a a PS) as (l1 & Q1).
  destruct (s1v_com_teq_var phi Gamma delta dvar var var rho rho HGc Hs G G Hp C C HCv X (chtube X) (chbase X)
    wb wb wl wl RX Rt Ru Rb Rb Rl Rl r a a PS) as (l2 & Q2).
  rewrite ty_subst_up_var in Q1.
  set (Mz := ty_subst (scons (var 0) (s1line_rest zeta var)) (ty_dsubst zeta C)) in Q1.
  (* The base's type at the line's dimensions, moved to the base's stage. *)
  assert (Q3 : cteq l1 Mz (cs1envp (chtube X) (chbase X) wb wl (cenv_shift dvar rho)) (dscons (dsubst dvar r) dvar)
    (ty_subst (scons (var 0) (s1line_rest d var)) (ty_dsubst d C))
    (cs1envp (chtube X) (chbase X) wb wl (cenv_shift dvar rho)) dvar).
  { rewrite <- (s1var_ty_base (dsubst dvar r) d C var)
      by (intros n; unfold dcomp; destruct (dsubst dvar (delta n)); reflexivity).
    apply cteq_dsubst_r; [exact E1' | exact E1' |].
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ E1' E1' E1' E1' (ceenv_refl _) (seq_refl _) (ceenv_refl _)
      (seq_sym _ _ (dcomp_id_l _)) _).
    exact (cteq_refl _ _ _ _ _ _ _ E1' E1 (cteq_sym _ _ _ _ _ _ _ E1 E1' Q1)). }
  exists (max l1 l2).
  apply (cteq_trans _ _ _ _ Mz (cs1envp (chtube X) (chbase X) wb wl (cenv_shift dvar rho)) (dscons (dsubst dvar r) dvar));
    [exact E1 | exact E1' | exact E1 | exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) Q1) |].
  apply (cteq_trans _ _ _ _ (ty_subst (scons (var 0) (s1line_rest d var)) (ty_dsubst d C))
    (cs1envp (chtube X) (chbase X) wb wl (cenv_shift dvar rho)) dvar);
    [exact E1' | exact E1' | exact E1 | exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) Q3) |].
  rewrite s1var_ty in Q2 |- *.
  exact (cteq_sym _ _ _ _ _ _ _ E1 E1' (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) Q2)).
Qed.

(** * The premises *)

Hypotheses
  (GT : forall s x, Semantics.sat (dcomp s dvar) a ->
     gl_one l TT (cenv_shift s env) (dscons x (dcomp s dvar)) (dctx s Delta) (ty_dsubst (dscons x s) A')
       (tm_dsubst (dscons x s) ti) (ctube Tt env dvar s x))
  (YT : forall s x, Semantics.sat (dcomp s dvar) a ->
     gtie (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) ti) (ctube Tt env dvar s x))
  (GB : gl l TB env dvar Delta (ty_dsubst1 r A') bi (ceval Bt env dvar))
  (YB : gtie Delta (ty_dsubst1 r A') bi (ceval Bt env dvar))
  (HS : exists Z, has_ty [] Delta (s1ind C0 b0' l0' (com TS1 r r' a t b)) Z).

Theorem gcom_prem_s1ind_comt : exists k, forall j, k <= j -> gcom_prem j L env dvar Delta A' r r' a ti bi Tt Bt.
Proof.
  destruct (s1line_glued phi Gamma C tau d Delta u X wb wl (cenv_shift dvar rho) r r' a t b HC Hg1 RX Rb Rl Hc Y
    Ha Hu HK Ht Hb IC) as (kL & HL).
  pose proof (s1line_rel phi Gamma C tau d Delta u X wb wl (cenv_shift dvar rho) r r' a t b HC Hg1 RX Rb Rl Hc Y
    Ha Hu HK Ht Hb) as HR.
  set (Cr0 := Cr) in HL, HR; rewrite ty_dsubst_d in HL, HR; subst Cr0.
  pose proof (s1ind_comt_prem_at phi Gamma delta dvar rho C b0 l0 X r r' a Hs G Hp HC Tb Tp RX PS) as HP0.
  cbv zeta in HP0; destruct HP0 as (kP & HP).
  destruct s1com_teq_tube as (kt & QT); destruct s1com_teq_base as (kb & QB).
  exists (max (max kL kP) (max (max kt kb) l)); intros j Hj.
  pose proof (HP j ltac:(lia)) as (_ & _ & _ & _ & PB & PT & _).
  apply gcom_prem_of.
  - exact HR.
  - intros s x; apply HL; lia.
  - destruct HS as (Z & HZ); rewrite !dsubst_id, csubst_id.
    exact (com_inv _ _ _ _ _ _ _ _ _ (has_ty_s1ind_com _ _ _ _ _ _ _ _ _ _ _ HZ)).
  - intros s x Hsa.
    assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
    apply (gl_one_model j TT (cenv_shift s env) (dscons x (dcomp s dvar)) L (cenv_shift s env)
      (dscons x (dcomp s dvar)) _ _ _ (ctube Tt env dvar s x)); [exact Es | exact Es | | exact (PT s x Hsa) |].
    + exact (cteq_sym _ _ _ _ _ _ _ Es Es (cteq_cumu kt j _ _ _ _ _ _ ltac:(lia) (QT s x Hsa))).
    + destruct (GT s x Hsa) as (P & E & D & He); exists P, E; split; [exact (glu_cumu l j _ _ _ _ _ ltac:(lia) D) | exact He].
  - exact YT.
  - replace (ty_dsubst1 (dsubst dvar r) A') with (ty_dsubst1 r A') by (rewrite dsubst_id; reflexivity).
    pose proof (gl_model l kb TB env dvar L env (dscons (dsubst dvar r) dvar) Delta _ bi _ _ E1 E1
      (cteq_sym _ _ _ _ _ _ _ E1 E1 QB) PB GB) as K.
    exact (gl_cumu (max l kb) j _ _ _ _ _ _ _ ltac:(lia) K).
  - replace (ty_dsubst1 (dsubst dvar r) A') with (ty_dsubst1 r A') by (rewrite dsubst_id; reflexivity).
    exact YB.
  - exact (HP j ltac:(lia)).
Qed.

(** The composition glued at the end of its line. *)
Theorem gl_s1ind_comt : exists k,
  gl_one k L env (dscons (dsubst dvar r') dvar) Delta (ty_dsubst1 r' A') (com A' r r' a ti bi)
    (ceval (s1ind_comt (ty_dsubst d C) r r' a) env dvar).
Proof.
  destruct gcom_prem_s1ind_comt as (k & H).
  destruct (s1line_valid phi Gamma C tau d Delta u X wb wl (cenv_shift dvar rho) r r' a HC Hg1 RX Rb Rl Hc Y)
    as (kv & V).
  exists (max k kv).
  replace (ty_dsubst1 r' A') with (ty_dsubst1 (dsubst dvar r') A') by (rewrite dsubst_id; reflexivity).
  replace (com A' r r' a ti bi) with (com A' (dsubst dvar r) (dsubst dvar r') (csubst dvar a) ti bi)
    by (rewrite !dsubst_id, csubst_id; reflexivity).
  exact (gkan_all (max k kv) L env dvar E1 (V _ (Nat.le_max_r _ _)) _ _ _ _ _ _ _ _ _ (H _ (Nat.le_max_l _ _))).
Qed.

End Com.

(** * Examples *)

(** [s1ind_comt] is the composition along the line of the [s1ind]s of its tube and its base,
    whose premises [gcom_prem_s1ind_comt] gives. *)
Example s1ind_comt_com C r r' a :
  s1ind_comt C r r' a = com (ty_subst1 (fill TS1 r a (papp (var 1) (dvar 0)) (var 0))
    (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) C))) r r' a
    (s1ind (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) C)) (tm_dshift (var 2))
      (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) (papp (var 1) (dvar 0)))
    (s1ind (ty_ren (up_ren (fun k => 4 + k)) C) (var 2) (papp (var 3) (dvar 0)) (var 0)).
Proof. reflexivity. Qed.
