(** C4's [s1ind] of terms at a stage where its scrutinee reads a stuck composition,
    related to the evaluation of [s1ind_comt] (NbeHcomS1ind.v) that it reads there
    ([s1ind_side_term]). NbeS1indVarRule.v's [s1var_side] at NbeSemS1indCong.v's
    substitution [s1bsub] relates the [s1ind] whose branch at [loop] is a redex to the
    evaluation under that branch's path abstraction; NbeS1indBeta.v moves the [s1ind]
    to the branch itself, and the evaluation moves to the one under the branch's path
    abstraction along environments cofinal and similar at that entry: the redex read
    one fuel later is cofinal with NbeS1indBeta.v's [s1wl], which is similar to the
    path abstraction read one fuel later ([cenv_next]), and that cofinal with it.

    Source: Written here, after C4's NbeSemS1indCong.v ([csem_s1ind]), which relates
    the [s1ind]s at [s1bsub] in the same way; part (n4d7b3d3b2) of C4's Norm
    (docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianUniverses Require Export NbeSemS1indCong.
From Loquat.CartesianUniverses Require Import NbeSimClo NbeCofS1 ContextLaws.

(** * Environments read one fuel later *)

Definition cenv_next (rho : cenv) : cenv := fun k m => rho k (S m).

Lemma cereg_next rho : cereg rho -> cereg (cenv_next rho).
Proof. intros G k; split; [intros m m' Hm; apply (G k); lia | intros m; apply (G k)]. Qed.

Lemma ccof_next t rho delta : cereg rho -> ccof (ceval t rho delta) (ceval t (cenv_next rho) delta).
Proof.
  intros G; split; apply cle_eval.
  - exact (cereg_mono _ (cereg_next _ G)).
  - intros m; exists m; exact (cat_le rho m (S m) G (le_S _ _ (le_n _))).
  - exact (cereg_mono _ G).
  - intros m; exists (S m); apply env_le_refl.
Qed.

(** The redex read one fuel later is cofinal with [s1wl], which is similar to the path
    abstraction of the branch read one fuel later. *)
Lemma ccof_redex_s1wl l rho delta : cereg rho ->
  ccof (ceval (plam (papp (tm_dshift (plam l)) (dvar 0))) (cenv_next rho) delta) (s1wl l rho delta).
Proof.
  intros G; split; intros m.
  - exists m; exact (beta_le_s1wl l rho delta m).
  - exists (S (S m)); exact (s1wl_le_beta l rho delta m G).
Qed.

Lemma csim_s1wl_next l rho delta : csim (s1wl l rho delta) (ceval (plam l) (cenv_next rho) delta).
Proof. intros m; exact (s1wl_sim l rho delta m). Qed.

(** * The environment of [s1ind_comt] at another scrutinee or branch at [loop] *)

Lemma ccof_cs1env_wl t y wb wl wl' R : creg y -> creg wb -> creg wl -> creg wl' -> cereg R -> ccof wl wl' ->
  ccof (ceval t (cs1env y wb wl R) dvar) (ceval t (cs1env y wb wl' R) dvar).
Proof.
  intros Ry Rb Rl Rl' GR (L1 & L2).
  pose proof (cereg_cs1env y wb wl R Ry Rb Rl GR) as E1; pose proof (cereg_cs1env y wb wl' R Ry Rb Rl' GR) as E2.
  split; apply cle_eval; [exact (cereg_mono _ E2) | | exact (cereg_mono _ E1) |];
    unfold cs1env, cs1envp; repeat apply cenv_le_ccons;
    first [apply cle_refl | apply cenv_le_refl | exact L1 | exact L2
      | exact (cereg_mono _ E1 0) | exact (cereg_mono _ E1 1) | exact (cereg_mono _ E1 2) | exact (cereg_mono _ E1 3)
      | exact (cereg_mono _ E2 0) | exact (cereg_mono _ E2 1) | exact (cereg_mono _ E2 2) | exact (cereg_mono _ E2 3)
      | intros k; exact (cereg_mono _ E1 (S k)) | intros k; exact (cereg_mono _ E1 (S (S k)))
      | intros k; exact (cereg_mono _ E1 (S (S (S k)))) | intros k; exact (cereg_mono _ E1 (S (S (S (S k)))))
      | intros k; exact (cereg_mono _ E2 (S k)) | intros k; exact (cereg_mono _ E2 (S (S k)))
      | intros k; exact (cereg_mono _ E2 (S (S (S k)))) | intros k; exact (cereg_mono _ E2 (S (S (S (S k)))))].
Qed.

(** The tube and the base of a stuck composition move along the order. *)
Lemma cle_tube_base c d : cle c d -> cle (chtube c) (chtube d) /\ cle (chbase c) (chbase d).
Proof.
  intros L; split; intros m; destruct (L m) as (m' & V); exists m'; intros s; apply (vle_tube_base _ _ (V dvar)).
Qed.

Lemma ccof_cs1env_y t y y' wb wl R : creg y -> creg y' -> creg wb -> creg wl -> cereg R -> ccof y y' ->
  ccof (ceval t (cs1env y wb wl R) dvar) (ceval t (cs1env y' wb wl R) dvar).
Proof.
  intros Ry Ry' Rb Rl GR (L1 & L2).
  pose proof (cereg_cs1env y wb wl R Ry Rb Rl GR) as E1; pose proof (cereg_cs1env y' wb wl R Ry' Rb Rl GR) as E2.
  destruct (cle_tube_base _ _ L1) as (T1 & B1); destruct (cle_tube_base _ _ L2) as (T2 & B2).
  assert (V1 : cle (fun m => vtube (chtube y m)) (fun m => vtube (chtube y' m)))
    by (intros m; destruct (T1 m) as (m' & V); exists m'; apply vle_vtube, V).
  assert (V2 : cle (fun m => vtube (chtube y' m)) (fun m => vtube (chtube y m)))
    by (intros m; destruct (T2 m) as (m' & V); exists m'; apply vle_vtube, V).
  split; apply cle_eval; [exact (cereg_mono _ E2) | | exact (cereg_mono _ E1) |];
    unfold cs1env, cs1envp; repeat apply cenv_le_ccons;
    first [apply cle_refl | apply cenv_le_refl | exact B1 | exact B2 | exact V1 | exact V2
      | exact (cereg_mono _ E1 0) | exact (cereg_mono _ E1 1) | exact (cereg_mono _ E1 2) | exact (cereg_mono _ E1 3)
      | exact (cereg_mono _ E2 0) | exact (cereg_mono _ E2 1) | exact (cereg_mono _ E2 2) | exact (cereg_mono _ E2 3)
      | intros k; exact (cereg_mono _ E1 (S k)) | intros k; exact (cereg_mono _ E1 (S (S k)))
      | intros k; exact (cereg_mono _ E1 (S (S (S k)))) | intros k; exact (cereg_mono _ E1 (S (S (S (S k)))))
      | intros k; exact (cereg_mono _ E2 (S k)) | intros k; exact (cereg_mono _ E2 (S (S k)))
      | intros k; exact (cereg_mono _ E2 (S (S (S k)))) | intros k; exact (cereg_mono _ E2 (S (S (S (S k)))))].
Qed.

Lemma csim_cs1env_wl t y wb wl wl' R : csim wl wl' ->
  csim (ceval t (cs1env y wb wl R) dvar) (ceval t (cs1env y wb wl' R) dvar).
Proof.
  intros Q; apply csim_eval; intros m; exists (fun j => j), dvar.
  rewrite tm_dsubst_id, tm_ren_id; split; [reflexivity | split; [apply dcomp_id_l |]].
  intros [| [| [| [| k]]]]; first [apply vsim_refl | apply Q].
Qed.

(** * The [s1ind] of terms *)

Section Term.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (b l x : tm).
Hypotheses (HK : csv phi (TS1 :: Gamma) C C) (KK : ckanv phi (TS1 :: Gamma) C C)
  (Hb : csem_tm_eq phi Gamma b b (ty_subst1 tbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b))
  (Hx : csem_tm_eq phi Gamma x x TS1).
Variables (delta : stage) (tau : nat -> tm) (rho : cenv) (sigma : stage) (r r' : dim) (a : cof).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (E : csub_per Gamma delta tau rho tau rho).

Local Notation lt := (tm_subst (dlift tau) l).
Local Notation X := (comp_shift sigma (ceval (tm_subst tau x) rho delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Local Notation W w := (ceval (s1ind_comt (ty_dsubst (dcomp sigma delta) (ty_subst (up tau) C)) r r' a)
  (cs1env X wb w (cenv_shift sigma rho)) dvar).

Hypothesis (H : chcom X r r' a).

(** The [s1ind] at the stage [σ] is related to the evaluation of [s1ind_comt] that it
    reads there. *)
Theorem s1ind_side_term :
  cper (ty_subst tau (ty_subst1 x C)) (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (ceval (tm_subst tau (s1ind C b l x)) rho delta))
    (W (comp_shift sigma (ceval (tm_subst tau (plam l)) rho delta))).
Proof.
  assert (Es : csub_per (s1vctx C Gamma) delta (s1bsub tau b l x) rho (s1bsub tau b l x) rho).
  { split; [split; [split; [exact E | exact (proj2 Hb _ _ _ _ _ Hs G G E)] |] |].
    - change (cper (ty_subst (scons (tm_subst tau b) tau) (TPath (s1vline C) (var 0) (var 0))) rho delta
        (ceval (tm_subst tau (plam l)) rho delta) (ceval (tm_subst tau (plam l)) rho delta)).
      rewrite s1bsub_path_ty; exact (proj2 Hp _ _ _ _ _ Hs G G E).
    - exact (proj2 Hx _ _ _ _ _ Hs G G E). }
  pose proof (s1var_side phi Gamma C delta (s1bsub tau b l x) rho sigma r r' a HK KK Hs G Es H) as P.
  assert (EC : ty_subst (up (s1bsub tau b l x)) (ty_ren (up_ren (fun k => 3 + k)) C) = ty_subst (up tau) C)
    by (rewrite ty_subst_ren; apply ty_subst_ext; intros [| k]; reflexivity).
  rewrite s1bsub_ty, s1bsub_var, EC in P.
  change (cper (ty_subst tau (ty_subst1 x C)) (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (ceval (s1ind (ty_subst (up tau) C) (tm_subst tau b)
       (papp (tm_dshift (plam lt)) (dvar 0)) (tm_subst tau x)) rho delta))
    (W (comp_shift sigma (ceval (plam (papp (tm_dshift (plam lt)) (dvar 0))) rho delta)))) in P.
  pose proof (cereg_shift sigma _ G) as GR.
  pose proof (creg_shift sigma _ (creg_eval (tm_subst tau x) _ delta G)) as RX.
  pose proof (creg_shift sigma _ (creg_eval (tm_subst tau b) _ delta G)) as Rb.
  (* The [s1ind] moved to the branch itself. *)
  apply (cper_l_ccof _ _ _ _ _ _ GR (creg_shift _ _ (creg_s1w _ _ (tm_subst tau x) lt _ _ G))
    (ccof_shift _ _ _ (ccof_s1ind_beta _ _ lt _ _ _ G))) in P.
  destruct (cper_reg _ _ _ _ _ P) as (_ & RD).
  apply (cper_csim_r _ _ _ _ _ _ _ GR (creg_shift _ _ (creg_eval _ _ _ G)) RD
    (csim_shift _ _ _ (csim_s1w_s1ind _ _ lt _ _ _)) (csim_refl _)) in P.
  destruct (cper_reg _ _ _ _ _ P) as (RL & _).
  (* The evaluation moved to the branch's path abstraction. *)
  pose proof (creg_shift sigma _ (creg_eval (plam (papp (tm_dshift (plam lt)) (dvar 0))) _ delta G)) as R0.
  pose proof (creg_shift sigma _ (creg_s1wl lt rho delta G)) as R1.
  pose proof (creg_shift sigma _ (creg_eval (plam lt) _ delta (cereg_next _ G))) as R2.
  pose proof (creg_shift sigma _ (creg_eval (plam lt) _ delta G)) as R3.
  assert (Rw : forall w, creg w -> creg (W w))
    by (intros w Rw; apply creg_eval, cereg_cs1env; assumption).
  apply (cper_r_ccof _ _ _ _ _ _ GR (Rw _ R1) (ccof_cs1env_wl _ _ _ _ _ _ RX Rb R0 R1 GR
    (ccof_shift _ _ _ (ccof_trans _ _ _ (ccof_next _ _ _ G) (ccof_redex_s1wl _ _ _ G))))) in P.
  apply (cper_csim_r _ _ _ _ _ _ _ GR RL (Rw _ R2) (csim_refl _)
    (csim_cs1env_wl _ _ _ _ _ _ (csim_shift _ _ _ (csim_s1wl_next _ _ _)))) in P.
  exact (cper_r_ccof _ _ _ _ _ _ GR (Rw _ R3) (ccof_cs1env_wl _ _ _ _ _ _ RX Rb R2 R3 GR
    (ccof_shift _ _ _ (ccof_sym _ _ (ccof_next _ _ _ G)))) P).
Qed.

End Term.
