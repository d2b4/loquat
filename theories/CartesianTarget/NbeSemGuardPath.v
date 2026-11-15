(** Path types in the guarded judgments of C5's completeness model
    (NbeSemGuard.v): formation, application at a dimension and at an
    end, abstraction, whose body is judged under a dimension binder
    at the guard shifted past it, its congruence, path beta and η. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemPath.v and
    NbeSemPathLam.v, restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbePathEnds SubstLaws NbePerLeft NbePlam NbeSimClo.
From Loquat.CartesianTarget Require Export NbeSemGuardEquiv.
Import ListNotations.

(** * Formation *)

(** A guarded judgment at an instance of a line of types relates at the
    line, at the stage that reads the instance's dimension. *)
Lemma cgper_dsubst1_line r phi Gamma P a k A t t' delta tau rho tau' rho' :
  cgsem_tm_eq phi Gamma P a k t t' (ty_dsubst1 r A) ->
  csat delta phi -> cereg rho -> cereg rho' -> cgsub Gamma P a k delta tau rho tau' rho' ->
  cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta)
    (ceval (tm_subst tau t) rho delta) (ceval (tm_subst tau' t') rho' delta).
Proof.
  intros Ht Hs G G' E.
  exact (proj2 (cper_line_dsubst1 r A delta tau rho _ _ G) (proj2 Ht _ _ _ _ _ Hs G G' E)).
Qed.

Theorem cgsem_ty_path phi Gamma P a k A A' a0 a0' a1 a1' :
  cgsem_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) A A' ->
  cgsem_tm_eq phi Gamma P a k a0 a0' (ty_dsubst1 d0 A) ->
  cgsem_tm_eq phi Gamma P a k a1 a1' (ty_dsubst1 d1 A) ->
  cgsem_ty_eq phi Gamma P a k (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros (_ & lA & HA) Ha0 Ha1; pose proof (proj1 (proj1 Ha0)) as HG.
  split; [exact HG |]; exists lA.
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  eexists; eapply teq_path with
    (RA := fun sigma r => cper (ty_subst (dlift tau) A) (cenv_shift sigma rho) (dscons r (dcomp sigma delta)))
    (RA0 := cper (ty_subst (dlift tau) A) rho (dscons d0 delta))
    (RA1 := cper (ty_subst (dlift tau) A) rho (dscons d1 delta)).
  - intros sigma r.
    pose proof (cereg_shift sigma _ G) as G1; pose proof (cereg_shift sigma _ G') as G1'.
    apply (cteq_cper _ _ _ _ _ _ _ G1 G1'), HA;
      [apply csat_shift, csat_comp, Hs | exact G1 | exact G1' |].
    exact (cgsub_line _ _ _ _ _ _ _ _ _ _ HG Hs G G' E sigma r).
  - apply (cteq_cper _ _ _ _ _ _ _ G G'), HA;
      [apply csat_shift, Hs | exact G | exact G' | apply cgsub_dlift; assumption].
  - apply (cteq_cper _ _ _ _ _ _ _ G G'), HA;
      [apply csat_shift, Hs | exact G | exact G' | apply cgsub_dlift; assumption].
  - exact (cgper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha0 Hs G G' E).
  - exact (cgper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha1 Hs G G' E).
  - apply releq_refl.
Qed.

(** * Application at a dimension *)

(** The instance of a valid line of types at a dimension is valid. *)
Lemma cgsem_wf_dsubst1 phi Gamma P a k A a0 a1 r :
  cgsem_ty_eq phi Gamma P a k (TPath A a0 a1) (TPath A a0 a1) ->
  cgsem_ty_eq phi Gamma P a k (ty_dsubst1 r A) (ty_dsubst1 r A).
Proof.
  intros (HG & l & HP); split; [exact HG |]; exists l; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (HP _ _ _ _ _ Hs G G' E) as T; cbn [ty_subst] in T.
  rewrite !ty_subst_dsubst1; unfold ty_dsubst1; apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G')).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) _ (ceenv_refl _) _
    (cteq_path_line _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r) G G' T));
    apply seq_dsubst1.
Qed.

Theorem cgsem_papp phi Gamma P a k A a0 a1 t t' r r' :
  cgsem_tm_eq phi Gamma P a k t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
  cgsem_tm_eq phi Gamma P a k (papp t r) (papp t' r') (ty_dsubst1 r A).
Proof.
  intros (HP & Ht) Hr; split; [exact (cgsem_wf_dsubst1 _ _ _ _ _ _ _ _ r HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Ht _ _ _ _ _ Hs G G' E) as T; cbn [ty_subst] in T.
  destruct (cper_reg _ _ _ _ _ T) as (Rc & Rc').
  pose proof (cper_path_line _ _ _ _ _ _ _ dvar (dsubst delta r) G T) as L.
  apply (proj1 (cper_line_dsubst1 _ _ _ _ _ _ _ G)).
  assert (L1 : cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta)
    (cpapp (ceval (tm_subst tau t) rho delta) (dsubst delta r))
    (cpapp (ceval (tm_subst tau' t') rho' delta) (dsubst delta r'))).
  { rewrite <- (csat_entails_eq _ _ _ _ Hs Hr).
    refine (cper_ext _ _ _ _ _ _ _ G (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rc))
      (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rc')) (creg_papp _ _ Rc) (creg_papp _ _ Rc') _).
    refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) _ L).
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n)]. }
  cbn [tm_subst].
  exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
    (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G)) (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G')) L1).
Qed.

Theorem cgsem_papp_end b phi Gamma P a k A a0 a1 t :
  cgsem_tm_eq phi Gamma P a k t t (TPath A a0 a1) ->
  cgsem_tm_eq phi Gamma P a k (papp t (dend b)) (tend b a0 a1) (ty_dsubst1 (dend b) A).
Proof.
  intros (HP & Ht); split; [exact (cgsem_wf_dsubst1 _ _ _ _ _ _ _ _ _ HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ (proj1 HP) Hs G G' E) as El.
  pose proof (Ht _ _ _ _ _ Hs G G El) as Pt; cbn [ty_subst] in Pt.
  destruct HP as (_ & l & HP); pose proof (HP _ _ _ _ _ Hs G G' E) as PT; cbn [ty_subst] in PT.
  pose proof (cper_trans _ _ _ _ _ _ G (cper_path_end b _ _ _ _ _ _ _ G Pt)
    (cteq_path_end b _ _ _ _ _ _ _ _ _ _ _ G G' PT)) as T.
  apply (proj1 (cper_line_dsubst1 _ _ _ _ _ _ _ G)).
  replace (dsubst delta (dend b)) with (dend b) by (destruct b; reflexivity).
  change (tm_subst tau (papp t (dend b))) with (papp (tm_subst tau t) (dend b)).
  replace (ceval (tm_subst tau' (tend b a0 a1)) rho' delta)
    with (ceval (tend b (tm_subst tau' a0) (tm_subst tau' a1)) rho' delta) by (destruct b; reflexivity).
  refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) _ T).
  destruct b; exact (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G)).
Qed.

(** * Abstraction *)

Theorem cgsem_plam phi Gamma P a k A t a0 a1 :
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) t t A ->
  cgsem_tm_eq phi Gamma P a k (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  cgsem_tm_eq phi Gamma P a k (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  cgsem_tm_eq phi Gamma P a k (plam t) (plam t) (TPath A a0 a1).
Proof.
  intros Ht Ha0 Ha1; pose proof (proj1 (proj1 Ha0)) as HG.
  assert (HP : cgsem_ty_eq phi Gamma P a k (TPath A a0 a1) (TPath A a0 a1)).
  { apply cgsem_ty_path; [exact (proj1 Ht)
      | exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_tm_sym _ _ _ _ _ _ _ _ Ha0) Ha0)
      | exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_tm_sym _ _ _ _ _ _ _ _ Ha1) Ha1)]. }
  split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (cgsub_refl_l _ _ _ _ _ _ _ _ _ _ HG Hs G G' E) as El.
  destruct HP as (_ & l & HP); destruct (HP _ _ _ _ _ Hs G G El) as (R & D).
  cbn [ty_subst tm_subst] in D |- *.
  set (c := ceval (plam (tm_subst (dlift tau) t)) rho delta).
  assert (L : forall tau1 rho1, cereg rho1 -> cgsub Gamma P a k delta tau rho tau1 rho1 ->
    forall sigma r,
    cper (ty_subst (dlift tau) A) (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
      (cpapp (comp_shift sigma c) r)
      (cpapp (comp_shift sigma (ceval (plam (tm_subst (dlift tau1) t)) rho1 delta)) r)).
  { intros tau1 rho1 G1 E1 sigma r.
    apply cper_plam_line; [apply cereg_shift, G | exact G | exact G1 |].
    apply (proj2 Ht); [apply csat_shift, csat_comp, Hs
                      | apply cereg_shift, G | apply cereg_shift, G1 |].
    exact (cgsub_line _ _ _ _ _ _ _ _ _ _ HG Hs G G1 E1 sigma r). }
  assert (End : forall b, cper (ty_subst (dlift tau) A) rho (dscons (dend b) delta)
    (cpapp c (dend b)) (ceval (tm_subst tau (tend b a0 a1)) rho delta)).
  { intros b.
    assert (Hb : cgsem_tm_eq phi Gamma P a k (tm_dsubst1 (dend b) t) (tend b a0 a1)
                   (ty_dsubst1 (dend b) A))
      by (destruct b; assumption).
    pose proof (cgper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Hs G G El) as T.
    rewrite tm_subst_dsubst1 in T; unfold tm_dsubst1 in T.
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_papp _ _ (creg_eval _ _ _ G))
      (ccof_sym _ _ (ccof_papp_plam _ _ _ _ G)) _).
    refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G)
      (comp_eq_eval _ rho rho (dcomp delta (dscons (dend b) dvar)) (dscons (dend b) delta)
         (ceenv_refl _) _) _);
      [destruct b; intros [|n]; reflexivity |].
    refine (cper_csim_r _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G)
      (fun m => eval_dsubst_sim m _ _ _ _) (csim_refl _) _).
    destruct b; exact T. }
  assert (P0 : cper (TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1))
                 rho delta c c).
  { assert (Rc : creg c) by (apply creg_eval, G).
    apply (cper_path_iff _ _ _ _ _ _ _ _ _ G D).
    split; [exact Rc | split; [exact Rc | split; [exact (L _ _ G El) |]]].
    exact (Logic.conj (End false) (Logic.conj (End false) (Logic.conj (End true) (End true)))). }
  exact (cper_path_of_line _ _ _ _ _ _ _ _ G P0 (creg_eval _ _ _ G') (L _ _ G' E)).
Qed.

(** * Path beta *)

Theorem cgsem_path_beta phi Gamma P c k A a0 a1 t r :
  cgsem_tm_eq phi Gamma P c k (plam t) (plam t) (TPath A a0 a1) ->
  cgsem_tm_eq phi Gamma P c k (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros (HP & Hl); split; [exact (cgsem_wf_dsubst1 _ _ _ _ _ _ _ _ r HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hl _ _ _ _ _ Hs G G' E) as P'; cbn [ty_subst tm_subst] in P'.
  destruct (cper_reg _ _ _ _ _ P') as (Rc & Rc').
  pose proof (cper_path_line _ _ _ _ _ _ _ dvar (dsubst delta r) G P') as L.
  apply (proj1 (cper_line_dsubst1 _ _ _ _ _ _ _ G)).
  rewrite tm_subst_dsubst1; unfold tm_dsubst1.
  change (tm_subst tau (papp (plam t) r)) with (papp (plam (tm_subst (dlift tau) t)) r).
  set (u := tm_subst (dlift tau) t) in *; set (u' := tm_subst (dlift tau') t) in *.
  assert (L1 : cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta)
    (cpapp (ceval (plam u) rho delta) (dsubst delta r))
    (cpapp (ceval (plam u') rho' delta) (dsubst delta r))).
  { refine (cper_ext _ _ _ _ _ _ _ G (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rc))
      (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rc')) (creg_papp _ _ Rc) (creg_papp _ _ Rc') _).
    refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) _ L).
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n)]. }
  refine (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ G') (fun m => eval_dsubst_sim m u' _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ G (creg_eval u' rho' (dcomp delta (dscons r dvar)) G')
    (comp_eq_eval u' rho' rho' (dscons (dsubst delta r) delta) _ (ceenv_refl _)
       (seq_dsubst1 delta r)) _).
  refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_papp_plam _ _ _ _ G') _).
  exact (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G)) L1).
Qed.

(** * Congruence and η *)

Theorem cgsem_plam_cong phi Gamma P a k A t t' a0 a1 :
  cgsem_tm_eq phi Gamma P a k (plam t) (plam t) (TPath A a0 a1) ->
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) t t' A ->
  cgsem_tm_eq phi Gamma P a k (plam t) (plam t') (TPath A a0 a1).
Proof.
  intros (HP & Hl) H; split; [exact HP |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hl _ _ _ _ _ Hs G G' E) as Pl; cbn [ty_subst tm_subst] in Pl |- *.
  refine (cper_path_of_line _ _ _ _ _ _ _ _ G Pl (creg_eval _ _ _ G') _).
  intros sigma r; apply cper_plam_line; [apply cereg_shift, G | exact G | exact G' |].
  apply (proj2 H); [apply csat_shift, csat_comp, Hs | apply cereg_shift, G | apply cereg_shift, G' |].
  exact (cgsub_line _ _ _ _ _ _ _ _ _ _ (proj1 HP) Hs G G' E sigma r).
Qed.

Theorem cgsem_path_eta phi Gamma P a k A a0 a1 t :
  cgsem_tm_eq phi Gamma P a k t t (TPath A a0 a1) ->
  cgsem_tm_eq phi Gamma P a k t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1).
Proof.
  intros (HP & H); split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as P'.
  change (tm_subst tau' (plam (papp (tm_dshift t) (dvar 0))))
    with (plam (papp (tm_subst (dlift tau') (tm_dshift t)) (dvar 0))).
  rewrite tm_subst_dshift; cbn [ty_subst] in P' |- *.
  refine (cper_path_of_line _ _ _ _ _ _ _ _ G P' (creg_eval _ _ _ G') _).
  intros sigma r.
  exact (cper_eta_line _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G' (cper_path_line _ _ _ _ _ _ _ _ _ G P')).
Qed.

(** * Examples *)

(** The constant path at [true] under a guarded boolean. *)
Example cgsem_plam_true :
  cgsem_tm_eq [] [] TBool ctop ttrue (plam ttrue) (plam ttrue) (TPath TBool ttrue ttrue).
Proof.
  assert (H0 : csem_ctx [] []) by apply csem_ctx_nil.
  assert (H1 : csem_ctx [] [TBool]) by exact (csem_ctx_cons _ _ _ H0 (csem_bool _ _ H0)).
  assert (Ht : csem_has_ty [] [TBool] ttrue TBool) by exact (csem_true _ _ H1).
  apply cgsem_plam; apply cgsem_tm_of; exact Ht.
Qed.
