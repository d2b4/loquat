(** The semantic rules of path abstraction in C1c's completeness
    model: the typing rule of [plam] and its congruence, path β and
    path η (NbeSemJudg.v states the judgments, NbeSemPath.v the rules
    that need no path abstraction).

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, end of §4.4 (p. 47, read in the thesis's PDF), where
    semantic typing justifies the typing and equality rules.
    Departures:
    - Evaluation takes a fuel, so a path abstraction applied at a
      dimension and its body at the extended stage are related through
      the cofinal order (NbePlam.v).
    - Congruence and η are proved at the line only; the endpoints
      follow from the path's own (NbePlam.v).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbePlam, CartesianPiSigma.NbeSemPath,
    CartesianPiSigma.NbeSemForm, CartesianPiSigma.NbeSemPi,
    CartesianPiSigma.SubstLaws, CartesianPiSigma.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export NbePlam.
From Loquat.CartesianPiSigma Require Import SubstLaws ContextLaws NbeSemForm NbeSemPi.
Import ListNotations.

(** * Typing and congruence *)

Theorem csem_plam phi Gamma A t a0 a1 :
  csem_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  csem_tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  csem_has_ty phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros Ht Ha0 Ha1.
  assert (HP : csem_wf_ty phi Gamma (TPath A a0 a1)).
  { apply csem_wf_path; [exact (proj1 Ht)
                        | exact (csem_tm_trans _ _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Ha0) Ha0)
                        | exact (csem_tm_trans _ _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Ha1) Ha1)]. }
  split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 HP _ _ _ _ _ Hs G G' E) as PT; cbn [ty_subst tm_subst] in PT |- *.
  set (c := ceval (plam (tm_subst (dlift tau) t)) rho delta).
  assert (L : forall tau1 rho1, cereg rho1 -> csub_per Gamma delta tau rho tau1 rho1 ->
    forall sigma r,
    cper (ty_subst (dlift tau) A) (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
      (cpapp (comp_shift sigma c) r)
      (cpapp (comp_shift sigma (ceval (plam (tm_subst (dlift tau1) t)) rho1 delta)) r)).
  { intros tau1 rho1 G1 E1 sigma r; apply cper_plam_line; [exact G | exact G1 |].
    apply (proj2 Ht); [apply Instances.sat_shift, Instances.sat_comp, Hs
                      | apply cereg_shift, G | apply cereg_shift, G1 |].
    apply csub_per_dlift; [apply cereg_shift, G | apply cereg_shift, G1 |].
    apply csub_per_shift; assumption. }
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 HP _ Hs) G G' E) as El.
  (* The endpoints of the left path, from the instances of its body. *)
  assert (End : forall b, cper (ty_subst (dlift tau) A) rho (dscons (dend b) delta)
    (cpapp c (dend b)) (ceval (tm_subst tau (tend b a0 a1)) rho delta)).
  { intros b.
    assert (Hb : csem_tm_eq phi Gamma (tm_dsubst1 (dend b) t) (tend b a0 a1)
                   (ty_dsubst1 (dend b) A))
      by (destruct b; assumption).
    pose proof (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Hb Hs G G El) as P.
    rewrite tm_subst_dsubst1 in P; unfold tm_dsubst1 in P.
    refine (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _) (ccof_sym _ _ (ccof_papp_plam _ _ _ _ G))
      (ccof_refl _) (creg_papp _ _ (creg_eval _ _ _ G)) (creg_eval _ _ _ G) _).
    refine (cper_ext _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_refl _)
      (comp_eq_eval _ rho rho (dcomp delta (dscons (dend b) dvar)) (dscons (dend b) delta)
         (ceenv_refl _) _)
      (comp_eq_refl _) (creg_eval _ _ _ G) (creg_eval _ _ _ G) _);
      [destruct b; intros [|n]; reflexivity |].
    refine (cper_csim_r _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G)
      (fun m => eval_dsubst_sim m _ _ _ _) (csim_refl _) _).
    destruct b; exact P. }
  assert (P0 : cper (TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1))
                 rho delta c c).
  { assert (Rc : creg c) by (apply creg_eval, G).
    split; [exact Rc | split; [exact Rc | split; [exact (L _ _ G El) |]]].
    exact (conj (End false) (conj (End false) (conj (End true) (End true)))). }
  exact (cper_path_of_line _ _ _ _ _ _ _ _ _ _ _ _ _ G PT P0 (creg_eval _ _ _ G') (L _ _ G' E)).
Qed.

Theorem csem_plam_cong phi Gamma A t t' a0 a1 :
  csem_has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  csem_tm_eq phi Gamma (plam t) (plam t') (TPath A a0 a1).
Proof.
  intros (HP & Hl) (_ & H); split; [exact HP |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hl _ _ _ _ _ Hs G G' E) as Pl.
  pose proof (proj2 HP _ _ _ _ _ Hs G G' E) as PT; cbn [ty_subst tm_subst] in Pl, PT |- *.
  refine (cper_path_of_line _ _ _ _ _ _ _ _ _ _ _ _ _ G PT Pl (creg_eval _ _ _ G') _).
  intros sigma r; apply cper_plam_line; [exact G | exact G' |].
  apply H; [apply Instances.sat_shift, Instances.sat_comp, Hs
            | apply cereg_shift, G | apply cereg_shift, G' |].
  apply csub_per_dlift; [apply cereg_shift, G | apply cereg_shift, G' |].
  apply csub_per_shift; assumption.
Qed.

(** * β *)

(** The stage of an instance at [r] is the stage extended by [r]'s value. *)
Lemma seq_dsubst1 delta r : seq (dscons (dsubst delta r) delta) (dcomp delta (dscons r dvar)).
Proof. intros [|n]; reflexivity. Qed.

Theorem csem_path_beta phi Gamma A a0 a1 t r :
  csem_has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  csem_tm_eq phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros (HP & Hl); split; [exact (csem_wf_dsubst1 _ _ _ _ _ r HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hl _ _ _ _ _ Hs G G' E) as (Rc & Rc' & L & _); cbn [ty_subst tm_subst] in Rc, Rc', L.
  specialize (L dvar (dsubst delta r)).
  rewrite ty_subst_dsubst1, tm_subst_dsubst1; unfold ty_dsubst1, tm_dsubst1.
  apply (proj2 (cper_ty_dsubst _ _ _ _ _ _ G)).
  change (tm_subst tau (papp (plam t) r)) with (papp (plam (tm_subst (dlift tau) t)) r).
  set (u := tm_subst (dlift tau) t); set (u' := tm_subst (dlift tau') t).
  assert (L1 : cper (ty_subst (dlift tau) A) rho (dcomp delta (dscons r dvar))
    (cpapp (ceval (plam u) rho delta) (dsubst delta r))
    (cpapp (ceval (plam u') rho' delta) (dsubst delta r))).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) _
      (comp_eq_papp _ _ _ (comp_eq_shift_id _ Rc)) (comp_eq_papp _ _ _ (comp_eq_shift_id _ Rc'))
      (creg_papp _ _ Rc) (creg_papp _ _ Rc') L).
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n)]. }
  refine (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') (csim_refl _)
    (fun m => eval_dsubst_sim m u' _ _ _) _).
  refine (cper_ext _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_refl _) (comp_eq_refl _)
    (comp_eq_eval u' rho' rho' (dscons (dsubst delta r) delta) _ (ceenv_refl _)
       (seq_dsubst1 delta r))
    (creg_eval _ _ _ G) (creg_eval u' rho' (dcomp delta (dscons r dvar)) G') _).
  exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
    (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G)) (ccof_papp_plam _ _ _ _ G')
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') L1).
Qed.

(** * η *)

Theorem csem_path_eta phi Gamma A a0 a1 t :
  csem_has_ty phi Gamma t (TPath A a0 a1) ->
  csem_tm_eq phi Gamma t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1).
Proof.
  intros (HP & H); split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as P.
  pose proof (proj2 HP _ _ _ _ _ Hs G G' E) as PT.
  change (tm_subst tau' (plam (papp (tm_dshift t) (dvar 0))))
    with (plam (papp (tm_subst (dlift tau') (tm_dshift t)) (dvar 0))).
  rewrite tm_subst_dshift; cbn [ty_subst] in P, PT |- *.
  refine (cper_path_of_line _ _ _ _ _ _ _ _ _ _ _ _ _ G PT P (creg_eval _ _ _ G') _).
  intros sigma r; destruct P as (Rc & _ & L & _).
  exact (cper_eta_line _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G'
    (creg_papp _ _ (creg_shift _ _ Rc)) (L sigma r)).
Qed.

(** * Examples *)

(** The constant path at [true] is a path from [true] to itself. *)
Example csem_plam_true : csem_has_ty nil nil (plam ttrue) (TPath TBool ttrue ttrue).
Proof.
  apply csem_plam; [apply csem_true | apply csem_true | apply csem_true]; apply csem_ctx_nil.
Qed.

(** It applied at [0] is [true]. *)
Example csem_plam_true_beta :
  csem_tm_eq nil nil (papp (plam ttrue) d0) ttrue TBool.
Proof. exact (csem_path_beta _ _ _ _ _ _ d0 csem_plam_true). Qed.
