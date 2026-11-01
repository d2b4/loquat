(** The semantic rules of path abstraction in C4's completeness model
    (C4's Norm, part (n3d8d3b), docs/plans/c4-norm.md): the typing rule
    of [plam] and its congruence, path β and path η (NbeSemJudg.v
    states the judgments, NbeSemPath.v the rules that need no path
    abstraction).

    Source: Written here, following C3's NbeSemPathLam.v
    (CartesianCircle), its rules named above. C3's file follows Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, end of §4.4 (p. 47), through
    C2's and C1c's. Departures: the relation at a path type is read
    from a derivation that the judgment's path type gives at the left
    substitution ([cper_path_iff] of NbeSemPath.v); congruence and η
    are proved at the line only, the endpoints following from the
    path's own (NbePlam.v), with no use of the path type's equality to
    its right instance.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances,
    CartesianUniverses.NbePlam, CartesianUniverses.NbePathEnds,
    CartesianUniverses.EvalSimilar, CartesianUniverses.SubstLaws,
    CartesianUniverses.NbeSimClo, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbePlam.
From Loquat.CartesianUniverses Require Import NbePathEnds EvalSimilar SubstLaws
  NbeSimClo.
Import ListNotations.

(** * Typing and congruence *)

Theorem csem_plam phi Gamma A t a0 a1 :
  csem_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  csem_tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  csem_has_ty phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros Ht Ha0 Ha1; pose proof (proj1 (proj1 Ha0)) as HG.
  assert (HP : csem_wf_ty phi Gamma (TPath A a0 a1)).
  { apply csem_wf_path; [exact (proj1 Ht)
                        | exact (csem_tm_trans _ _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Ha0) Ha0)
                        | exact (csem_tm_trans _ _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Ha1) Ha1)]. }
  split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as El.
  destruct HP as (_ & l & HP); destruct (HP _ _ _ _ _ Hs G G El) as (R & D).
  cbn [ty_subst tm_subst] in D |- *.
  set (c := ceval (plam (tm_subst (dlift tau) t)) rho delta).
  assert (L : forall tau1 rho1, cereg rho1 -> csub_per Gamma delta tau rho tau1 rho1 ->
    forall sigma r,
    cper (ty_subst (dlift tau) A) (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
      (cpapp (comp_shift sigma c) r)
      (cpapp (comp_shift sigma (ceval (plam (tm_subst (dlift tau1) t)) rho1 delta)) r)).
  { intros tau1 rho1 G1 E1 sigma r.
    apply cper_plam_line; [apply cereg_shift, G | exact G | exact G1 |].
    apply (proj2 Ht); [apply Instances.sat_shift, Instances.sat_comp, Hs
                      | apply cereg_shift, G | apply cereg_shift, G1 |].
    apply csub_per_dlift; [apply cereg_shift, G | apply cereg_shift, G1 |].
    exact (csem_shift _ _ _ _ _ _ _ _ HG Hs G G1 E1). }
  (* The endpoints of the left path, from the instances of its body. *)
  assert (End : forall b, cper (ty_subst (dlift tau) A) rho (dscons (dend b) delta)
    (cpapp c (dend b)) (ceval (tm_subst tau (tend b a0 a1)) rho delta)).
  { intros b.
    assert (Hb : csem_tm_eq phi Gamma (tm_dsubst1 (dend b) t) (tend b a0 a1)
                   (ty_dsubst1 (dend b) A))
      by (destruct b; assumption).
    pose proof (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Hb Hs G G El) as P.
    rewrite tm_subst_dsubst1 in P; unfold tm_dsubst1 in P.
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_papp _ _ (creg_eval _ _ _ G))
      (ccof_sym _ _ (ccof_papp_plam _ _ _ _ G)) _).
    refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G)
      (comp_eq_eval _ rho rho (dcomp delta (dscons (dend b) dvar)) (dscons (dend b) delta)
         (ceenv_refl _) _) _);
      [destruct b; intros [|n]; reflexivity |].
    refine (cper_csim_r _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G)
      (fun m => eval_dsubst_sim m _ _ _ _) (csim_refl _) _).
    destruct b; exact P. }
  assert (P0 : cper (TPath (ty_subst (dlift tau) A) (tm_subst tau a0) (tm_subst tau a1))
                 rho delta c c).
  { assert (Rc : creg c) by (apply creg_eval, G).
    apply (cper_path_iff _ _ _ _ _ _ _ _ _ G D).
    split; [exact Rc | split; [exact Rc | split; [exact (L _ _ G El) |]]].
    exact (conj (End false) (conj (End false) (conj (End true) (End true)))). }
  exact (cper_path_of_line _ _ _ _ _ _ _ _ G P0 (creg_eval _ _ _ G') (L _ _ G' E)).
Qed.

Theorem csem_plam_cong phi Gamma A t t' a0 a1 :
  csem_has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  csem_tm_eq phi Gamma (plam t) (plam t') (TPath A a0 a1).
Proof.
  intros (HP & Hl) (_ & H); split; [exact HP |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hl _ _ _ _ _ Hs G G' E) as Pl; cbn [ty_subst tm_subst] in Pl |- *.
  refine (cper_path_of_line _ _ _ _ _ _ _ _ G Pl (creg_eval _ _ _ G') _).
  intros sigma r; apply cper_plam_line; [apply cereg_shift, G | exact G | exact G' |].
  apply H; [apply Instances.sat_shift, Instances.sat_comp, Hs
            | apply cereg_shift, G | apply cereg_shift, G' |].
  apply csub_per_dlift; [apply cereg_shift, G | apply cereg_shift, G' |].
  exact (csem_shift _ _ _ _ _ _ _ _ (proj1 HP) Hs G G' E).
Qed.

(** * β *)

Theorem csem_path_beta phi Gamma A a0 a1 t r :
  csem_has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  csem_tm_eq phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros (HP & Hl); split; [exact (csem_wf_dsubst1 _ _ _ _ _ r HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Hl _ _ _ _ _ Hs G G' E) as P; cbn [ty_subst tm_subst] in P.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & Rc').
  pose proof (cper_path_line _ _ _ _ _ _ _ dvar (dsubst delta r) G P) as L.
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

(** * η *)

Theorem csem_path_eta phi Gamma A a0 a1 t :
  csem_has_ty phi Gamma t (TPath A a0 a1) ->
  csem_tm_eq phi Gamma t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1).
Proof.
  intros (HP & H); split; [exact HP |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as P.
  change (tm_subst tau' (plam (papp (tm_dshift t) (dvar 0))))
    with (plam (papp (tm_subst (dlift tau') (tm_dshift t)) (dvar 0))).
  rewrite tm_subst_dshift; cbn [ty_subst] in P |- *.
  refine (cper_path_of_line _ _ _ _ _ _ _ _ G P (creg_eval _ _ _ G') _).
  intros sigma r.
  exact (cper_eta_line _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G' (cper_path_line _ _ _ _ _ _ _ _ _ G P)).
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
