(** A code line's derivations moved to the abstraction its composition
    composes at, under a renaming, in C4's completeness model (C4's
    Norm, part (n4e4e1), docs/plans/c4-norm.md): NbeElAbs.v's
    [teq_el_abs] at every renaming of the environments ([teq_el_abs_ren]),
    for a code natural in the sense of [unat] (NbePer.v), which relates
    the decodings a code reads at two stages under every renaming, as
    [teq_] itself does not. GluingKanCode.v's [el_rel] carries a line's
    relation to its closure ([gty_rel]) to the abstraction by it.

    Source: Written here, following NbeElPoints.v's [teq_el_point] and
    NbeElAbs.v's [teq_el_abs], with [unat] in place of the derivation
    at the line's own environment, and NbeDecode.v's [unat_el] for the
    move at a neutral code. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeElAbs.
From Loquat.CartesianUniverses Require Import NbeComEl NbeAbsSlots NbeRenLaws NbeKanSim NbeCofLevels
  NbeRegularRead.
Import ListNotations.

(** * Under a renaming *)

(** The composition's environment under a renaming: its base, its tube
    and the environment of its slots renamed. *)
Lemma ceenv_abs_env_ren z b T P R :
  ceenv (abs_env (cren z b) (cren z T) P (cenv_ren z R)) (cenv_ren z (abs_env b T P R)).
Proof.
  intros [| [| j]]; try (intros m s; apply req_refl).
  exact (comp_eq_trans _ _ _ (comp_eq_cvtube _ _ (comp_eq_sym _ _ (comp_eq_ren_eval z (nth j P abort) R dvar)))
           (fun m s => req_refl _)).
Qed.

(** A derivation at the renamed shift of a decoding moves to the renamed
    shift of the decoding read at the identity stage: at a code by
    [unat]'s second clause, at a neutral code by its third and
    [teq_el_cof]. *)
Lemma teq_el_ren_point l j c E D A1 delta1 theta z Y rhoY deltaY R :
  j <= l -> cereg E -> cereg rhoY -> unat (teq j) (ceval c E D) ->
  ccode (ceval c E D) dvar A1 delta1 ->
  teq l (TEl c) (cenv_ren z (cenv_shift theta E)) (dcomp theta D) Y rhoY deltaY R ->
  exists R', teq l A1 (cenv_ren z (cenv_shift theta (ccode_env (ceval c E D) dvar))) (dcomp theta delta1)
               Y rhoY deltaY R'.
Proof.
  intros Lj GE GY N Hc Dt.
  pose proof (creg_eval c _ D GE) as Gk.
  assert (GF : cereg (cenv_ren z (cenv_shift theta E))) by (apply cereg_ren, cereg_shift, GE).
  assert (G0 : cereg (cenv_ren z (cenv_shift theta (ccode_env (ceval c E D) dvar))))
    by (apply cereg_ren, cereg_shift, cereg_code, Gk).
  assert (EZ : comp_eq (cren z (comp_shift theta (ceval c E D)))
                 (ceval c (cenv_ren z (cenv_shift theta E)) (dcomp theta D))).
  { exact (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_eval theta c E D GE))
             (comp_eq_ren_eval z c _ _)). }
  assert (Sc : seq (dcomp theta dvar) (dcomp dvar theta)).
  { intros i; rewrite dcomp_id_l, dcomp_id_r; reflexivity. }
  destruct (proj1 N dvar A1 delta1 Hc theta) as [(A2 & d2 & K2) | (e & Ke)].
  - destruct (proj1 (proj2 N) z dvar theta A1 delta1 A2 d2 Hc K2) as (R1 & D1).
    destruct (ccode_stage_seq _ _ _ _ _ Gk Sc K2) as (d3 & K3 & S3).
    destruct (ccode_ext _ _ dvar _ _ EZ (proj2 (ccode_ren z (comp_shift theta (ceval c E D)) dvar A2 d3) K3))
      as (d4 & K4 & S4).
    pose proof (teq_el_l_inv l (uels l) _ _ _ _ _ _ _ _ _ (cereg_mono _ GF) K4 Dt) as DY.
    assert (GK4 : cereg (ccode_env (ceval c (cenv_ren z (cenv_shift theta E)) (dcomp theta D)) dvar))
      by (apply cereg_code, creg_eval, GF).
    assert (GK0 : cereg (cenv_ren z (ccode_env (ceval c E D) (dcomp theta dvar))))
      by (apply cereg_ren, cereg_code, Gk).
    pose proof (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ (teq_cumu _ _ _ _ _ _ _ _ _ Lj D1) GK0 G0) _ _ _ _ GK4 G0
      (ceenv_trans _ _ _ (fun k => comp_eq_ren z _ _ (ceenv_code_seq _ _ _ Gk Sc k))
         (ceenv_trans _ _ _ (fun k => comp_eq_sym _ _ (ceenv_code_ren z (comp_shift theta (ceval c E D)) dvar k))
            (ceenv_code _ _ dvar EZ)))
      (seq_trans _ _ _ S3 S4) (ceenv_refl _) (seq_refl _)) as D2.
    pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D2 (cereg_mono _ GK4) (cereg_mono _ G0))) as D3.
    eexists; exact (teq_trans_lvl _ _ _ _ _ _ _ _ D3 (cereg_mono _ G0) (cereg_mono _ GK4) _ _ _ _ DY (cereg_mono _ GY)).
  - destruct (proj1 (proj2 (proj2 N)) z dvar theta A1 delta1 e Hc Ke) as (R1 & D1).
    assert (G1 : cereg (fun _ : nat => cren z (comp_shift (dcomp theta dvar) (ceval c E D))))
      by exact (fun _ => creg_ren _ _ (creg_shift _ _ Gk)).
    pose proof (teq_el_cof j (uels j) (fun i _ => uels_creg j i) (fun i Hi => proj2 (uels_laws j i Hi))
      (fun i Hi => uels_cof j i Hi) _ _ _ _ _ _ _ D1 G1 G0 c _ _ GF
      (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ EZ))
         (ccof_trans _ _ _
            (ccof_comp_eq _ _ (comp_eq_ren z _ _ (comp_eq_shift_seq _ _ _ Gk (seq_sym _ _ (dcomp_id_r theta)))))
            (ccof_sym _ _ (ccof_var 0 _ dvar G1))))) as D2.
    pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ (teq_cumu _ _ _ _ _ _ _ _ _ Lj D2) (cereg_mono _ GF) (cereg_mono _ G0))) as D3.
    eexists; exact (teq_trans_lvl _ _ _ _ _ _ _ _ D3 (cereg_mono _ G0) (cereg_mono _ GF) _ _ _ _ Dt (cereg_mono _ GY)).
Qed.

(** So [teq_el_abs] holds under every renaming, where the code is
    natural; no derivation at the line's own environment is asked. *)
Theorem teq_el_abs_ren l j c E D A1 delta1 b T sigma x z Y rhoY deltaY R :
  j <= l -> cereg E -> creg b -> creg T -> cereg rhoY -> unat (teq j) (ceval c E D) ->
  ccode (ceval c E D) dvar A1 delta1 ->
  teq l (TEl c) (cenv_ren z (cenv_shift (dscons x sigma) E)) (dcomp (dscons x sigma) D) Y rhoY deltaY R ->
  exists R', teq l (ty_abs [] 2 (ty_dsubst delta1 A1))
    (cenv_ren z (cenv_shift sigma (abs_env b T (ty_parts [] (ty_dsubst delta1 A1)) (ccode_env (ceval c E D) dvar))))
    (dscons x sigma) Y rhoY deltaY R'.
Proof.
  intros Lj GE Rb RT GY N Hc Dt.
  destruct (teq_el_ren_point _ _ _ _ _ _ _ _ _ _ _ _ _ Lj GE GY N Hc Dt) as (R' & D1).
  pose proof (cereg_code _ dvar (creg_eval c _ D GE)) as Gk.
  assert (Gz : cereg (cenv_ren z (ccode_env (ceval c E D) dvar))) by (apply cereg_ren, Gk).
  assert (Gs : cereg (cenv_shift (dscons x sigma) (cenv_ren z (ccode_env (ceval c E D) dvar))))
    by (apply cereg_shift, Gz).
  exists R'.
  assert (GA : cereg (abs_env (cren z b) (cren z T) (ty_parts [] (ty_dsubst delta1 A1)) (cenv_ren z (ccode_env (ceval c E D) dvar))))
    by (apply cereg_abs_env; [apply creg_ren, Rb | apply creg_ren, RT | exact Gz]).
  assert (GA' : cereg (cenv_ren z (cenv_shift sigma (abs_env b T (ty_parts [] (ty_dsubst delta1 A1)) (ccode_env (ceval c E D) dvar)))))
    by (apply cereg_ren, cereg_shift, cereg_abs_env; [exact Rb | exact RT | exact Gk]).
  assert (D2 := teq_abs l (ty_dsubst delta1 A1) (cenv_shift (dscons x sigma) (cenv_ren z (ccode_env (ceval c E D) dvar)))
    (dscons x sigma) Y rhoY deltaY R' (teq_dsubst_l l A1 delta1 _ (dscons x sigma) Y rhoY deltaY R' Gs GY D1)
    Gs GY _ _ (cereg_shift _ _ GA)
    (cabs_com_el (ty_dsubst delta1 A1) _ (cren z b) (cren z T) Gz (creg_ren _ _ Rb) (creg_ren _ _ RT) sigma x)).
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D2 (cereg_shift _ _ GA) GY) _ _ _ _ GA' GY
    (fun k => comp_eq_shift _ _ _ (ceenv_abs_env_ren z b T _ _ k)) (seq_refl _) (ceenv_refl _) (seq_refl _)).
Qed.
