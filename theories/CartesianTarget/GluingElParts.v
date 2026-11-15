(** An element of a Σ or a path type in C5's gluing family (Gluing.v), read
    through the type's parts: a family's reading fixes an instance's
    parts only up to type equality, so a component glued at any type is
    moved to them by [tyof_unique] ([gl_sigma_el], [gl_path_el]). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingElParts.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingKan.
From Loquat.CartesianTarget Require Import GluingKanBound GluingReflectSigma NbeGlueCodes NbeSemPath
  Presupposition.
Import ListNotations.

(** * An element read through a type's parts *)

(** A term is related at a path type's reading of its type if each of its instances is glued at the
    line, at any type. *)
Lemma gl_path_el l L a0 a1 rho delta P Q Gamma X t c : cereg rho ->
  glu l (TPath L a0 a1) rho delta P Q -> P Gamma X -> has_ty [] Gamma t X -> cper (TPath L a0 a1) rho delta c c ->
  (forall r, exists Z, gl_one l L (cenv_shift dvar rho) (dscons r (dcomp dvar delta)) Gamma Z (papp t r) (cpapp c r)) ->
  Q Gamma X t c.
Proof.
  intros Gr D Hp Tt Pc G.
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D) as (PA & EA & DA & SP & SE).
  pose proof (cereg_shift dvar _ Gr) as Gd.
  pose proof (proj1 (cper_reg _ _ _ _ _ Pc)) as Rc.
  destruct (proj1 (SP _ _) Hp) as (Hy & T1 & t0 & t1 & EX & Pa).
  apply (proj2 (SE _ _ _ _)); split; [exact (Logic.conj Rc (Logic.conj Tt Hy)) |].
  exists T1, t0, t1; split; [exact EX | split; [exact Pa |]].
  intros r; destruct (G r) as (Z & Hz).
  pose proof (proj1 Pa dvar r) as Pt; rewrite dctx_id in Pt.
  pose proof Pc as (k & R & Dt & _).
  pose proof (proj1 (proj2 (proj2 (proj1 (cper_path_iff _ _ _ _ _ _ _ _ _ Gr Dt) Pc))) dvar r) as Pl.
  assert (Rp : creg (cpapp c r)) by (apply creg_papp, Rc).
  assert (Ee : comp_eq (cpapp (comp_shift dvar c) r) (cpapp c r)) by exact (comp_eq_papp _ _ r (comp_eq_shift_dvar _ Rc)).
  apply (cper_l_eq _ _ _ _ _ _ Gd Rp Ee) in Pl; apply (cper_r_eq _ _ _ _ _ _ Gd Rp Ee) in Pl.
  pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ Gd Pl (DA dvar r) Hz) as He.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gd (ceenv_refl _) (seq_refl _)
    (glu_tm_tyof _ _ _ _ _ _ _ (DA dvar r) Gd _ _ _ _ He) (glu_tyof _ _ _ _ _ _ _ (DA dvar r) Gd _ _ Pt)) as EZ.
  exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (DA dvar r) Gd He EZ (Typing.E_refl _ _ _ _ (glu_tm_typed _ _ _ _ _ _ _ (DA dvar r) _ _ _ _ He))).
Qed.

(** A term is related at a Σ type's reading of its type if its first projection is glued, at any type,
    and its second projection, at each renaming, is related at the family's reading of the type. *)
Lemma gl_sigma_el l A C rho delta P Q Gamma X t c : cereg rho ->
  glu l (TSigma A C) rho delta P Q -> P Gamma X -> has_ty [] Gamma t X -> cper (TSigma A C) rho delta c c ->
  (exists Z, gl_one l A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta) Gamma Z (fst t) (cfst c)) ->
  (forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta -> forall x,
     cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x -> comp_eq x (cren xi (cfst c)) ->
     forall PC EC Z, glu l C (ccons x (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta) PC EC -> PC Delta Z ->
     has_ty [] Delta (snd (tm_ren xi t)) Z -> EC Delta Z (snd (tm_ren xi t)) (cren xi (csnd c))) ->
  Q Gamma X t c.
Proof.
  intros Gr D Hp Tt Pc G1 G2.
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & SP & SE).
  pose proof (proj1 (cper_reg _ _ _ _ _ Pc)) as Rc.
  destruct (proj1 (SP _ _) Hp) as (Hy & T1 & T2 & EX & Hf).
  pose proof (has_ty_wf_ctx _ _ _ _ Tt) as Wd.
  apply (proj2 (SE _ _ _ _)); split; [exact (Logic.conj Rc (Logic.conj Tt Hy)) |].
  exists T1, T2; split; [exact EX | split; [exact Hf |]].
  split; [intros xi; exact (proj1 (cper_sigma_ren _ _ _ _ _ xi Gr Pc)) |].
  split.
  - assert (G0 : cereg (cenv_ren (fun n => n) (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
    pose proof (proj1 (cper_sigma_ren _ _ _ _ _ (fun n => n) Gr Pc)) as P0.
    apply (cper_l_eq _ _ _ _ _ _ G0 (creg_fst _ Rc) (comp_eq_ren_id _)) in P0.
    apply (cper_r_eq _ _ _ _ _ _ G0 (creg_fst _ Rc) (comp_eq_ren_id _)) in P0.
    destruct G1 as (Z & Hz).
    pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ G0 P0 (DA (fun n => n) dvar) Hz) as He.
    assert (H0 : ren_ok (fun n => n) (dctx dvar Gamma) Gamma) by (rewrite dctx_id; apply ren_ok_id).
    pose proof (proj1 (proj2 Hf dvar _ Gamma H0 Wd)) as PT.
    rewrite ty_dsubst_id, ty_ren_id in PT.
    pose proof (tyof_unique _ _ _ _ _ _ _ _ G0 (ceenv_refl _) (seq_refl _)
      (glu_tm_tyof _ _ _ _ _ _ _ (DA (fun n => n) dvar) G0 _ _ _ _ He) (glu_tyof _ _ _ _ _ _ _ (DA (fun n => n) dvar) G0 _ _ PT)) as EZ.
    exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (DA (fun n => n) dvar) G0 He EZ (Typing.E_refl _ _ _ _ (glu_tm_typed _ _ _ _ _ _ _ (DA (fun n => n) dvar) _ _ _ _ He))).
  - intros xi Theta Hxi HD x Hx Ex Go Te.
    assert (H0 : ren_ok xi (dctx dvar Gamma) Theta) by (rewrite dctx_id; exact Hxi).
    pose proof (proj2 (proj2 Hf dvar xi Theta H0 HD)) as PF.
    rewrite (ty_dsubst_id T1), (ty_dsubst_id T2) in PF.
    refine (G2 xi Theta Hxi HD x Hx Ex _ _ _ (DB xi dvar x Hx) (PF _ x Hx Go Te) _).
    pose proof (T_conv _ _ _ _ _ (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ Tt _ _ Hxi HD) (ty_eq_ren _ _ _ _ _ _ Hxi HD EX)) as Tr.
    exact (T_snd _ _ _ _ _ Tr).
Qed.

(** * Examples *)

(** At a path type between booleans, a term all of whose instances are glued is related. *)
Example gl_path_el_bool l a0 a1 rho delta P Q Gamma X t c : cereg rho ->
  glu l (TPath TBool a0 a1) rho delta P Q -> P Gamma X -> has_ty [] Gamma t X -> cper (TPath TBool a0 a1) rho delta c c ->
  (forall r, exists Z, gl_one l TBool (cenv_shift dvar rho) (dscons r (dcomp dvar delta)) Gamma Z (papp t r) (cpapp c r)) ->
  Q Gamma X t c.
Proof. exact (gl_path_el _ _ _ _ _ _ _ _ _ _ _ _). Qed.
