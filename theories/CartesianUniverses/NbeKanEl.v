(** The Kan predicate with a decoding of a code on the left in C4's
    completeness model, stage by stage (C4's Norm, part (n3d8g6c4d1),
    docs/plans/c4-norm.md). At a stage off its cofibration and along a
    direction not trivial, where the code line reads a code at the
    identity stage, a composition at [TEl c] reads the composition at
    the abstraction of that code's decoding under [vcom_el]'s
    environment (NbeComEl.v's [rcof_com_el_code]); the premises of the
    composition at [TEl c] against a right side [A'] give those at the
    abstraction against [A'] substituted by the stage (NbeElPrem.v's
    [ckan_prem_el_abs]), so the Kan predicate at the abstraction
    relates the two compositions there, at the decoding
    ([el_code_stage]), as NbeCperStat.v's [cper_glue] asks of each
    stage.

    Source: Written here, after C4's NbeKanGlue.v, which reads
    composition at Glue types stage by stage; C3 (CartesianCircle)
    has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeElPrem, CartesianUniverses.NbeKan,
    CartesianUniverses.NbeKanIcomPrem, CartesianUniverses.NbeComEl,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSimClo,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeElPrem.
From Loquat.CartesianUniverses Require Import NbeKan NbeKanIcomPrem NbeComEl NbeSubstWk
  NbeShiftLaws NbeSemDsubst NbeSimClo.
Import ListNotations.

(** The environment of [vcom_el]'s composition at a stage, as
    NbeElPrem.v's [ckan_prem_el_abs] gives it. *)
Definition el_env (c t b : tm) (E0 : cenv) (d : stage) (A1 : ty) (delta1 : stage) : cenv :=
  ccons (ceval b E0 d) (ccons (cvtube (ceval t (cenv_shift dshift E0) (dup d)))
    (fun j => cvtube (ceval (nth j (ty_parts [] (ty_dsubst delta1 A1)) abort)
                        (ccode_env (ceval c (cenv_shift dshift E0) (dup d)) dvar) dvar))).

(** * At a code stage *)

Section KanEl.

Variables (l : nat) (c : tm) (A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := com (TEl c) r r' a t b.
Let R := com A' r1 r1' a' t' b'.
Let D1 := dscons (dsubst delta r') delta.

(** At a stage where the code line reads a code, off the cofibration
    and along a direction not trivial, the composition reads the
    composition at the abstraction, related to the right side's by the
    Kan predicate at the abstraction. *)
Lemma el_code_stage sigma A1 delta1 :
  dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
    (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1)
    (cenv_shift sigma rho') dvar ->
  exists x, cper (TEl c) (cenv_shift sigma rho) (dcomp sigma D1) x (comp_shift sigma (ceval R rho' delta)) /\
    cagree l (uels l) (TEl c) (cenv_shift sigma rho) (dcomp sigma D1) (ceval L rho delta) sigma x.
Proof.
  intros Hr Ha Hc K.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof (ckan_prem_el_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS Hc)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & _); clear E1 E2 E3 E4 E5 E6 E7 K.
  eexists; split; [| left; exact (rcof_com_el_code c r r' a t b rho delta sigma G A1 delta1 Hr Ha Hc)].
  assert (GX : cereg (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1))
    by exact (el_GEcl c _ _ t b A1 delta1 Gs).
  apply (cper_csim_r _ _ _ _ _ _ _ GX (creg_eval _ _ _ GX) (creg_eval _ _ _ Gs') (csim_refl _)
    (csim_com_dsubst A' r1 r1' a' t' b' (cenv_shift sigma rho') (dcomp sigma delta))) in C1.
  apply (cper_r_eq _ _ _ _ _ _ GX (creg_shift _ _ (creg_eval _ _ _ G'))
    (comp_eq_sym _ _ (comp_eq_shift_eval sigma R rho' delta G'))) in C1.
  apply (cper_eenv _ _ _ _ _ _ _ GX (cereg_shift _ _ GX) (ceenv_sym _ _ (ceenv_shift_id _ GX))
    (seq_sym _ _ (seq_dvar_cons _ _))) in C1.
  apply (el_abs_cper_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS Hc) in C1.
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gs) Gs (ceenv_shift_id _ Gs) _ _ (comp_eq_refl _) _
    (creg_shift _ _ (creg_eval _ _ _ G')) C1).
  - intros [| i]; unfold D1, dcomp, dscons; cbn; rewrite dsubst_id; [apply dsubst_dcomp | reflexivity].
  - apply comp_eq_eval; [| apply seq_refl].
    apply ceenv_ccons; [apply comp_eq_sym, comp_eq_shift_eval, G | apply ceenv_refl].
  - apply creg_eval; intros [| k]; [apply creg_shift, creg_eval, G | exact (GX (S k))].
Qed.

End KanEl.
