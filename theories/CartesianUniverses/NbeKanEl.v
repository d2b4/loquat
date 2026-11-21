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
    stage. At any stage where the code line reads a code, the same
    predicate relates the right side's composition to itself, to its
    tube and to its base, through the composition at the abstraction
    (part (n3d8h1c1), [el_code_rr], in NbeKanSelf.v's form
    [ckan_rr]).

    Source: Written here, after C4's NbeKanGlue.v, which reads
    composition at Glue types stage by stage; C3 (CartesianCircle)
    has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeElPrem.
From Loquat.CartesianUniverses Require Import NbeModelInstance NbeKanIcomPrem NbeComEl NbeSubstWk
  NbeShiftLaws NbeSemDsubst NbeSimClo NbeKanSelf.
From Loquat.CartesianUniverses Require ContextLaws.
Import ListNotations.

(** * At a code stage *)

Section KanEl.

Variables (l : nat) (c : tm) (A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := com (TEl c) r r' a t b.
Let R := com A' r1 r1' a' t' b'.
Let D1 := dscons (dsubst delta r') delta.

(** At a stage where the code line reads a code, the Kan predicate at the
    abstraction relates the composition there to the right side's, at the
    decoding. *)
Lemma el_code_cper sigma A1 delta1 :
  ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
    (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1)
    (cenv_shift sigma rho') dvar ->
  cper (TEl c) (cenv_shift sigma rho) (dcomp sigma D1)
    (ceval (com (ty_abs [] 2 (ty_dsubst delta1 A1)) (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
       (csubst (dcomp sigma delta) a) (papp (var 1) (dvar 0)) (var 0))
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) dvar)
    (comp_shift sigma (ceval R rho' delta)).
Proof.
  intros Hc K.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof (ckan_prem_el_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS Hc)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & _); clear E1 E2 E3 E4 E5 E6 E7 K.
  assert (GX : cereg (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1))
    by exact (el_GEcl c _ _ t b A1 delta1 Gs).
  apply (cper_csim_r _ _ _ _ _ _ _ GX (creg_eval _ _ _ GX) (creg_eval _ _ _ Gs') (csim_refl _)
    (csim_com_dsubst A' r1 r1' a' t' b' (cenv_shift sigma rho') (dcomp sigma delta))) in C1.
  apply (cper_r_eq _ _ _ _ _ _ GX (creg_shift _ _ (creg_eval _ _ _ G'))
    (comp_eq_sym _ _ (comp_eq_shift_eval sigma R rho' delta G'))) in C1.
  apply (cper_eenv _ _ _ _ _ _ _ GX (cereg_shift _ _ GX) (ceenv_sym _ _ (ceenv_shift_dvar _ GX))
    (seq_sym _ _ (seq_dvar_cons _ _))) in C1.
  apply (el_abs_cper_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS Hc) in C1.
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gs) Gs (ceenv_shift_dvar _ Gs) _ (comp_eq_refl _) (comp_eq_refl _)
    (creg_eval _ _ _ GX) (creg_shift _ _ (creg_eval _ _ _ G')) C1).
  intros [| i]; unfold D1, dcomp, dscons; cbn; rewrite dsubst_id; [apply dsubst_dcomp | reflexivity].
Qed.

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
  assert (GX : cereg (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1))
    by exact (el_GEcl c _ _ t b A1 delta1 Gs).
  pose proof (el_code_cper sigma A1 delta1 Hc K) as C.
  eexists; split; [| left; exact (rcof_com_el_code c r r' a t b rho delta sigma G A1 delta1 Hr Ha Hc)].
  refine (cper_l_eq _ _ _ _ _ _ Gs _ _ C).
  - apply creg_eval; intros [| k]; [apply creg_shift, creg_eval, G | exact (GX (S k))].
  - apply comp_eq_eval; [| apply seq_refl].
    apply ceenv_ccons; [apply comp_eq_sym, comp_eq_shift_eval, G | apply ceenv_refl].
Qed.

(** At a stage where the code line reads a code, the Kan predicate at
    the abstraction relates the right side's composition there, at the
    decoding, to itself, to its tube at the target on the cofibration,
    and to its base along a trivial direction, each through the
    composition at the abstraction. *)
Lemma el_code_rr sigma A1 delta1 :
  ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
    (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1)
    (cenv_shift sigma rho') dvar ->
  ckan_rr (TEl c) A' (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta)
    r r1 r' r1' a a' t' b'.
Proof.
  intros Hc K.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof (ckan_prem_el_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS Hc)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & C2 & C3); clear E1 E2 E3 E4 E5 E6 E7 K.
  set (d := dcomp sigma delta) in *.
  assert (GX : cereg (el_env c t b (cenv_shift sigma rho) d A1 delta1))
    by exact (el_GEcl c _ _ t b A1 delta1 Gs).
  rewrite !dsubst_id in C1, C2, C3.
  (* the abstraction's relation at the target is the decoding's *)
  assert (T : forall u v, cper (ty_abs [] 2 (ty_dsubst delta1 A1)) (el_env c t b (cenv_shift sigma rho) d A1 delta1)
    (dscons (dsubst d r') dvar) u v -> cper (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r') d) u v).
  { intros u v H.
    apply (cper_eenv _ _ _ _ _ _ _ GX (cereg_shift _ _ GX) (ceenv_sym _ _ (ceenv_shift_dvar _ GX))
      (seq_sym _ _ (seq_dvar_cons _ _))) in H.
    apply (el_abs_cper_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS Hc) in H.
    exact (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ Gs) Gs (ceenv_shift_dvar _ Gs) (dscons_seq _ _ _ (dcomp_id_l _)) H). }
  apply (cper_csim_r _ _ _ _ _ _ _ GX (creg_eval _ _ _ GX) (creg_eval _ _ _ Gs') (csim_refl _)
    (csim_com_dsubst A' r1 r1' a' t' b' (cenv_shift sigma rho') d)) in C1.
  apply T in C1.
  unfold ckan_rr; split; [exact (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs C1) C1) | split].
  - intros Ha.
    assert (Ha' : sat dvar (csubst d a))
      by (apply (Semantics.sat_ext _ _ _ (dcomp_id_l dvar)), (proj2 (el_sat d dvar a)),
            (Semantics.sat_ext _ _ _ (seq_sym _ _ (dcomp_id_l d))), Ha).
    pose proof (C2 Ha') as H2.
    assert (Q : csim (ceval (tm_dsubst (dup d) t') (cenv_shift sigma rho') (dscons (dsubst d r') dvar))
                   (ceval t' (cenv_shift sigma rho') (dscons (dsubst d r') d))).
    { apply csim_eval; intros m; exists (fun n => n), (dup d); rewrite ContextLaws.tm_ren_id.
      split; [reflexivity | split; [apply seq_sim_cons, dcomp_id_l | apply env_sim_refl]]. }
    apply (cper_csim_r _ _ _ _ _ _ _ GX (creg_eval _ _ _ GX) (creg_eval _ _ _ Gs') (csim_refl _) Q) in H2.
    exact (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs C1) (T _ _ H2)).
  - intros Hr.
    assert (Hr' : dsubst d r = dsubst dvar (dsubst d r')) by (rewrite dsubst_id; exact Hr).
    pose proof (C3 Hr') as H3; rewrite dsubst_id in H3.
    apply (cper_csim_r _ _ _ _ _ _ _ GX (creg_eval _ _ _ GX) (creg_eval _ _ _ Gs') (csim_refl _)
      (csim_dsubst d b' (cenv_shift sigma rho'))) in H3.
    exact (cper_trans _ _ _ _ _ _ Gs (cper_sym _ _ _ _ _ Gs C1) (T _ _ H3)).
Qed.

End KanEl.
