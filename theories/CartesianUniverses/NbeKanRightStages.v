(** The right side's composition at a stage where the left code line
    reads a neutral code, in C4's completeness model (C4's Norm, part
    (n3d8h1c2b3), docs/plans/c4-norm.md). Under the premises of the Kan
    predicate at [TEl c] against a right side [A'], where the left code
    line reads a neutral code at a stage, [A'] is there Glue types whose
    cofibrations hold over a decoding ([gsh], read off NbeNeLayers.v's
    layers, [gsh_nlay]), a shape that later stages keep ([gsh_later]).
    Composition at such a type reads its base along a trivial direction
    and its tube at the target on the cofibration, as at a decoding
    ([rcof_com_gsh_base], [rcof_com_gsh_tube]); off both, the two
    compositions read, up to the fuel, the reflections of one neutral
    composition at closures equal to the left side's target, by
    NbeKanRightRead.v's [right_read0] with the premises shifted to the
    stage ([rcof_com_el_ne_read]).

    Source: Written here, after C4's NbeComElNeAgree.v, which read two
    decodings of neutral codes so until this part; C3 has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanRightRead, CartesianUniverses.NbeKanElLeft,
    CartesianUniverses.NbeKanGlue,
    CartesianUniverses.NbeComEl, CartesianUniverses.NbeElPrem,
    CartesianUniverses.NbeKanSelf, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeKanBool, CartesianInterval.Decision,
    CartesianInterval.StageDecisions, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision StageDecisions Stages.
From Loquat.CartesianUniverses Require Export NbeKanRightRead.
From Loquat.CartesianUniverses Require Import NbeKanElLeft NbeKanGlue NbeComEl NbeElPrem NbeKanSelf NbeKanIcomPrem
  NbeSemDsubst NbeCtx NbeShiftCodes NbeShiftLaws NbeExtReadings NbeRegular NbeKanBool.
Import ListNotations.

(** * Readings at a later stage *)

(** An evaluation shifted to [ν], read at [s], reads as the evaluation
    read at [s ∘ ν]. *)
Lemma rcof_later u E0 d nu s : cereg E0 ->
  rcof (fun m => ceval u (cenv_shift nu E0) (dcomp nu d) m s) (fun m => ceval u E0 d m (dcomp s nu)).
Proof.
  intros G0; apply rcof_req; intros m.
  exact (req_sym _ _ (comp_eq_shift_eval nu u E0 d G0 m s)).
Qed.

(** An evaluation reads alike at pointwise equal stages. *)
Lemma rcof_seq u E0 d s1 s2 : cereg E0 -> seq s1 s2 ->
  rcof (fun m => ceval u E0 d m s1) (fun m => ceval u E0 d m s2).
Proof.
  intros G0 S; pose proof (creg_eval u E0 d G0) as (_ & Rt).
  apply rcof_req; intros m; exact (rrel_req _ _ (Rt m _ _ S)).
Qed.

(** * Glue types whose cofibrations hold over a decoding *)

(** [gsh A d]: the line [A] is, at the stage [d], Glue types whose
    cofibrations hold at every point of the line, over a decoding. *)
Inductive gsh : ty -> stage -> Prop :=
| gsh_el t d : gsh (TEl t) d
| gsh_glue a T f B d : decide [] (csubst d (call a)) = true -> gsh T d -> gsh (TGlue a T f B) d.

Lemma gsh_later A d s : gsh A d -> gsh A (dcomp s d).
Proof.
  induction 1 as [t d | a T f B d Ha HT IH]; [apply gsh_el |].
  apply gsh_glue; [exact (decide_dcomp _ _ _ Ha) | exact IH].
Qed.

Lemma gsh_seq A d d' : gsh A d -> seq d d' -> gsh A d'.
Proof.
  induction 1 as [t d | a T f B d Ha HT IH]; intros S; [apply gsh_el |].
  apply gsh_glue; [rewrite <- (decide_seq _ _ _ S); exact Ha | exact (IH S)].
Qed.

(** A line with layers at its generic point has the shape at its
    direction's stage. *)
Lemma gsh_nlay u n A E d : nlay u n A E (dscons (dvar 0) (dcomp dshift d)) -> gsh A d.
Proof.
  intros H; remember (dscons (dvar 0) (dcomp dshift d)) as d0 eqn:E0; revert d E0.
  induction H as [n t E1 d1 e He Hu | n a T f B E1 d1 Ha HT IH | n t E1 d1 Hs Hc IH]; intros d0 E0; subst.
  - apply gsh_el.
  - apply gsh_glue; [rewrite decide_call_generic; exact Ha | exact (IH _ eq_refl)].
  - apply gsh_el.
Qed.

(** ** Along a trivial direction and on the cofibration *)

Lemma rcof_com_gsh_base A r r' a t b rho delta sigma : cereg rho -> gsh A (dcomp sigma delta) ->
  dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = true ->
  rcof (fun m => ceval (com A r r' a t b) rho delta m sigma) (fun m => comp_shift sigma (ceval b rho delta) m dvar).
Proof.
  intros G H; remember (dcomp sigma delta) as d eqn:Ed; revert Ed.
  induction H as [c d | a0 T f B d Ha HT IH]; intros Ed Hr; subst d.
  - exact (rcof_com_el_base c r r' a t b rho delta sigma G Hr).
  - refine (rcof_trans _ _ _ (rcof_com_glue a0 T f B r r' a t b rho delta sigma G) _).
    rewrite Ha.
    exact (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id _ sigma (creg_eval _ _ _ G))) (IH eq_refl Hr)).
Qed.

Lemma rcof_com_gsh_tube A r r' a t b rho delta sigma : cereg rho -> gsh A (dcomp sigma delta) ->
  dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  rcof (fun m => ceval (com A r r' a t b) rho delta m sigma)
    (fun m => ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) m
       (dscons (dsubst (dcomp sigma delta) r') dvar)).
Proof.
  intros G H; remember (dcomp sigma delta) as d eqn:Ed; revert Ed.
  induction H as [c d | a0 T f B d Ha HT IH]; intros Ed Hr Hc; subst d.
  - exact (rcof_com_el_tube c r r' a t b rho delta sigma G Hr Hc).
  - refine (rcof_trans _ _ _ (rcof_com_glue a0 T f B r r' a t b rho delta sigma G) _).
    rewrite Ha.
    exact (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id _ sigma (creg_eval _ _ _ G))) (IH eq_refl Hr Hc)).
Qed.

(** ** Where the left code line reads a neutral code *)

(** The right side has the shape at a stage where the left code line
    reads a neutral code. *)
Lemma gsh_ne l c A' rho rho' delta r r1 r' r1' a a' t t' b b' sigma e : cereg rho -> cereg rho' ->
  ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
  gsh A' (dcomp sigma delta).
Proof.
  intros G G' P He.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  destruct (el_line0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PS) as (R0 & D0).
  destruct (nlay_teq _ _ _ _ _ _ _ _ _ e (cereg_shift _ _ (cereg_shift _ _ G))
    (cereg_shift _ _ (cereg_shift _ _ G')) D0 He) as (n & Hn).
  exact (gsh_nlay _ _ _ _ _ Hn).
Qed.

(** Off the direction and the cofibration, both compositions read the
    reflections of one neutral composition at closures equal to the left
    side's target. *)
Theorem rcof_com_el_ne_read l c A' r r1 r' r1' a a' t t' b b' rho rho' delta sigma e :
  let d := dcomp sigma delta in
  cereg rho -> cereg rho' ->
  ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  dim_eqb (dsubst d r) (dsubst d r') = false -> decide [] (csubst d a) = false ->
  ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup d)) dvar e ->
  exists N, nterm N /\
    (exists C rC dC, cereg rC /\ cteq l (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r') d) C rC dC /\
       rcof (fun m => ceval (com (TEl c) r r' a t b) rho delta m sigma) (fun m => reflect m C (cat rC m) dC N)) /\
    exists C rC dC, cereg rC /\ cteq l (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r') d) C rC dC /\
      rcof (fun m => ceval (com A' r1 r1' a' t' b') rho' delta m sigma) (fun m => reflect m C (cat rC m) dC N).
Proof.
  intros d G G' P Hr Ha He.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  assert (GS : cereg (cenv_shift dvar (cenv_shift sigma rho))) by (apply cereg_shift, Gs).
  assert (ES : ceenv (cenv_shift dvar (cenv_shift sigma rho)) (cenv_shift sigma rho)) by exact (ceenv_shift_dvar _ Gs).
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS; fold d in PS.
  assert (Q : seq (dcomp dvar d) d) by apply dcomp_id_l.
  assert (Hr0 : dim_eqb (dsubst (dcomp dvar d) r) (dsubst (dcomp dvar d) r') = false)
    by (rewrite !(dsubst_seq _ _ _ Q); exact Hr).
  assert (Ha0 : decide [] (csubst (dcomp dvar d) a) = false) by (rewrite (decide_seq _ _ _ Q); exact Ha).
  assert (He0 : ccne (ceval c (cenv_shift dshift (cenv_shift dvar (cenv_shift sigma rho))) (dup (dcomp dvar d))) dvar e).
  { apply (ccne_ext (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup d))); [| exact He].
    apply comp_eq_eval; [exact (ceenv_shift _ _ _ (ceenv_sym _ _ ES)) |].
    exact (dup_seq _ _ (seq_sym _ _ Q)). }
  destruct (right_read0 l c A' (cenv_shift sigma rho) (cenv_shift sigma rho') d r r1 r' r1' a a' t t' b b' e
    Gs Gs' PS Hr0 Ha0 He0) as (N & HN & HL & C & rC & dC & GC & LC & HR).
  assert (S : seq (dscons (dsubst (dcomp dvar d) r') (dcomp dvar d)) (dscons (dsubst d r') d))
    by (rewrite (dsubst_seq _ _ _ Q); exact (dscons_seq _ _ _ Q)).
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst d r') Gs Gs' PS) as LN.
  exists N; split; [exact HN | split].
  - exists (TEl c), (cenv_shift dvar (cenv_shift sigma rho)), (dscons (dsubst (dcomp dvar d) r') (dcomp dvar d)).
    split; [exact GS | split].
    + exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs Gs GS (ceenv_refl _) (seq_refl _) (ceenv_sym _ _ ES)
        (seq_sym _ _ S) (cteq_refl _ _ _ _ _ _ _ Gs Gs' LN)).
    + refine (rcof_trans _ _ _ (rcof_seq _ _ _ _ _ G (seq_sym _ _ (dcomp_id_l sigma))) _).
      exact (rcof_trans _ _ _ (rcof_sym _ _ (rcof_later _ _ _ sigma dvar G)) HL).
  - exists C, rC, dC; split; [exact GC | split].
    + exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GS GC Gs GC ES S (ceenv_refl _) (seq_refl _) LC).
    + refine (rcof_trans _ _ _ (rcof_seq _ _ _ _ _ G' (seq_sym _ _ (dcomp_id_l sigma))) _).
      exact (rcof_trans _ _ _ (rcof_sym _ _ (rcof_later _ _ _ sigma dvar G')) HR).
Qed.
