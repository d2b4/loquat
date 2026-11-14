(** The semantic rule of the empty type's eliminator in C5's
    completeness model: related motives and scrutinees give related
    [emptyrec]s, at the motive's instance at the left scrutinee
    (Typing.v's [E_emptyrec], and so [T_emptyrec]; NbeSemJudg.v states
    the judgments). The empty type has no canonical forms: its
    elements read, at every stage, a common normal form, and there an
    evaluated [emptyrec] reads the neutral [emptyrec] of the motive's
    readback and that form, reflected at the motive's instance at the
    scrutinee. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeNeIfStuck.v, NbeSemIfStage.v
    and NbeSemIf.v for [if] at a neutral scrutinee, with no branches.
    C4 has no empty type.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianTarget Require Import NbeSemIfStage NbeKanEmpty NbeSemNat SubstLaws.
Import ListNotations.

(** * [emptyrec] at a scrutinee reading a normal form *)

Lemma vemptyrec_ne n C rho delta x e TC : x dvar = RNf e ->
  readback_ty n C (econs vvar0 (renv S rho)) delta = Some TC ->
  vemptyrec (S n) C rho delta x = reflect n C (econs x rho) delta (emptyrec TC e).
Proof. intros E E1; simpl; rewrite E, E1; reflexivity. Qed.

Lemma eval_emptyrec n C u rho delta sigma :
  eval (S n) (emptyrec C u) rho delta sigma =
  vemptyrec n C (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n u rho delta)).
Proof. reflexivity. Qed.

(** From a fuel at which the scrutinee reads the normal form [e] at the
    stage and the motive reads back, [emptyrec] reads the neutral
    [emptyrec] reflected at the motive under the scrutinee. *)
Lemma ceval_emptyrec_ne C u rho delta sigma e TC : cereg rho ->
  (exists m0, forall m, m0 <= m -> ceval u rho delta m (dcomp dvar sigma) = RNf e) ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  exists m0, forall n, m0 <= n ->
    ceval (emptyrec C u) rho delta (S (S n)) sigma
    = reflect n C (econs (vshift sigma (eval (S n) u (cat rho (S (S n))) delta))
                    (venv sigma (cat rho (S (S n))))) (dcomp sigma delta) (emptyrec TC e).
Proof.
  intros G (m0 & Hb) (k0 & E0).
  pose proof (cereg_mono _ G) as Mr.
  exists (Nat.max m0 k0); intros n Hn.
  unfold ceval; rewrite eval_emptyrec; apply vemptyrec_ne.
  - pose proof (eval_le (S n) (S n) u (cat rho (S n)) (cat rho (S (S n))) delta
      (dcomp dvar sigma) ltac:(lia) (cat_le rho (S n) (S (S n)) G ltac:(lia))) as L.
    unfold ceval in Hb; rewrite Hb in L by lia; exact L.
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j] s; [apply rle_refl |]; apply rle_ren, Mr; lia.
Qed.

(** So at that stage [emptyrec] reads, up to the fuel, the neutral
    [emptyrec] reflected at the motive under the scrutinee shifted to
    the stage. *)
Lemma rcof_emptyrec_ne C u rho delta sigma e TC : cereg rho ->
  (exists m0, forall m, m0 <= m -> ceval u rho delta m (dcomp dvar sigma) = RNf e) ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  rcof (fun m => ceval (emptyrec C u) rho delta m sigma)
    (fun m => reflect m C (cat (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)) m)
       (dcomp sigma delta) (emptyrec TC e)).
Proof.
  intros G Hb H0.
  destruct (ceval_emptyrec_ne _ _ _ _ _ _ _ G Hb H0) as (m0 & E).
  pose proof (cereg_mono _ G) as Mr.
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [| apply rle_refl]; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    apply Mr; lia.
Qed.

(** And that closure is equal to [(A, ρ', δ')] at the level [l]. *)
Lemma cneu_emptyrec l A rho' delta' C u rho delta sigma e TC : cereg rho ->
  (exists m0, forall m, m0 <= m -> ceval u rho delta m (dcomp dvar sigma) = RNf e) ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  cteq l A rho' delta' C (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho))
    (dcomp sigma delta) ->
  cneu l (uels l) A rho' delta' (ceval (emptyrec C u) rho delta) sigma (emptyrec TC e).
Proof.
  intros G Hb H0 (R1 & T).
  exists C, (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)), (dcomp sigma delta), R1.
  split; [apply cereg_ccons; [apply creg_shift, creg_eval, G | apply cereg_shift, G] |].
  exact (Logic.conj T (rcof_emptyrec_ne _ _ _ _ _ _ _ G Hb H0)).
Qed.

(** A constant normal form is an element of the empty type. *)
Lemma cper_empty_rnf t rho delta : cereg rho -> cper TEmpty rho delta (fun _ _ => RNf t) (fun _ _ => RNf t).
Proof.
  intros G; apply (cper_empty_iff _ _ _ _ G).
  assert (R : creg (fun _ _ => RNf t))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf t)]).
  assert (B : forall (m : nat) (sigma : stage), rnfs (RNf t)) by (intros m sigma; right; exists t; reflexivity).
  split; [exact R | split; [exact R | split; [exact B | split; [exact B |]]]].
  intros sigma; exists t; split; exists 0; reflexivity.
Qed.

(** * The rule at one stage *)

Section Emptyrec.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (u u' : tm) (lC : nat).
Hypotheses (HC : csem_ty_lvl phi (TEmpty :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (TEmpty :: Gamma) lC C C)
  (Hu : csem_tm_eq phi Gamma u u' TEmpty).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : csat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation A := (ty_subst (scons (tm_subst tau u) tau) C).
Local Notation b := (ceval (tm_subst tau u) rho delta).
Local Notation b' := (ceval (tm_subst tau' u') rho' delta).
Local Notation c := (ceval (emptyrec (ty_subst (up tau) C) (tm_subst tau u)) rho delta).
Local Notation c' := (ceval (emptyrec (ty_subst (up tau') C') (tm_subst tau' u')) rho' delta).

Lemma emptyrec_scrut : cper TEmpty rho delta b b'.
Proof. exact (proj2 Hu delta tau rho tau' rho' Hs G G' E). Qed.

(** The premises at the stage [σ]. *)
Lemma emptyrec_at sigma :
  csat (dcomp sigma delta) phi /\ cereg (cenv_shift sigma rho) /\
  cereg (cenv_shift sigma rho') /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho') /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau (cenv_shift sigma rho).
Proof.
  pose proof (csat_comp _ sigma _ Hs) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1. pose proof (cereg_shift sigma _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ sigma (proj1 (proj1 Hu)) Hs G G' E) as E1.
  split; [exact Hs1 | split; [exact G1 | split; [exact G1' | split; [exact E1 |]]]].
  exact (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs1) G1 G1' E1).
Qed.

(** The scrutinee at the stage [σ], related to itself, and the closure
    of the motive at it. *)
Lemma emptyrec_scrut_at sigma :
  cper TEmpty (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma b)
    (ceval (tm_subst tau u) (cenv_shift sigma rho) (dcomp sigma delta)) /\
  cteq lC A (cenv_shift sigma rho) (dcomp sigma delta) A (cenv_shift sigma rho) (dcomp sigma delta).
Proof.
  destruct (emptyrec_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  pose proof (cper_refl _ _ _ _ _ G emptyrec_scrut) as Hbb.
  pose proof (cper_shift _ _ _ _ _ sigma G Hbb) as H.
  pose proof (comp_eq_shift_eval sigma (tm_subst tau u) rho delta G) as Eb.
  split; [exact (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) Eb H) |].
  apply (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l).
  exact (cper_shift_eval _ _ _ _ _ _ _ _ _ sigma G G G Hbb).
Qed.

(** Where both scrutinees read the normal form [e] at the stage [σ],
    both [emptyrec]s read the neutral [emptyrec] of the motive's common
    readback and [e]. *)
Lemma emptyrec_stage_ne sigma e : cnf b sigma e -> cnf b' sigma e ->
  exists e', nterm e' /\
    cneu lC (uels lC) A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e' /\
    cneu lC (uels lC) A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e'.
Proof.
  intros Hc Hc'.
  destruct (emptyrec_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (emptyrec_scrut_at sigma) as (Hx & _).
  destruct (proj1 (cper_empty_iff _ _ _ _ G) emptyrec_scrut) as (Rb & Rb' & Bb & Bb' & _).
  destruct (csem_kripke _ _ _ _ _ _ _ S sigma (proj1 (proj1 Hu)) Hs G G' E) as (_ & G2 & G2' & E2).
  pose proof (cper_empty_rnf (var 0) (cenv_ren S (cenv_shift sigma rho)) (dcomp sigma delta) G2) as Hv0.
  destruct (cper_reg _ _ _ _ _ Hv0) as (Rv0 & _).
  destruct (cteq_crbty _ _ _ _ _ _ _ (cereg_ccons _ _ Rv0 G2) (cereg_ccons _ _ Rv0 G2')
              (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G2 G2' E2 Hv0)) as (TC & HT & HT').
  assert (Gb : cereg (ccons (comp_shift sigma b) (cenv_shift sigma rho)))
    by (apply cereg_ccons; [apply creg_shift, creg_eval, G | exact G1]).
  assert (Gb' : cereg (ccons (comp_shift sigma b') (cenv_shift sigma rho')))
    by (apply cereg_ccons; [apply creg_shift, creg_eval, G' | exact G1']).
  pose proof (cteq_sym _ _ _ _ _ _ _ Gb G1 (cmot _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs1 G1 G1 E1l Hx)) as Te.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 Gb Gb' Te
                (cmot_up _ _ _ _ _ _ HC _ _ _ _ _ _ _ Hs1 G1 G1' E1 (cper_shift _ _ _ _ _ sigma G emptyrec_scrut)))
    as Te'.
  exists (emptyrec TC e); split; [split; [intros [H | [H | [H | [H | (? & H)]]]]; discriminate
                                         | intros [H | (? & H)]; discriminate] |].
  split.
  - exact (cneu_emptyrec _ _ _ _ _ _ _ _ _ _ _ G (cnf_rnf _ _ _ Rb Bb Hc) HT Te).
  - exact (cneu_emptyrec _ _ _ _ _ _ _ _ _ _ _ G' (cnf_rnf _ _ _ Rb' Bb' Hc') HT' Te').
Qed.

End Emptyrec.

(** * The rule *)

(** Congruence: related motives and scrutinees give related
    [emptyrec]s, at the motive's instance at the left scrutinee. *)
Theorem csem_emptyrec phi Gamma C C' u u' :
  csem_ty_eq phi (TEmpty :: Gamma) C C' -> csem_tm_eq phi Gamma u u' TEmpty ->
  csem_tm_eq phi Gamma (emptyrec C u) (emptyrec C' u') (ty_subst1 u C).
Proof.
  intros HC Hu.
  destruct (proj2 HC) as (l1 & H1); destruct (proj2 (csem_ty_wf_l _ _ _ _ HC)) as (l2 & H2).
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_l _ _) H1) as HCm.
  pose proof (csem_ty_lvl_cumu _ _ _ (Nat.max l1 l2) _ _ (Nat.le_max_r _ _) H2) as HCl.
  pose proof (csem_tm_trans _ _ _ _ _ _ Hu (csem_tm_sym _ _ _ _ _ Hu)) as Huu.
  split.
  - split; [exact (proj1 (proj1 Hu)) |]; exists (Nat.max l1 l2);
      intros delta tau rho tau' rho' Hs G G' E.
    rewrite !ty_subst_subst1, !ty_subst1_up.
    exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs G G' E
             (emptyrec_scrut _ _ _ _ Huu _ _ _ _ _ Hs G G' E)).
  - intros delta tau rho tau' rho' Hs G G' E.
    rewrite ty_subst_subst1, ty_subst1_up; cbn [tm_subst].
    pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hu)) Hs) G G' E) as El.
    apply (cper_reflect (Nat.max l1 l2)); [exact G | | apply creg_eval, G | apply creg_eval, G' |].
    { exact (cmot_scons _ _ _ _ _ _ HCl _ _ _ _ _ _ _ Hs G G El
               (emptyrec_scrut _ _ _ _ Huu _ _ _ _ _ Hs G G El)). }
    intros sigma; left.
    destruct (proj1 (cper_empty_iff _ _ _ _ G) (emptyrec_scrut _ _ _ _ Hu _ _ _ _ _ Hs G G' E))
      as (_ & _ & _ & _ & Hsame).
    destruct (Hsame sigma) as (t & Hc & Hc').
    exact (emptyrec_stage_ne _ _ _ _ _ _ _ HCm HCl Hu _ _ _ _ _ Hs G G' E sigma t Hc Hc').
Qed.

Corollary csem_emptyrec_ty phi Gamma C u :
  csem_wf_ty phi (TEmpty :: Gamma) C -> csem_has_ty phi Gamma u TEmpty ->
  csem_has_ty phi Gamma (emptyrec C u) (ty_subst1 u C).
Proof. apply csem_emptyrec. Qed.

(** * Examples *)

(** Under a hypothesis of the empty type, [emptyrec] at the constant
    family [bool] has the type [bool]. *)
Example csem_emptyrec_bool :
  csem_has_ty [] [TEmpty] (emptyrec TBool (var 0)) (ty_subst1 (var 0) TBool).
Proof.
  assert (HG : csem_ctx [] [TEmpty]) by (apply csem_ctx_cons; [apply csem_ctx_nil | apply csem_empty, csem_ctx_nil]).
  apply csem_emptyrec_ty; [apply csem_bool, csem_ctx_cons; [exact HG | apply csem_empty, HG] |].
  apply csem_var; [exact HG | exact (in_here [] TEmpty)].
Qed.
