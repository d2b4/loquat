(** The semantic rules of paths in C3's completeness model that need
    no path abstraction: formation of path types and its congruence,
    congruence of application at a dimension, and the endpoint
    equations (NbeSemJudg.v states the judgments).

    Source: Written here, following C2's NbeSemPath.v (CartesianGlue),
    unchanged, and through it C1c's NbeSemPath.v (CartesianPiSigma),
    unchanged but for its imports and the projections of [fuel_mono],
    one deeper since C2's has the law of [unglue] as its second
    conjunct.
    C1c's file follows Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, end of §4.4 (p. 47, read in the
    thesis's PDF), where semantic typing justifies the typing and
    equality rules. Departures:
    - A path type's line is a judgment under a dimension binder, so
      related substitutions are lifted over it ([dlift]) at every
      stage that extends a shifted one ([csub_per_dlift]); the
      relations at a type substituted in its dimensions are those at
      the type under the composed stage ([cper_ty_dsubst]).
    - Evaluation takes a fuel, so an application at a dimension and the
      evaluated path applied there are related through the cofinal
      order ([ccof_eval_papp]).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, CartesianInterval.Entailment,
    CartesianCircle.NbeSemJudg, CartesianCircle.NbeSemForm,
    CartesianCircle.NbeSemPi,
    CartesianCircle.SubstLaws, CartesianCircle.ContextLaws,
    CartesianCircle.EvalStage, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianInterval Require Import Entailment InstanceLaws.
From Loquat.CartesianCircle Require Export NbeSemJudg.
From Loquat.CartesianCircle Require Import SubstLaws ContextLaws EvalStage NbeSemForm NbeSemPi.
Import ListNotations.

(** * The relations at a type substituted in its dimensions *)

Lemma cclo_sim_dsubst_r A tau rho delta :
  cclo_sim (ty_dsubst tau A) rho delta A rho (dcomp delta tau).
Proof.
  intros m; exists (fun n => n), tau; rewrite ty_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
Qed.

Corollary cper_ty_dsubst A tau rho delta c c' : cereg rho ->
  cper (ty_dsubst tau A) rho delta c c' <-> cper A rho (dcomp delta tau) c c'.
Proof.
  intros G.
  pose proof (fun R R' => proj1 (cper_cteq_sim A) _ _ _ _ _ c c' c c' G G
    (cclo_sim_dsubst_r A tau rho delta) R R' R R' (csim_refl c) (csim_refl c')) as E.
  split; intros H; destruct (cper_reg _ _ _ _ _ H) as (R & R'); apply (E R R'), H.
Qed.

Corollary cteq_ty_dsubst A B tau tau' rho delta rho' delta' : cereg rho -> cereg rho' ->
  cteq (ty_dsubst tau A) rho delta (ty_dsubst tau' B) rho' delta' <->
  cteq A rho (dcomp delta tau) B rho' (dcomp delta' tau').
Proof.
  intros G G'; exact (proj2 (cper_cteq_sim A) _ _ _ _ _ _ _ _ _ _ _ G G G' G'
    (cclo_sim_dsubst_r A tau rho delta) (cclo_sim_dsubst_r B tau' rho' delta')).
Qed.

(** The same, at a stage [E'] equal to [E] after [τ]. *)
Corollary cper_ty_dsubst_seq A tau rho E E' c c' : cereg rho -> seq (dcomp E tau) E' ->
  cper (ty_dsubst tau A) rho E c c' <-> cper A rho E' c c'.
Proof.
  intros G Q; rewrite (cper_ty_dsubst _ _ _ _ _ _ G).
  exact (cper_ext_iff _ _ _ _ _ _ _ G G (ceenv_refl _) Q).
Qed.

Corollary cteq_ty_dsubst_seq A A' tau rho rho' E E' : cereg rho -> cereg rho' ->
  seq (dcomp E tau) E' ->
  cteq (ty_dsubst tau A) rho E (ty_dsubst tau A') rho' E <-> cteq A rho E' A' rho' E'.
Proof.
  intros G G' Q; rewrite (cteq_ty_dsubst _ _ _ _ _ _ _ _ G G').
  exact (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ G G G' G' (ceenv_refl _) Q (ceenv_refl _) Q).
Qed.

(** * Related substitutions along a substitution of dimensions *)

(** Related substitutions stay related under equal environments and
    stages. *)
Lemma csub_per_ext Gamma delta delta2 tau rho rho2 tau' rho' rho2' :
  cereg rho -> cereg rho2 -> cereg rho' -> cereg rho2' -> ceenv rho rho2 -> ceenv rho' rho2' ->
  seq delta delta2 -> csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta2 tau rho2 tau' rho2'.
Proof.
  intros G G2 G' G2' E E' Q; revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' H;
    [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  exact (cper_ext _ _ _ _ _ _ _ _ _ G G2 E Q (comp_eq_eval _ _ _ _ _ E Q) (comp_eq_eval _ _ _ _ _ E' Q)
    (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') H2).
Qed.

(** Related substitutions at a stage [E] are related at the context
    substituted by [ζ], substituted by [ζ] themselves, at any stage
    that reads [E] after [ζ]. *)
Lemma csub_per_dsubst Gamma E delta zeta tau rho tau' rho' : cereg rho -> cereg rho' ->
  seq E (dcomp delta zeta) -> csub_per Gamma E tau rho tau' rho' ->
  csub_per (map (ty_dsubst zeta) Gamma) delta (fun n => tm_dsubst zeta (tau n)) rho
    (fun n => tm_dsubst zeta (tau' n)) rho'.
Proof.
  intros G G' Q; revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  change (stl (fun n => tm_dsubst zeta (tau n))) with (fun n => tm_dsubst zeta (stl tau n)).
  rewrite <- ty_dsubst_subst; apply cper_ty_dsubst; [exact G |].
  refine (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') _ _ _).
  - intros m; apply eval_dsubst_sim.
  - intros m; apply eval_dsubst_sim.
  - exact (cper_ext _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) Q (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Q)
      (comp_eq_eval _ _ _ _ _ (ceenv_refl _) Q) (creg_eval _ _ _ G) (creg_eval _ _ _ G') H2).
Qed.

(** Under a dimension binder. *)
Corollary csub_per_dlift Gamma delta tau rho tau' rho' r : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' ->
  csub_per (dshift_ctx Gamma) (dscons r delta) (dlift tau) rho (dlift tau') rho'.
Proof.
  intros G G'; exact (csub_per_dsubst _ _ _ _ _ _ _ _ G G' (seq_sym _ _ (dshift_seq r delta))).
Qed.

(** A computation related at a line at the stage that reads a
    direction is related at the line's instance there. *)
Lemma cper_line_dsubst1 r A delta tau rho c c' : cereg rho ->
  cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta) c c' <->
  cper (ty_subst tau (ty_dsubst1 r A)) rho delta c c'.
Proof.
  intros G; rewrite ty_subst_dsubst1; unfold ty_dsubst1; symmetry.
  exact (cper_ty_dsubst_seq _ _ _ _ _ _ _ G (seq_sym _ _ (seq_dsubst1 _ r))).
Qed.

(** A judgment at an instance of a line of types relates at the line,
    at the stage that reads the instance's dimension. *)
Lemma cper_dsubst1_line r phi Gamma A a a' delta tau rho tau' rho' :
  csem_tm_eq phi Gamma a a' (ty_dsubst1 r A) ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst (dlift tau) A) rho (dscons (dsubst delta r) delta)
    (ceval (tm_subst tau a) rho delta) (ceval (tm_subst tau' a') rho' delta).
Proof.
  intros Ha Hs G G' E.
  exact (proj2 (cper_line_dsubst1 r A delta tau rho _ _ G) (proj2 Ha _ _ _ _ _ Hs G G' E)).
Qed.

(** * Formation *)

Theorem csem_ty_path phi Gamma A A' a0 a0' a1 a1' :
  csem_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  csem_tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) ->
  csem_tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  csem_ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros (_ & HA) Ha0 Ha1; split; [exact (proj1 (proj1 Ha0)) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  split; [| split; [| split; [| split]]].
  - intros sigma r.
    apply HA; [apply Instances.sat_shift, Instances.sat_comp, Hs
              | apply cereg_shift, G | apply cereg_shift, G' |].
    apply csub_per_dlift; [apply cereg_shift, G | apply cereg_shift, G' |].
    apply csub_per_shift; assumption.
  - apply HA; [apply Instances.sat_shift, Hs | exact G | exact G' | apply csub_per_dlift; assumption].
  - apply HA; [apply Instances.sat_shift, Hs | exact G | exact G' | apply csub_per_dlift; assumption].
  - exact (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Ha0 Hs G G' E).
  - exact (cper_dsubst1_line _ _ _ _ _ _ _ _ _ _ _ Ha1 Hs G G' E).
Qed.

Corollary csem_wf_path phi Gamma A a0 a1 :
  csem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  csem_has_ty phi Gamma a0 (ty_dsubst1 d0 A) ->
  csem_has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  csem_wf_ty phi Gamma (TPath A a0 a1).
Proof. apply csem_ty_path. Qed.

(** * Application at a dimension *)

(** The instance of a line of types at a dimension, from the path type. *)
Lemma cteq_path_line A a0 a1 A' a0' a1' rho delta rho' delta' s : cereg rho -> cereg rho' ->
  cteq (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  cteq A rho (dscons s delta) A' rho' (dscons s delta').
Proof.
  intros G G' (H & _); specialize (H dvar s).
  refine (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (cereg_shift _ _ G') G'
    (ceenv_shift_id _ G) _ (ceenv_shift_id _ G') _ H);
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n) | reflexivity | apply (dcomp_id_l delta' n)].
Qed.

Lemma ccof_eval_papp t r rho delta : cereg rho ->
  ccof (ceval (papp t r) rho delta) (cpapp (ceval t rho delta) (dsubst delta r)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply (proj1 (proj2 (proj2 (proj2 (fuel_mono k (S k) (Nat.le_succ_diag_r k)))))).
    apply eval_le; [lia | apply env_le_refl].
  - exists (S m); intros sigma.
    apply (proj1 (proj2 (proj2 (proj2 (fuel_mono m m (le_n m)))))).
    apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** The instance of a valid line of types at a dimension is valid. *)
Lemma csem_wf_dsubst1 phi Gamma A a0 a1 r :
  csem_wf_ty phi Gamma (TPath A a0 a1) -> csem_wf_ty phi Gamma (ty_dsubst1 r A).
Proof.
  intros HP; split; [exact (proj1 HP) |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (proj2 HP _ _ _ _ _ Hs G G' E) as P; cbn [ty_subst] in P.
  rewrite !ty_subst_dsubst1; unfold ty_dsubst1; apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ G G')).
  refine (cteq_ext _ _ _ _ _ _ _ _ _ _ G G G' G' (ceenv_refl _) _ (ceenv_refl _) _
    (cteq_path_line _ _ _ _ _ _ _ _ _ _ (dsubst delta r) G G' P));
    intros [|n]; reflexivity.
Qed.

Theorem csem_papp phi Gamma A a0 a1 t t' r r' :
  csem_tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
  csem_tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A).
Proof.
  intros (HP & Ht) Hr; split; [exact (csem_wf_dsubst1 _ _ _ _ _ r HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Ht _ _ _ _ _ Hs G G' E) as (Rc & Rc' & L & _).
  specialize (L dvar (dsubst delta r)).
  rewrite ty_subst_dsubst1; unfold ty_dsubst1; apply (proj2 (cper_ty_dsubst _ _ _ _ _ _ G)).
  assert (L1 : cper (ty_subst (dlift tau) A) rho (dcomp delta (dscons r dvar))
    (cpapp (ceval (tm_subst tau t) rho delta) (dsubst delta r))
    (cpapp (ceval (tm_subst tau' t') rho' delta) (dsubst delta r'))).
  { rewrite <- (sat_entails_eq _ _ _ _ Hs Hr).
    refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) _
      (comp_eq_papp _ _ _ (comp_eq_shift_id _ Rc)) (comp_eq_papp _ _ _ (comp_eq_shift_id _ Rc'))
      (creg_papp _ _ Rc) (creg_papp _ _ Rc') L).
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n)]. }
  cbn [tm_subst].
  exact (cper_cle _ _ _ _ _ _ _ _ G G (cenv_cof_refl _)
    (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G)) (ccof_sym _ _ (ccof_eval_papp _ _ _ _ G'))
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') L1).
Qed.

(** * The endpoints *)

Theorem csem_papp_end b phi Gamma A a0 a1 t :
  csem_has_ty phi Gamma t (TPath A a0 a1) ->
  csem_tm_eq phi Gamma (papp t (dend b)) (tend b a0 a1) (ty_dsubst1 (dend b) A).
Proof.
  intros (HP & Ht); split; [exact (csem_wf_dsubst1 _ _ _ _ _ _ HP) |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (Ht _ _ _ _ _ Hs G G (csub_per_refl_l _ _ _ _ _ _ (proj1 HP _ Hs) G G' E)) as Pt.
  pose proof (proj2 HP _ _ _ _ _ Hs G G' E) as PT; cbn [ty_subst] in Pt, PT.
  destruct (cteq_end b _ _ _ _ _ _ _ _ _ _ PT) as (T & Ea).
  pose proof (cper_trans _ _ _ _ _ _ _ _ _ T (cper_end b _ _ _ _ _ _ _ Pt) Ea) as P.
  destruct (cper_reg _ _ _ _ _ P) as (R & R').
  rewrite ty_subst_dsubst1; unfold ty_dsubst1; apply (proj2 (cper_ty_dsubst _ _ _ _ _ _ G)).
  assert (P1 : cper (ty_subst (dlift tau) A) rho (dcomp delta (dscons (dend b) dvar))
    (cpapp (ceval (tm_subst tau t) rho delta) (dend b)) (ceval (tm_subst tau' (tend b a0 a1)) rho' delta)).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) _ (comp_eq_refl _) _ R _ P);
      [intros [|n]; [destruct b |]; reflexivity | destruct b; apply comp_eq_refl | destruct b; exact R']. }
  change (tm_subst tau (papp t (dend b))) with (papp (tm_subst tau t) (dend b)).
  destruct b; (refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) _ P1); apply ccof_sym;
    first [exact (ccof_eval_papp _ d0 _ _ G) | exact (ccof_eval_papp _ d1 _ _ G)]).
Qed.

(** * Examples *)

(** The type of paths from [true] to itself is a type. *)
Example csem_wf_path_true : csem_wf_ty nil nil (TPath TBool ttrue ttrue).
Proof.
  apply csem_wf_path; [apply csem_bool | apply csem_true | apply csem_true]; apply csem_ctx_nil.
Qed.
