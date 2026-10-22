(** Path abstractions in C1c's completeness model: an evaluated path
    abstraction applied at a dimension is cofinal with its body
    evaluated at the stage extended by the dimension, so its line is
    its body's; a computation related at its line to a path is related
    to it at the path type; and the η-expansion of a computation has
    its line.

    Source: Written here, following C1c's NbeBeta.v, which relates a λ
    applied to an argument and its body under the extended
    environment. Evaluation takes a fuel, so the equations hold up to
    the cofinal order of NbeCofinal.v; and a path's endpoints are read
    from its line at [0] and [1], so a computation that has a path's
    line has its endpoints ([cper_path_of_line]).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeSemPath, CartesianPiSigma.NbeSemPi,
    CartesianPiSigma.SyntaxLaws, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.EvalStage, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianPiSigma Require Export NbeSemPath.
From Loquat.CartesianPiSigma Require Import SyntaxLaws ContextLaws EvalStage NbeSemPi.

(** * Path abstractions applied at a dimension *)

Lemma ccof_papp_plam t rho delta r : cereg rho ->
  ccof (cpapp (ceval (plam t) rho delta) r) (ceval t rho (dscons r delta)).
Proof.
  intros G.
  assert (R : forall n, erel (cat rho n) (cat rho n)) by (intros n k; exact (proj2 (G k) n)).
  assert (Q : forall sigma,
    seq (dcomp sigma (dscons r delta)) (dscons (dsubst sigma r) (dcomp sigma delta)))
    by (intros sigma [|n]; reflexivity).
  split; intros m; exists (S (S m)); intros sigma.
  - eapply rle_trans;
      [exact (cmono_papp _ r (cmono_eval _ _ _ (cenv_mono_reg _ G)) m (S (S m)) ltac:(lia) sigma) |].
    change (rle (eval (S m) t (venv sigma (cat rho (S (S m))))
                   (dscons (dsubst sigma r) (dcomp sigma delta)) dvar)
              (eval (S (S m)) t (cat rho (S (S m))) (dscons r delta) sigma)).
    eapply rle_trans; [| exact (proj2 (rrel_req _ _ (eval_stage _ t _ _ sigma (R _))))].
    apply (proj1 (fuel_mono _ _ (Nat.le_succ_diag_r _))); [apply env_le_refl | apply seq_sym, Q].
  - eapply rle_trans; [exact (proj1 (rrel_req _ _ (eval_stage _ t _ _ sigma (R _)))) |].
    change (rle (eval m t (venv sigma (cat rho m)) (dcomp sigma (dscons r delta)) dvar)
              (eval (S m) t (venv sigma (cat rho (S (S m))))
                 (dscons (dsubst sigma r) (dcomp sigma delta)) dvar)).
    apply (proj1 (fuel_mono _ _ (Nat.le_succ_diag_r _))); [| apply Q].
    intros k s; apply (cat_le rho m (S (S m)) G ltac:(lia) k).
Qed.

(** Similar computations relate alike: the converse of [cper_csim]. *)
Corollary cper_csim_r A rho delta c c' d d' : cereg rho -> creg d -> creg d' ->
  csim c d -> csim c' d' -> cper A rho delta c c' -> cper A rho delta d d'.
Proof.
  intros G Rd Rd' Hc Hc' H; destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc').
  refine (proj1 (proj1 (cper_cteq_sim A) _ _ _ _ _ _ _ _ _ G G _ Rc Rc' Rd Rd' Hc Hc') H).
  intros m; exists (fun n => n), dvar; rewrite ty_dsubst_id, ty_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
Qed.

(** * Paths from their lines *)

(** A path abstraction applied at a dimension is its body there, on
    either side of a relation. *)
Lemma cper_l_plam Y rho0 delta0 d u rho tau delta w : cereg rho0 -> cereg rho ->
  cper Y rho0 delta0 (ceval u (cenv_shift tau rho) (dscons w (dcomp tau delta))) d ->
  cper Y rho0 delta0 (cpapp (comp_shift tau (ceval (plam u) rho delta)) w) d.
Proof.
  intros G0 G P; assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  apply (cper_l_eq _ _ _ (cpapp (ceval (plam u) (cenv_shift tau rho) (dcomp tau delta)) w));
    [exact G0 | apply creg_papp, creg_shift, creg_eval, G
    | apply comp_eq_papp, comp_eq_sym, comp_eq_eval_shift, G |].
  apply (cper_l_ccof _ _ _ (ceval u (cenv_shift tau rho) (dscons w (dcomp tau delta))));
    [exact G0 | apply creg_papp, creg_eval, G1 | apply ccof_sym, ccof_papp_plam, G1 | exact P].
Qed.

Lemma cper_r_plam Y rho0 delta0 c u rho tau delta w : cereg rho0 -> cereg rho ->
  cper Y rho0 delta0 c (ceval u (cenv_shift tau rho) (dscons w (dcomp tau delta))) ->
  cper Y rho0 delta0 c (cpapp (comp_shift tau (ceval (plam u) rho delta)) w).
Proof.
  intros G0 G P; assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  apply (cper_r_eq _ _ _ _ (cpapp (ceval (plam u) (cenv_shift tau rho) (dcomp tau delta)) w));
    [exact G0 | apply creg_papp, creg_shift, creg_eval, G
    | apply comp_eq_papp, comp_eq_sym, comp_eq_eval_shift, G |].
  apply (cper_r_ccof _ _ _ _ (ceval u (cenv_shift tau rho) (dscons w (dcomp tau delta))));
    [exact G0 | apply creg_papp, creg_eval, G1 | apply ccof_sym, ccof_papp_plam, G1 | exact P].
Qed.

(** The line of an evaluated path abstraction, at every stage and
    dimension, is its body's evaluation there, at any type closure. *)
Lemma cper_plam_line X rho0 delta0 t t' rho rho' delta sigma r :
  cereg rho0 -> cereg rho -> cereg rho' ->
  cper X rho0 delta0 (ceval t (cenv_shift sigma rho) (dscons r (dcomp sigma delta)))
    (ceval t' (cenv_shift sigma rho') (dscons r (dcomp sigma delta))) ->
  cper X rho0 delta0 (cpapp (comp_shift sigma (ceval (plam t) rho delta)) r)
    (cpapp (comp_shift sigma (ceval (plam t') rho' delta)) r).
Proof.
  intros G0 G G' P.
  exact (cper_l_plam _ _ _ _ _ _ _ _ _ G0 G (cper_r_plam _ _ _ _ _ _ _ _ _ G0 G' P)).
Qed.

(** A path related to another at its line agrees with its endpoints. *)
Lemma cper_end_line b A a0 a1 A' a0' a1' rho delta rho' delta' c c' c'' : cereg rho ->
  cteq (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  cper (TPath A a0 a1) rho delta c c' ->
  cper A (cenv_shift dvar rho) (dscons (dend b) (dcomp dvar delta))
    (cpapp (comp_shift dvar c) (dend b)) (cpapp (comp_shift dvar c'') (dend b)) ->
  creg c'' ->
  cper A rho (dscons (dend b) delta) (cpapp c'' (dend b)) (ceval (tend b a0 a1) rho delta).
Proof.
  intros G PT Pc L R''.
  destruct (cteq_end b _ _ _ _ _ _ _ _ _ _ PT) as (T & _).
  destruct (cper_reg _ _ _ _ _ Pc) as (Rc & _).
  assert (L1 : cper A rho (dscons (dend b) delta) (cpapp c (dend b)) (cpapp c'' (dend b))).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) _
      (comp_eq_papp _ _ _ (comp_eq_shift_id _ Rc)) (comp_eq_papp _ _ _ (comp_eq_shift_id _ R''))
      (creg_papp _ _ Rc) (creg_papp _ _ R'') L).
    intros [|n]; [reflexivity | apply (dcomp_id_l delta n)]. }
  exact (cper_trans _ _ _ _ _ _ _ _ _ T (cper_sym _ _ _ _ _ _ _ _ T L1)
    (cper_end b _ _ _ _ _ _ _ Pc)).
Qed.

(** A path related to another is related to a third that it is
    related to at its line. *)
Lemma cper_path_of_line A a0 a1 A' a0' a1' rho delta rho' delta' c c' c'' : cereg rho ->
  cteq (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  cper (TPath A a0 a1) rho delta c c' -> creg c'' ->
  (forall sigma r, cper A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
     (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c'') r)) ->
  cper (TPath A a0 a1) rho delta c c''.
Proof.
  intros G PT P R'' L; pose proof P as (Rc & _ & _ & E0 & _ & E1 & _).
  split; [exact Rc | split; [exact R'' | split; [exact L |]]].
  split; [exact E0 | split; [| split; [exact E1 |]]].
  - exact (cper_end_line false _ _ _ _ _ _ _ _ _ _ _ _ _ G PT P (L dvar d0) R'').
  - exact (cper_end_line true _ _ _ _ _ _ _ _ _ _ _ _ _ G PT P (L dvar d1) R'').
Qed.

(** * η-expansions *)

(** At every stage and dimension, the η-expansion of an evaluated term
    applied there is the term applied there. *)
Lemma cper_eta_line X rho0 delta0 a u rho' delta sigma r : cereg rho0 -> cereg rho' ->
  cper X rho0 delta0 a (cpapp (comp_shift sigma (ceval u rho' delta)) r) ->
  cper X rho0 delta0 a
    (cpapp (comp_shift sigma (ceval (plam (papp (tm_dshift u) (dvar 0))) rho' delta)) r).
Proof.
  intros G0 G' Q.
  set (rs := cenv_shift sigma rho'); set (ds := dcomp sigma delta).
  assert (Gs : cereg rs) by (unfold rs; cregs).
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_papp _ _ (creg_shift _ _ (creg_eval _ _ _ G')))
    (comp_eq_papp _ _ r (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G'))) _).
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_eval _ _ _ Gs))
    (ccof_trans _ _ _ (ccof_sym _ _ (ccof_eval_papp (tm_dshift u) (dvar 0) _ (dscons r ds) Gs))
       (ccof_sym _ _ (ccof_papp_plam _ _ _ _ Gs))) _).
  refine (cper_r_sim _ _ _ _ _ _ G0 (creg_papp _ _ (creg_eval _ _ _ Gs))
    (csim_papp _ _ _ (fun m => eval_dsubst_sim m u dshift (cat rs m) (dscons r ds))) _).
  exact (cper_r_eq _ _ _ _ _ _ G0 (creg_papp _ _ (creg_eval _ _ _ Gs))
    (comp_eq_papp _ _ r (comp_eq_trans _ _ _ (comp_eq_eval_shift _ _ _ _ G')
       (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (dshift_seq r ds))))) Q).
Qed.

(** * Examples *)

(** The constant path at [true] applied at [0] is cofinal with [true]
    evaluated at the extended stage. *)
Example ccof_papp_plam_true rho delta : cereg rho ->
  ccof (cpapp (ceval (plam ttrue) rho delta) d0) (ceval ttrue rho (dscons d0 delta)).
Proof. apply ccof_papp_plam. Qed.
