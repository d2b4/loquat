(** Laws for the Kan predicate of C1c's completeness model at path
    types (NbeKanPath.v): moving one side of a relation along equal,
    similar and cofinal computations, the tube and the base of
    [com_path] (KanTyping.v) at an endpoint and at later stages, and
    relations at a line with its two dimensions exchanged.

    Source: Written here, for NbeKanPath.v, which follows C1c's
    OpenKanPath.v ([kan_comp_path]).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeKan, CartesianPiSigma.KanTyping,
    CartesianPiSigma.NbePlam, CartesianPiSigma.NbeSplit,
    CartesianPiSigma.NbeSemPi, CartesianPiSigma.NbeBeta,
    CartesianPiSigma.EvalSimilar, CartesianInterval.Semantics,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianPiSigma Require Export NbeKan.
From Loquat.CartesianPiSigma Require Import KanTyping NbePlam NbeSplit NbeSemPi NbeBeta
  EvalSimilar.
Import ListNotations.

(** * Moving a relation along equal, similar and cofinal computations *)

Lemma cper_r_ccof X rho0 delta0 c d d' : cereg rho0 -> creg d' -> ccof d d' ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_cle _ _ _ _ _ _ _ _ G0 G0 (cenv_cof_refl _) (ccof_refl c) H Rc R' P).
Qed.

Lemma cper_r_sim X rho0 delta0 c d d' : cereg rho0 -> creg d' -> csim d' d ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_csim _ _ _ _ _ _ _ G0 Rc R' (csim_refl c) H P).
Qed.

Lemma cper_r_eq X rho0 delta0 c d d' : cereg rho0 -> creg d' -> comp_eq d d' ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G0 G0 (ceenv_refl _) (seq_refl _) (comp_eq_refl c) H Rc R' P).
Qed.

Lemma cper_l_ccof X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> ccof c c2 ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_cle _ _ _ _ _ _ _ _ G0 G0 (cenv_cof_refl _) H (ccof_refl d) R2 Rd P).
Qed.

Lemma cper_l_sim X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> csim c2 c ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_csim _ _ _ _ _ _ _ G0 R2 Rd H (csim_refl d) P).
Qed.

Lemma cper_l_eq X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> comp_eq c c2 ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G0 G0 (ceenv_refl _) (seq_refl _) H (comp_eq_refl d) R2 Rd P).
Qed.

(** * Splits *)

(** Where the first cofibration fails at every stage, a split is
    cofinal with its second branch. *)
Lemma ccof_split_r a t b u rho delta : cereg rho ->
  (forall sigma, ~ entails [] (csubst (dcomp sigma delta) a)) ->
  ccof (ceval (tsplit a t b u) rho delta) (ceval u rho delta).
Proof.
  intros G Ha.
  assert (E : forall n sigma, ceval (tsplit a t b u) rho delta (S n) sigma
                = eval n u (cat rho (S n)) delta sigma).
  { intros n sigma; apply ceval_split_branch.
    destruct (decide _ _) eqn:D; [exact (False_ind _ (Ha sigma (decide_sound _ _ D))) | reflexivity]. }
  split; intros m; [exists m | exists (S m)]; intros sigma.
  - destruct m as [| n]; [exact I |]; rewrite E; apply eval_le; [lia | apply env_le_refl].
  - rewrite E; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** * The base and the tube of [com_path] *)


(** The tube of [com_path] at the endpoint [x = 0] or [x = 1] is
    related to a computation that the endpoint is related to, and that
    the left side's tube applied there is related to where [α]
    holds. *)
Lemma cper_tube_end bb X a0 a1 a t rho0 rho2 E d : cereg rho0 -> cereg rho2 ->
  E 1 = dend bb -> cteq X rho0 E X rho0 E -> cper X rho0 E d d ->
  cper X rho0 E (ceval (tm_dsubst dins1 (tend bb a0 a1)) rho2 E) d ->
  (forall sigma, entails [] (csubst (dcomp sigma E) (cshift (cshift a))) ->
     cper X (cenv_shift sigma rho0) (dcomp sigma E)
       (comp_shift sigma (ceval (papp (tm_dsubst dins1 t) (dvar 1)) rho2 E)) (comp_shift sigma d)) ->
  cper X rho0 E (ceval (com_path_tube a0 a1 a t) rho2 E) d.
Proof.
  intros G0 G2 Ew T D H2 H1; unfold com_path_tube.
  apply cper_split; [exact G0 | exact G2 | exact T | exact D | exact H1 |].
  intros sigma _.
  assert (C : ccof (ceval (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0) (ceq (dvar 1) d1)
                      (tm_dsubst dins1 a1)) rho2 E) (ceval (tm_dsubst dins1 (tend bb a0 a1)) rho2 E)).
  { destruct bb; cbn [tend].
    - apply ccof_split_r; [exact G2 |]; intros s Hs.
      apply Semantics.entails_sound in Hs; specialize (Hs dvar (fun c (H : In c []) => False_ind _ H)).
      cbn in Hs; unfold dcomp in Hs; rewrite Ew in Hs; discriminate Hs.
    - apply ccof_split_l; [exact G2 |]; cbn; unfold dcomp; rewrite Ew; apply Entailment.E_refl. }
  apply (cper_l_ccof _ _ _ (comp_shift sigma (ceval (tm_dsubst dins1 (tend bb a0 a1)) rho2 E)));
    [cregs | apply creg_shift, creg_eval, G2 | apply ccof_shift, ccof_sym, C |].
  exact (cper_shift X rho0 E _ _ sigma G0 H2).
Qed.

(** * Stages *)

Lemma sat_cshift F c : Semantics.sat F (cshift c) <-> Semantics.sat (fun n => F (S n)) c.
Proof. unfold cshift; rewrite sat_csubst; apply sat_ext; intros n; reflexivity. Qed.

Lemma seq_dcomp_dscons2 sigma z w s :
  seq (dcomp sigma (dscons z (dscons w s))) (dscons (dsubst sigma z) (dscons (dsubst sigma w) (dcomp sigma s))).
Proof. intros [| [| n]]; reflexivity. Qed.

(** A computation at a composite shift, evaluated at the shifted stage. *)
Lemma comp_eq_shift_eval u tau sigma rho0 F F' : cereg rho0 -> seq F' (dcomp sigma F) ->
  comp_eq (ceval u (cenv_shift (dcomp sigma tau) rho0) F')
    (comp_shift sigma (ceval u (cenv_shift tau rho0) F)).
Proof.
  intros G0 Q; eapply comp_eq_trans; [| apply comp_eq_sym, comp_eq_eval_shift; cregs].
  apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G0 | exact Q].
Qed.

(** A path applied at the dimension [1] of a stage, with the dimension
    inserted there, is the path applied at that dimension. *)
Lemma cper_l_papp_ins1 Y rho0 delta0 u rho2 z w s d : cereg rho0 -> cereg rho2 ->
  cper Y rho0 delta0 (cpapp (ceval u rho2 (dscons z s)) w) d ->
  cper Y rho0 delta0 (ceval (papp (tm_dsubst dins1 u) (dvar 1)) rho2 (dscons z (dscons w s))) d.
Proof.
  intros G0 G2 P; set (E := dscons z (dscons w s)).
  apply (cper_l_ccof _ _ _ (cpapp (ceval (tm_dsubst dins1 u) rho2 E) w));
    [exact G0 | apply creg_eval, G2 | apply ccof_sym, (ccof_eval_papp _ (dvar 1) _ E G2) |].
  apply (cper_l_sim _ _ _ (cpapp (ceval u rho2 (dcomp E dins1)) w));
    [exact G0 | apply creg_papp, creg_eval, G2 | apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_l_eq _ _ _ (cpapp (ceval u rho2 (dscons z s)) w));
    [exact G0 | apply creg_papp, creg_eval, G2
    | apply comp_eq_papp, comp_eq_eval; [apply ceenv_refl | intros [| n]; reflexivity] | exact P].
Qed.

Lemma cper_r_papp_ins1 Y rho0 delta0 c u rho2 z w s : cereg rho0 -> cereg rho2 ->
  cper Y rho0 delta0 c (cpapp (ceval u rho2 (dscons z s)) w) ->
  cper Y rho0 delta0 c (ceval (papp (tm_dsubst dins1 u) (dvar 1)) rho2 (dscons z (dscons w s))).
Proof.
  intros G0 G2 P; set (E := dscons z (dscons w s)).
  apply (cper_r_ccof _ _ _ _ (cpapp (ceval (tm_dsubst dins1 u) rho2 E) w));
    [exact G0 | apply creg_eval, G2 | apply ccof_sym, (ccof_eval_papp _ (dvar 1) _ E G2) |].
  apply (cper_r_sim _ _ _ _ (cpapp (ceval u rho2 (dcomp E dins1)) w));
    [exact G0 | apply creg_papp, creg_eval, G2 | apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_r_eq _ _ _ _ (cpapp (ceval u rho2 (dscons z s)) w));
    [exact G0 | apply creg_papp, creg_eval, G2
    | apply comp_eq_papp, comp_eq_eval; [apply ceenv_refl | intros [| n]; reflexivity] | exact P].
Qed.

(** A term with its dimensions inserted at [1] is the term at the stage
    without the inserted dimension. *)
Lemma cper_l_ins1 Y rho0 delta0 d u rho2 z w s : cereg rho0 -> cereg rho2 ->
  cper Y rho0 delta0 (ceval u rho2 (dscons z s)) d ->
  cper Y rho0 delta0 (ceval (tm_dsubst dins1 u) rho2 (dscons z (dscons w s))) d.
Proof.
  intros G0 G2 P.
  apply (cper_l_sim _ _ _ (ceval u rho2 (dcomp (dscons z (dscons w s)) dins1)));
    [exact G0 | apply creg_eval, G2 | intros m; apply eval_dsubst_sim |].
  apply (cper_l_eq _ _ _ (ceval u rho2 (dscons z s)));
    [exact G0 | apply creg_eval, G2 | apply comp_eq_eval; [apply ceenv_refl | intros [| n]; reflexivity]
    | exact P].
Qed.

(** The base of [com_path] at a dimension is the base applied there. *)
Lemma cper_r_base Y rho0 delta0 c u rho tau delta w : cereg rho0 -> cereg rho ->
  cper Y rho0 delta0 c (cpapp (comp_shift tau (ceval u rho delta)) w) ->
  cper Y rho0 delta0 c (ceval (com_path_base u) (cenv_shift tau rho) (dscons w (dcomp tau delta))).
Proof.
  intros G0 G P; unfold com_path_base.
  assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  set (D := dscons w (dcomp tau delta)).
  apply (cper_r_ccof _ _ _ _ (cpapp (ceval (tm_dshift u) (cenv_shift tau rho) D) w));
    [exact G0 | apply creg_eval, G1 | apply ccof_sym, (ccof_eval_papp _ (dvar 0) _ D G1) |].
  apply (cper_r_sim _ _ _ _ (cpapp (ceval u (cenv_shift tau rho) (dcomp D dshift)) w));
    [exact G0 | apply creg_papp, creg_eval, G1 | apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_r_eq _ _ _ _ (cpapp (comp_shift tau (ceval u rho delta)) w));
    [exact G0 | apply creg_papp, creg_eval, G1 | | exact P].
  apply comp_eq_papp; eapply comp_eq_trans; [apply comp_eq_eval_shift, G |].
  apply comp_eq_eval; [apply ceenv_refl | intros n; reflexivity].
Qed.

Lemma sat_line_stage sigma tau y D c :
  Semantics.sat (dcomp sigma (dscons y (dcomp tau D))) (cshift c) <->
  Semantics.sat (dcomp (dcomp sigma tau) D) c.
Proof. rewrite sat_cshift; apply sat_ext; intros n; unfold dcomp; cbn; apply dsubst_comp. Qed.

Lemma dsubst_dscons_shift q s r : dsubst (dscons q s) (dshift_dim r) = dsubst s r.
Proof. unfold dshift_dim; rewrite dsubst_comp; apply dsubst_ext; intros n; reflexivity. Qed.

Lemma seq_line_stage sigma tau y z D :
  seq (dscons z (dscons (dsubst sigma y) (dcomp (dcomp sigma tau) D)))
    (dscons z (dcomp sigma (dscons y (dcomp tau D)))).
Proof. intros [| [| n]]; [reflexivity | reflexivity | apply (dcomp_assoc _ _ _ n)]. Qed.

Lemma seq_line_stage1 sigma tau y D :
  seq (dscons (dsubst sigma y) (dcomp (dcomp sigma tau) D)) (dcomp sigma (dscons y (dcomp tau D))).
Proof. intros [| n]; [reflexivity | apply (dcomp_assoc _ _ _ n)]. Qed.

Lemma sat_tube_stage sigma tau z w D c :
  Semantics.sat (dcomp sigma (dscons z (dscons w (dcomp tau D)))) (cshift (cshift c)) <->
  Semantics.sat (dcomp (dcomp sigma tau) D) c.
Proof. rewrite !sat_cshift; apply sat_ext; intros n; unfold dcomp; cbn; apply dsubst_comp. Qed.

Lemma cper_l_base Y rho0 delta0 d u rho tau delta w : cereg rho0 -> cereg rho ->
  cper Y rho0 delta0 (cpapp (comp_shift tau (ceval u rho delta)) w) d ->
  cper Y rho0 delta0 (ceval (com_path_base u) (cenv_shift tau rho) (dscons w (dcomp tau delta))) d.
Proof.
  intros G0 G P; unfold com_path_base.
  assert (G1 : cereg (cenv_shift tau rho)) by cregs.
  set (D := dscons w (dcomp tau delta)).
  apply (cper_l_ccof _ _ _ (cpapp (ceval (tm_dshift u) (cenv_shift tau rho) D) w));
    [exact G0 | apply creg_eval, G1 | apply ccof_sym, (ccof_eval_papp _ (dvar 0) _ D G1) |].
  apply (cper_l_sim _ _ _ (cpapp (ceval u (cenv_shift tau rho) (dcomp D dshift)) w));
    [exact G0 | apply creg_papp, creg_eval, G1 | apply csim_papp; intros m; apply eval_dsubst_sim |].
  apply (cper_l_eq _ _ _ (cpapp (comp_shift tau (ceval u rho delta)) w));
    [exact G0 | apply creg_papp, creg_eval, G1 | | exact P].
  apply comp_eq_papp; eapply comp_eq_trans; [apply comp_eq_eval_shift, G |].
  apply comp_eq_eval; [apply ceenv_refl | intros n; reflexivity].
Qed.

(** A path abstraction applied at a dimension is its body there. *)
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

(** * The line with its dimensions exchanged *)

(** The right side of a relation, applied to [Λx]. *)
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

Lemma cper_swap Y rho0 z w s c c' : cereg rho0 ->
  cper (ty_dsubst dswap Y) rho0 (dscons z (dscons w s)) c c' <->
  cper Y rho0 (dscons w (dscons z s)) c c'.
Proof.
  intros G0; rewrite (cper_ty_dsubst _ _ _ _ _ _ G0).
  split; intros P; destruct (cper_reg _ _ _ _ _ P) as (R & R');
    refine (cper_ext _ _ _ _ _ _ _ _ _ G0 G0 (ceenv_refl _) _ (comp_eq_refl _) (comp_eq_refl _) R R' P);
    intros [| [| n]]; reflexivity.
Qed.

Lemma cteq_swap Y Y' rho0 rho0' z w s : cereg rho0 -> cereg rho0' ->
  cteq (ty_dsubst dswap Y) rho0 (dscons z (dscons w s)) (ty_dsubst dswap Y') rho0' (dscons z (dscons w s)) <->
  cteq Y rho0 (dscons w (dscons z s)) Y' rho0' (dscons w (dscons z s)).
Proof.
  intros G0 G0'; rewrite (cteq_ty_dsubst _ _ _ _ _ _ _ _ G0 G0').
  assert (Q : seq (dcomp (dscons z (dscons w s)) dswap) (dscons w (dscons z s)))
    by (intros [| [| n]]; reflexivity).
  split; intros P.
  - exact (cteq_ext _ _ _ _ _ _ _ _ _ _ G0 G0 G0' G0' (ceenv_refl _) Q (ceenv_refl _) Q P).
  - exact (cteq_ext _ _ _ _ _ _ _ _ _ _ G0 G0 G0' G0' (ceenv_refl _) (seq_sym _ _ Q)
      (ceenv_refl _) (seq_sym _ _ Q) P).
Qed.
