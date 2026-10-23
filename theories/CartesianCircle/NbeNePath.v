(** Path applications in C3's completeness model: [cper] at a path
    type read at the identity stage, a path application shifted by a
    stage, the reading of a path application of a computation that
    reads a neutral path (a neutral at a dimension variable, the type's
    endpoint at the neutral's own closure at [0] or [1]), and the
    endpoints of a computation that at each stage reads a neutral path
    or agrees with a related one.

    Source: Written here, following C2's NbeNePath.v (CartesianGlue),
    with the circle among the readings and types, and through it C1c's
    NbeNePath.v (CartesianPiSigma),
    with a neutral's closure taken at its head (NbeGlue.v) and C2's
    depth of [fuel_mono]. C1c's file follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), whose reflection at function types this
    restates for path application. Departure: a neutral path applied
    at [0] or [1] is not a neutral but its type's endpoint, evaluated
    at the neutral's closure at that stage (Evaluation.v's [vpapp]); so
    the endpoints are related by the gluing law at the path's type, the
    endpoint at each stage agreeing with a computation related to the
    type's endpoint.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeGluePi, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeGluePi.

(** * Cofinal readings *)

Lemma rcof_trans f g h : rcof f g -> rcof g h -> rcof f h.
Proof.
  intros (F1 & F2) (G1 & G2); split; intros m.
  - destruct (F1 m) as (m1 & H1); destruct (G1 m1) as (m2 & H2).
    exists m2; exact (rle_trans _ _ _ H1 H2).
  - destruct (G2 m) as (m1 & H1); destruct (F2 m1) as (m2 & H2).
    exists m2; exact (rle_trans _ _ _ H1 H2).
Qed.

Lemma rcof_papp f g r :
  (forall m m', m <= m' -> rle (f m) (f m')) -> (forall m m', m <= m' -> rle (g m) (g m')) ->
  rcof f g -> rcof (fun m => vpapp m (f m) r) (fun m => vpapp m (g m) r).
Proof.
  intros Mf Mg (H1 & H2); split; intros m.
  - destruct (H1 m) as (m' & H); exists (Nat.max m m').
    apply (proj1 (proj2 (proj2 (proj2 (fuel_mono m (Nat.max m m') (Nat.le_max_l _ _)))))).
    eapply rle_trans; [exact H | apply Mg, Nat.le_max_r].
  - destruct (H2 m) as (m' & H); exists (Nat.max m m').
    apply (proj1 (proj2 (proj2 (proj2 (fuel_mono m (Nat.max m m') (Nat.le_max_l _ _)))))).
    eapply rle_trans; [exact H | apply Mf, Nat.le_max_r].
Qed.

(** * Path types read at the identity stage, and shifted applications *)

Lemma cper_path_line A a0 a1 rho delta x y r : cereg rho ->
  cper (TPath A a0 a1) rho delta x y ->
  cper A rho (dscons r delta) (cpapp x r) (cpapp y r).
Proof.
  intros G (Rx & Ry & L & _).
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (L dvar r)); cregs;
    first [apply ceenv_shift_id; assumption | apply dscons_seq, dcomp_id_l
          | apply comp_eq_papp, comp_eq_shift_id; assumption | apply creg_papp; assumption].
Qed.

(** A path application at [r], shifted by [τ], is one at [τ]'s image
    of [r]. *)
Lemma comp_eq_papp_shift tau sigma c r r' : creg c -> dsubst tau r = r' ->
  comp_eq (cpapp (comp_shift (dcomp tau sigma) c) r') (comp_shift tau (cpapp (comp_shift sigma c) r)).
Proof.
  intros (_ & Hc) E m s; unfold cpapp, comp_shift, vshift.
  rewrite (dsubst_dcomp s tau r), E.
  assert (H : req (c m (dcomp s (dcomp tau sigma))) (c m (dcomp (dcomp s tau) sigma)))
    by (apply rrel_req, Hc, seq_sym, dcomp_assoc).
  destruct H as (H1 & H2); split;
    apply (proj1 (proj2 (proj2 (proj2 (fuel_mono m m (le_n m)))))); assumption.
Qed.

(** * Path applications of neutral paths *)

(** At a dimension variable, a neutral path reads the neutral applied
    to it, at the type's component. *)
Lemma cneu_papp A rho delta f tau r j A1 b0 b1 rho1 delta1 e :
  cmono f -> cereg rho1 -> dsubst tau r = dvar j ->
  rcof (fun m => f m tau) (fun m => RNe (TPath A1 b0 b1) (cat rho1 m) delta1 e) ->
  cteq A rho delta A1 rho1 (dscons (dvar j) delta1) ->
  cneu A rho delta (cpapp f r) tau (papp e (dvar j)).
Proof.
  intros Mf G Ej (H1 & H2) T.
  pose proof (cenv_mono_reg _ G) as Mr.
  exists A1, rho1, (dscons (dvar j) delta1); split; [exact G | split; [exact T |]].
  unfold cpapp; rewrite Ej; split; intros m.
  - destruct (H1 m) as (m' & Hl); exists (S (Nat.max m m')).
    assert (L : m <= S (Nat.max m m')) by lia.
    apply (rle_trans _ (vpapp (S (Nat.max m m'))
      (RNe (TPath A1 b0 b1) (cat rho1 (S (Nat.max m m'))) delta1 e) (dvar j))); [| apply rle_refl].
    apply (proj1 (proj2 (proj2 (proj2 (fuel_mono m _ L))))).
    eapply rle_trans; [exact Hl |]; simpl.
    refine (conj eq_refl (conj (fun _ => eq_refl) (conj eq_refl _))).
    intros k s; apply Mr; lia.
  - destruct (H2 m) as (m' & Hl).
    assert (L : m' <= S (Nat.max m m')) by lia.
    assert (Hl' : rle (RNe (TPath A1 b0 b1) (cat rho1 m) delta1 e) (f (S (Nat.max m m')) tau))
      by (eapply rle_trans; [exact Hl | apply (Mf _ _ L)]).
    exists (S (Nat.max m m')).
    destruct (f (S (Nat.max m m')) tau) as [| A2 rho2 delta2 e2 | | | | | |];
      simpl in Hl'; try contradiction.
    destruct Hl' as (<- & Hd & <- & Hr); simpl.
    apply rle_reflect; [exact Hr | exact (dscons_seq _ _ _ Hd)].
Qed.

(** The endpoint [0] or [1], and the type's endpoint term. *)
Definition dend (b : bool) : dim := if b then d1 else d0.
Definition tend (b : bool) (a0 a1 : tm) : tm := if b then a1 else a0.

Lemma cper_end b A a0 a1 rho delta x y : cper (TPath A a0 a1) rho delta x y ->
  cper A rho (dscons (dend b) delta) (cpapp x (dend b)) (ceval (tend b a0 a1) rho delta).
Proof. intros (_ & _ & _ & E0 & _ & E1 & _); destruct b; assumption. Qed.

Lemma cteq_end b A a0 a1 rho delta A' a0' a1' rho' delta' :
  cteq (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  cteq A rho (dscons (dend b) delta) A' rho' (dscons (dend b) delta') /\
  cper A rho (dscons (dend b) delta) (ceval (tend b a0 a1) rho delta)
    (ceval (tend b a0' a1') rho' delta').
Proof. intros (_ & T0 & T1 & E0 & E1); destruct b; split; assumption. Qed.

(** At a stage where [c] reads a neutral path, or agrees with a
    computation related at the path type, its endpoint agrees with a
    computation related to the type's endpoint: the type's endpoint
    evaluated at the neutral's closure, or the related computation's
    endpoint. *)
Lemma end_at b A a0 a1 rho delta c s : cmono c ->
  ((exists e, cneu (TPath A a0 a1) rho delta c s e) \/
   (exists x y, cper (TPath A a0 a1) rho delta x y /\
      rcof (fun m => c m s) (fun m => x m dvar))) ->
  exists Y, cper A rho (dscons (dend b) delta) Y (ceval (tend b a0 a1) rho delta) /\
    rcof (fun m => vpapp m (c m s) (dend b)) (fun m => Y m dvar).
Proof.
  intros Mc [(e & N) | (x & y & P & R)].
  - destruct (cneu_head _ _ _ _ _ _ N) as (A1' & rho1 & delta1 & Hh1 & G1 & T1 & H1 & H2).
    destruct A1' as [| | | A1 b0 b1 | |]; simpl in T1, Hh1; try rewrite Hh1 in T1;
      try contradiction.
    pose proof (cenv_mono_reg _ G1) as Mr.
    destruct (cteq_end b _ _ _ _ _ _ _ _ _ _ T1) as (Tb & Eb).
    exists (ceval (tend b b0 b1) rho1 delta1); split;
      [exact (cper_sym _ _ _ _ _ _ _ _ Tb Eb) |].
    split; intros m.
    + destruct (H1 m) as (m' & Hl); exists (S (Nat.max m m')).
      assert (L : m <= S (Nat.max m m')) by lia.
      apply (rle_trans _ (vpapp (S (Nat.max m m'))
        (RNe (TPath A1 b0 b1) (cat rho1 (S (Nat.max m m'))) delta1 e) (dend b))).
      * apply (proj1 (proj2 (proj2 (proj2 (fuel_mono m _ L))))).
        eapply rle_trans; [exact Hl |]; simpl.
        refine (conj eq_refl (conj (fun _ => eq_refl) (conj eq_refl _))).
        intros k s'; apply Mr; lia.
      * assert (L' : Nat.max m m' <= S (Nat.max m m')) by lia.
        destruct b; simpl; apply (proj1 (fuel_mono _ _ L'));
          first [apply env_le_refl | apply seq_refl].
    + destruct (H2 m) as (m' & Hl).
      assert (L : m' <= S (Nat.max m m')) by lia.
      assert (Hl' : rle (RNe (TPath A1 b0 b1) (cat rho1 m) delta1 e) (c (S (Nat.max m m')) s))
        by (eapply rle_trans; [exact Hl | apply (Mc _ _ L)]).
      exists (S (Nat.max m m')).
      destruct (c (S (Nat.max m m')) s) as [| A2 rho2 delta2 e2 | | | | | |];
        simpl in Hl'; try contradiction.
      destruct Hl' as (<- & Hd & <- & Hr).
      assert (L' : m <= Nat.max m m') by lia.
      destruct b; simpl; apply (proj1 (fuel_mono _ _ L')); first [exact Hr | exact Hd].
  - exists (cpapp x (dend b)); split; [exact (cper_end b _ _ _ _ _ _ _ P) |].
    destruct (cper_reg _ _ _ _ _ P) as ((Mx & _) & _).
    destruct b; apply rcof_papp; first [exact R | intros m m' Hl; apply (Mc _ _ Hl)
                                       | intros m m' Hl; apply (Mx _ _ Hl)].
Qed.

(** * The endpoints *)

(** The premise of reflection and of the gluing law, at a path type,
    as [end_at] takes it. *)
Definition cpath_at (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (c : comp) : Prop :=
  forall sigma,
    (exists e, cneu (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c sigma e) \/
    (exists x y, cper (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) x y /\
       rcof (fun m => c m sigma) (fun m => x m dvar)).

Theorem cend b A a0 a1 rho delta c : cglue_at A -> cereg rho ->
  cteq (TPath A a0 a1) rho delta (TPath A a0 a1) rho delta -> creg c ->
  cpath_at A a0 a1 rho delta c ->
  cper A rho (dscons (dend b) delta) (cpapp c (dend b)) (ceval (tend b a0 a1) rho delta).
Proof.
  intros GA Gr T Rc H.
  destruct (cteq_end b _ _ _ _ _ _ _ _ _ _ T) as (Tb & Eb).
  apply GA; [exact Gr | exact Tb | apply creg_papp, Rc | exact Eb |].
  intros sigma.
  destruct (end_at b _ _ _ _ _ c sigma (proj1 Rc) (H sigma)) as (Y & PY & RY).
  exists Y; split; [| left; destruct b; exact RY].
  destruct (cper_reg _ _ _ _ _ PY) as (RY1 & RY2).
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PY).
  all: first [apply cereg_shift, Gr | apply ceenv_refl | apply comp_eq_refl | exact RY1
    | apply comp_eq_sym, comp_eq_eval_shift, Gr | apply creg_shift, creg_eval, Gr
    | intros [| n]; [destruct b; reflexivity | reflexivity]].
Qed.

(** * The line at a stage *)

Lemma ceenv_trans rho1 rho2 rho3 : ceenv rho1 rho2 -> ceenv rho2 rho3 -> ceenv rho1 rho3.
Proof. intros H1 H2 k; exact (comp_eq_trans _ _ _ (H1 k) (H2 k)). Qed.

(** A neutral path applied at a stage that sends [r] to a variable. *)
Lemma cneu_line A a0 a1 rho delta rho' delta' f s r j e :
  cereg rho -> cereg rho' -> cmono f -> dsubst s r = dvar j -> ceenv rho rho' ->
  seq (dscons (dvar j) delta) delta' ->
  cneu (TPath A a0 a1) rho delta f s e -> cneu A rho' delta' (cpapp f r) s (papp e (dvar j)).
Proof.
  intros G G' Mf Ej Er Ed N.
  destruct (cneu_head _ _ _ _ _ _ N) as (A1' & rho1 & delta1 & Hh1 & G1 & T1 & R1).
  destruct A1' as [| | | A1 b0 b1 | |]; simpl in T1, Hh1; try rewrite Hh1 in T1; try contradiction.
  refine (cneu_papp _ _ _ _ _ _ _ A1 b0 b1 rho1 delta1 _ Mf G1 Ej R1 _).
  refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 T1 dvar (dvar j))); cregs.
  all: first [exact (ceenv_trans _ _ _ (ceenv_shift_id _ G) Er)
    | intros [| n]; [exact (Ed 0) | exact (eq_trans (dcomp_id_l delta n) (Ed (S n)))]
    | apply ceenv_shift_id, G1 | apply dscons_seq, dcomp_id_l].
Qed.

(** The line of a computation related at the path type, at the stage
    [τ] after [σ]. *)
Lemma cper_line_at A a0 a1 rho delta x y sigma tau r r' : cereg rho -> creg y ->
  dsubst tau r = r' ->
  cper (TPath A a0 a1) (cenv_shift (dcomp tau sigma) rho) (dcomp (dcomp tau sigma) delta)
    x (comp_shift (dcomp tau sigma) y) ->
  cper A (cenv_shift tau (cenv_shift sigma rho)) (dcomp tau (dscons r (dcomp sigma delta)))
    (cpapp x r') (comp_shift tau (cpapp (comp_shift sigma y) r)).
Proof.
  intros G Ry E P.
  pose proof (cper_path_line _ _ _ _ _ _ _ r' (cereg_shift _ _ G) P) as L.
  destruct (cper_reg _ _ _ _ _ L) as (R1 & _).
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L); cregs.
  all: first [apply ceenv_sym, ceenv_shift_comp, G | apply seq_line, E | apply comp_eq_refl
    | apply comp_eq_papp_shift; assumption | exact R1
    | apply creg_shift, creg_papp, creg_shift, Ry].
Qed.

(** At a stage that sends [r] to an endpoint, the line is the endpoint. *)
Lemma cper_line_end b A rho delta c c' sigma tau r : cereg rho -> creg c -> creg c' ->
  dsubst tau r = dend b ->
  cper A rho (dscons (dend b) delta) (cpapp c (dend b)) (cpapp c' (dend b)) ->
  cper A (cenv_shift tau (cenv_shift sigma rho)) (dcomp tau (dscons r (dcomp sigma delta)))
    (comp_shift tau (cpapp (comp_shift sigma c) r)) (comp_shift tau (cpapp (comp_shift sigma c') r)).
Proof.
  intros G Rc Rc' E P.
  pose proof (cper_shift _ _ _ _ _ (dcomp tau sigma) G P) as Q.
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q); cregs.
  all: try (apply ceenv_sym, ceenv_shift_comp, G).
  all: try (apply creg_shift, creg_papp, creg_shift; assumption).
  all: try (intros n; rewrite <- (seq_line _ _ _ _ _ E n); destruct b, n; reflexivity).
  - destruct b; exact (comp_eq_papp_shift tau sigma c r _ Rc E).
  - destruct b; exact (comp_eq_papp_shift tau sigma c' r _ Rc' E).
Qed.
