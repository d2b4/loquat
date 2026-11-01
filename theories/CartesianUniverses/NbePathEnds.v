(** The endpoints of a computation reading neutral paths in C4's
    completeness model (C4's Norm, part (n3d7b3c4c2c),
    docs/plans/c4-norm.md): a computation that at each stage reads a
    neutral path, or agrees with one related at the path type, has
    endpoints related to the type's, by gluing at the type's line at
    its ends.

    Source: Written here, following C3's NbeNePath.v (CartesianCircle),
    whose [end_at] and [cend] it restates. Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at a path type, from the
      statements at its premises.
    - C3's agreement at a stage is with a computation related at the
      path type's closure; C4's with one related by a derivation from
      the shifted closure to itself, whose endpoints are related by
      the derivation's premises at the ends ([teq_path_end]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNePath, CartesianUniverses.Fuel,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeRbPi, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbePerExt NbePerSym NbeShiftLaws NbeRbPi.
From Loquat.CartesianUniverses Require Export NbeNePath.

(** * The ends *)

Definition dend (b : bool) : dim := if b then d1 else d0.
Definition tend (b : bool) (a0 a1 : tm) : tm := if b then a1 else a0.

(** Path applications at a dimension of computations each below the
    other at larger fuels. *)
Lemma rcof_papp f g r :
  (forall m m', m <= m' -> rle (f m) (f m')) -> (forall m m', m <= m' -> rle (g m) (g m')) ->
  rcof f g -> rcof (fun m => vpapp m (f m) r) (fun m => vpapp m (g m) r).
Proof.
  intros Mf Mg (H1 & H2); split; intros m.
  - destruct (H1 m) as (m' & H); exists (Nat.max m m').
    apply vpapp_le; [lia |]; eapply rle_trans; [exact H | apply Mg; lia].
  - destruct (H2 m) as (m' & H); exists (Nat.max m m').
    apply vpapp_le; [lia |]; eapply rle_trans; [exact H | apply Mf; lia].
Qed.

(** A neutral path at an end reads the type's endpoint there. *)
Lemma rcof_papp_ne b A a0 a1 rho delta e : cenv_mono rho ->
  rcof (fun m => vpapp m (RNe (TPath A a0 a1) (cat rho m) delta e) (dend b))
    (fun m => ceval (tend b a0 a1) rho delta m dvar).
Proof.
  intros M; split; intros m.
  - exists m; destruct m as [| n]; [exact I |].
    destruct b; apply (proj1 (fuel_mono n (S n) (Nat.le_succ_diag_r n)));
      first [apply env_le_refl | apply seq_refl].
  - exists (S m); destruct b; apply (proj1 (fuel_mono m m (le_n m)));
      first [intros k; apply M; lia | apply seq_refl].
Qed.

Section Path.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** A derivation between path types relates their endpoints, and the
    endpoints of related computations to the left type's, at its
    premises at the ends. *)
Lemma teq_path_end b A a0 a1 rho delta A1 b0 b1 rho1 delta1 R :
  teq_ l U (TPath A a0 a1) rho delta (TPath A1 b0 b1) rho1 delta1 R ->
  exists RB, teq_ l U A rho (dscons (dend b) delta) A1 rho1 (dscons (dend b) delta1) RB /\
    RB (ceval (tend b a0 a1) rho delta) (ceval (tend b b0 b1) rho1 delta1) /\
    forall c c', R c c' ->
      RB (cpapp c (dend b)) (ceval (tend b a0 a1) rho delta) /\
      RB (cpapp c' (dend b)) (ceval (tend b a0 a1) rho delta).
Proof.
  intros D; inversion D; subst.
  match goal with H : releq R _ |- _ => rename H into HR end.
  destruct b; (eexists; split; [eassumption | split; [eassumption |]]);
    intros c c' Hc; apply HR in Hc; tauto.
Qed.

(** * The endpoints *)

(** The premise of reflection and of gluing at a path type, at each
    stage: a neutral path, or agreement with a computation related by a
    derivation from the shifted closure to itself. *)
Definition cpath_at (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (c : comp) : Prop :=
  forall sigma,
    (exists e, cneu l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c sigma e) \/
    (exists x y R', teq_ l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
                      (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
       R' x y /\ rcof (fun m => c m sigma) (fun m => x m dvar)).

(** At a stage where [c] reads a neutral path, or agrees with a
    computation related at the path type, its endpoint agrees with a
    computation related to the type's endpoint: the endpoint of the
    neutral's type, or the related computation's endpoint. *)
Lemma end_at b A a0 a1 rho delta c s : cereg rho -> creg c ->
  ((exists e, cneu l U (TPath A a0 a1) rho delta c s e) \/
   (exists x y R', teq_ l U (TPath A a0 a1) rho delta (TPath A a0 a1) rho delta R' /\
      R' x y /\ rcof (fun m => c m s) (fun m => x m dvar))) ->
  exists Y RB, teq_ l U A rho (dscons (dend b) delta) A rho (dscons (dend b) delta) RB /\
    RB Y (ceval (tend b a0 a1) rho delta) /\
    rcof (fun m => vpapp m (c m s) (dend b)) (fun m => Y m dvar).
Proof.
  intros Gr (Mc & _) [(e & N) | (x & y & R' & D & P & Ag)].
  - destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TPath A a0 a1) _ _) N)
      as (A2 & rho1 & delta1 & R1 & G1 & Hh & T & C).
    destruct (teq_path_head l U _ _ _ _ _ _ _ _ _ T Hh) as (A1 & b0 & b1 & ->).
    destruct (teq_path_end b _ _ _ _ _ _ _ _ _ _ _ T) as (RB & DB & EB & _).
    pose proof (cereg_mono _ Gr) as M; pose proof (cereg_mono _ G1) as M1.
    destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DB M M1) as (_ & Sy & _).
    exists (ceval (tend b b0 b1) rho1 delta1), RB.
    split; [exact (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M1 DB) | split; [exact (Sy _ _ EB) |]].
    refine (rcof_trans _ _ _ (rcof_papp _ _ _ _ _ (rcof_trans _ _ _ C (rcof_reflect_path _ _ _ _ _ _ M1)))
              (rcof_papp_ne b _ _ _ _ _ _ M1)).
    + intros m m' Hl; apply Mc, Hl.
    + intros m m' Hl; apply rle_ne; [intros k; apply M1, Hl | apply seq_refl].
  - destruct (teq_path_end b _ _ _ _ _ _ _ _ _ _ _ D) as (RB & DB & _ & HB).
    pose proof (cereg_mono _ Gr) as M.
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D _ _ P) as ((Mx & _) & _).
    exists (cpapp x (dend b)), RB.
    split; [exact (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M DB) | split; [exact (proj1 (HB _ _ P)) |]].
    destruct b; apply rcof_papp; first [exact Ag | intros m m' Hl; apply Mc, Hl | intros m m' Hl; apply Mx, Hl].
Qed.

(** Gluing at the type's line at an end gives the endpoint of a
    computation that at each stage reads a neutral path or agrees with
    a related one. *)
Theorem cend b A a0 a1 rho delta A' a0' a1' rho' delta' RB c : cereg rho -> cereg rho' ->
  teq_ l U A rho (dscons (dend b) delta) A' rho' (dscons (dend b) delta') RB ->
  RB (ceval (tend b a0 a1) rho delta) (ceval (tend b a0' a1') rho' delta') ->
  cglue_at l U A rho (dscons (dend b) delta) RB -> creg c ->
  cpath_at A a0 a1 rho delta c ->
  RB (cpapp c (dend b)) (ceval (tend b a0 a1) rho delta).
Proof.
  intros Gr Gr' DB EB GB Rc H.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DB (cereg_mono _ Gr) (cereg_mono _ Gr'))
    as (_ & Sy & Tr).
  apply GB; [apply creg_papp, Rc | exact (Tr _ _ _ EB (Sy _ _ EB)) |].
  intros sigma.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, Gr).
  destruct (end_at b _ _ _ _ _ c sigma Gs Rc (H sigma)) as (Y & RY & DY & PY & AY).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DY Gs Gs) as (Mv & X).
  assert (Es : seq (dscons (dend b) (dcomp sigma delta)) (dcomp sigma (dscons (dend b) delta)))
    by (intros [| n]; [destruct b; reflexivity | reflexivity]).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ DY _ _ PY) as (RY1 & _).
  exists Y, RY; split; [apply Mv; first [exact Gs | apply ceenv_refl | exact Es] | split].
  - refine (X _ _ _ _ PY (comp_eq_refl _) _ RY1 _).
    + apply comp_eq_sym, comp_eq_shift_eval, Gr.
    + apply creg_shift, creg_eval, Gr.
  - left; destruct b; exact AY.
Qed.

End Path.
