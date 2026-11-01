(** Reflection and gluing in C4's completeness model at path types
    (C4's Norm, part (n3d7b3c4c2c), docs/plans/c4-norm.md): a
    computation that at each stage reads a neutral path, or agrees with
    one related at the path type, has endpoints related to the type's,
    by gluing at the type's line at its ends; with them, reflection at
    path types follows from NbeReflectPath.v's [crefl_path_ends], and
    gluing from gluing at the line, which at a stage that sends the
    dimension to an end is the endpoint, shifted, and at one that sends
    it to a variable reads the neutral applied to it.

    Source: Written here, following C3's NbeNePath.v and NbeGluePath.v
    (CartesianCircle), whose [end_at], [cend], [crefl_path] and
    [cglue_path] it restates. Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at a path type, from the
      statements at its premises.
    - C3's agreement at a stage is with a computation related at the
      path type's closure; C4's with one related by a derivation from
      the shifted closure to itself, whose endpoints are related by
      the derivation's premises at the ends ([teq_path_end]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflectPath, CartesianUniverses.Fuel,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeRbPi, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbePerExt NbePerSym NbeShiftLaws NbeRbPi.
From Loquat.CartesianUniverses Require Export NbeReflectPath.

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

(** * Reflection at path types *)

(** Reflection at a path type, from reflection at its line under every
    stage and dimension and gluing at its line at the ends. *)
Lemma crefl_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA : stage -> dim -> crel)
  (RA0 RA1 : crel) R : cereg rho -> cereg rho' ->
  teq_ l U A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
  teq_ l U A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
  RA0 (ceval a0 rho delta) (ceval a0' rho' delta') ->
  RA1 (ceval a1 rho delta) (ceval a1' rho' delta') ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  (forall sigma r, crefl_at l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r)) ->
  cglue_at l U A rho (dscons d0 delta) RA0 -> cglue_at l U A rho (dscons d1 delta) RA1 ->
  crefl_at l U (TPath A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA0 DA1 E0 E1 HR FA G0 G1 c c' Rc Rc' H.
  assert (Hc : cpath_at A a0 a1 rho delta c).
  { intros sigma; destruct (H sigma) as [(e & _ & N & _) | (R2 & D2 & P2)]; [left; exists e; exact N |].
    right; exists (comp_shift sigma c), (comp_shift sigma c'), R2;
      split; [exact D2 | split; [exact P2 | apply rcof_shift_id, Rc]]. }
  assert (Hc' : cpath_at A a0 a1 rho delta c').
  { intros sigma; destruct (H sigma) as [(e & _ & _ & N) | (R2 & D2 & P2)]; [left; exists e; exact N |].
    pose proof (cereg_mono _ (cereg_shift sigma _ Gr)) as M.
    destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 M M) as (_ & Sy & _).
    right; exists (comp_shift sigma c'), (comp_shift sigma c), R2;
      split; [exact D2 | split; [exact (Sy _ _ P2) | apply rcof_shift_id, Rc']]. }
  exact (crefl_path_ends l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr' DA0 DA1 HR FA
           c c' Rc Rc' H
           (cend false A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA0 E0 G0 Rc Hc)
           (cend false A a0 a1 rho delta A' a0' a1' rho' delta' _ c' Gr Gr' DA0 E0 G0 Rc' Hc')
           (cend true A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA1 E1 G1 Rc Hc)
           (cend true A a0 a1 rho delta A' a0' a1' rho' delta' _ c' Gr Gr' DA1 E1 G1 Rc' Hc')).
Qed.

(** * Gluing at path types *)

(** Gluing at a path type, from gluing at its line under every stage
    and dimension and at its ends. *)
Lemma cglue_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA : stage -> dim -> crel)
  (RA0 RA1 : crel) R : cereg rho -> cereg rho' ->
  teq_ l U A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
  teq_ l U A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
  RA0 (ceval a0 rho delta) (ceval a0' rho' delta') ->
  RA1 (ceval a1 rho delta) (ceval a1' rho' delta') ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  (forall sigma r, cglue_at l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r)) ->
  cglue_at l U A rho (dscons d0 delta) RA0 -> cglue_at l U A rho (dscons d1 delta) RA1 ->
  cglue_at l U (TPath A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA0 DA1 E0 E1 HR GA G0 G1 c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Ld & Ed0 & _ & Ed1 & _).
  assert (Hc : cpath_at A a0 a1 rho delta c).
  { intros sigma; destruct (H sigma) as (x & R2 & D2 & P2 & [Ag | (e & N & _)]);
      [right; exists x, (comp_shift sigma d), R2; split; [exact D2 | split; [exact P2 | exact Ag]]
      | left; exists e; exact N]. }
  pose proof (cend false A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA0 E0 G0 Rc Hc) as Ec0.
  pose proof (cend true A a0 a1 rho delta A' a0' a1' rho' delta' _ c Gr Gr' DA1 E1 G1 Rc Hc) as Ec1.
  pose proof (cereg_mono _ Gr) as M; pose proof (cereg_mono _ Gr') as M'.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA0 M M') as (_ & Sy0 & Tr0).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA1 M M') as (_ & Sy1 & Tr1).
  apply HR; split; [exact Rc | split; [exact Rd | split; [| exact (conj Ec0 (conj Ed0 (conj Ec1 Ed1)))]]].
  intros sigma r.
  apply GA; [apply creg_papp, creg_shift, Rc | apply Ld |].
  intros tau.
  destruct (dsubst tau r) as [| | j] eqn:Er.
  1, 2: refine ((fun P => match P with ex_intro _ R' (conj D' P') =>
           ex_intro _ (comp_shift tau (cpapp (comp_shift sigma c) r))
             (ex_intro _ R' (conj D' (conj P' (or_introl _)))) end) _);
    [apply rcof_shift_id, creg_papp, creg_shift, Rc |].
  1: exact (line_end_rel l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ Gr Rc Rd (fun s => eq_refl) Er
              (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M' DA0) (Tr0 _ _ _ Ec0 (Sy0 _ _ Ed0))).
  1: exact (line_end_rel l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ Gr Rc Rd (fun s => eq_refl) Er
              (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M' DA1) (Tr1 _ _ _ Ec1 (Sy1 _ _ Ed1))).
  (* At a stage that sends the dimension to a variable, the line of the
     computation related at [τ ∘ σ], read at the identity stage. *)
  destruct (H (dcomp tau sigma)) as (x & R2 & D2 & P2 & Ag).
  destruct (teq_path_rel l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & ? & ? & DA2 & _ & _ & HP).
  pose proof (cereg_shift (dcomp tau sigma) _ Gr) as Gs1.
  pose proof (cereg_shift tau _ (cereg_shift sigma _ Gr)) as Gs2.
  pose proof (cereg_shift dvar _ Gs1) as Gs3.
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 dvar (dvar j)) Gs3 Gs3) as (Mv & X).
  assert (Ee0 : ceenv (cenv_shift (dcomp tau sigma) rho) (cenv_shift tau (cenv_shift sigma rho)))
    by (apply ceenv_sym, ceenv_shift_comp, Gr).
  assert (Ee : ceenv (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho))
                 (cenv_shift tau (cenv_shift sigma rho)))
    by (intros k; exact (comp_eq_trans _ _ _ (ceenv_shift_dvar _ Gs1 k) (Ee0 k))).
  assert (Es : seq (dscons (dvar j) (dcomp dvar (dcomp (dcomp tau sigma) delta)))
                 (dcomp tau (dscons r (dcomp sigma delta))))
    by (apply (seq_trans _ (dscons (dvar j) (dcomp (dcomp tau sigma) delta)));
        [apply dscons_seq, dcomp_id_l | apply seq_line, Er]).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ P2) as (Rx & _).
  exists (cpapp x (dvar j)), (RA2 dvar (dvar j)); split; [apply Mv; assumption |].
  split.
  { assert (Ed : comp_eq (cpapp (comp_shift dvar (comp_shift (dcomp tau sigma) d)) (dvar j))
                   (comp_shift tau (cpapp (comp_shift sigma d) r))).
    { pose proof (comp_eq_shift_papp tau (comp_shift sigma d) r) as E2; rewrite Er in E2.
      exact (comp_eq_trans _ _ _ (comp_eq_papp _ _ _ (comp_eq_trans _ _ _
               (comp_eq_shift_dvar _ (creg_shift _ _ Rd)) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rd))))
               (comp_eq_sym _ _ E2)). }
    exact (X _ _ _ _ (proj1 (HP _ _ P2) dvar (dvar j)) (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rx)) Ed
             (creg_papp _ _ Rx) (creg_shift _ _ (creg_papp _ _ (creg_shift _ _ Rd)))). }
  destruct Ag as [Ag | (e & N & Nx)].
  - left.
    change (rcof (fun m => vpapp m (c m (dcomp tau sigma)) (dsubst tau r))
                 (fun m => vpapp m (x m dvar) (dvar j))).
    rewrite Er; apply rcof_papp; [intros m m' Hl; apply (proj1 Rc _ _ Hl)
                                 | intros m m' Hl; apply (proj1 Rx _ _ Hl) | exact Ag].
  - right; exists (papp e (dvar j)); split.
    + exact (cneu_line l U U_creg U_ext A a0 a1 _ _ _ _ (comp_shift sigma c) tau r j e
               Gs1 Gs2 (creg_shift _ _ Rc) Er Ee0 (seq_line _ _ _ _ _ Er) N).
    + exact (cneu_line l U U_creg U_ext A a0 a1 _ _ _ _ x dvar (dvar j) j e
               Gs1 Gs2 Rx eq_refl Ee0 (seq_line _ _ _ _ _ Er) Nx).
Qed.

End Path.
