(** The premises of weak glue's [hcom] in C4's completeness model (C4's
    Norm, part (n3d8g5c), docs/plans/c4-norm.md): the tube of the
    [hcom] in [B] that weak glue takes is related to another such tube
    at every later stage and direction where [α ∨ β] holds, and at the
    source [1] to the base, as [ckan_at] asks, given a related fiber
    where [α] holds, related [unglue]s where [β] holds, the [unglue]
    equal to the base where [β] holds, and the fiber's path equal to
    the [unglue] where both hold; these hypotheses hold at every later
    stage where they hold.

    Source: Written here, following C3's NbeKanWhcom.v
    (CartesianCircle), with C4's relations: the lines of [B] are equal
    at a level, the one at which [ckan_at] composes, and C3's
    [cper_shift_comp] (NbeNeUnglue.v), which C4 had not stated, is
    stated here by NbeSemDsubst.v's [cper_eenv]. C3's file follows
    C2's NbeKanWhcom.v (CartesianGlue) and C2's OpenWeakGlue.v
    ([ocomp_wglue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([wglue], p. 448).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanWtube,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.ComGlue, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanWtube.
From Loquat.CartesianUniverses Require Import NbeSemDsubst NbeShiftLaws ComGlue.
Import ListNotations.

(** * Moving a relation between two shifts *)

(** A relation at the stage [τ ∘ s] holds at [s], then [τ]. *)
Lemma cper_shift_comp A rho delta tau s x x' y y' : cereg rho ->
  comp_eq x y -> comp_eq x' y' -> creg y -> creg y' ->
  cper A (cenv_shift (dcomp tau s) rho) (dcomp (dcomp tau s) delta) x x' ->
  cper A (cenv_shift tau (cenv_shift s rho)) (dcomp tau (dcomp s delta)) y y'.
Proof.
  intros G Ex Ex' Ry Ry' P.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ (cereg_shift _ _ G))
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (dcomp_assoc _ _ _)) in P.
  exact (cper_ext _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)) Ex Ex' Ry Ry' P).
Qed.

(** * The hypotheses at every later stage *)

(** What the tube asks: the lines of [B] equal, [α] and [α'] holding
    at the same later stages, the fibers related where [α] holds, the
    [unglue]s related, and equal to the base, where [β] holds, and the
    fiber's path equal to the [unglue] where both hold. *)
Definition wt_hyps (l : nat) (B B' T : ty) (a a' c : cof) (f f' h h' g g' b : tm) (rho rho' : cenv)
  (delta : stage) : Prop :=
  (forall s, cteq l B (cenv_shift s rho) (dcomp s delta) B' (cenv_shift s rho') (dcomp s delta)) /\
  (forall s, Semantics.sat (dcomp s delta) a <-> Semantics.sat (dcomp s delta) a') /\
  (forall s, Semantics.sat (dcomp s delta) a ->
     cper (hfiber T B (equiv_fun f) b) (cenv_shift s rho) (dcomp s delta)
       (ceval h (cenv_shift s rho) (dcomp s delta)) (ceval h' (cenv_shift s rho') (dcomp s delta))) /\
  (forall s, Semantics.sat (dcomp s delta) c ->
     cper B (cenv_shift s rho) (dcomp s delta) (ceval (unglue a f g) (cenv_shift s rho) (dcomp s delta))
       (ceval (unglue a' f' g') (cenv_shift s rho') (dcomp s delta))) /\
  (forall s y, Semantics.sat (dcomp s delta) a -> Semantics.sat (dcomp s delta) c ->
     cper B (cenv_shift s rho) (dcomp s delta)
       (cpapp (csnd (ceval h (cenv_shift s rho) (dcomp s delta))) y)
       (ceval (unglue a f g) (cenv_shift s rho) (dcomp s delta))) /\
  (forall s, Semantics.sat (dcomp s delta) c ->
     cper B (cenv_shift s rho) (dcomp s delta) (ceval (unglue a f g) (cenv_shift s rho) (dcomp s delta))
       (ceval b (cenv_shift s rho) (dcomp s delta))).

(** They hold at every later stage where they hold. *)
Lemma wt_hyps_shift l B B' T a a' c f f' h h' g g' b rho rho' delta sigma :
  cereg rho -> cereg rho' -> wt_hyps l B B' T a a' c f f' h h' g g' b rho rho' delta ->
  wt_hyps l B B' T a a' c f f' h h' g g' b (cenv_shift sigma rho) (cenv_shift sigma rho')
    (dcomp sigma delta).
Proof.
  intros G G' (HB & Ea & Hh & Hu & Hpu & Hu1).
  assert (L : forall s e, Semantics.sat (dcomp s (dcomp sigma delta)) e <->
                Semantics.sat (dcomp (dcomp s sigma) delta) e)
    by (intros; apply Semantics.sat_ext; intros n; symmetry; apply dcomp_assoc).
  assert (RE : forall s E t, cereg E ->
    creg (ceval t (cenv_shift s (cenv_shift sigma E)) (dcomp s (dcomp sigma delta))))
    by (intros; apply creg_eval, cereg_shift, cereg_shift; assumption).
  assert (E2 : forall t E s, cereg E -> comp_eq
    (ceval t (cenv_shift (dcomp s sigma) E) (dcomp (dcomp s sigma) delta))
    (ceval t (cenv_shift s (cenv_shift sigma E)) (dcomp s (dcomp sigma delta))))
    by (intros; apply comp_eq_eval2; assumption).
  split; [| split; [| split; [| split; [| split]]]].
  - intros s.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (cereg_shift _ _ (cereg_shift _ _ G)) (cereg_shift _ _ (cereg_shift _ _ G'))
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (dcomp_assoc _ _ _)
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) (dcomp_assoc _ _ _) (HB (dcomp s sigma))).
  - intros s; rewrite (L s a), (L s a'); apply Ea.
  - intros s Ha; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (E2 _ _ _ G) (E2 _ _ _ G')
      (RE _ _ _ G) (RE _ _ _ G') (Hh _ (proj1 (L _ _) Ha))).
  - intros s Hc; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (E2 _ _ _ G) (E2 _ _ _ G')
      (RE _ _ _ G) (RE _ _ _ G') (Hu _ (proj1 (L _ _) Hc))).
  - intros s y Ha Hc; refine (cper_shift_comp _ _ _ _ _ _ _ _ _ G _ (E2 _ _ _ G) _ (RE _ _ _ G)
      (Hpu _ y (proj1 (L _ _) Ha) (proj1 (L _ _) Hc)));
      [apply comp_eq_papp, comp_eq_snd, E2, G | apply creg_papp, creg_snd, RE, G].
  - intros s Hc; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (E2 _ _ _ G) (E2 _ _ _ G)
      (RE _ _ _ G) (RE _ _ _ G) (Hu1 _ (proj1 (L _ _) Hc))).
Qed.

(** * The premises of the [hcom] *)

(** Weak glue's tube satisfies the premises of [ckan_at] at [B]: where
    [α ∨ β] holds, it is related to the other tube at every later
    stage and direction, and at the source [1] to the base. *)
Theorem wglue_tube_prem l B B' T a a' c c' f f' h h' g g' b rho rho' delta :
  cereg rho -> cereg rho' -> wt_hyps l B B' T a a' c f f' h h' g g' b rho rho' delta ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) (cor a c) ->
     cper (ty_dshift B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube (wglue_tube a f h c g) rho delta sigma x)
       (ctube (wglue_tube a' f' h' c' g') rho' delta sigma x)) /\
  (forall sigma, Semantics.sat (dcomp sigma delta) (cor a c) ->
     cper (ty_dshift B) (cenv_shift sigma rho)
       (dscons (dsubst (dcomp sigma delta) d1) (dcomp sigma delta))
       (ctube (wglue_tube a f h c g) rho delta sigma (dsubst (dcomp sigma delta) d1))
       (comp_shift sigma (ceval b rho delta))).
Proof.
  intros G G' H.
  assert (W : forall sigma, let E := cenv_shift sigma rho in let D := dcomp sigma delta in
    cereg E /\ cereg (cenv_shift sigma rho') /\ wt_hyps l B B' T a a' c f f' h h' g g' b E
      (cenv_shift sigma rho') D)
    by (intros sigma; split; [apply cereg_shift, G | split; [apply cereg_shift, G' |
          exact (wt_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' H)]]).
  (* the fiber's paths, from its parts *)
  assert (Parts : forall E E' D, cereg E -> wt_hyps l B B' T a a' c f f' h h' g g' b E E' D ->
    (forall s y, Semantics.sat (dcomp s D) a ->
       cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) y)
         (cpapp (csnd (ceval h' (cenv_shift s E') (dcomp s D))) y)) /\
    (forall s, Semantics.sat (dcomp s D) a ->
       cper B (cenv_shift s E) (dcomp s D) (cpapp (csnd (ceval h (cenv_shift s E) (dcomp s D))) d1)
         (ceval b (cenv_shift s E) (dcomp s D)))).
  { intros E E' D GE (_ & _ & Hh & _); split.
    - intros s y Ha.
      exact (proj1 (proj2 (cper_hfiber_parts _ _ _ _ _ _ _ _ (cereg_shift s _ GE) (Hh s Ha))) y).
    - intros s Ha; exact (proj1 (proj2 (proj2 (proj2 (proj2
        (cper_hfiber_parts _ _ _ _ _ _ _ _ (cereg_shift s _ GE) (Hh s Ha))))))). }
  split.
  - intros sigma x Hs; destruct (W sigma) as (GS & GS' & HW); unfold ctube.
    destruct (Parts _ _ _ GS HW) as (Hp & _); destruct HW as (_ & Ea & _ & Hu & Hpu & _).
    exact (wglue_tube_rel B a a' c c' f f' h h' g g' _ _ _ GS GS' Ea Hp Hu Hpu x Hs).
  - intros sigma Hs; destruct (W sigma) as (GS & GS' & HW); unfold ctube; cbn [dsubst].
    apply (cper_r_eq _ _ _ _ (ceval b (cenv_shift sigma rho) (dcomp sigma delta)));
      [exact GS | apply creg_shift, creg_eval, G | apply comp_eq_sym, comp_eq_shift_eval, G |].
    destruct (Parts _ _ _ GS HW) as (_ & Hp1); destruct HW as (_ & _ & _ & _ & _ & Hu1).
    exact (wglue_tube_src B a c f h g b _ _ GS Hp1 Hu1 Hs).
Qed.
