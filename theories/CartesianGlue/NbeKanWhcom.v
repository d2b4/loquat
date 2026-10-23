(** The premises of weak glue's [hcom] in C2's completeness model:
    the tube of the [hcom] in [B] that weak glue takes is related to
    another such tube at every later stage and direction where
    [α ∨ β] holds, and at the source [1] to the base, as [ckan_at]
    asks, given a related fiber where [α] holds, related [unglue]s
    where [β] holds, the [unglue] equal to the base where [β] holds,
    and the fiber's path equal to the [unglue] where both hold.

    Source: Written here, following C2's OpenWeakGlue.v
    ([ocomp_wglue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([wglue], p. 448).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKanWtube, CartesianGlue.NbeLineStage,
    CartesianGlue.NbeSubst, CartesianGlue.NbePerShiftGlue,
    CartesianGlue.NbeNeUnglue, CartesianGlue.ComGlue, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export NbeKanWtube.
From Loquat.CartesianGlue Require Import NbeLineStage NbeSubst NbePerShiftGlue NbeNeUnglue
  ComGlue.
Import ListNotations.

(** Weak glue's tube satisfies the premises of [ckan_at] at [B]: where
    [α ∨ β] holds, it is related to the other tube at every later
    stage and direction, and at the source [1] to the base. *)
Theorem wglue_tube_prem B B' T a a' c c' f f' h h' g g' b rho rho' delta :
  cereg rho -> cereg rho' ->
  (forall s, cteq B (cenv_shift s rho) (dcomp s delta) B' (cenv_shift s rho') (dcomp s delta)) ->
  (forall s, Semantics.sat (dcomp s delta) a <-> Semantics.sat (dcomp s delta) a') ->
  (forall s, Semantics.sat (dcomp s delta) a ->
     cper (hfiber T B (equiv_fun f) b) (cenv_shift s rho) (dcomp s delta)
       (ceval h (cenv_shift s rho) (dcomp s delta)) (ceval h' (cenv_shift s rho') (dcomp s delta))) ->
  (forall s, Semantics.sat (dcomp s delta) c ->
     cper B (cenv_shift s rho) (dcomp s delta) (ceval (unglue a f g) (cenv_shift s rho) (dcomp s delta))
       (ceval (unglue a' f' g') (cenv_shift s rho') (dcomp s delta))) ->
  (forall s y, Semantics.sat (dcomp s delta) a -> Semantics.sat (dcomp s delta) c ->
     cper B (cenv_shift s rho) (dcomp s delta)
       (cpapp (csnd (ceval h (cenv_shift s rho) (dcomp s delta))) y)
       (ceval (unglue a f g) (cenv_shift s rho) (dcomp s delta))) ->
  (forall s, Semantics.sat (dcomp s delta) c ->
     cper B (cenv_shift s rho) (dcomp s delta) (ceval (unglue a f g) (cenv_shift s rho) (dcomp s delta))
       (ceval b (cenv_shift s rho) (dcomp s delta))) ->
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
  intros G G' HB Ea Hh Hu Hpu Hu1.
  (* the fiber's paths, from its parts *)
  assert (Hp : forall s y, Semantics.sat (dcomp s delta) a ->
    cper B (cenv_shift s rho) (dcomp s delta)
      (cpapp (csnd (ceval h (cenv_shift s rho) (dcomp s delta))) y)
      (cpapp (csnd (ceval h' (cenv_shift s rho') (dcomp s delta))) y))
    by (intros s y Ha;
        exact (proj1 (proj2 (cper_hfiber_parts _ _ _ _ _ _ _ _ (cereg_shift s _ G) (Hh s Ha))) y)).
  assert (Hp1 : forall s, Semantics.sat (dcomp s delta) a ->
    cper B (cenv_shift s rho) (dcomp s delta)
      (cpapp (csnd (ceval h (cenv_shift s rho) (dcomp s delta))) d1)
      (ceval b (cenv_shift s rho) (dcomp s delta)))
    by (intros s Ha; exact (proj1 (proj2 (proj2 (proj2 (proj2
          (cper_hfiber_parts _ _ _ _ _ _ _ _ (cereg_shift s _ G) (Hh s Ha)))))))).
  (* the moves from [s ∘ σ] to [σ], then [s] *)
  assert (GS : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  assert (GS' : forall sigma, cereg (cenv_shift sigma rho')) by (intros; apply cereg_shift, G').
  assert (L : forall sigma s e, Semantics.sat (dcomp s (dcomp sigma delta)) e <->
                Semantics.sat (dcomp (dcomp s sigma) delta) e)
    by (intros; apply Semantics.sat_ext; intros n; symmetry; apply dcomp_assoc).
  assert (HB2 : forall sigma s, cteq B (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))
                  B' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta))).
  { intros sigma s.
    exact (cteq_ext _ _ _ _ _ _ _ _ _ _ (GS _) (cereg_shift _ _ (GS _)) (GS' _)
      (cereg_shift _ _ (GS' _)) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (dcomp_assoc _ _ _)
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) (dcomp_assoc _ _ _) (HB (dcomp s sigma))). }
  assert (RP : forall sigma s E t y, cereg E ->
    creg (cpapp (csnd (ceval t (cenv_shift s (cenv_shift sigma E)) (dcomp s (dcomp sigma delta)))) y))
    by (intros; apply creg_papp, creg_snd, creg_eval, cereg_shift, cereg_shift; assumption).
  assert (RE : forall sigma s E t, cereg E ->
    creg (ceval t (cenv_shift s (cenv_shift sigma E)) (dcomp s (dcomp sigma delta))))
    by (intros; apply creg_eval, cereg_shift, cereg_shift; assumption).
  assert (EP : forall t E sigma s y, cereg E ->
    comp_eq (cpapp (csnd (ceval t (cenv_shift (dcomp s sigma) E) (dcomp (dcomp s sigma) delta))) y)
      (cpapp (csnd (ceval t (cenv_shift s (cenv_shift sigma E)) (dcomp s (dcomp sigma delta)))) y))
    by (intros; apply comp_eq_papp, comp_eq_snd, comp_eq_eval2; assumption).
  split.
  - intros sigma x Hs; unfold ctube.
    apply (wglue_tube_rel B B' a a' c c' f f' h h' g g' _ _ _ (GS sigma) (GS' sigma) (HB2 sigma));
      [| | | | exact Hs].
    + intros s; rewrite (L sigma s a), (L sigma s a'); apply Ea.
    + intros s y Ha; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (EP _ _ _ _ _ G) (EP _ _ _ _ _ G')
        (RP _ _ _ _ _ G) (RP _ _ _ _ _ G') (Hp _ y (proj1 (L _ _ _) Ha))).
    + intros s Hc; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (comp_eq_eval2 _ _ _ _ _ G)
        (comp_eq_eval2 _ _ _ _ _ G') (RE _ _ _ _ G) (RE _ _ _ _ G') (Hu _ (proj1 (L _ _ _) Hc))).
    + intros s y Ha Hc; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (EP _ _ _ _ _ G)
        (comp_eq_eval2 _ _ _ _ _ G) (RP _ _ _ _ _ G) (RE _ _ _ _ G)
        (Hpu _ y (proj1 (L _ _ _) Ha) (proj1 (L _ _ _) Hc))).
  - intros sigma Hs; unfold ctube; cbn [dsubst].
    apply (cper_r_eq _ _ _ _ (ceval b (cenv_shift sigma rho) (dcomp sigma delta)));
      [apply GS | apply creg_shift, creg_eval, G | apply comp_eq_sym, comp_eq_eval_shift, G |].
    apply (wglue_tube_src B B' a c f h g b _ _ _ (GS sigma) (GS' sigma) (HB2 sigma)); [| | exact Hs].
    + intros s Ha; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (EP _ _ _ _ _ G)
        (comp_eq_eval2 _ _ _ _ _ G) (RP _ _ _ _ _ G) (RE _ _ _ _ G) (Hp1 _ (proj1 (L _ _ _) Ha))).
    + intros s Hc; exact (cper_shift_comp _ _ _ _ _ _ _ _ _ G (comp_eq_eval2 _ _ _ _ _ G)
        (comp_eq_eval2 _ _ _ _ _ G) (RE _ _ _ _ G) (RE _ _ _ _ G) (Hu1 _ (proj1 (L _ _ _) Hc))).
Qed.
