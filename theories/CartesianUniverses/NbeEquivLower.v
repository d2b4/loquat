(** The types of equivalences at the level of their parts in C4's
    completeness model (C4's Norm, part (n3d8h2c1b1),
    docs/plans/c4-norm.md): a derivation from [equiv T B] at any level
    is one at a level [j] at which [T] and [B] are equal to themselves
    under every renaming and shift ([tself_equiv_lower]), and [equiv T
    B] is then equal to [equiv T' B'] at [j] where [T], [T'] and [B],
    [B'] are, under every renaming and shift ([cteq_equiv_parts]).
    [teq_glue]'s clause at the equivalences asks the derivation at the
    Glue type's level, the larger of [T]'s and [B]'s, while the typing
    gives [equiv T B] equal to itself at a level of its own.

    Source: Written here. The types of equivalences are lowered layer
    by layer as NbeAbsEquiv.v moves them, with NbeLower.v's lowering
    at the formers, and equal from their parts' by NbeAbsEquiv.v's
    [kmov_equiv]. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeLower, CartesianUniverses.NbeAbsEquiv,
    CartesianUniverses.NbePerSelf, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbePerTrans, CartesianUniverses.Equivalences.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeLower NbeAbsEquiv.
From Loquat.CartesianUniverses Require Import NbePerSelf NbePerLaws NbePerTrans Equivalences.

(** * The types of equivalences *)

Lemma klowr_contractible l j X F d : cereg F -> klowr l j X F d -> klowr l j (contractible X) F d.
Proof.
  intros GF H; unfold contractible; apply klowr_sigma; [exact GF | exact H |].
  assert (K : forall F d, cereg F -> klowr l j X F d -> forall a, creg a ->
    klowr l j (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0))) (ccons a F) d).
  { intros F0 d0 GF0 H0 a Ha; apply klowr_pi; [regd | apply klowr_ren; [regd | exact H0] |].
    split; [intros b Hb | intros xi sigma b Hb]; (apply klowr_path; [regd |]);
      (apply klowr_ren; [regd |]); (apply klowr_ren; [regd |]).
    - exact H0.
    - exact (klowr_kripke l j _ _ _ xi sigma GF0 H0). }
  split; [intros a Ha | intros xi sigma a Ha]; (apply K; [regd | | exact Ha]).
  - exact H.
  - exact (klowr_kripke l j _ _ _ xi sigma GF H).
Qed.

Lemma klowr_hfiber l j T B f b F d : cereg F -> klowr l j T F d -> klowr l j B F d ->
  klowr l j (hfiber T B f b) F d.
Proof.
  intros GF HT HB; unfold hfiber; apply klowr_sigma; [exact GF | exact HT |].
  split; [intros a Ha | intros xi sigma a Ha]; (apply klowr_path; [regd |]); (apply klowr_ren; [regd |]).
  - exact HB.
  - exact (klowr_kripke l j _ _ _ xi sigma GF HB).
Qed.

Theorem klowr_equiv l j T B F d : cereg F -> klowr l j T F d -> klowr l j B F d ->
  klowr l j (equiv T B) F d.
Proof.
  assert (R : forall F d, cereg F -> klowr l j T F d -> klowr l j B F d -> forall f, creg f ->
    klowr l j (TPi (ty_ren S B) (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B))
                                                (var 1) (var 0)))) (ccons f F) d).
  { intros F0 d0 GF HT HB f Hf; apply klowr_pi; [regd | apply klowr_ren; [regd | exact HB] |].
    split; [intros b Hb | intros xi sigma b Hb]; (apply klowr_contractible; [regd |]);
      (apply klowr_hfiber; [regd | |]); (apply klowr_ren; [regd |]); (apply klowr_ren; [regd |]).
    - exact HT.
    - exact HB.
    - exact (klowr_kripke l j _ _ _ xi sigma GF HT).
    - exact (klowr_kripke l j _ _ _ xi sigma GF HB). }
  intros GF HT HB; unfold equiv; apply klowr_sigma; [exact GF | |].
  - apply klowr_pi; [exact GF | exact HT | apply klfam_wk; assumption].
  - split; [intros f Hf | intros xi sigma f Hf]; (apply R; [regd | | | exact Hf]).
    + exact HT.
    + exact HB.
    + exact (klowr_kripke l j _ _ _ xi sigma GF HT).
    + exact (klowr_kripke l j _ _ _ xi sigma GF HB).
Qed.

(** [equiv T B] equal to itself at any level is so at a level at which
    [T] and [B] are, under every renaming and shift. *)
Corollary tself_equiv_lower l j T B F d : cereg F ->
  tself j T F d -> (forall xi sigma, tself j T (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)) ->
  tself j B F d -> (forall xi sigma, tself j B (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)) ->
  tself l (equiv T B) F d -> tself j (equiv T B) F d.
Proof.
  intros GF T0 Ts B0 Bs (R0 & D); exists R0.
  exact (proj1 (klowr_equiv l j T B F d GF (klowr_self l j T F d GF T0 Ts) (klowr_self l j B F d GF B0 Bs))
           _ _ _ _ GF D).
Qed.

(** * Equal from their parts *)

(** A closure equal to another takes its derivations. *)
Lemma amov_of_teq l T rho d T' rho' d' R : cereg rho -> cereg rho' ->
  teq l T rho d T' rho' d' R -> amov l T' rho' d' T rho d.
Proof.
  intros G G' D Y rY dY R1 GY D1.
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ G) (cereg_mono _ G'))) as Ds.
  pose proof (teq_trans_lvl _ _ _ _ _ _ _ _ Ds (cereg_mono _ G') (cereg_mono _ G) _ _ _ _ D1
                (cereg_mono _ GY)) as D2.
  exact (teq_releq _ _ _ _ _ _ _ _ _ D2 R1 (releq_sym _ _ (rel_l _ _ _ _ _ _ _ _ _ _ _ _ _ G GY D D1))).
Qed.

Lemma kmov_of_cteq l T T' F F' d : cereg F -> cereg F' ->
  cteq l T F d T' F' d ->
  (forall xi sigma, cteq l T (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)
                      T' (cenv_ren xi (cenv_shift sigma F')) (dcomp sigma d)) ->
  kmov l T' T F' F d.
Proof.
  intros GF GF' (R & D) Ds; split; [exact (amov_of_teq _ _ _ _ _ _ _ _ GF GF' D) |].
  intros xi sigma; destruct (Ds xi sigma) as (R1 & D1).
  apply (amov_of_teq _ _ _ _ _ _ _ R1); [reg | reg | exact D1].
Qed.

(** [equiv T B] equal to itself at [j] is equal to [equiv T' B'] where
    [T], [T'] and [B], [B'] are, under every renaming and shift. *)
Theorem cteq_equiv_parts j T B T' B' F F' d : cereg F -> cereg F' ->
  cteq j T F d T' F' d ->
  (forall xi sigma, cteq j T (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)
                      T' (cenv_ren xi (cenv_shift sigma F')) (dcomp sigma d)) ->
  cteq j B F d B' F' d ->
  (forall xi sigma, cteq j B (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)
                      B' (cenv_ren xi (cenv_shift sigma F')) (dcomp sigma d)) ->
  tself j (equiv T B) F d -> cteq j (equiv T B) F d (equiv T' B') F' d.
Proof.
  intros GF GF' T0 Ts B0 Bs (R0 & D); exists R0.
  pose proof (proj1 (kmov_equiv j T' B' T B F' F d GF' GF (kmov_of_cteq _ _ _ _ _ _ GF GF' T0 Ts)
                       (kmov_of_cteq _ _ _ _ _ _ GF GF' B0 Bs)) _ _ _ _ GF D) as D'.
  exact (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D' (cereg_mono _ GF') (cereg_mono _ GF))).
Qed.
