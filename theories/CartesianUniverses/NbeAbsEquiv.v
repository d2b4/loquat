(** Derivations moved to another left closure at the types of
    equivalences in C4's completeness model (C4's Norm, part
    (n3d8h2c1a2), docs/plans/c4-norm.md): [equiv X1 X2] under [E]
    takes the derivations of [equiv T B] under [ρ] where [X1] takes
    those of [T] and [X2] those of [B] under every renaming and shift
    of the environments ([kmov], NbeAbsKripke.v). The type of
    equivalences renames its parts under its binders and weakens a
    path's line by a dimension, which change the closures the parts
    compute to, so its parts are moved by similarity, which [teq]
    carries for every derivation. NbeAbsMove.v's [teq_abs] moves the
    clause of [teq_glue] at the equivalences with it.

    Source: Written here, following the definitions of [contractible],
    [hfiber] and [equiv] (Equivalences.v), layer by layer, with the
    moves of NbeAbsKripke.v. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAbsKripke, CartesianUniverses.Equivalences.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeAbsKripke.
From Loquat.CartesianUniverses Require Import Equivalences.

(** * The types of equivalences *)

Lemma kmov_contractible l X B F G d : cereg F -> cereg G -> kmov l X B F G d ->
  kmov l (contractible X) (contractible B) F G d.
Proof.
  assert (K : forall F G d, cereg F -> cereg G -> kmov l X B F G d -> forall a, creg a ->
    kmov l (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0)))
      (TPi (ty_ren S B) (TPath (ty_dshift (ty_ren S (ty_ren S B))) (var 1) (var 0)))
      (ccons a F) (ccons a G) d).
  { intros F0 G0 d0 GF GG H a Ha.
    apply kmov_pi; [regd | regd | apply kmov_ren; [regd | regd | exact H] |]; split.
    - intros y Hy; apply kmov_path; [regd | regd | | apply kcof_var; [regd | regd | reflexivity]
                                   | apply kcof_var; [regd | regd | reflexivity]].
      apply kmov_ren; [regd | regd |]; apply kmov_ren; [regd | regd | exact H].
    - intros xi sigma y Hy; apply kmov_path; [regd | regd | | apply kcof_var; [regd | regd | reflexivity]
                                            | apply kcof_var; [regd | regd | reflexivity]].
      apply kmov_ren; [regd | regd |]; apply kmov_ren; [regd | regd |].
      exact (kmov_kripke l _ _ _ _ _ xi sigma GF GG H). }
  intros GF GG H; unfold contractible.
  apply kmov_sigma; [exact GF | exact GG | exact H | split].
  - apply K; assumption.
  - intros xi sigma; apply K; [regd | regd | apply kmov_kripke; assumption].
Qed.

Lemma kmov_hfiber l X1 X2 T B F G d : cereg F -> cereg G -> F 0 = G 0 -> F 1 = G 1 ->
  kmov l X1 T (fun k => F (S (S k))) (fun k => G (S (S k))) d ->
  kmov l X2 B (fun k => F (S (S k))) (fun k => G (S (S k))) d ->
  kmov l (hfiber (ty_ren S (ty_ren S X1)) (ty_ren S (ty_ren S X2)) (var 1) (var 0))
    (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)) F G d.
Proof.
  assert (Q : forall F G d, cereg F -> cereg G -> F 0 = G 0 -> F 1 = G 1 ->
    kmov l X2 B (fun k => F (S (S k))) (fun k => G (S (S k))) d -> forall t, creg t ->
    kmov l (TPath (ty_dshift (ty_ren S (ty_ren S (ty_ren S X2)))) (app (tm_ren S (var 1)) (var 0))
              (tm_ren S (var 0)))
      (TPath (ty_dshift (ty_ren S (ty_ren S (ty_ren S B)))) (app (tm_ren S (var 1)) (var 0))
         (tm_ren S (var 0)))
      (ccons t F) (ccons t G) d).
  { intros F0 G0 d0 GF GG E0 E1 H t Ht.
    change (app (tm_ren S (var 1)) (var 0)) with (app (var 2) (var 0)).
    change (tm_ren S (var 0)) with (var 1).
    apply kmov_path; [regd | regd | | apply kcof_app; [regd | regd | exact E1 | reflexivity]
                     | apply kcof_var; [regd | regd | exact E0]].
    apply kmov_ren; [regd | regd |]; apply kmov_ren; [regd | regd |]; apply kmov_ren; [regd | regd | exact H]. }
  intros GF GG E0 E1 H1 H2; unfold hfiber.
  apply kmov_sigma; [exact GF | exact GG | | split].
  - apply kmov_ren; [regd | regd |]; apply kmov_ren; [regd | regd | exact H1].
  - apply Q; assumption.
  - intros xi sigma; apply Q; [regd | regd | cbv [cenv_ren cenv_shift]; rewrite E0; reflexivity
                              | cbv [cenv_ren cenv_shift]; rewrite E1; reflexivity |].
    assert (G1 : cereg (fun k => F (S (S k)))) by (intros k; apply GF).
    assert (G2 : cereg (fun k => G (S (S k)))) by (intros k; apply GG).
    exact (kmov_kripke l _ _ _ _ _ xi sigma G1 G2 H2).
Qed.

(** The types of equivalences, their parts moved under every renaming
    and shift. *)
Theorem kmov_equiv l X1 X2 T B F G d : cereg F -> cereg G ->
  kmov l X1 T F G d -> kmov l X2 B F G d -> kmov l (equiv X1 X2) (equiv T B) F G d.
Proof.
  assert (R : forall F G d, cereg F -> cereg G -> kmov l X1 T F G d -> kmov l X2 B F G d ->
    forall f, creg f ->
    kmov l (TPi (ty_ren S X2) (contractible (hfiber (ty_ren S (ty_ren S X1)) (ty_ren S (ty_ren S X2))
                                                (var 1) (var 0))))
      (TPi (ty_ren S B) (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B))
                                         (var 1) (var 0))))
      (ccons f F) (ccons f G) d).
  { intros F0 G0 d0 GF GG H1 H2 f Hf.
    apply kmov_pi; [regd | regd | apply kmov_ren; [regd | regd | exact H2] | split].
    - intros b Hb; apply kmov_contractible; [regd | regd |].
      apply kmov_hfiber; [regd | regd | reflexivity | reflexivity | exact H1 | exact H2].
    - intros xi sigma b Hb; apply kmov_contractible; [regd | regd |].
      apply kmov_hfiber; [regd | regd | reflexivity | reflexivity | |].
      + exact (kmov_kripke l _ _ _ _ _ xi sigma GF GG H1).
      + exact (kmov_kripke l _ _ _ _ _ xi sigma GF GG H2). }
  intros GF GG H1 H2; unfold equiv.
  apply kmov_sigma; [exact GF | exact GG | | split].
  - apply kmov_pi; [exact GF | exact GG | exact H1 | split].
    + intros a Ha; apply kmov_ren; [regd | regd | exact H2].
    + intros xi sigma a Ha; apply kmov_ren; [regd | regd | exact (kmov_kripke l _ _ _ _ _ xi sigma GF GG H2)].
  - apply R; assumption.
  - intros xi sigma; apply R; [regd | regd | apply kmov_kripke; assumption | apply kmov_kripke; assumption].
Qed.

Corollary amov_equiv l X1 X2 T B F G d : cereg F -> cereg G ->
  kmov l X1 T F G d -> kmov l X2 B F G d -> amov l (equiv X1 X2) F d (equiv T B) G d.
Proof. intros GF GG H1 H2; exact (proj1 (kmov_equiv l X1 X2 T B F G d GF GG H1 H2)). Qed.
