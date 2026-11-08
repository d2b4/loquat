(** The identity element of C5's singleton contractibility: the paper's
    line in [y] as a term of the identity type from its value at [y = 0]
    to [a1], constant on [x = 0 ∨ α], for a path [p] from [a0] to [a1]
    constant under [α] ([ScontrData.v]).

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16, p. 454 (the definition of [scontr] and
    its [s]).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export ScontrLine.

(** * The paper's path inside the identity type *)

Lemma tm_dsubst1_scontr_line r A a p :
  tm_dsubst1 r (scontr_line A a p) = sgen_line (ty_dshift A) (dvar 0) r (cshift a) (tm_dshift p).
Proof. unfold scontr_line; now rewrite sgen_line_y_sub. Qed.

Lemma plam_scontr_line_typed psi Gamma A a0 a1 a p :
  sdata psi Gamma A a0 a1 a p ->
  has_ty (cshift_ctx psi) (dshift_ctx Gamma) (plam (scontr_line A a p))
    (TPath (ty_dshift (ty_dshift A)) (tm_dsubst1 d0 (scontr_line A a p)) (tm_dshift a1)).
Proof.
  intros D; pose proof (sdata_shift _ _ _ _ _ _ _ D) as D1.
  pose proof (sdata_shift _ _ _ _ _ _ _ D1) as D2.
  apply T_plam.
  - exact (proj1 D2).
  - exact (sgen_line_typed _ _ _ _ _ _ _ _ _ D2).
  - rewrite ty_dsubst1_shift; apply Typing.E_refl; rewrite tm_dsubst1_scontr_line.
    exact (sgen_line_typed _ _ _ _ _ _ _ _ _ D1).
  - rewrite ty_dsubst1_shift, tm_dsubst1_scontr_line.
    exact (E_trans _ _ _ _ _ _ (sgen_line_y1 _ _ _ _ _ _ _ _ D1) (sdata_end1 _ _ _ _ _ _ _ D1)).
Qed.

Lemma tm_dshift_sgen_u A a p :
  tm_dshift (sgen_line (ty_dshift A) (dvar 0) d0 (cshift a) (tm_dshift p))
  = sgen_line (ty_dshift (ty_dshift A)) (dvar 1) d0 (cshift (cshift a)) (tm_dshift (tm_dshift p)).
Proof. unfold tm_dshift at 1; now rewrite tm_dsubst_sgen_line. Qed.

(** On [x = 0 ∨ α], the path is constant in [y]. *)
Lemma plam_scontr_line_eq psi Gamma A a0 a1 a p :
  sdata psi Gamma A a0 a1 a p ->
  tm_eq (cor (ceq (dvar 0) d0) (cshift a) :: cshift_ctx psi) (dshift_ctx Gamma)
    (plam (scontr_line A a p)) (plam (tm_dshift (tm_dsubst1 d0 (scontr_line A a p))))
    (TPath (ty_dshift (ty_dshift A)) (tm_dsubst1 d0 (scontr_line A a p)) (tm_dshift a1)).
Proof.
  intros D; pose proof (sdata_shift _ _ _ _ _ _ _ D) as D1.
  pose proof (sdata_shift _ _ _ _ _ _ _ D1) as D2.
  pose proof (plam_scontr_line_typed _ _ _ _ _ _ _ D) as Hp.
  apply E_plam; [exact (has_ty_cof_weaken _ _ _ _ _ Hp) |].
  (* On [x = 0 ∨ α], the line is constant in [y]. *)
  set (c := cor (ceq (dvar 0) d0) (cshift a)).
  set (psi2 := cshift c :: cshift_ctx (cshift_ctx psi)).
  fold (cshift_ctx (c :: cshift_ctx psi)) psi2.
  rewrite tm_dsubst1_scontr_line; unfold scontr_line.
  change (tm_eq psi2 (dshift_ctx (dshift_ctx Gamma))
    (sgen_line (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0) (cshift (cshift a))
       (tm_dshift (tm_dshift p)))
    (tm_dshift (sgen_line (ty_dshift A) (dvar 0) d0 (cshift a) (tm_dshift p)))
    (ty_dshift (ty_dshift A))).
  rewrite tm_dshift_sgen_u.
  assert (HD2 : forall q, incl (cshift_ctx (cshift_ctx psi)) q ->
    sdata q (dshift_ctx (dshift_ctx Gamma)) (ty_dshift (ty_dshift A))
      (tm_dshift (tm_dshift a0)) (tm_dshift (tm_dshift a1)) (cshift (cshift a))
      (tm_dshift (tm_dshift p)))
    by (intros q Hq; exact (sdata_incl _ _ _ _ _ _ _ _ D2 Hq)).
  assert (HDp : sdata psi2 (dshift_ctx (dshift_ctx Gamma)) (ty_dshift (ty_dshift A))
      (tm_dshift (tm_dshift a0)) (tm_dshift (tm_dshift a1)) (cshift (cshift a))
      (tm_dshift (tm_dshift p)))
    by (apply HD2; intros z Hz; now right).
  apply (tm_eq_or _ _ (ceq (dvar 1) d0) (cshift (cshift a)));
    [apply E_hyp; now left | exact (proj1 HDp)
    | exact (sgen_line_typed _ _ _ _ _ _ _ _ _ HDp) | exact (sgen_line_typed _ _ _ _ _ _ _ _ _ HDp)
    | |].
  - assert (HDq := HD2 (ceq (dvar 1) d0 :: psi2) ltac:(intros z Hz; right; now right)).
    assert (Hx : entails (ceq (dvar 1) d0 :: psi2) (ceq (dvar 1) d0)) by (apply E_hyp; now left).
    exact (E_trans _ _ _ _ _ _ (sgen_line_x0 _ _ _ _ _ _ _ _ _ HDq Hx)
      (E_sym _ _ _ _ _ (sgen_line_x0 _ _ _ _ _ _ _ _ _ HDq Hx))).
  - assert (HDq := HD2 (cshift (cshift a) :: psi2) ltac:(intros z Hz; right; now right)).
    assert (Hx : entails (cshift (cshift a) :: psi2) (cshift (cshift a))) by (apply E_hyp; now left).
    exact (E_trans _ _ _ _ _ _ (sgen_line_cof _ _ _ _ _ _ _ _ _ HDq Hx)
      (E_sym _ _ _ _ _ (sgen_line_cof _ _ _ _ _ _ _ _ _ HDq Hx))).
Qed.

Lemma idpair_scontr_line_typed psi Gamma A a0 a1 a p :
  sdata psi Gamma A a0 a1 a p ->
  has_ty (cshift_ctx psi) (dshift_ctx Gamma)
    (idpair (cor (ceq (dvar 0) d0) (cshift a)) (plam (scontr_line A a p)))
    (TId (ty_dshift A) (tm_dsubst1 d0 (scontr_line A a p)) (tm_dshift a1)).
Proof.
  intros D; pose proof (sdata_shift _ _ _ _ _ _ _ D) as D1.
  pose proof (plam_scontr_line_typed _ _ _ _ _ _ _ D) as Hp.
  assert (HU : has_ty (cshift_ctx psi) (dshift_ctx Gamma) (tm_dsubst1 d0 (scontr_line A a p))
    (ty_dshift A))
    by (rewrite tm_dsubst1_scontr_line; exact (sgen_line_typed _ _ _ _ _ _ _ _ _ D1)).
  destruct D1 as (HA1 & _ & Ha1 & _).
  apply T_idpair; [now apply W_id | exact Hp | exact (plam_scontr_line_eq _ _ _ _ _ _ _ D)].
Qed.
