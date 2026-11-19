(** The typing of the paper's singleton contractibility in C5: the path
    [scontr_path] from [(a1, refl_{a1})] to [(a0, (α, p))] in the
    singleton type [S(a1)], for a path [p] from [a0] to [a1] constant
    under [α] ([ScontrData.v]).

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16, p. 454 (the definition of [scontr] and
    its [s]).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export ScontrIdentity.
From Loquat.CartesianTarget Require Import IdentityTyping Inversion.
Import ListNotations.

(** * The path in the singleton type *)

(** The body of [scontr_path] at [x := r]. *)
Lemma tm_dsubst1_scontr_second r A a p :
  tm_dsubst1 r (idpair (cor (ceq (dvar 0) d0) (cshift a)) (plam (scontr_line A a p)))
  = idpair (cor (ceq r d0) a)
      (plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p))).
Proof.
  pose proof (csubst1_shift r a) as Ec; unfold csubst1 in Ec.
  unfold tm_dsubst1; cbn [tm_dsubst csubst].
  rewrite Ec; unfold scontr_line; rewrite sgen_line_x_sub; reflexivity.
Qed.

Lemma tm_dsubst1_sgen_first r A a p :
  tm_dsubst1 r (sgen_line (ty_dshift A) (dvar 0) d0 (cshift a) (tm_dshift p))
  = sgen_line A r d0 a p.
Proof.
  pose proof (ty_dsubst1_shift r A) as Ea; pose proof (tm_dsubst1_shift r p) as Ep;
    pose proof (csubst1_shift r a) as Ec.
  unfold ty_dsubst1 in Ea; unfold tm_dsubst1 in Ep |- *; unfold csubst1 in Ec.
  rewrite tm_dsubst_sgen_line, Ea, Ep, Ec; reflexivity.
Qed.

Lemma ty_dsubst1_idline r A U a1 :
  ty_dsubst1 r (TId (ty_dshift A) U (tm_dshift a1)) = TId A (tm_dsubst1 r U) a1.
Proof.
  pose proof (ty_dsubst1_shift r A) as Ea; pose proof (tm_dsubst1_shift r a1) as Ep.
  unfold ty_dsubst1 in Ea |- *; unfold tm_dsubst1 in Ep |- *; cbn [ty_dsubst].
  now rewrite Ea, Ep.
Qed.

Lemma ty_dsubst1_pathline r A U a1 :
  ty_dsubst1 r (TPath (ty_dshift (ty_dshift A)) U (tm_dshift a1))
  = TPath (ty_dshift A) (tm_dsubst1 r U) a1.
Proof.
  pose proof (ty_dsubst1_shift r A) as Ea; pose proof (tm_dsubst1_shift r a1) as Ep.
  unfold ty_dsubst1 in Ea |- *; unfold tm_dsubst1 in Ep |- *; cbn [ty_dsubst].
  now rewrite ty_dsubst_up_shift, Ea, Ep.
Qed.

Lemma tm_dsubst1_plam_line r A a p :
  tm_dsubst1 r (plam (scontr_line A a p))
  = plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p)).
Proof.
  unfold tm_dsubst1; cbn [tm_dsubst]; unfold scontr_line; now rewrite sgen_line_x_sub.
Qed.

Lemma sgen_second_typed phi Gamma A a0 a1 a p r :
  sdata phi Gamma A a0 a1 a p ->
  has_ty phi Gamma
    (idpair (cor (ceq r d0) a)
       (plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p))))
    (TId A (sgen_line A r d0 a p) a1).
Proof.
  intros D; pose proof (has_ty_dsubst1 _ _ _ _ r (idpair_scontr_line_typed _ _ _ _ _ _ _ D)) as H.
  rewrite ty_dsubst1_idline, tm_dsubst1_scontr_second, tm_dsubst1_scontr_line,
    tm_dsubst1_sgen_first in H; exact H.
Qed.

Lemma sgen_plam_typed phi Gamma A a0 a1 a p r :
  sdata phi Gamma A a0 a1 a p ->
  has_ty phi Gamma
    (plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p)))
    (TPath (ty_dshift A) (sgen_line A r d0 a p) a1).
Proof.
  intros D; pose proof (has_ty_dsubst1 _ _ _ _ r (plam_scontr_line_typed _ _ _ _ _ _ _ D)) as H.
  rewrite ty_dsubst1_pathline, tm_dsubst1_plam_line, tm_dsubst1_scontr_line,
    tm_dsubst1_sgen_first in H; exact H.
Qed.

(** The equation that [sgen_second_typed]'s pair is constant under its
    cofibration, at [x := r]. *)
Lemma sgen_second_eq phi Gamma A a0 a1 a p r :
  sdata phi Gamma A a0 a1 a p ->
  tm_eq (cor (ceq r d0) a :: phi) Gamma
    (plam (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p)))
    (plam (tm_dshift (sgen_line A r d0 a p)))
    (TPath (ty_dshift A) (sgen_line A r d0 a p) a1).
Proof.
  intros D; pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _
    (plam_scontr_line_eq _ _ _ _ _ _ _ D) (dscons r dvar)) as H.
  assert (E : tm_dsubst (dscons r dvar) (plam (tm_dshift (tm_dsubst1 d0 (scontr_line A a p))))
    = plam (tm_dshift (sgen_line A r d0 a p))).
  { cbn [tm_dsubst]; rewrite tm_dsubst_up_shift.
    fold (tm_dsubst1 r (tm_dsubst1 d0 (scontr_line A a p))).
    now rewrite tm_dsubst1_scontr_line, tm_dsubst1_sgen_first. }
  pose proof (csubst1_shift r a) as Ec; unfold csubst1 in Ec.
  cbn [map csubst] in H; rewrite E, Ec, cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H.
  fold (tm_dsubst1 r (plam (scontr_line A a p))) in H.
  fold (ty_dsubst1 r (TPath (ty_dshift (ty_dshift A)) (tm_dsubst1 d0 (scontr_line A a p)) (tm_dshift a1))) in H.
  rewrite tm_dsubst1_plam_line, ty_dsubst1_pathline, tm_dsubst1_scontr_line, tm_dsubst1_sgen_first in H.
  exact H.
Qed.

Lemma tm_dsubst1_pair r u v :
  tm_dsubst1 r (pair u v) = pair (tm_dsubst1 r u) (tm_dsubst1 r v).
Proof. reflexivity. Qed.

Lemma singleton_fam_subst u A a1 :
  ty_subst1 u (TId (ty_ren S A) (var 0) (tm_ren S a1)) = TId A u a1.
Proof.
  unfold ty_subst1; cbn [ty_subst tm_subst].
  pose proof (ty_subst1_shift u A) as E; unfold ty_subst1 in E; rewrite E.
  f_equal; apply tm_subst1_shift.
Qed.

(** The body of [scontr_path], under its binder. *)
Lemma scontr_body_typed phi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p -> wf_ty phi Gamma (singleton A a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma)
    (pair (tm_dsubst1 d0 (scontr_line A a p))
       (idpair (cor (ceq (dvar 0) d0) (cshift a)) (plam (scontr_line A a p))))
    (ty_dshift (singleton A a1)).
Proof.
  intros D HS; pose proof (sdata_shift _ _ _ _ _ _ _ D) as D1.
  pose proof (wf_ty_dshift _ _ _ HS) as HSd.
  assert (ES : ty_dshift (singleton A a1) = singleton (ty_dshift A) (tm_dshift a1))
    by exact (ty_dsubst_singleton dshift A a1).
  rewrite ES in HSd |- *.
  destruct (wf_sigma_inv _ _ _ _ HSd) as [HA1 HF1].
  apply T_pair; [exact HA1 | exact HF1 | |].
  - rewrite tm_dsubst1_scontr_line; exact (sgen_line_typed _ _ _ _ _ _ _ _ _ D1).
  - rewrite singleton_fam_subst; exact (idpair_scontr_line_typed _ _ _ _ _ _ _ D).
Qed.

(** An element of the singleton type from its two components. *)
Lemma has_ty_pair_singleton phi Gamma A a0 a1 p :
  wf_ty phi Gamma (singleton A a1) -> has_ty phi Gamma a0 A -> has_ty phi Gamma p (TId A a0 a1) ->
  has_ty phi Gamma (pair a0 p) (singleton A a1).
Proof.
  intros HS H0 Hp; destruct (wf_sigma_inv _ _ _ _ HS) as [HA HF].
  unfold singleton; apply T_pair; [exact HA | exact HF | exact H0 |].
  now rewrite singleton_fam_subst.
Qed.

(** The pair of [sgen_line] at [0] is [(a1, refl)], the end of
    [scontr_path] at [x = 0]. *)
Lemma sgen_pair_end0 phi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p -> wf_ty phi Gamma (singleton A a1) ->
  tm_eq phi Gamma
    (pair (sgen_line A d0 d0 a p)
       (idpair (cor (ceq d0 d0) a)
          (plam (sgen_line (ty_dshift A) (dshift_dim d0) (dvar 0) (cshift a) (tm_dshift p)))))
    (pair a1 (trefl a1)) (singleton A a1).
Proof.
  intros D HS; pose proof (sdata_shift _ _ _ _ _ _ _ D) as D1.
  pose proof D as (HA & _).
  destruct (wf_sigma_inv _ _ _ _ HS) as [_ HF].
  unfold singleton; apply E_pair; [exact HA | exact HF | |].
  - exact (E_trans _ _ _ _ _ _
      (sgen_line_x0 _ _ _ _ _ _ _ _ _ D (CartesianInterval_Conj.Entailment.E_refl _ _))
      (sdata_end1 _ _ _ _ _ _ _ D)).
  - rewrite singleton_fam_subst; unfold trefl; apply E_idpair.
    + exact (sgen_second_typed _ _ _ _ _ _ _ d0 D).
    + split; [apply CartesianInterval_Conj.Entailment.E_refl |].
      apply E_or_l, CartesianInterval_Conj.Entailment.E_refl.
    + apply E_plam; [exact (sgen_plam_typed _ _ _ _ _ _ _ d0 D) |].
      exact (E_trans _ _ _ _ _ _
        (sgen_line_x0 _ _ _ _ _ _ _ _ _ D1 (CartesianInterval_Conj.Entailment.E_refl _ _))
        (sdata_end1 _ _ _ _ _ _ _ D1)).
    + exact (sgen_second_eq _ _ _ _ _ _ _ d0 D).
Qed.

(** The pair of [sgen_line] at [1] is [(a0, (α, p))], the end of
    [scontr_path] at [x = 1]. *)
Lemma sgen_pair_end1 phi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p -> wf_ty phi Gamma (singleton A a1) ->
  tm_eq phi Gamma
    (pair (sgen_line A d1 d0 a p)
       (idpair (cor (ceq d1 d0) a)
          (plam (sgen_line (ty_dshift A) (dshift_dim d1) (dvar 0) (cshift a) (tm_dshift p)))))
    (pair a0 (idpair a p)) (singleton A a1).
Proof.
  intros D HS; pose proof (sdata_shift _ _ _ _ _ _ _ D) as D1.
  pose proof D as (HA & _ & Ha1 & Hp & _).
  destruct (wf_sigma_inv _ _ _ _ HS) as [_ HF].
  assert (EU : tm_eq phi Gamma (sgen_line A d1 d0 a p) a0 A)
    by exact (E_trans _ _ _ _ _ _
      (sgen_line_x1 _ _ _ _ _ _ _ _ _ D (CartesianInterval_Conj.Entailment.E_refl _ _))
      (sdata_end0 _ _ _ _ _ _ _ D)).
  unfold singleton; apply E_pair; [exact HA | exact HF | exact EU |].
  rewrite singleton_fam_subst; apply E_idpair.
  - exact (sgen_second_typed _ _ _ _ _ _ _ d1 D).
  - split.
    + apply (E_or_elim _ (ceq d1 d0) a); [| apply E_hyp; now left | apply E_hyp; now left].
      apply CartesianInterval_Conj.Entailment.E_absurd, dim_conv_sym; apply E_hyp; now left.
    + apply E_or_r, E_hyp; now left.
  - assert (Hp' : has_ty phi Gamma p (TPath (ty_dshift A) (sgen_line A d1 d0 a p) a1)).
    { apply T_conv with (TPath (ty_dshift A) a0 a1); [exact Hp |].
      apply TE_path; [apply TE_refl, wf_ty_dshift, HA | |];
        rewrite ty_dsubst1_shift; [now apply E_sym | now apply Typing.E_refl]. }
    apply E_trans with (plam (papp (tm_dshift p) (dvar 0))).
    + apply E_plam; [exact (sgen_plam_typed _ _ _ _ _ _ _ d1 D) |].
      exact (sgen_line_x1 _ _ _ _ _ _ _ _ _ D1 (CartesianInterval_Conj.Entailment.E_refl _ _)).
    + now apply E_sym, E_path_eta.
  - exact (sgen_second_eq _ _ _ _ _ _ _ d1 D).
Qed.

Theorem scontr_path_typed phi Gamma A a0 a1 a p :
  sdata phi Gamma A a0 a1 a p -> wf_ty phi Gamma (singleton A a1) ->
  has_ty phi Gamma (scontr_path A a p)
    (TPath (ty_dshift (singleton A a1)) (pair a1 (trefl a1)) (pair a0 (idpair a p))).
Proof.
  intros D HS; pose proof D as (HA & _).
  unfold scontr_path; apply T_plam; [now apply wf_ty_dshift | exact (scontr_body_typed _ _ _ _ _ _ _ D HS) | |];
    rewrite ty_dsubst1_shift, tm_dsubst1_pair, tm_dsubst1_scontr_second,
      tm_dsubst1_scontr_line, tm_dsubst1_sgen_first.
  - exact (sgen_pair_end0 _ _ _ _ _ _ _ D HS).
  - exact (sgen_pair_end1 _ _ _ _ _ _ _ D HS).
Qed.

(** * Examples *)

(** The data of [refl_0], at [ctop], in the empty context. *)
Example scontr_refl_sdata phi :
  sdata phi [] TNat tzero tzero ctop (plam tzero).
Proof.
  assert (Hp : forall psi, has_ty psi [] (plam tzero) (TPath TNat tzero tzero)).
  { intros psi; apply T_plam; [apply W_nat, C_nil | apply T_zero, C_nil | |];
      apply Typing.E_refl, T_zero, C_nil. }
  repeat split;
    first [apply W_nat, C_nil | apply T_zero, C_nil | apply Hp | apply Typing.E_refl, Hp].
Qed.

Example scontr_refl_typed phi :
  has_ty phi [] (scontr_path TNat ctop (plam tzero))
    (TPath (ty_dshift (singleton TNat tzero)) (pair tzero (trefl tzero))
       (pair tzero (idpair ctop (plam tzero)))).
Proof.
  apply scontr_path_typed; [apply scontr_refl_sdata |].
  apply W_sigma; [apply W_nat, C_nil |].
  assert (Hc : wf_ctx phi [TNat]) by (apply C_cons; [apply C_nil | apply W_nat, C_nil]).
  apply W_id; [apply W_nat, Hc | | apply T_zero, Hc].
  apply T_var; [exact Hc | apply (in_here _ TNat)].
Qed.
