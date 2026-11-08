(** The line [s] of the paper's singleton contractibility in C5, stated
    generically in its two dimensions as [sgen_line], which
    [KanEquations.v]'s [scontr_line] instantiates at the dimensions [y]
    and [x]: its typing, its values where its tube holds and at
    [y = 1], and its substitutions.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16, p. 454 (the definition of [scontr] and
    its [s]).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export ScontrData.
From Loquat.CartesianTarget Require Import KanSystems.
Import ListNotations.

(** * The line, generically in its dimensions *)

(** The tube's last two branches. *)
Definition sgen_inner (x : dim) (a : cof) (p : tm) : tm :=
  tsplit (ceq (dshift_dim x) d1) (papp (tm_dshift p) (dvar 0))
    (cshift a) (tm_dshift (papp p d1)).

(** The paper's tube, [[x = 0 ↦ _.a1, x = 1 ↦ y.p y, α ↦ _.a1]]. *)
Definition sgen_tube (x : dim) (a : cof) (p : tm) : tm :=
  tsplit (ceq (dshift_dim x) d0) (tm_dshift (papp p d1))
    (cor (ceq (dshift_dim x) d1) (cshift a)) (sgen_inner x a p).

(** The paper's [s], [hcom^{1→y}_A [x = 0 ↦ _.a1, x = 1 ↦ y.p y,
    α ↦ _.a1](a1)], for [a1] the end [p 1]. *)
Definition sgen_line (A : ty) (x y : dim) (a : cof) (p : tm) : tm :=
  com (ty_dshift A) d1 y (cor (ceq x d0) (cor (ceq x d1) a)) (sgen_tube x a p) (papp p d1).

Lemma scontr_line_gen A a p :
  scontr_line A a p =
  sgen_line (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0) (cshift (cshift a))
    (tm_dshift (tm_dshift p)).
Proof. reflexivity. Qed.

(** The tube at a dimension, after the substitution. *)
Lemma tm_dsubst1_sgen_tube r x a p :
  tm_dsubst1 r (sgen_tube x a p) =
  tsplit (ceq x d0) (papp p d1) (cor (ceq x d1) a)
    (tsplit (ceq x d1) (papp p r) a (papp p d1)).
Proof.
  unfold sgen_tube, sgen_inner, tm_dsubst1; cbn [tm_dsubst csubst].
  pose proof (tm_dsubst1_shift r) as Es; pose proof (csubst1_shift r) as Ec.
  unfold tm_dsubst1 in Es; unfold csubst1 in Ec.
  rewrite !dsubst_shift_dim, !Ec, !Es; reflexivity.
Qed.

(** * Typing of the line *)

Lemma sgen_inner_typed phi psi Gamma A a0 a1 a p x :
  sdata phi Gamma A a0 a1 a p -> incl (cshift_ctx phi) psi ->
  entails psi (cor (ceq (dshift_dim x) d1) (cshift a)) ->
  has_ty psi (dshift_ctx Gamma) (sgen_inner x a p) (ty_dshift A).
Proof.
  intros D Hi He; pose proof (sdata_shift _ _ _ _ _ _ _ D) as Ds.
  pose proof (has_ty_dshift _ _ _ _ (sdata_papp _ _ _ _ _ _ _ d1 D)) as Ha1.
  pose proof (sdata_papp _ _ _ _ _ _ _ (dvar 0) Ds) as Hpz.
  pose proof (proj1 Ds) as HAs.
  assert (He1 : tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (papp (tm_dshift p) (dvar 0)) (tm_dshift (papp p d1)) (ty_dshift A)).
  { exact (E_trans _ _ _ _ _ _ (sdata_const _ _ _ _ _ _ _ (dvar 0) Ds)
      (E_sym _ _ _ _ _ (sdata_const _ _ _ _ _ _ _ d1 Ds))). }
  apply T_split; [exact He | exact (wf_ty_incl _ _ _ _ HAs Hi) | | |].
  - apply (has_ty_incl _ _ _ _ _ Hpz); intros z Hz; right; now apply Hi.
  - apply (has_ty_incl _ _ _ _ _ Ha1); intros z Hz; right; now apply Hi.
  - apply (tm_eq_incl _ _ _ _ _ _ He1); intros z [<- | Hz]; [now left | right; right; now apply Hi].
Qed.

Lemma sgen_tube_typed phi psi Gamma A a0 a1 a p x :
  sdata phi Gamma A a0 a1 a p -> incl (cshift_ctx phi) psi ->
  entails psi (cor (ceq (dshift_dim x) d0) (cor (ceq (dshift_dim x) d1) (cshift a))) ->
  has_ty psi (dshift_ctx Gamma) (sgen_tube x a p) (ty_dshift A).
Proof.
  intros D Hi He; pose proof (sdata_shift _ _ _ _ _ _ _ D) as Ds; pose proof (proj1 Ds) as HAs.
  pose proof (has_ty_dshift _ _ _ _ (sdata_papp _ _ _ _ _ _ _ d1 D)) as Ha1.
  apply T_split; [exact He | exact (wf_ty_incl _ _ _ _ HAs Hi) | | |].
  - apply (has_ty_incl _ _ _ _ _ Ha1); intros z Hz; right; now apply Hi.
  - apply (sgen_inner_typed _ _ _ _ _ _ _ _ _ D); [intros z Hz; right; now apply Hi |].
    apply E_hyp; now left.
  - set (b := cor (ceq (dshift_dim x) d1) (cshift a)).
    set (psi1 := b :: ceq (dshift_dim x) d0 :: psi).
    assert (Hi1 : incl (cshift_ctx phi) psi1) by (intros z Hz; right; right; now apply Hi).
    assert (Hta : has_ty psi1 (dshift_ctx Gamma) (tm_dshift (papp p d1)) (ty_dshift A))
      by exact (has_ty_incl _ _ _ _ _ Ha1 Hi1).
    assert (Hin : forall c, has_ty (c :: psi1) (dshift_ctx Gamma) (sgen_inner x a p) (ty_dshift A)).
    { intros c; apply (sgen_inner_typed _ _ _ _ _ _ _ _ _ D); [intros z Hz; right; now apply Hi1 |].
      apply E_hyp; right; now left. }
    apply (tm_eq_cases _ _ (ceq (dshift_dim x) d1) (cshift a));
      [apply E_hyp; now left | exact (wf_ty_incl _ _ _ _ HAs Hi1) | exact Hta | | |].
    + apply (sgen_inner_typed _ _ _ _ _ _ _ _ _ D); [exact Hi1 | apply E_hyp; now left].
    + (* [x] is both [0] and [1]: the cofibrations are inconsistent. *)
      assert (Hbot : entails (ceq (dshift_dim x) d1 :: psi1) cbot).
      { apply (entails_bot01 _ (dshift_dim x));
          [apply E_hyp; right; right; now left | apply E_hyp; now left]. }
      apply E_trans with abort;
        [apply Typing.E_absurd; [exact Hbot | now apply has_ty_cof_weaken] |].
      apply E_sym, Typing.E_absurd; [exact Hbot | apply Hin].
    + apply E_sym; unfold sgen_inner; apply E_split_r; [apply Hin | apply E_hyp; now left].
Qed.

(** The two branches of the tube at [r], typed where its cofibration
    holds. *)
Lemma sgen_inner_at_typed phi Gamma A a0 a1 a p x r :
  sdata phi Gamma A a0 a1 a p -> entails phi (cor (ceq x d1) a) ->
  has_ty phi Gamma (tsplit (ceq x d1) (papp p r) a (papp p d1)) A.
Proof.
  intros D He; pose proof D as (HA & _).
  apply T_split; [exact He | exact HA | | |].
  - now apply has_ty_cof_weaken, (sdata_papp _ _ _ _ _ _ _ r D).
  - now apply has_ty_cof_weaken, (sdata_papp _ _ _ _ _ _ _ d1 D).
  - apply (tm_eq_incl _ _ _ _ _ _
      (E_trans _ _ _ _ _ _ (sdata_const _ _ _ _ _ _ _ r D)
        (E_sym _ _ _ _ _ (sdata_const _ _ _ _ _ _ _ d1 D)))).
    intros z [<- | Hz]; [now left | right; now right].
Qed.

Lemma sgen_line_typed_at phi Gamma A a0 a1 a p x y :
  sdata phi Gamma A a0 a1 a p ->
  has_ty phi Gamma (sgen_line A x y a p) (ty_dsubst1 y (ty_dshift A)).
Proof.
  intros D; pose proof D as (HA & _).
  set (c := cor (ceq x d0) (cor (ceq x d1) a)).
  assert (Hd1 : forall psi, incl phi psi -> has_ty psi Gamma (papp p d1) A).
  { intros psi Hi; exact (has_ty_incl _ _ _ _ _ (sdata_papp _ _ _ _ _ _ _ d1 D) Hi). }
  assert (Ht : has_ty (cshift c :: cshift_ctx phi) (dshift_ctx Gamma) (sgen_tube x a p)
    (ty_dshift A)).
  { apply (sgen_tube_typed _ _ _ _ _ _ _ _ _ D); [intros z Hz; now right | apply E_hyp; now left]. }
  pose proof (has_ty_dsubst1 (c :: phi) Gamma _ _ d1 Ht) as H1.
  rewrite ty_dsubst1_shift, tm_dsubst1_sgen_tube in H1.
  unfold sgen_line; fold c; apply T_com;
    [now apply wf_ty_dshift | exact Ht | rewrite ty_dsubst1_shift; apply Hd1, incl_refl |].
  rewrite tm_dsubst1_sgen_tube, ty_dsubst1_shift.
  (* The tube at [1] is the base on the cofibration. *)
  apply (tm_eq_cases _ _ (ceq x d0) (cor (ceq x d1) a));
    [apply E_hyp; now left | now apply (wf_ty_incl _ _ _ _ HA); intros z Hz; right | exact H1
    | apply Hd1; intros z Hz; now right | |].
  - apply E_split_l; [now apply has_ty_cof_weaken | apply E_hyp; now left].
  - apply E_trans with (tsplit (ceq x d1) (papp p d1) a (papp p d1)).
    + apply E_split_r; [now apply has_ty_cof_weaken | apply E_hyp; now left].
    + assert (HD : sdata (cor (ceq x d1) a :: c :: phi) Gamma A a0 a1 a p)
        by (apply (sdata_incl _ _ _ _ _ _ _ _ D); intros z Hz; right; now right).
      assert (He : entails (cor (ceq x d1) a :: c :: phi) (cor (ceq x d1) a))
        by (apply E_hyp; now left).
      pose proof (sgen_inner_at_typed _ _ _ _ _ _ _ x d1 HD He) as Ht2.
      apply (tm_eq_cases _ _ (ceq x d1) a);
        [apply E_hyp; now left | exact (proj1 HD) | exact Ht2
        | exact (sdata_papp _ _ _ _ _ _ _ d1 HD) | |].
      * apply E_split_l; [now apply has_ty_cof_weaken | apply E_hyp; now left].
      * apply E_split_r; [now apply has_ty_cof_weaken | apply E_hyp; now left].
Qed.

Lemma sgen_line_typed phi Gamma A a0 a1 a p x y :
  sdata phi Gamma A a0 a1 a p -> has_ty phi Gamma (sgen_line A x y a p) A.
Proof.
  intros D; pose proof (sgen_line_typed_at _ _ _ _ _ _ _ x y D) as H.
  now rewrite ty_dsubst1_shift in H.
Qed.

(** * The line where its tube holds, and at [y = 1] *)

Lemma sgen_tube_at_typed phi Gamma A a0 a1 a p x y :
  sdata phi Gamma A a0 a1 a p -> entails phi (cor (ceq x d0) (cor (ceq x d1) a)) ->
  has_ty phi Gamma
    (tsplit (ceq x d0) (papp p d1) (cor (ceq x d1) a)
       (tsplit (ceq x d1) (papp p y) a (papp p d1))) A.
Proof.
  intros D Hc.
  set (c := cor (ceq x d0) (cor (ceq x d1) a)) in *.
  assert (Ht : has_ty (cshift c :: cshift_ctx phi) (dshift_ctx Gamma) (sgen_tube x a p)
    (ty_dshift A)).
  { apply (sgen_tube_typed _ _ _ _ _ _ _ _ _ D); [intros z Hz; now right | apply E_hyp; now left]. }
  pose proof (has_ty_dsubst1 (c :: phi) Gamma _ _ y Ht) as H.
  rewrite ty_dsubst1_shift, tm_dsubst1_sgen_tube in H.
  exact (has_ty_by_entails _ _ _ _ _ Hc H).
Qed.

Lemma sgen_line_tube phi Gamma A a0 a1 a p x y :
  sdata phi Gamma A a0 a1 a p -> entails phi (cor (ceq x d0) (cor (ceq x d1) a)) ->
  tm_eq phi Gamma (sgen_line A x y a p)
    (tsplit (ceq x d0) (papp p d1) (cor (ceq x d1) a)
       (tsplit (ceq x d1) (papp p y) a (papp p d1))) A.
Proof.
  intros D Hc.
  pose proof (E_com_tube _ _ _ _ _ _ _ _ (sgen_line_typed_at _ _ _ _ _ _ _ x y D) Hc) as E.
  rewrite ty_dsubst1_shift, tm_dsubst1_sgen_tube in E; exact E.
Qed.

Lemma sgen_line_x0 phi Gamma A a0 a1 a p x y :
  sdata phi Gamma A a0 a1 a p -> entails phi (ceq x d0) ->
  tm_eq phi Gamma (sgen_line A x y a p) (papp p d1) A.
Proof.
  intros D Hx; assert (Hc : entails phi (cor (ceq x d0) (cor (ceq x d1) a)))
    by now apply E_or_l.
  exact (E_trans _ _ _ _ _ _ (sgen_line_tube _ _ _ _ _ _ _ x y D Hc)
    (E_split_l _ _ _ _ _ _ _ (sgen_tube_at_typed _ _ _ _ _ _ _ x y D Hc) Hx)).
Qed.

Lemma sgen_line_x1 phi Gamma A a0 a1 a p x y :
  sdata phi Gamma A a0 a1 a p -> entails phi (ceq x d1) ->
  tm_eq phi Gamma (sgen_line A x y a p) (papp p y) A.
Proof.
  intros D Hx; assert (Hc : entails phi (cor (ceq x d0) (cor (ceq x d1) a)))
    by now apply E_or_r, E_or_l.
  assert (Hb : entails phi (cor (ceq x d1) a)) by now apply E_or_l.
  exact (E_trans _ _ _ _ _ _ (sgen_line_tube _ _ _ _ _ _ _ x y D Hc)
    (E_trans _ _ _ _ _ _
      (E_split_r _ _ _ _ _ _ _ (sgen_tube_at_typed _ _ _ _ _ _ _ x y D Hc) Hb)
      (E_split_l _ _ _ _ _ _ _ (sgen_inner_at_typed _ _ _ _ _ _ _ x y D Hb) Hx))).
Qed.

Lemma sgen_line_cof phi Gamma A a0 a1 a p x y :
  sdata phi Gamma A a0 a1 a p -> entails phi a ->
  tm_eq phi Gamma (sgen_line A x y a p) (papp p d1) A.
Proof.
  intros D Ha; assert (Hc : entails phi (cor (ceq x d0) (cor (ceq x d1) a)))
    by now apply E_or_r, E_or_r.
  assert (Hb : entails phi (cor (ceq x d1) a)) by now apply E_or_r.
  exact (E_trans _ _ _ _ _ _ (sgen_line_tube _ _ _ _ _ _ _ x y D Hc)
    (E_trans _ _ _ _ _ _
      (E_split_r _ _ _ _ _ _ _ (sgen_tube_at_typed _ _ _ _ _ _ _ x y D Hc) Hb)
      (E_split_r _ _ _ _ _ _ _ (sgen_inner_at_typed _ _ _ _ _ _ _ x y D Hb) Ha))).
Qed.

Lemma sgen_line_y1 phi Gamma A a0 a1 a p x :
  sdata phi Gamma A a0 a1 a p -> tm_eq phi Gamma (sgen_line A x d1 a p) (papp p d1) A.
Proof.
  intros D; pose proof (sgen_line_typed_at _ _ _ _ _ _ _ x d1 D) as H.
  pose proof (E_com_refl _ _ _ _ _ _ _ _ H (Entailment.E_refl _ _)) as E.
  rewrite ty_dsubst1_shift in E; exact E.
Qed.

(** * Substitutions of the line *)

Lemma tm_dsubst_sgen_line sigma A x y a p :
  tm_dsubst sigma (sgen_line A x y a p)
  = sgen_line (ty_dsubst sigma A) (dsubst sigma x) (dsubst sigma y) (csubst sigma a)
      (tm_dsubst sigma p).
Proof.
  unfold sgen_line, sgen_tube, sgen_inner; cbn [tm_dsubst csubst].
  now rewrite ty_dsubst_up_shift, !tm_dsubst_up_shift, !csubst_up_shift, !dsubst_up_shift.
Qed.

Lemma sgen_line_y_sub r A a p :
  tm_dsubst1 r (sgen_line (ty_dshift A) (dvar 1) (dvar 0) (cshift a) (tm_dshift p))
  = sgen_line A (dvar 0) r a p.
Proof.
  pose proof (ty_dsubst1_shift r A) as Ea; pose proof (tm_dsubst1_shift r p) as Ep;
    pose proof (csubst1_shift r a) as Ec.
  unfold ty_dsubst1 in Ea; unfold tm_dsubst1 in Ep |- *; unfold csubst1 in Ec.
  rewrite tm_dsubst_sgen_line, Ea, Ep, Ec; reflexivity.
Qed.

Lemma sgen_line_x_sub r A a p :
  tm_dsubst (dup (dscons r dvar))
    (sgen_line (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0) (cshift (cshift a))
       (tm_dshift (tm_dshift p)))
  = sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p).
Proof.
  pose proof (ty_dsubst1_shift r A) as Ea; pose proof (tm_dsubst1_shift r p) as Ep;
    pose proof (csubst1_shift r a) as Ec.
  unfold ty_dsubst1 in Ea; unfold tm_dsubst1 in Ep; unfold csubst1 in Ec.
  rewrite tm_dsubst_sgen_line, ty_dsubst_up_shift, tm_dsubst_up_shift, csubst_up_shift, Ea, Ep, Ec.
  reflexivity.
Qed.
