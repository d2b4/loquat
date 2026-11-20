(** The typing of the right side of the paper's equation for J in C5:
    the constant path ([refl_path_typed]) and [trefl], transport along
    a path that is constant under its cofibration, and [idJ_pair],
    transport along [scontr_path]; transport where its cofibration
    holds is the identity ([transport_at_cof]), so J on [trefl] is its
    argument ([idJ_trefl]).

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.16, p. 454 (the equation for J and its
    transport).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export ScontrTyping.
From Loquat.CartesianTarget Require Import CircleTyping.
Import ListNotations.

(** * Transport *)

(** The constant path at [a0] is a path from [a0] to any [a1] equal to it. *)
Lemma refl_path_typed phi Gamma A a0 a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> tm_eq phi Gamma a0 a1 A ->
  has_ty phi Gamma (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1).
Proof.
  intros HA Ha E.
  apply T_plam; [now apply wf_ty_dshift | now apply has_ty_dshift | |];
    rewrite ty_dsubst1_shift, tm_dsubst1_shift; [now apply Typing.E_refl | exact E].
Qed.

Lemma has_ty_trefl phi Gamma A u :
  wf_ty phi Gamma A -> has_ty phi Gamma u A -> has_ty phi Gamma (trefl u) (TId A u u).
Proof.
  intros HA Hu.
  assert (Hp : forall psi, incl phi psi ->
    has_ty psi Gamma (plam (tm_dshift u)) (TPath (ty_dshift A) u u)).
  { intros psi Hi; pose proof (has_ty_incl _ _ _ _ _ Hu Hi) as Hu'.
    apply refl_path_typed; [exact (wf_ty_incl _ _ _ _ HA Hi) | exact Hu' | now apply Typing.E_refl]. }
  unfold trefl; apply T_idpair; [now apply W_id | apply Hp; now intros z Hz |].
  apply Typing.E_refl, Hp; intros z Hz; now right.
Qed.

(** The line of [transport] at a dimension is the motive at the path's
    value there. *)
Lemma ty_dsubst1_transport_line r C p :
  ty_dsubst1 r (ty_subst1 (papp (tm_dshift p) (dvar 0)) (ty_dshift C)) = ty_subst1 (papp p r) C.
Proof.
  rewrite ty_dsubst1_motive.
  change (ty_subst1 (papp (tm_dsubst1 r (tm_dshift p)) r) C = ty_subst1 (papp p r) C).
  now rewrite tm_dsubst1_shift.
Qed.

Theorem has_ty_transport phi Gamma S C a p u v b :
  wf_ty phi (S :: Gamma) C ->
  has_ty phi Gamma p (TPath (ty_dshift S) u v) ->
  has_ty phi Gamma u S ->
  tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (papp (tm_dshift p) (dvar 0)) (tm_dshift u) (ty_dshift S) ->
  has_ty phi Gamma b (ty_subst1 u C) ->
  has_ty phi Gamma (transport C a p b) (ty_subst1 v C).
Proof.
  intros HC Hp Hu Eq Hb.
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hb) as HG.
  pose proof (wf_ty_dshift _ _ _ HC) as HC1; cbn [dshift_ctx map] in HC1.
  pose proof (wf_ctx_dshift _ _ HG) as HG1.
  pose proof (has_ty_dshift _ _ _ _ Hp) as Hp1; rewrite ty_dshift_path in Hp1.
  pose proof (T_papp _ _ _ _ _ _ (dvar 0) Hp1) as Hz; rewrite ty_dsubst1_shift in Hz.
  assert (HL := wf_ty_subst1 _ _ _ _ _ HG1 HC1 Hz).
  assert (E0 : tm_eq phi Gamma (papp p d0) u S)
    by (pose proof (E_papp0 _ _ _ _ _ _ Hp) as H; now rewrite ty_dsubst1_shift in H).
  assert (E1 : tm_eq phi Gamma (papp p d1) v S)
    by (pose proof (E_papp1 _ _ _ _ _ _ Hp) as H; now rewrite ty_dsubst1_shift in H).
  assert (Hb0 : has_ty phi Gamma b (ty_subst1 (papp p d0) C)).
  { apply T_conv with (ty_subst1 u C); [exact Hb |].
    exact (ty_eq_subst1_arg _ _ _ _ _ S HG HC Hu (E_sym _ _ _ _ _ E0)). }
  assert (HT : has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift b)
    (ty_subst1 (papp (tm_dshift p) (dvar 0)) (ty_dshift C))).
  { apply T_conv with (ty_subst1 (tm_dshift u) (ty_dshift C)).
    - change (ty_subst1 (tm_dshift u) (ty_dshift C)) with
        (ty_subst1 (tm_dsubst dshift u) (ty_dsubst dshift C)).
      rewrite <- (ty_dsubst_subst1 dshift u C).
      now apply has_ty_cof_weaken, has_ty_dshift.
    - apply (ty_eq_subst1_arg _ _ _ _ _ (ty_dshift S)).
      + now apply wf_ctx_cof_weaken.
      + now apply wf_ty_cof_cons.
      + now apply has_ty_cof_weaken, has_ty_dshift.
      + now apply E_sym. }
  apply T_conv with (ty_subst1 (papp p d1) C).
  - unfold transport; rewrite <- (ty_dsubst1_transport_line d1 C p); apply T_com; [exact HL | exact HT | |].
    + now rewrite ty_dsubst1_transport_line.
    + rewrite ty_dsubst1_transport_line, tm_dsubst1_shift.
      now apply Typing.E_refl, has_ty_cof_weaken.
  - apply (ty_eq_subst1_arg _ _ _ _ _ S HG HC); [| exact E1].
    pose proof (T_papp _ _ _ _ _ _ d1 Hp) as H; now rewrite ty_dsubst1_shift in H.
Qed.

(** * J on a pair *)

(** Where its cofibration holds, [scontr_path] is constant at
    [(a1, refl_{a1})]. *)
Lemma scontr_path_at_cof phi Gamma A a0 a1 a p r :
  sdata phi Gamma A a0 a1 a p -> wf_ty phi Gamma (singleton A a1) -> entails phi a ->
  tm_eq phi Gamma (papp (scontr_path A a p) r) (pair a1 (trefl a1)) (singleton A a1).
Proof.
  intros D HS Ha; pose proof (sdata_shift _ _ _ _ _ _ _ D) as D1.
  pose proof D as (HA & _ & _).
  destruct (wf_sigma_inv _ _ _ _ HS) as [_ HF].
  pose proof (scontr_path_typed _ _ _ _ _ _ _ D HS) as Hp; unfold scontr_path in Hp |- *.
  pose proof (E_path_beta _ _ _ _ _ _ r Hp (scontr_body_typed _ _ _ _ _ _ _ D HS)) as E.
  rewrite ty_dsubst1_shift in E.
  apply (E_trans _ _ _ _ _ _ E).
  rewrite tm_dsubst1_pair, tm_dsubst1_scontr_second, tm_dsubst1_scontr_line, tm_dsubst1_sgen_first.
  unfold singleton; apply E_pair; [exact HA | exact HF | |].
  - exact (E_trans _ _ _ _ _ _ (sgen_line_cof _ _ _ _ _ _ _ _ _ D Ha) (sdata_end1 _ _ _ _ _ _ _ D)).
  - rewrite singleton_fam_subst; unfold trefl; apply E_idpair.
    + exact (sgen_second_typed _ _ _ _ _ _ _ r D).
    + split; [exact (CartesianInterval_Conj.Entailment.E_refl _ _) |].
      apply E_or_r, (entails_weaken phi); [exact Ha | intros z Hz; now right].
    + apply E_plam; [exact (sgen_plam_typed _ _ _ _ _ _ _ r D) |].
      exact (E_trans _ _ _ _ _ _ (sgen_line_cof _ _ _ _ _ _ _ _ _ D1 (entails_shift _ _ Ha))
        (sdata_end1 _ _ _ _ _ _ _ D1)).
    + exact (sgen_second_eq _ _ _ _ _ _ _ r D).
Qed.

Theorem has_ty_idJ_pair phi Gamma A a0 a1 a p C c :
  sdata phi Gamma A a0 a1 a p -> wf_ty phi Gamma (singleton A a1) ->
  wf_ty phi (singleton A a1 :: Gamma) C ->
  has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
  has_ty phi Gamma (idJ_pair A C c a p) (ty_subst1 (pair a0 (idpair a p)) C).
Proof.
  intros D HS HC Hc; pose proof D as (HA & _ & Ha1 & _).
  assert (Hu : has_ty phi Gamma (pair a1 (trefl a1)) (singleton A a1)).
  { apply has_ty_pair_singleton; [exact HS | exact Ha1 | now apply has_ty_trefl]. }
  unfold idJ_pair;
    apply (has_ty_transport _ _ (singleton A a1) _ _ _ (pair a1 (trefl a1)));
    [exact HC | exact (scontr_path_typed _ _ _ _ _ _ _ D HS) | exact Hu | | exact Hc].
  assert (D1 : sdata (a :: phi) Gamma A a0 a1 a p)
    by (apply (sdata_incl _ _ _ _ _ _ _ _ D); intros z Hz; now right).
  pose proof (sdata_shift _ _ _ _ _ _ _ D1) as D2.
  assert (ES : ty_dshift (singleton A a1) = singleton (ty_dshift A) (tm_dshift a1))
    by exact (ty_dsubst_singleton dshift A a1).
  assert (HS2 : wf_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (singleton (ty_dshift A) (tm_dshift a1))).
  { rewrite <- ES; exact (wf_ty_dshift _ _ _ (wf_ty_cof_cons _ a _ _ HS)). }
  assert (Ha : entails (cshift a :: cshift_ctx phi) (cshift a)) by (apply E_hyp; now left).
  pose proof (scontr_path_at_cof _ _ _ _ _ _ _ (dvar 0) D2 HS2 Ha) as E.
  rewrite ES; change (tm_dshift (scontr_path A a p)) with (tm_dsubst dshift (scontr_path A a p));
    rewrite tm_dsubst_scontr_path.
  change (tm_dshift (pair a1 (trefl a1))) with (pair (tm_dshift a1) (tm_dsubst dshift (trefl a1)));
    rewrite tm_dsubst_trefl.
  exact E.
Qed.

(** * J at [trefl] *)

(** Where its cofibration holds, transport is the identity. *)
Lemma transport_at_cof phi Gamma S C a p u v b :
  wf_ty phi (S :: Gamma) C ->
  has_ty phi Gamma p (TPath (ty_dshift S) u v) ->
  has_ty phi Gamma u S ->
  tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (papp (tm_dshift p) (dvar 0)) (tm_dshift u) (ty_dshift S) ->
  has_ty phi Gamma b (ty_subst1 u C) -> entails phi a ->
  tm_eq phi Gamma (transport C a p b) b (ty_subst1 v C).
Proof.
  intros HC Hp Hu Eq Hb Ha.
  pose proof (has_ty_transport _ _ _ _ _ _ _ _ _ HC Hp Hu Eq Hb) as HJ.
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hu) as HG.
  assert (E1 : tm_eq phi Gamma (papp p d1) v S)
    by (pose proof (E_papp1 _ _ _ _ _ _ Hp) as H; now rewrite ty_dsubst1_shift in H).
  assert (H1 : has_ty phi Gamma (papp p d1) S)
    by (pose proof (T_papp _ _ _ _ _ _ d1 Hp) as H; now rewrite ty_dsubst1_shift in H).
  pose proof (ty_eq_subst1_arg _ _ _ _ _ S HG HC H1 E1) as TE.
  apply (E_conv _ _ _ _ (ty_subst1 (papp p d1) C)); [| exact TE].
  apply (T_conv _ _ _ _ (ty_subst1 (papp p d1) C)) in HJ; [| apply TE_sym, TE].
  unfold transport in HJ |- *; rewrite <- (ty_dsubst1_transport_line d1 C p) in HJ |- *.
  pose proof (E_com_tube _ _ _ _ _ _ _ _ HJ Ha) as E.
  now rewrite tm_dsubst1_shift in E.
Qed.

(** J's computation at [trefl a1], the paper's at [refl] (p. 454):
    [J] on [(⊤, refl)] is its transport along [scontr_path] under [⊤],
    which is the identity. *)
Lemma idJ_trefl phi Gamma A a1 C c :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> wf_ty phi Gamma (singleton A a1) ->
  wf_ty phi (singleton A a1 :: Gamma) C ->
  has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
  tm_eq phi Gamma (idJ A C c (trefl a1)) c (ty_subst1 (pair a1 (trefl a1)) C).
Proof.
  intros HA Ha1 HS HC Hc.
  assert (Hr : has_ty phi Gamma (plam (tm_dshift a1)) (TPath (ty_dshift A) a1 a1))
    by exact (refl_path_typed _ _ _ _ _ HA Ha1 (Typing.E_refl _ _ _ _ Ha1)).
  assert (Hr' : has_ty (ctop :: phi) Gamma (plam (tm_dshift a1)) (TPath (ty_dshift A) a1 a1))
    by (eapply has_ty_incl; [exact Hr | intros ? ?; now right]).
  assert (D : sdata phi Gamma A a1 a1 ctop (plam (tm_dshift a1)))
    by (unfold sdata; repeat split; try assumption; exact (Typing.E_refl _ _ _ _ Hr')).
  apply (E_trans _ _ _ (idJ_pair A C c ctop (plam (tm_dshift a1)))).
  - unfold trefl; apply (E_idJ_pair _ _ _ _ a1); try assumption.
    + apply W_id; assumption.
    + exact (Typing.E_refl _ _ _ _ Hr').
  - assert (Hu : has_ty phi Gamma (pair a1 (trefl a1)) (singleton A a1))
      by (apply has_ty_pair_singleton; [exact HS | exact Ha1 | now apply has_ty_trefl]).
    unfold idJ_pair; apply (transport_at_cof _ _ (singleton A a1) _ _ _ (pair a1 (trefl a1)));
      [exact HC | exact (scontr_path_typed _ _ _ _ _ _ _ D HS) | exact Hu | | exact Hc
      | apply CartesianInterval_Conj.Entailment.E_refl].
    pose proof (sdata_shift _ _ _ _ _ _ _ (sdata_incl _ (ctop :: phi) _ _ _ _ _ _ D
      ltac:(intros z Hz; now right))) as D2.
    assert (ES : ty_dshift (singleton A a1) = singleton (ty_dshift A) (tm_dshift a1))
      by exact (ty_dsubst_singleton dshift A a1).
    assert (HS2 : wf_ty (cshift ctop :: cshift_ctx phi) (dshift_ctx Gamma)
      (singleton (ty_dshift A) (tm_dshift a1))).
    { rewrite <- ES; exact (wf_ty_dshift _ _ _ (wf_ty_cof_cons _ ctop _ _ HS)). }
    assert (Ha : entails (cshift ctop :: cshift_ctx phi) (cshift ctop)) by (apply E_hyp; now left).
    pose proof (scontr_path_at_cof _ _ _ _ _ _ _ (dvar 0) D2 HS2 Ha) as E.
    rewrite ES; change (tm_dshift (scontr_path A ctop (plam (tm_dshift a1))))
      with (tm_dsubst dshift (scontr_path A ctop (plam (tm_dshift a1)))); rewrite tm_dsubst_scontr_path.
    change (tm_dshift (pair a1 (trefl a1))) with (pair (tm_dshift a1) (tm_dsubst dshift (trefl a1)));
      rewrite tm_dsubst_trefl.
    exact E.
Qed.

(** * Examples *)

(** [J] on [refl_0] at a constant motive, on its right side. *)
Example idJ_pair_refl_typed phi :
  has_ty phi [] (idJ_pair TNat TNat tzero ctop (plam tzero)) TNat.
Proof.
  assert (Hs : wf_ty phi [] (singleton TNat tzero)).
  { apply W_sigma; [apply W_nat, C_nil |].
    assert (Hc : wf_ctx phi [TNat]) by (apply C_cons; [apply C_nil | apply W_nat, C_nil]).
    apply W_id; [apply W_nat, Hc | | apply T_zero, Hc].
    apply T_var; [exact Hc | apply (in_here _ TNat)]. }
  change TNat with (ty_subst1 (pair tzero (idpair ctop (plam tzero))) TNat) at 2.
  apply (has_ty_idJ_pair _ _ _ tzero tzero); [apply scontr_refl_sdata | exact Hs | |].
  - apply W_nat, C_cons; [apply C_nil | exact Hs].
  - apply T_zero, C_nil.
Qed.
