(** The Kan property of C3's gluing relation at one environment
    (GluingComAtLine.v's [glued_com_at]) at Glue lines, where it holds
    at every substitution of dimensions in [T] and in [B]
    ([glued_com_at_glue]). Evaluation.v reads [com] at a Glue line as
    [com] at [T] at the stages where [∀z.α] holds
    (GluingGluePartAt.v's [rglued_com_glue_part_at]) and as [com_glue]
    elsewhere (GluingComGlueAt.v's [glued_com_glue_eval_at]); a line glued
    to the Glue type is first read on the code's cofibration
    ([glued_ty_glue_cof]), its composition equal to the given one by
    [E_com]. Part (l4c3c) of docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingComGlueRule.v, whose
    [glued_com_rule_glue_of] proves the rule of [com] at a valid Glue
    line in the glued judgments, here at the level of values, for the
    Kan operation of Glue types of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (pp. 448–449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComGlueAt,
    CartesianCircle.Presupposition, CartesianCircle.DimStability,
    CartesianCircle.CofStability, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export GluingComGlueAt.
From Loquat.CartesianCircle Require Import Presupposition DimStability CofStability.
Import ListNotations.

(** * Equal lines *)

(** The premises of a composition along a line hold along an equal
    line. *)
Lemma kan_ok_conv Delta A A' r r' c t b :
  kan_ok [] Delta A r r' c t b -> ty_eq [] (dshift_ctx Delta) A A' -> kan_ok [] Delta A' r r' c t b.
Proof.
  intros (HA & Ht & Hb & Htb) E.
  assert (E1 : ty_eq [cshift c] (dshift_ctx Delta) A A')
    by exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ E _ ltac:(apply cof_le_tl)).
  split; [exact (proj2 (ty_eq_wf_ty _ _ _ _ E)) |].
  split; [exact (T_conv _ _ _ _ _ Ht E1) |].
  split; [exact (T_conv _ _ _ _ _ Hb (ty_eq_dsubst1 [] _ _ _ r E)) |].
  exact (E_conv _ _ _ _ _ _ Htb (ty_eq_dsubst1 [c] _ _ _ r E1)).
Qed.

(** * Glue lines *)

(** The Kan property at a Glue line, where it holds at every
    substitution of dimensions in [T] and in [B]. *)
Theorem glued_com_at_glue a T f B :
  (forall sigma, glued_com_at (ty_dsubst sigma T)) -> (forall sigma, glued_com_at (ty_dsubst sigma B)) ->
  glued_com_at (TGlue a T f B).
Proof.
  intros HT HB s Delta A' rho delta r r' c t b Tt Bb n Hs Hs' Rr GL HK Ht Hb.
  destruct s as [| | | | c0 s1 s2 |]; cbn in Hs; try discriminate.
  injection Hs as Hs1c Hs2c.
  destruct A' as [| | | | c' T' f' B' |];
    try solve [exfalso; destruct (glued_ty_base _ _ _ _ _ _ GL) as [_ []]].
  cbn in Hs'; injection Hs' as Hs1 Hs2.
  destruct (glued_ty_glue_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ GL) as [GL' E].
  set (A'' := TGlue (csubst (dup delta) a) T' f' B') in *.
  (* the premises along the line on the code's cofibration *)
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ HK (TE_sym _ _ _ _ E)) as HK'.
  assert (HsA : shape_skel (SGlue c0 s1 s2) = shape_skel (shape_of A''))
    by (unfold A''; cbn [shape_of shape_skel]; rewrite <- Hs1, <- Hs2; reflexivity).
  assert (HsA' : shape_skel (SGlue c0 s1 s2) = shape_skel (shape_of (TGlue c' T' f' B')))
    by (cbn [shape_of shape_skel]; rewrite <- Hs1, <- Hs2; reflexivity).
  assert (Ht' : forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued (SGlue c0 s1 s2) (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A'') (tm_dsubst tau t)
       (eval m Tt (venv dshift rho) (dup delta) tau))
    by (intros m tau H; refine (rglued_conv _ _ _ _ _ _ _ _ _ (Ht m tau H)
          (ty_eq_dsubst tau _ _ _ (TE_sym _ _ _ _ E))); rewrite shape_skel_of_dsubst; assumption).
  assert (Hb' : forall m, glued (SGlue c0 s1 s2) Delta (ty_dsubst1 (dsubst delta r) A'') b (eval m Bb rho delta))
    by (intros m; refine (glued_conv _ _ _ _ _ _ _ _ _ (Hb m) (ty_eq_dsubst1 [] _ _ _ _ (TE_sym _ _ _ _ E)));
        unfold ty_dsubst1; rewrite shape_skel_of_dsubst; assumption).
  (* the composition along the given line, equal to that on the code's cofibration *)
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hc.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hc'.
  assert (Ec : tm_eq [] Delta (com A'' (dsubst delta r) (dsubst delta r') (csubst delta c) t b)
    (com (TGlue c' T' f' B') (dsubst delta r) (dsubst delta r') (csubst delta c) t b)
    (ty_dsubst1 (dsubst delta r') A'')).
  { pose proof HK' as (_ & Htt & Hbb & _).
    apply (Typing.E_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc' E); try apply Entailment.E_refl;
      try (apply E_hyp; now left); apply Typing.E_refl; assumption. }
  refine (glued_tm_eq _ _ _ _ _ _ _ (glued_conv (SGlue c0 s1 s2) _ _ _ _ _ _ _ _ _ (ty_eq_dsubst1 [] _ _ _ _ E))
    (E_conv _ _ _ _ _ _ Ec (ty_eq_dsubst1 [] _ _ _ _ E)) Hc);
    [unfold ty_dsubst1; rewrite shape_skel_of_dsubst; assumption ..|].
  (* the reading at each stage *)
  intros sigma; destruct n as [| n];
    [refine (rglued_bot _ _ _ _ _ (has_ty_dsubst sigma _ _ _ Hc'));
     unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; symmetry; assumption |].
  change (eval (S n) (com (TGlue a T f B) r r' c Tt Bb) rho delta sigma) with
    (if decide [] (csubst (dcomp sigma delta) (call a)) then eval n (com T r r' c Tt Bb) rho delta sigma
     else eval n (com_glue a T f B r r' c Tt Bb) rho delta sigma).
  destruct (decide [] (csubst (dcomp sigma delta) (call a))) eqn:Ea.
  - (* where [∀z.α] holds, [com] at [T] *)
    assert (HT0 : glued_com_at T) by (rewrite <- (ty_dsubst_id T); apply HT).
    exact (rglued_com_glue_part_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma n HT0 Hs1 Hs1c Hs2 Rr GL' HK'
      Ht' Hb' Ea).
  - (* elsewhere [com_glue] *)
    pose proof (glued_com_glue_eval_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HT HB Hs1 Hs1c Hs2 Hs2c Rr GL' HK'
      Ht' Hb' n) as G.
    refine (glued_tm_eq _ _ _ _ _ _ _ G (E_sym _ _ _ _ _ (E_com_glue _ _ _ _ _ _ _ _ _ _ _ Hc')) Hc' sigma).
    unfold ty_dsubst1; rewrite shape_skel_of_dsubst; exact HsA.
Qed.
