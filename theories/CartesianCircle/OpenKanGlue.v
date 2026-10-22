(** Computability of C3's Kan operation at Glue types, for open terms,
    given it at smaller types: [com] is [com_glue], the incoherent
    composition of a tube widened by [∀z.α], where the line is [T] all
    along and the tube is [T]'s filler, computable by [com] at [T]
    (OpenWeakGlue.v's [ocomp_icom_glue]); and so, by induction on the
    size of the line, [com] at every type.

    Source: Written here, following C2's OpenKanGlue.v
    (CartesianGlue), whose statements and proofs hold over C3's
    judgments, for the equation of [com] in Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11
    (p. 449), through its [adjust_com] (§2.7, p. 443), with the
    computability predicates of Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3; and [ocomp_com], C1c's
    (CartesianPiSigma's OpenKanPi.v), with the cases of Glue types and,
    here, of the circle (OpenKan.v's [kan_comp_s1]) added.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenWeakGlue, CartesianCircle.Induction,
    CartesianInterval.Stability, CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Stability NormalEquiv.
From Loquat.CartesianCircle Require Export OpenWeakGlue.
From Loquat.CartesianCircle Require Import Induction.
Import ListNotations.

(** * The filler of the line [T] *)

(** The premises of [com] without a hypothesis that holds. *)
Lemma kan_ok_cut x Gamma A r r' a t b :
  entails [] x -> kan_ok [x] Gamma A r r' a t b -> kan_ok [] Gamma A r r' a t b.
Proof.
  intros Hx (HA & Ht & Hb & Htb).
  pose proof (entails_subst _ _ Hx dshift) as Hx'; cbn [map] in Hx'.
  assert (Hle : forall y z, entails [] z -> cof_le [y] [y; z])
    by (intros y z Hz e [<- | [<- | []]];
        [apply E_hyp; now left | apply (entails_weaken _ _ Hz); intros ? []]).
  split; [exact (proj1 (proj2 judg_cof_le) _ _ _ HA _ (cof_le_cut _ _ Hx')) |].
  split; [exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht _ (Hle _ _ Hx')) |].
  split; [exact (has_ty_cof_cut _ _ _ _ _ Hx Hb) |].
  exact (tm_eq_cof_le _ _ _ _ _ _ Htb (Hle _ _ Hx)).
Qed.

(** Where [∀z.α] holds at a stage, the filler of [T] is computable in
    the Glue type: there it is a [com] in an instance of the line [T],
    from [r] to the stage's fresh dimension, and the Glue type is [T]. *)
Lemma ocomp_on_glue_fill Gamma a T f B r r' c t b :
  (forall sigma, kan_comp (ty_dsubst sigma T)) -> wf_ctx [] Gamma ->
  kan_ok [] Gamma (TGlue a T f B) r r' c t b ->
  ocompty (dshift_ctx Gamma) (TGlue a T f B) ->
  ocomp_on (cshift c) (dshift_ctx Gamma) (TGlue a T f B) t ->
  ocomp Gamma (ty_dsubst1 r (TGlue a T f B)) b ->
  ocomp_on (cshift (call a)) (dshift_ctx Gamma) (TGlue a T f B) (fill T r c t b).
Proof.
  intros HK HG Hk HA Ht Hb theta Hth.
  set (nu := fun n => dsubst theta (dshift n)); set (s := dsubst theta (dvar 0)).
  unfold cshift in Hth; rewrite csubst_comp in Hth; fold nu in Hth; cbn [csubst] in Hth.
  assert (Hall : forall q, entails [] (csubst1 q (csubst (dup nu) a)))
    by (intros q; exact (E_all_elim _ _ q Hth)).
  assert (Hdup : entails [] (csubst (dup nu) a)).
  { pose proof (entails_subst _ _ Hth dshift) as H; cbn [map csubst] in H.
    pose proof (E_all_elim _ _ (dvar 0) H) as H'; now rewrite csubst1_var0_up_shift in H'. }
  assert (Eth : forall X, ty_dsubst theta X = ty_dsubst1 s (ty_dsubst (dup nu) X))
    by (intros X; unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|n]; [reflexivity | symmetry; apply dsubst_shift_dim]).
  assert (Etm : forall x, tm_dsubst theta x = tm_dsubst1 s (tm_dsubst (dup nu) x))
    by (intros x; unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext;
        intros [|n]; [reflexivity | symmetry; apply dsubst_shift_dim]).
  assert (Ha : entails [] (csubst theta a)).
  { replace (csubst theta a) with (csubst1 s (csubst (dup nu) a)); [apply Hall |].
    unfold csubst1; rewrite csubst_comp; apply csubst_ext.
    intros [|n]; [reflexivity | apply dsubst_shift_dim]. }
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (_ & _ & _ & HT).
  pose proof (proj2 (ocompty_wf _ _ (ocompty_dsubst theta _ _ HA))) as HwG.
  cbn [ty_dsubst] in HwG.
  apply ocomp_conv with (ty_dsubst theta T);
    [exact (wf_ty_wf_ctx _ _ _ HwG) | exact (TE_sym _ _ _ _ (TE_glue_face _ _ _ _ _ _ HwG Ha)) |].
  rewrite <- dctx_dshift, dctx_comp; fold nu.
  rewrite Eth, Etm, tm_dsubst_fill, fill_dsubst1.
  pose proof (kan_ok_dsubst nu _ _ _ _ _ _ _ _ (kan_ok_glue_line _ _ _ _ _ _ _ _ _ _ _ Hk)) as Hkn.
  cbn [map] in Hkn; apply (kan_ok_cut _ _ _ _ _ _ _ _ Hth) in Hkn.
  apply (HK (dup nu) _ _ s _ _ _ (wf_ctx_dsubst nu _ HG) Hkn).
  - pose proof (proj1 (HT (dup nu) Hdup)) as H; now rewrite <- dshift_ctx_dsubst in H.
  - pose proof (ocomp_on_dsubst _ _ _ _ (dup nu) Ht) as H.
    rewrite csubst_up_shift, <- dshift_ctx_dsubst in H.
    intros rho Hr; specialize (H rho Hr); cbn [ty_dsubst] in H.
    apply (ocomp_glue_face _ _ _ _ _ _ H).
    pose proof (entails_subst _ _ Hdup rho) as H'; cbn [map] in H'; exact H'.
  - pose proof (ocomp_dsubst nu _ _ _ Hb) as H; rewrite ty_dsubst_dsubst1 in H.
    exact (ocomp_glue_face _ _ _ _ _ _ H (Hall _)).
Qed.

(** * [com] at a Glue type *)

Theorem kan_comp_glue a T f B :
  (forall C, ty_size C < ty_size (TGlue a T f B) -> kan_comp C) -> kan_comp (TGlue a T f B).
Proof.
  intros IH Gamma r r' c t b HG Hk HA Ht Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as Hcom.
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HA) as HA'.
  rewrite dctx_dscons_dshift, dctx_id in HA'.
  apply ocomp_tm_eq with (com_glue a T f B r r' c t b);
    [exact HA' | | apply E_sym, E_com_glue; exact Hcom | exact Hcom].
  pose proof (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ Hk) as Hk'.
  unfold com_glue; apply (ocomp_icom_glue _ _ _ _ _ _ _ _ _ _ IH HG Hk' HA); [| exact Hb].
  change (cshift (cor c (call a))) with (cor (cshift c) (cshift (call a))).
  apply ocomp_on_split; [exact HA | exact (proj1 (proj2 Hk')) | exact Ht |].
  pose proof (ty_size_pos B).
  apply (ocomp_on_glue_fill _ _ _ _ _ _ r'); [| assumption ..].
  intros sigma; apply IH; rewrite ty_size_dsubst; cbn [ty_size]; lia.
Qed.

(** * [com] at every type *)

(** By induction on the size of the line, from the cases of each type
    former. *)
Theorem ocomp_com Gamma A r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert Gamma r r' a t b; change (kan_comp A).
  induction A as [[| A B | A B | B a0 a1 | a T f B |] IH] using ty_size_ind.
  - exact kan_comp_bool.
  - exact (kan_comp_pi A B IH).
  - exact (kan_comp_sigma A B IH).
  - exact (kan_comp_path B a0 a1 IH).
  - exact (kan_comp_glue a T f B IH).
  - exact kan_comp_s1.
Qed.
