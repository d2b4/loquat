(** Laws of C4-SNe's computability predicates (Computability.v): they
    hold at a type equal to the given one, of a term equal to a
    computable one, and they give reification: a computable term equals
    the readback of its value, and a computable type its normal type.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4c) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments"),
    following CartesianPaths_SNe.Computability and
    CartesianPaths_SNe.Reflection (C1b-SNe). Departure: closure under
    equal types holds of any equal type, since the predicates state
    their equations at the normal type, where C1b-SNe's inverts the
    equality of types.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.Computability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses_SNe Require Export Computability.
Import ListNotations.

(** * Equal types *)

Theorem comp_conv n T v Gamma A B u :
  comp n T v Gamma A u -> ty_eq Gamma A B -> comp n T v Gamma B u.
Proof.
  destruct n as [| n]; [trivial |]; cbn [comp]; intros H HAB rho.
  pose proof (ty_eq_dsubst rho _ _ _ HAB) as E.
  destruct (H rho) as [Hu Hm]; split; [exact (T_conv _ _ _ _ Hu E) |].
  destruct (nty (tshift rho T)); try exact (E_conv _ _ _ _ _ Hm E); try exact Hm.
  destruct Hm as [Hm Hd]; split; [exact (E_conv _ _ _ _ _ Hm E) | exact Hd].
Qed.

Theorem compty_conv n T Gamma A B :
  compty n T Gamma A -> ty_eq Gamma A B -> compty n T Gamma B.
Proof.
  destruct n as [| n]; [trivial |]; cbn [compty]; intros H HAB rho.
  destruct (H rho) as [HA Hm]; split; [| exact Hm].
  exact (TE_trans _ _ _ _ (TE_sym _ _ _ (ty_eq_dsubst rho _ _ _ HAB)) HA).
Qed.

(** * Equal terms *)

(** The application of a term of a path type to the fresh dimension, in
    the context weakened by a dimension. *)
Lemma line_shift B : ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) B) = B.
Proof. now rewrite ty_dsubst1_dup, ty_dsubst_dscons_shift. Qed.

Lemma has_ty_line Gamma t B b0 b1 :
  has_ty Gamma t (TPath B b0 b1) ->
  has_ty (dshift_ctx Gamma) (papp (tm_dshift t) (dvar 0)) B.
Proof.
  intros H; rewrite <- (line_shift B).
  exact (T_papp _ _ _ _ _ _ (has_ty_dsubst dshift _ _ _ H)).
Qed.

Lemma tm_eq_line Gamma t t' B b0 b1 :
  tm_eq Gamma t t' (TPath B b0 b1) ->
  tm_eq (dshift_ctx Gamma) (papp (tm_dshift t) (dvar 0)) (papp (tm_dshift t') (dvar 0)) B.
Proof.
  intros H; rewrite <- (line_shift B).
  exact (E_papp _ _ _ _ _ _ _ (tm_eq_dsubst dshift _ _ _ _ H)).
Qed.

(** Closure under judgmental equality, which stands for Huber's
    Expansion Lemma, as in C1b-SNe. *)
Theorem comp_tm_eq n T v Gamma A u u' :
  compty n T Gamma A -> comp n T v Gamma A u -> tm_eq Gamma u u' A -> has_ty Gamma u' A ->
  comp n T v Gamma A u'.
Proof.
  revert T v Gamma A u u'; induction n as [| n IH]; [trivial |];
    cbn [comp compty]; intros T v Gamma A u u' HA H Huu' Hu' rho.
  destruct (HA rho) as (E & _ & HAm); destruct (H rho) as [_ Hm].
  pose proof (tm_eq_dsubst rho _ _ _ _ Huu') as Hr.
  split; [exact (has_ty_dsubst rho _ _ _ Hu') |].
  destruct (nty (tshift rho T)) eqn:N;
    try (apply E_trans with (tm_dsubst rho u); [exact (E_sym _ _ _ _ Hr) | exact Hm]).
  - apply IH with (papp (tm_dshift (tm_dsubst rho u)) (dvar 0)); [apply HAm | exact Hm | |].
    + eapply tm_eq_line, E_conv; [exact Hr | exact E].
    + eapply has_ty_line, T_conv; [exact (has_ty_dsubst rho _ _ _ Hu') | exact E].
  - destruct Hm as [Hm Hd]; split.
    + apply E_trans with (tm_dsubst rho u); [exact (E_sym _ _ _ _ Hr) | exact Hm].
    + apply compty_conv with (TEl (tm_dsubst rho u)); [exact Hd |].
      rewrite (nty_U _ _ N) in E; apply TE_El, E_conv with (ty_dsubst rho A); assumption.
Qed.

(** * Reification *)

(** The identity stage of a predicate of positive level. *)
Lemma comp_id n T v Gamma A u :
  comp (S n) T v Gamma A u -> comp1 (comp n) (compty n) T v Gamma A u.
Proof.
  intros H; specialize (H dvar); rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
  exact H.
Qed.

Lemma compty_id n T Gamma A :
  compty (S n) T Gamma A -> compty1 (comp n) (compty n) T Gamma A.
Proof.
  intros H; specialize (H dvar); rewrite dctx_id, ty_dsubst_id in H.
  exact H.
Qed.

Lemma comp_typed n T v Gamma A u : comp (S n) T v Gamma A u -> has_ty Gamma u A.
Proof. intros H; apply (comp_id _ _ _ _ _ _ H). Qed.

(** A computable type equals its normal type. *)
Theorem reify_ty n T Gamma A : compty (S n) T Gamma A -> ty_eq Gamma A (nty T).
Proof. intros H; apply (compty_id _ _ _ _ H). Qed.

(** A computable term equals the readback of its value, with the fuel
    of the value. *)
Theorem reify n T v Gamma A u :
  tren dvar T T -> vren dvar v v -> fuel T v <= n ->
  compty n T Gamma A -> comp n T v Gamma A u ->
  tm_eq Gamma u (readback (fuel T v) T v) A.
Proof.
  revert T v Gamma A u; induction n as [| n IH]; intros T v Gamma A u HT Hv Hn HA H;
    [unfold fuel in Hn; lia |].
  apply compty_id in HA; apply comp_id in H.
  destruct HA as (E & _ & HAm); destruct H as [Hu Hm].
  destruct (nty T) eqn:N; try exact Hm; [| exact (proj1 Hm)].
  destruct HAm as (HL & _ & _).
  unfold nty, tfuel in N; cbn [readback_ty] in N.
  destruct (T dvar) as [| L e0 e1 | |] eqn:ET; try discriminate N.
  injection N as <- <- <-.
  assert (Hu' : has_ty Gamma u (TPath (readback_ty (rdepth (RTPath L e0 e1)) (tline T))
                  (readback (rdepth (RTPath L e0 e1)) (tend d0 T) (vend0 T))
                  (readback (rdepth (RTPath L e0 e1)) (tend d1 T) (vend1 T))))
    by exact (T_conv _ _ _ _ Hu E).
  assert (Hk : fuel (tline T) (vline v) <= rdepth (T dvar) + vdepth (v dvar)).
  { unfold fuel; rewrite (rdepth_tline T HT), (vdepth_vline v Hv), ET.
    pose proof (vdepth_rapp (v dvar)); cbn [rline rdepth]; lia. }
  unfold fuel at 1; cbn [readback]; rewrite ET.
  rewrite (readback_fuel _ (tline T) (vline v) (tline_ren T HT) (vline_ren v Hv))
    by (rewrite <- ET; exact Hk).
  eapply E_conv; [| exact (TE_sym _ _ _ E)].
  eapply E_trans; [exact (E_path_eta _ _ _ _ _ Hu') |].
  apply E_plam.
  - apply IH; [apply tline_ren, HT | apply vline_ren, Hv | unfold fuel in Hn; lia | exact HL | exact Hm].
  - cbn [tm_dsubst1 tm_dsubst dsubst dscons]; fold (tm_dsubst1 d0 (tm_dshift u)).
    rewrite tm_dsubst1_shift; exact (E_papp0 _ _ _ _ _ Hu').
  - cbn [tm_dsubst1 tm_dsubst dsubst dscons]; fold (tm_dsubst1 d1 (tm_dshift u)).
    rewrite tm_dsubst1_shift; exact (E_papp1 _ _ _ _ _ Hu').
Qed.
