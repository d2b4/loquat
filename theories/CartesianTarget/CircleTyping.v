(** The typing of the circle's eliminator and of the right sides of its
    equations in C5: the inversion of [s1ind], the right sides of
    Sterling and Angiuli's equations of [ind_S1] at [loop] and on a
    composition in [S1], and of the congruence of [ind_S1].

    Source: Written here, following C4's CircleTyping.v
    (CartesianUniverses), whose statements and proofs hold unchanged over
    C5's judgments, and through it for the rules of the circle of
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Fig. 2 (p. 4), and the equation of [ind_S1] on
    [hcom_S1] that their Fig. 11 (p. 21) implements on [fhcom], to which Fig.
    10 takes [hcom_S1], Fig. 2's caption leaving the syntactic rule to their
    reference [9], whose right side KanEquations.v's [s1ind_com] states. That
    right side is typed as C2's right sides of [com] are (ComPiSigmaTyping.v,
    CartesianGlue): its line is the motive at the filling of the composition,
    which is the tube on [α] (FillTyping.v's [fill_tube]), the base at [r]
    ([fill_base]) and the composition at [r'] ([ComLaws.v]'s [fill_dsubst1]).

    The proofs of the right sides are LibCubical.CircleTyping's, taken at
    this row's judgments; the row keeps the inversion and the laws of
    its syntax that the library takes.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export FillTyping TypingInversion.
From Loquat.CartesianTarget Require Import Functionality.
From Loquat.LibCubical Require CircleTyping.
Import ListNotations.

(** * Inversion *)

Lemma s1ind_inv phi Gamma C b l x X :
  has_ty phi Gamma (s1ind C b l x) X ->
  wf_ty phi (TS1 :: Gamma) C /\ has_ty phi Gamma b (ty_subst1 tbase C) /\
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) /\
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) /\
  tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) /\
  has_ty phi Gamma x TS1.
Proof.
  intros H; remember (s1ind C b l x) as w eqn:E; induction H; inversion E; subst; auto.
  now repeat split.
Qed.

(** * Laws of the motive *)

(** The motive weakened past a dimension, at a term, then at a
    dimension. *)
Lemma ty_dsubst1_motive s u C :
  ty_dsubst1 s (ty_subst1 u (ty_dshift C)) = ty_subst1 (tm_dsubst1 s u) C.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_subst1, ty_dsubst_dscons_dshift, ty_dsubst_id.
  reflexivity.
Qed.

(** The tube of [s1ind_com] at a dimension. *)
Lemma tm_dsubst1_s1ind_tube s C b l t :
  tm_dsubst1 s (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) t)
  = s1ind C b l (tm_dsubst1 s t).
Proof.
  unfold tm_dsubst1, tm_dshift; cbn [tm_dsubst].
  rewrite ty_dsubst_dscons_dshift, ty_dsubst_id, !tm_dsubst_comp, tm_dsubst_id.
  f_equal; etransitivity; [| apply tm_dsubst_id]; apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** The lemmas below are LibCubical.CircleTyping's, taken at this row's
    syntax, judgments, definitions, rules and lemmas: [gen x] applies
    the library's [x] to them. *)

Local Notation gen x := (x dim cof d0 d1 dvar dshift dup cshift cshift_ctx ceq cor entails cof_le
  ty tm ty_dshift tm_dshift tm_dsubst ty_dsubst1 tm_dsubst1 dshift_ctx ty_subst1
  TS1 tbase tloop s1ind com fill s1ind_com wf_ctx wf_ty has_ty ty_eq tm_eq kan_ok
  (fun _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl)
  ty_dsubst1_motive tm_dsubst1_s1ind_tube fill_dsubst1
  CartesianInterval_Conj.Entailment.E_or_l CartesianInterval_Conj.Entailment.E_or_r CartesianInterval_Conj.Entailment.E_refl cof_le_tl
  T_conv T_base T_loop T_s1ind T_com TE_refl TE_sym TE_trans Typing.E_refl E_sym E_trans E_conv
  E_loop_end E_s1ind
  (proj1 (proj2 (proj2 judg_wf_ctx))) wf_ctx_dshift wf_ctx_cof_weaken has_ty_cof_weaken
  (proj2 (proj2 (proj2 (proj2 judg_cof_le)))) has_ty_dsubst1 tm_eq_dsubst1 has_ty_dshift
  ty_eq_dshift wf_ty_subst1 ty_eq_subst1 ty_eq_subst1_arg s1ind_inv com_inv
  has_ty_fill fill_tube fill_base).

(** * The right sides *)

(** [l] and an equal [l'] agree at an endpoint of the loop, at the
    motive at [base]. *)
Lemma tm_eq_loop_end phi Gamma C l l' e :
  wf_ctx phi Gamma -> wf_ty phi (TS1 :: Gamma) C ->
  entails phi (cor (ceq e d0) (ceq e d1)) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 e l) (tm_dsubst1 e l') (ty_subst1 tbase C).
Proof. apply (gen LibCubical.CircleTyping.tm_eq_loop_end). Qed.

(** The right side of the congruence of [s1ind], given its parts
    typed. *)
Lemma has_ty_s1ind_eq phi Gamma C C' b b' l l' x x' X :
  has_ty phi Gamma (s1ind C b l x) X ->
  ty_eq phi (TS1 :: Gamma) C C' -> wf_ty phi (TS1 :: Gamma) C' ->
  tm_eq phi Gamma b b' (ty_subst1 tbase C) -> has_ty phi Gamma b' (ty_subst1 tbase C) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma x x' TS1 -> has_ty phi Gamma x' TS1 ->
  has_ty phi Gamma (s1ind C' b' l' x') (ty_subst1 x C).
Proof. apply (gen LibCubical.CircleTyping.has_ty_s1ind_eq). Qed.

Lemma has_ty_s1ind_loop phi Gamma C b l r X :
  has_ty phi Gamma (s1ind C b l (tloop r)) X ->
  has_ty phi Gamma (tm_dsubst1 r l) (ty_subst1 (tloop r) C).
Proof. apply (gen LibCubical.CircleTyping.has_ty_s1ind_loop). Qed.

Lemma has_ty_s1ind_com phi Gamma C b l r r' a t u X :
  has_ty phi Gamma (s1ind C b l (com TS1 r r' a t u)) X ->
  has_ty phi Gamma (s1ind_com C b l r r' a t u) (ty_subst1 (com TS1 r r' a t u) C).
Proof. apply (gen LibCubical.CircleTyping.has_ty_s1ind_com). Qed.
