(** A composition at a Glue line off its cofibration in C4's gluing family (Gluing.v): where
    [∀z.α] fails at the composition's stage, the line is moved to the code's cofibration, the
    composition along it to [com_glue] by [E_com_glue], where GluingComGlueAligned.v's [gl_com_glue_at] glues it, and its value is
    related to the value of [com_glue] since both are tied to that term ([gkan_glue_off]). Part (n4e5f2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtGlue.v (CartesianCircle), [glued_com_at_glue].
    Departures: a line's instance is glued to its closure, so the composition's value is moved
    along its tie instead of being split stage by stage; and the Kan predicates of the parts are
    the hypotheses [gglue_parts_kan], which C3 reads from its predicate at every substitution in
    [T] and in [B].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingComGlueAligned.
From Loquat.CartesianUniverses Require Import GluingKanFiber GluingKanTieValid Presupposition.
Import ListNotations.

(** * The parts' Kan predicates *)

(** What the composition off the cofibration reads of its parts: gluing's Kan predicates at the
    filler's line of [T] where [∀z.α] holds, at [B], and at the constant lines of the fiber's parts
    and of the base at each target. *)
Record gglue_parts_kan (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) : Prop := {
  gpk_gfill : forall s, Semantics.sat (dcomp s delta) (call c0) -> forall s',
    gkan l (ty_dsubst (dup dshift) T0) (cenv_shift s' (cenv_shift dshift (cenv_shift s rho))) (dcomp s' (dup (dcomp s delta)));
  gpk_gbase : forall s, gkan l B0 (cenv_shift s rho) (dcomp s delta);
  gpk_gfib : forall r' s, decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true ->
    gfiber_parts_kan l (ty_dshift (ty_dsubst1 r' T0)) (ty_dshift (ty_dsubst1 r' B0)) (cenv_shift s rho) (dcomp s delta);
  gpk_gtgt : forall r', gkan l (ty_dshift (ty_dsubst1 r' B0)) rho delta
}.

(** * The case *)

Section Off.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (K : gglue_parts_kan l c0 T0 f0 B0 rho delta).

Local Notation Ac := (TGlue c0 T0 f0 B0).
(** A composition glued where [∀z.α] fails. *)
Theorem gkan_glue_off : gkan l Ac rho delta.
Proof.
  intros Delta A' r r' a t b T B H.
  destruct (gglue_line_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoff H)
    as (a1 & T' & f' & B' & PB & EB & PT & ET & PF & EF & DB & DT & DF & Q & Pa).
  pose proof Pa as (H1 & H2 & Pr).
  set (a2 := csubst (dup delta) c0) in *.
  assert (Hy : forall y, entails [y] y) by (intros y; apply Entailment.E_hyp; now left).
  (* the line at the code's cofibration *)
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ Q)) as W1.
  assert (Q1 : ty_eq [] (dshift_ctx Delta) (TGlue a1 T' f' B') (TGlue a2 T' f' B')).
  { inversion W1; subst.
    apply TE_glue; [exact W1 | exact H1 | exact H2 | apply TE_refl; assumption | apply Typing.E_refl; assumption | apply TE_refl; assumption]. }
  pose proof (TE_trans _ _ _ _ _ Q Q1) as QL.
  assert (Pa2 : gglue_parts c0 T0 f0 B0 (cenv_shift dshift rho) (dup delta) PB PT EF (dshift_ctx Delta) a2 T' f' B')
    by exact (conj (Hy _) (conj (Hy _) Pr)).
  (* the parts *)
  destruct K as [GKL GK HP KG].
  pose proof (gl_com_glue_at l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H T' f' B' QL GKL
    PB EB PT ET PF EF DB DT DF Pa2 GK (HP _) (KG _)) as (O & Y).
  (* the composition, as [com_glue] *)
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HK.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ HK QL) as HK'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hc'.
  pose proof (kan_ok_com_eq _ _ _ _ _ _ _ _ HK QL) as E1.
  pose proof (ty_eq_dsubst1 [] _ _ _ (dsubst delta r') QL) as QS.
  pose proof (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ (E_com_glue _ _ _ _ _ _ _ _ _ _ _ Hc') (TE_sym _ _ _ _ QS))) as Ec.
  pose proof (gl_one_conv _ _ _ _ _ _ _ _ _ _ G O (TE_refl _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ QS))) (E_sym _ _ _ _ _ Ec)) as O1.
  (* its value, by the tie of each side to [com_glue] *)
  pose proof (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G H) as Tc.
  pose proof (gtie_conv _ _ _ _ _ _ (tm_eq_ty_refl _ _ _ _ Ec) Ec Tc) as Tc'.
  pose proof HK as (_ & _ & Hb & _).
  pose proof (gtie_cper _ _ _ _ _ _ _ _ G (has_ty_wf_ctx _ _ _ _ Hb) (creg_eval _ _ _ G) (creg_eval _ _ _ G)
    (gty_rel_end _ _ _ _ _ _ G (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) Y Tc') as P1.
  destruct O1 as (Pg & Eg & D & He).
  exists Pg, Eg; split; [exact D |].
  exact (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ G P1 D (ex_intro _ Pg (ex_intro _ Eg (conj D He)))).
Qed.

End Off.

(** * Examples *)

(** A composition at a line of Glue types of booleans, off its cofibration. *)
Example gkan_glue_off_bool l c0 f0 B0 rho delta : cereg rho -> decide [] (csubst delta (call c0)) = false ->
  gglue_parts_kan l c0 TBool f0 B0 rho delta -> gkan l (TGlue c0 TBool f0 B0) rho delta.
Proof. intros G Hoff K; exact (gkan_glue_off _ _ _ _ _ _ _ G Hoff K). Qed.
