(** The Kan predicate of C5's gluing family (GluingKan.v's [gkan]) at the
    natural numbers ([gkan_nat]), the empty type ([gkan_empty]) and unit
    ([gkan_unit]): at a type whose clause is [bool]'s, a line glued at one
    stage to the type has a normal form there, so it equals the type, and
    the composition is glued by its relation at the type
    (GluingComGnf.v), as GluingKanLeaves.v's [gkan_bool] proves at [bool];
    [gkan_gnf] states that proof over the type. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingKanLeaves.v ([gkan_bool]).
    C4 has none of the three types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingComGnf.
From Loquat.CartesianTarget Require Import Presupposition NfOfUnique.
Import ListNotations.

(** * A type whose clause is [bool]'s *)

Section KanGnf.

(** A type [X] whose clause is [bool]'s, that no substitution of dimensions moves, that reads
    back as itself, and whose compositions are related stage by stage. *)
Variables (l : nat) (X : ty).
Hypotheses (HXs : forall sigma, ty_dsubst sigma X = X)
  (HXw : forall Gamma, wf_ctx [] Gamma -> wf_ty [] Gamma X)
  (HXn : forall Gamma, wf_ctx [] Gamma -> nfty_of Gamma X X)
  (HXr : forall m rho delta N, readback_ty m X rho delta = Some N -> N = X)
  (HXi : forall rho delta P E, glu l X rho delta P E -> gty_same P (tyof X rho delta) /\
     gtm_same E (fun Gamma T u c => gbase X rho delta Gamma T u c /\ gnf Gamma X u c))
  (HXg : forall rho delta, glu l X rho delta (tyof X rho delta)
     (fun Gamma T u c => gbase X rho delta Gamma T u c /\ gnf Gamma X u c))
  (HXc : forall Delta r r' a T B rho delta t b, cereg rho ->
     kan_ok [] Delta X (dsubst delta r) (dsubst delta r') (csubst delta a) t b ->
     (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
        gnf (dctx sigma Delta) X (tm_dsubst (dscons x sigma) t) (ctube T rho delta sigma x)) ->
     (forall sigma, gnf (dctx sigma Delta) X (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))) ->
     forall sigma, gnf (dctx sigma Delta) X
       (tm_dsubst sigma (com X (dsubst delta r) (dsubst delta r') (csubst delta a) t b))
       (comp_shift sigma (ceval (com X r r' a T B) rho delta))).

Lemma gty_one_tyof_gnf rho delta Gamma T : gty_one l X rho delta Gamma T -> tyof X rho delta Gamma T.
Proof. intros (P & E & D & Hp); exact (proj1 (proj1 (HXi _ _ _ _ D) _ _) Hp). Qed.

Lemma gl_one_gnf rho delta Gamma T u c : gl_one l X rho delta Gamma T u c -> gnf Gamma X u c.
Proof. intros (P & E & D & He); exact (proj2 (proj1 (proj2 (HXi _ _ _ _ D) _ _ _ _) He)). Qed.

Lemma tyof_eq_gnf rho delta Gamma T : wf_ctx [] Gamma -> tyof X rho delta Gamma T -> ty_eq [] Gamma T X.
Proof.
  intros HD (N & (m & Hm) & HN & _); rewrite (HXr _ _ _ _ Hm) in HN.
  exact (nfty_of_unique _ _ _ _ HN (HXn _ HD)).
Qed.

Theorem gkan_gnf rho delta : cereg rho -> gkan l X rho delta.
Proof.
  intros G Delta A' r r' a t b T B H.
  destruct (gcom_line_closed l X _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ HW Hg => tyof_eq_gnf _ _ _ _ HW (gty_one_tyof_gnf _ _ _ _ Hg)) H) as (HD & Q & HK').
  destruct H as [HL HK Ht _ Hb _ _ _].
  pose proof (gty_one_tyof_gnf _ _ _ _ (gty_one_end _ _ _ _ _ _ (dsubst delta r') G (HL dvar _))) as Ty.
  pose proof (creg_eval (com X r r' a T B) _ delta G) as Rc.
  exists (tyof X rho (dscons (dsubst delta r') delta)),
    (fun Gamma T u c => gbase X rho (dscons (dsubst delta r') delta) Gamma T u c /\ gnf Gamma X u c).
  split; [apply HXg |].
  split; [exact (Logic.conj Rc (Logic.conj (has_ty_kan _ _ _ _ _ _ _ _ HK) Ty)) |].
  assert (Hb' : forall sigma, gnf (dctx sigma Delta) X (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).
  { intros sigma; exact (gl_one_gnf _ _ _ _ _ _ (Hb sigma)). }
  pose proof (HXc Delta r r' a T B rho delta t b G HK' (fun sigma x Hs => gl_one_gnf _ _ _ _ _ _ (Ht sigma x Hs)) Hb' dvar) as Gc.
  rewrite dctx_id, tm_dsubst_id in Gc.
  pose proof (kan_ok_com_eq _ _ _ _ _ _ _ _ HK' (TE_sym _ _ _ _ Q)) as E.
  unfold ty_dsubst1 in E; rewrite HXs in E.
  exact (gnf_conv _ _ _ _ _ _ (gnf_ext _ _ _ _ _ (comp_eq_shift_dvar _ Rc) Gc) (TE_refl _ _ _ (HXw _ HD)) E).
Qed.

End KanGnf.

(** * The three types *)

Theorem gkan_nat l rho delta : cereg rho -> gkan l TNat rho delta.
Proof.
  apply (gkan_gnf l TNat (fun _ => eq_refl) (fun _ H => W_nat _ _ H) (fun _ H => nt_nat _ H)).
  - intros [| m] rho0 delta0 N Hm; cbn in Hm; congruence.
  - exact (glu_nat_inv l (gels l)).
  - intros rho0 delta0; apply glu_nat; [apply gty_same_refl | apply gtm_same_refl].
  - intros Delta r r' a T B rho0 delta0 t b G HK Ht Hb; exact (gnf_com_nat Delta r r' a T B rho0 delta0 t b G HK Ht Hb).
Qed.

Theorem gkan_empty l rho delta : cereg rho -> gkan l TEmpty rho delta.
Proof.
  apply (gkan_gnf l TEmpty (fun _ => eq_refl) (fun _ H => W_empty _ _ H) (fun _ H => nt_empty _ H)).
  - intros [| m] rho0 delta0 N Hm; cbn in Hm; congruence.
  - exact (glu_empty_inv l (gels l)).
  - intros rho0 delta0; apply glu_empty; [apply gty_same_refl | apply gtm_same_refl].
  - intros Delta r r' a T B rho0 delta0 t b G HK Ht Hb; exact (gnf_com_empty Delta r r' a T B rho0 delta0 t b G HK Ht Hb).
Qed.

Theorem gkan_unit l rho delta : cereg rho -> gkan l TUnit rho delta.
Proof.
  apply (gkan_gnf l TUnit (fun _ => eq_refl) (fun _ H => W_unit _ _ H) (fun _ H => nt_unit _ H)).
  - intros [| m] rho0 delta0 N Hm; cbn in Hm; congruence.
  - exact (glu_unit_inv l (gels l)).
  - intros rho0 delta0; apply glu_unit; [apply gty_same_refl | apply gtm_same_refl].
  - intros Delta r r' a T B rho0 delta0 t b _ HK _ _; exact (gnf_com_unit Delta r r' a T B rho0 delta0 t b HK).
Qed.

(** * Examples *)

(** Compositions at [nat] are related under an environment out of fuel. *)
Example gkan_nat_bot l : gkan l TNat (fun _ _ _ => RBot) dvar.
Proof.
  apply gkan_nat; intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
