(** Computability of C1c's Kan operation for closed terms at Π types,
    given it at smaller types, and at every type: [com] is [com_pi], a
    λ whose body, applied to a computable argument [u], is a [com] in
    the codomain at the filler of the coercion of [u], with the tube
    and the base applied to that filler and to the coercion of [u] to
    [r]. Coercion is a [com] with the empty tube, so it is computable
    when [com] is. With the cases of [bool], paths and Σ, [com] is
    computable at every closed line, by induction on its size.

    Source: Written here, following C1c's OpenKanPi.v, whose case of Π
    types and whose computability of [com] at every type this file
    restates for the closed predicates (ClosedComputability.v,
    ClosedTypes.v), without renamings, and through it the equation of
    [com] in Π types of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.9 (p. 446), after Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23),
    here its case Pi-C (p. 25). Its [ckan_comp_pi] and [ccomp_com] state
    the first conclusion of the theorem's (1), the composition
    computable, from any [r] to any [r'] where the theorem's goes from
    [i0] to [i1]; the second, the composition forced equal to its
    reduct, is not stated.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianPiSigma Require Export ClosedKanPath ClosedKanSigma.
Import ListNotations.

(** * Coercion *)

(** No stage satisfies the empty cofibration. *)
Lemma ccomp_on_cbot A t : ccomp_on cbot A t.
Proof. intros rho H; exfalso; exact (Semantics.consistent H). Qed.

Lemma ccomp_coe A r r' u :
  ckan_comp A -> ccompty A -> ccomp (ty_dsubst1 r A) u -> ccomp (ty_dsubst1 r' A) (coe A r r' u).
Proof.
  intros IH HA Hu; apply IH; [| exact HA | apply ccomp_on_cbot | exact Hu].
  apply kan_ok_coe; [exact (ccompty_wf _ HA) | exact (ccomp_typed _ _ Hu)].
Qed.

(** * Application at the stage itself *)

Lemma ccomp_app_here A B u a :
  ccomp (TPi A B) u -> ccomp A a -> ccomp (ty_subst1 a B) (app u a).
Proof.
  intros H Ha; rewrite ccomp_pi in H; destruct H as [_ H].
  specialize (H dvar a); rewrite tm_dsubst_id, !ty_dsubst_id in H; exact (H Ha).
Qed.

(** * [com_pi] applied *)

Lemma com_pi_app_ccomp A B r r' a t b u :
  (forall C, ty_size C < ty_size (TPi A B) -> ckan_comp C) ->
  kan_ok [] [] (TPi A B) r r' a t b -> ccompty (TPi A B) ->
  ccomp_on (cshift a) (TPi A B) t -> ccomp (ty_dsubst1 r (TPi A B)) b ->
  ccomp (ty_dsubst1 r' A) u ->
  ccomp (ty_subst1 u (ty_dsubst1 r' B)) (app (com_pi A B r r' a t b) u).
Proof.
  intros IH HK HtyA Hton Hb Hu.
  pose proof HtyA as Hfam; rewrite ccompty_pi in Hfam; destruct Hfam as (_ & Hfam).
  destruct (ccompfam_here _ _ Hfam) as (HA & HBf & _).
  destruct (Hfam (dscons r' dvar)) as (_ & HBr & HBreq);
    fold (ty_dsubst1 r' A) (ty_dsubst1 r' B) in HBr, HBreq.
  assert (HIA : ckan_comp A) by (apply IH; simpl; lia).
  pose proof (ccomp_typed _ _ Hu) as Hu'.
  pose proof (kan_ok_coe [] [] A r' r u (ccompty_wf _ HA) Hu') as HKc.
  pose proof (kan_ok_pi_app _ _ _ _ _ _ _ _ _ u (C_nil _) HK Hu') as HK1.
  (* The filler [F] of the coercion of [u] from [r'], and the coercion
     to [r] and to [r'], are computable. *)
  pose proof (ccomp_fill A r' r cbot abort u
    (IH (ty_dsubst (dup dshift) A) ltac:(rewrite ty_size_dsubst; simpl; lia))
    HKc HA (ccomp_on_cbot _ _) Hu) as HF.
  pose proof (ccomp_coe _ r' r _ HIA HA Hu) as Hc.
  pose proof (ccomp_coe _ r' r' _ HIA HA Hu) as Hc'.
  set (F := fill A r' cbot abort u) in *.
  (* The tube applied to [F], computable where [α] holds. *)
  assert (Hon : ccomp_on (cshift a) (ty_subst1 F B) (app t F)).
  { intros theta Hth; specialize (Hton theta Hth); cbn [ty_dsubst] in Hton.
    rewrite ty_dsubst_subst1; cbn [tm_dsubst].
    exact (ccomp_app_here _ _ _ _ Hton (ccomp_dsubst theta _ _ HF)). }
  (* The base applied to the coercion of [u] to [r], at which [F] is
     that coercion. *)
  assert (Hb' : ccomp (ty_dsubst1 r (ty_subst1 F B)) (app b (coe A r' r u))).
  { unfold F; rewrite ty_dsubst1_subst1, fill_dsubst1.
    unfold ty_dsubst1 in Hb; cbn [ty_dsubst] in Hb; fold (ty_dsubst1 r A) (ty_dsubst1 r B) in Hb.
    exact (ccomp_app_here _ _ _ _ Hb Hc). }
  pose proof (IH (ty_subst1 F B) ltac:(rewrite ty_size_subst1; simpl; lia) r r' a
    (app t F) (app b (coe A r' r u)) HK1 (HBf _ HF) Hon Hb') as Hcom.
  unfold F in Hcom; rewrite ty_dsubst1_subst1, fill_dsubst1 in Hcom.
  (* At [r'], [F] is [u]. *)
  pose proof (E_com_refl _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ r' _ _ _ HKc)
    (Entailment.E_refl _ r')) as Hrefl.
  pose proof (HBreq _ _ Hc' Hu Hrefl) as HBe.
  pose proof (has_ty_com_pi _ _ _ _ _ _ _ _ _ (C_nil _) HK) as Hcp.
  unfold ty_dsubst1 in Hcp; cbn [ty_dsubst] in Hcp.
  apply ccomp_tm_eq with (com (ty_subst1 F B) r r' a (app t F) (app b (coe A r' r u))).
  - exact (HBr _ Hu).
  - exact (ccomp_conv _ _ _ HBe Hcom).
  - apply E_sym, com_pi_app; [apply C_nil | exact HK | exact Hu'].
  - exact (T_app _ _ _ _ _ _ Hcp Hu').
Qed.

(** * [com] at a Π type *)

(** [com] is [com_pi], whose applications the lemma above makes
    computable at every stage. *)
Theorem ckan_comp_pi A B :
  (forall C, ty_size C < ty_size (TPi A B) -> ckan_comp C) -> ckan_comp (TPi A B).
Proof.
  intros IH r r' a t b HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (ccompty_dsubst (dscons r' dvar) _ HtyA) as HtyR.
  apply ccomp_tm_eq with (com_pi A B r r' a t b);
    [exact HtyR | | apply E_sym, E_com_pi, Hcom | exact Hcom].
  pose proof (has_ty_com_pi _ _ _ _ _ _ _ _ _ (C_nil _) HK) as Hcp.
  unfold ty_dsubst1 in Hcp |- *; cbn [ty_dsubst] in Hcp |- *.
  apply ccomp_pi; split; [exact Hcp |]; intros rho u Hu.
  rewrite tm_dsubst_com_pi.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  pose proof (ccomp_on_dsubst _ _ _ (dup rho) Hton) as Hr; rewrite csubst_up_shift in Hr.
  pose proof (ccompty_dsubst (dup rho) _ HtyA) as Hty.
  pose proof (ccomp_dsubst rho _ _ Hb) as Hbr.
  cbn [ty_dsubst] in Hr, Hty.
  assert (Hc : forall s C, ty_dsubst rho (ty_dsubst (dscons s dvar) C)
                         = ty_dsubst1 (dsubst rho s) (ty_dsubst (dup rho) C))
    by (intros s C; rewrite ty_dsubst1_dup, ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|n]; reflexivity).
  unfold ty_dsubst1 at 1 in Hbr; rewrite Hc in Hbr.
  rewrite !Hc in Hu |- *.
  apply com_pi_app_ccomp; [| exact Kr | exact Hty | exact Hr | exact Hbr | exact Hu].
  intros C HC; apply IH; cbn [ty_size] in HC |- *; rewrite !ty_size_dsubst in HC; exact HC.
Qed.

(** * Computability of [com] *)

(** Huber's Theorem 4.19 (1), for C1c's closed terms: by induction on
    the size of the line, from the cases of each type former. *)
Theorem ccomp_com A r r' a t b :
  kan_ok [] [] A r r' a t b -> ccompty A ->
  ccomp_on (cshift a) A t -> ccomp (ty_dsubst1 r A) b ->
  ccomp (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert r r' a t b; change (ckan_comp A).
  induction A as [[| A B | A B | B a0 a1] IH] using ty_size_ind.
  - exact ckan_comp_bool.
  - exact (ckan_comp_pi A B IH).
  - exact (ckan_comp_sigma A B IH).
  - exact (ckan_comp_path B a0 a1 IH).
Qed.

(** * Examples *)

(** Coercion along a computable line of closed types is computable. *)
Example ccomp_coe_any A r r' u :
  ccompty A -> ccomp (ty_dsubst1 r A) u -> ccomp (ty_dsubst1 r' A) (coe A r r' u).
Proof.
  intros HA Hu; apply ccomp_coe; [| exact HA | exact Hu].
  intros s s' a t b; apply ccomp_com.
Qed.
