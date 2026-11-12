(** Computability of C1c's Kan operation for closed terms at Σ types,
    given it at smaller types: [com] is [com_sigma], a pair whose first
    component is a [com] in the line of the first components and whose
    second is a [com] in the line of the second, over the filling of the
    first; filling is computable when [com] is at the weakened line.

    Source: Written here, following C1c's OpenKanSigma.v, whose case of
    Σ types this file restates for the closed predicates
    (ClosedComputability.v, ClosedTypes.v), without renamings, and
    through it the equation of [com] in Σ types of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.8 (p. 445), after Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19
    (1), filling, (14) (pp. 23–24), and case Si-C (pp. 25–26). Its
    [ckan_comp_sigma] states the first conclusion of Theorem 4.19 (1),
    the composition computable, from any [r] to any [r'] where the
    theorem's goes from [i0] to [i1]; the second, the composition forced
    equal to its reduct, is not stated. Filling is here a composition
    from [r] to a fresh dimension, computable when [com] is at the
    weakened line ([ccomp_fill]), where the paper's is a composition
    along the connection [i ∧ j] (p. 24).

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianPiSigma Require Export ClosedKan ComPiSigmaSteps.
Import ListNotations.

(** * Projections and families at the stage itself *)

Lemma ccomp_proj A B u :
  ccomp (TSigma A B) u -> ccomp A (fst u) /\ ccomp (ty_subst1 (fst u) B) (snd u).
Proof.
  intros H; rewrite ccomp_sigma in H; destruct H as [_ H]; specialize (H dvar).
  rewrite tm_dsubst_id, !ty_dsubst_id in H; exact H.
Qed.

Lemma ccompfam_here A B :
  ccompfam A B ->
  ccompty A /\ (forall a, ccomp A a -> ccompty (ty_subst1 a B)) /\
  (forall a a', ccomp A a -> ccomp A a' -> tm_eq [] [] a a' A ->
     ty_eq [] [] (ty_subst1 a B) (ty_subst1 a' B)).
Proof. intros H; specialize (H dvar); rewrite !ty_dsubst_id in H; exact H. Qed.

(** * Filling *)

(** Filling is the [com] to a fresh dimension in the weakened line, so
    it is computable when [com] is there. *)
Lemma ccomp_fill A r r' a t b :
  ckan_comp (ty_dsubst (dup dshift) A) ->
  kan_ok [] [] A r r' a t b -> ccompty A ->
  ccomp_on (cshift a) A t -> ccomp (ty_dsubst1 r A) b ->
  ccomp A (fill A r a t b).
Proof.
  intros IH HK HtyA Hton Hb.
  pose proof (kan_ok_fill _ _ _ _ _ _ _ _ HK) as HKf; cbn [cshift_ctx map] in HKf.
  pose proof (IH _ _ _ _ _ HKf) as H.
  rewrite ty_dsubst1_fill in H; apply H.
  - apply ccompty_dsubst, HtyA.
  - change (cshift (cshift a)) with (cshift (csubst dshift a)); rewrite <- csubst_up_shift.
    apply ccomp_on_dsubst, Hton.
  - pose proof (ccomp_dsubst dshift _ _ Hb) as Hs.
    replace (ty_dsubst1 (dshift_dim r) (ty_dsubst (dup dshift) A))
      with (ty_dsubst dshift (ty_dsubst1 r A)); [exact Hs |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** * The components of [com_sigma] *)

Lemma com_sigma_ccomp A B r r' a t b :
  (forall C, ty_size C < ty_size (TSigma A B) -> ckan_comp C) ->
  kan_ok [] [] (TSigma A B) r r' a t b -> ccompty (TSigma A B) ->
  ccomp_on (cshift a) (TSigma A B) t -> ccomp (ty_dsubst1 r (TSigma A B)) b ->
  ccomp (ty_dsubst1 r' A) (fst (com_sigma A B r r' a t b)) /\
  ccomp (ty_subst1 (fst (com_sigma A B r r' a t b)) (ty_dsubst1 r' B))
    (snd (com_sigma A B r r' a t b)).
Proof.
  intros IH HK HtyA Hton Hb.
  pose proof HtyA as Hfam; rewrite ccompty_sigma in Hfam; destruct Hfam as (_ & Hfam).
  destruct (ccompfam_here _ _ Hfam) as (HA & HBf & _).
  destruct (Hfam (dscons r' dvar)) as (HAr & HBr & HBreq);
    fold (ty_dsubst1 r' A) (ty_dsubst1 r' B) in HAr, HBr, HBreq.
  pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ HK) as HK1.
  assert (Hon1 : ccomp_on (cshift a) A (fst t)).
  { intros theta Hth; specialize (Hton theta Hth); cbn [ty_dsubst tm_dsubst] in Hton |- *.
    exact (proj1 (ccomp_proj _ _ _ Hton)). }
  unfold ty_dsubst1 in Hb; cbn [ty_dsubst] in Hb; apply ccomp_proj in Hb as [Hb1 Hb2].
  fold (ty_dsubst1 r A) (ty_dsubst1 r B) in Hb1, Hb2.
  pose proof (has_ty_com_sigma _ _ _ _ _ _ _ _ _ (C_nil _) HK) as Hcs.
  unfold ty_dsubst1 in Hcs; cbn [ty_dsubst] in Hcs; fold (ty_dsubst1 r' A) (ty_dsubst1 r' B) in Hcs.
  (* The first component: a [com] in the line [A]. *)
  pose proof (IH A ltac:(simpl; lia) r r' a (fst t) (fst b) HK1 HA Hon1 Hb1) as Hc1.
  pose proof (com_sigma_fst _ _ _ _ _ _ _ _ _ (C_nil _) HK) as Hf.
  assert (Hfst : ccomp (ty_dsubst1 r' A) (fst (com_sigma A B r r' a t b)))
    by exact (ccomp_tm_eq _ _ _ HAr Hc1 (E_sym _ _ _ _ _ Hf) (T_fst _ _ _ _ _ Hcs)).
  split; [exact Hfst |].
  (* The second: a [com] in the line [B] over the filling [F] of the
     first. *)
  pose proof (ccomp_fill A r r' a (fst t) (fst b)
    (IH (ty_dsubst (dup dshift) A) ltac:(rewrite ty_size_dsubst; simpl; lia)) HK1 HA Hon1 Hb1)
    as HF.
  set (F := fill A r a (fst t) (fst b)) in *.
  assert (Hon2 : ccomp_on (cshift a) (ty_subst1 F B) (snd t)).
  { (* On [α], [F] is the tube's first component. *)
    intros theta Hth; specialize (Hton theta Hth); cbn [ty_dsubst tm_dsubst] in Hton |- *.
    apply ccomp_proj in Hton as [H1 H2].
    rewrite ty_dsubst_subst1.
    apply ccomp_conv with (ty_subst1 (fst (tm_dsubst theta t)) (ty_dsubst theta B)); [| exact H2].
    destruct (Hfam theta) as (_ & _ & Heq).
    apply Heq; [exact H1 | exact (ccomp_dsubst theta _ _ HF) |].
    pose proof (fill_tube _ _ _ _ _ _ _ _ HK1) as Ht; cbn [cshift_ctx map] in Ht.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Ht theta) as Ht'.
    apply E_sym, (tm_eq_cof_le _ _ _ _ _ _ Ht'); intros c [<- | []]; exact Hth. }
  assert (Hb2' : ccomp (ty_dsubst1 r (ty_subst1 F B)) (snd b)).
  { (* At [r], [F] is the [com] from [r] to [r], the base's first
       component. *)
    unfold F; rewrite ty_dsubst1_subst1, fill_dsubst1.
    assert (HK1r : kan_ok [] [] A r r a (fst t) (fst b)) by exact HK1.
    destruct (Hfam (dscons r dvar)) as (_ & _ & Heq); fold (ty_dsubst1 r A) (ty_dsubst1 r B) in Heq.
    pose proof (E_com_refl _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ HK1r)
      (Entailment.E_refl _ r)) as Hrefl.
    apply ccomp_conv with (ty_subst1 (fst b) (ty_dsubst1 r B)); [| exact Hb2].
    apply Heq; [exact Hb1 | | apply E_sym, Hrefl].
    exact (IH A ltac:(simpl; lia) r r a (fst t) (fst b) HK1r HA Hon1 Hb1). }
  pose proof (IH (ty_subst1 F B) ltac:(rewrite ty_size_subst1; simpl; lia) r r' a
    (snd t) (snd b) (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ (C_nil _) HK) (HBf _ HF) Hon2 Hb2')
    as Hsnd.
  unfold F in Hsnd; rewrite ty_dsubst1_subst1, fill_dsubst1 in Hsnd.
  pose proof (HBreq _ _ Hfst Hc1 Hf) as HBe.
  apply ccomp_tm_eq with (com (ty_subst1 F B) r r' a (snd t) (snd b)).
  - exact (HBr _ Hfst).
  - exact (ccomp_conv _ _ _ (TE_sym _ _ _ _ HBe) Hsnd).
  - apply E_conv with (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B));
      [| exact (TE_sym _ _ _ _ HBe)].
    apply E_sym, com_sigma_snd; [apply C_nil | exact HK].
  - exact (T_snd _ _ _ _ _ Hcs).
Qed.

(** * [com] at a Σ type *)

(** [com] is [com_sigma], whose components the lemma above makes
    computable at every stage. *)
Theorem ckan_comp_sigma A B :
  (forall C, ty_size C < ty_size (TSigma A B) -> ckan_comp C) -> ckan_comp (TSigma A B).
Proof.
  intros IH r r' a t b HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (ccompty_dsubst (dscons r' dvar) _ HtyA) as HtyR.
  apply ccomp_tm_eq with (com_sigma A B r r' a t b);
    [exact HtyR | | apply E_sym, E_com_sigma, Hcom | exact Hcom].
  pose proof (has_ty_com_sigma _ _ _ _ _ _ _ _ _ (C_nil _) HK) as Hcs.
  unfold ty_dsubst1 in Hcs |- *; cbn [ty_dsubst] in Hcs |- *.
  apply ccomp_sigma; split; [exact Hcs |]; intros rho.
  rewrite tm_dsubst_com_sigma.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  pose proof (ccomp_on_dsubst _ _ _ (dup rho) Hton) as Hr; rewrite csubst_up_shift in Hr.
  pose proof (ccompty_dsubst (dup rho) _ HtyA) as Hty.
  pose proof (ccomp_dsubst rho _ _ Hb) as Hbr.
  cbn [ty_dsubst] in Hr, Hty.
  assert (Hc : forall s C, ty_dsubst rho (ty_dsubst (dscons s dvar) C)
                         = ty_dsubst1 (dsubst rho s) (ty_dsubst (dup rho) C))
    by (intros s C; rewrite ty_dsubst1_dup, ty_dsubst_comp; apply ty_dsubst_ext;
        intros [|n]; reflexivity).
  unfold ty_dsubst1 at 1 in Hbr; rewrite Hc in Hbr; rewrite !Hc.
  apply com_sigma_ccomp; [| exact Kr | exact Hty | exact Hr | exact Hbr].
  intros C HC; apply IH; cbn [ty_size] in HC |- *; rewrite !ty_size_dsubst in HC; exact HC.
Qed.

(** * Examples *)

(** The first projection of a computable pair of booleans is
    computable. *)
Example ccomp_fst_bool u : ccomp (TSigma TBool TBool) u -> ccomp TBool (fst u).
Proof. intros H; exact (proj1 (ccomp_proj _ _ _ H)). Qed.
