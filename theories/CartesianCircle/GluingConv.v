(** Closure of C3's gluing relation (Gluing.v) under judgmental
    equality: a term glued at a type is glued at every type equal to
    it, and a typed term judgmentally equal to a glued one is glued to
    the same reading. A Glue type whose cofibration holds equals its
    [T], whose shape is another, so the two closures are proved
    together, with a shape on each side matching its type's skeleton,
    by induction on the sizes of the two shapes. At the circle the
    term's equality is carried to the normal form it is related to, or
    to the composition it equals. Part (d6c2) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingConv.v (CartesianGlue),
    and through it C1c's GluingConv.v (CartesianPiSigma), after Hu, Jang
    and Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §7.2 (from p. 30). C2's departures stay; the
    case at the circle ([gs1_tm_eq]) is new.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Gluing, CartesianCircle.Injectivity,
    CartesianCircle.Presupposition, CartesianCircle.Functionality,
    CartesianCircle.Renaming, CartesianCircle.DimStability,
    CartesianCircle.ContextLaws, CartesianInterval.Decision,
    CartesianInterval.Entailment, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianInterval Require Entailment.
From Loquat.CartesianCircle Require Export Gluing.
From Loquat.CartesianCircle Require Import Injectivity Presupposition Functionality Renaming
  DimStability ContextLaws.
Import ListNotations.

(** * Sizes and heads *)

Fixpoint shape_size (s : shape) : nat :=
  match s with
  | SBool => 1
  | SPi s1 s2 | SSigma s1 s2 | SGlue _ s1 s2 => S (shape_size s1 + shape_size s2)
  | SPath s1 => S (shape_size s1)
  | SS1 => 1
  end.

(** A Glue type whose cofibration holds. *)
Definition glue_in (T : ty) : bool :=
  match T with TGlue c _ _ _ => decide [] c | _ => false end.

Lemma whd_not_in T : glue_in T = false -> whd [] T = T.
Proof.
  destruct T as [| | | | c T f B |]; cbn [glue_in]; intros H; try reflexivity.
  apply whd_glue_out; intros Hc; rewrite (decide_complete _ _ Hc) in H; discriminate.
Qed.

(** * Conversion and judgmental equality *)

(** A term judgmentally equal to one glued at the circle is glued. *)
Lemma gs1_tm_eq Delta u u' a : gs1 Delta u a -> tm_eq [] Delta u u' TS1 -> gs1 Delta u' a.
Proof.
  destruct 1 as [Delta u Hu | Delta u t Ht Hu | Delta u r r' c t w t' b Hc Hu Ht Hw]; intros Huu.
  - exact (gs1_bot _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Huu))).
  - pose proof (has_ty_wf_ty _ _ _ _ (nf_of_typed _ _ _ _ Hu)) as HW.
    exact (gs1_nf _ _ _ Ht (nf_conv _ _ _ _ _ _ Hu Huu (TE_refl _ _ _ HW))).
  - exact (gs1_hcom _ _ _ _ _ _ _ _ _ Hc (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Huu) Hu) Ht Hw).
Qed.


Theorem rglued_conv_tm_eq n : forall s s' Delta T T' u u' a,
  shape_size s + shape_size s' <= n ->
  shape_skel s = shape_skel (shape_of T) -> shape_skel s' = shape_skel (shape_of T') ->
  rglued s Delta T u a -> ty_eq [] Delta T T' -> tm_eq [] Delta u u' T ->
  has_ty [] Delta u' T' -> rglued s' Delta T' u' a.
Proof.
  induction n as [| n IH]; intros s s' Delta T T' u u' a Hn Hs Hs' H HT Huu Hu';
    [destruct s; cbn in Hn; lia |].
  pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ Huu)) as Hu.
  (* the left type on its cofibration *)
  destruct (glue_in T) eqn:HnT.
  { destruct T as [| | | | c T1 f B |]; try discriminate; cbn [glue_in] in HnT.
    destruct s as [| | | | c0 s1 s2 |]; cbn in Hs; try discriminate; injection Hs as Hs1 _.
    cbn [rglued] in H; rewrite HnT in H; destruct H as [_ H].
    pose proof (TE_glue_face _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu) (decide_sound _ _ HnT)) as HF.
    cbn [shape_size] in Hn.
    exact (IH s1 s' _ _ _ _ _ _ ltac:(lia) Hs1 Hs' H (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ HF) HT)
      (E_conv _ _ _ _ _ _ Huu HF) Hu'). }
  (* the right type on its cofibration *)
  destruct (glue_in T') eqn:HnT'.
  { destruct T' as [| | | | c' T1' f' B' |]; try discriminate; cbn [glue_in] in HnT'.
    destruct s' as [| | | | c0' s1' s2' |]; cbn in Hs'; try discriminate; injection Hs' as Hs1' _.
    cbn [rglued]; rewrite HnT'; split; [exact Hu' |].
    pose proof (TE_glue_face _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu') (decide_sound _ _ HnT'))
      as HF.
    cbn [shape_size] in Hn.
    exact (IH s s1' _ _ _ _ _ _ ltac:(lia) Hs Hs1' H (TE_trans _ _ _ _ _ HT HF) Huu
      (T_conv _ _ _ _ _ Hu' HF)). }
  (* both off their cofibrations: types of one head *)
  pose proof (ty_eq_inv _ _ _ _ HT [] cof_prime_nil (cof_le_refl [])) as HE.
  unfold head_eq in HE; rewrite (whd_not_in _ HnT), (whd_not_in _ HnT') in HE.
  destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B |],
    T' as [| T1' T2' | T1' T2' | T1' t0' t1' | c' T1' f' B' |]; try (exfalso; exact HE).
  - destruct s; cbn in Hs; try discriminate; destruct s'; cbn in Hs'; try discriminate.
    cbn [rglued] in H |- *; destruct H as [_ [Hr H]]; split; [exact Hu' | split; [exact Hr |]].
    intros t Ht; exact (nf_conv _ _ _ _ _ _ (H t Ht) Huu HT).
  - destruct s as [| s1 s2 | | | |]; cbn in Hs; try discriminate; injection Hs as Hs1 Hs2.
    destruct s' as [| s1' s2' | | | |]; cbn in Hs'; try discriminate; injection Hs' as Hs1' Hs2'.
    cbn [shape_size] in Hn; cbn [rglued] in H |- *; destruct H as [_ H]; split; [exact Hu' |].
    intros xi Delta' Hxi HD b x Hxr Hx k.
    pose proof (ty_eq_ren _ _ _ _ _ _ Hxi HD HT) as E; simpl in E.
    destruct (pi_eq_inv _ _ _ _ _ E) as [E1 E2].
    assert (Hx' : forall sigma, rglued s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                                  (tm_dsubst sigma b) (x sigma)).
    { intros sigma; pose proof (rglued_typed _ _ _ _ _ (Hx sigma)) as Hb.
      pose proof (ty_eq_dsubst sigma _ _ _ (TE_sym _ _ _ _ E1)) as Es.
      refine (IH s1' s1 _ _ _ _ _ _ ltac:(lia) _ _ (Hx sigma) Es (E_refl _ _ _ _ Hb)
        (T_conv _ _ _ _ _ Hb Es)); now rewrite shape_skel_of_dsubst, shape_of_ren. }
    pose proof (rglued_typed _ _ _ _ _ (Hx' dvar)) as Hb.
    rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hb.
    refine (IH s2 s2' _ _ _ _ _ _ ltac:(lia) _ _ (H _ _ Hxi HD _ _ Hxr Hx' k) (E2 _ HD Hb) _ _).
    + unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
    + unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
    + eapply E_app; [exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Huu) | exact (E_refl _ _ _ _ Hb)].
    + eapply T_app; [exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu') | exact (T_conv _ _ _ _ _ Hb E1)].
  - destruct s as [| | s1 s2 | | |]; cbn in Hs; try discriminate; injection Hs as Hs1 Hs2.
    destruct s' as [| | s1' s2' | | |]; cbn in Hs'; try discriminate; injection Hs' as Hs1' Hs2'.
    cbn [shape_size] in Hn; cbn [rglued] in H |- *; destruct H as [_ [H1 H2]].
    split; [exact Hu' | split].
    { destruct (sigma_eq_inv _ _ _ _ _ HT) as [F1 _].
      exact (IH s1 s1' _ _ _ _ _ _ ltac:(lia) Hs1 Hs1' H1 F1 (E_fst _ _ _ _ _ _ Huu)
        (T_fst _ _ _ _ _ Hu')). }
    intros xi Delta' Hxi HD x Hxr Hx.
    pose proof (ty_eq_ren _ _ _ _ _ _ Hxi HD HT) as E; simpl in E.
    destruct (sigma_eq_inv _ _ _ _ _ E) as [E1 E2].
    pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Huu) as Eu; simpl in Eu.
    pose proof (E_fst _ _ _ _ _ _ Eu) as Ef.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD Hu) as Hr; simpl in Hr.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD Hu') as Hr'; simpl in Hr'.
    pose proof (T_fst _ _ _ _ _ Hr) as Hf; pose proof (T_fst _ _ _ _ _ Hr') as Hf'.
    assert (Hx' : forall sigma, rglued s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                                  (tm_dsubst sigma (fst (tm_ren xi u))) (x sigma)).
    { intros sigma; pose proof (ty_eq_dsubst sigma _ _ _ (TE_sym _ _ _ _ E1)) as Es.
      refine (IH s1' s1 _ _ _ _ _ _ ltac:(lia) _ _ (Hx sigma) Es _ (has_ty_dsubst sigma _ _ _ Hf)).
      - now rewrite shape_skel_of_dsubst, shape_of_ren.
      - now rewrite shape_skel_of_dsubst, shape_of_ren.
      - exact (tm_eq_dsubst sigma _ _ _ _ (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ Ef) E1)). }
    destruct (wf_sigma_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hr')) as [_ HB'].
    pose proof (TE_trans _ _ _ _ _ (E2 _ HD Hf)
      (ty_eq_subst1_arg _ _ _ _ _ _ HD HB' (T_conv _ _ _ _ _ Hf E1) (E_conv _ _ _ _ _ _ Ef E1)))
      as Eq.
    refine (IH s2 s2' _ _ _ _ _ _ ltac:(lia) _ _ (H2 _ _ Hxi HD _ Hxr Hx') Eq
      (E_snd _ _ _ _ _ _ Eu) (T_snd _ _ _ _ _ Hr')).
    + unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
    + unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
  - destruct s as [| | | s1 | |]; cbn in Hs; try discriminate; injection Hs as Hs1.
    destruct s' as [| | | s1' | |]; cbn in Hs'; try discriminate; injection Hs' as Hs1'.
    cbn [shape_size] in Hn; cbn [rglued] in H |- *; destruct H as [_ H].
    split; [exact Hu' |]; destruct HE as (EA & _ & _); intros r k.
    refine (IH s1 s1' _ _ _ _ _ _ ltac:(lia) _ _ (H r k) (ty_eq_dsubst1 [] _ _ _ r EA)
      (E_papp _ _ _ _ _ _ _ _ _ Huu (Entailment.E_refl _ _)) (T_papp _ _ _ _ _ _ r Hu')).
    + unfold ty_dsubst1; now rewrite shape_skel_of_dsubst.
    + unfold ty_dsubst1; now rewrite shape_skel_of_dsubst.
  - destruct s as [| | | | c0 s1 s2 |]; cbn in Hs; try discriminate; injection Hs as _ Hs2.
    destruct s' as [| | | | c0' s1' s2' |]; cbn in Hs'; try discriminate; injection Hs' as _ Hs2'.
    cbn [glue_in] in HnT, HnT'; cbn [shape_size] in Hn; cbn [rglued] in H |- *.
    rewrite HnT in H; rewrite HnT'; destruct H as [_ H]; split; [exact Hu' |].
    destruct HE as (Hcc & Hc'c & EB & _ & _ & Ef).
    destruct (wf_glue_inv _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu')) as (_ & _ & Hf').
    exact (IH s2 s2' _ _ _ _ _ _ ltac:(lia) Hs2 Hs2' H EB
      (E_unglue _ _ _ _ _ _ _ _ _ _ Hu Hcc Hc'c Ef Huu) (T_unglue _ _ _ _ _ _ _ Hf' Hu')).
  - destruct s; cbn in Hs; try discriminate; destruct s'; cbn in Hs'; try discriminate.
    cbn [rglued] in H |- *; destruct H as [_ H]; split; [exact Hu' |].
    exact (gs1_tm_eq _ _ _ _ H Huu).
Qed.

Corollary rglued_conv s s' Delta T T' u a :
  shape_skel s = shape_skel (shape_of T) -> shape_skel s' = shape_skel (shape_of T') ->
  rglued s Delta T u a -> ty_eq [] Delta T T' -> rglued s' Delta T' u a.
Proof.
  intros Hs Hs' H HT; pose proof (rglued_typed _ _ _ _ _ H) as Hu.
  exact (rglued_conv_tm_eq _ _ _ _ _ _ _ _ _ (le_n _) Hs Hs' H HT (E_refl _ _ _ _ Hu)
    (T_conv _ _ _ _ _ Hu HT)).
Qed.

Corollary glued_conv s s' Delta T T' u v :
  shape_skel s = shape_skel (shape_of T) -> shape_skel s' = shape_skel (shape_of T') ->
  glued s Delta T u v -> ty_eq [] Delta T T' -> glued s' Delta T' u v.
Proof.
  intros Hs Hs' H HT sigma.
  refine (rglued_conv s s' _ (ty_dsubst sigma T) _ _ _ _ _ (H sigma) (ty_eq_dsubst sigma _ _ _ HT));
    now rewrite shape_skel_of_dsubst.
Qed.

Corollary rglued_tm_eq s Delta T u u' a :
  shape_skel s = shape_skel (shape_of T) ->
  rglued s Delta T u a -> tm_eq [] Delta u u' T -> has_ty [] Delta u' T -> rglued s Delta T u' a.
Proof.
  intros Hs H Huu Hu'.
  exact (rglued_conv_tm_eq _ _ _ _ _ _ _ _ _ (le_n _) Hs Hs H
    (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hu')) Huu Hu').
Qed.

Corollary glued_tm_eq s Delta T u u' v :
  shape_skel s = shape_skel (shape_of T) ->
  glued s Delta T u v -> tm_eq [] Delta u u' T -> has_ty [] Delta u' T -> glued s Delta T u' v.
Proof.
  intros Hs H Huu Hu' sigma.
  refine (rglued_tm_eq s _ (ty_dsubst sigma T) _ _ _ _ (H sigma) (tm_eq_dsubst sigma _ _ _ _ Huu)
    (has_ty_dsubst sigma _ _ _ Hu')).
  now rewrite shape_skel_of_dsubst.
Qed.

(** * Examples *)

(** [true] is glued at a Glue type on a cofibration that holds, the
    type's [T] being [bool]. *)
Example glued_true_glue f :
  has_ty [ceq d0 d0] [] f (equiv TBool TBool) ->
  glued (SGlue (ceq d0 d0) SBool SBool) [] (TGlue (ceq d0 d0) TBool f TBool) ttrue vtrue.
Proof.
  intros Hf; assert (HW : wf_ty [] [] (TGlue (ceq d0 d0) TBool f TBool))
    by (apply W_glue; [now repeat constructor | now repeat constructor | exact Hf]).
  apply (glued_conv SBool _ [] TBool); [reflexivity | reflexivity | exact glued_true |].
  apply TE_sym, TE_glue_face; [exact HW | apply Entailment.E_refl].
Qed.
