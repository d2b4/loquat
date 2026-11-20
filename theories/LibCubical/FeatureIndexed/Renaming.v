(** Stability of the feature pilot's judgments at stage 1 under the
    renaming of term variables, at every feature set: a judgment made
    in [Γ] holds of its renaming in any well-formed [Δ] into which the
    renaming maps [Γ]; and weakening by a term variable. As in versions
    (i) and (ii), the cases of Kan composition, and of composition at
    the booleans and at a sum, take two facts of well-formed contexts as
    hypotheses: a context stays well formed under one more cofibration
    and past a dimension binder, which C5 takes from its stability under
    cofibrations and dimension substitutions ([CofStability.v],
    [DimStability.v]) and the pilot does not state.

    Source: Written here, following C5's [Renaming.v] (CartesianTarget),
    its [judg_ren] at these formers, and [ren_ok] and its laws of
    LibCubical's [ContextLaws.v]; Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.6 (the admissible weakening and exchange of
    term variables, p. 441).
    Part (p4) of the reuse plan, version (iii): one syntax indexed by a
    feature record.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.FeatureIndexed Require Export SubstLaws Typing.
Import Ops.

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with has_ty_mut := Induction for has_ty Sort Prop
  with ty_eq_mut := Induction for ty_eq Sort Prop
  with tm_eq_mut := Induction for tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut, tm_eq_mut.

(** In a module of its own, since LibCubical's [TermSubst.v],
    [DimSubst.v] and version (i)'s renaming state lemmas of the same
    names. *)
Module IndexRen.

Section Renaming.
Context {F : Features}.
Local Notation ty := (ty F).
Local Notation tm := (tm F).
Local Notation var := (var F).
Local Notation wf_ctx := (wf_ctx F).
Local Notation wf_ty := (wf_ty F).
Local Notation has_ty := (has_ty F).
Local Notation ty_eq := (ty_eq F).
Local Notation tm_eq := (tm_eq F).

(** [ren_ok ξ Γ Δ]: [ξ] maps each variable of [Γ] to one of [Δ] of the
    renamed type. *)
Definition ren_ok (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).

Lemma ty_ren_up_shift xi (A : ty) : ty_ren (up_ren xi) (ty_ren S A) = ty_ren S (ty_ren xi A).
Proof. rewrite !ty_ren_comp; apply ty_ren_ext; reflexivity. Qed.

Lemma tm_ren_up_shift xi (t : tm) : tm_ren (up_ren xi) (tm_ren S t) = tm_ren S (tm_ren xi t).
Proof. rewrite !tm_ren_comp; apply tm_ren_ext; reflexivity. Qed.

Lemma ty_ren_subst1 xi u (C : ty) :
  ty_ren xi (ty_subst1 u C) = ty_subst1 (tm_ren xi u) (ty_ren (up_ren xi) C).
Proof.
  unfold ty_subst1; rewrite ty_ren_subst, ty_subst_ren.
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma tm_ren_subst1 xi u (t : tm) :
  tm_ren xi (tm_subst1 u t) = tm_subst1 (tm_ren xi u) (tm_ren (up_ren xi) t).
Proof.
  unfold tm_subst1; rewrite tm_ren_subst, tm_subst_ren.
  apply tm_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_ren_dsubst1 xi r (A : ty) : ty_ren xi (ty_dsubst1 r A) = ty_dsubst1 r (ty_ren xi A).
Proof. symmetry; apply ty_dsubst_ren. Qed.

Lemma tm_ren_dsubst1 xi r (t : tm) : tm_ren xi (tm_dsubst1 r t) = tm_dsubst1 r (tm_ren xi t).
Proof. symmetry; apply tm_dsubst_ren. Qed.

Lemma ren_ok_up xi Gamma Delta (A : ty) :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (A :: Gamma) (ty_ren xi A :: Delta).
Proof.
  intros H n B Hn; inversion Hn; subst; cbn [up_ren]; rewrite ty_ren_up_shift;
    constructor; auto.
Qed.

Lemma ren_ok_shift Gamma (B : ty) : ren_ok S Gamma (B :: Gamma).
Proof. intros n A Hn; now apply in_there. Qed.

Lemma ren_ok_in xi Gamma Delta n (A : ty) :
  ren_ok xi Gamma Delta -> in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).
Proof. intros H; apply H. Qed.

Lemma in_ctx_dshift Gamma n (A : ty) :
  in_ctx Gamma n A -> in_ctx (dshift_ctx Gamma) n (ty_dshift A).
Proof. induction 1; unfold ty_dshift; rewrite ty_dsubst_ren; constructor; auto. Qed.

Lemma in_ctx_dshift_inv Gamma n (B : ty) :
  in_ctx (dshift_ctx Gamma) n B -> exists A, B = ty_dshift A /\ in_ctx Gamma n A.
Proof.
  intros H; remember (dshift_ctx Gamma) as G eqn:E; revert Gamma E.
  induction H as [G0 C | G0 C D m Hm IH]; intros [|C' Gamma'] E; try discriminate E;
    injection E as -> ->.
  - exists (ty_ren S C'); split; [symmetry; apply ty_dsubst_ren | constructor].
  - destruct (IH Gamma' eq_refl) as [A [-> HA]].
    exists (ty_ren S A); split; [symmetry; apply ty_dsubst_ren | now constructor].
Qed.

Lemma ren_ok_dshift xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
Proof.
  intros H n B Hn; destruct (in_ctx_dshift_inv _ _ _ Hn) as [A [-> HA]].
  unfold ty_dshift; rewrite <- ty_dsubst_ren; apply in_ctx_dshift, H, HA.
Qed.

(** Renaming commutes with Π's composition. *)
Lemma tm_ren_com_pi (g : On (has_pi F)) xi (A B0 : ty) r r' a (t b : tm) :
  tm_ren xi (com_pi g A B0 r r' a t b)
  = com_pi g (ty_ren xi A) (ty_ren (up_ren xi) B0) r r' a (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_pi, fill, coe; cbv zeta; cbn [tm_ren ty_ren tm_dsubst up_ren].
  rewrite !tm_ren_up_shift, !ty_ren_up_shift, <- ty_dsubst_ren, ty_ren_up_shift,
    ty_ren_subst, ty_subst_ren.
  f_equal; f_equal; apply ty_subst_ext; intros [|n]; cbn [scons up_ren]; [|reflexivity].
  cbn [tm_ren tm_dsubst up_ren]; now rewrite <- ty_dsubst_ren, ty_ren_up_shift.
Qed.

(** Under [sumrec]'s binder, the types of its branches. *)
Lemma ty_ren_sumrec_inl (g : On (has_sum F)) xi (C : ty) :
  ty_ren (up_ren xi) (sumrec_inl_ty g C) = sumrec_inl_ty g (ty_ren (up_ren xi) C).
Proof.
  unfold sumrec_inl_ty; rewrite ty_ren_subst, ty_subst_ren.
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_ren_sumrec_inr (g : On (has_sum F)) xi (C : ty) :
  ty_ren (up_ren xi) (sumrec_inr_ty g C) = sumrec_inr_ty g (ty_ren (up_ren xi) C).
Proof.
  unfold sumrec_inr_ty; rewrite ty_ren_subst, ty_subst_ren.
  apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

(** * The statements of stability, and the two facts of contexts *)

Definition ren_wf_ty phi Gamma (A : ty) := forall xi Delta,
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Delta (ty_ren xi A).
Definition ren_has_ty phi Gamma (t : tm) A := forall xi Delta,
  ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
  has_ty phi Delta (tm_ren xi t) (ty_ren xi A).
Definition ren_ty_eq phi Gamma (A A1 : ty) := forall xi Delta,
  ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
  ty_eq phi Delta (ty_ren xi A) (ty_ren xi A1).
Definition ren_tm_eq phi Gamma (t u : tm) A := forall xi Delta,
  ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
  tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).

Definition cof_stable := forall phi a Delta,
  wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
Definition dshift_stable := forall phi Delta,
  wf_ctx phi Delta -> wf_ctx (cshift_ctx phi) (dshift_ctx Delta).

(** * Stability under renaming

    Each rule's case: instantiate the statement of each premise at the
    renaming and the target context, lifted past the premise's binder
    or its dimension binder; rewrite the renamed types and terms; apply
    the rule, and close its premises with the instances, the two facts
    of contexts and the rules that type a binder. *)

#[local] Hint Unfold ren_wf_ty ren_has_ty ren_ty_eq ren_tm_eq cof_stable dshift_stable
  : ren_motives.
#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 ty_ren_dsubst1 tm_ren_dsubst1
  ty_ren_up_shift tm_ren_up_shift tm_ren_com_pi ty_ren_sumrec_inl ty_ren_sumrec_inr
  : ren_eqs.
#[local] Hint Resolve C_cons W_bool W_El W_sum ren_ok_in : ren_hints.

Local Ltac rnorm := repeat progress (cbn [ty_ren tm_ren up_ren] in *;
  autorewrite with ren_eqs in *).

Local Ltac rcase R :=
  intros; autounfold with ren_motives in *;
  let xi := fresh "xi" in let Delta := fresh "Delta" in
  let Hxi := fresh "Hxi" in let HD := fresh "HD" in
  intros xi Delta Hxi HD;
  repeat match goal with
  | IH : forall x : nat -> nat, _ |- _ =>
      first [ specialize (IH xi Delta Hxi)
            | specialize (IH xi _ (ren_ok_dshift _ _ _ Hxi))
            | specialize (IH (up_ren xi) _ (ren_ok_up _ _ _ _ Hxi)) ];
      try specialize (IH HD)
  end;
  rnorm; eapply R; eauto with ren_hints.

Theorem judg_ren : cof_stable -> dshift_stable ->
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> ren_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> ren_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> ren_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> ren_tm_eq phi Gamma t u A).
Proof.
  intros Hcof Hdsh; apply judg_mut; intros; try exact I; [>
    rcase W_bool | rcase W_pi | rcase W_U | rcase W_El | rcase W_sum |
    rcase T_var |
    rcase T_true | rcase T_false | rcase T_if | rcase T_lam | rcase T_app |
    rcase T_com | rcase T_abort | rcase T_split | rcase T_conv | rcase T_cU
    | rcase T_cbool | rcase T_cpi | rcase T_clift |
    rcase T_inl | rcase T_inr | rcase T_sumrec | rcase T_csum | rcase TE_refl | rcase
    TE_sym | rcase TE_trans | rcase TE_pi | rcase TE_absurd | rcase
    TE_split | rcase TE_El | rcase TE_El_U | rcase TE_El_bool | rcase
    TE_El_pi | rcase TE_El_lift | rcase TE_sum | rcase TE_El_sum |
    rcase E_refl | rcase E_sym | rcase
    E_trans | rcase E_conv | rcase E_if | rcase E_lam | rcase E_app | rcase
    E_com | rcase E_split | rcase E_cpi | rcase E_clift |
    rcase E_inl | rcase E_inr | rcase E_sumrec | rcase E_csum | rcase E_if_true |
    rcase E_if_false | rcase E_sumrec_inl | rcase E_sumrec_inr |
    rcase E_app_beta | rcase E_lam_eta | rcase
    E_com_refl | rcase E_com_tube | rcase E_com_true | rcase E_com_false |
    rcase E_com_inl | rcase E_com_inr |
    rcase E_com_pi | rcase E_lift_U | rcase E_lift_bool | rcase E_lift_pi |
    rcase E_lift_sum |
    rcase E_absurd | rcase E_split_l | rcase E_split_r | rcase E_split_eta  ].
Qed.

Corollary has_ty_weaken : cof_stable -> dshift_stable -> forall phi Gamma t A B,
  has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
  has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof.
  intros Hcof Hdsh phi Gamma t A B H HB.
  exact (proj1 (proj2 (proj2 (judg_ren Hcof Hdsh))) _ _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

End Renaming.

End IndexRen.
