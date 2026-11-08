(** The typing of the right side of the composition in C5's universes:
    when [com (TU l) r r' α t b] has the premises of a [com], [com_u]
    of [ComU.v] has type [TU l]. Its system of codes is [t⟨r'/z⟩] under
    [α] and [b] under [r = r'], which agree where both hold; its system
    of equivalences is the coercion of the line [El t] from [r'] to [r]
    with the paper's [e] under [α], and the identity equivalence under
    [r = r'], which agree where both hold: there the coercion is the
    identity, and [e] the identity's proof [e'].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.12 (p. 450), where [e] is [e'] transported
    along the line of [isEquiv(λx.coe^{z:r'→z}_T(x))], "which agrees
    with [e'] under [r = r'] as required".

    C4's [ComUTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export IsEquivTyping TypingInversion FillTyping.
Import ListNotations.

(** * Coercion along a line of codes *)

Lemma ty_dsubst1_El_ren r t :
  ty_dsubst1 r (TEl (tm_ren S t)) = ty_ren S (TEl (tm_dsubst1 r t)).
Proof.
  change (TEl (tm_dsubst1 r (tm_ren S t)) = TEl (tm_ren S (tm_dsubst1 r t))).
  now rewrite tm_ren_dsubst1.
Qed.

Lemma coe_body_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi (TEl (tm_dsubst1 r t) :: Gamma) (coe (TEl (tm_ren S t)) r r' (var 0))
    (ty_ren S (TEl (tm_dsubst1 r' t))).
Proof.
  intros Ht; pose proof (wf_ty_dsubst1 _ _ _ r Ht) as Hr.
  assert (HG : wf_ctx psi (TEl (tm_dsubst1 r t) :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ Hr) | exact Hr]).
  eapply has_ty_at; [apply has_ty_coe | apply ty_dsubst1_El_ren].
  - exact (wf_ty_weaken _ _ _ _ Ht (wf_ctx_dshift _ _ HG)).
  - rewrite ty_dsubst1_El_ren; apply T_var; [exact HG | apply in_here].
Qed.

Lemma coe_fun_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi Gamma (coe_fun t r r') (TPi (TEl (tm_dsubst1 r t)) (ty_ren S (TEl (tm_dsubst1 r' t)))).
Proof.
  intros Ht; pose proof (wf_ty_dsubst1 _ _ _ r Ht) as Hr.
  apply T_lam; [exact Hr | | now apply coe_body_typed].
  exact (wf_ty_weaken _ _ _ _ (wf_ty_dsubst1 _ _ _ r' Ht)
           (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ Hr) Hr)).
Qed.

(** Where [r = r'], the coercion is the identity. *)
Lemma coe_fun_refl psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) -> entails psi (ceq r r') ->
  tm_eq psi Gamma (coe_fun t r r') id_fun
    (TPi (TEl (tm_dsubst1 r t)) (ty_ren S (TEl (tm_dsubst1 r' t)))).
Proof.
  intros Ht Hr; unfold coe_fun, id_fun; apply E_lam; [exact (wf_ty_dsubst1 _ _ _ r Ht) |].
  pose proof (coe_body_typed _ _ _ r r' Ht) as Hc.
  eapply tm_eq_at; [apply E_com_refl; [| exact Hr] | apply ty_dsubst1_El_ren].
  eapply has_ty_at; [exact Hc | symmetry; apply ty_dsubst1_El_ren].
Qed.

(** The line of [is_equiv] along which [coe_is_equiv] coerces, at [s]. *)
Lemma ty_dsubst1_is_equiv_line t r' s :
  ty_dsubst1 s (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
    (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)))
  = is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 s t)) (coe_fun t r' s).
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_is_equiv, tm_dsubst_coe_fun; cbn [ty_dsubst].
  f_equal; [f_equal; apply tm_dsubst1_shift |]; f_equal; [| apply dsubst_shift_dim].
  rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id].
  apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.


(** A line of codes along [z], shifted under a fresh dimension. *)
Lemma line_El_wf psi Gamma t :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  wf_ty (cshift_ctx (cshift_ctx psi)) (dshift_ctx (dshift_ctx Gamma))
    (TEl (tm_dsubst (dup dshift) t)).
Proof.
  intros Ht; pose proof (proj1 (proj2 judg_dsubst) _ _ _ Ht (dup dshift)) as H.
  rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in H; exact H.
Qed.

(** The paper's [e], typed: the identity's proof coerced along the line
    of [isEquiv(λx.coe^{z:r'→z}_T(x))] from [r'] to [r]. *)
(** The line of [is_equiv] types along which [coe_is_equiv] coerces. *)
Lemma is_equiv_line_wf psi Gamma t r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma)
    (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
       (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0))).
Proof.
  intros Ht; pose proof (wf_ty_dsubst1 _ _ _ r' Ht) as HA.
  apply is_equiv_wf; [exact (wf_ty_dshift _ _ _ HA) | exact Ht |].
  eapply has_ty_at;
    [exact (coe_fun_typed _ _ _ (dshift_dim r') (dvar 0) (line_El_wf _ _ _ Ht)) |].
  rewrite tm_dsubst1_fill_tube; do 2 f_equal; dext.
Qed.

Lemma coe_is_equiv_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi Gamma (coe_is_equiv t r r')
    (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r)).
Proof.
  intros Ht; pose proof (wf_ty_dsubst1 _ _ _ r' Ht) as HA.
  pose proof (is_equiv_line_wf _ _ _ r' Ht) as HL.
  unfold coe_is_equiv; eapply has_ty_at;
    [apply (has_ty_coe _ _ _ r' r _ HL) | apply ty_dsubst1_is_equiv_line].
  rewrite ty_dsubst1_is_equiv_line.
  apply T_conv with (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r' t)) id_fun);
    [now apply id_is_equiv_typed |].
  apply is_equiv_eq_fun; [exact HA | exact HA | now apply id_fun_typed |].
  apply E_sym, coe_fun_refl; [exact Ht | apply CartesianInterval_Conj.Entailment.E_refl].
Qed.

#[local] Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; simpl in *; tauto.

(** * The typing of [com_u] *)

Theorem has_ty_com_u phi Gamma l r r' a t b :
  kan_ok phi Gamma (TU l) r r' a t b -> has_ty phi Gamma (com_u r r' a t b) (TU l).
Proof.
  intros (_ & Ht & Hb & Etb); change (ty_dsubst1 r (TU l)) with (TU l) in Hb, Etb.
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hb) as HG.
  set (c := cor a (ceq r r')); set (Sy := tsplit a (tm_dsubst1 r' t) (ceq r r') b).
  assert (Hline : forall psi, incl (a :: phi) psi ->
    has_ty (cshift a :: cshift_ctx psi) (dshift_ctx Gamma) t (TU l)).
  { intros psi Hi; apply (has_ty_incl _ _ _ _ _ Ht).
    intros x [<- | Hx]; [now left | right; apply (incl_map cshift Hi); now right]. }
  assert (HEl : forall psi, incl (a :: phi) psi ->
    wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t)).
  { intros psi Hi; apply (W_El _ _ l), (has_ty_incl _ _ _ _ _ (Hline _ Hi)).
    intros x [<- | Hx]; [apply (incl_map cshift Hi); now left | exact Hx]. }
  assert (Hr' : forall psi, incl (a :: phi) psi -> has_ty psi Gamma (tm_dsubst1 r' t) (TU l)).
  { intros psi Hi; apply (has_ty_dsubst1 _ _ _ (TU l) r'), (has_ty_incl _ _ _ _ _ (Hline _ Hi)).
    intros x [<- | Hx]; [apply (incl_map cshift Hi); now left | exact Hx]. }
  assert (Ebr : forall psi, incl (a :: phi) psi -> tm_eq psi Gamma (tm_dsubst1 r t) b (TU l))
    by (intros psi Hi; exact (tm_eq_incl _ _ _ _ _ _ Etb Hi)).
  assert (Err : forall psi, incl (a :: phi) psi -> entails psi (ceq r r') ->
    tm_eq psi Gamma (tm_dsubst1 r' t) b (TU l)).
  { intros psi Hi Hr; apply E_trans with (tm_dsubst1 r t); [apply E_sym | now apply Ebr].
    pose proof (tm_eq_dim_cof psi Gamma r r' (cshift a) t (TU l) Hr (Hline _ Hi)) as E.
    rewrite csubst1_shift in E; apply (tm_eq_incl _ _ _ _ _ _ E).
    intros x [<- | Hx]; [apply Hi; now left | exact Hx]. }
  assert (HS : has_ty (c :: phi) Gamma Sy (TU l)).
  { apply T_split.
    - apply CartesianInterval_Conj.Entailment.E_hyp; now left.
    - now apply W_U, wf_ctx_cof_weaken.
    - apply Hr'; incl_tac.
    - now apply has_ty_cof_weaken, has_ty_cof_weaken.
    - apply Err; [incl_tac | apply CartesianInterval_Conj.Entailment.E_hyp; now left]. }
  assert (HSy : forall psi, incl (c :: phi) psi -> has_ty psi Gamma Sy (TU l))
    by (intros psi Hi; exact (has_ty_incl _ _ _ _ _ HS Hi)).
  assert (HElb : forall psi, incl phi psi -> wf_ty psi Gamma (TEl b))
    by (intros psi Hi; exact (W_El _ _ l _ (has_ty_incl _ _ _ _ _ Hb Hi))).
  assert (ESb : forall psi, incl (c :: phi) psi -> entails psi (ceq r r') ->
    ty_eq psi Gamma (TEl b) (TEl Sy)).
  { intros psi Hi Hr; apply (TE_El _ _ l), E_sym, E_split_r; [now apply HSy | exact Hr]. }
  unfold com_u; fold c Sy; apply T_cglue; [exact Hb | exact HS |].
  apply T_split.
  - apply CartesianInterval_Conj.Entailment.E_hyp; now left.
  - apply equiv_wf; [exact (W_El _ _ l _ HS) | apply HElb; incl_tac].
  - (* Under [α], the coercion of the line. *)
    assert (HtA : wf_ty (cshift_ctx (a :: c :: phi)) (dshift_ctx Gamma) (TEl t))
      by (apply HEl; incl_tac).
    apply T_conv with (equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t))).
    + apply pair_equiv_typed;
        [exact (wf_ty_dsubst1 _ _ _ r' HtA) | exact (wf_ty_dsubst1 _ _ _ r HtA)
        | now apply coe_fun_typed | now apply coe_is_equiv_typed].
    + apply equiv_eq; [exact (wf_ty_dsubst1 _ _ _ r' HtA) | exact (wf_ty_dsubst1 _ _ _ r HtA) | |].
      * apply (TE_El _ _ l), E_sym, E_split_l;
          [apply HSy; incl_tac | apply CartesianInterval_Conj.Entailment.E_hyp; now left].
      * apply (TE_El _ _ l), Ebr; incl_tac.
  - (* Where [r = r'], the identity. *)
    apply T_conv with (equiv (TEl b) (TEl b)); [apply id_equiv_typed, HElb; incl_tac |].
    apply equiv_eq; [apply HElb; incl_tac | apply HElb; incl_tac | | apply TE_refl, HElb; incl_tac].
    apply ESb; [incl_tac | apply CartesianInterval_Conj.Entailment.E_hyp; now left].
  - (* Where both hold, the two agree. *)
    set (psi := ceq r r' :: a :: c :: phi).
    assert (Hr : entails psi (ceq r r')) by (apply CartesianInterval_Conj.Entailment.E_hyp; now left).
    assert (Hr2 : entails psi (ceq r' r)) by now apply dim_conv_sym.
    assert (HtA : wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t)) by (apply HEl; incl_tac).
    assert (HA : wf_ty psi Gamma (TEl b)) by (apply HElb; incl_tac).
    pose proof (wf_ty_dsubst1 _ _ _ r' HtA) as HA'; pose proof (wf_ty_dsubst1 _ _ _ r HtA) as HB0.
    assert (EA' : ty_eq psi Gamma (TEl (tm_dsubst1 r' t)) (TEl b))
      by (apply (TE_El _ _ l), Err; [incl_tac | exact Hr]).
    assert (EB0 : ty_eq psi Gamma (TEl (tm_dsubst1 r t)) (TEl b))
      by (apply (TE_El _ _ l), Ebr; incl_tac).
    pose proof (coe_fun_typed _ _ t r' r HtA) as Hf.
    pose proof (coe_fun_refl _ _ t r' r HtA Hr2) as Ef.
    apply E_conv with (equiv (TEl b) (TEl b));
      [| apply equiv_eq;
         [exact HA | exact HA | apply ESb; [incl_tac | exact Hr] | now apply TE_refl]].
    assert (EP : ty_eq psi Gamma (TPi (TEl (tm_dsubst1 r' t)) (ty_ren S (TEl (tm_dsubst1 r t))))
      (TPi (TEl b) (ty_ren S (TEl b)))).
    { apply TE_pi; [exact HA' | exact EA' |].
      apply ty_eq_weaken; [| exact EB0].
      apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA') | exact HA']. }
    unfold id_equiv, equiv; apply E_pair.
    + apply W_pi; [exact HA | apply wf_ty_weaken; [exact HA |]].
      apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA].
    + exact (is_equiv_fam_wf _ _ _ _ HA HA).
    + now apply E_conv with (TPi (TEl (tm_dsubst1 r' t)) (ty_ren S (TEl (tm_dsubst1 r t)))).
    + eapply tm_eq_at; [| symmetry; apply is_equiv_subst1].
      apply E_trans with (id_is_equiv (TEl (tm_dsubst1 r' t))).
      * apply E_conv
          with (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r));
          [| now apply is_equiv_eq_ty].
        pose proof (coe_is_equiv_typed _ _ t r r' HtA) as He.
        rewrite <- ty_dsubst1_is_equiv_line in He |- *.
        unfold coe_is_equiv, coe in He |- *; now apply E_com_refl.
      * apply E_conv with (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r' t)) id_fun).
        { apply (id_is_equiv_code_eq _ _ l);
            [apply Hr'; incl_tac | apply Err; [incl_tac | exact Hr]]. }
        apply is_equiv_eq; try assumption; [now apply id_fun_typed |].
        apply E_sym, E_conv with (TPi (TEl (tm_dsubst1 r' t)) (ty_ren S (TEl (tm_dsubst1 r t))));
          [exact Ef |].
        apply TE_pi; [exact HA' | now apply TE_refl |].
        apply ty_eq_weaken; [apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA') | exact HA'] |].
        exact (TE_trans _ _ _ _ _ EB0 (TE_sym _ _ _ _ EA')).
Qed.
