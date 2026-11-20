(** Corollary 10 in C5 (part (u3c) of docs/plans/d4-d5-cons.md): the
    type [Σ (X : U l), Equiv (El X) (El b)] of UaEquivSig.v is
    contractible ([glue_sig_contr_typed]). Its centre is [(b, id)]
    ([glue_centre]); its contraction to [y] is the line [glue_contr],
    at a fresh dimension [i] UaEquivSig.v's extension of the partial
    element [(i = 0) ↦ (b, id), (i = 1) ↦ y] on one cofibration, the
    disjunction of the two faces, split over it as UaTyping.v's line
    of [ua] is ([glue_contr_typed]).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, Corollary 10 (p. 16), by the proof of
    Lemma 5 (p. 12): the path [⟨i⟩ contr [φ ↦ u]] with
    [φ = (i = 0) ∨ (i = 1)], here the extension of the partial element
    and the centre the total element [(b, id)]. Differences: the type
    [A] is the decoding of a code [b] at a level [l], and the type is
    [(X : U_l) × Equiv (El X) A]; the centre is given, not taken as the
    extension of the empty partial element.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaUnglueEquiv UaEquivSig.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition ComGlueLaws IdentityEquivTyping
  IdentityEquiv UaTyping KanSystems.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** ** The contraction *)

Lemma equiv_dsubst sg T B :
  Syntax.ty_dsubst sg (equiv T B) = equiv (Syntax.ty_dsubst sg T) (Syntax.ty_dsubst sg B).
Proof. apply ComGlueLaws.ty_dsubst_equiv. Qed.

Lemma equiv_dshift T B : ty_dshift (equiv T B) = equiv (ty_dshift T) (ty_dshift B).
Proof. apply equiv_dsubst. Qed.

(** The centre [(b, id)]. *)
Definition glue_centre (b : tm) : tm := pair b (id_equiv (TEl b)).

Lemma glue_centre_typed phi Gamma l b :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma (glue_centre b) (glue_sig l b).
Proof.
  intros Hb; pose proof (glue_sig_wf _ _ _ _ Hb) as HS; unfold glue_sig in HS |- *.
  destruct (wf_sigma_inv _ _ _ _ HS) as [HU HP].
  apply Typing.T_pair; [exact HU | exact HP | exact Hb |]; rewrite glue_sig_subst1.
  apply IdentityEquivTyping.id_equiv_typed, (Typing.W_El _ _ l), Hb.
Qed.

Lemma glue_centre_ren b : tm_ren S (glue_centre b) = glue_centre (tm_ren S b).
Proof.
  unfold glue_centre.
  transitivity (Syntax.pair (tm_ren S b) (tm_ren S (id_equiv (TEl b)))); [reflexivity |].
  rewrite IdentityEquiv.tm_ren_id_equiv; reflexivity.
Qed.

(** The line [i ↦ glue_ext [(i = 0) ↦ (b, id), (i = 1) ↦ y]]. *)
Definition glue_contr (b y : tm) : tm :=
  plam (glue_ext (cor UaTyping.ua_c0 UaTyping.ua_c1)
    (tsplit UaTyping.ua_c0 (tm_dshift b) UaTyping.ua_c1 (fst (tm_dshift y)))
    (tsplit UaTyping.ua_c0 (tm_dshift (id_equiv (TEl b))) UaTyping.ua_c1 (snd (tm_dshift y)))
    (tm_dshift b)).

Lemma glue_contr_typed phi Gamma l b y :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma y (glue_sig l b) ->
  has_ty phi Gamma (glue_contr b y) (TPath (ty_dshift (glue_sig l b)) (glue_centre b) y).
Proof.
  intros Hb Hy; pose proof (glue_sig_wf _ _ _ _ Hb) as HS.
  pose proof (IdentityEquivTyping.id_equiv_typed _ _ _ ((Typing.W_El _ _ l) _ Hb)) as Hid.
  pose proof (has_ty_dshift _ _ _ _ Hb) as Hb'.
  pose proof (has_ty_dshift _ _ _ _ Hy) as Hy'; rewrite glue_sig_dshift in Hy'.
  pose proof (has_ty_dshift _ _ _ _ Hid) as Hid'.
  rewrite equiv_dshift in Hid'.
  set (p := cshift_ctx phi) in *; set (G := dshift_ctx Gamma) in *.
  set (b' := tm_dshift b) in *; set (y' := tm_dshift y) in *; set (i' := tm_dshift (id_equiv (TEl b))) in *.
  change (has_ty p G b' (TU l)) in Hb'.
  change (has_ty p G i' (equiv (TEl b') (TEl b'))) in Hid'.
  change (has_ty p G y' (glue_sig l b')) in Hy'.
  pose proof (Typing.W_El _ _ _ _ Hb') as HEb.
  assert (Hfy : has_ty p G (fst y') (TU l)) by (unfold glue_sig in Hy'; exact (Typing.T_fst _ _ _ _ _ Hy')).
  assert (Hsy : has_ty p G (snd y') (equiv (TEl (fst y')) (TEl b'))).
  { unfold glue_sig in Hy'; pose proof (Typing.T_snd _ _ _ _ _ Hy') as H; rewrite glue_sig_subst1 in H; exact H. }
  set (c0 := UaTyping.ua_c0) in *; set (c1 := UaTyping.ua_c1) in *.
  set (X := tsplit c0 b' c1 (fst y')).
  set (E := tsplit c0 i' c1 (snd y')).
  assert (HX : has_ty (cor c0 c1 :: p) G X (TU l)).
  { exact (UaTyping.ua_split_typed _ _ _ _ _ (Typing.W_U _ _ l (Presupposition.has_ty_wf_ctx _ _ _ _ Hb)) Hb
      (Typing.T_fst _ _ _ _ _ Hy)). }
  assert (HE : has_ty (cor c0 c1 :: p) G E (equiv (TEl X) (TEl b'))).
  { assert (HE0 : has_ty (c0 :: cor c0 c1 :: p) G i' (equiv (TEl X) (TEl b'))).
    { apply (Typing.T_conv _ _ _ (equiv (TEl b') (TEl b'))); [eapply has_ty_incl; [exact Hid' | inc_cof] |].
      apply equiv_eq; [eapply wf_ty_incl; [exact HEb | inc_cof] .. | | apply Typing.TE_refl; eapply wf_ty_incl; [exact HEb | inc_cof]].
      apply (Typing.TE_El _ _ l), E_sym, E_split_l; [eapply has_ty_incl; [exact HX | inc_cof] | apply E_hyp; now left]. }
    assert (HE1 : has_ty (c1 :: cor c0 c1 :: p) G (snd y') (equiv (TEl X) (TEl b'))).
    { apply (Typing.T_conv _ _ _ (equiv (TEl (fst y')) (TEl b'))); [eapply has_ty_incl; [exact Hsy | inc_cof] |].
      apply equiv_eq; [apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hfy | inc_cof] |
        eapply wf_ty_incl; [exact HEb | inc_cof] | | apply Typing.TE_refl; eapply wf_ty_incl; [exact HEb | inc_cof]].
      apply (Typing.TE_El _ _ l), E_sym, E_split_r; [eapply has_ty_incl; [exact HX | inc_cof] | apply E_hyp; now left]. }
    apply Typing.T_split; [apply E_hyp; now left | | exact HE0 | exact HE1 |].
    - apply IdentityEquivTyping.equiv_wf; [apply (Typing.W_El _ _ l), HX | eapply wf_ty_incl; [exact HEb | inc_cof]].
    - apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply UaTyping.ua_bot.
      all: eapply has_ty_incl; [eassumption | inc_cof]. }
  pose proof (glue_ext_typed _ _ _ _ _ _ _ Hb' HX HE) as Hl.
  assert (El : tm_eq (cor c0 c1 :: p) G (glue_ext (cor c0 c1) X E b') (pair X E) (glue_sig l b')).
  { apply glue_ext_face; [eapply has_ty_incl; [exact Hb' | inc_cof] | eapply has_ty_incl; [exact HX | inc_cof] |
      eapply has_ty_incl; [exact HE | inc_cof] | apply E_hyp; now left]. }
  change (glue_sig l b') with (glue_sig l (tm_dshift b)) in Hl.
  rewrite <- glue_sig_dshift in Hl.
  (* the line is the centre where [i = 0] and [y] where [i = 1] *)
  pose proof (glue_sig_wf _ _ _ _ Hb') as HS'; unfold glue_sig in HS', El.
  destruct (wf_sigma_inv _ _ _ _ HS') as [HU HP].
  assert (Hle : forall c, c = c0 \/ c = c1 -> cof_le (c :: p) (cor c0 c1 :: p)).
  { intros c Hc; apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof |].
    destruct Hc as [-> | ->]; [apply CartesianInterval_Conj.Entailment.E_or_l | apply CartesianInterval_Conj.Entailment.E_or_r];
      apply E_hyp; now left. }
  pose proof (Hle c0 (or_introl eq_refl)) as Hle0; pose proof (Hle c1 (or_intror eq_refl)) as Hle1.
  apply (UaTyping.plam_ends_typed _ _ _ _ _ _ HS Hl); rewrite glue_sig_dshift; unfold glue_sig.
  - apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ El Hle0)), Typing.E_pair;
      [eapply wf_ty_incl; [exact HU | inc_cof] | eapply wf_ty_incl; [exact HP | inc_cof] | |].
    + apply E_split_l; [exact (has_ty_cof_le _ _ _ _ HX _ Hle0) | apply E_hyp; now left].
    + rewrite glue_sig_subst1; apply E_split_l; [exact (has_ty_cof_le _ _ _ _ HE _ Hle0) | apply E_hyp; now left].
  - apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ El Hle1)), (E_trans _ _ _ (pair (fst y') (snd y')));
      [| apply E_sym, Typing.E_pair_eta; eapply has_ty_incl; [exact Hy' | inc_cof]].
    apply Typing.E_pair; [eapply wf_ty_incl; [exact HU | inc_cof] | eapply wf_ty_incl; [exact HP | inc_cof] | |].
    + apply E_split_r; [exact (has_ty_cof_le _ _ _ _ HX _ Hle1) | apply E_hyp; now left].
    + rewrite glue_sig_subst1; apply E_split_r; [exact (has_ty_cof_le _ _ _ _ HE _ Hle1) | apply E_hyp; now left].
Qed.
(** ** Corollary 10 *)

Definition glue_sig_contr (b : tm) : tm :=
  pair (glue_centre b) (lam (glue_contr (tm_ren S b) (var 0))).

Theorem glue_sig_contr_typed phi Gamma l b :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma (glue_sig_contr b) (contractible (glue_sig l b)).
Proof.
  intros Hb; pose proof (glue_sig_wf _ _ _ _ Hb) as HS.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HS) as HCS.
  assert (HC1 : wf_ctx phi (glue_sig l b :: Gamma))
    by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HS) | exact HS]).
  pose proof (has_ty_weaken _ _ _ _ _ Hb HC1) as Hb1.
  assert (Hy1 : has_ty phi (glue_sig l b :: Gamma) (var 0) (glue_sig l (tm_ren S b))).
  { rewrite <- glue_sig_ren; apply Typing.T_var; [exact HC1 | constructor]. }
  pose proof (glue_contr_typed _ _ _ _ _ Hb1 Hy1) as Hl.
  rewrite <- glue_sig_ren in Hl.
  try rewrite contractible_def in HCS |- *; unfold contractible in HCS |- *.
  destruct (wf_sigma_inv _ _ _ _ HCS) as [_ HP].
  unfold glue_sig_contr; apply Typing.T_pair; [exact HS | exact HP | exact (glue_centre_typed _ _ _ _ Hb) |].
  rewrite <- contr_snd_ty, glue_centre_ren.
  apply Typing.T_lam; [exact HS | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hl) | exact Hl].
Qed.
