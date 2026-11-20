(** Part (u4c) of docs/plans/d4-d5-cons.md, in C5: the type
    [Σ (X : U l), Equiv (El b) (El X)], D5's form, with the base [b] on
    the left ([equiv_sig]), is contractible ([equiv_sig_contr_typed]).
    Its centre is [(b, id)] ([equiv_centre]); its contraction to [y]
    ([equiv_contr], [equiv_contr_typed]) is the line of pairs of the code
    of UaTyping.v's [ua b (fst y) (snd y)] at a fresh dimension [i] and
    UaEquivLine.v's line of equivalences from the identity to [snd y],
    the identity's pair where [i = 0] and [y] where [i = 1], by Σ's η.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1: the proof of Corollary 11 (p. 16), that
    [(X : U) × Equiv A X] is contractible, and Example 8 (p. 14), the
    path from an equivalence by glueing. Differences: the type [A] is the
    decoding of a code [b] at a level [l], and the type is
    [(X : U_l) × Equiv A (El X)]; the contraction is built directly from
    [ua]'s line and a line of equivalences, not from Corollary 10.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition ComGlueLaws IdentityEquivTyping
  IdentityEquiv UaTyping UaFunLine UaEquivLine UaUnglueEquiv UaEquivSigContr.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

Local Notation c0 := UaTyping.ua_c0.
Local Notation c1 := UaTyping.ua_c1.

(** * The type [Σ (X : U l), Equiv (El b) (El X)] *)

Definition equiv_sig (l : nat) (b : tm) : ty :=
  TSigma (TU l) (equiv (TEl (tm_ren S b)) (TEl (var 0))).

Lemma equiv_sig_wf phi Gamma l b : has_ty phi Gamma b (TU l) -> wf_ty phi Gamma (equiv_sig l b).
Proof.
  intros Hb; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Hb) as HC.
  assert (HC1 : wf_ctx phi (TU l :: Gamma)) by (apply Typing.C_cons; [exact HC | apply Typing.W_U, HC]).
  apply Typing.W_sigma; [apply Typing.W_U, HC |].
  apply IdentityEquivTyping.equiv_wf; apply (Typing.W_El _ _ l).
  - exact (has_ty_weaken _ _ _ _ _ Hb HC1).
  - apply Typing.T_var; [exact HC1 | constructor].
Qed.

Lemma equiv_sig_subst1 b t : ty_subst1 t (equiv (TEl (tm_ren S b)) (TEl (var 0))) = equiv (TEl b) (TEl t).
Proof.
  transitivity (equiv (ty_subst1 t (ty_ren S (TEl b))) (ty_subst1 t (TEl (var 0)))).
  - unfold ty_subst1; apply ComGlueLaws.ty_subst_equiv.
  - rewrite ty_subst1_shift; reflexivity.
Qed.

Lemma equiv_sig_dshift l b : ty_dshift (equiv_sig l b) = equiv_sig l (tm_dshift b).
Proof.
  unfold equiv_sig.
  transitivity (Syntax.TSigma (Syntax.TU l) (Syntax.ty_dsubst Syntax.dshift
    (Equivalences.equiv (Syntax.TEl (Syntax.tm_ren S b)) (Syntax.TEl (Syntax.var 0))))); [reflexivity |].
  rewrite ComGlueLaws.ty_dsubst_equiv; cbn [Syntax.ty_dsubst Syntax.tm_dsubst].
  change (Syntax.tm_dsubst Syntax.dshift (Syntax.tm_ren S b)) with (tm_dshift (tm_ren S b)).
  rewrite <- tm_ren_dshift; reflexivity.
Qed.

Lemma equiv_sig_ren l b : ty_ren S (equiv_sig l b) = equiv_sig l (tm_ren S b).
Proof.
  unfold equiv_sig.
  transitivity (Syntax.TSigma (Syntax.TU l) (Syntax.ty_ren (up_ren S)
    (Equivalences.equiv (Syntax.TEl (Syntax.tm_ren S b)) (Syntax.TEl (Syntax.var 0))))); [reflexivity |].
  rewrite ComGlueLaws.ty_ren_equiv; cbn [Syntax.ty_ren Syntax.tm_ren].
  rewrite ComGlueLaws.tm_ren_up_shift; reflexivity.
Qed.

(** * The centre [(b, id)] *)

Definition equiv_centre (b : tm) : tm := pair b (id_equiv (TEl b)).

Lemma equiv_centre_typed phi Gamma l b :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma (equiv_centre b) (equiv_sig l b).
Proof.
  intros Hb; pose proof (equiv_sig_wf _ _ _ _ Hb) as HS; unfold equiv_sig in HS |- *.
  destruct (wf_sigma_inv _ _ _ _ HS) as [HU HP].
  apply Typing.T_pair; [exact HU | exact HP | exact Hb |]; rewrite equiv_sig_subst1.
  apply IdentityEquivTyping.id_equiv_typed, (Typing.W_El _ _ l), Hb.
Qed.

Lemma equiv_centre_ren b : tm_ren S (equiv_centre b) = equiv_centre (tm_ren S b).
Proof.
  unfold equiv_centre.
  transitivity (Syntax.pair (tm_ren S b) (tm_ren S (id_equiv (TEl b)))); [reflexivity |].
  rewrite IdentityEquiv.tm_ren_id_equiv; reflexivity.
Qed.

Lemma equiv_centre_dshift b : tm_dshift (equiv_centre b) = equiv_centre (tm_dshift b).
Proof.
  unfold equiv_centre.
  transitivity (Syntax.pair (tm_dshift b) (tm_dshift (id_equiv (TEl b)))); [reflexivity |].
  exact (f_equal (Syntax.pair (tm_dshift b)) (IdentityEquiv.tm_dsubst_id_equiv _ _)).
Qed.

(** * The contraction *)

(** The line [i ↦ (ua b (fst y) (snd y) @ i, the line of equivalences)]. *)
Definition equiv_contr (b y : tm) : tm :=
  plam (pair (UaTyping.ua_line b (fst y) (snd y))
    (UaEquivLine.ua_equiv (tm_dshift b) (tm_dshift (fst y)) (tm_dshift (snd y)))).

Lemma equiv_contr_typed phi Gamma l b y :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma y (equiv_sig l b) ->
  has_ty phi Gamma (equiv_contr b y) (TPath (ty_dshift (equiv_sig l b)) (equiv_centre b) y).
Proof.
  intros Hb Hy; pose proof (equiv_sig_wf _ _ _ _ Hb) as HS.
  assert (HX : has_ty phi Gamma (fst y) (TU l)) by (unfold equiv_sig in Hy; exact (Typing.T_fst _ _ _ _ _ Hy)).
  assert (He : has_ty phi Gamma (snd y) (equiv (TEl b) (TEl (fst y)))).
  { unfold equiv_sig in Hy; pose proof (Typing.T_snd _ _ _ _ _ Hy) as H; rewrite equiv_sig_subst1 in H; exact H. }
  pose proof (UaTyping.ua_line_typed _ _ _ _ _ _ Hb HX He) as HL.
  pose proof (has_ty_dshift _ _ _ _ Hb) as Hb'; pose proof (has_ty_dshift _ _ _ _ HX) as HX'.
  pose proof (has_ty_dshift _ _ _ _ He) as He'; rewrite UaEquivSigContr.equiv_dshift in He'.
  pose proof (has_ty_dshift _ _ _ _ Hy) as Hy'; rewrite equiv_sig_dshift in Hy'.
  set (p := cshift_ctx phi) in *; set (G := dshift_ctx Gamma) in *.
  set (b' := tm_dshift b) in *; set (X' := tm_dshift (fst y)) in *; set (e' := tm_dshift (snd y)) in *.
  change (has_ty p G b' (TU l)) in Hb'; change (has_ty p G X' (TU l)) in HX'.
  change (has_ty p G e' (equiv (TEl b') (TEl X'))) in He'.
  set (L := UaTyping.ua_line b (fst y) (snd y)) in *.
  pose proof (Typing.W_El _ _ _ _ Hb') as HEb.
  assert (HLeq : ty_eq p G (TEl L) (UaFunLine.ua_glue_ty b' X' e')) by exact (Typing.TE_El_glue _ _ _ _ _ _ _ HL).
  pose proof (UaEquivLine.ua_equiv_typed _ _ _ _ _ _ Hb' HX' He') as HQ.
  assert (HQ' : has_ty p G (UaEquivLine.ua_equiv b' X' e') (equiv (TEl b') (TEl L))).
  { apply (Typing.T_conv _ _ _ _ _ HQ), equiv_eq;
      [exact HEb | exact (UaFunLine.ua_glue_ty_wf _ _ _ _ _ _ Hb' HX' He') | apply Typing.TE_refl, HEb |
       apply TE_sym, HLeq]. }
  pose proof (equiv_sig_wf _ _ _ _ Hb') as HS'; unfold equiv_sig in HS'.
  destruct (wf_sigma_inv _ _ _ _ HS') as [HU HP].
  assert (Hl : has_ty p G (pair L (UaEquivLine.ua_equiv b' X' e')) (ty_dshift (equiv_sig l b))).
  { rewrite equiv_sig_dshift; apply Typing.T_pair; [exact HU | exact HP | exact HL |].
    rewrite equiv_sig_subst1; exact HQ'. }
  (* the line's code is [b] where [i = 0] and [fst y] where [i = 1] *)
  destruct (UaTyping.ua_parts _ _ _ _ _ _ Hb HX He) as (_ & Ht & Hf).
  assert (Hc : forall c, c = c0 \/ c = c1 -> cof_le (c :: p) (cor c0 c1 :: p) /\ entails (c :: p) (cor c0 c1)).
  { intros c Hc.
    assert (Ha : entails (c :: p) (cor c0 c1))
      by (destruct Hc as [-> | ->]; [apply CartesianInterval_Conj.Entailment.E_or_l |
        apply CartesianInterval_Conj.Entailment.E_or_r]; apply E_hyp; now left).
    split; [apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof | exact Ha] | exact Ha]. }
  assert (HLface : forall c, c = c0 \/ c = c1 ->
    tm_eq (c :: p) G L (tsplit c0 b' c1 X') (TU l)).
  { intros c Hc'; destruct (Hc c Hc') as [Hle Ha].
    apply (Typing.E_cglue_face _ _ l); [eapply has_ty_incl; [exact HX' | inc_cof] |
      eapply has_ty_incl; [exact Ht | inc_cof] | eapply has_ty_incl; [exact Hf | inc_cof] | exact Ha]. }
  assert (HLend : forall c, c = c0 \/ c = c1 ->
    has_ty (c :: p) G (tsplit c0 b' c1 X') (TU l)).
  { intros c Hc'; exact (has_ty_cof_le _ _ _ _ Ht _ (proj1 (Hc c Hc'))). }
  assert (HL0 : tm_eq (c0 :: p) G L b' (TU l)).
  { apply (E_trans _ _ _ _ _ _ (HLface c0 (or_introl eq_refl))), E_split_l;
      [exact (HLend c0 (or_introl eq_refl)) | apply E_hyp; now left]. }
  assert (HL1 : tm_eq (c1 :: p) G L X' (TU l)).
  { apply (E_trans _ _ _ _ _ _ (HLface c1 (or_intror eq_refl))), E_split_r;
      [exact (HLend c1 (or_intror eq_refl)) | apply E_hyp; now left]. }
  assert (HEb0 : wf_ty (c0 :: p) G (TEl b')) by (eapply wf_ty_incl; [exact HEb | inc_cof]).
  assert (HEX1 : wf_ty (c1 :: p) G (TEl X')) by (apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact HX' | inc_cof]).
  assert (HEb1 : wf_ty (c1 :: p) G (TEl b')) by (eapply wf_ty_incl; [exact HEb | inc_cof]).
  unfold equiv_contr; fold L.
  apply (UaTyping.plam_ends_typed _ _ _ _ _ _ HS Hl); rewrite equiv_sig_dshift; unfold equiv_sig.
  - rewrite equiv_centre_dshift; unfold equiv_centre.
    apply Typing.E_pair; [eapply wf_ty_incl; [exact HU | inc_cof] | eapply wf_ty_incl; [exact HP | inc_cof] | exact HL0 |].
    rewrite equiv_sig_subst1.
    apply (Typing.E_conv _ _ _ _ _ _ (UaEquivLine.ua_equiv_end0 _ _ _ _ _ _ Hb' HX' He')).
    apply equiv_eq; [exact HEb0 | exact HEb0 | apply Typing.TE_refl, HEb0 |].
    apply TE_sym, (Typing.TE_El _ _ l), HL0.
  - apply (E_trans _ _ _ (pair (fst (tm_dshift y)) (snd (tm_dshift y))));
      [| apply E_sym, Typing.E_pair_eta; eapply has_ty_incl; [exact Hy' | inc_cof]].
    apply Typing.E_pair; [eapply wf_ty_incl; [exact HU | inc_cof] | eapply wf_ty_incl; [exact HP | inc_cof] | exact HL1 |].
    rewrite equiv_sig_subst1.
    apply (Typing.E_conv _ _ _ _ _ _ (UaEquivLine.ua_equiv_end1 _ _ _ _ _ _ Hb' HX' He')).
    apply equiv_eq; [exact HEb1 | exact HEX1 | apply Typing.TE_refl, HEb1 |].
    apply TE_sym, (Typing.TE_El _ _ l), HL1.
Qed.

(** * The contractibility *)

Definition equiv_sig_contr (b : tm) : tm :=
  pair (equiv_centre b) (lam (equiv_contr (tm_ren S b) (var 0))).

Theorem equiv_sig_contr_typed phi Gamma l b :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma (equiv_sig_contr b) (contractible (equiv_sig l b)).
Proof.
  intros Hb; pose proof (equiv_sig_wf _ _ _ _ Hb) as HS.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HS) as HCS.
  assert (HC1 : wf_ctx phi (equiv_sig l b :: Gamma))
    by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HS) | exact HS]).
  pose proof (has_ty_weaken _ _ _ _ _ Hb HC1) as Hb1.
  assert (Hy1 : has_ty phi (equiv_sig l b :: Gamma) (var 0) (equiv_sig l (tm_ren S b))).
  { rewrite <- equiv_sig_ren; apply Typing.T_var; [exact HC1 | constructor]. }
  pose proof (equiv_contr_typed _ _ _ _ _ Hb1 Hy1) as Hl.
  rewrite <- equiv_sig_ren in Hl.
  try rewrite contractible_def in HCS |- *; unfold contractible in HCS |- *.
  destruct (wf_sigma_inv _ _ _ _ HCS) as [_ HP].
  unfold equiv_sig_contr; apply Typing.T_pair; [exact HS | exact HP | exact (equiv_centre_typed _ _ _ _ Hb) |].
  rewrite <- UaUnglueEquiv.contr_snd_ty, equiv_centre_ren.
  apply Typing.T_lam; [exact HS | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hl) | exact Hl].
Qed.
