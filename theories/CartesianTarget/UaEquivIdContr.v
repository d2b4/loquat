(** Part (u5b5) of docs/plans/d4-d5-cons.md, in C5: D5's [UA l],
    its ends kept, as a closed term ([ua_id], [ua_id_typed]). Along a path in
    [equiv_sig] from [x] to [z], the line of its codes and functions
    with a proof by identity types extended by UaIdExt.v's
    [is_equiv_id_ext] from the given proofs at the ends ([equiv_id_line],
    [equiv_id_line_typed]); at UaEquivSigLeft.v's contraction to the image by
    paths of [y] ([of_id]), a path from the centre to [y] in
    [equiv_id_sig] ([equiv_id_contr_typed]); so [equiv_id_sig l b] is
    contractible by paths ([equiv_id_sig_contr_typed]), and by identity
    types through UaPathId.v's [contr_to_id].
    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1: the proof of Corollary 11 (p. 16), that
    [(X : U) × Equiv A X] is contractible, and §9.1 (p. 24), the identity
    types. Differences: [A] is the decoding of a code [b] at a level
    [l]; equivalences have their fibres and contractibility by identity
    types, D5's with their ends kept, and the contraction is UaEquivSigLeft.v's
    by paths, mapped to them and corrected at its ends.
    System: CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.CartesianTarget Require Import UaPathId UaEquivId UaIdExt UaEquivIdSig UaEquivIdEq.
From Loquat.CartesianTarget Require UaTyping UaEquivSigLeft.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

Local Notation c0 := UaTyping.ua_c0.
Local Notation c1 := UaTyping.ua_c1.
Local Notation equiv_sig := UaEquivSigLeft.equiv_sig.
Local Notation glue_centre := UaEquivSigContr.glue_centre.

(** * A line of pairs by identity types *)

Definition equiv_id_line (b K qx qz : tm) : tm :=
  plam (id_pair (papp (tm_dshift K) (dvar 0))
    (is_equiv_id_ext (TEl (tm_dshift b)) (TEl (fst (papp (tm_dshift K) (dvar 0))))
       (fst (snd (papp (tm_dshift K) (dvar 0)))) (snd (snd (papp (tm_dshift K) (dvar 0)))) (cor c0 c1)
       (tsplit c0 (tm_dshift qx) c1 (tm_dshift qz)))).

Theorem equiv_id_line_typed phi Gamma l b x z K qx qz :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma x (equiv_sig l b) -> has_ty phi Gamma z (equiv_sig l b) ->
  has_ty phi Gamma K (TPath (ty_dshift (equiv_sig l b)) x z) ->
  has_ty phi Gamma qx (is_equiv_id (TEl b) (TEl (fst x)) (fst (snd x))) ->
  has_ty phi Gamma qz (is_equiv_id (TEl b) (TEl (fst z)) (fst (snd z))) ->
  has_ty phi Gamma (equiv_id_line b K qx qz) (TPath (ty_dshift (equiv_id_sig l b)) (id_pair x qx) (id_pair z qz)).
Proof.
  intros Hb Hx Hz HK Hqx Hqz.
  pose proof (has_ty_papp_shift _ _ _ _ _ _ HK) as HZ; rewrite UaEquivSigLeft.equiv_sig_dshift in HZ.
  pose proof (UaUnglueFace.papp_shift_end0 _ _ _ _ _ _ HK) as E0; rewrite UaEquivSigLeft.equiv_sig_dshift in E0.
  pose proof (UaUnglueFace.papp_shift_end1 _ _ _ _ _ _ HK) as E1; rewrite UaEquivSigLeft.equiv_sig_dshift in E1.
  pose proof (has_ty_dshift _ _ _ _ Hb) as Hb'.
  pose proof (has_ty_dshift _ _ _ _ Hx) as Hx'; rewrite UaEquivSigLeft.equiv_sig_dshift in Hx'.
  pose proof (has_ty_dshift _ _ _ _ Hz) as Hz'; rewrite UaEquivSigLeft.equiv_sig_dshift in Hz'.
  pose proof (has_ty_dshift _ _ _ _ Hqx) as Hqx'; rewrite ty_dshift_is_equiv_id in Hqx'.
  pose proof (has_ty_dshift _ _ _ _ Hqz) as Hqz'; rewrite ty_dshift_is_equiv_id in Hqz'.
  set (p := cshift_ctx phi) in *; set (G := dshift_ctx Gamma) in *; set (b' := tm_dshift b) in *.
  set (Z := papp (tm_dshift K) (dvar 0)) in *.
  change (has_ty p G b' (TU l)) in Hb'.
  change (has_ty p G (tm_dshift qx) (is_equiv_id (TEl b') (TEl (fst (tm_dshift x))) (fst (snd (tm_dshift x)))))
    in Hqx'.
  change (has_ty p G (tm_dshift qz) (is_equiv_id (TEl b') (TEl (fst (tm_dshift z))) (fst (snd (tm_dshift z)))))
    in Hqz'.
  destruct (equiv_sig_parts _ _ _ _ _ HZ) as (HZX & HZf & HZp).
  assert (HW : wf_ty p G (is_equiv_id (TEl b') (TEl (fst Z)) (fst (snd Z))))
    by (apply is_equiv_id_wf; [exact (Typing.W_El _ _ _ _ Hb') | exact (Typing.W_El _ _ _ _ HZX) | exact HZf]).
  (* the proofs at the ends, at the type of the line's *)
  assert (Hq0 : has_ty (c0 :: p) G (tm_dshift qx) (is_equiv_id (TEl b') (TEl (fst Z)) (fst (snd Z)))).
  { apply (Typing.T_conv _ _ _ _ _ (ltac:(eapply has_ty_incl with (psi := cons c0 p); [exact Hqx' | inc_cof]))).
    apply (is_equiv_id_fam_eq _ _ l); [eapply has_ty_incl; [exact Hb' | inc_cof] |
      eapply has_ty_incl; [exact Hx' | inc_cof] | apply E_sym, E0]. }
  assert (Hq1 : has_ty (c1 :: p) G (tm_dshift qz) (is_equiv_id (TEl b') (TEl (fst Z)) (fst (snd Z)))).
  { apply (Typing.T_conv _ _ _ _ _ (ltac:(eapply has_ty_incl with (psi := cons c1 p); [exact Hqz' | inc_cof]))).
    apply (is_equiv_id_fam_eq _ _ l); [eapply has_ty_incl; [exact Hb' | inc_cof] |
      eapply has_ty_incl; [exact Hz' | inc_cof] | apply E_sym, E1]. }
  assert (Hw : has_ty (cor c0 c1 :: p) G (tsplit c0 (tm_dshift qx) c1 (tm_dshift qz))
      (is_equiv_id (TEl b') (TEl (fst Z)) (fst (snd Z)))).
  { apply Typing.T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HW | inc_cof] |
      eapply has_ty_incl; [exact Hq0 | inc_cof] | eapply has_ty_incl; [exact Hq1 | inc_cof] |].
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply UaTyping.ua_bot.
    all: eapply has_ty_incl; [eassumption | inc_cof]. }
  destruct (is_equiv_id_ext_typed _ _ _ _ _ _ _ _ (Typing.W_El _ _ _ _ Hb') (Typing.W_El _ _ _ _ HZX) HZf HZp Hw)
    as [He Ee].
  assert (HL : has_ty p G (id_pair Z (is_equiv_id_ext (TEl b') (TEl (fst Z)) (fst (snd Z)) (snd (snd Z)) (cor c0 c1)
      (tsplit c0 (tm_dshift qx) c1 (tm_dshift qz)))) (ty_dshift (equiv_id_sig l b))).
  { rewrite equiv_id_sig_dshift; exact (id_pair_typed _ _ _ _ _ _ Hb' HZ He). }
  unfold equiv_id_line; fold Z.
  apply (UaTyping.plam_ends_typed _ _ _ _ _ _ (equiv_id_sig_wf _ _ _ _ Hb) HL); rewrite equiv_id_sig_dshift.
  - change (tm_dshift (id_pair x qx)) with (id_pair (tm_dshift x) (tm_dshift qx)).
    assert (Hle : cof_le (c0 :: p) (cor c0 c1 :: p)).
    { apply CartesianInterval_Conj.Stability.cof_le_cons_r;
        [apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? ?; simpl; tauto |].
      apply CartesianInterval_Conj.Entailment.E_or_l, E_hyp; now left. }
    apply (id_pair_eq _ _ l); [eapply has_ty_incl; [exact Hb' | inc_cof] | exact E0 |].
    apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Ee Hle)), E_split_l;
      [exact (has_ty_cof_le _ _ _ _ Hw _ Hle) | apply E_hyp; now left].
  - change (tm_dshift (id_pair z qz)) with (id_pair (tm_dshift z) (tm_dshift qz)).
    assert (Hle : cof_le (c1 :: p) (cor c0 c1 :: p)).
    { apply CartesianInterval_Conj.Stability.cof_le_cons_r;
        [apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? ?; simpl; tauto |].
      apply CartesianInterval_Conj.Entailment.E_or_r, E_hyp; now left. }
    apply (id_pair_eq _ _ l); [eapply has_ty_incl; [exact Hb' | inc_cof] | exact E1 |].
    apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Ee Hle)), E_split_r;
      [exact (has_ty_cof_le _ _ _ _ Hw _ Hle) | apply E_hyp; now left].
Qed.

(** * The proof by identity types mapped to paths *)

Definition of_id (b y : tm) : tm :=
  pair (fst y) (pair (fst (snd y)) (is_equiv_of_id (TEl b) (TEl (fst y)) (fst (snd y)) (snd (snd y)))).

Lemma of_id_typed phi Gamma l b y :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma y (equiv_id_sig l b) ->
  has_ty phi Gamma (of_id b y) (equiv_sig l b) /\
  tm_eq phi Gamma (fst (of_id b y)) (fst y) (TU l) /\
  tm_eq phi Gamma (fst (snd (of_id b y))) (fst (snd y)) (TPi (TEl b) (ty_ren S (TEl (fst y)))).
Proof.
  intros Hb Hy; destruct (equiv_id_sig_parts _ _ _ _ _ Hy) as (HX & Hf & Hq).
  pose proof (Typing.W_El _ _ _ _ Hb) as HT; pose proof (Typing.W_El _ _ _ _ HX) as HB.
  destruct (wf_sigma_inv _ _ _ _ (UaEquivSigLeft.equiv_sig_wf _ _ _ _ Hb)) as [HU HP].
  pose proof (IdentityEquivTyping.equiv_wf _ _ _ _ HT HB) as HE; rewrite IdentityEquiv.equiv_is_equiv in HE.
  destruct (wf_sigma_inv _ _ _ _ HE) as [HF HQ].
  pose proof (is_equiv_of_id_typed _ _ _ _ _ _ HT HB Hf Hq) as Hp.
  assert (Hv : has_ty phi Gamma (pair (fst (snd y)) (is_equiv_of_id (TEl b) (TEl (fst y)) (fst (snd y)) (snd (snd y))))
      (ty_subst1 (fst y) (equiv (TEl (tm_ren S b)) (TEl (var 0))))).
  { rewrite UaEquivSigLeft.equiv_sig_subst1, IdentityEquiv.equiv_is_equiv.
    apply Typing.T_pair; [exact HF | exact HQ | exact Hf |]; rewrite IdentitySquare.is_equiv_subst1; exact Hp. }
  unfold equiv_sig, UaEquivSigLeft.equiv_sig in HP |- *; unfold of_id.
  split; [apply Typing.T_pair; assumption |]; split; [exact (Typing.E_fst_beta _ _ _ _ _ _ HU HP HX Hv) |].
  pose proof (Typing.E_snd_beta _ _ _ _ _ _ HU HP HX Hv) as Es.
  rewrite UaEquivSigLeft.equiv_sig_subst1, IdentityEquiv.equiv_is_equiv in Es.
  apply (E_trans _ _ _ _ _ _ (Typing.E_fst _ _ _ _ _ _ Es)).
  apply (Typing.E_fst_beta _ _ _ _ _ _ HF HQ Hf); rewrite IdentitySquare.is_equiv_subst1; exact Hp.
Qed.

Lemma equiv_id_sig_eta phi Gamma l b y :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma y (equiv_id_sig l b) ->
  tm_eq phi Gamma (pair (fst y) (pair (fst (snd y)) (snd (snd y)))) y (equiv_id_sig l b).
Proof.
  intros Hb Hy; destruct (wf_sigma_inv _ _ _ _ (equiv_id_sig_wf _ _ _ _ Hb)) as [HU HP].
  unfold equiv_id_sig in Hy, HP |- *.
  pose proof (Typing.T_snd _ _ _ _ _ Hy) as Hs; rewrite equiv_id_subst1 in Hs; unfold equiv_id in Hs.
  apply (E_trans _ _ _ (pair (fst y) (snd y))); [| apply E_sym, Typing.E_pair_eta, Hy].
  apply Typing.E_pair; [exact HU | exact HP | exact (Typing.E_refl _ _ _ _ (Typing.T_fst _ _ _ _ _ Hy)) |].
  rewrite equiv_id_subst1; unfold equiv_id; apply E_sym, Typing.E_pair_eta, Hs.
Qed.

(** * The contraction *)

(** From the centre [(b, id)] with a proof [qx] by identity types, to
    [y]: the line over the contraction by paths to [y] mapped to
    [equiv_sig]. *)
Definition equiv_id_contr (b qx y : tm) : tm :=
  equiv_id_line b (UaEquivSigLeft.equiv_contr b (of_id b y)) qx (snd (snd y)).

Lemma equiv_id_contr_typed phi Gamma l b qx y :
  has_ty phi Gamma b (TU l) ->
  has_ty phi Gamma qx (is_equiv_id (TEl b) (TEl (fst (glue_centre b))) (fst (snd (glue_centre b)))) ->
  has_ty phi Gamma y (equiv_id_sig l b) ->
  has_ty phi Gamma (equiv_id_contr b qx y) (TPath (ty_dshift (equiv_id_sig l b)) (id_pair (glue_centre b) qx) y).
Proof.
  intros Hb Hqx Hy; destruct (of_id_typed _ _ _ _ _ Hb Hy) as (Ho & EX & Ef).
  destruct (equiv_id_sig_parts _ _ _ _ _ Hy) as (HX & Hf & Hq).
  pose proof (UaEquivSigLeft.equiv_contr_typed _ _ _ _ _ Hb Ho) as HK.
  pose proof (UaEquivSigLeft.equiv_centre_typed _ _ _ _ Hb) as Hc.
  assert (Hq' : has_ty phi Gamma (snd (snd y))
      (is_equiv_id (TEl b) (TEl (fst (of_id b y))) (fst (snd (of_id b y))))).
  { apply (Typing.T_conv _ _ _ _ _ Hq), is_equiv_id_cong;
      [exact (Typing.W_El _ _ _ _ Hb) | exact (Typing.W_El _ _ _ _ HX) |
       exact (Typing.TE_El _ _ _ _ _ (E_sym _ _ _ _ _ EX)) | exact Hf | exact (E_sym _ _ _ _ _ Ef)]. }
  pose proof (equiv_id_line_typed _ _ _ _ _ _ _ _ _ Hb Hc Ho HK Hqx Hq') as HL.
  apply (Typing.T_conv _ _ _ _ _ HL).
  pose proof (equiv_id_sig_wf _ _ _ _ Hb) as HS.
  apply Typing.TE_path; [apply Typing.TE_refl, wf_ty_dshift, HS | |]; rewrite ty_dsubst1_shift.
  - apply Typing.E_refl, (id_pair_typed _ _ l); assumption.
  - apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (id_sig_pair_eq _ _ _ _ _ _ _ _ _ _ Hb
      (E_sym _ _ _ _ _ EX) (E_sym _ _ _ _ _ Ef) (Typing.E_refl _ _ _ _ Hq)))).
    exact (equiv_id_sig_eta _ _ _ _ _ Hb Hy).
Qed.

(** * The contractibility, and the image of [UA l] *)

(** The identity's proof by paths mapped to identity types. *)
Definition id_centre_proof (b : tm) : tm :=
  is_equiv_to_id (TEl b) (TEl (fst (glue_centre b))) (fst (snd (glue_centre b))) (snd (snd (glue_centre b))).

Definition equiv_id_sig_contr (b : tm) : tm :=
  pair (id_pair (glue_centre b) (id_centre_proof b))
    (lam (equiv_id_contr (tm_ren S b) (tm_ren S (id_centre_proof b)) (var 0))).

Theorem equiv_id_sig_contr_typed phi Gamma l b :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma (equiv_id_sig_contr b) (contractible (equiv_id_sig l b)).
Proof.
  intros Hb; pose proof (equiv_id_sig_wf _ _ _ _ Hb) as HS.
  pose proof (UaEquivSigLeft.equiv_centre_typed _ _ _ _ Hb) as Hc.
  destruct (equiv_sig_parts _ _ _ _ _ Hc) as (HX & Hf & Hp).
  pose proof (is_equiv_to_id_typed _ _ _ _ _ _ (Typing.W_El _ _ _ _ Hb) (Typing.W_El _ _ _ _ HX) Hf Hp) as Hq.
  fold (id_centre_proof b) in Hq.
  assert (HC1 : wf_ctx phi (equiv_id_sig l b :: Gamma))
    by (apply Typing.C_cons; [exact (wf_ty_wf_ctx _ _ _ HS) | exact HS]).
  pose proof (has_ty_weaken _ _ _ _ _ Hb HC1) as Hb1.
  pose proof (has_ty_weaken _ _ _ _ _ Hq HC1) as Hq1; rewrite ty_ren_is_equiv_id in Hq1.
  change (has_ty phi (equiv_id_sig l b :: Gamma) (tm_ren S (id_centre_proof b))
    (is_equiv_id (TEl (tm_ren S b)) (TEl (fst (tm_ren S (glue_centre b)))) (fst (snd (tm_ren S (glue_centre b))))))
    in Hq1.
  rewrite UaEquivSigContr.glue_centre_ren in Hq1.
  assert (Hy1 : has_ty phi (equiv_id_sig l b :: Gamma) (var 0) (equiv_id_sig l (tm_ren S b))).
  { rewrite <- equiv_id_sig_ren; apply Typing.T_var; [exact HC1 | constructor]. }
  pose proof (equiv_id_contr_typed _ _ _ _ _ _ Hb1 Hq1 Hy1) as Hl; rewrite <- equiv_id_sig_ren in Hl.
  apply (UaUnglueEquiv.contr_pair_typed _ _ _ _ _ HS (id_pair_typed _ _ _ _ _ _ Hb Hc Hq)).
  rewrite <- UaEquivSigContr.glue_centre_ren in Hl; exact Hl.
Qed.

(** D5's [UA l], [Π (A : U l), isContr (Σ (X : U l), Equiv (El A) (El X))],
    its ends kept; its image under the translation, which exchanges
    them, is part (t5)'s. *)
Example equiv_id_sig_var l : equiv_id_sig l (var 0) = TSigma (TU l) (equiv_id (TEl (var 1)) (TEl (var 0))).
Proof. reflexivity. Qed.

Definition ua_id (l : nat) : tm := lam (contr_to_id (equiv_id_sig_contr (var 0))).

Theorem ua_id_typed phi Gamma l :
  wf_ctx phi Gamma -> has_ty phi Gamma (ua_id l) (TPi (TU l) (contr_id (equiv_id_sig l (var 0)))).
Proof.
  intros HC; assert (HC1 : wf_ctx phi (TU l :: Gamma)) by (apply Typing.C_cons; [exact HC | apply Typing.W_U, HC]).
  assert (Hv : has_ty phi (TU l :: Gamma) (var 0) (TU l)) by (apply (Typing.T_var _ _ _ (ty_ren S (TU l))); [exact HC1 | constructor]).
  pose proof (equiv_id_sig_wf _ _ _ _ Hv) as HS.
  pose proof (contr_to_id_typed _ _ _ _ HS (equiv_id_sig_contr_typed _ _ _ _ Hv)) as H.
  apply Typing.T_lam; [apply Typing.W_U, HC | exact (contr_id_wf _ _ _ HS) | exact H].
Qed.
