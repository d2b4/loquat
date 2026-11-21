(** Part (t5d) of docs/plans/d4-d5-cons.md, in C5, its first piece:
    [is_equiv_rid] at equal codes and functions gives equal types
    ([is_equiv_rid_cong], [is_equiv_rid_fam_eq]); the parts of an
    element of [equiv_rid_sig]; UaEquivIdEq.v's triple [id_pair] of a
    code, the function of an equivalence to it and a proof by reversed
    identity types, its typing and congruence at [equiv_rid_sig].

    Source: Written here, following UaEquivIdEq.v, whose header gives
    the source, with each identity type reversed.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import UaRetract UaPathRid UaFiberRid UaEquivRid
  UaEquivIdEq UaEquivRidSig.
From Loquat.CartesianTarget Require UaEquivSigLeft.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * Congruence *)

Lemma rcontr_id_eq phi Gamma X X' : wf_ty phi Gamma X -> ty_eq phi Gamma X X' -> ty_eq phi Gamma (rcontr_id X) (rcontr_id X').
Proof.
  intros HX E; pose proof (wf_ty_wf_ctx _ _ _ HX) as HC.
  assert (HC1 : wf_ctx phi (X :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HX]).
  pose proof (wf_ty_weaken _ _ _ _ HX HC1) as HX1.
  assert (HC2 : wf_ctx phi (ty_ren S X :: X :: Gamma)) by (apply Typing.C_cons; [exact HC1 | exact HX1]).
  pose proof (ty_eq_weaken _ _ _ _ _ HC1 E) as E1; pose proof (ty_eq_weaken _ _ _ _ _ HC2 E1) as E2.
  unfold rcontr_id; apply Typing.TE_sigma; [exact HX | exact E |].
  apply Typing.TE_pi; [exact HX1 | exact E1 |].
  apply Typing.TE_id; [exact E2 | |]; apply Typing.E_refl, Typing.T_var; try exact HC2; repeat constructor.
Qed.

Lemma hfiber_rid_eq phi Gamma T B B' f f' b :
  wf_ty phi Gamma T -> ty_eq phi Gamma B B' -> tm_eq phi Gamma f f' (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  ty_eq phi Gamma (hfiber_rid T B f b) (hfiber_rid T B' f' b).
Proof.
  intros HT EB Ef Hb; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  assert (Hv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (tm_eq_weaken _ _ _ _ _ _ HC1 Ef) as Ef1; rewrite pi_weaken_ty in Ef1.
  pose proof (Typing.E_app _ _ _ _ _ _ _ _ Ef1 (Typing.E_refl _ _ _ _ Hv)) as Ea; rewrite ty_subst1_shift in Ea.
  unfold hfiber_rid; apply Typing.TE_sigma; [exact HT | apply Typing.TE_refl, HT |].
  apply Typing.TE_id; [exact (ty_eq_weaken _ _ _ _ _ HC1 EB) | | exact Ea].
  apply Typing.E_refl, (has_ty_weaken _ _ _ _ _ Hb HC1).
Qed.

Lemma is_equiv_rid_cong phi Gamma T B B' f f' :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> tm_eq phi Gamma f f' (TPi T (ty_ren S B)) ->
  ty_eq phi Gamma (is_equiv_rid T B f) (is_equiv_rid T B' f').
Proof.
  intros HT HB EB Hf Ef; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HB]).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1; pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  pose proof (tm_eq_weaken _ _ _ _ _ _ HC1 Ef) as Ef1; rewrite pi_weaken_ty in Ef1.
  unfold is_equiv_rid; apply Typing.TE_pi; [exact HB | exact EB |].
  apply rcontr_id_eq; [apply hfiber_rid_wf; assumption |].
  apply hfiber_rid_eq; [exact HT1 | exact (ty_eq_weaken _ _ _ _ _ HC1 EB) | exact Ef1 | exact Hv].
Qed.

(** * Parts and pairs *)

Lemma equiv_rid_sig_parts phi Gamma l b y :
  has_ty phi Gamma y (equiv_rid_sig l b) ->
  has_ty phi Gamma (fst y) (TU l) /\
  has_ty phi Gamma (fst (snd y)) (TPi (TEl b) (ty_ren S (TEl (fst y)))) /\
  has_ty phi Gamma (snd (snd y)) (is_equiv_rid (TEl b) (TEl (fst y)) (fst (snd y))).
Proof.
  intros Hy; unfold equiv_rid_sig in Hy.
  pose proof (Typing.T_snd _ _ _ _ _ Hy) as Hs; rewrite equiv_rid_subst1 in Hs; unfold equiv_rid in Hs.
  split; [exact (Typing.T_fst _ _ _ _ _ Hy) |]; split; [exact (Typing.T_fst _ _ _ _ _ Hs) |].
  pose proof (Typing.T_snd _ _ _ _ _ Hs) as H; rewrite is_equiv_rid_subst1 in H; exact H.
Qed.

(** The proofs by identity types at equal elements have equal types. *)
Lemma is_equiv_rid_fam_eq phi Gamma l b z z' :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma z (UaEquivSigLeft.equiv_sig l b) -> tm_eq phi Gamma z z' (UaEquivSigLeft.equiv_sig l b) ->
  ty_eq phi Gamma (is_equiv_rid (TEl b) (TEl (fst z)) (fst (snd z))) (is_equiv_rid (TEl b) (TEl (fst z')) (fst (snd z'))).
Proof.
  intros Hb Hz Ez; destruct (equiv_sig_parts _ _ _ _ _ Hz) as (HX & Hf & _).
  destruct (equiv_sig_eq_parts _ _ _ _ _ _ Ez) as [EX Ef].
  apply is_equiv_rid_cong; [exact (Typing.W_El _ _ _ _ Hb) | exact (Typing.W_El _ _ _ _ HX) |
    exact (Typing.TE_El _ _ _ _ _ EX) | exact Hf | exact Ef].
Qed.

Lemma rid_sig_pair_eq phi Gamma l b X X' f f' q q' :
  has_ty phi Gamma b (TU l) -> tm_eq phi Gamma X X' (TU l) ->
  tm_eq phi Gamma f f' (TPi (TEl b) (ty_ren S (TEl X))) -> tm_eq phi Gamma q q' (is_equiv_rid (TEl b) (TEl X) f) ->
  tm_eq phi Gamma (pair X (pair f q)) (pair X' (pair f' q')) (equiv_rid_sig l b).
Proof.
  intros Hb EX Ef Eq; pose proof (proj1 (Presupposition.tm_eq_has_ty _ _ _ _ _ EX)) as HX.
  destruct (wf_sigma_inv _ _ _ _ (equiv_rid_sig_wf _ _ _ _ Hb)) as [HU HP].
  pose proof (equiv_rid_wf _ _ _ _ (Typing.W_El _ _ _ _ Hb) (Typing.W_El _ _ _ _ HX)) as HE; unfold equiv_rid in HE.
  destruct (wf_sigma_inv _ _ _ _ HE) as [HF HQ].
  unfold equiv_rid_sig; apply Typing.E_pair; [exact HU | exact HP | exact EX |].
  rewrite equiv_rid_subst1; unfold equiv_rid.
  apply Typing.E_pair; [exact HF | exact HQ | exact Ef |]; rewrite is_equiv_rid_subst1; exact Eq.
Qed.

(** UaEquivIdEq.v's [id_pair] at [equiv_rid_sig]: a code, the function of an
    equivalence to it, and a proof by reversed identity types that the
    function is one. *)
Lemma rid_pair_eq phi Gamma l b z z' q q' :
  has_ty phi Gamma b (TU l) -> tm_eq phi Gamma z z' (UaEquivSigLeft.equiv_sig l b) ->
  tm_eq phi Gamma q q' (is_equiv_rid (TEl b) (TEl (fst z)) (fst (snd z))) ->
  tm_eq phi Gamma (id_pair z q) (id_pair z' q') (equiv_rid_sig l b).
Proof.
  intros Hb Ez Eq; destruct (equiv_sig_eq_parts _ _ _ _ _ _ Ez) as [EX Ef].
  exact (rid_sig_pair_eq _ _ _ _ _ _ _ _ _ _ Hb EX Ef Eq).
Qed.

Lemma rid_pair_typed phi Gamma l b z q :
  has_ty phi Gamma b (TU l) -> has_ty phi Gamma z (UaEquivSigLeft.equiv_sig l b) ->
  has_ty phi Gamma q (is_equiv_rid (TEl b) (TEl (fst z)) (fst (snd z))) ->
  has_ty phi Gamma (id_pair z q) (equiv_rid_sig l b).
Proof.
  intros Hb Hz Hq.
  exact (proj1 (Presupposition.tm_eq_has_ty _ _ _ _ _ (rid_pair_eq _ _ _ _ _ _ _ _ Hb (Typing.E_refl _ _ _ _ Hz)
    (Typing.E_refl _ _ _ _ Hq)))).
Qed.
