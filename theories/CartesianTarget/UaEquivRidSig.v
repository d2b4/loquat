(** Part (t5d) of docs/plans/d4-d5-cons.md, in C5, its first piece:
    D5's [Equiv T B] as the translation reads it, the ends of its
    identity types exchanged, [Σ (f : T → B), isEquiv f] with the
    fibres and their contractibility by reversed identity types
    ([equiv_rid]), and [Σ (X : U l), Equiv (El b) (El X)]
    ([equiv_rid_sig]), the type that the translation of D5's [UA l]
    says contractible; their substitution, renaming and dimension
    shift, with those of [rcontr_id], [hfiber_rid] and [is_equiv_rid];
    their well-formedness.

    Source: Written here, following UaEquivIdSig.v, whose header gives
    the source, with each identity type reversed.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaRetract UaPathRid UaFiberRid UaEquivRid.
From Loquat.CartesianTarget Require Presupposition.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

Lemma ty_subst_rcontr_id tau X : ty_subst tau (rcontr_id X) = rcontr_id (ty_subst tau X).
Proof.
  unfold rcontr_id, ty_subst, ty_ren, var, TSigma, TPi; cbn [Syntax.ty_subst Syntax.tm_subst].
  pose proof (ty_subst_up_shift (up tau) (ty_ren S X)) as E1; pose proof (ty_subst_up_shift tau X) as E2.
  cbv [ty_subst ty_ren up] in E1, E2; rewrite E1, E2; reflexivity.
Qed.

Lemma ty_subst_hfiber_rid tau T B f b :
  ty_subst tau (hfiber_rid T B f b) = hfiber_rid (ty_subst tau T) (ty_subst tau B) (tm_subst tau f) (tm_subst tau b).
Proof.
  unfold hfiber_rid, ty_subst, tm_subst, ty_ren, tm_ren, var, app, TSigma; cbn [Syntax.ty_subst Syntax.tm_subst].
  pose proof (ty_subst_up_shift tau B) as E1; pose proof (tm_subst_up_shift tau f) as E2;
    pose proof (tm_subst_up_shift tau b) as E3.
  cbv [ty_subst tm_subst ty_ren tm_ren up] in E1, E2, E3; rewrite E1, E2, E3; reflexivity.
Qed.

Lemma ty_subst_is_equiv_rid tau T B f :
  ty_subst tau (is_equiv_rid T B f) = is_equiv_rid (ty_subst tau T) (ty_subst tau B) (tm_subst tau f).
Proof.
  unfold is_equiv_rid.
  transitivity (TPi (ty_subst tau B) (ty_subst (up tau)
    (rcontr_id (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))))); [reflexivity |].
  rewrite ty_subst_rcontr_id, ty_subst_hfiber_rid, !ty_subst_up_shift, !tm_subst_up_shift; reflexivity.
Qed.

Lemma ty_dshift_rcontr_id X : ty_dshift (rcontr_id X) = rcontr_id (ty_dshift X).
Proof.
  unfold rcontr_id, ty_dshift, Syntax.ty_dshift, ty_ren, var, TSigma, TPi; cbn [Syntax.ty_dsubst Syntax.tm_dsubst].
  pose proof (ty_ren_dshift S (ty_ren S X)) as E1; pose proof (ty_ren_dshift S X) as E2.
  cbv [ty_dshift ty_ren Syntax.ty_dshift] in E1, E2; rewrite <- E1, <- E2; reflexivity.
Qed.

Lemma ty_dshift_hfiber_rid T B f b :
  ty_dshift (hfiber_rid T B f b) = hfiber_rid (ty_dshift T) (ty_dshift B) (tm_dshift f) (tm_dshift b).
Proof.
  unfold hfiber_rid, ty_dshift, tm_dshift, Syntax.ty_dshift, Syntax.tm_dshift, ty_ren, tm_ren, var, app, TSigma;
    cbn [Syntax.ty_dsubst Syntax.tm_dsubst].
  pose proof (ty_ren_dshift S B) as E1; pose proof (tm_ren_dshift S f) as E2; pose proof (tm_ren_dshift S b) as E3.
  cbv [ty_dshift tm_dshift ty_ren tm_ren Syntax.ty_dshift Syntax.tm_dshift] in E1, E2, E3; rewrite <- E1, <- E2, <- E3; reflexivity.
Qed.

Lemma ty_dshift_is_equiv_rid T B f :
  ty_dshift (is_equiv_rid T B f) = is_equiv_rid (ty_dshift T) (ty_dshift B) (tm_dshift f).
Proof.
  unfold is_equiv_rid.
  transitivity (TPi (ty_dshift B) (ty_dshift
    (rcontr_id (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))))); [reflexivity |].
  rewrite ty_dshift_rcontr_id, ty_dshift_hfiber_rid, <- !ty_ren_dshift, <- !tm_ren_dshift; reflexivity.
Qed.

Lemma ty_ren_rcontr_id xi X : ty_ren xi (rcontr_id X) = rcontr_id (ty_ren xi X).
Proof.
  unfold rcontr_id.
  transitivity (TSigma (ty_ren xi X) (TPi (ty_ren (up_ren xi) (ty_ren S X))
    (TId (ty_ren (up_ren (up_ren xi)) (ty_ren S (ty_ren S X))) (var 0) (var 1)))); [reflexivity |].
  now rewrite !ty_ren_up_shift.
Qed.

Lemma ty_ren_is_equiv_rid xi T B f :
  ty_ren xi (is_equiv_rid T B f) = is_equiv_rid (ty_ren xi T) (ty_ren xi B) (tm_ren xi f).
Proof.
  unfold is_equiv_rid.
  transitivity (TPi (ty_ren xi B) (ty_ren (up_ren xi)
    (rcontr_id (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))))); [reflexivity |].
  rewrite ty_ren_rcontr_id, ty_ren_hfiber_rid, !ty_ren_up_shift, !tm_ren_up_shift; reflexivity.
Qed.

(** * D5's [Equiv T B] as the translation reads it, and [Σ (X : U l), Equiv (El b) (El X)] *)

Definition equiv_rid (T B : ty) : ty :=
  TSigma (TPi T (ty_ren S B)) (is_equiv_rid (ty_ren S T) (ty_ren S B) (var 0)).

Definition equiv_rid_sig (l : nat) (b : tm) : ty :=
  TSigma (TU l) (equiv_rid (TEl (tm_ren S b)) (TEl (var 0))).

Lemma is_equiv_rid_subst1 T B f : ty_subst1 f (is_equiv_rid (ty_ren S T) (ty_ren S B) (var 0)) = is_equiv_rid T B f.
Proof.
  unfold ty_subst1, Syntax.ty_subst1; rewrite ty_subst_is_equiv_rid.
  pose proof (ty_subst1_shift f T) as E1; pose proof (ty_subst1_shift f B) as E2.
  unfold ty_subst1, Syntax.ty_subst1 in E1, E2; cbv [ty_subst ty_ren] in E1, E2 |- *; rewrite E1, E2; reflexivity.
Qed.

Lemma ty_subst_equiv_rid tau T B : ty_subst tau (equiv_rid T B) = equiv_rid (ty_subst tau T) (ty_subst tau B).
Proof.
  unfold equiv_rid.
  transitivity (TSigma (TPi (ty_subst tau T) (ty_subst (up tau) (ty_ren S B)))
    (ty_subst (up tau) (is_equiv_rid (ty_ren S T) (ty_ren S B) (var 0)))); [reflexivity |].
  rewrite ty_subst_is_equiv_rid, !ty_subst_up_shift; reflexivity.
Qed.

Lemma equiv_rid_subst1 b X : ty_subst1 X (equiv_rid (TEl (tm_ren S b)) (TEl (var 0))) = equiv_rid (TEl b) (TEl X).
Proof.
  unfold ty_subst1, Syntax.ty_subst1; rewrite ty_subst_equiv_rid.
  pose proof (tm_subst1_shift X b) as E; unfold tm_subst1, Syntax.tm_subst1 in E.
  cbv [ty_subst TEl tm_ren var]; cbn [Syntax.ty_subst Syntax.tm_subst Syntax.scons]; rewrite E; reflexivity.
Qed.

Lemma ty_dshift_equiv_rid T B : ty_dshift (equiv_rid T B) = equiv_rid (ty_dshift T) (ty_dshift B).
Proof.
  unfold equiv_rid.
  transitivity (TSigma (TPi (ty_dshift T) (ty_dshift (ty_ren S B)))
    (ty_dshift (is_equiv_rid (ty_ren S T) (ty_ren S B) (var 0)))); [reflexivity |].
  rewrite ty_dshift_is_equiv_rid, <- !ty_ren_dshift; reflexivity.
Qed.

Lemma equiv_rid_sig_dshift l b : ty_dshift (equiv_rid_sig l b) = equiv_rid_sig l (tm_dshift b).
Proof.
  unfold equiv_rid_sig.
  transitivity (TSigma (TU l) (ty_dshift (equiv_rid (TEl (tm_ren S b)) (TEl (var 0))))); [reflexivity |].
  rewrite ty_dshift_equiv_rid.
  change (ty_dshift (TEl (tm_ren S b))) with (TEl (tm_dshift (tm_ren S b))).
  change (ty_dshift (TEl (var 0))) with (TEl (var 0)); rewrite tm_ren_dshift; reflexivity.
Qed.

Lemma ty_ren_equiv_rid xi T B : ty_ren xi (equiv_rid T B) = equiv_rid (ty_ren xi T) (ty_ren xi B).
Proof.
  unfold equiv_rid.
  transitivity (TSigma (TPi (ty_ren xi T) (ty_ren (up_ren xi) (ty_ren S B)))
    (ty_ren (up_ren xi) (is_equiv_rid (ty_ren S T) (ty_ren S B) (var 0)))); [reflexivity |].
  rewrite ty_ren_is_equiv_rid, !ty_ren_up_shift; reflexivity.
Qed.

Lemma equiv_rid_sig_ren l b : ty_ren S (equiv_rid_sig l b) = equiv_rid_sig l (tm_ren S b).
Proof.
  unfold equiv_rid_sig.
  transitivity (TSigma (TU l) (ty_ren (up_ren S) (equiv_rid (TEl (tm_ren S b)) (TEl (var 0))))); [reflexivity |].
  rewrite ty_ren_equiv_rid.
  change (ty_ren (up_ren S) (TEl (tm_ren S b))) with (TEl (tm_ren (up_ren S) (tm_ren S b))).
  change (ty_ren (up_ren S) (TEl (var 0))) with (TEl (var 0)); rewrite tm_ren_up_shift; reflexivity.
Qed.

(** * Well-formedness *)

Lemma is_equiv_rid_wf phi Gamma T B f :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  wf_ty phi Gamma (is_equiv_rid T B f).
Proof.
  intros HT HB Hf; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HB]).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1; pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  apply Typing.W_pi; [exact HB |]; apply rcontr_id_wf, hfiber_rid_wf; assumption.
Qed.

Lemma equiv_rid_wf phi Gamma T B : wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma (equiv_rid T B).
Proof.
  intros HT HB; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC0 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  assert (HF : wf_ty phi Gamma (TPi T (ty_ren S B))) by (apply Typing.W_pi; [exact HT | exact (wf_ty_weaken _ _ _ _ HB HC0)]).
  assert (HC1 : wf_ctx phi (TPi T (ty_ren S B) :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HF]).
  assert (Hv : has_ty phi (TPi T (ty_ren S B) :: Gamma) (var 0) (TPi (ty_ren S T) (ty_ren S (ty_ren S B)))).
  { rewrite <- pi_weaken_ty; apply Typing.T_var; [exact HC1 | constructor]. }
  apply Typing.W_sigma; [exact HF |].
  apply is_equiv_rid_wf; [exact (wf_ty_weaken _ _ _ _ HT HC1) | exact (wf_ty_weaken _ _ _ _ HB HC1) | exact Hv].
Qed.

Lemma equiv_rid_sig_wf phi Gamma l b : has_ty phi Gamma b (TU l) -> wf_ty phi Gamma (equiv_rid_sig l b).
Proof.
  intros Hb; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Hb) as HC.
  assert (HC1 : wf_ctx phi (TU l :: Gamma)) by (apply Typing.C_cons; [exact HC | apply Typing.W_U, HC]).
  apply Typing.W_sigma; [apply Typing.W_U, HC |].
  apply equiv_rid_wf; apply (Typing.W_El _ _ l).
  - exact (has_ty_weaken _ _ _ _ _ Hb HC1).
  - apply Typing.T_var; [exact HC1 | constructor].
Qed.
