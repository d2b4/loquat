(** Part (t5c) of docs/plans/d4-d5-cons.md, in C5, its first piece:
    the fibre by paths contractible when the fibre by reversed identity
    types is, and the converse, each a retract of the other
    ([fib_contr_rpaths], [fib_contr_to_rid], [fib_contr_of_rid]); and so
    maps both ways between C5's [is_equiv f] and [is_equiv_rid f], D5's
    [isEquiv f] as the translation reads it, its identity types reversed
    ([is_equiv_to_rid], [is_equiv_of_rid], [is_equiv_to_rid_typed],
    [is_equiv_of_rid_typed]).

    Source: Written here, following UaEquivId.v, whose header gives the
    source, with each identity type reversed by UaPathRid.v's maps.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaRetract UaFiberMaps UaPathRid UaFiberRid
  UaFiberRidRound.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition ComGlueLaws IdentityEquiv.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * Fibres contractible together *)

(** A fibre by paths contractible gives the fibre by reversed identity
    types contractible, by paths ([fib_contr_rpaths]), and so by
    reversed identity types ([fib_contr_to_rid]). *)
Definition fib_contr_rpaths (T B : ty) (f b c : tm) : tm :=
  contr_retract (hfiber_rid T B f b) (fib_to_rid B b) (fib_of_rid B f b)
    (fib_rid_round (ty_ren S B) (tm_ren S f) (tm_ren S b) (var 0)) c.

Theorem fib_contr_rpaths_typed phi Gamma T B f b c :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma c (contractible (hfiber T B f b)) ->
  has_ty phi Gamma (fib_contr_rpaths T B f b c) (contractible (hfiber_rid T B f b)).
Proof.
  intros HT HB Hf Hb Hc.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) as HI.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber_rid T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HI]).
  destruct (fib_weaken _ _ _ _ _ _ _ HI HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber_rid T B f b :: Gamma) (var 0)
      (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ty_ren_hfiber_rid; apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (fib_rid_round_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hv) as Hh.
  rewrite <- ty_ren_hfiber_rid, <- fib_to_rid_ren, <- fib_of_rid_ren in Hh.
  exact (contr_retract_typed _ _ _ _ _ _ _ _ HH HI (fib_to_rid_typed _ _ _ _ _ _ HT HB Hf Hb)
    (fib_of_rid_typed _ _ _ _ _ _ HT HB Hf Hb) Hh Hc).
Qed.

Definition fib_contr_to_rid (T B : ty) (f b c : tm) : tm :=
  contr_to_rid (hfiber_rid T B f b) (fib_contr_rpaths T B f b c).

Theorem fib_contr_to_rid_typed phi Gamma T B f b c :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma c (contractible (hfiber T B f b)) ->
  has_ty phi Gamma (fib_contr_to_rid T B f b c) (rcontr_id (hfiber_rid T B f b)).
Proof.
  intros HT HB Hf Hb Hc; apply contr_to_rid_typed; [exact (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) |].
  exact (fib_contr_rpaths_typed _ _ _ _ _ _ _ HT HB Hf Hb Hc).
Qed.

(** The fibre by reversed identity types contractible by reversed
    identity types gives the fibre by paths contractible. *)
Definition fib_contr_of_rid (T B : ty) (f b c : tm) : tm :=
  contr_retract (hfiber T B f b) (fib_of_rid B f b) (fib_to_rid B b)
    (fib_rpath_round (ty_ren S B) (tm_ren S f) (tm_ren S b) (var 0)) (contr_from_rid (hfiber_rid T B f b) c).

Theorem fib_contr_of_rid_typed phi Gamma T B f b c :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma c (rcontr_id (hfiber_rid T B f b)) ->
  has_ty phi Gamma (fib_contr_of_rid T B f b c) (contractible (hfiber T B f b)).
Proof.
  intros HT HB Hf Hb Hc.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) as HI.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HH]).
  destruct (fib_weaken _ _ _ _ _ _ _ HH HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber T B f b :: Gamma) (var 0)
      (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ComGlueLaws.ty_ren_hfiber; apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (fib_rpath_round_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hv) as Hh.
  rewrite <- ComGlueLaws.ty_ren_hfiber, <- fib_to_rid_ren, <- fib_of_rid_ren in Hh.
  exact (contr_retract_typed _ _ _ _ _ _ _ _ HI HH (fib_of_rid_typed _ _ _ _ _ _ HT HB Hf Hb)
    (fib_to_rid_typed _ _ _ _ _ _ HT HB Hf Hb) Hh (contr_from_rid_typed _ _ _ _ HI Hc)).
Qed.

(** * Equivalences both ways *)

(** D5's [isEquiv f], [Π (b : B), isContr (Σ (x : T), Id B (f x) b)],
    as the translation reads it, the ends of each identity type
    exchanged. *)
Definition is_equiv_rid (T B : ty) (f : tm) : ty :=
  TPi B (rcontr_id (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))).

(** C5's [is_equiv f] to [is_equiv_rid f], fibre by fibre. *)
Definition is_equiv_to_rid (T B : ty) (f p : tm) : tm :=
  lam (fib_contr_to_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0) (app (tm_ren S p) (var 0))).

Theorem is_equiv_to_rid_typed phi Gamma T B f p :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma p (IdentityEquiv.is_equiv T B f) ->
  has_ty phi Gamma (is_equiv_to_rid T B f p) (is_equiv_rid T B f).
Proof.
  intros HT HB Hf Hp; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HB]).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1; pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  unfold IdentityEquiv.is_equiv in Hp.
  pose proof (has_ty_weaken _ _ _ _ _ Hp HC1) as Hp1.
  pose proof (Typing.T_app _ _ (ty_ren S B) (ty_ren (up_ren S)
    (contractible (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))) _ _ Hp1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (fib_contr_to_rid_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hv Ha) as Hb.
  unfold is_equiv_to_rid, is_equiv_rid.
  apply Typing.T_lam; [exact HB | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.

(** [is_equiv_rid f] back to C5's [is_equiv f], fibre by fibre. *)
Definition is_equiv_of_rid (T B : ty) (f q : tm) : tm :=
  lam (fib_contr_of_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0) (app (tm_ren S q) (var 0))).

Theorem is_equiv_of_rid_typed phi Gamma T B f q :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma q (is_equiv_rid T B f) ->
  has_ty phi Gamma (is_equiv_of_rid T B f q) (IdentityEquiv.is_equiv T B f).
Proof.
  intros HT HB Hf Hq; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HB]).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1; pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  unfold is_equiv_rid in Hq.
  pose proof (has_ty_weaken _ _ _ _ _ Hq HC1) as Hq1.
  pose proof (Typing.T_app _ _ (ty_ren S B) (ty_ren (up_ren S)
    (rcontr_id (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))) _ _ Hq1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (fib_contr_of_rid_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hv Ha) as Hb.
  unfold is_equiv_of_rid, IdentityEquiv.is_equiv.
  apply Typing.T_lam; [exact HB | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.
