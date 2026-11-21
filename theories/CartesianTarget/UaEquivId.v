(** Part (u5b3) of docs/plans/d4-d5-cons.md, in C5: a proof of
    contractibility by identity types as one by paths ([contr_from_id],
    [contr_from_id_typed]), the converse of [contr_to_id]; the fibre by
    paths contractible when the fibre by identity types is, and the
    converse, each a retract of the other ([fib_contr_paths],
    [fib_contr_to_id], [fib_contr_of_id]); and so maps both ways
    between C5's [is_equiv f] and [is_equiv_id f], D5's [isEquiv f]
    with its ends kept ([is_equiv_to_id], [is_equiv_of_id],
    [is_equiv_to_id_typed], [is_equiv_of_id_typed]).
    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §9.1 (p. 24): the identity
    types and the path types of a type are equivalent, so that a type is
    contractible by paths if, and only if, it is by identity types; here
    for the fibres of a function, D5's with their ends kept.
    System: CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId UaRetract UaFiberId UaFiberMaps UaFiberRound.
From Loquat.CartesianTarget Require IdentityEquivTyping.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * Contractibility by identity types, back to paths *)

Definition contr_from_id (T : ty) (c : tm) : tm :=
  pair (fst c) (lam (id_to_path (ty_ren S T) (var 0) (app (tm_ren S (snd c)) (var 0)))).

Theorem contr_from_id_typed phi Gamma T c :
  wf_ty phi Gamma T -> has_ty phi Gamma c (contr_id T) -> has_ty phi Gamma (contr_from_id T c) (contractible T).
Proof.
  intros HT Hc; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  unfold contr_id in Hc.
  pose proof (Typing.T_fst _ _ _ _ _ Hc) as Hf.
  pose proof (Typing.T_snd _ _ _ _ _ Hc) as Hs; rewrite contr_id_snd_ty in Hs.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1.
  pose proof (has_ty_weaken _ _ _ _ _ Hs HC1) as Hs1.
  assert (Hv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (Typing.T_app _ _ (ty_ren S T)
    (ty_ren (Renamings.up_ren S) (TId (ty_ren S T) (tm_ren S (fst c)) (var 0))) _ _ Hs1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (id_to_path_typed _ _ _ _ _ _ HT1 (has_ty_weaken _ _ _ _ _ Hf HC1) Hv Ha) as Hp.
  pose proof (IdentityEquivTyping.contractible_wf _ _ _ HT) as HW; try rewrite contractible_def in HW |- *;
    unfold contractible in HW |- *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  unfold contr_from_id; apply Typing.T_pair; [exact HT | exact HP | exact Hf |].
  rewrite <- UaUnglueEquiv.contr_snd_ty.
  apply Typing.T_lam; [exact HT | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hp) | exact Hp].
Qed.


(** * Fibres contractible together, and equivalences both ways *)

(** A fibre by paths contractible gives the fibre by identity types
    contractible, by paths ([fib_contr_paths]), and so by identity
    types ([fib_contr_to_id]). *)
Definition fib_contr_paths (T B : ty) (f b c : tm) : tm :=
  contr_retract (hfiber_id T B f b) fib_to_id (fib_of_id B b) (fib_id_round (ty_ren S B) (tm_ren S b) (var 0)) c.

Theorem fib_contr_paths_typed phi Gamma T B f b c :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma c (contractible (hfiber T B f b)) ->
  has_ty phi Gamma (fib_contr_paths T B f b c) (contractible (hfiber_id T B f b)).
Proof.
  intros HT HB Hf Hb Hc.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) as HI.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber_id T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HI]).
  destruct (fib_weaken _ _ _ _ _ _ _ HI HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber_id T B f b :: Gamma) (var 0)
      (hfiber_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ty_ren_hfiber_id; apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (fib_id_round_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hv) as Hh.
  rewrite <- ty_ren_hfiber_id, <- (fib_to_id_ren S), <- fib_of_id_ren in Hh.
  exact (contr_retract_typed _ _ _ _ _ _ _ _ HH HI (fib_to_id_typed _ _ _ _ _ _ HT HB Hf Hb)
    (fib_of_id_typed _ _ _ _ _ _ HT HB Hf Hb) Hh Hc).
Qed.

Definition fib_contr_to_id (T B : ty) (f b c : tm) : tm := contr_to_id (fib_contr_paths T B f b c).

Theorem fib_contr_to_id_typed phi Gamma T B f b c :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma c (contractible (hfiber T B f b)) ->
  has_ty phi Gamma (fib_contr_to_id T B f b c) (contr_id (hfiber_id T B f b)).
Proof.
  intros HT HB Hf Hb Hc; apply contr_to_id_typed; [exact (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) |].
  exact (fib_contr_paths_typed _ _ _ _ _ _ _ HT HB Hf Hb Hc).
Qed.

(** The fibre by identity types contractible by identity types gives
    the fibre by paths contractible. *)
Definition fib_contr_of_id (T B : ty) (f b c : tm) : tm :=
  contr_retract (hfiber T B f b) (fib_of_id B b) fib_to_id
    (fib_path_round (ty_ren S B) (tm_ren S f) (tm_ren S b) (var 0)) (contr_from_id (hfiber_id T B f b) c).

Theorem fib_contr_of_id_typed phi Gamma T B f b c :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma c (contr_id (hfiber_id T B f b)) ->
  has_ty phi Gamma (fib_contr_of_id T B f b c) (contractible (hfiber T B f b)).
Proof.
  intros HT HB Hf Hb Hc.
  pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) as HI.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HH]).
  destruct (fib_weaken _ _ _ _ _ _ _ HH HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber T B f b :: Gamma) (var 0)
      (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ComGlueLaws.ty_ren_hfiber; apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (fib_path_round_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hv) as Hh.
  rewrite <- ComGlueLaws.ty_ren_hfiber, <- (fib_to_id_ren S), <- fib_of_id_ren in Hh.
  exact (contr_retract_typed _ _ _ _ _ _ _ _ HI HH (fib_of_id_typed _ _ _ _ _ _ HT HB Hf Hb)
    (fib_to_id_typed _ _ _ _ _ _ HT HB Hf Hb) Hh (contr_from_id_typed _ _ _ _ HI Hc)).
Qed.

(** D5's [isEquiv f], [Π (b : B), isContr (Σ (x : T), Id B (f x) b)],
    its ends kept. *)
Definition is_equiv_id (T B : ty) (f : tm) : ty :=
  TPi B (contr_id (hfiber_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))).

(** C5's [is_equiv f] to [is_equiv_id f], fibre by fibre. *)
Definition is_equiv_to_id (T B : ty) (f p : tm) : tm :=
  lam (fib_contr_to_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0) (app (tm_ren S p) (var 0))).

Theorem is_equiv_to_id_typed phi Gamma T B f p :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma p (IdentityEquiv.is_equiv T B f) ->
  has_ty phi Gamma (is_equiv_to_id T B f p) (is_equiv_id T B f).
Proof.
  intros HT HB Hf Hp; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HB]).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1; pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  unfold IdentityEquiv.is_equiv in Hp.
  pose proof (has_ty_weaken _ _ _ _ _ Hp HC1) as Hp1.
  pose proof (Typing.T_app _ _ (ty_ren S B) (ty_ren (Renamings.up_ren S)
    (contractible (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))) _ _ Hp1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (fib_contr_to_id_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hv Ha)
    as Hb.
  unfold is_equiv_to_id, is_equiv_id.
  apply Typing.T_lam; [exact HB | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.

(** [is_equiv_id f] back to C5's [is_equiv f], fibre by fibre. *)
Definition is_equiv_of_id (T B : ty) (f q : tm) : tm :=
  lam (fib_contr_of_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0) (app (tm_ren S q) (var 0))).

Theorem is_equiv_of_id_typed phi Gamma T B f q :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma q (is_equiv_id T B f) ->
  has_ty phi Gamma (is_equiv_of_id T B f q) (IdentityEquiv.is_equiv T B f).
Proof.
  intros HT HB Hf Hq; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (B :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HB]).
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (wf_ty_weaken _ _ _ _ HT HC1) as HT1; pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  unfold is_equiv_id in Hq.
  pose proof (has_ty_weaken _ _ _ _ _ Hq HC1) as Hq1.
  pose proof (Typing.T_app _ _ (ty_ren S B) (ty_ren (Renamings.up_ren S)
    (contr_id (hfiber_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))) _ _ Hq1 Hv) as Ha.
  rewrite ty_subst1_var0_shift in Ha.
  pose proof (fib_contr_of_id_typed _ _ _ _ _ _ _ HT1 HB1 Hf1 Hv Ha) as Hb.
  unfold is_equiv_of_id, IdentityEquiv.is_equiv.
  apply Typing.T_lam; [exact HB | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hb) | exact Hb].
Qed.

