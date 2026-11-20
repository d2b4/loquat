(** Part (u5b3) of docs/plans/d4-d5-cons.md, in C5: the maps
    between the fibre by paths and the fibre by identity types, pointwise
    [path_to_id] ([fib_to_id], [fib_to_id_typed]) and [id_to_path]
    ([fib_of_id], [fib_of_id_typed]), their renaming, and their
    computation at an element ([fib_to_id_beta], [fib_of_id_beta]).
    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §9.1 (p. 24): the identity
    types and the path types of a type are equivalent, so that a type is
    contractible by paths if, and only if, it is by identity types; here
    for the fibres of a function, the translation of D5's.
    System: CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.CartesianTarget Require Import WeakGlueTyping UaPathId UaRetract UaFiberId.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * The fibres' maps both ways *)

Lemma fib_weaken phi Gamma X T B f b :
  wf_ty phi Gamma X -> wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  wf_ty phi (X :: Gamma) (ty_ren S T) /\ wf_ty phi (X :: Gamma) (ty_ren S B) /\
  has_ty phi (X :: Gamma) (tm_ren S f) (TPi (ty_ren S T) (ty_ren S (ty_ren S B))) /\
  has_ty phi (X :: Gamma) (tm_ren S b) (ty_ren S B).
Proof.
  intros HX HT HB Hf Hb; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (X :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HX]).
  pose proof (has_ty_weaken _ _ _ _ _ Hf HC1) as Hf1; rewrite pi_weaken_ty in Hf1.
  repeat split; [exact (wf_ty_weaken _ _ _ _ HT HC1) | exact (wf_ty_weaken _ _ _ _ HB HC1) | exact Hf1 |
    exact (has_ty_weaken _ _ _ _ _ Hb HC1)].
Qed.

(** A path in the fibre as an element of the identity type. *)
Definition fib_to_id : tm := lam (pair (fst (var 0)) (path_to_id (snd (var 0)))).

Lemma fib_to_id_body phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi (hfiber T B f b :: Gamma) (pair (fst (var 0)) (path_to_id (snd (var 0))))
    (ty_ren S (hfiber_id T B f b)).
Proof.
  intros HT HB Hf Hb; pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HH]).
  destruct (fib_weaken _ _ _ _ _ _ _ HH HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber T B f b :: Gamma) (var 0)
      (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ComGlueLaws.ty_ren_hfiber; apply Typing.T_var; [exact HC1 | constructor]).
  destruct (hfiber_parts _ _ _ _ _ _ _ HT1 Hf1 Hv) as (Hx & Hfx & Hp).
  pose proof (path_to_id_typed _ _ _ _ _ _ HB1 Hfx Hb1 Hp) as Hq.
  rewrite ty_ren_hfiber_id; exact (hfiber_id_pair_typed _ _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hx Hq).
Qed.

Theorem fib_to_id_typed phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma fib_to_id (TPi (hfiber T B f b) (ty_ren S (hfiber_id T B f b))).
Proof.
  intros HT HB Hf Hb; pose proof (fib_to_id_body _ _ _ _ _ _ HT HB Hf Hb) as Hz.
  apply Typing.T_lam; [exact (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hz) | exact Hz].
Qed.

(** An element of the identity type in the fibre as a path. *)
Definition fib_of_id (B : ty) (b : tm) : tm :=
  lam (pair (fst (var 0)) (id_to_path (ty_ren S B) (tm_ren S b) (snd (var 0)))).

Lemma fib_of_id_body phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi (hfiber_id T B f b :: Gamma) (pair (fst (var 0)) (id_to_path (ty_ren S B) (tm_ren S b) (snd (var 0))))
    (ty_ren S (hfiber T B f b)).
Proof.
  intros HT HB Hf Hb; pose proof (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber_id T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HH]).
  destruct (fib_weaken _ _ _ _ _ _ _ HH HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber_id T B f b :: Gamma) (var 0)
      (hfiber_id (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ty_ren_hfiber_id; apply Typing.T_var; [exact HC1 | constructor]).
  destruct (hfiber_id_parts _ _ _ _ _ _ _ HT1 Hf1 Hv) as (Hx & Hfx & Hq).
  pose proof (id_to_path_typed _ _ _ _ _ _ HB1 Hfx Hb1 Hq) as Hp.
  rewrite ComGlueLaws.ty_ren_hfiber; exact (hfiber_pair_typed _ _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hx Hp).
Qed.

Theorem fib_of_id_typed phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma (fib_of_id B b) (TPi (hfiber_id T B f b) (ty_ren S (hfiber T B f b))).
Proof.
  intros HT HB Hf Hb; pose proof (fib_of_id_body _ _ _ _ _ _ HT HB Hf Hb) as Hz.
  apply Typing.T_lam;
    [exact (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hz) | exact Hz].
Qed.

(** * Renaming, and computation at an element *)

Lemma path_motive_ren_up xi A a1 :
  ty_ren (Renamings.up_ren xi) (path_motive A a1) = path_motive (ty_ren xi A) (tm_ren xi a1).
Proof.
  unfold path_motive.
  transitivity (TPath (ty_ren (Renamings.up_ren xi) (ty_dshift (ty_ren S A))) (fst (var 0))
    (tm_ren (Renamings.up_ren xi) (tm_ren S a1))); [reflexivity |].
  now rewrite ty_ren_dshift, ty_ren_up_shift, tm_ren_up_shift.
Qed.

Lemma id_to_path_ren xi A a1 q :
  tm_ren xi (id_to_path A a1 q) = id_to_path (ty_ren xi A) (tm_ren xi a1) (tm_ren xi q).
Proof.
  unfold id_to_path.
  transitivity (idJ (ty_ren xi A) (ty_ren (Renamings.up_ren xi) (path_motive A a1))
    (plam (tm_ren xi (tm_dshift a1))) (tm_ren xi q)); [reflexivity |].
  now rewrite path_motive_ren_up, tm_ren_dshift.
Qed.

Lemma fib_to_id_ren xi : tm_ren xi fib_to_id = fib_to_id.
Proof. reflexivity. Qed.

Lemma fib_of_id_ren xi B b : tm_ren xi (fib_of_id B b) = fib_of_id (ty_ren xi B) (tm_ren xi b).
Proof.
  unfold fib_of_id.
  transitivity (lam (pair (fst (var 0)) (tm_ren (Renamings.up_ren xi) (id_to_path (ty_ren S B) (tm_ren S b)
    (snd (var 0)))))); [reflexivity |].
  now rewrite id_to_path_ren, ty_ren_up_shift, tm_ren_up_shift.
Qed.

Lemma fib_to_id_subst1 X : tm_subst1 X (pair (fst (var 0)) (path_to_id (snd (var 0)))) = pair (fst X) (path_to_id (snd X)).
Proof. reflexivity. Qed.

Lemma fib_of_id_subst1 B b X :
  tm_subst1 X (pair (fst (var 0)) (id_to_path (ty_ren S B) (tm_ren S b) (snd (var 0)))) =
  pair (fst X) (id_to_path B b (snd X)).
Proof.
  transitivity (pair (fst X) (tm_subst1 X (id_to_path (ty_ren S B) (tm_ren S b) (snd (var 0))))); [reflexivity |].
  unfold tm_subst1, Syntax.tm_subst1; rewrite id_to_path_subst.
  change (ty_subst (Syntax.scons X Syntax.var) (ty_ren S B)) with (ty_subst1 X (ty_ren S B)).
  change (tm_subst (Syntax.scons X Syntax.var) (tm_ren S b)) with (tm_subst1 X (tm_ren S b)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

Lemma fib_to_id_beta phi Gamma T B f b X :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma X (hfiber T B f b) ->
  tm_eq phi Gamma (app fib_to_id X) (pair (fst X) (path_to_id (snd X))) (hfiber_id T B f b).
Proof.
  intros HT HB Hf Hb HX.
  pose proof (Typing.E_app_beta _ _ _ _ _ _ (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) (fib_to_id_body _ _ _ _ _ _ HT HB Hf Hb) HX) as E.
  rewrite ty_subst1_shift, fib_to_id_subst1 in E; exact E.
Qed.

Lemma fib_of_id_beta phi Gamma T B f b X :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma X (hfiber_id T B f b) ->
  tm_eq phi Gamma (app (fib_of_id B b) X) (pair (fst X) (id_to_path B b (snd X))) (hfiber T B f b).
Proof.
  intros HT HB Hf Hb HX.
  pose proof (Typing.E_app_beta _ _ _ _ _ _ (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb)
    (fib_of_id_body _ _ _ _ _ _ HT HB Hf Hb) HX) as E.
  rewrite ty_subst1_shift, fib_of_id_subst1 in E; exact E.
Qed.

