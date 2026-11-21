(** Part (t5c) of docs/plans/d4-d5-cons.md, in C5, its first piece:
    the fibre of [f] over [b] by reversed identity types,
    [Σ (x : T), Id B b (f x)], D5's fibre as the translation reads it
    ([hfiber_rid]), its family at an element, its renaming, its
    well-formedness and its parts and pairs; and the maps between the
    fibre by paths and it, pointwise UaPathRid.v's [path_to_rid]
    ([fib_to_rid], [fib_to_rid_typed]) and [rid_to_path] ([fib_of_rid],
    [fib_of_rid_typed]), which takes [f], since C5's J fixes the right
    end, so that the left one, [f x], is given; their renaming,
    substitution and computation at an element.

    Source: Written here, following UaFiberId.v and UaFiberMaps.v,
    whose headers give the sources, with each identity type reversed
    by UaPathRid.v's maps.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping UaRetract UaFiberId UaFiberMaps UaPathRid.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing Presupposition ComGlueLaws.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * Fibres by reversed identity types *)

(** D5's fibre [Σ (x : T), Id B (f x) b] as the translation reads it,
    the ends of its identity type exchanged. *)
Definition hfiber_rid (T B : ty) (f b : tm) : ty :=
  TSigma T (TId (ty_ren S B) (tm_ren S b) (app (tm_ren S f) (var 0))).

Lemma hfiber_rid_ty B F v g :
  ty_subst1 g (TId (ty_ren S B) (tm_ren S v) (app (tm_ren S F) (var 0))) = TId B v (app F g).
Proof.
  unfold app, var, tm_ren, ty_ren, ty_subst1, Syntax.ty_subst1.
  cbn [Syntax.ty_subst Syntax.tm_subst Syntax.scons].
  change (Syntax.ty_subst (Syntax.scons g Syntax.var) (Syntax.ty_ren S B)) with (ty_subst1 g (ty_ren S B)).
  change (Syntax.tm_subst (Syntax.scons g Syntax.var) (Syntax.tm_ren S F)) with (tm_subst1 g (tm_ren S F)).
  change (Syntax.tm_subst (Syntax.scons g Syntax.var) (Syntax.tm_ren S v)) with (tm_subst1 g (tm_ren S v)).
  rewrite ty_subst1_shift, !tm_subst1_shift; reflexivity.
Qed.

Lemma ty_ren_hfiber_rid xi T B f b :
  ty_ren xi (hfiber_rid T B f b) = hfiber_rid (ty_ren xi T) (ty_ren xi B) (tm_ren xi f) (tm_ren xi b).
Proof.
  unfold hfiber_rid.
  transitivity (TSigma (ty_ren xi T) (TId (ty_ren (up_ren xi) (ty_ren S B))
    (tm_ren (up_ren xi) (tm_ren S b)) (app (tm_ren (up_ren xi) (tm_ren S f)) (var 0))));
    [reflexivity |].
  now rewrite ty_ren_up_shift, !tm_ren_up_shift.
Qed.

Lemma hfiber_rid_wf phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  wf_ty phi Gamma (hfiber_rid T B f b).
Proof.
  intros HT HB Hf Hb; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  assert (Hv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (app_weak_typed _ _ _ _ _ _ _ HT Hf Hv) as Hfx.
  apply Typing.W_sigma; [exact HT |].
  apply Typing.W_id; [exact (wf_ty_weaken _ _ _ _ HB HC1) | exact (has_ty_weaken _ _ _ _ _ Hb HC1) | exact Hfx].
Qed.

Lemma hfiber_rid_parts phi Gamma T B f b z :
  wf_ty phi Gamma T -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma z (hfiber_rid T B f b) ->
  has_ty phi Gamma (fst z) T /\ has_ty phi Gamma (app f (fst z)) B /\
  has_ty phi Gamma (snd z) (TId B b (app f (fst z))).
Proof.
  intros HT Hf Hz; unfold hfiber_rid in Hz.
  pose proof (Typing.T_fst _ _ _ _ _ Hz) as H1.
  pose proof (Typing.T_snd _ _ _ _ _ Hz) as H2; rewrite hfiber_rid_ty in H2.
  pose proof (Typing.T_app _ _ _ _ _ _ Hf H1) as H3; rewrite ty_subst1_shift in H3.
  repeat split; assumption.
Qed.

Lemma hfiber_rid_pair_typed phi Gamma T B f b x q :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma x T -> has_ty phi Gamma q (TId B b (app f x)) ->
  has_ty phi Gamma (pair x q) (hfiber_rid T B f b).
Proof.
  intros HT HB Hf Hb Hx Hq.
  pose proof (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) as HW; unfold hfiber_rid in HW |- *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  apply Typing.T_pair; [exact HT | exact HP | exact Hx | rewrite hfiber_rid_ty; exact Hq].
Qed.

(** * The fibres' maps both ways *)

(** A path in the fibre as an element of the reversed identity type. *)
Definition fib_to_rid (B : ty) (b : tm) : tm :=
  lam (pair (fst (var 0)) (path_to_rid (ty_ren S B) (tm_ren S b) (snd (var 0)))).

Lemma fib_to_rid_body phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi (hfiber T B f b :: Gamma) (pair (fst (var 0)) (path_to_rid (ty_ren S B) (tm_ren S b) (snd (var 0))))
    (ty_ren S (hfiber_rid T B f b)).
Proof.
  intros HT HB Hf Hb; pose proof (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HH]).
  destruct (fib_weaken _ _ _ _ _ _ _ HH HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber T B f b :: Gamma) (var 0)
      (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ComGlueLaws.ty_ren_hfiber; apply Typing.T_var; [exact HC1 | constructor]).
  destruct (hfiber_parts _ _ _ _ _ _ _ HT1 Hf1 Hv) as (Hx & Hfx & Hp).
  pose proof (path_to_rid_typed _ _ _ _ _ _ HB1 Hfx Hb1 Hp) as Hq.
  rewrite ty_ren_hfiber_rid; exact (hfiber_rid_pair_typed _ _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hx Hq).
Qed.

Theorem fib_to_rid_typed phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma (fib_to_rid B b) (TPi (hfiber T B f b) (ty_ren S (hfiber_rid T B f b))).
Proof.
  intros HT HB Hf Hb; pose proof (fib_to_rid_body _ _ _ _ _ _ HT HB Hf Hb) as Hz.
  apply Typing.T_lam; [exact (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb) | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hz) | exact Hz].
Qed.

(** An element of the reversed identity type in the fibre as a path;
    the reversal reads the varying end [f x]. *)
Definition fib_of_rid (B : ty) (f b : tm) : tm :=
  lam (pair (fst (var 0)) (rid_to_path (ty_ren S B) (app (tm_ren S f) (fst (var 0))) (tm_ren S b) (snd (var 0)))).

Lemma fib_of_rid_body phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi (hfiber_rid T B f b :: Gamma)
    (pair (fst (var 0)) (rid_to_path (ty_ren S B) (app (tm_ren S f) (fst (var 0))) (tm_ren S b) (snd (var 0))))
    (ty_ren S (hfiber T B f b)).
Proof.
  intros HT HB Hf Hb; pose proof (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) as HH.
  pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (hfiber_rid T B f b :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HH]).
  destruct (fib_weaken _ _ _ _ _ _ _ HH HT HB Hf Hb) as (HT1 & HB1 & Hf1 & Hb1).
  assert (Hv : has_ty phi (hfiber_rid T B f b :: Gamma) (var 0)
      (hfiber_rid (ty_ren S T) (ty_ren S B) (tm_ren S f) (tm_ren S b)))
    by (rewrite <- ty_ren_hfiber_rid; apply Typing.T_var; [exact HC1 | constructor]).
  destruct (hfiber_rid_parts _ _ _ _ _ _ _ HT1 Hf1 Hv) as (Hx & Hfx & Hq).
  pose proof (rid_to_path_typed _ _ _ _ _ _ HB1 Hfx Hb1 Hq) as Hp.
  rewrite ComGlueLaws.ty_ren_hfiber; exact (hfiber_pair_typed _ _ _ _ _ _ _ _ HT1 HB1 Hf1 Hb1 Hx Hp).
Qed.

Theorem fib_of_rid_typed phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma (fib_of_rid B f b) (TPi (hfiber_rid T B f b) (ty_ren S (hfiber T B f b))).
Proof.
  intros HT HB Hf Hb; pose proof (fib_of_rid_body _ _ _ _ _ _ HT HB Hf Hb) as Hz.
  apply Typing.T_lam;
    [exact (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb) | exact (Presupposition.has_ty_wf_ty _ _ _ _ Hz) | exact Hz].
Qed.

(** * Renaming, and computation at an element *)

Lemma fib_to_rid_ren xi B b : tm_ren xi (fib_to_rid B b) = fib_to_rid (ty_ren xi B) (tm_ren xi b).
Proof.
  unfold fib_to_rid.
  transitivity (lam (pair (fst (var 0)) (tm_ren (up_ren xi) (path_to_rid (ty_ren S B) (tm_ren S b)
    (snd (var 0)))))); [reflexivity |].
  now rewrite path_to_rid_ren, ty_ren_up_shift, tm_ren_up_shift.
Qed.

Lemma fib_of_rid_ren xi B f b :
  tm_ren xi (fib_of_rid B f b) = fib_of_rid (ty_ren xi B) (tm_ren xi f) (tm_ren xi b).
Proof.
  unfold fib_of_rid.
  transitivity (lam (pair (fst (var 0)) (tm_ren (up_ren xi) (rid_to_path (ty_ren S B)
    (app (tm_ren S f) (fst (var 0))) (tm_ren S b) (snd (var 0)))))); [reflexivity |].
  rewrite rid_to_path_ren, ty_ren_up_shift, tm_ren_up_shift.
  transitivity (lam (pair (fst (var 0)) (rid_to_path (ty_ren S (ty_ren xi B))
    (app (tm_ren (up_ren xi) (tm_ren S f)) (fst (var 0))) (tm_ren S (tm_ren xi b)) (snd (var 0)))));
    [reflexivity |].
  now rewrite tm_ren_up_shift.
Qed.

Lemma fib_to_rid_subst1 B b X :
  tm_subst1 X (pair (fst (var 0)) (path_to_rid (ty_ren S B) (tm_ren S b) (snd (var 0)))) =
  pair (fst X) (path_to_rid B b (snd X)).
Proof.
  transitivity (pair (fst X) (tm_subst1 X (path_to_rid (ty_ren S B) (tm_ren S b) (snd (var 0))))); [reflexivity |].
  unfold tm_subst1, Syntax.tm_subst1; rewrite path_to_rid_subst.
  change (ty_subst (Syntax.scons X Syntax.var) (ty_ren S B)) with (ty_subst1 X (ty_ren S B)).
  change (tm_subst (Syntax.scons X Syntax.var) (tm_ren S b)) with (tm_subst1 X (tm_ren S b)).
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

Lemma fib_of_rid_subst1 B f b X :
  tm_subst1 X (pair (fst (var 0)) (rid_to_path (ty_ren S B) (app (tm_ren S f) (fst (var 0))) (tm_ren S b) (snd (var 0)))) =
  pair (fst X) (rid_to_path B (app f (fst X)) b (snd X)).
Proof.
  transitivity (pair (fst X) (tm_subst1 X (rid_to_path (ty_ren S B) (app (tm_ren S f) (fst (var 0)))
    (tm_ren S b) (snd (var 0))))); [reflexivity |].
  unfold tm_subst1, Syntax.tm_subst1; rewrite rid_to_path_subst.
  change (ty_subst (Syntax.scons X Syntax.var) (ty_ren S B)) with (ty_subst1 X (ty_ren S B)).
  change (tm_subst (Syntax.scons X Syntax.var) (tm_ren S b)) with (tm_subst1 X (tm_ren S b)).
  change (tm_subst (Syntax.scons X Syntax.var) (app (tm_ren S f) (fst (var 0))))
    with (app (tm_subst1 X (tm_ren S f)) (fst X)).
  rewrite ty_subst1_shift, !tm_subst1_shift; reflexivity.
Qed.

Lemma fib_to_rid_beta phi Gamma T B f b X :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma X (hfiber T B f b) ->
  tm_eq phi Gamma (app (fib_to_rid B b) X) (pair (fst X) (path_to_rid B b (snd X))) (hfiber_rid T B f b).
Proof.
  intros HT HB Hf Hb HX.
  pose proof (Typing.E_app_beta _ _ _ _ _ _ (hfiber_wf _ _ _ _ _ _ HT HB Hf Hb)
    (fib_to_rid_body _ _ _ _ _ _ HT HB Hf Hb) HX) as E.
  rewrite ty_subst1_shift, fib_to_rid_subst1 in E; exact E.
Qed.

Lemma fib_of_rid_beta phi Gamma T B f b X :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma X (hfiber_rid T B f b) ->
  tm_eq phi Gamma (app (fib_of_rid B f b) X) (pair (fst X) (rid_to_path B (app f (fst X)) b (snd X))) (hfiber T B f b).
Proof.
  intros HT HB Hf Hb HX.
  pose proof (Typing.E_app_beta _ _ _ _ _ _ (hfiber_rid_wf _ _ _ _ _ _ HT HB Hf Hb)
    (fib_of_rid_body _ _ _ _ _ _ HT HB Hf Hb) HX) as E.
  rewrite ty_subst1_shift, fib_of_rid_subst1 in E; exact E.
Qed.
