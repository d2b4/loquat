(** Part (u5b3) of docs/plans/d4-d5-cons.md, in C5: the fibre
    of [f] over [b] by identity types, [Σ (x : T), Id B (f x) b], D5's
    with its ends kept ([hfiber_id]), its family at an element, its renaming,
    its well-formedness, the parts and pairs of it and of the fibre by
    paths.
    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §9.1 (p. 24): the identity
    types and the path types of a type are equivalent, so that a type is
    contractible by paths if, and only if, it is by identity types; here
    for the fibres of a function, D5's with their ends kept.
    System: CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.CartesianTarget Require Import WeakGlueTyping UaRetract.
Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** * Fibres by identity types *)

(** D5's fibre [Σ (x : T), Id B (f x) b], its ends kept. *)
Definition hfiber_id (T B : ty) (f b : tm) : ty :=
  TSigma T (TId (ty_ren S B) (app (tm_ren S f) (var 0)) (tm_ren S b)).

Lemma hfiber_id_ty B F v g :
  ty_subst1 g (TId (ty_ren S B) (app (tm_ren S F) (var 0)) (tm_ren S v)) = TId B (app F g) v.
Proof.
  unfold app, var, tm_ren, ty_ren, ty_subst1, Syntax.ty_subst1.
  cbn [Syntax.ty_subst Syntax.tm_subst Syntax.scons].
  change (Syntax.ty_subst (Syntax.scons g Syntax.var) (Syntax.ty_ren S B)) with (ty_subst1 g (ty_ren S B)).
  change (Syntax.tm_subst (Syntax.scons g Syntax.var) (Syntax.tm_ren S F)) with (tm_subst1 g (tm_ren S F)).
  change (Syntax.tm_subst (Syntax.scons g Syntax.var) (Syntax.tm_ren S v)) with (tm_subst1 g (tm_ren S v)).
  rewrite ty_subst1_shift, !tm_subst1_shift; reflexivity.
Qed.

Lemma ty_ren_hfiber_id xi T B f b :
  ty_ren xi (hfiber_id T B f b) = hfiber_id (ty_ren xi T) (ty_ren xi B) (tm_ren xi f) (tm_ren xi b).
Proof.
  unfold hfiber_id.
  transitivity (TSigma (ty_ren xi T) (TId (ty_ren (Renamings.up_ren xi) (ty_ren S B))
    (app (tm_ren (Renamings.up_ren xi) (tm_ren S f)) (var 0)) (tm_ren (Renamings.up_ren xi) (tm_ren S b))));
    [reflexivity |].
  now rewrite ty_ren_up_shift, !tm_ren_up_shift.
Qed.

Lemma hfiber_id_wf phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  wf_ty phi Gamma (hfiber_id T B f b).
Proof.
  intros HT HB Hf Hb; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  assert (Hv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (app_weak_typed _ _ _ _ _ _ _ HT Hf Hv) as Hfx.
  apply Typing.W_sigma; [exact HT |].
  apply Typing.W_id; [exact (wf_ty_weaken _ _ _ _ HB HC1) | exact Hfx | exact (has_ty_weaken _ _ _ _ _ Hb HC1)].
Qed.

Lemma hfiber_parts phi Gamma T B f b z :
  wf_ty phi Gamma T -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma z (hfiber T B f b) ->
  has_ty phi Gamma (fst z) T /\ has_ty phi Gamma (app f (fst z)) B /\
  has_ty phi Gamma (snd z) (TPath (ty_dshift B) (app f (fst z)) b).
Proof.
  intros HT Hf Hz; try rewrite hfiber_def in Hz; unfold hfiber in Hz.
  pose proof (Typing.T_fst _ _ _ _ _ Hz) as H1.
  pose proof (Typing.T_snd _ _ _ _ _ Hz) as H2; rewrite hfiber_path_ty in H2.
  pose proof (Typing.T_app _ _ _ _ _ _ Hf H1) as H3; rewrite ty_subst1_shift in H3.
  repeat split; assumption.
Qed.

Lemma hfiber_id_parts phi Gamma T B f b z :
  wf_ty phi Gamma T -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma z (hfiber_id T B f b) ->
  has_ty phi Gamma (fst z) T /\ has_ty phi Gamma (app f (fst z)) B /\
  has_ty phi Gamma (snd z) (TId B (app f (fst z)) b).
Proof.
  intros HT Hf Hz; unfold hfiber_id in Hz.
  pose proof (Typing.T_fst _ _ _ _ _ Hz) as H1.
  pose proof (Typing.T_snd _ _ _ _ _ Hz) as H2; rewrite hfiber_id_ty in H2.
  pose proof (Typing.T_app _ _ _ _ _ _ Hf H1) as H3; rewrite ty_subst1_shift in H3.
  repeat split; assumption.
Qed.

Lemma hfiber_pair_typed phi Gamma T B f b x p :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma x T -> has_ty phi Gamma p (TPath (ty_dshift B) (app f x) b) ->
  has_ty phi Gamma (pair x p) (hfiber T B f b).
Proof.
  intros HT HB Hf Hb Hx Hp; pose proof (wf_ty_wf_ctx _ _ _ HT) as HC.
  assert (HC1 : wf_ctx phi (T :: Gamma)) by (apply Typing.C_cons; [exact HC | exact HT]).
  assert (Hv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by (apply Typing.T_var; [exact HC1 | constructor]).
  pose proof (app_weak_typed _ _ _ _ _ _ _ HT Hf Hv) as Hfx.
  pose proof (wf_ty_weaken _ _ _ _ HB HC1) as HB1.
  try rewrite hfiber_def; unfold hfiber; apply Typing.T_pair; [exact HT | | exact Hx | rewrite hfiber_path_ty; exact Hp].
  apply Typing.W_path; [exact (wf_ty_dshift _ _ _ HB1) | |]; rewrite ty_dsubst1_shift;
    [exact Hfx | exact (has_ty_weaken _ _ _ _ _ Hb HC1)].
Qed.

Lemma hfiber_id_pair_typed phi Gamma T B f b x q :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi Gamma x T -> has_ty phi Gamma q (TId B (app f x) b) ->
  has_ty phi Gamma (pair x q) (hfiber_id T B f b).
Proof.
  intros HT HB Hf Hb Hx Hq.
  pose proof (hfiber_id_wf _ _ _ _ _ _ HT HB Hf Hb) as HW; unfold hfiber_id in HW |- *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  apply Typing.T_pair; [exact HT | exact HP | exact Hx | rewrite hfiber_id_ty; exact Hq].
Qed.

