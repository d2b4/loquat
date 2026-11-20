(** The fibre of the identity of a type [A] of C5 over a point [a1],
    [(x : A) × Path A x a1] ([fib]), its contraction onto its centre
    [(a1, refl)] ([fib_contr], [fib_path_typed]), and its pairs and
    projections; for part (u5b2) of docs/plans/d4-d5-cons.md
    (UaPathRound.v).

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, §3.2 (p. 7): singletons are contractible.
    The paper contracts [(x : A) × Path A a x] by a connection; this
    file takes IdentityEquiv.v's contraction of the fibre of the
    identity, by composition, at the point [a1]
    ([IdentityTyping.contraction_typed]).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping.
From Loquat.CartesianTarget Require RowWeakGlueTyping Presupposition IdentitySquare IdentityTyping.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** The fibre of the identity of [A] over [a1]. *)
Definition fib (A : ty) (a1 : tm) : ty := Equivalences.hfiber A A IdentityEquiv.id_fun a1.

(** The contraction of the fibre over [a1] onto its centre [(a1, refl)]. *)
Definition fib_contr (A : ty) (a1 : tm) : tm :=
  Syntax.tm_subst (Syntax.scons a1 Syntax.var) (IdentityEquiv.contraction (ty_ren S A)).

Lemma fib_contr_typed phi Gamma A a1 :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A ->
  has_ty phi Gamma (fib_contr A a1)
    (TPi (fib A a1) (TPath (ty_dshift (ty_ren S (fib A a1)))
       (pair (tm_ren S a1) (plam (tm_dshift (tm_ren S a1)))) (var 0))).
Proof.
  intros HA Ha1; pose proof (Presupposition.has_ty_wf_ctx _ _ _ _ Ha1) as HG.
  pose proof (has_ty_subst1 _ _ _ _ _ _ HG (IdentityTyping.contraction_typed _ _ _ HA) Ha1) as H.
  unfold Syntax.ty_subst1 in H.
  cbn [Syntax.ty_subst Syntax.tm_subst Syntax.ty_dshift Syntax.up Syntax.scons] in H.
  unfold IdentityFiber.fibX in H.
  rewrite !ty_subst_hfiber, ty_subst_dshift, ty_subst_up_shift, ty_subst_hfiber in H.
  change (Syntax.ty_subst (Syntax.scons a1 Syntax.var) (Syntax.ty_ren S A)) with (ty_subst1 a1 (ty_ren S A)) in H.
  rewrite ty_subst1_shift in H.
  change (Syntax.tm_subst (Syntax.scons a1 Syntax.var) (Syntax.var 0)) with a1 in H.
  change (Syntax.tm_subst (Syntax.scons a1 Syntax.var) IdentityEquiv.id_fun) with IdentityEquiv.id_fun in H.
  change (Syntax.dlift (Syntax.up (Syntax.scons a1 Syntax.var)) 1) with (tm_dshift (tm_ren S a1)) in H.
  exact H.
Qed.

Lemma fib_path_typed phi Gamma A a1 y :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> has_ty phi Gamma y (fib A a1) ->
  has_ty phi Gamma (app (fib_contr A a1) y) (TPath (ty_dshift (fib A a1)) (pair a1 (plam (tm_dshift a1))) y).
Proof.
  intros HA Ha1 Hy; pose proof (T_app _ _ _ _ _ _ (fib_contr_typed _ _ _ _ HA Ha1) Hy) as H.
  unfold Syntax.ty_subst1, TPath, ty_dshift, pair, plam, tm_dshift, var, tm_ren, ty_ren in H.
  cbn [Syntax.ty_subst Syntax.tm_subst Syntax.up Syntax.scons] in H.
  rewrite ty_subst_dshift, tm_subst_dshift in H.
  change (Syntax.ty_subst (Syntax.scons y Syntax.var) (Syntax.ty_ren S (fib A a1)))
    with (ty_subst1 y (ty_ren S (fib A a1))) in H.
  change (Syntax.tm_subst (Syntax.scons y Syntax.var) (Syntax.tm_ren S a1)) with (tm_subst1 y (tm_ren S a1)) in H.
  rewrite ty_subst1_shift, tm_subst1_shift in H; exact H.
Qed.

Lemma fib_wf phi Gamma A a1 : wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> wf_ty phi Gamma (fib A a1).
Proof. intros HA Ha1; exact (hfiber_wf _ _ _ _ _ _ HA HA (IdentitySquare.id_fun_typed _ _ _ HA) Ha1). Qed.

Lemma fib_fam_subst1 A a1 x :
  Syntax.ty_subst1 x (Syntax.TPath (Syntax.ty_dshift (Syntax.ty_ren S A))
    (Syntax.app (Syntax.tm_ren S IdentityEquiv.id_fun) (Syntax.var 0)) (Syntax.tm_ren S a1)) =
  TPath (ty_dshift A) (app IdentityEquiv.id_fun x) a1.
Proof.
  unfold Syntax.ty_subst1; cbn [Syntax.ty_subst Syntax.tm_subst Syntax.up Syntax.scons].
  rewrite ty_subst_dshift.
  change (Syntax.ty_subst (Syntax.scons x Syntax.var) (Syntax.ty_ren S A)) with (ty_subst1 x (ty_ren S A)).
  change (Syntax.tm_subst (Syntax.scons x Syntax.var) (Syntax.tm_ren S a1)) with (tm_subst1 x (tm_ren S a1)).
  change (Syntax.tm_subst (Syntax.scons x Syntax.var) (Syntax.tm_ren S IdentityEquiv.id_fun))
    with IdentityEquiv.id_fun.
  rewrite ty_subst1_shift, tm_subst1_shift; reflexivity.
Qed.

Lemma fib_pair_typed phi Gamma A a1 x q :
  wf_ty phi Gamma A -> has_ty phi Gamma a1 A -> has_ty phi Gamma x A ->
  has_ty phi Gamma q (TPath (ty_dshift A) (app IdentityEquiv.id_fun x) a1) ->
  has_ty phi Gamma (pair x q) (fib A a1).
Proof.
  intros HA Ha1 Hx Hq; pose proof (fib_wf _ _ _ _ HA Ha1) as HF.
  destruct (wf_sigma_inv _ _ _ _ HF) as [_ HP].
  unfold fib, Equivalences.hfiber; apply T_pair; [exact HA | exact HP | exact Hx |].
  rewrite fib_fam_subst1; exact Hq.
Qed.

Lemma fib_parts_typed phi Gamma A a1 z :
  has_ty phi Gamma z (fib A a1) ->
  has_ty phi Gamma (fst z) A /\
  has_ty phi Gamma (snd z) (TPath (ty_dshift A) (app IdentityEquiv.id_fun (fst z)) a1).
Proof.
  intros Hz; split; [exact (T_fst _ _ _ _ _ Hz) |].
  pose proof (T_snd _ _ _ _ _ Hz) as H; rewrite fib_fam_subst1 in H; exact H.
Qed.
