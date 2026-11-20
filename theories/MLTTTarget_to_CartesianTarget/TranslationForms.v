(** Part (t3a) of docs/plans/d4-d5-cons.md: what the preservation of
    D5's typing by the translation into C5 reads at every rule. The
    translation of contexts ([tr_ctx]) and of a variable's type
    ([tr_in_ctx]); no typed term of D5 is a type former
    ([typed_not_type]), as [Translation.v]'s commutation with
    substitution assumes; the substitution forms of D5's rules
    translated to C5's: a single substitution ([tr_ty_subst1]), the
    substitution under one binder that D5's eliminators of sums write
    [P[t]⇑] ([tr_ty_subst_up1], [tr_sum_inl], [tr_sum_inr]), η's
    expansion ([tr_eta_expand]); and the step of [natrec], whose
    translation [step_app] has C5's step type ([step_app_typed]).
    Source: Written here, by the route of the owner's decision of
    2026-11-16 (docs/process/decisions-archive.md): D4's and D5's Cons
    under univalence by a translation into C5.
    System: MLTTTarget_to_CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.MLTTTarget Require Import AutoSubst.Extra DeclarativeTyping.
From Loquat.MLTTTarget.Syntax Require Import Context.
From Loquat.CartesianTarget Require Syntax SubstLaws Typing Renaming.
From Loquat.MLTTTarget_to_CartesianTarget Require Import Translation.

Module C := Loquat.CartesianTarget.Syntax.
Module T := Loquat.CartesianTarget.Typing.

(** * Contexts and variables *)

Definition tr_ctx (Γ : list term) : list C.ty := List.map tr_ty Γ.

Lemma tr_in_ctx Γ n d : in_ctx Γ n d -> C.in_ctx (tr_ctx Γ) n (tr_ty d).
Proof.
  induction 1; cbn; rewrite tr_ty_ren; constructor; assumption.
Qed.

(** * Typed terms are not type formers *)

Theorem typed_not_type Γ A t : TypingDecl Γ A t -> not_type t.
Proof. induction 1; first [assumption | reflexivity]. Qed.

(** * Substitution forms *)

Lemma tr_ty_subst1 a P : not_type a ->
  tr_ty (P[a..]) = C.ty_subst1 (tr_tm a) (tr_ty P).
Proof.
  intros N; rewrite tr_ty_subst; [| intros []; [exact N | reflexivity]].
  apply SubstLaws.ty_subst_ext; now intros [].
Qed.

Lemma tr_tm_subst1 a t : not_type a ->
  tr_tm (t[a..]) = C.tm_subst1 (tr_tm a) (tr_tm t).
Proof.
  intros N; rewrite tr_tm_subst; [| intros []; [exact N | reflexivity]].
  apply SubstLaws.tm_subst_ext; now intros [].
Qed.

Lemma tr_ty_subst_up1 u P : not_type u ->
  tr_ty (P[u]⇑) = C.ty_subst (C.scons (tr_tm u) (fun n => C.var (S n))) (tr_ty P).
Proof.
  intros N; rewrite tr_ty_subst; [| intros []; [exact N | reflexivity]].
  apply SubstLaws.ty_subst_ext; now intros [].
Qed.

Lemma tr_sum_inl A B P :
  tr_ty (P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑) = T.sumrec_inl_ty (tr_ty P).
Proof. rewrite tr_ty_subst_up1 by reflexivity; reflexivity. Qed.

Lemma tr_sum_inr A B P :
  tr_ty (P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑) = T.sumrec_inr_ty (tr_ty P).
Proof. rewrite tr_ty_subst_up1 by reflexivity; reflexivity. Qed.

Lemma tr_eta_expand f : tr_tm (eta_expand f) = C.app (C.tm_ren S (tr_tm f)) (C.var 0).
Proof. cbn [tr_tm]; now rewrite tr_tm_ren. Qed.

(** * The step of [natrec] *)

Lemma tr_elimSuccHypTy P :
  tr_ty (elimSuccHypTy P) = C.TPi C.TNat (C.TPi (tr_ty P)
    (C.ty_ren S (C.ty_subst (C.scons (C.tsucc (C.var 0)) (fun n => C.var (S n))) (tr_ty P)))).
Proof. unfold elimSuccHypTy; cbn [tr_ty]; rewrite tr_ty_ren, tr_ty_subst_up1 by reflexivity; reflexivity. Qed.

(** Equal types of C5 written with renamings and substitutions, read
    as one substitution, compared pointwise. *)
Ltac subst_eq :=
  rewrite <- !SubstLaws.ty_subst_var_ren, !SubstLaws.ty_subst_comp;
  apply SubstLaws.ty_subst_ext; intros [|[|n]]; reflexivity.

(** C5's step, D5's applied to C5's two variables, has the type C5's
    [natrec] asks of it. *)
Theorem step_app_typed phi G P hs :
  T.has_ty phi G hs (tr_ty (elimSuccHypTy P)) -> T.wf_ty phi (C.TNat :: G) (tr_ty P) ->
  T.has_ty phi (tr_ty P :: C.TNat :: G) (step_app hs) (T.natrec_step_ty (tr_ty P)).
Proof.
  intros H HP.
  assert (HN : T.wf_ctx phi (C.TNat :: G)) by exact (Renaming.wf_ty_wf_ctx _ _ _ HP).
  assert (HG : T.wf_ctx phi (tr_ty P :: C.TNat :: G)) by (constructor; assumption).
  pose proof (Renaming.has_ty_weaken _ _ _ _ _ (Renaming.has_ty_weaken _ _ _ _ _ H HN) HG) as H2.
  rewrite tr_elimSuccHypTy in H2; cbn [C.ty_ren] in H2.
  assert (V1 : T.has_ty phi (tr_ty P :: C.TNat :: G) (C.var 1) C.TNat).
  { change C.TNat with (C.ty_ren S (C.ty_ren S C.TNat)) at 2.
    apply T.T_var; [assumption | repeat constructor]. }
  pose proof (T.T_app _ _ _ _ _ _ H2 V1) as H3; unfold C.ty_subst1 in H3; cbn [C.ty_subst] in H3.
  match type of H3 with T.has_ty _ _ _ (C.TPi ?D _) =>
    replace D with (C.ty_ren S (tr_ty P)) in H3 by subst_eq end.
  assert (V0 : T.has_ty phi (tr_ty P :: C.TNat :: G) (C.var 0) (C.ty_ren S (tr_ty P)))
    by (apply T.T_var; [assumption | constructor]).
  pose proof (T.T_app _ _ _ _ _ _ H3 V0) as H4; unfold step_app.
  match type of H4 with T.has_ty _ _ _ ?X =>
    replace (T.natrec_step_ty (tr_ty P)) with X; [exact H4 |] end.
  unfold C.ty_subst1, T.natrec_step_ty; subst_eq.
Qed.
