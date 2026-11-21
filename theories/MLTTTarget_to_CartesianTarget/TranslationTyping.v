(** Part (t3) of docs/plans/d4-d5-cons.md: the translation of D5 into
    C5 preserves D5's five judgments ([tr_decl]): a well-formed context,
    type, typed term, type conversion or term conversion of D5 goes to
    one of C5 at any list of cofibrations [phi], a typed term going
    also to no type former ([not_type]). The proof is a mutual
    induction on D5's derivations, each rule sent to C5's namesake,
    except the five rules of reflexivity and J (the typing of [tRefl]
    and of [tIdElim], their congruences, and J's computation on
    [tRefl]), which are the theorem's hypotheses, each the induction's
    case at its rule ([refl_case] to [idelim_refl_case]), which
    TranslationId.v and TranslationJ.v discharge ([tr_judgments]).
    Source: Written here, by the route of the owner's decision of
    2026-11-16 (docs/process/decisions-archive.md): D4's and D5's Cons
    under univalence by a translation into C5.
    System: MLTTTarget_to_CartesianTarget. Layer: syntactic metatheory.
    License: MIT. *)
From Loquat.MLTTTarget Require Import AutoSubst.Extra DeclarativeInduction.
From Loquat.MLTTTarget.Syntax Require Import Context Weakening.
From Loquat.CartesianTarget Require Syntax SubstLaws Typing Renaming Presupposition
  ContextLaws RowComPiSigmaTyping.
From Loquat.MLTTTarget_to_CartesianTarget Require Import Translation TranslationForms.

Module C := Loquat.CartesianTarget.Syntax.
Module T := Loquat.CartesianTarget.Typing.


(** * Substitution keeps a term off the type formers *)

Lemma not_type_subst t sigma : not_type t -> (forall n, not_type (sigma n)) ->
  not_type (t[sigma]).
Proof.
  unfold not_type; intros N S; destruct t; cbn in *; try discriminate; try reflexivity.
  apply S.
Qed.

(** * The step of [natrec], converted and computed *)

Lemma step_app_conv phi G P hs hs' :
  T.tm_eq phi G hs hs' (tr_ty (elimSuccHypTy P)) -> T.wf_ty phi (C.TNat :: G) (tr_ty P) ->
  T.tm_eq phi (tr_ty P :: C.TNat :: G) (step_app hs) (step_app hs') (T.natrec_step_ty (tr_ty P)).
Proof.
  intros H HP.
  assert (HN : T.wf_ctx phi (C.TNat :: G)) by exact (Renaming.wf_ty_wf_ctx _ _ _ HP).
  assert (HG : T.wf_ctx phi (tr_ty P :: C.TNat :: G)) by (constructor; assumption).
  pose proof (RowComPiSigmaTyping.R.tm_eq_ren _ _ _ _ _ _ _ (ContextLaws.ren_ok_shift _ _) HG
    (RowComPiSigmaTyping.R.tm_eq_ren _ _ _ _ _ _ _ (ContextLaws.ren_ok_shift _ _) HN H)) as H2.
  rewrite tr_elimSuccHypTy in H2; cbn [C.ty_ren] in H2.
  assert (V1 : T.has_ty phi (tr_ty P :: C.TNat :: G) (C.var 1) C.TNat).
  { change C.TNat with (C.ty_ren S (C.ty_ren S C.TNat)) at 2.
    apply T.T_var; [assumption | repeat constructor]. }
  pose proof (T.E_app _ _ _ _ _ _ _ _ H2 (T.E_refl _ _ _ _ V1)) as H3;
    unfold C.ty_subst1 in H3; cbn [C.ty_subst] in H3.
  match type of H3 with T.tm_eq _ _ _ _ (C.TPi ?D _) =>
    replace D with (C.ty_ren S (tr_ty P)) in H3 by subst_eq end.
  assert (V0 : T.has_ty phi (tr_ty P :: C.TNat :: G) (C.var 0) (C.ty_ren S (tr_ty P)))
    by (apply T.T_var; [assumption | constructor]).
  pose proof (T.E_app _ _ _ _ _ _ _ _ H3 (T.E_refl _ _ _ _ V0)) as H4; unfold step_app.
  match type of H4 with T.tm_eq _ _ _ _ ?X =>
    replace (T.natrec_step_ty (tr_ty P)) with X; [exact H4 |] end.
  unfold C.ty_subst1, T.natrec_step_ty; subst_eq.
Qed.

Lemma step_app_inst r n hs :
  C.tm_subst (C.scons r (C.scons n C.var)) (step_app hs) = C.app (C.app hs n) r.
Proof.
  unfold step_app; cbn [C.tm_subst]; rewrite !SubstLaws.tm_subst_ren.
  f_equal; f_equal. rewrite <- (SubstLaws.tm_subst_id hs) at 2.
  apply SubstLaws.tm_subst_ext; reflexivity.
Qed.

(** * The judgments translated *)

Section Motives.
Variable phi : list Loquat.CartesianInterval_Conj.Syntax.cof.

Definition Pcon (Γ : context) : Prop := T.wf_ctx phi (tr_ctx Γ).
Definition Pty (Γ : context) (A : term) : Prop := T.wf_ty phi (tr_ctx Γ) (tr_ty A).
Definition Ptm (Γ : context) (A t : term) : Prop :=
  not_type t /\ T.has_ty phi (tr_ctx Γ) (tr_tm t) (tr_ty A).
Definition PtyEq (Γ : context) (A B : term) : Prop :=
  T.ty_eq phi (tr_ctx Γ) (tr_ty A) (tr_ty B).
Definition PtmEq (Γ : context) (A t u : term) : Prop :=
  not_type t /\ not_type u /\ T.tm_eq phi (tr_ctx Γ) (tr_tm t) (tr_tm u) (tr_ty A).

(** The induction's cases at the five rules of reflexivity and J. *)
Definition refl_case : Prop := forall Γ A x,
  Pty Γ A -> Ptm Γ A x -> Ptm Γ (tId A x x) (tRefl A x).
Definition idelim_case : Prop := forall Γ A x P hr y e,
  Pty Γ A -> Ptm Γ A x ->
  Pty (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  Ptm Γ P[tRefl A x .: x..] hr -> Ptm Γ A y -> Ptm Γ (tId A x y) e ->
  Ptm Γ P[e .: y..] (tIdElim A x P hr y e).
Definition refl_cong_case : Prop := forall Γ A A' x x',
  PtyEq Γ A A' -> PtmEq Γ A x x' -> PtmEq Γ (tId A x x) (tRefl A x) (tRefl A' x').
Definition idelim_cong_case : Prop := forall Γ A A' x x' P P' hr hr' y y' e e',
  Pty Γ A -> Ptm Γ A x -> PtyEq Γ A A' -> PtmEq Γ A x x' ->
  PtyEq (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
  PtmEq Γ P[tRefl A x .: x..] hr hr' -> PtmEq Γ A y y' -> PtmEq Γ (tId A x y) e e' ->
  PtmEq Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Definition idelim_refl_case : Prop := forall Γ A x P hr y A' z,
  Pty Γ A -> Ptm Γ A x ->
  Pty (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  Ptm Γ P[tRefl A x .: x..] hr -> Ptm Γ A y -> Pty Γ A' -> Ptm Γ A z ->
  PtyEq Γ A A' -> PtmEq Γ A x y -> PtmEq Γ A x z ->
  PtmEq Γ P[tRefl A' z .: y..] (tIdElim A x P hr y (tRefl A' z)) hr.

End Motives.

Ltac tr_unfold :=
  unfold Pcon, Pty, Ptm, PtyEq, PtmEq, tr_ctx in *; cbn [List.map tr_ty tr_tm] in *.

(** Rewriting C5's sides of a case: the hypotheses' conjunctions split,
    each type conversion's sides well formed, D5's substitution forms
    read as C5's. *)
Ltac tr_prep :=
  intros; tr_unfold; repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat (rewrite tr_ty_subst1 in * by first [assumption | reflexivity]);
  repeat (rewrite tr_tm_subst1 in * by first [assumption | reflexivity]);
  rewrite ?tr_sum_inl, ?tr_sum_inr, ?tr_tm_ren, ?tr_ty_ren in *; cbn [tr_tm tr_ty] in *;
  repeat match goal with H : T.ty_eq _ _ _ _ |- _ =>
    let a := fresh in let b := fresh in
    destruct (Presupposition.ty_eq_wf_ty _ _ _ _ H) as [a b]; revert a b H end;
  intros;
  try (split; [first [assumption | reflexivity] |]);
  try (split; [first [assumption | reflexivity] |]).

(** A substituted term's [not_type], from its parts'. *)
Ltac tr_not_type :=
  apply not_type_subst; [assumption | intros []; [assumption | reflexivity]].

Theorem tr_decl phi :
  refl_case phi -> idelim_case phi -> refl_cong_case phi -> idelim_cong_case phi ->
  idelim_refl_case phi ->
  WfDeclInductionConcl (Pcon phi) (Pty phi) (Ptm phi) (PtyEq phi) (PtmEq phi).
Proof.
  intros Hrefl Helim Hrcong Hecong Heref.
  apply WfDeclInduction.
  (* The five rules of reflexivity and J: the hypotheses. *)
  all: try (intros; first [eapply Hrefl | eapply Helim | eapply Hrcong | eapply Hecong
    | eapply Heref]; eassumption).
  all: tr_prep.
  (* Each rule whose premises C5's namesake takes as they are. *)
  all: try solve [econstructor; eassumption | econstructor; econstructor; eassumption].
  (* Variables, abstractions, and [natrec]'s step. *)
  all: try solve [eapply T.T_var; [assumption | apply tr_in_ctx; assumption]].
  all: try solve [eapply T.T_lam; [eassumption | eapply Presupposition.has_ty_wf_ty; eassumption
    | eassumption]].
  all: try solve [eapply T.T_natrec; eauto using step_app_typed].
  all: try solve [eapply T.E_natrec; eauto using step_app_conv].
  (* β and η. *)
  all: try solve [split; [tr_not_type | eapply T.E_app_beta; eassumption]].
  all: try solve [apply T.E_sym; first [eapply T.E_lam_eta | eapply T.E_pair_eta]; eassumption].
  (* The eliminators' computation on constructors. *)
  all: try solve [eapply T.E_natrec_zero; eapply T.T_natrec; eauto using step_app_typed;
    apply T.T_zero; eapply Presupposition.has_ty_wf_ctx; eassumption].
  all: try solve [rewrite <- step_app_inst; eapply T.E_natrec_succ; eapply T.T_natrec;
    eauto using step_app_typed; apply T.T_succ; assumption].
  all: try solve [first [eapply T.E_if_true | eapply T.E_if_false]; eapply T.T_if; eauto;
    first [apply T.T_true | apply T.T_false]; eapply Presupposition.has_ty_wf_ctx; eassumption].
  all: try solve [split; [tr_not_type | first [eapply T.E_sumrec_inl | eapply T.E_sumrec_inr];
    eassumption]].
  (* Congruences that take a well-formed side. *)
  all: try solve [first [eapply T.E_pair | eapply T.E_inl | eapply T.E_inr]; eassumption].
  (* Unit's η, between two terms. *)
  all: try solve [eapply T.E_trans; [eapply T.E_unit_eta; eassumption
    | apply T.E_sym; eapply T.E_unit_eta; eassumption]].
  (* The second projection's β, at the type C5 gives it. *)
  eapply T.E_conv; [eapply T.E_snd_beta; eassumption |].
  eapply RowComPiSigmaTyping.R.ty_eq_subst1_arg;
    [eapply Presupposition.has_ty_wf_ctx; eassumption | eassumption | eassumption |].
  apply T.E_sym; eapply T.E_fst_beta; eassumption.
Qed.
