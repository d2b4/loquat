(** Part (t4b) of docs/plans/d4-d5-cons.md: the other three hypotheses
    of TranslationTyping.v's [tr_decl] hold, the induction's cases at
    D5's rules of J, so that D5's five judgments go to C5's with no
    hypothesis ([tr_judgments]). D5's [tIdElim A x P hr y e] goes to
    C5's J over the singleton type [Σ (a : A) Id A a x] (Typing.v's
    [singleton] and [T_idJ]), at the motive [P] with its two variables
    read off the singleton's pair ([sing_subst], a substitution of
    C5's typing by [sing_subst_ok]).
    The motive at a pair [(u, p)] is, up to the pair's projections,
    D5's motive at [u] and [p] ([motive_pair]); so J is typed
    ([tr_idelim_case]), its congruence is C5's [E_idJ]
    ([tr_idelim_cong_case]), and its computation on reflexivity is
    TransportTyping.v's [idJ_trefl] after the scrutinee's [trefl z] is
    moved to [trefl x] ([tr_idelim_refl_case]).

    Source: Written here, by the route of the owner's decision of
    2026-11-16 (docs/process/decisions-archive.md): D4's and D5's Cons
    under univalence by a translation into C5.

    System: MLTTTarget_to_CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget Require Import AutoSubst.Extra DeclarativeInduction.
From Loquat.MLTTTarget.Syntax Require Import Weakening.
From Loquat.CartesianTarget Require Syntax SubstLaws Typing Renaming Presupposition
  Substitution Functionality ElimEqTyping TransportTyping KanEquations.
From Loquat.MLTTTarget_to_CartesianTarget Require Import Translation TranslationForms
  TranslationTyping TranslationId.

Module C := Loquat.CartesianTarget.Syntax.
Module T := Loquat.CartesianTarget.Typing.

(** Equal types and terms written with renamings and substitutions,
    the left side a type or term, read as one substitution of it. *)
Ltac ty_back := rewrite <- !SubstLaws.ty_subst_var_ren, ?SubstLaws.ty_subst_comp;
  match goal with |- ?X = _ => rewrite <- (SubstLaws.ty_subst_id X) at 1 end;
  apply SubstLaws.ty_subst_ext; intros [|[|?]]; reflexivity.
Ltac tm_back := rewrite <- !SubstLaws.tm_subst_var_ren, ?SubstLaws.tm_subst_comp;
  match goal with |- ?X = _ => rewrite <- (SubstLaws.tm_subst_id X) at 1 end;
  apply SubstLaws.tm_subst_ext; intros [|[|?]]; reflexivity.

(** * C5's side: J's motive over the singleton type *)

(** [sing_subst] is a substitution from the context of D5's motive,
    [A] and an identity at the variable, to the singleton's. *)
Lemma sing_subst_ok phi G A a1 :
  T.wf_ctx phi G -> T.wf_ty phi G A -> T.has_ty phi G a1 A ->
  Substitution.subst_ok phi sing_subst
    (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1) :: A :: G) (T.singleton A a1 :: G).
Proof.
  intros HG HA Ha1.
  assert (HS : T.wf_ty phi G (T.singleton A a1)) by now apply ElimEqTyping.wf_ty_singleton.
  assert (HD : T.wf_ctx phi (T.singleton A a1 :: G)) by now constructor.
  assert (V : T.has_ty phi (T.singleton A a1 :: G) (C.var 0) (C.ty_ren S (T.singleton A a1)))
    by (apply T.T_var; [exact HD | constructor]).
  intros n B Hn; inversion Hn as [|? ? ? ? Hm]; subst.
  - pose proof (T.T_snd phi _ (C.ty_ren S A) (C.ty_ren (Renamings.up_ren S)
      (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1))) _ V) as H.
    match goal with |- T.has_ty _ _ _ ?X => replace X with (C.ty_subst1 (C.fst (C.var 0))
      (C.ty_ren (Renamings.up_ren S) (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1)))) end;
      [exact H | unfold C.ty_subst1; subst_eq].
  - inversion Hm as [|k A1 ? ? Hk]; subst; cbn [sing_subst].
    + pose proof (T.T_fst _ _ _ _ _ V) as H.
      match goal with |- T.has_ty _ _ _ ?X => replace X with (C.ty_ren S A) by subst_eq end.
      exact H.
    + match goal with |- T.has_ty _ _ _ ?X =>
        replace X with (C.ty_ren S A1) by (clear; subst_eq) end.
      apply T.T_var; [exact HD | now constructor].
Qed.

(** So is the substitution of a term [u] and an identity [p] at it,
    which D5's motive is instantiated by. *)
Lemma two_subst_ok phi G A a1 u p :
  T.wf_ctx phi G -> T.has_ty phi G u A -> T.has_ty phi G p (C.TId A u a1) ->
  Substitution.subst_ok phi (C.scons p (C.scons u C.var))
    (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1) :: A :: G) G.
Proof.
  intros HG Hu Hp n B Hn; inversion Hn as [|? ? ? ? Hm]; subst.
  - match goal with |- T.has_ty _ _ _ ?X => replace X with (C.TId A u a1) end; [exact Hp |].
    cbn [Syntax.ty_ren Syntax.ty_subst Syntax.tm_ren Syntax.tm_subst]; f_equal; [ty_back | tm_back].
  - inversion Hm as [|k A1 ? ? Hk]; subst; cbn [C.scons].
    + match goal with |- T.has_ty _ _ _ ?X => replace X with A by ty_back end; exact Hu.
    + match goal with |- T.has_ty _ _ _ ?X => replace X with A1 by (clear; ty_back) end.
      apply T.T_var; [exact HG | exact Hk].
Qed.

(** The singleton's fibre is well formed. *)
Lemma wf_id_fiber phi G A a1 :
  T.wf_ctx phi G -> T.wf_ty phi G A -> T.has_ty phi G a1 A ->
  T.wf_ty phi (A :: G) (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1)).
Proof.
  intros HG HA Ha1; pose proof (T.C_cons _ _ _ HG HA) as HD; apply T.W_id.
  - now apply Renaming.wf_ty_weaken.
  - apply T.T_var; [exact HD | apply Syntax.in_here].
  - now apply Renaming.has_ty_weaken.
Qed.

(** J's motive at the singleton's pair [(u, p)] is, up to the pair's
    projections, D5's motive at [u] and [p]. *)
Lemma motive_pair phi G A a1 P u p :
  T.wf_ctx phi G -> T.wf_ty phi G A -> T.has_ty phi G a1 A ->
  T.wf_ty phi (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1) :: A :: G) P ->
  T.has_ty phi G u A -> T.has_ty phi G p (C.TId A u a1) ->
  T.ty_eq phi G (C.ty_subst (C.scons p (C.scons u C.var)) P)
    (C.ty_subst1 (C.pair u p) (C.ty_subst sing_subst P)).
Proof.
  intros HG HA Ha1 HP Hu Hp.
  pose proof (wf_id_fiber _ _ _ _ HG HA Ha1) as HB.
  assert (Hp' : T.has_ty phi G p (C.ty_subst1 u (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1)))).
  { match goal with |- T.has_ty _ _ _ ?X => replace X with (C.TId A u a1) end; [exact Hp |].
    unfold C.ty_subst1; cbn [Syntax.ty_subst Syntax.tm_subst C.scons];
      f_equal; [ty_back | tm_back]. }
  unfold C.ty_subst1 at 1; rewrite SubstLaws.ty_subst_comp.
  apply (proj1 (proj2 Functionality.judg_subst_eq) _ _ _ HP); [| exact HG].
  split; [now apply (two_subst_ok _ _ _ a1) |].
  intros n B Hn; inversion Hn as [|? ? ? ? Hm]; subst.
  - match goal with |- T.tm_eq _ _ _ _ ?X => replace X with (C.TId A u a1) end.
    + pose proof (T.E_snd_beta _ _ _ _ _ _ HA HB Hu Hp') as H.
      unfold C.ty_subst1 in H; cbn [Syntax.ty_subst Syntax.tm_subst C.scons] in H.
      rewrite <- !SubstLaws.ty_subst_var_ren, <- !SubstLaws.tm_subst_var_ren,
        !SubstLaws.ty_subst_comp, !SubstLaws.tm_subst_comp, SubstLaws.ty_subst_id,
        SubstLaws.tm_subst_id in H.
      apply T.E_sym; exact H.
    + cbn [Syntax.ty_ren Syntax.ty_subst Syntax.tm_ren Syntax.tm_subst C.scons];
        f_equal; [ty_back | tm_back].
  - inversion Hm as [|k A1 ? ? Hk]; subst; cbn [C.scons sing_subst Syntax.tm_subst].
    + match goal with |- T.tm_eq _ _ _ _ ?X => replace X with A by ty_back end.
      apply T.E_sym; exact (T.E_fst_beta _ _ _ _ _ _ HA HB Hu Hp').
    + match goal with |- T.tm_eq _ _ _ _ ?X => replace X with A1 by (clear; ty_back) end.
      apply T.E_refl, T.T_var; [exact HG | exact Hk].
Qed.

(** D5's motive at equal pairs of terms. *)
Lemma motive_eq phi G A a1 P u u' p p' :
  T.wf_ctx phi G ->
  T.wf_ty phi (C.TId (C.ty_ren S A) (C.var 0) (C.tm_ren S a1) :: A :: G) P ->
  T.has_ty phi G u A -> T.tm_eq phi G u u' A ->
  T.has_ty phi G p (C.TId A u a1) -> T.tm_eq phi G p p' (C.TId A u a1) ->
  T.ty_eq phi G (C.ty_subst (C.scons p (C.scons u C.var)) P)
    (C.ty_subst (C.scons p' (C.scons u' C.var)) P).
Proof.
  intros HG HP Hu Huu Hp Hpp.
  apply (proj1 (proj2 Functionality.judg_subst_eq) _ _ _ HP); [| exact HG].
  split; [now apply (two_subst_ok _ _ _ a1) |].
  intros n B Hn; inversion Hn as [|? ? ? ? Hm]; subst.
  - match goal with |- T.tm_eq _ _ _ _ ?X => replace X with (C.TId A u a1) end; [exact Hpp |].
    cbn [Syntax.ty_ren Syntax.ty_subst Syntax.tm_ren Syntax.tm_subst C.scons];
      f_equal; [ty_back | tm_back].
  - inversion Hm as [|k A1 ? ? Hk]; subst; cbn [C.scons].
    + match goal with |- T.tm_eq _ _ _ _ ?X => replace X with A by ty_back end; exact Huu.
    + match goal with |- T.tm_eq _ _ _ _ ?X => replace X with A1 by (clear; ty_back) end.
      apply T.E_refl, T.T_var; [exact HG | exact Hk].
Qed.

(** * D5's side: the weakening of J's motive's context, and the
    motive at two terms *)

Lemma tr_wk1 Γ B A t :
  tr_ty A⟨@wk1 Γ B⟩ = C.ty_ren S (tr_ty A) /\ tr_tm t⟨@wk1 Γ B⟩ = C.tm_ren S (tr_tm t).
Proof.
  split; [refine (proj1 (tr_ren A _ S _)) | refine (proj2 (tr_ren t _ S _))];
    intros n; cbn; now rewrite wk_to_ren_id.
Qed.

Lemma tr_motive_subst P a b : not_type a -> not_type b ->
  tr_ty P[a .: b..] = C.ty_subst (C.scons (tr_tm a) (C.scons (tr_tm b) C.var)) (tr_ty P).
Proof.
  intros Na Nb; rewrite tr_ty_subst;
    [apply SubstLaws.ty_subst_ext; intros [|[|n]]; reflexivity
    | intros [|[|n]]; first [assumption | reflexivity]].
Qed.

(** * The three cases at J's rules *)

Lemma tr_idelim_case phi : idelim_case phi.
Proof.
  intros Γ A x P hr y e HA [Nx Hx] HP [Nhr Hhr] [Ny Hy] [Ne He].
  tr_unfold; split; [reflexivity |].
  rewrite !tr_motive_subst in Hhr |- * by first [assumption | reflexivity].
  rewrite (proj1 (tr_wk1 _ _ _ x)), (proj2 (tr_wk1 _ _ A _)) in HP.
  set (G := list_map tr_ty Γ) in *.
  assert (HG : T.wf_ctx phi G) by exact (Presupposition.has_ty_wf_ctx _ _ _ _ Hx).
  pose proof (TransportTyping.has_ty_trefl _ _ _ _ HA Hx) as Hrefl.
  apply T.T_conv with (C.ty_subst1 (C.pair (tr_tm y) (tr_tm e)) (C.ty_subst sing_subst (tr_ty P)));
    [| apply T.TE_sym; apply motive_pair with (A := tr_ty A) (a1 := tr_tm x); assumption].
  assert (HS : T.wf_ty phi G (T.singleton (tr_ty A) (tr_tm x)))
    by exact (ElimEqTyping.wf_ty_singleton _ _ _ _ HG HA Hx).
  apply T.T_idJ with (a1 := tr_tm x); [exact He | exact HA | exact HS | | | ].
  - exact (Functionality.wf_ty_subst _ _ _ _ _ HP (sing_subst_ok _ _ _ _ HG HA Hx)
      (T.C_cons _ _ _ HG HS)).
  - exact (T.T_conv _ _ _ _ _ Hhr (motive_pair _ _ _ _ _ _ _ HG HA Hx HP Hx Hrefl)).
  - exact (T.W_id _ _ _ _ _ HA Hy Hx).
Qed.

Lemma tr_idelim_cong_case phi : idelim_cong_case phi.
Proof.
  intros Γ A A' x x' P P' hr hr' y y' e e' HA [Nx Hx] HAA [_ [Nx' Hxx]] HPP [Nhr [Nhr' Hhh]]
    [Ny [Ny' Hyy]] [Ne [Ne' Hee]].
  tr_unfold; split; [reflexivity | split; [reflexivity |]].
  rewrite !tr_motive_subst in Hhh |- * by first [assumption | reflexivity].
  rewrite (proj1 (tr_wk1 _ _ _ x)), (proj2 (tr_wk1 _ _ A _)) in HPP.
  set (G := list_map tr_ty Γ) in *.
  assert (HG : T.wf_ctx phi G) by exact (Presupposition.has_ty_wf_ctx _ _ _ _ Hx).
  destruct (Presupposition.ty_eq_wf_ty _ _ _ _ HPP) as [HP _].
  destruct (Presupposition.tm_eq_has_ty _ _ _ _ _ Hyy) as [Hy _].
  destruct (Presupposition.tm_eq_has_ty _ _ _ _ _ Hee) as [He _].
  pose proof (TransportTyping.has_ty_trefl _ _ _ _ HA Hx) as Hrefl.
  assert (HS : T.wf_ty phi G (T.singleton (tr_ty A) (tr_tm x)))
    by exact (ElimEqTyping.wf_ty_singleton _ _ _ _ HG HA Hx).
  apply T.E_conv with (C.ty_subst1 (C.pair (tr_tm y) (tr_tm e)) (C.ty_subst sing_subst (tr_ty P)));
    [| apply T.TE_sym; apply motive_pair with (A := tr_ty A) (a1 := tr_tm x); assumption].
  apply T.E_idJ with (a1 := tr_tm x); [exact HAA | exact Hee | exact HS | |].
  - exact (Functionality.ty_eq_subst _ _ _ _ _ _ HPP (sing_subst_ok _ _ _ _ HG HA Hx)
      (T.C_cons _ _ _ HG HS)).
  - exact (T.E_conv _ _ _ _ _ _ Hhh (motive_pair _ _ _ _ _ _ _ HG HA Hx HP Hx Hrefl)).
Qed.

Lemma tr_idelim_refl_case phi : idelim_refl_case phi.
Proof.
  intros Γ A x P hr y A' z HA Hx' HP Hhr' Hy' HA' Hz' HAA Hxy' Hxz'.
  pose proof (tr_refl_cong_case phi Γ A A x z (T.TE_refl _ _ _ HA) Hxz') as [_ [_ Hrr]].
  destruct Hx' as [Nx Hx], Hhr' as [Nhr Hhr], Hy' as [Ny Hy], Hz' as [Nz Hz],
    Hxy' as [_ [_ Hxy]], Hxz' as [_ [_ Hxz]].
  tr_unfold; split; [reflexivity | split; [exact Nhr |]].
  rewrite !tr_motive_subst in Hhr |- * by first [assumption | reflexivity].
  rewrite (proj1 (tr_wk1 _ _ _ x)), (proj2 (tr_wk1 _ _ A _)) in HP.
  set (G := list_map tr_ty Γ) in *.
  assert (HG : T.wf_ctx phi G) by exact (Presupposition.has_ty_wf_ctx _ _ _ _ Hx).
  pose proof (TransportTyping.has_ty_trefl _ _ _ _ HA Hx) as Hrefl.
  assert (HS : T.wf_ty phi G (T.singleton (tr_ty A) (tr_tm x)))
    by exact (ElimEqTyping.wf_ty_singleton _ _ _ _ HG HA Hx).
  assert (HC : T.wf_ty phi (T.singleton (tr_ty A) (tr_tm x) :: G) (C.ty_subst sing_subst (tr_ty P)))
    by exact (Functionality.wf_ty_subst _ _ _ _ _ HP (sing_subst_ok _ _ _ _ HG HA Hx)
      (T.C_cons _ _ _ HG HS)).
  assert (Hc : T.has_ty phi G (tr_tm hr)
      (C.ty_subst1 (C.pair (tr_tm x) (KanEquations.trefl (tr_tm x)))
        (C.ty_subst sing_subst (tr_ty P))))
    by exact (T.T_conv _ _ _ _ _ Hhr (motive_pair _ _ _ _ _ _ _ HG HA Hx HP Hx Hrefl)).
  (* [trefl z] and [trefl x] at the scrutinee's type. *)
  assert (Hzx : T.tm_eq phi G (KanEquations.trefl (tr_tm z)) (KanEquations.trefl (tr_tm x))
      (C.TId (tr_ty A) (tr_tm y) (tr_tm x))).
  { apply T.E_sym; refine (T.E_conv _ _ _ _ _ _ Hrr _).
    apply T.TE_id; [apply T.TE_refl, HA | exact Hxy | apply T.E_refl, Hx]. }
  destruct (Presupposition.tm_eq_has_ty _ _ _ _ _ Hzx) as [Hrz _].
  pose proof (T.E_idJ _ _ _ _ _ _ _ _ _ _ _ _ (T.TE_refl _ _ _ HA) Hzx HS (T.TE_refl _ _ _ HC)
    (T.E_refl _ _ _ _ Hc)) as H1.
  pose proof (TransportTyping.idJ_trefl _ _ _ _ _ _ HA Hx HS HC Hc) as H2.
  apply T.E_trans with (C.idJ (tr_ty A) (C.ty_subst sing_subst (tr_ty P)) (tr_tm hr)
    (KanEquations.trefl (tr_tm x))).
  - refine (T.E_conv _ _ _ _ _ _ H1 _).
    apply T.TE_sym; apply motive_pair with (A := tr_ty A) (a1 := tr_tm x); assumption.
  - refine (T.E_conv _ _ _ _ _ _ H2 _).
    apply T.TE_trans with (C.ty_subst (C.scons (KanEquations.trefl (tr_tm x))
      (C.scons (tr_tm x) C.var)) (tr_ty P));
      [apply T.TE_sym; apply motive_pair with (A := tr_ty A) (a1 := tr_tm x); assumption |].
    apply motive_eq with (A := tr_ty A) (a1 := tr_tm x); assumption.
Qed.

(** * D5's judgments in C5 *)

Theorem tr_judgments phi :
  WfDeclInductionConcl (Pcon phi) (Pty phi) (Ptm phi) (PtyEq phi) (PtmEq phi).
Proof.
  exact (tr_decl phi (tr_refl_case phi) (tr_idelim_case phi) (tr_refl_cong_case phi)
    (tr_idelim_cong_case phi) (tr_idelim_refl_case phi)).
Qed.
