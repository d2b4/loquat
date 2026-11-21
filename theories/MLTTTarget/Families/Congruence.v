(** The congruence rules of the schema of inductive families of D5-Ind,
    generic over the terms and the judgments: the conversion of two
    lists of terms against a telescope, each entry instantiated by the
    left-hand terms before it, and a class of the congruences of a
    family's former, its constructors and its eliminator in conversion
    over a signature, which the variant's judgments are to instantiate.
    A telescope's step is carried along a substitution, from its head's
    and its tail's conversions substituted, and a telescope's conversion
    follows from its typing where conversion is reflexive.

    Source: Written here, following the congruence rules of D5's
    declarative judgments (MLTTTarget/DeclarativeTyping.v, its
    TermNatElimCong in particular: premises in conversion only, the
    conclusion typed at the left-hand side), over the schema's four
    rules of Families/Rules.v (docs/plans/d5-families.md, part (i3b)).

    System: MLTTTarget (row D5-Ind). Layer: specification.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
From Loquat.MLTTTarget.Families Require Import Schema Scoping Rules.

Section Schema_congruence.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  `{Sort : HasSort term} `{El : HasEl term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta}.

(** [tele_conv Γ pre ts us D]: the terms [ts] and [us] in [Γ] are
    convertible pairwise at the types of the telescope [D], each entry
    instantiated by [pre] then the earlier ones of [ts]. *)
Fixpoint tele_conv (Γ : list term) (pre ts us D : list term) : Type :=
  match ts, us, D with
  | nil, nil, nil => unit
  | t :: ts, u :: us, A :: D =>
      prod (conv_term Γ (subst1 (inst pre) A) t u) (tele_conv Γ (pre ++ t :: nil) ts us D)
  | _, _, _ => Empty_set
  end.

(** The congruences of the schema over a signature [Σ]: a family's
    former, its constructors and its eliminator, each premise in
    conversion and each type taken at the left-hand side. *)
Class FamilyCongruence (Σ : fsig term) := {
  fam_ind_cong Γ d D ps ps' is is' :
    nth_error Σ d = Some D -> wf_context Γ ->
    tele_conv Γ nil ps ps' (d_pars D) ->
    tele_conv Γ nil is is' (inst_tele ps (d_idx D)) ->
    conv_type Γ (Ind d ps is) (Ind d ps' is') ;
  fam_con_cong Γ d D k c ps ps' xs xs' :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c -> wf_context Γ ->
    tele_conv Γ nil ps ps' (d_pars D) ->
    tele_conv Γ nil xs xs' (inst_tele ps (arg_tele d D c)) ->
    conv_term Γ (Ind d ps (con_ret c ps xs)) (Con d k ps xs) (Con d k ps' xs') ;
  fam_elim_cong Γ d D l ps ps' P P' bs bs' is is' t t' :
    nth_error Σ d = Some D -> tele_conv Γ nil ps ps' (d_pars D) ->
    conv_term Γ (motive_ty d D ps l) P P' ->
    length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c ->
       conv_term Γ (branch_ty d D ps P k c) (nth k bs fam_dflt) (nth k bs' fam_dflt)) ->
    tele_conv Γ nil is is' (inst_tele ps (d_idx D)) ->
    conv_term Γ (Ind d ps is) t t' ->
    conv_term Γ (motive_at P is t) (Elim d ps P bs is t) (Elim d ps' P' bs' is' t') }.

(** A telescope of one entry: its two terms convertible at its type. *)
Example tele_conv_one Γ t u A :
  tele_conv Γ nil (t :: nil) (u :: nil) (A :: nil) =
  prod (conv_term Γ (subst1 (inst nil) A) t u) unit.
Proof. reflexivity. Qed.

Context {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

Lemma tele_conv_length Γ pre ts us D :
  tele_conv Γ pre ts us D -> length ts = length D /\ length us = length D.
Proof.
  revert pre us D; induction ts as [|t ts IH]; intros pre [|u us] [|A D] H;
    cbn in *; try contradiction; [split; reflexivity|].
  destruct H as [_ H]. destruct (IH _ _ _ H) as [H1 H2]. split; f_equal; assumption.
Qed.

(** A telescope's step under a substitution: its head's conversion
    and its tail's, each substituted, give the telescope's. *)
Lemma tele_conv_cons_subst Δ (σ : nat -> term) pre t u ts us A D :
  conv_term Δ (subst1 σ (subst1 (inst pre) A)) (subst1 σ t) (subst1 σ u) ->
  tele_conv Δ (map (subst1 σ) (pre ++ t :: nil)) (map (subst1 σ) ts) (map (subst1 σ) us)
    (mapi (fun j A => subst1 (upn_subst j σ) A) (length (pre ++ t :: nil)) D) ->
  tele_conv Δ (map (subst1 σ) pre) (map (subst1 σ) (t :: ts)) (map (subst1 σ) (u :: us))
    (mapi (fun j A => subst1 (upn_subst j σ) A) (length pre) (A :: D)).
Proof.
  intros Ht H. cbn. split.
  - rewrite <- inst_subst_comm. exact Ht.
  - rewrite map_app, length_app in H. cbn in H.
    now rewrite Nat.add_1_r in H.
Qed.

(** A typed telescope is convertible to itself, where conversion is
    reflexive. *)
Lemma tele_ty_conv_refl Γ pre ts D :
  (forall A t, typing Γ A t -> conv_term Γ A t t) ->
  tele_ty Γ pre ts D -> tele_conv Γ pre ts ts D.
Proof.
  intros Hrefl. revert pre D; induction ts as [|t ts IH]; intros pre [|A D] H;
    cbn in *; try contradiction; [exact tt|].
  destruct H as [Ht H]. split; [now apply Hrefl | now apply IH].
Qed.

End Schema_congruence.
