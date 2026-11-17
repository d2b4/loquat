(** The congruence rules of the schema of inductive families of D5-Ind
    under substitution, generic over the terms and the judgments: given
    a map of conversions from Γ to Δ along a substitution σ, as the
    substitution theorem's induction hypotheses give, each congruence's
    premises at Γ give its conclusion substituted by σ at Δ, by the
    laws of the computed types (SchemaLaws.v, SchemaSubst.v). These are
    the congruences' cases of the variant's substitution theorem, and
    of its weakening, a renaming being a substitution.

    Source: Written here, following Families/RulesSubst.v, the four
    rules' instances under substitution, for the congruences of
    Families/Congruence.v (docs/plans/d5-families.md, part (i3b)).

    System: MLTTTarget (row D5-Ind). Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws FormerLaws Lifts.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws
  SchemaSubst Rules RulesSubst Congruence.

Section Congruence_subst.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta}
  (Σ : fsig term) {FC : FamilyCongruence Σ}.

Variables (Γ Δ : list term) (σ : nat -> term).
Hypothesis Hconv : forall A t u,
  conv_term Γ A t u -> conv_term Δ (subst1 σ A) (subst1 σ t) (subst1 σ u).

Lemma pars_conv_subst D ps ps' :
  decl_scoped D -> tele_conv Γ nil ps ps' (d_pars D) ->
  tele_conv Δ nil (map (subst1 σ) ps) (map (subst1 σ) ps') (d_pars D).
Proof.
  intros (Hpars & _ & _) Hps.
  rewrite <- (closed_tele_subst 0 (d_pars D) σ Hpars).
  exact (tele_conv_subst Γ Δ σ nil ps ps' _ Hconv Hps).
Qed.

Lemma inst_tele_conv_subst ps xs xs' E :
  tele_scoped (length ps) E -> tele_conv Γ nil xs xs' (inst_tele ps E) ->
  tele_conv Δ nil (map (subst1 σ) xs) (map (subst1 σ) xs')
    (inst_tele (map (subst1 σ) ps) E).
Proof.
  intros HE Hxs. rewrite <- inst_tele_subst by exact HE.
  exact (tele_conv_subst Γ Δ σ nil xs xs' _ Hconv Hxs).
Qed.

Lemma pars_conv_length D ps ps' :
  tele_conv Γ nil ps ps' (d_pars D) -> length ps = length (d_pars D).
Proof. intros H. exact (proj1 (tele_conv_length _ _ _ _ _ H)). Qed.

(** The former's congruence under the substitution. *)
Lemma fam_ind_cong_subst d D ps ps' is is' :
  nth_error Σ d = Some D -> decl_scoped D ->
  tele_conv Γ nil ps ps' (d_pars D) ->
  tele_conv Γ nil is is' (inst_tele ps (d_idx D)) ->
  conv_type Δ (subst1 σ (Ind d ps is)) (subst1 σ (Ind d ps' is')).
Proof.
  intros HD Hsc Hps His. rewrite !Ind_subst.
  apply (fam_ind_cong Δ d D); [exact HD|now apply pars_conv_subst|].
  apply inst_tele_conv_subst; [|exact His].
  rewrite (pars_conv_length D ps ps' Hps). apply Hsc.
Qed.

(** A constructor's congruence under the substitution. *)
Lemma fam_con_cong_subst d D k c ps ps' xs xs' :
  nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c -> decl_scoped D ->
  tele_conv Γ nil ps ps' (d_pars D) ->
  tele_conv Γ nil xs xs' (inst_tele ps (arg_tele d D c)) ->
  conv_term Δ (subst1 σ (Ind d ps (con_ret c ps xs)))
    (subst1 σ (Con d k ps xs)) (subst1 σ (Con d k ps' xs')).
Proof.
  intros HD Hc Hsc Hps Hxs.
  pose proof (ctor_scoped_nth D k c Hsc Hc) as Hcs.
  pose proof (pars_conv_length D ps ps' Hps) as Hnp.
  assert (Hn : length (c_args c) <= length xs).
  { rewrite (proj1 (tele_conv_length _ _ _ _ _ Hxs)).
    unfold inst_tele, arg_tele. rewrite length_mapi, length_app, length_mapi. lia. }
  rewrite Ind_subst, !Con_subst, (con_ret_subst D c ps xs σ) by auto.
  apply (fam_con_cong Δ d D k c); [exact HD|exact Hc|now apply pars_conv_subst|].
  apply inst_tele_conv_subst; [|exact Hxs].
  rewrite Hnp. now apply arg_tele_scoped.
Qed.

Lemma branches_conv_subst d D ps P bs bs' :
  decl_scoped D -> length ps = length (d_pars D) ->
  length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
     conv_term Γ (branch_ty d D ps P k c) (nth k bs fam_dflt) (nth k bs' fam_dflt)) ->
  forall k c, nth_error (d_ctors D) k = Some c ->
  conv_term Δ (branch_ty d D (map (subst1 σ) ps) (subst1 σ P) k c)
    (nth k (map (subst1 σ) bs) fam_dflt) (nth k (map (subst1 σ) bs') fam_dflt).
Proof.
  intros Hsc Hps Hbs Hbs' Hb k c Hc.
  pose proof (ctor_scoped_nth D k c Hsc Hc) as Hcs.
  assert (Hk : k < length (d_ctors D)) by (apply nth_error_Some; congruence).
  rewrite <- !nth_subst, <- branch_ty_subst by (auto; lia).
  now apply Hconv, Hb.
Qed.

(** The eliminator's congruence under the substitution. *)
Lemma fam_elim_cong_subst d D l ps ps' P P' bs bs' is is' t t' :
  nth_error Σ d = Some D -> decl_scoped D -> tele_conv Γ nil ps ps' (d_pars D) ->
  conv_term Γ (motive_ty d D ps l) P P' ->
  length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
     conv_term Γ (branch_ty d D ps P k c) (nth k bs fam_dflt) (nth k bs' fam_dflt)) ->
  tele_conv Γ nil is is' (inst_tele ps (d_idx D)) ->
  conv_term Γ (Ind d ps is) t t' ->
  conv_term Δ (subst1 σ (motive_at P is t))
    (subst1 σ (Elim d ps P bs is t)) (subst1 σ (Elim d ps' P' bs' is' t')).
Proof.
  intros HD Hsc Hps HP Hbs Hbs' Hb His Ht.
  pose proof (pars_conv_length D ps ps' Hps) as Hn.
  rewrite motive_at_subst, !Elim_subst.
  apply (fam_elim_cong Δ d D l); [exact HD|now apply pars_conv_subst|..].
  - rewrite <- motive_ty_subst by (auto; apply Hsc). now apply Hconv.
  - now rewrite length_map.
  - now rewrite length_map.
  - now apply branches_conv_subst.
  - apply inst_tele_conv_subst; [|exact His]. rewrite Hn. apply Hsc.
  - rewrite <- Ind_subst. now apply Hconv.
Qed.

End Congruence_subst.
