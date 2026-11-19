(** Lists valid along a telescope, and the validity of the family's
    former, for D5-Ind, generic over the terms and over a Prop-valued
    reducibility relation at numbered levels in D5's form ([L], D5's
    LogRel), over LibLogRel's ValidityProp.v. Two lists are valid along
    a telescope at two lists of parameters ([VTele]) when, under the
    substitutions that a valid context relates, the substituted lists
    are related along the telescope's canonical relations
    (Families/LogRelIndRed.v's [teleRel]) at the substituted
    parameters. Such lists are built entry by entry, from the validity
    of the two entries at the left instance of their type and of the
    type's two instances ([VTele_snoc]), or all at once from each
    entry's ([VTele_all]). Valid parameters and valid
    indices make the family's formers valid types ([VTyEq_Ind]), given
    the formers' reducibility at related parameters
    (Families/LogRelIndRed.v's [IndRedAt]), which [sig_ind_red] gives.
    Part (i6d4a) of docs/plans/d5-families.md.

    Source: Written here, over LibLogRel's ValidityProp.v ([VCtx],
    [VTyEq], [VTmEq]) and the canonical relations of
    Families/LogRelIndRed.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import JudgmentNotations LogRelPreludeProp
  LogRelPropLaws RedTypeProperties ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws WellWeakening
  WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws Rules LogRelTele LogRelInd
  LogRelIndRed LogRelDeclTy MotiveInst.
Import UnscopedNotations.

Section ValidityTele.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}.

(** The reducibility relation, its irrelevance and the laws of
    LibLogRel's RedRelPER. *)
Variable L : nat -> RedRel term.

Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RP : RedRelPER RedTyEq RedTmEq}.

Local Notation VCtx := (VCtx RedTyEq RedTmEq).
Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

(** The identity renames a list to itself. *)
Lemma map_ren_wk_id {Δ : list term} (ts : list term) : map (ren1 (wk_id (Γ := Δ))) ts = ts.
Proof.
  rewrite <- (map_id ts) at 2; apply map_ext; intros t; apply wk_id_ren_on.
Qed.

(** A term under [n] variables is fixed by a substitution lifted over
    them, so substituting after instantiating it is instantiating it by
    the substituted terms. *)
Lemma subst_upn_scoped n (σ : nat -> term) T : scoped n T -> subst1 (upn_subst n σ) T = T.
Proof.
  intros h; rewrite (h _ ids (fun i hi => upn_subst_low n σ i hi)); apply subst_ids.
Qed.

Lemma inst_subst_scoped pre (σ : nat -> term) T : scoped (length pre) T ->
  subst1 σ (subst1 (inst pre) T) = subst1 (inst (map (subst1 σ) pre)) T.
Proof. intros h; rewrite inst_subst_comm, subst_upn_scoped by exact h; reflexivity. Qed.

Variable l : nat.

(** [VTele Γ Ts ps ps' ts us]: [ts] and [us] are valid along the
    telescope [Ts] at the parameters [ps] and [ps'] of [Γ]. *)
Definition VTele (Γ : list term) (Ts ps ps' ts us : list term) : Prop :=
  exists S, VCtx Γ S /\ forall Δ σ σ', S Δ σ σ' ->
    PreRel (teleRel L l (Γ := Δ) Ts (map (subst1 σ) ps) (map (subst1 σ') ps')) wk_id
      (map (subst1 σ) ts) (map (subst1 σ') us).

(** Empty lists are valid along any telescope in a valid context. *)
Lemma VTele_nil Γ Ts ps ps' : VCtxOk RedTyEq RedTmEq Γ -> VTele Γ Ts ps ps' nil nil.
Proof. intros [S hS]; exists S; split; [exact hS|]; intros; constructor. Qed.

(** Valid lists extended by two terms valid at the left instance of the
    next entry, whose two instances are valid convertible types. *)
Lemma VTele_snoc Γ Ts ps ps' ts us t u T : length ps' = length ps ->
  VTele Γ Ts ps ps' ts us -> nth_error Ts (length ts) = Some T ->
  scoped (length ps + length ts) T ->
  VTyEq l Γ (subst1 (inst (ps ++ ts)) T) (subst1 (inst (ps' ++ us)) T) ->
  VTmEq l Γ t u (subst1 (inst (ps ++ ts)) T) ->
  VTele Γ Ts ps ps' (ts ++ t :: nil) (us ++ u :: nil).
Proof.
  intros lenP (S & hS & hts) hT sc (S1 & hS1 & hTy) (S2 & hS2 & hTm).
  exists S; split; [exact hS|]; intros Δ σ σ' hσ.
  pose proof (hts Δ σ σ' hσ) as hp.
  pose proof (PreRel_length _ _ _ _ hp) as hl; rewrite !length_map in hl.
  rewrite !map_app; cbn [map]; constructor; [exact hp|].
  unfold teleRel, optRel, inst_at; rewrite length_map, hT, !map_ren_wk_id, <- !map_app.
  rewrite <- !inst_subst_scoped
    by (rewrite length_app; first [exact sc | rewrite lenP, <- hl; exact sc]).
  apply (tm_right L L_irr (l' := l)).
  - exact (hTy Δ σ σ' (proj1 (VCtx_irrel_prop _ _ hS hS1 Δ σ σ') hσ)).
  - exact (proj2 (hTm Δ σ σ' (proj1 (VCtx_irrel_prop _ _ hS hS2 Δ σ σ') hσ))).
Qed.

(** The first [S n] entries of a list are the first [n] and the
    [n]-th. *)
Lemma firstn_S_snoc (ts : list term) n dflt : n < length ts ->
  firstn (S n) ts = firstn n ts ++ nth n ts dflt :: nil.
Proof.
  revert n; induction ts as [|t ts IH]; intros [|n] h; cbn in *; try lia; [reflexivity|].
  f_equal; apply IH; lia.
Qed.

(** Lists whose entries are valid, each at its entry's left instance,
    the entry's two instances being valid convertible types, are valid
    along a telescope over the parameters. *)
Lemma VTele_all Γ Ts ps ps' ts us dflt : length ps' = length ps ->
  VCtxOk RedTyEq RedTmEq Γ -> tele_scoped (length ps) Ts ->
  length us = length ts -> length ts <= length Ts ->
  (forall j T, j < length ts -> nth_error Ts j = Some T ->
     VTyEq l Γ (subst1 (inst (ps ++ firstn j ts)) T) (subst1 (inst (ps' ++ firstn j us)) T) /\
     VTmEq l Γ (nth j ts dflt) (nth j us dflt) (subst1 (inst (ps ++ firstn j ts)) T)) ->
  VTele Γ Ts ps ps' ts us.
Proof.
  intros lenP hΓ sc lenU lenT h.
  enough (H : forall n, n <= length ts -> VTele Γ Ts ps ps' (firstn n ts) (firstn n us)).
  { rewrite <- (firstn_all ts), <- (firstn_all us), lenU; exact (H _ (le_n _)). }
  induction n as [|n IH]; intros hn; [exact (VTele_nil _ _ _ _ hΓ)|].
  destruct (nth_error Ts n) as [T|] eqn:hT; [|apply nth_error_None in hT; lia].
  rewrite (firstn_S_snoc ts n dflt), (firstn_S_snoc us n dflt) by lia.
  destruct (h n T ltac:(lia) hT) as [hTy hTm].
  apply (VTele_snoc Γ Ts ps ps' _ _ _ _ T lenP (IH ltac:(lia))).
  - rewrite length_firstn; replace (min n (length ts)) with n by lia; exact hT.
  - rewrite length_firstn; replace (min n (length ts)) with n by lia.
    rewrite Nat.add_comm; exact (tele_scoped_nth _ _ _ _ sc hT).
  - exact hTy.
  - exact hTm.
Qed.

(** * The family's former *)

(** Valid parameters and valid indices make the family's formers valid
    convertible types, given that its formers are reducibly convertible
    at related parameters. *)
Theorem VTyEq_Ind Γ d D ps ps' is is' :
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     IndRedAt L l Δ d D psL psR) ->
  VTele Γ (d_pars D) nil nil ps ps' -> VTele Γ (d_idx D) ps ps' is is' ->
  length is = length (d_idx D) ->
  VTyEq l Γ (Ind d ps is) (Ind d ps' is').
Proof.
  intros hInd (S1 & hS1 & hp) (S2 & hS2 & hi) hl.
  exists S1; split; [exact hS1|]; intros Δ σ σ' hσ.
  destruct (VCtx_wf_prop _ _ hS1 hσ) as [wfΔ].
  rewrite !Ind_subst.
  pose proof (hInd Δ _ _ wfΔ (hp Δ σ σ' hσ) Δ wk_id (map (subst1 σ) is) (map (subst1 σ') is')
    wfΔ (hi Δ σ σ' (proj1 (VCtx_irrel_prop _ _ hS1 hS2 Δ σ σ') hσ))) as h.
  rewrite !map_ren_wk_id in h; apply h; rewrite length_map; exact hl.
Qed.

End ValidityTele.
