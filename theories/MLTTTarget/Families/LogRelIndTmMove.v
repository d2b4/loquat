(** The term relation of an inductive family (Families/LogRelIndTm.v)
    moved to the weakened data of Families/LogRelIndWk.v, generic over
    the terms: related terms at a weakening equal as a renaming to
    [σ ∘w ρ] are related at [σ] for the family's parameters renamed by
    [ρ] and its relations taken along [ρ] ([TeleWk]). The family's
    former, the instances of the declaration's telescopes and the
    related lists agree at the two ([tyAt_move], [inst_at_move]); the
    case's relations hold at weakenings equal as renamings ([TeleExt]).
    Conversely, terms related at the weakened data are related at the
    data itself ([IndRedTmEq_unmove]). With the relation's
    monotonicity along a weakening (Families/LogRelIndTmMon.v), the
    family's case's term relation weakens to the weakened data
    ([IndRedTmEqTop_wk]). Part (i5b) of docs/plans/d5-families.md, and
    the converse, of part (i6d2b2).

    Source: Written here, following LibLogRel's weakening of the term
    relations of its cases (LibLogRel/LogRelWeakeningCasesProp.v),
    adapted from LogRel-Coq at commit 9ca549d, for the term relation of
    Families/LogRelIndTm.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations
  TypingBaseProperties ConvTypeBaseProperties RedTypeProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws LogRelTele LogRelInd
  LogRelIndTm LogRelIndWk LogRelIndTmExt LogRelIndTmMon.

Section IndTmMove.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {Ind : HasInd term} {Con : HasCon term}
  {App : HasApp term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} `{!Typing term ta} `{!ConvNeuConv term ta}
  `{!ConvTerm term ta} `{!RedTerm term ta}
  {Γ Δ : list term} (ρ : Δ ≤ Γ).

Variables (d : nat) (D : decl term) (psL : list term)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

(** The parameters at a weakening equal as a renaming to [σ ∘w ρ] are
    those renamed by [ρ] at [σ]. *)
Lemma map_ren_move {Δ'} (σρ : Δ' ≤ Γ) (σ : Δ' ≤ Δ) :
  σρ =1 σ ∘w ρ -> map (ren1 σρ) psL = map (ren1 σ) (map (ren1 ρ) psL).
Proof. intros e; rewrite map_wk_comp; exact (map_ren_wk_ext _ _ psL e). Qed.

Lemma tyAt_move {Δ'} (σρ : Δ' ≤ Γ) (σ : Δ' ≤ Δ) is :
  σρ =1 σ ∘w ρ -> tyAt d psL σρ is = tyAt d (map (ren1 ρ) psL) σ is.
Proof. intros e; unfold tyAt; now rewrite (map_ren_move σρ σ e). Qed.

Lemma inst_at_move {Δ'} (σρ : Δ' ≤ Γ) (σ : Δ' ≤ Δ) xs :
  σρ =1 σ ∘w ρ -> inst_at σρ psL xs = inst_at σ (map (ren1 ρ) psL) xs.
Proof. intros e; unfold inst_at; now rewrite (map_ren_move σρ σ e). Qed.

(** Composing on the left keeps the equality. *)
Lemma wk_comp_move {Δ' Δ''} (σρ : Δ' ≤ Γ) (σ : Δ' ≤ Δ) (ρ' : Δ'' ≤ Δ') :
  σρ =1 σ ∘w ρ -> ρ' ∘w σρ =1 (ρ' ∘w σ) ∘w ρ.
Proof.
  intros e x; rewrite (wk_comp_ext_l ρ' _ _ e x); symmetry; exact (wk_comp_assoc ρ σ ρ' x).
Qed.

Hypotheses (eI : TeleExt RI) (eA : forall k, TeleExt (RA k)) (eD : forall k r, TeleExt (RD k r)).

Local Notation IndRedTmEqW :=
  (IndRedTmEq d D (map (ren1 ρ) psL) (TeleWk ρ RI) (fun k => TeleWk ρ (RA k))
    (fun k r => TeleWk ρ (RD k r))).
Local Notation IndPropEqW :=
  (IndPropEq d D (map (ren1 ρ) psL) (TeleWk ρ RI) (fun k => TeleWk ρ (RA k))
    (fun k r => TeleWk ρ (RD k r))).

Lemma PreRel_move {Δ'} (R : TeleRel Γ) (σρ : Δ' ≤ Γ) (σ : Δ' ≤ Δ) ts us :
  TeleExt R -> σρ =1 σ ∘w ρ -> PreRel R σρ ts us -> PreRel (TeleWk ρ R) σ ts us.
Proof. intros hR e h; apply PreRel_TeleWk; exact (PreRel_ext R _ _ ts us hR e h). Qed.

(** Related terms are related at the weakened data. *)
Theorem IndRedTmEq_move Δ' (σρ : Δ' ≤ Γ) is t u :
  IndRedTmEq d D psL RI RA RD Δ' σρ is t u ->
  forall σ : Δ' ≤ Δ, σρ =1 σ ∘w ρ ->
  IndRedTmEqW Δ' σ is t u.
Proof.
  intros H; revert Δ' σρ is t u H.
  apply (IndRedTmEq_mut_ind d D psL RI RA RD
    (fun Δ' σρ is t u _ => forall σ : Δ' ≤ Δ, σρ =1 σ ∘w ρ ->
      IndRedTmEqW Δ' σ is t u)
    (fun Δ' σρ is t u _ => forall σ : Δ' ≤ Δ, σρ =1 σ ∘w ρ ->
      IndPropEqW Δ' σ is t u)).
  - intros Δ' σρ is t u nfL nfR redL redR eq prop IH σ e.
    rewrite (tyAt_move σρ σ is e) in redL, redR, eq.
    econstructor; [exact redL|exact redR|exact eq|exact (IH σ e)].
  - intros Δ' σρ is k c ps ps' xs xs' ys ys' hc pL pR aR aRW aL rL rR lL lR fR IHf iR IHi σ e.
    eapply conReq with (c := c); [exact hc|..].
    + rewrite <- (map_ren_move σρ σ e); exact pL.
    + rewrite <- (map_ren_move σρ σ e); exact pR.
    + exact (PreRel_move (RA k) σρ σ xs xs' (eA k) e aR).
    + intros Δ'' ρ' wf.
      exact (PreRel_move (RA k) _ _ _ _ (eA k) (wk_comp_move σρ σ ρ' e) (aRW Δ'' ρ' wf)).
    + exact aL.
    + rewrite <- (inst_at_move σρ σ xs e); exact (PreRel_move RI σρ σ _ _ eI e rL).
    + rewrite <- (inst_at_move σρ σ xs' e); exact (PreRel_move RI σρ σ _ _ eI e rR).
    + exact lL.
    + exact lR.
    + intros r ix hr; rewrite <- (inst_at_move σρ σ xs e); exact (IHf r ix hr σ e).
    + intros r T ix hr Δ'' ρ' a a' wf ha.
      pose proof (wk_comp_move σρ σ ρ' e) as e'.
      rewrite <- (inst_at_move _ _ _ e').
      refine (IHi r T ix hr Δ'' ρ' a a' wf _ _ e').
      exact (eD k r _ _ _ _ _ _ _ (fun x => eq_sym (e' x)) ha).
  - intros Δ' σρ is n n' tn tn' c σ e.
    rewrite (tyAt_move σρ σ is e) in tn, tn', c; apply neReq; assumption.
Qed.

Lemma PreRel_unmove {Δ'} (R : TeleRel Γ) (σρ : Δ' ≤ Γ) (σ : Δ' ≤ Δ) ts us :
  TeleExt R -> σρ =1 σ ∘w ρ -> PreRel (TeleWk ρ R) σ ts us -> PreRel R σρ ts us.
Proof.
  intros hR e h; apply (PreRel_ext R (σ ∘w ρ) σρ ts us hR (fun x => eq_sym (e x))).
  exact (proj1 (PreRel_TeleWk ρ R σ ts us) h).
Qed.

(** Conversely, terms related at the weakened data are related at the
    data itself. *)
Theorem IndRedTmEq_unmove Δ' (σ : Δ' ≤ Δ) is t u :
  IndRedTmEqW Δ' σ is t u ->
  forall σρ : Δ' ≤ Γ, σρ =1 σ ∘w ρ ->
  IndRedTmEq d D psL RI RA RD Δ' σρ is t u.
Proof.
  intros H; revert Δ' σ is t u H.
  apply (IndRedTmEq_mut_ind d D (map (ren1 ρ) psL) (TeleWk ρ RI) (fun k => TeleWk ρ (RA k))
    (fun k r => TeleWk ρ (RD k r))
    (fun Δ' σ is t u _ => forall σρ : Δ' ≤ Γ, σρ =1 σ ∘w ρ ->
      IndRedTmEq d D psL RI RA RD Δ' σρ is t u)
    (fun Δ' σ is t u _ => forall σρ : Δ' ≤ Γ, σρ =1 σ ∘w ρ ->
      IndPropEq d D psL RI RA RD Δ' σρ is t u)).
  - intros Δ' σ is t u nfL nfR redL redR eq prop IH σρ e.
    rewrite <- (tyAt_move σρ σ is e) in redL, redR, eq.
    econstructor; [exact redL|exact redR|exact eq|exact (IH σρ e)].
  - intros Δ' σ is k c ps ps' xs xs' ys ys' hc pL pR aR aRW aL rL rR lL lR fR IHf iR IHi σρ e.
    eapply conReq with (c := c); [exact hc|..].
    + rewrite (map_ren_move σρ σ e); exact pL.
    + rewrite (map_ren_move σρ σ e); exact pR.
    + exact (PreRel_unmove (RA k) σρ σ xs xs' (eA k) e aR).
    + intros Δ'' ρ' wf.
      exact (PreRel_unmove (RA k) _ _ _ _ (eA k) (wk_comp_move σρ σ ρ' e) (aRW Δ'' ρ' wf)).
    + exact aL.
    + rewrite (inst_at_move σρ σ xs e); exact (PreRel_unmove RI σρ σ _ _ eI e rL).
    + rewrite (inst_at_move σρ σ xs' e); exact (PreRel_unmove RI σρ σ _ _ eI e rR).
    + exact lL.
    + exact lR.
    + intros r ix hr; rewrite (inst_at_move σρ σ xs e); exact (IHf r ix hr σρ e).
    + intros r T ix hr Δ'' ρ' a a' wf ha.
      pose proof (wk_comp_move σρ σ ρ' e) as e'.
      rewrite (inst_at_move _ _ _ e').
      refine (IHi r T ix hr Δ'' ρ' a a' wf _ _ e').
      exact (eD k r _ _ _ _ _ _ _ e' ha).
  - intros Δ' σ is n n' tn tn' c σρ e.
    rewrite <- (tyAt_move σρ σ is e) in tn, tn', c; apply neReq; assumption.
Qed.

(** Related at [ρ] itself, they are related at the identity of the
    weakened data. *)
Example IndRedTmEq_move_id is t u :
  IndRedTmEq d D psL RI RA RD Δ ρ is t u -> IndRedTmEqW Δ wk_id is t u.
Proof. intros H; exact (IndRedTmEq_move Δ ρ is t u H wk_id (fun x => eq_sym (wk_comp_lunit ρ x))). Qed.

End IndTmMove.

(** * The family's case's term relation at a weakening *)

Section IndTmWk.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  {whne : term -> Type}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term} `{App : HasApp term}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} `{!Typing term ta} `{!ConvNeuConv term ta}
  `{!ConvTerm term ta} `{!RedTerm term ta}
  `{!WfTypeBaseProperties (term := term) (ta := ta)}
  `{!ConvTypeBaseProperties (term := term) (ta := ta)}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  `{!TypingBaseProperties (term := term) (ta := ta)}
  `{!ConvTermBaseProperties (term := term) (ta := ta)}
  `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term) {Γ Δ : list term} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ])
  {A B : term} (IA : IndRedTy Σ Γ A B)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

Hypotheses (eI : TeleExt RI) (eA : forall k, TeleExt (RA k)) (eD : forall k r, TeleExt (RD k r))
  (mI : forall Δ (ρ : Δ ≤ Γ) Δ' (ρ' : Δ' ≤ Δ) ts us t u, [|- Δ'] ->
    PreRel RI ρ ts us -> RI Δ ρ ts us t u ->
    RI Δ' (ρ' ∘w ρ) (map (ren1 ρ') ts) (map (ren1 ρ') us) t⟨ρ'⟩ u⟨ρ'⟩)
  (sD : decl_scoped (IndRedTy_decl IA))
  (lP : length (IndRedTy_parsL IA) = length (d_pars (IndRedTy_decl IA))).

(** Terms related at the family's case are related, renamed, at its
    weakened data and relations. *)
Theorem IndRedTmEqTop_wk t u :
  IndRedTmEqTop IA RI RA RD t u ->
  IndRedTmEqTop (IndRedTy_wk Σ Γ Δ ρ wfΔ IA) (TeleWk ρ RI) (fun k => TeleWk ρ (RA k))
    (fun k r => TeleWk ρ (RD k r)) t⟨ρ⟩ u⟨ρ⟩.
Proof.
  unfold IndRedTmEqTop; cbn; intros H.
  pose proof (IndRedTmEq_mon _ _ _ RI RA RD eI eA eD mI sD lP _ _ _ _ _ H Δ ρ wfΔ) as h.
  refine (IndRedTmEq_move ρ _ _ _ RI RA RD eI eA eD _ _ _ _ _ h wk_id _).
  intros x; now rewrite wk_comp_runit, wk_comp_lunit.
Qed.

End IndTmWk.
