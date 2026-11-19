(** D5-Ind's eliminator along the reductions of its scrutinees to their
    normal forms, in the eliminator's logical relation, generic over the
    terms and over a Prop-valued reducibility relation at numbered
    levels in D5's form ([L], D5's LogRel), as Families/LogRelElimNe.v
    is: the step of the induction on the case's term relation from its
    clause on normal forms ([IndPropEq]) to the terms ([IndRedTmEq]).
    Two terms reducing to the eliminations at two normal forms related
    at the case's clause are related at the motive's instance at the
    left scrutinee, when those eliminations are related at the instance
    at the left normal form ([elim_red_rel]): the scrutinee is related
    at the case to its normal form, by the relation's symmetry and
    transitivity, so the two instances are related
    (Families/LogRelMotiveApp.v's [motive_app_red]), and the relation is
    closed under expansion. The reductions are premises, so the lemma
    names no rule of the eliminator. Part (i6d3c3a) of
    docs/plans/d5-families.md.

    Source: Written here, following LibLogRel's
    LogRelIntroIdElimProp.v (its step from [RedTmEq_IdElim_prop] to
    the reducible terms), whose header gives its source, for the
    case's term relation of Families/LogRelIndTm.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelIndTm LogRelIndRed LogRelMotiveApp LogRelDeclTy LogRelElimArgs.
Import UnscopedNotations.

Section ElimRed.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance, its laws, and its rules
    for application and the decoding of a universe [U um]. *)
Variable L : nat -> RedRel term.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RL : RedRelLaws RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].

Section Decl.

Variables (l um : nat) (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Local Notation np := (length (d_pars D)).
Local Notation RI := (teleRel L l (d_idx D) psL psR).
Local Notation RAk := (fun k => teleRel L l (args_at D k) psL psR).
Local Notation RDk := (fun k r Δ0 ρ0 xs xs' => optRel L l (dom_at D k r) psL psR Δ0 ρ0 xs xs').

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis hV : DeclValid L l Γ d D psL psR.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).
Hypothesis scIdx : tele_scoped np (d_idx D).
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t').
Hypothesis lenL : length psL = np.

Variables (PL PR : term) (bsL bsR : list term).

Hypothesis motRel : RedTmEq l Γ PL PR (motive_ty d D psL um) (motive_ty d D psL um).

(** The eliminations at [ρ], the indices [is] and the scrutinee [n],
    at the family's left and right data. *)
Local Notation ElimL ρ is n := (Elim d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) is n).
Local Notation ElimR ρ is n := (Elim d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) is n).
(** The family at [ρ] and the indices [is]. *)
Local Notation IndAt ρ is := (Ind d (map (ren1 ρ) psL) is).

(** The motive against itself at related indices and elements. *)
Local Notation motRedL := (motive_app_red d D scIdx RedTyEq l l um RedTmEq (@tm_app)
  (fun Γ Δ ρ t t' A wfΔ h => rr_tm_wk ρ wfΔ h) tm_el Γ psL RI PL PL lenL
  (fun Δ ρ is is' T a b _ _ hT h => teleRel_left L L_irr l Γ (d_idx D) psL psR Δ ρ is is' T a b hT h)
  (rr_tm_refl_l motRel)).
Local Notation caseRed := (case_red Σ L L_equiv L_irr l Γ d D psL psR hD hV ind_rel).

(** * Along the reductions to the normal forms *)

(** A scrutinee related at the case is related there to its normal
    form. *)
Lemma case_red_nf Δ (ρ : Δ ≤ Γ) is is' t u nfL nfR : [|- Δ] ->
  PreRel RI ρ is is' -> length is = length (d_idx D) ->
  [Δ |- t :⤳*: nfL : IndAt ρ is] -> [Δ |- u :⤳*: nfR : IndAt ρ is] ->
  [Δ |- nfL ≅ nfR : IndAt ρ is] -> IndPropEq d D psL RI RAk RDk Δ ρ is nfL nfR ->
  RedTmEq l Δ t nfL (IndAt ρ is) (IndAt ρ is) /\ RedTmEq l Δ nfL nfL (IndAt ρ is) (IndAt ρ is).
Proof.
  intros wfΔ hI hl rL rR e p.
  pose proof (proj2 (caseRed Δ ρ is is' t u wfΔ hI hl)
    (Build_IndRedTmEq d D psL RI RAk RDk Δ ρ is t u nfL nfR rL rR e p)) as hs.
  pose proof (proj2 (caseRed Δ ρ is is' nfL u wfΔ hI hl)
    (Build_IndRedTmEq d D psL RI RAk RDk Δ ρ is nfL u nfL nfR (redtmwf_refl (tmr_wf_r rL)) rR e p)) as hn.
  split; [exact (rr_tm_trans hs (rr_tm_sym hn)) | exact (rr_tm_refl_l hn)].
Qed.

(** Two terms reducing to the eliminations at two normal forms related
    at the case's clause, the eliminations related at the motive's
    instance at the left normal form, are related at the instance at
    the left scrutinee. *)
Theorem elim_red_rel Δ (ρ : Δ ≤ Γ) is is' t u nfL nfR tL tR : [|- Δ] ->
  PreRel RI ρ is is' -> length is = length (d_idx D) ->
  [Δ |- t :⤳*: nfL : IndAt ρ is] -> [Δ |- u :⤳*: nfR : IndAt ρ is] ->
  [Δ |- nfL ≅ nfR : IndAt ρ is] -> IndPropEq d D psL RI RAk RDk Δ ρ is nfL nfR ->
  RedTmEq l Δ (ElimL ρ is nfL) (ElimR ρ is' nfR) (motive_at PL⟨ρ⟩ is nfL) (motive_at PL⟨ρ⟩ is nfL) ->
  [Δ |- tL ⤳* ElimL ρ is nfL : motive_at PL⟨ρ⟩ is t] ->
  [Δ |- tR ⤳* ElimR ρ is' nfR : motive_at PL⟨ρ⟩ is t] ->
  RedTmEq l Δ tL tR (motive_at PL⟨ρ⟩ is t) (motive_at PL⟨ρ⟩ is t).
Proof.
  intros wfΔ hI hl rL rR e p hE redL redR.
  destruct (case_red_nf Δ ρ is is' t u nfL nfR wfΔ hI hl rL rR e p) as (htn & hnn).
  (* The instances at the scrutinee and at its normal form, related. *)
  pose proof (motRedL Δ ρ is is' t nfL wfΔ hI hl htn) as h1.
  pose proof (motRedL Δ ρ is is' nfL nfL wfΔ hI hl hnn) as h2.
  exact (rr_tm_redSubst (rr_tm_conv (rr_ty_trans h1 (rr_ty_sym h2)) hE) redL redR).
Qed.

End Decl.

End ElimRed.
