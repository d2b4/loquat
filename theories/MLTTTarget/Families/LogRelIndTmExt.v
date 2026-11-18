(** The term relation of an inductive family (Families/LogRelIndTm.v)
    at weakenings equal as renamings, toward its weakening, generic over
    the terms. The relation is indexed by a weakening of the family's
    context, and so are the relations its case takes; weakenings compose
    associatively only up to their renamings (LibLogRel's
    [wk_comp_assoc]), so the relation's monotonicity along a weakening
    meets it at a composite other than the one it holds at. Here: the
    case's relations hold at weakenings with equal renamings
    ([TeleExt]), as related lists then do ([PreRel_ext]); then so does
    the term relation ([IndRedTmEq_ext]), the family's former and the
    instances of its constructors' telescopes depending on a weakening
    only through its renaming. Part (i5b) of
    docs/plans/d5-families.md.

    Source: Written here, for the term relation of
    Families/LogRelIndTm.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws RawWeakening WellWeakening
  WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema LogRelTele LogRelInd LogRelIndTm.

(** * Relations at weakenings equal as renamings *)

Section Ext.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {RLaws : RenamingLaws term}.

(** [TeleExt R]: each relation of [R] holds at a weakening when it
    holds at one with the same renaming. *)
Definition TeleExt {Γ} (R : TeleRel Γ) : Prop :=
  forall Δ (ρ1 ρ2 : Δ ≤ Γ) ts us t u, ρ1 =1 ρ2 -> R Δ ρ1 ts us t u -> R Δ ρ2 ts us t u.

Lemma PreRel_ext {Γ Δ} (R : TeleRel Γ) (ρ1 ρ2 : Δ ≤ Γ) ts us :
  TeleExt R -> ρ1 =1 ρ2 -> PreRel R ρ1 ts us -> PreRel R ρ2 ts us.
Proof.
  intros hR e H; induction H as [|ts us t u _ IH r]; constructor; [exact IH|exact (hR _ _ _ _ _ _ _ e r)].
Qed.

Lemma map_ren_wk_ext {Γ Δ} (ρ1 ρ2 : Δ ≤ Γ) (ps : list term) :
  ρ1 =1 ρ2 -> map (ren1 ρ1) ps = map (ren1 ρ2) ps.
Proof. intros e; apply map_ext; intros t; now apply ren_ext. Qed.

(** Composing on the left keeps weakenings equal as renamings. *)
Lemma wk_comp_ext_l {Γ Δ Δ'} (ρ' : Δ' ≤ Δ) (ρ1 ρ2 : Δ ≤ Γ) :
  ρ1 =1 ρ2 -> ρ' ∘w ρ1 =1 ρ' ∘w ρ2.
Proof. intros e x; cbn; rewrite !wk_compose_compose; unfold funcomp; now rewrite e. Qed.

End Ext.

(** * The term relation *)

Section IndTmExt.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {Ind : HasInd term} {Con : HasCon term}
  {App : HasApp term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} `{!Typing term ta} `{!ConvNeuConv term ta}
  `{!ConvTerm term ta} `{!RedTerm term ta}
  {Γ : list term}.

Variables (d : nat) (D : decl term) (psL : list term)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

Lemma tyAt_ext {Δ} (ρ1 ρ2 : Δ ≤ Γ) is : ρ1 =1 ρ2 -> tyAt d psL ρ1 is = tyAt d psL ρ2 is.
Proof. intros e; unfold tyAt; now rewrite (map_ren_wk_ext ρ1 ρ2 psL e). Qed.

Lemma inst_at_ext {Δ} (ρ1 ρ2 : Δ ≤ Γ) xs : ρ1 =1 ρ2 -> inst_at ρ1 psL xs = inst_at ρ2 psL xs.
Proof. intros e; unfold inst_at; now rewrite (map_ren_wk_ext ρ1 ρ2 psL e). Qed.

Hypotheses (eI : TeleExt RI) (eA : forall k, TeleExt (RA k)) (eD : forall k r, TeleExt (RD k r)).

Theorem IndRedTmEq_ext Δ (ρ1 : Δ ≤ Γ) is t u :
  IndRedTmEq d D psL RI RA RD Δ ρ1 is t u ->
  forall ρ2 : Δ ≤ Γ, ρ1 =1 ρ2 -> IndRedTmEq d D psL RI RA RD Δ ρ2 is t u.
Proof.
  intros H; revert Δ ρ1 is t u H.
  apply (IndRedTmEq_mut_ind d D psL RI RA RD
    (fun Δ ρ1 is t u _ => forall ρ2 : Δ ≤ Γ, ρ1 =1 ρ2 -> IndRedTmEq d D psL RI RA RD Δ ρ2 is t u)
    (fun Δ ρ1 is t u _ => forall ρ2 : Δ ≤ Γ, ρ1 =1 ρ2 -> IndPropEq d D psL RI RA RD Δ ρ2 is t u)).
  - intros Δ ρ is t u nfL nfR redL redR eq prop IH ρ2 e.
    rewrite (tyAt_ext ρ _ is e) in redL, redR, eq.
    econstructor; [exact redL|exact redR|exact eq|exact (IH ρ2 e)].
  - intros Δ ρ is k c ps ps' xs xs' ys ys' hc pL pR aR aRW aL rL rR lL lR fR IHf iR IHi ρ2 e.
    rewrite (map_ren_wk_ext ρ ρ2 psL e) in pL, pR.
    rewrite (inst_at_ext ρ ρ2 xs e) in rL; rewrite (inst_at_ext ρ ρ2 xs' e) in rR.
    apply conReq with (c := c); try assumption.
    + exact (PreRel_ext _ _ _ _ _ (eA k) e aR).
    + intros Δ' ρ' h; exact (PreRel_ext _ _ _ _ _ (eA k) (wk_comp_ext_l ρ' _ _ e) (aRW Δ' ρ' h)).
    + exact (PreRel_ext _ _ _ _ _ eI e rL).
    + exact (PreRel_ext _ _ _ _ _ eI e rR).
    + intros r ix hr; rewrite <- (inst_at_ext ρ ρ2 xs e); exact (IHf r ix hr ρ2 e).
    + intros r T ix hr Δ' ρ' a a' h ha.
      pose proof (wk_comp_ext_l ρ' _ _ e) as e'.
      rewrite <- (inst_at_ext _ _ _ e').
      refine (IHi r T ix hr Δ' ρ' a a' h _ _ e').
      exact (eD k r _ _ _ _ _ _ _ (fun x => eq_sym (e' x)) ha).
  - intros Δ ρ is n n' tn tn' c ρ2 e.
    rewrite (tyAt_ext ρ _ is e) in tn, tn', c; apply neReq; assumption.
Qed.

(** * Examples *)

(** The relation at a composite of three weakenings holds at it
    reassociated. *)
Example IndRedTmEq_assoc {Δ Δ' Δ''} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) (ρ'' : Δ'' ≤ Δ') is t u :
  IndRedTmEq d D psL RI RA RD Δ'' ((ρ'' ∘w ρ') ∘w ρ) is t u ->
  IndRedTmEq d D psL RI RA RD Δ'' (ρ'' ∘w (ρ' ∘w ρ)) is t u.
Proof. intros H; exact (IndRedTmEq_ext _ _ _ _ _ H _ (wk_comp_assoc ρ ρ' ρ'')). Qed.

End IndTmExt.
