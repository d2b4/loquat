(** The branch types of D5-Ind's eliminator at related parameters and
    motives, for the logical relation of D5-Ind, generic over the terms
    and over the relation, in D5's form (Families/LogRelApps.v):
    Prop-valued, at numbered levels, its rules for Π types,
    application, weakening and decoding hypotheses. The branch's
    codomain, the motive at the constructor's return indices and at the
    constructor applied to the telescope's arguments, is reducible at
    related full prefixes by LogRelMotiveApp.v's [motive_app_red], the
    return indices related by the family's case and the constructor
    applied to related arguments related at the family, a hypothesis
    ([branch_cod_red]); with LogRelBranchEnt.v's [branch_ent_red], for
    the entries, LogRelMotive.v's [tele_red] at the motive and the
    parameters gives the branch types at related parameters and
    motives reducibly convertible ([branch_ty_red]). Part (i6b3c2b) of
    docs/plans/d5-families.md.

    Source: Written here, for the branch types of Families/Schema.v,
    over BranchTele.v's [branch_ty_tele] and LogRelMotive.v's
    [tele_red].

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelMotive LogRelMotiveApp BranchTele BranchInst BranchScoped LogRelBranch LogRelBranchEnt.
Import UnscopedNotations.

Section BranchTy.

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
  `{ta : tag} `{!WfContext term ta}.

(** The relation at level [l], and its rules for weakening,
    application and the decoding of the motive's universe [U um]. *)
(** The hypotheses of LogRelBranchEnt.v. *)
Variables (RedTyEq : nat -> list term -> term -> term -> Prop)
  (RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop) (l um : nat).

Hypothesis tm_wk : forall {Γ Δ} (ρ : Δ ≤ Γ) {t t' A}, [|- Δ] ->
  RedTmEq l Γ t t' A A -> RedTmEq l Δ t⟨ρ⟩ t'⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t').

Variables (d : nat) (D : decl term) (c : ctor term).

Local Notation np := (length (d_pars D)).
Local Notation n := (length (c_args c)).
Local Notation mr := (length (c_recs c)).

Hypothesis hc : ctor_scoped np c.
Hypothesis scIdx : tele_scoped np (d_idx D).

Variables (Γ : list term) (psL psR : list term) (PL PR : term).

Hypothesis lenL : length psL = np.
Hypothesis lenR : length psR = np.

Local Notation BR := (branch_rel RedTmEq l d D c Γ psL PL).

Variable RI : TeleRel Γ.

Hypothesis idxTm : forall Δ (ρ : Δ ≤ Γ) is is' T a b, [|- Δ] -> PreRel RI ρ is is' ->
  nth_error (d_idx D) (length is) = Some T -> RI Δ ρ is is' a b ->
  RedTmEq l Δ a b T[inst_at ρ psL is] T[inst_at ρ psL is].

Hypothesis motRel : RedTmEq l Γ PL PR (motive_ty d D psL um) (motive_ty d D psL um).

Hypothesis recLen : forall r o ix, nth_error (c_recs c) r = Some (o, ix) -> length ix = length (d_idx D).

Variable RA : TeleRel Γ.

Hypothesis argRel : forall Δ (ρ : Δ ≤ Γ) xs xs' T a b, [|- Δ] -> PreRel RA ρ xs xs' ->
  nth_error (c_args c) (length xs) = Some T ->
  RedTmEq l Δ a b T[inst_at ρ psL xs] T[inst_at ρ psL xs] -> RA Δ ρ xs xs' a b.

Hypothesis argRed : forall Δ (ρ : Δ ≤ Γ) xs xs' T, [|- Δ] -> PreRel RA ρ xs xs' ->
  nth_error (c_args c) (length xs) = Some T ->
  RedTyEq l Δ T[inst_at ρ psL xs] T[inst_at ρ psR xs'].

Hypothesis finIdxRel : forall r ix Δ (ρ : Δ ≤ Γ) xs xs', nth_error (c_recs c) r = Some (None, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
  PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) ix) (map (subst1 (inst_at ρ psR xs')) ix).

Hypothesis indRed : forall Δ (ρ : Δ ≤ Γ) is is', [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) ->
  RedTyEq l Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is').

Variable RD : nat -> TeleRel Γ.

Hypothesis domRed : forall r A ix Δ (ρ : Δ ≤ Γ) xs xs', nth_error (c_recs c) r = Some (Some A, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
  RedTyEq l Δ A[inst_at ρ psL xs] A[inst_at ρ psR xs'].

Hypothesis domRel : forall r A ix Δ (ρ : Δ ≤ Γ) xs xs' a b, nth_error (c_recs c) r = Some (Some A, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
  RedTmEq l Δ a b A[inst_at ρ psL xs] A[inst_at ρ psL xs] -> RD r Δ ρ xs xs' a b.

Hypothesis infIdxRel : forall r A ix Δ (ρ : Δ ≤ Γ) xs xs' a a', nth_error (c_recs c) r = Some (Some A, ix) ->
  [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n -> RD r Δ ρ xs xs' a a' ->
  PreRel RI ρ (map (subst1 (inst_at ρ psL (xs ++ a :: nil))) ix)
    (map (subst1 (inst_at ρ psR (xs' ++ a' :: nil))) ix).

Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').

Local Notation argsn := (branch_rel_argsn RedTmEq l d D c hc Γ psL psR PL lenL lenR RA argRel).
Local Notation ent_red := (branch_ent_red RedTyEq RedTmEq l um (@tm_wk) (@tm_app) tm_el d D c hc scIdx
  Γ psL psR PL PR lenL lenR RI idxTm motRel recLen RA argRel argRed finIdxRel indRed RD domRed domRel
  infIdxRel (@ty_prod)).
Local Notation motive_red :=
  (motive_app_red d D scIdx RedTyEq l l um RedTmEq (@tm_app) (@tm_wk) tm_el Γ psL RI PL PR lenL idxTm motRel).

(** * The codomain *)

(** The constructor [k], its return indices of the right number, and
    related at the family's case; the constructor applied to related
    arguments related at the family, which the term relation of the
    family's case gives. *)
Variable k : nat.

Hypothesis retLen : length (c_ret c) = length (d_idx D).

Hypothesis retRel : forall Δ (ρ : Δ ≤ Γ) xs xs', [|- Δ] -> PreRel RA ρ xs xs' -> length xs = n ->
  PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) (c_ret c)) (map (subst1 (inst_at ρ psR xs')) (c_ret c)).

Hypothesis conRel : forall Δ (ρ : Δ ≤ Γ) xs xs', [|- Δ] -> PreRel BR ρ xs xs' -> length xs = n + mr ->
  RedTmEq l Δ (Con d k (map (ren1 ρ) psL) xs) (Con d k (map (ren1 ρ) psR) xs')
    (Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs))
    (Ind d (map (ren1 ρ) psL) (con_ret c (map (ren1 ρ) psL) xs)).

Lemma branch_cod_red Δ (ρ : Δ ≤ Γ) xs xs' : [|- Δ] -> PreRel BR ρ xs xs' ->
  length xs = length (branch_tele d D c) ->
  RedTyEq l Δ (branch_cod d D k c)[inst_at ρ (PL :: psL) xs] (branch_cod d D k c)[inst_at ρ (PR :: psR) xs'].
Proof.
  intros wfΔ h hl; pose proof (PreRel_length _ ρ xs xs' h) as e.
  rewrite length_branch_tele in hl; rewrite !inst_at_cons.
  rewrite (branch_inst_cod d D c k (map (ren1 ρ) psL) PL⟨ρ⟩ xs hc),
    (branch_inst_cod d D c k (map (ren1 ρ) psR) PR⟨ρ⟩ xs' hc) by (rewrite ?length_map, <- ?e; assumption).
  apply motive_red; [exact wfΔ| |unfold con_ret; rewrite length_map; exact retLen|].
  - exact (retRel Δ ρ _ _ wfΔ (argsn Δ ρ xs xs' wfΔ h ltac:(lia)) ltac:(rewrite length_firstn; lia)).
  - pose proof (conRel Δ ρ _ _ wfΔ (PreRel_firstn _ ρ xs xs' (n + mr) h)
      ltac:(rewrite length_firstn; lia)) as hc'.
    unfold con_ret in hc' |- *; rewrite firstn_firstn, Nat.min_l in hc' by lia; exact hc'.
Qed.

(** * The branch types *)

(** The branch types at related parameters and motives are reducibly
    convertible. *)
Theorem branch_ty_red : [|- Γ] -> RedTyEq l Γ (branch_ty d D psL PL k c) (branch_ty d D psR PR k c).
Proof.
  intros wfΓ; rewrite (branch_ty_tele d D psL PL k c lenL hc), (branch_ty_tele d D psR PR k c lenR hc).
  unfold inst_tele; rewrite <- !Pis_subst.
  refine (tele_red RedTyEq RedTmEq (@ty_prod) Γ l (PL :: psL) (PR :: psR) (branch_tele d D c)
    (branch_cod d D k c) BR _ _ _ _ _ _ _ wfΓ).
  - cbn [length]; congruence.
  - cbn [length]; rewrite lenL; exact (branch_tele_scoped d D c hc).
  - cbn [length]; rewrite lenL; exact (branch_cod_scoped d D k c hc).
  - exact ent_red.
  - intros Δ ρ is is' T a b _ _ hT hab T' hT'; rewrite hT in hT'; injection hT' as <-; exact hab.
  - exact (branch_rel_wk RedTmEq l (@tm_wk) d D c hc Γ psL PL lenL).
  - exact branch_cod_red.
Qed.

End BranchTy.
