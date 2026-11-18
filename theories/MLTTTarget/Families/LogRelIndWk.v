(** Weakening of the family's case of the logical relation of D5-Ind,
    generic over the terms, its first part: the data [IndRedTy] at a
    weakening, its parameters and indices renamed, both formers renamed
    by the schema's substitution law ([Ind_ren]); the relations the case
    takes, weakened by composing their weakenings ([TeleWk]); and the
    case's premises at the weakened data and relations, from the
    premises themselves at the composed weakenings, the parameters'
    instances renamed by the composed weakening ([map_wk_comp]), and from
    the index relation's weakening at related prefixes, which only the
    family's own indices need, being terms of the family's context. The
    term relation at a weakening is the next part.

    Source: Written here, following LibLogRel's IdRedTy_wk
    (LibLogRel/LogRelWeakeningCasesProp.v), adapted from LogRel-Coq at
    commit 9ca549d (its wkId), for the family's case of
    Families/LogRelInd.v (docs/plans/d5-families.md, part (i5b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import JudgmentNotations
  TypingBaseProperties ConvTypeBaseProperties RedTypeProperties LogRelPreludeProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws WellWeakening
  WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws LogRelTele LogRelInd.

(** * Renaming of a family's former *)

Section Ren.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.

Lemma Ind_ren d ps is (ξ : nat -> nat) :
  ren1 ξ (Ind d ps is) = Ind d (map (ren1 ξ) ps) (map (ren1 ξ) is).
Proof.
  rewrite ren_as_subst, Ind_subst; f_equal; apply map_ext; intros t; now rewrite ren_as_subst.
Qed.

End Ren.

(** * Related lists along a renaming *)

Section TeleWk.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {RLaws : RenamingLaws term}.

(** [TeleWk ρ R]: the relations [R] of [Γ], taken in a context that
    weakens [Δ] at the weakening composed with [ρ]. *)
Definition TeleWk {Γ Δ : list term} (ρ : Δ ≤ Γ) (R : TeleRel Γ) : TeleRel Δ :=
  fun Δ' σ => R Δ' (σ ∘w ρ).

Lemma PreRel_TeleWk {Γ Δ Δ'} (ρ : Δ ≤ Γ) (R : TeleRel Γ) (σ : Δ' ≤ Δ) ts us :
  PreRel (TeleWk ρ R) σ ts us <-> PreRel R (σ ∘w ρ) ts us.
Proof.
  split; induction 1 as [|ts us t u _ IH r]; constructor; assumption.
Qed.

(** Related lists stay related, mapped, where their relations do at
    related prefixes. *)
Lemma PreRel_map {Γ Γ' Δ Δ'} (R : TeleRel Γ) (R' : TeleRel Γ') (σ : Δ ≤ Γ) (σ' : Δ' ≤ Γ')
  (f : term -> term) :
  (forall ts us t u, PreRel R σ ts us -> R Δ σ ts us t u ->
     R' Δ' σ' (map f ts) (map f us) (f t) (f u)) ->
  forall ts us, PreRel R σ ts us -> PreRel R' σ' (map f ts) (map f us).
Proof.
  intros h ts us H; induction H as [|ts us t u H IH r]; [constructor|].
  rewrite !map_app; cbn; constructor; [exact IH|exact (h _ _ _ _ H r)].
Qed.

(** The parameters renamed by [ρ], then by [σ], are renamed by the
    composed weakening. *)
Lemma map_wk_comp {Γ Δ Δ'} (ρ : Δ ≤ Γ) (σ : Δ' ≤ Δ) ps :
  map (ren1 σ) (map (ren1 ρ) ps) = map (ren1 (σ ∘w ρ)) ps.
Proof. rewrite map_map; apply map_ext; intros t; apply wk_comp_ren_on. Qed.

End TeleWk.

(** * The data and the premises at a weakening *)

Section IndWk.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!WfTypeBaseProperties (term := term) (ta := ta)}
  `{!ConvTypeBaseProperties (term := term) (ta := ta)}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

Variables (Γ Δ : list term) (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]).

Lemma Ind_wk d ps is :
  (Ind d ps is)⟨ρ⟩ = Ind d (map (ren1 ρ) ps) (map (ren1 ρ) is).
Proof. exact (Ind_ren d ps is _). Qed.

(** The data, its parameters and indices renamed. *)
Definition IndRedTy_wk {A B} (IA : IndRedTy Σ Γ A B) : IndRedTy Σ Δ A⟨ρ⟩ B⟨ρ⟩.
Proof.
  refine {| IndRedTy_dec := IndRedTy_dec IA ; IndRedTy_decl := IndRedTy_decl IA ;
    IndRedTy_lookup := IndRedTy_lookup _ _ _ _ IA ;
    IndRedTy_parsL := map (ren1 ρ) (IndRedTy_parsL IA) ;
    IndRedTy_parsR := map (ren1 ρ) (IndRedTy_parsR IA) ;
    IndRedTy_idxL := map (ren1 ρ) (IndRedTy_idxL IA) ;
    IndRedTy_idxR := map (ren1 ρ) (IndRedTy_idxR IA) |}.
  - destruct (IndRedTy_redL _ _ _ _ IA) as [hw hr]; rewrite <- Ind_wk.
    constructor; [exact (wft_wk ρ wfΔ hw)|exact (redty_wk ρ wfΔ hr)].
  - destruct (IndRedTy_redR _ _ _ _ IA) as [hw hr]; rewrite <- Ind_wk.
    constructor; [exact (wft_wk ρ wfΔ hw)|exact (redty_wk ρ wfΔ hr)].
  - rewrite <- !Ind_wk; exact (convty_wk ρ wfΔ (IndRedTy_eq _ _ _ _ IA)).
Defined. (* data: the case's witness; its projections reduce *)

Variables (A B : term) (IA : IndRedTy Σ Γ A B)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ)
  (L : RedRel term).

(** The case's premises at the weakened data and relations, given the
    index relation's weakening at related prefixes. *)
Lemma IndRedAdequate_wk :
  IndRedAdequate IA RI RA RD L ->
  (forall ts us t u, PreRel RI wk_id ts us -> RI Γ wk_id ts us t u ->
     RI Δ (wk_id ∘w ρ) (map (ren1 ρ) ts) (map (ren1 ρ) us) t⟨ρ⟩ u⟨ρ⟩) ->
  IndRedAdequate (IndRedTy_wk IA) (TeleWk ρ RI) (fun k => TeleWk ρ (RA k))
    (fun k r => TeleWk ρ (RD k r)) L.
Proof.
  intros hAd hI; split; cbn.
  - intros Δ' σ is is' T hΔ hp hT.
    rewrite !map_wk_comp.
    exact (idxRed _ _ _ _ _ _ _ _ _ hAd Δ' (σ ∘w ρ) is is' T hΔ (proj1 (PreRel_TeleWk _ _ _ _ _) hp) hT).
  - intros k c Δ' σ xs xs' T hc hΔ hp hT.
    rewrite !map_wk_comp.
    exact (argRed _ _ _ _ _ _ _ _ _ hAd k c Δ' (σ ∘w ρ) xs xs' T hc hΔ
      (proj1 (PreRel_TeleWk _ _ _ _ _) hp) hT).
  - intros k c r T ix Δ' σ xs xs' hc hr hΔ hp hl.
    rewrite !map_wk_comp.
    exact (domRed _ _ _ _ _ _ _ _ _ hAd k c r T ix Δ' (σ ∘w ρ) xs xs' hc hr hΔ
      (proj1 (PreRel_TeleWk _ _ _ _ _) hp) hl).
  - apply (proj2 (PreRel_TeleWk _ _ _ _ _)).
    exact (PreRel_map RI RI wk_id (wk_id ∘w ρ) (ren1 ρ) hI _ _ (idxRel _ _ _ _ _ _ _ _ _ hAd)).
  - intros k c Δ' σ xs xs' hc hΔ hp hl.
    rewrite !map_wk_comp; apply (proj2 (PreRel_TeleWk _ _ _ _ _)).
    exact (retRel _ _ _ _ _ _ _ _ _ hAd k c Δ' (σ ∘w ρ) xs xs' hc hΔ
      (proj1 (PreRel_TeleWk _ _ _ _ _) hp) hl).
  - intros k c r ix Δ' σ xs xs' hc hr hΔ hp hl.
    rewrite !map_wk_comp; apply (proj2 (PreRel_TeleWk _ _ _ _ _)).
    exact (finIdxRel _ _ _ _ _ _ _ _ _ hAd k c r ix Δ' (σ ∘w ρ) xs xs' hc hr hΔ
      (proj1 (PreRel_TeleWk _ _ _ _ _) hp) hl).
  - intros k c r T ix Δ' σ xs xs' a a' hc hr hΔ hp hl ha.
    rewrite !map_wk_comp; apply (proj2 (PreRel_TeleWk _ _ _ _ _)).
    exact (infIdxRel _ _ _ _ _ _ _ _ _ hAd k c r T ix Δ' (σ ∘w ρ) xs xs' a a' hc hr hΔ
      (proj1 (PreRel_TeleWk _ _ _ _ _) hp) hl ha).
Qed.

End IndWk.

(** * Examples *)

(** The empty prefixes are related along any weakened telescope. *)
Example PreRel_TeleWk_nil {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {RLaws : RenamingLaws term} {Γ Δ Δ' : list term} (ρ : Δ ≤ Γ) (σ : Δ' ≤ Δ) (R : TeleRel Γ) :
  PreRel (TeleWk ρ R) σ nil nil.
Proof. apply (proj2 (PreRel_TeleWk ρ R σ nil nil)); constructor. Qed.
