(** The meaning of an inductive family at related parameters, for the
    logical relation of D5-Ind, generic over the terms and over a
    Prop-valued reducibility relation at numbered levels in D5's form
    ([L], D5's LogRel), whose closure under equivalent relations and
    irrelevance are hypotheses (D5's LR_rel_equiv and LogRel_irrel).
    A declaration's telescopes have canonical relations at parameters
    [psL] and [psR] ([optRel]: two terms related at an entry's two
    instances); the declaration is valid there ([DeclValid]) when its
    entries' instances at related prefixes are reducibly convertible,
    its constructors' return indices and recursive arguments' indices
    related along the index telescope, and its formers at related
    indices well-formed and convertible. A valid declaration's canonical
    relations meet the premises of the family's case ([IndRedAdequate])
    at every weakening and every related indices, so the family's case
    makes its formers there reducibly convertible ([decl_ind_red]); and
    by induction on the signature, every declaration's formers are, at
    related parameters, given that each declaration is valid once the
    formers of the ones before it are reducible ([sig_ind_red]), which
    is what the fundamental lemma of each prefix of the signature gives.

    Source: Written here, following the family's meaning at related
    parameters that the verdict of the experiment "Inductive families
    on a small system" (docs/experiments/inductive-families.md, its
    batch 6) lists as not shown, by induction on the signature
    (docs/plans/d5-families.md, part (i6c)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Wf_nat.
From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments LogRelPreludeProp
  RedTypeProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema LogRelTele LogRelInd LogRelIndWk.

Section IndRed.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {red : term -> term -> Set} {Ind : HasInd term}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation at each level, and its reducibly
    convertible types and reducibly equal terms, as D5 defines them. *)
Variable L : nat -> RedRel term.

Definition RedTyEqL (l : nat) (Γ : list term) (A B : term) : Prop :=
  exists R, L l Γ A B R.

Definition RedTmEqL (l : nat) (Γ : list term) (t u A B : term) : Prop :=
  exists R, L l Γ A B R /\ R t u.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l Γ A B R R', L l Γ A B R -> L l Γ A B R' -> RelEquiv R R'.

(** Reducibly convertible types are related at reducibly equal terms. *)
Lemma L_canon {l Γ A B} : RedTyEqL l Γ A B -> L l Γ A B (fun t u => RedTmEqL l Γ t u A B).
Proof.
  intros [R h]; apply (L_equiv _ _ _ _ _ _ h); intros t u; split.
  - intros r; exists R; split; assumption.
  - intros (R' & h' & r); exact (proj1 (L_irr _ _ _ _ _ _ h' h t u) r).
Qed.

Section Canon.

Variable l : nat.

(** [optRel o ps ps']: the relation of the entry [o], if any, at the
    parameters [ps] and [ps'] of [Γ] and two prefixes. *)
Definition optRel {Γ} (o : option term) (ps ps' : list term) (Δ : list term) (ρ : Δ ≤ Γ)
  (xs xs' : list term) (a b : term) : Prop :=
  match o with
  | Some T => RedTmEqL l Δ a b (subst1 (inst_at ρ ps xs) T) (subst1 (inst_at ρ ps' xs') T)
  | None => False
  end.

(** The telescope [Ts]: each entry at the prefixes before it. *)
Definition teleRel {Γ} (Ts ps ps' : list term) : TeleRel Γ :=
  fun Δ ρ xs xs' => optRel (nth_error Ts (length xs)) ps ps' Δ ρ xs xs'.

(** The arguments of the constructor [k] of [D], and the domain of its
    [r]-th recursive argument, if infinitary. *)
Definition args_at (D : decl term) (k : nat) : list term :=
  match nth_error (d_ctors D) k with Some c => c_args c | None => nil end.

Definition dom_at (D : decl term) (k r : nat) : option term :=
  match nth_error (d_ctors D) k with
  | Some c => match nth_error (c_recs c) r with Some (o, _) => o | None => None end
  | None => None
  end.

(** Related lists along a telescope are related at another weakening
    that renames the parameters alike. *)
Lemma PreRel_teleRel_wk {Γ Δ} (ρ ρ' : Δ ≤ Γ) Ts ps ps' :
  map (ren1 ρ) ps = map (ren1 ρ') ps -> map (ren1 ρ) ps' = map (ren1 ρ') ps' ->
  forall xs xs', PreRel (teleRel Ts ps ps') ρ xs xs' -> PreRel (teleRel Ts ps ps') ρ' xs xs'.
Proof.
  intros e e' xs xs' h; induction h as [|xs xs' t u _ IH r]; constructor; [exact IH|].
  unfold teleRel, optRel, inst_at in *; rewrite <- e, <- e'; exact r.
Qed.

(** The identity after [ρ] renames as [ρ] does. *)
Lemma map_wk_lunit {Γ Δ} (ρ : Δ ≤ Γ) ps :
  map (ren1 ρ) ps = map (ren1 (wk_id ∘w ρ)) ps.
Proof.
  rewrite <- (map_wk_comp ρ wk_id ps), map_map.
  apply map_ext; intros t; symmetry; apply wk_id_ren_on.
Qed.

(** The parameter telescope's relation, in [Γ]. *)
Definition parRel {Γ} (D : decl term) : TeleRel Γ := teleRel (d_pars D) nil nil.

Section Decl.

Variables (Γ : list term) (d : nat) (D : decl term) (psL psR : list term).

Let RI : TeleRel Γ := teleRel (d_idx D) psL psR.
Let RA (k : nat) : TeleRel Γ := teleRel (args_at D k) psL psR.
Let RD (k r : nat) : TeleRel Γ := fun Δ ρ xs xs' => optRel (dom_at D k r) psL psR Δ ρ xs xs'.

(** [DeclValid]: the declaration [D] of the family [d] is valid at
    the parameters [psL] and [psR] of [Γ]. *)
Record DeclValid : Prop := {
  idxValid Δ (ρ : Δ ≤ Γ) is is' T : [ |- Δ ] -> PreRel RI ρ is is' ->
    nth_error (d_idx D) (length is) = Some T ->
    RedTyEqL l Δ (subst1 (inst_at ρ psL is) T) (subst1 (inst_at ρ psR is') T) ;
  argValid k c Δ (ρ : Δ ≤ Γ) xs xs' T : nth_error (d_ctors D) k = Some c ->
    [ |- Δ ] -> PreRel (teleRel (c_args c) psL psR) ρ xs xs' ->
    nth_error (c_args c) (length xs) = Some T ->
    RedTyEqL l Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T) ;
  domValid k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (d_ctors D) k = Some c ->
    nth_error (c_recs c) r = Some (Some T, ix) ->
    [ |- Δ ] -> PreRel (teleRel (c_args c) psL psR) ρ xs xs' -> length xs = length (c_args c) ->
    RedTyEqL l Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T) ;
  retValid k c Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (d_ctors D) k = Some c ->
    [ |- Δ ] -> PreRel (teleRel (c_args c) psL psR) ρ xs xs' -> length xs = length (c_args c) ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (map (subst1 (inst_at ρ psR xs')) (c_ret c)) ;
  finValid k c r ix Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (d_ctors D) k = Some c ->
    nth_error (c_recs c) r = Some (None, ix) ->
    [ |- Δ ] -> PreRel (teleRel (c_args c) psL psR) ρ xs xs' -> length xs = length (c_args c) ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) ix) (map (subst1 (inst_at ρ psR xs')) ix) ;
  infValid k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' a a' : nth_error (d_ctors D) k = Some c ->
    nth_error (c_recs c) r = Some (Some T, ix) ->
    [ |- Δ ] -> PreRel (teleRel (c_args c) psL psR) ρ xs xs' -> length xs = length (c_args c) ->
    RedTmEqL l Δ a a' (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T) ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL (xs ++ a :: nil))) ix)
      (map (subst1 (inst_at ρ psR (xs' ++ a' :: nil))) ix) ;
  formerWf Δ (ρ : Δ ≤ Γ) is is' : [ |- Δ ] -> PreRel RI ρ is is' ->
    length is = length (d_idx D) ->
    inhabited (TypeConvWf Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is')) ;
}.

(** The family's formers at the weakening [ρ] and related indices. *)
Definition IndRedAt : Prop :=
  forall Δ (ρ : Δ ≤ Γ) is is', [ |- Δ ] -> PreRel RI ρ is is' ->
    length is = length (d_idx D) ->
    RedTyEqL l Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is').

Hypothesis hD : nth_error Σ d = Some D.

(** The data of the family's case at the weakening [ρ] and indices
    whose formers are well-formed and convertible. *)
Definition IndRedTy_at {Δ} (ρ : Δ ≤ Γ) is is'
  (h : TypeConvWf Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is')) :
  IndRedTy Σ Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is') :=
  {| IndRedTy_lookup := hD ;
     IndRedTy_redL := redtywf_refl (tyc_wf_l _ _ _ h) ;
     IndRedTy_redR := redtywf_refl (tyc_wf_r _ _ _ h) ;
     IndRedTy_eq := tyc_wf_conv _ _ _ h |}.

(** A valid declaration's canonical relations, at the weakening [ρ],
    meet the premises of the family's case at related indices. *)
Lemma DeclValid_adequate (hV : DeclValid) {Δ} (ρ : Δ ≤ Γ) is is'
  (h : TypeConvWf Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is')) :
  PreRel RI ρ is is' ->
  IndRedAdequate (IndRedTy_at ρ is is' h) (TeleWk ρ RI) (fun k => TeleWk ρ (RA k))
    (fun k r => TeleWk ρ (RD k r)) (L l).
Proof.
  intros hI; split; cbn.
  - intros Δ' σ js js' T hΔ hp hT.
    apply (PreRel_TeleWk ρ RI σ js js') in hp.
    unfold TeleWk, RI, teleRel, optRel; rewrite hT, !map_wk_comp.
    exact (L_canon (idxValid hV Δ' (σ ∘w ρ) js js' T hΔ hp hT)).
  - intros k c Δ' σ xs xs' T hc hΔ hp hT.
    apply (PreRel_TeleWk ρ (RA k) σ xs xs') in hp.
    unfold RA, args_at in hp; rewrite hc in hp.
    unfold TeleWk, RA, teleRel, optRel, args_at; rewrite hc, hT, !map_wk_comp.
    exact (L_canon (argValid hV k c Δ' (σ ∘w ρ) xs xs' T hc hΔ hp hT)).
  - intros k c r T ix Δ' σ xs xs' hc hr hΔ hp hl.
    apply (PreRel_TeleWk ρ (RA k) σ xs xs') in hp.
    unfold RA, args_at in hp; rewrite hc in hp.
    unfold TeleWk, RD, optRel, dom_at; rewrite hc, hr, !map_wk_comp.
    exact (L_canon (domValid hV k c r T ix Δ' (σ ∘w ρ) xs xs' hc hr hΔ hp hl)).
  - apply (proj2 (PreRel_TeleWk ρ RI wk_id is is')).
    exact (PreRel_teleRel_wk ρ _ _ _ _ (map_wk_lunit ρ psL) (map_wk_lunit ρ psR) _ _ hI).
  - intros k c Δ' σ xs xs' hc hΔ hp hl.
    apply (PreRel_TeleWk ρ (RA k) σ xs xs') in hp.
    unfold RA, args_at in hp; rewrite hc in hp.
    rewrite !map_wk_comp; apply (proj2 (PreRel_TeleWk ρ RI σ _ _)).
    exact (retValid hV k c Δ' (σ ∘w ρ) xs xs' hc hΔ hp hl).
  - intros k c r ix Δ' σ xs xs' hc hr hΔ hp hl.
    apply (PreRel_TeleWk ρ (RA k) σ xs xs') in hp.
    unfold RA, args_at in hp; rewrite hc in hp.
    rewrite !map_wk_comp; apply (proj2 (PreRel_TeleWk ρ RI σ _ _)).
    exact (finValid hV k c r ix Δ' (σ ∘w ρ) xs xs' hc hr hΔ hp hl).
  - intros k c r T ix Δ' σ xs xs' a a' hc hr hΔ hp hl ha.
    apply (PreRel_TeleWk ρ (RA k) σ xs xs') in hp.
    unfold RA, args_at in hp; rewrite hc in hp.
    unfold TeleWk, RD, optRel, dom_at in ha; rewrite hc, hr in ha.
    rewrite !map_wk_comp; apply (proj2 (PreRel_TeleWk ρ RI σ _ _)).
    exact (infValid hV k c r T ix Δ' (σ ∘w ρ) xs xs' a a' hc hr hΔ hp hl ha).
Qed.

(** A valid declaration's formers are reducibly convertible at every
    weakening and related indices, by the family's case. *)
Hypothesis ind_case : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> RedTyEqL l Δ A B.

Theorem decl_ind_red : DeclValid -> IndRedAt.
Proof.
  intros hV Δ ρ is is' hΔ hI hl.
  destruct (formerWf hV Δ ρ is is' hΔ hI hl) as [h].
  exact (ind_case _ _ _ _ _ _ _ (DeclValid_adequate hV ρ is is' h hI)).
Qed.

End Decl.

(** * Induction on the signature *)

(** Every declaration's formers are reducibly convertible at related
    parameters, given that a declaration is valid at related parameters
    once the formers of the ones before it are reducibly convertible
    there: what the fundamental lemma of the signature's prefix before
    each declaration gives. *)
Theorem sig_ind_red :
  (forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
     IndRedAdequate IA RI RA RD (L l) -> RedTyEqL l Δ A B) ->
  (forall d D, nth_error Σ d = Some D ->
     (forall d' D', d' < d -> nth_error Σ d' = Some D' ->
        forall Γ psL psR, [ |- Γ ] -> PreRel (parRel (Γ := Γ) D') wk_id psL psR ->
        IndRedAt Γ d' D' psL psR) ->
     forall Γ psL psR, [ |- Γ ] -> PreRel (parRel (Γ := Γ) D) wk_id psL psR ->
     DeclValid Γ d D psL psR) ->
  forall d D Γ psL psR, nth_error Σ d = Some D -> [ |- Γ ] ->
    PreRel (parRel (Γ := Γ) D) wk_id psL psR -> IndRedAt Γ d D psL psR.
Proof.
  intros hcase hstep d; induction d as [d IH] using lt_wf_ind.
  intros D Γ psL psR hD hΓ hP.
  apply (decl_ind_red Γ d D psL psR hD hcase).
  apply (hstep d D hD); [|exact hΓ|exact hP].
  intros d' D' hlt hD' Γ' psL' psR' hΓ' hP'.
  exact (IH d' hlt D' Γ' psL' psR' hD' hΓ' hP').
Qed.

(** A family with no indices and no constructors, such as the empty
    type, is valid at any parameters at which its formers are
    well-formed and convertible. *)
Example DeclValid_empty Γ d pars psL psR :
  (forall Δ (ρ : Δ ≤ Γ), [ |- Δ ] ->
     inhabited (TypeConvWf Δ (Ind d (map (ren1 ρ) psL) nil) (Ind d (map (ren1 ρ) psR) nil))) ->
  DeclValid Γ d {| d_pars := pars ; d_idx := nil ; d_ctors := nil |} psL psR.
Proof.
  intros h; split; cbn; intros *; rewrite ?nth_error_nil; try discriminate.
  intros hΔ hI hl; destruct is; [|discriminate].
  pose proof (PreRel_length _ _ _ _ hI) as e; destruct is'; [exact (h Δ ρ hΔ)|discriminate].
Qed.

End Canon.

End IndRed.
