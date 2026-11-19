(** The motive's type of D5-Ind's eliminator at related parameters,
    for the logical relation of D5-Ind, generic over the terms and over
    the relation, in D5's form (Families/LogRelApps.v): a Prop-valued
    relation at numbered levels whose rule for Π types is a hypothesis.
    A telescope's iterated Π-types, its parameters instantiated by
    [psL] and by [psR], are reducible piece by piece ([ProdsRed]) when
    its entries are reducible at related prefixes, as the family's case
    asks of the index telescope (Families/LogRelInd.v's [idxRed]),
    related prefixes stay related along weakenings, and the codomain is
    reducible at related full prefixes ([tele_ProdsRed], [tele_red]).
    The motive's type is such an instance (Families/MotiveInst.v's
    [motive_ty_inst]), so the motive's types at [psL] and [psR] are
    reducibly convertible, given the family's formers at related
    indices and the universe ([motive_ty_red]). Part (i6b2) of
    docs/plans/d5-families.md.

    Source: Written here, by LogRelApps.v's ProdsRed_red (written here
    following LibLogRel's LRPiPoly0, adapted from LogRel-Coq at commit
    9ca549d), for the motive of Families/Schema.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  RawWeakening WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws LogRelTele LogRelInd
  LogRelIndWk LogRelIndTmMon LogRelApps MotiveInst.
Import UnscopedNotations.

(** * Telescopes reducible at related prefixes *)

Section Red.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {RLaws : RenamingLaws term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  `{ta : tag} `{!WfContext term ta}.

(** The relation, and its rule for Π types, as in LogRelApps.v. *)
Variable RedTyEq : nat -> list term -> term -> term -> Prop.
Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').

Section Tele.

(** A telescope [I] over the parameters, its codomain [B], two
    instantiations [psL] and [psR] of the parameters, and the
    relations [RI] of the telescope's entries. *)
Variables (Γ : list term) (l : nat) (psL psR I : list term) (B : term) (RI : TeleRel Γ).

Hypothesis lenR : length psR = length psL.
Hypothesis scI : tele_scoped (length psL) I.
Hypothesis scB : scoped (length I + length psL) B.

(** Each entry reducible at related prefixes, as the family's case
    asks of the index telescope ([idxRed]). *)
Hypothesis entRed : forall Δ (ρ : Δ ≤ Γ) is is' T, [|- Δ] -> PreRel RI ρ is is' ->
  nth_error I (length is) = Some T ->
  RedTyEq l Δ T[inst_at ρ psL is] T[inst_at ρ psR is'].

(** Terms equal at an entry on the left are related at its relation. *)
Hypothesis entRel : forall Δ (ρ : Δ ≤ Γ) is is' T a b, [|- Δ] -> PreRel RI ρ is is' ->
  nth_error I (length is) = Some T ->
  RedTmEq l Δ a b T[inst_at ρ psL is] T[inst_at ρ psL is] -> RI Δ ρ is is' a b.

(** Related prefixes stay related along a weakening. *)
Hypothesis preWk : forall Δ Δ' (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) is is', [|- Δ'] ->
  PreRel RI ρ is is' -> PreRel RI (ρ' ∘w ρ) (map (ren1 ρ') is) (map (ren1 ρ') is').

(** The codomain reducible at related full prefixes. *)
Hypothesis codRed : forall Δ (ρ : Δ ≤ Γ) is is', [|- Δ] -> PreRel RI ρ is is' ->
  length is = length I -> RedTyEq l Δ B[inst_at ρ psL is] B[inst_at ρ psR is'].

(** An entry at substitutions that agree with the instantiations,
    renamed, is at the composed weakening and the renamed prefix. *)
Lemma ent_at {Δ Δ'} (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) ps is A (σ : nat -> term) :
  scoped (length is + length psL) A -> length ps = length psL ->
  (forall i, i < length is + length psL -> σ i = inst_at ρ ps is i) ->
  A[σ]⟨ρ'⟩ = A[inst_at (ρ' ∘w ρ) ps (map (ren1 ρ') is)].
Proof.
  intros sA hp hσ; rewrite (sA σ (inst_at ρ ps is) hσ); unfold inst_at.
  rewrite <- (map_wk_comp ρ ρ'), <- map_app; refine (ren_inst_scoped ρ' _ A _).
  rewrite length_app, length_map, hp, Nat.add_comm; exact sA.
Qed.

(** The rest [Rest] of the telescope, after the prefixes [is] and
    [is'] that the substitutions agree with. *)
Lemma tele_ProdsRed_gen Rest : forall Pre Δ (ρ : Δ ≤ Γ) is is' (σ σ' : nat -> term),
  I = Pre ++ Rest -> length is = length Pre -> [|- Δ] -> PreRel RI ρ is is' ->
  (forall i, i < length is + length psL -> σ i = inst_at ρ psL is i) ->
  (forall i, i < length is + length psL -> σ' i = inst_at ρ psR is' i) ->
  ProdsRed RedTyEq RedTmEq Δ l Rest Rest B B σ σ'.
Proof.
  induction Rest as [|A Rest IH]; intros Pre Δ ρ is is' σ σ' hI hl wfΔ hp hσ hσ'.
  - assert (hIl : length is = length I) by now rewrite hI, app_nil_r.
    cbn; rewrite (scB σ (inst_at ρ psL is)), (scB σ' (inst_at ρ psR is'))
      by (intros i hi; rewrite <- hIl in hi; auto).
    exact (codRed Δ ρ is is' wfΔ hp hIl).
  - assert (hl' : length is' = length is) by exact (eq_sym (PreRel_length RI ρ is is' hp)).
    assert (hA : nth_error I (length is) = Some A)
      by (rewrite hI, hl, nth_error_app2, Nat.sub_diag by lia; reflexivity).
    assert (sA := tele_scoped_nth _ _ _ _ scI hA).
    assert (eL : forall Δ' (ρ' : Δ' ≤ Δ),
      A[σ]⟨ρ'⟩ = A[inst_at (ρ' ∘w ρ) psL (map (ren1 ρ') is)])
      by (intros; exact (ent_at ρ ρ' psL is A σ sA eq_refl hσ)).
    assert (eR : forall Δ' (ρ' : Δ' ≤ Δ),
      A[σ']⟨ρ'⟩ = A[inst_at (ρ' ∘w ρ) psR (map (ren1 ρ') is')]).
    { intros Δ' ρ'; rewrite <- hl' in sA, hσ'.
      exact (ent_at ρ ρ' psR is' A σ' sA lenR hσ'). }
    assert (hA' : forall Δ' (ρ' : Δ' ≤ Δ), nth_error I (length (map (ren1 ρ') is)) = Some A)
      by (intros; rewrite length_map; exact hA).
    cbn; split.
    + intros Δ' ρ' wfΔ'; rewrite eL, eR.
      exact (entRed Δ' _ _ _ A wfΔ' (preWk Δ Δ' ρ ρ' is is' wfΔ' hp) (hA' Δ' ρ')).
    + intros Δ' a b ρ' wfΔ' hab; rewrite eL in hab.
      apply (IH (Pre ++ A :: nil) Δ' (ρ' ∘w ρ) (map (ren1 ρ') is ++ a :: nil) (map (ren1 ρ') is' ++ b :: nil)).
      * rewrite hI, <- app_assoc; reflexivity.
      * rewrite !length_app, length_map, hl; reflexivity.
      * exact wfΔ'.
      * constructor; [exact (preWk Δ Δ' ρ ρ' is is' wfΔ' hp)|].
        exact (entRel Δ' _ _ _ A a b wfΔ' (preWk Δ Δ' ρ ρ' is is' wfΔ' hp) (hA' Δ' ρ') hab).
      * intros [|i] hi; unfold inst_at, inst; rewrite app_assoc, inst_from_snoc; [reflexivity|].
        rewrite length_app, length_map in hi; cbn in hi |- *.
        rewrite hσ by lia; unfold inst_at, inst.
        rewrite <- (map_wk_comp ρ ρ'), <- map_app; refine (ren_inst_lt ρ' _ i _).
        rewrite length_app, length_map; lia.
      * intros [|i] hi; unfold inst_at, inst; rewrite app_assoc, inst_from_snoc; [reflexivity|].
        rewrite length_app, length_map in hi; cbn in hi |- *.
        rewrite hσ' by lia; unfold inst_at, inst.
        rewrite <- (map_wk_comp ρ ρ'), <- map_app; refine (ren_inst_lt ρ' _ i _).
        rewrite length_app, length_map, lenR, hl'; lia.
Qed.

(** The parameters at the identity weakening. *)
Lemma inst_at_id ps : @inst_at _ _ _ Γ Γ wk_id ps nil = inst ps.
Proof.
  unfold inst_at; rewrite app_nil_r, (map_ext _ (fun t => t) (wk_id_ren_on Γ)), map_id.
  reflexivity.
Qed.

(** The whole telescope, at the instantiations of the parameters. *)
Lemma tele_ProdsRed : [|- Γ] -> ProdsRed RedTyEq RedTmEq Γ l I I B B (inst psL) (inst psR).
Proof.
  intros wfΓ.
  apply (tele_ProdsRed_gen I nil Γ wk_id nil nil); try reflexivity; [exact wfΓ|constructor| |];
    intros i _; rewrite inst_at_id; reflexivity.
Qed.

(** Its iterated Π-types are reducible. *)
Lemma tele_red : [|- Γ] -> RedTyEq l Γ (Pis I B)[inst psL] (Pis I B)[inst psR].
Proof. intros wfΓ; exact (ProdsRed_red RedTyEq RedTmEq (@ty_prod) I wfΓ (tele_ProdsRed wfΓ)). Qed.

End Tele.

(** * The motive's type at related parameters *)

Section Motive.

Context `{Sort : HasSort term} `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {SoLaws : FormerLaws (Sort := Sort)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.

(** The declaration [D] of the family [d], its parameters instantiated
    by [psL] and [psR], the relations [RI] of its index telescope, and
    the motive's universe [U m]. *)
Variables (Γ : list term) (l m d : nat) (D : decl term) (psL psR : list term) (RI : TeleRel Γ).

Hypothesis lenL : length psL = length (d_pars D).
Hypothesis lenR : length psR = length (d_pars D).
Hypothesis scIdx : tele_scoped (length (d_pars D)) (d_idx D).

(** The index telescope's types reducible at related prefixes. *)
Hypothesis idxTyRed : forall Δ (ρ : Δ ≤ Γ) is is' T, [|- Δ] -> PreRel RI ρ is is' ->
  nth_error (d_idx D) (length is) = Some T ->
  RedTyEq l Δ T[inst_at ρ psL is] T[inst_at ρ psR is'].
Hypothesis idxTmRel : forall Δ (ρ : Δ ≤ Γ) is is' T a b, [|- Δ] -> PreRel RI ρ is is' ->
  nth_error (d_idx D) (length is) = Some T ->
  RedTmEq l Δ a b T[inst_at ρ psL is] T[inst_at ρ psL is] -> RI Δ ρ is is' a b.
Hypothesis idxWk : forall Δ Δ' (ρ : Δ ≤ Γ) (ρ' : Δ' ≤ Δ) is is', [|- Δ'] ->
  PreRel RI ρ is is' -> PreRel RI (ρ' ∘w ρ) (map (ren1 ρ') is) (map (ren1 ρ') is').

(** The family's formers reducible at related indices, which
    LogRelIndRed.v's decl_ind_red gives, and the universe. *)
Hypothesis indRed : forall Δ (ρ : Δ ≤ Γ) is is', [|- Δ] -> PreRel RI ρ is is' ->
  length is = length (d_idx D) ->
  RedTyEq l Δ (Ind d (map (ren1 ρ) psL) is) (Ind d (map (ren1 ρ) psR) is').
Hypothesis univRed : forall Δ, [|- Δ] -> RedTyEq l Δ (Sort m) (Sort m).

(** The motive's types at [psL] and [psR] are reducibly convertible. *)
Theorem motive_ty_red : [|- Γ] -> RedTyEq l Γ (motive_ty d D psL m) (motive_ty d D psR m).
Proof.
  intros wfΓ; rewrite (motive_ty_inst d D psL m lenL), (motive_ty_inst d D psR m lenR).
  apply (tele_red Γ l psL psR (d_idx D) (motive_cod d D m) RI); try assumption.
  - congruence.
  - rewrite lenL; exact scIdx.
  - rewrite lenL; exact (scoped_motive_cod d D m).
  - intros Δ ρ is is' wfΔ hp hl.
    assert (hl' : length is' = length (d_idx D))
      by (rewrite <- (PreRel_length RI ρ is is' hp); exact hl).
    unfold inst_at; rewrite !motive_cod_inst by (rewrite ?length_map; assumption).
    apply (ty_prod wfΔ).
    + intros Δ' ρ' wfΔ'.
      replace (Ind d (map (ren1 ρ) psL) is)⟨ρ'⟩
        with (Ind d (map (ren1 (ρ' ∘w ρ)) psL) (map (ren1 ρ') is))
        by (rewrite <- map_wk_comp; symmetry; exact (Ind_ren d (map (ren1 ρ) psL) is ρ')).
      replace (Ind d (map (ren1 ρ) psR) is')⟨ρ'⟩
        with (Ind d (map (ren1 (ρ' ∘w ρ)) psR) (map (ren1 ρ') is'))
        by (rewrite <- map_wk_comp; symmetry; exact (Ind_ren d (map (ren1 ρ) psR) is' ρ')).
      refine (indRed Δ' (ρ' ∘w ρ) _ _ wfΔ' (idxWk Δ Δ' ρ ρ' is is' wfΔ' hp) _).
      rewrite length_map; exact hl.
    + intros Δ' a b ρ' wfΔ' _; rewrite !Sort_subst; exact (univRed Δ' wfΔ').
Qed.

End Motive.

End Red.
