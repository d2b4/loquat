(** Inversion of D3's logical relation: a derivation whose left type is
    a universe, a dependent product or sum, ℕ, the empty type or an
    identity type is of the matching case, with the parts of the type
    as its parts.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Inversion.v and
    theories/LogicalRelation/NormalRed.v at commit 9ca549d, whose
    invLRΠ and normRedΠ give the Π case of a derivation at a Π type,
    with its parts in weak-head normal form.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.

Section Inversion.
  Context `{GenericTypingProperties}.

  (** A case of the relation whose left reduction starts at a weak-head
      normal form [X] ends at [X]; the cases of another shape clash. *)
  Ltac left_whnf H :=
    let e := fresh "e" in
    lazymatch type of H with
    | URedTy _ _ _ _ => pose proof (redtywf_whnf (whnf := whnf) (URedTy_redL H) ltac:(constructor)) as e
    | neRedTy _ _ _ => pose proof (redtywf_whnf (whnf := whnf) (neRedTy_redL _ _ _ H) ltac:(constructor)) as e
    | ParamRedTy _ _ _ _ => pose proof (redtywf_whnf (whnf := whnf) (redL _ _ _ _ H) ltac:(constructor)) as e
    | NatRedTy _ _ _ => pose proof (redtywf_whnf (whnf := whnf) (NatRedTy_redL _ _ _ H) ltac:(constructor)) as e
    | EmptyRedTy _ _ _ => pose proof (redtywf_whnf (whnf := whnf) (EmptyRedTy_redL _ _ _ H) ltac:(constructor)) as e
    | IdRedTy _ _ _ => pose proof (redtywf_whnf (whnf := whnf) (IdRedTy_redL _ _ _ H) ltac:(constructor)) as e
    end;
    try discriminate e.

  (** ** Π types *)

  Lemma LogRel_prod_inv {l Γ F G B R} :
    LogRel l Γ (tProd F G) B R ->
    exists (ΠA : ParamRedTy tProd Γ (tProd F G) B) (RA : DomRel Γ)
      (RB : CodRel Γ),
      domL ΠA = F /\ codL ΠA = G /\
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        LogRel l Δ F⟨ρ⟩ (domR ΠA)⟨ρ⟩ (RA Δ ρ)) /\
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        LogRel l Δ G[a .: (ρ >> tRel)] (codR ΠA)[b .: (ρ >> tRel)]
          (RB Δ ρ a b)) /\
      RelEquiv R (PiRedTmEq ΠA RA RB).
  Proof.
    unfold LogRel; intros h; remember (tProd F G) as A eqn:eA.
    destruct h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE|Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R IA RT hT hPER hx hy hE];
      subst A.
    all: try (left_whnf hU; fail); try (left_whnf neA; fail);
      try (left_whnf ΣA; fail); try (left_whnf NA; fail);
      try (left_whnf IA; fail).
    left_whnf ΠA; injection e as eD eC.
    rewrite <- eD in hdom; rewrite <- eC in hcod.
    exists ΠA, RA, RB.
    exact (conj (eq_sym eD) (conj (eq_sym eC) (conj hdom (conj hcod hE)))).
  Qed.

  (** ** Σ types *)

  Lemma LogRel_sig_inv {l Γ F G B R} :
    LogRel l Γ (tSig F G) B R ->
    exists (ΣA : ParamRedTy tSig Γ (tSig F G) B) (RA : DomRel Γ)
      (RB : CodRel Γ),
      domL ΣA = F /\ codL ΣA = G /\
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        LogRel l Δ F⟨ρ⟩ (domR ΣA)⟨ρ⟩ (RA Δ ρ)) /\
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        LogRel l Δ G[a .: (ρ >> tRel)] (codR ΣA)[b .: (ρ >> tRel)]
          (RB Δ ρ a b)) /\
      RelEquiv R (SigRedTmEq ΣA RA RB).
  Proof.
    unfold LogRel; intros h; remember (tSig F G) as A eqn:eA.
    destruct h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE|Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R IA RT hT hPER hx hy hE];
      subst A.
    all: try (left_whnf hU; fail); try (left_whnf neA; fail);
      try (left_whnf ΠA; fail); try (left_whnf NA; fail);
      try (left_whnf IA; fail).
    left_whnf ΣA; injection e as eD eC.
    rewrite <- eD in hdom; rewrite <- eC in hcod.
    exists ΣA, RA, RB.
    exact (conj (eq_sym eD) (conj (eq_sym eC) (conj hdom (conj hcod hE)))).
  Qed.

  (** ** Universes *)

  Lemma LogRel_U_inv {l Γ j B R} :
    LogRel l Γ (U j) B R ->
    j < l /\ RelEquiv R (URedTmEq (LogRel j) j Γ).
  Proof.
    unfold LogRel; intros h; remember (U j) as A eqn:eA.
    destruct h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE|Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R IA RT hT hPER hx hy hE];
      subst A.
    all: try (left_whnf neA; fail); try (left_whnf ΠA; fail);
      try (left_whnf ΣA; fail); try (left_whnf NA; fail);
      try (left_whnf IA; fail).
    left_whnf hU; injection e as e; destruct hU as [j' hj ??]; cbn in *.
    subst j'; rewrite (LogRelBelow_lt l j hj) in hE; split; assumption.
  Qed.

  (** ** Natural numbers and the empty type *)

  Lemma LogRel_nat_inv {l Γ B R} :
    LogRel l Γ tNat B R -> RelEquiv R (NatRedTmEq Γ).
  Proof.
    unfold LogRel; intros h; remember tNat as A eqn:eA.
    destruct h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE|Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R IA RT hT hPER hx hy hE];
      subst A; try exact hE.
    all: try (left_whnf hU; fail); try (left_whnf neA; fail);
      try (left_whnf ΠA; fail); try (left_whnf ΣA; fail);
      try (left_whnf NA; fail); try (left_whnf IA; fail).
  Qed.

  Lemma LogRel_empty_inv {l Γ B R} :
    LogRel l Γ tEmpty B R -> RelEquiv R (EmptyRedTmEq Γ).
  Proof.
    unfold LogRel; intros h; remember tEmpty as A eqn:eA.
    destruct h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE|Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R IA RT hT hPER hx hy hE];
      subst A; try exact hE.
    all: try (left_whnf hU; fail); try (left_whnf neA; fail);
      try (left_whnf ΠA; fail); try (left_whnf ΣA; fail);
      try (left_whnf NA; fail); try (left_whnf IA; fail).
  Qed.

  (** ** Identity types *)

  Lemma LogRel_Id_inv {l Γ T x y B R} :
    LogRel l Γ (tId T x y) B R ->
    exists (IA : IdRedTy Γ (tId T x y) B) (RT : term -> term -> Prop),
      IdRedTy_tyL IA = T /\ IdRedTy_lhsL IA = x /\ IdRedTy_rhsL IA = y /\
      LogRel l Γ T (IdRedTy_tyR IA) RT /\ RelationClasses.PER RT /\
      RT x (IdRedTy_lhsR IA) /\ RT y (IdRedTy_rhsR IA) /\
      RelEquiv R (IdRedTmEq IA RT).
  Proof.
    unfold LogRel; intros h; remember (tId T x y) as A eqn:eA.
    destruct h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE|Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R IA RT hT hPER hx hy hE];
      subst A.
    all: try (left_whnf hU; fail); try (left_whnf neA; fail);
      try (left_whnf ΠA; fail); try (left_whnf ΣA; fail);
      try (left_whnf NA; fail).
    left_whnf IA; injection e as eT ex ey.
    rewrite <- eT in hT; rewrite <- ex in hx; rewrite <- ey in hy.
    exists IA, RT.
    repeat (split; [solve [assumption|symmetry; assumption]|]); exact hE.
  Qed.

End Inversion.
