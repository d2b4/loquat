(** Inversion of D3's logical relation at Π and Σ types: a derivation
    whose left type is a dependent product or sum is one of the
    matching case, with the parts of the type as its domain and
    codomain.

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
    | URedTy _ _ _ _ => pose proof (redtywf_whnf (URedTy_redL H) ltac:(constructor)) as e
    | neRedTy _ _ _ => pose proof (redtywf_whnf (neRedTy_redL _ _ _ H) ltac:(constructor)) as e
    | ParamRedTy _ _ _ _ => pose proof (redtywf_whnf (redL _ _ _ _ H) ltac:(constructor)) as e
    | NatRedTy _ _ _ => pose proof (redtywf_whnf (NatRedTy_redL _ _ _ H) ltac:(constructor)) as e
    | EmptyRedTy _ _ _ => pose proof (redtywf_whnf (EmptyRedTy_redL _ _ _ H) ltac:(constructor)) as e
    | IdRedTy _ _ _ => pose proof (redtywf_whnf (IdRedTy_redL _ _ _ H) ltac:(constructor)) as e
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

End Inversion.
