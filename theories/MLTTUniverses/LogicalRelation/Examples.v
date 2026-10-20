(** Examples of D3's logical relation at any instance of the generic
    typing interface: the universe [U 0] is reducible at level 1, the
    code of [U 0] is a reducible term of [U 1] at level 2, so that one
    universe is reducible inside another with no larger Rocq universe,
    and the type of functions on the natural numbers is reducible at
    level 0.

    Source: Written here, following the test of the experiment
    "Predicative hierarchy for D3's relation"
    (docs/experiments/predicative-hierarchy.md), which asks a model to
    derive [U 0 : U 1] and not only to define the relation.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.

Section Examples.
  Context `{GenericTypingProperties}.

  (** [U 0] is reducible at level 1, its terms related by the relation
      of [U 0]'s codes, whose decodings are related at level 0. *)
  Example red_U0 Γ : [|- Γ] -> [Γ ||-<1> U 0].
  Proof.
    intros hΓ; exists (URedTmEq (LogRel 0) 0 Γ).
    unshelve refine (LRU (Build_URedTy _ _ _ _ 0 _ _ _) _).
    1: constructor.
    3: apply RelEquiv_refl.
    all: eapply redtywf_refl, wft_U; tea.
  Qed.

  (** The code of [U 0] is a reducible term of [U 1] at level 2: the
      relation at level 2 quantifies over the term relations of level
      1, among them that of [U 0], with no larger Rocq universe. *)
  Example red_code_U0 Γ : [|- Γ] -> [Γ ||-<2> cU 1 0 : U 1].
  Proof.
    intros hΓ; exists (URedTmEq (LogRel 1) 1 Γ); split.
    - unshelve refine (LRU (Build_URedTy _ _ _ _ 1 _ _ _) _).
      1: repeat constructor.
      3: apply RelEquiv_refl.
      all: eapply redtywf_refl, wft_U; tea.
    - unshelve econstructor.
      1,2: exists (cU 1 0);
        [eapply redtmwf_refl, ty_cU; tea; constructor | constructor].
      + cbn; eapply convtm_cU; tea; constructor.
      + exists (URedTmEq (LogRel 0) 0 Γ).
        unshelve refine (LRU (Build_URedTy _ _ _ _ 0 _ _ _) _).
        1: constructor.
        3: apply RelEquiv_refl.
        all: econstructor; [eapply wft_U; tea | eapply redty_elU; tea; constructor].
  Qed.

  (** The type of functions on the natural numbers is reducible at level
      0, with the relation of the natural numbers for its domain and for
      every instance of its codomain. *)
  Example red_arr_nat Γ : [|- Γ] -> [Γ ||-<0> tProd tNat tNat].
  Proof.
    intros hΓ.
    assert [|- Γ ,, tNat] by (eapply wfc_cons; tea; eapply wft_nat; tea).
    eexists.
    unshelve eapply LRPi with
      (ΠA := Build_ParamRedTy _ _ _ _ tNat tNat tNat tNat _ _ _ _ _ _ _ _)
      (RA := fun Δ _ => NatRedTmEq Δ) (RB := fun Δ _ _ _ => NatRedTmEq Δ).
    all: cbn.
    11: apply RelEquiv_refl.
    1,2: eapply redtywf_refl, wft_prod; eapply wft_nat; tea.
    1-4: eapply wft_nat; tea.
    1: eapply convty_nat; tea.
    1: eapply convty_prod; [eapply wft_nat|eapply convty_nat|eapply convty_nat]; tea.
    all: intros; eapply LRNat;
      [econstructor; eapply redtywf_refl, wft_nat; tea | apply RelEquiv_refl].
  Qed.

End Examples.
