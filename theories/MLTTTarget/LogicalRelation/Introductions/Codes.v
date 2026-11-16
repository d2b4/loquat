(** Reducible codes of D5's universes, dependent products and dependent
    sums: each is a reducible term of [U j] when its parts are, the
    lifts of a code reducing to the code of the lifts of its parts. A
    universe's code is an instance of LibLogRel's
    LogRelIntroConstCodeProp.v ([RedTmEq_cConst_from_prop]), and the
    codes of dependent products and sums are instances of its
    LogRelIntroCodeParamProp.v ([RedTmEq_cParam_prop]).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Universe.v and
    theories/LogicalRelation/InstKripke.v at commit 9ca549d, its
    UnivEq and instKripkeFam, for D3's Tarski codes.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Codes,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Stdlib Require Import Lia.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Pi Sigma.
From Loquat.LibLogRel Require LogRelIntroConstCodeProp LogRelIntroCodeParamProp.

Section Codes.
  Context `{GenericTypingProperties}.

  (** ** Universes *)

  Theorem RedTmEq_cU {l Γ j k} :
    [|- Γ] -> k < j -> j < l -> [Γ ||-<l> cU j k : U j].
  Proof.
    intros wfΓ hk hj.
    assert (hkn : forall n, k < n + j) by (intros; lia).
    exact (LogRelIntroConstCodeProp.RedTmEq_cConst_from_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ hj c r => RedTmEq_U_intro hj c r)
      (fun _ _ _ _ _ _ h hA hB => RedTyEq_redSubst h hA hB)
      (fun _ _ _ _ h => redty_el h) (fun _ _ _ _ h => redtm_lift h)
      (fun n => cU n k) (U k) hj (fun n => ty_cU wfΓ (hkn n))
      (fun n => redtm_liftU wfΓ (hkn n)) (fun _ => UCode)
      (fun n => convtm_cU wfΓ (hkn n)) (fun n => redty_elU wfΓ (hkn n)) (RedTyEq_U wfΓ hk)).
  Qed.

  (** ** Dependent products and sums *)

  (** LibLogRel's code of a binding former, at this system's relation,
      lemmas and judgments. *)
  Local Notation cParam := (LogRelIntroCodeParamProp.RedTmEq_cParam_prop RedTyEq RedTmEq
    (fun _ _ _ _ _ hj c r => RedTmEq_U_intro hj c r)
    (fun _ _ _ _ _ _ h hA hB => RedTyEq_redSubst h hA hB)
    (fun _ _ _ _ h => redty_el h)
    (fun _ _ _ _ _ n m h => RedTmEq_U_El_lifts n m h)
    (fun _ _ _ _ _ n h => RedTmEq_U_conv_lifts n h)
    (fun _ _ _ _ h => RedTyEq_refl_l h) (fun _ _ _ _ h => RedTyEq_sym h)
    (fun _ _ _ _ _ h h' => RedTyEq_trans h h')
    (fun _ _ _ _ h c t => RedTmEq_var0 h c t)
    (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h')
    (fun _ _ _ _ h => escape_RedTyEq h) (fun _ _ _ _ _ h => escape_RedTmEq h)
    (fun _ _ _ n h => ty_lifts n h) (fun _ _ _ c h0 h1 h2 => redtmwf_lifts c h0 h1 h2)).

  Theorem RedTmEq_cProd {l j Γ a a' b b'} :
    [|- Γ] -> j < l ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a⟨ρ⟩ ≅ a'⟨ρ⟩ : U j]) ->
    (forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<j> t ≅ u : (tEl a)⟨ρ⟩] ->
      [Δ ||-<l> b[t .: (ρ >> tRel)] ≅ b'[u .: (ρ >> tRel)] : U j]) ->
    [Γ ||-<l> cProd a b ≅ cProd a' b' : U j].
  Proof.
    exact (cParam cProd tProd (fun _ _ => ProdCode) (fun _ _ _ _ h h' => ty_cProd h h')
      (fun _ _ _ _ _ _ h c c' => convtm_cProd h c c')
      (fun _ _ _ _ h h' => redtm_liftProd h h') (fun _ _ _ _ h h' => redty_elProd h h')
      (fun _ _ _ _ _ _ wf hF hG => RedTyEq_prod wf hF hG)).
  Qed.

  Theorem RedTmEq_cSig {l j Γ a a' b b'} :
    [|- Γ] -> j < l ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a⟨ρ⟩ ≅ a'⟨ρ⟩ : U j]) ->
    (forall Δ t u (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<j> t ≅ u : (tEl a)⟨ρ⟩] ->
      [Δ ||-<l> b[t .: (ρ >> tRel)] ≅ b'[u .: (ρ >> tRel)] : U j]) ->
    [Γ ||-<l> cSig a b ≅ cSig a' b' : U j].
  Proof.
    exact (cParam cSig tSig (fun _ _ => SigCode) (fun _ _ _ _ h h' => ty_cSig h h')
      (fun _ _ _ _ _ _ h c c' => convtm_cSig h c c')
      (fun _ _ _ _ h h' => redtm_liftSig h h') (fun _ _ _ _ h h' => redty_elSig h h')
      (fun _ _ _ _ _ _ wf hF hG => RedTyEq_sig wf hF hG)).
  Qed.

End Codes.
