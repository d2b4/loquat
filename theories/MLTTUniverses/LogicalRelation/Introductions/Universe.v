(** Reducible universes of D3: the universe [U j] is reducible at every
    level above [j], reducibly equal codes of [U j] have reducibly
    convertible decodings at level [j], and codes with reducibly
    convertible decodings are reducibly equal.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Universe.v at commit 9ca549d,
    its redUOne and UnivEq, with Tarski universes at every level in
    place of one Russell universe.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Escape, .Inversion.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape Inversion.

Section Universe.
  Context `{GenericTypingProperties}.

  (** ** The universes *)

  Theorem RedTyEq_U {l Γ j} : [|- Γ] -> j < l -> [Γ ||-<l> U j].
  Proof.
    intros wfΓ hj.
    pose (hU := {| URedTy_level := j; URedTy_lt := hj;
      URedTy_redL := redtywf_refl (wft_U wfΓ);
      URedTy_redR := redtywf_refl (wft_U wfΓ) |} : URedTy l Γ (U j) (U j)).
    exists (URedTmEq (LogRelBelow l j) j Γ); exact (LRU hU (RelEquiv_refl _)).
  Qed.

  (** ** Codes *)

  (** Reducibly equal codes have reducibly convertible decodings, at the
      level of their universe. *)
  Theorem RedTmEq_U_El {l Γ j a b} :
    [Γ ||-<l> a ≅ b : U j] -> [Γ ||-<j> tEl a ≅ tEl b].
  Proof.
    intros [R [h hab]]; destruct (LogRel_U_inv h) as [_ hE].
    apply hE in hab; destruct hab as [_ _ _ hrel]; exact hrel.
  Qed.

  (** Codes that reduce to convertible codes, with reducibly convertible
      decodings, are reducibly equal. *)
  Theorem RedTmEq_U_intro {l Γ j a b} (ra : URedTm j Γ a) (rb : URedTm j Γ b) :
    j < l ->
    [Γ |- URedTm_te _ _ _ ra ≅ URedTm_te _ _ _ rb : U j] ->
    [Γ ||-<j> tEl a ≅ tEl b] ->
    [Γ ||-<l> a ≅ b : U j].
  Proof.
    intros hj hc hEl.
    destruct (escape_RedTyEq hEl) as [[tyA _ _]].
    destruct (RedTyEq_U (wfc_wft tyA) hj) as [R h].
    exists R; split; [exact h|].
    apply (proj2 (LogRel_U_inv h)).
    exact (Build_URedTmEq _ _ _ _ _ ra rb hc hEl).
  Qed.

End Universe.
