(** Kripke families of D3's logical relation, instantiated at the
    identity weakening and at the last variable: a type reducible in
    every weakening is reducible, and a family reducible at every pair
    of reducibly equal arguments is reducible in the extended context.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/InstKripke.v at commit 9ca549d, its
    instKripke and instKripkeFam.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Escape, .Neutral, .Conversion.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape Neutral
  Conversion.

Section InstKripke.
  Context `{GenericTypingProperties}.

  Section Kripke.
    Context {l Γ F F' G G'} (wfΓ : [|- Γ])
      (hF : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> F⟨ρ⟩ ≅ F'⟨ρ⟩])
      (hG : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> [Δ ||-<l> a ≅ b : F⟨ρ⟩] ->
        [Δ ||-<l> G[a .: (ρ >> tRel)] ≅ G'[b .: (ρ >> tRel)]]).

    Lemma instKripke : [Γ ||-<l> F ≅ F'].
    Proof. pose proof (hF Γ wk_id wfΓ) as h; rewrite 2!wk_id_ren_on in h; exact h. Qed.

    (** The codomains are related over any type convertible to the
        domain. *)
    Lemma instKripkeFam_at {F''} :
      [Γ |- F''] -> [Γ |- F'' ≅ F] -> [Γ ,, F'' ||-<l> G ≅ G'].
    Proof.
      intros tyF'' cF''.
      assert (wfΓF : [|- Γ ,, F'']) by (apply wfc_cons; assumption).
      pose proof (RedTyEq_refl_l (hF _ (@wk1 Γ F'') wfΓF)) as hF1.
      assert (c : [Γ ,, F'' |- F''⟨↑⟩ ≅ F⟨@wk1 Γ F''⟩]).
      { pose proof (convty_wk (@wk1 Γ F'') wfΓF cF'') as c.
        rewrite !wk1_ren_on in c; rewrite !wk1_ren_on; exact c. }
      pose proof (hG _ _ _ (@wk1 Γ F'') wfΓF (RedTmEq_var0 hF1 c tyF''))
        as hinst.
      rewrite 2!var0_wk1_id in hinst; exact hinst.
    Qed.

    Lemma instKripkeFam : [Γ ,, F ||-<l> G ≅ G'].
    Proof.
      destruct (escape_RedTyEq instKripke) as [[tyF _ cF]].
      apply instKripkeFam_at; [exact tyF|eapply lrefl; exact cF].
    Qed.

  End Kripke.

End InstKripke.
