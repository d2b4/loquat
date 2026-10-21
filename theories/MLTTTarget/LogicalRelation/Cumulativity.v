(** Cumulativity of D5's logical relation: types reducibly convertible
    at a level, with a term relation, are so at every higher level with
    the same relation. The lifts of codes need it, since the decoding
    of a lifted code is reducible at the higher level.

    Source: Written here, following McTT (Jang, Gaulin, Hu and Pientka,
    McTT: A Verified Kernel for a Proof Assistant, ICFP 2025), file
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3, its
    per_univ_elem_cumu and per_univ_elem_cumu_ge, by induction on the
    relation.
    The proof is D3's MLTTUniverses.LogicalRelation.Cumulativity, with
    the cases of unit, booleans and sums.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section Cumulativity.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Lemma LogRel_cumu {l l' Γ A B R} :
    l <= l' -> LogRel l Γ A B R -> LogRel l' Γ A B R.
  Proof.
    intros hl h; unfold LogRel in *.
    induction h as [Γ A B R [j hj redA redB] hE|????? hE
      |??????? hdom ihdom hcod ihcod hE|??????? hdom ihdom hcod ihcod hE
      |????? hE|????? hE|?????? hT ihT ??? hE
      |????? hE|????? hE|??????? hL ihL hR ihR hE].
    (* The universe [U j] stays below the higher level, and the relation
       of level [j] is the same seen from either level. *)
    - unshelve eapply (LRU (Build_URedTy _ _ _ _ j _ redA redB)); [lia|].
      cbn in *.
      rewrite (LogRelBelow_lt l' j) by lia.
      rewrite (LogRelBelow_lt l j) in hE by lia; exact hE.
    - eapply LRne; eassumption.
    - eapply LRPi; eassumption.
    - eapply LRSig; eassumption.
    - eapply LRNat; eassumption.
    - eapply LREmpty; eassumption.
    - eapply LRId; eassumption.
    - eapply LRUnit; eassumption.
    - eapply LRBool; eassumption.
    - eapply LRSum; eassumption.
  Qed.

  Lemma RedTyEq_cumu {l l' Γ A B} :
    l <= l' -> [Γ ||-<l> A ≅ B] -> [Γ ||-<l'> A ≅ B].
  Proof. intros hl [R h]; exists R; exact (LogRel_cumu hl h). Qed.

  Lemma RedTmEq_cumu {l l' Γ t u A} :
    l <= l' -> [Γ ||-<l> t ≅ u : A] -> [Γ ||-<l'> t ≅ u : A].
  Proof.
    intros hl [R [h hR]]; exists R; split; [exact (LogRel_cumu hl h)|exact hR].
  Qed.

End Cumulativity.
