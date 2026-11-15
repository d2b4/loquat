(** Reducible types and terms of D5 normalise: the relation gives a
    typed reduction of each side to a weak-head normal form, and typed
    reduction is untyped reduction at every instance of the generic
    interface ([redty_sound], [redtm_sound]). The relation is in
    [Prop] and normalisation in [Type], so it comes out under
    [inhabited].

    Source: Written here, following the escape lemma of
    MLTTTarget.LogicalRelation.Escape, by the same cases on the
    relation. LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024) derives normalisation from a
    second instance of the interface instead (D2's
    TypingProperties/NormalisationInstance.v), which D5's decoding
    rules rule out: [convty_el] would need the decoding of every
    normalising term to normalise, and [tEl tZero] does not.

    The file is D3's MLTTUniverses.LogicalRelation.Normalising, with
    the cases of unit, booleans and sums added. The cases it shares
    with D3 are LibLogRel.LogRelNormalisingCasesProp's, at this
    system's weak-head normal forms.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.TypingProperties Require Import NormalisationDefinition.
From Loquat.LibLogRel Require Import LogRelNormalisingCasesProp.

Section Normalising.
  Context `{GenericTypingProperties}.

  (** ** Normalisation *)

  (** Reducibly convertible types normalise: each case of the relation
      reduces them to a universe, a decoding of a neutral that is not
      a lift, or a type former. *)
  Lemma LR_norm {l rec Γ A B R} :
    LR l rec Γ A B R -> inhabited (normalising A × normalising B).
  Proof.
    intros h; destruct h as [???? hU|???? hne|???? ΠA|???? ΣA|???? NA|???? NA|???? IA
      |???? UA ?|???? BA ?|???? SA ?????].
    - exact (URedTy_norm (fun _ => whnf_tSort) hU).
    - exact (neRedTy_norm (fun _ w hl => whnf_whne (whne_tEl w hl)) hne).
    - exact (ParamRedTy_norm (fun _ _ => whnf_tProd) ΠA).
    - exact (ParamRedTy_norm (fun _ _ => whnf_tSig) ΣA).
    - exact (NatRedTy_norm whnf_tNat NA).
    - exact (EmptyRedTy_norm whnf_tEmpty NA).
    - exact (IdRedTy_norm (fun _ _ _ => whnf_tId) IA).
    - destruct UA as [redA redB]; exact (redty_norm2 redA redB whnf_tUnit whnf_tUnit).
    - destruct BA as [redA redB]; exact (redty_norm2 redA redB whnf_tBool whnf_tBool).
    - destruct SA as [???? redA redB ?]; exact (redty_norm2 redA redB whnf_tSum whnf_tSum).
  Qed.

  (** Reducibly equal terms normalise: each case of the relation
      reduces them to a code, a neutral, or a term in weak-head normal
      form of the type's former. *)
  Lemma LR_norm_tm {l rec Γ A B R t u} :
    LR l rec Γ A B R -> R t u -> inhabited (normalising t × normalising u).
  Proof.
    intros h hR; destruct h as [???? hU hE|???? hne hE
      |???? ΠA ?? ?? hE|???? ΣA ?? ?? hE|???? NA hE|???? NA hE
      |???? IA RT ???? hE|???? UA hE|???? BA hE|???? SA RL RR ?? hE].
    all: apply hE in hR.
    - exact (URedTmEq_norm (fun _ c => isCode_whnf _ c) hR).
    - exact (neRedTmEq_norm hR).
    - exact (PiRedTmEq_norm hR).
    - exact (SigRedTmEq_norm hR).
    - exact (NatRedTmEq_norm hR).
    - exact (EmptyRedTmEq_norm hR).
    - exact (IdRedTmEq_norm hR).
    - destruct hR as [nfL nfR redt redu unitL unitR].
      assert (w : inhabited (whnf nfL) /\ inhabited (whnf nfR)) by (destruct unitL, unitR;
        split; constructor; first [solve [constructor]
          | apply whnf_whne; eapply convneu_whne; eassumption]).
      exact (redtm_norm2 redt redu (proj1 w) (proj2 w)).
    - destruct hR as [nfL nfR redt redu ? prop].
      assert (w : inhabited (whnf nfL) /\ inhabited (whnf nfR)) by (destruct prop;
        first [solve [split; constructor; constructor] | eapply convneu_whnf; eassumption]).
      exact (redtm_norm2 redt redu (proj1 w) (proj2 w)).
    - destruct hR as [nfL nfR redt redu ? prop].
      assert (w : inhabited (whnf nfL) /\ inhabited (whnf nfR)) by (destruct prop;
        first [solve [split; constructor; constructor] | eapply convneu_whnf; eassumption]).
      exact (redtm_norm2 redt redu (proj1 w) (proj2 w)).
  Qed.

  (** The same at the relation of each level. *)
  Lemma RedTyEq_norm {l Γ A B} :
    [Γ ||-<l> A ≅ B] -> inhabited (normalising A × normalising B).
  Proof. intros [R h]; exact (LR_norm h). Qed.

  Lemma RedTmEq_norm {l Γ t u A} :
    [Γ ||-<l> t ≅ u : A] -> inhabited (normalising t × normalising u).
  Proof. intros [R [h hR]]; exact (LR_norm_tm h hR). Qed.

End Normalising.
