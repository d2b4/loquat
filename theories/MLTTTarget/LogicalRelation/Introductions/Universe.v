(** Reducible universes of D5: the universe [U j] is reducible at every
    level above [j], reducibly equal codes of [U j] have reducibly
    convertible decodings at level [j], and codes with reducibly
    convertible decodings are reducibly equal; and the lift of
    reducibly equal codes of [U j] is reducibly equal at [U (S j)], the
    decoding of a lift reducibly convertible to that of the code
    (section Lift). The conversion of the
    lifts of reducibly equal codes ([RedTmEq_U_conv_lifts]) and the
    introduction from reductions ([RedTmEq_U_intro_red]) are
    LibLogRel's (LogRelIntroUniverseProp.v), at this relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Universe.v at commit 9ca549d,
    its redUOne and UnivEq, with Tarski universes at every level in
    place of one Russell universe. The section Lift is written here:
    the universe's term relation records the lifts of its codes
    (Definition/Def.v), so both its lemmas follow from it and from
    cumulativity; the first is LibLogRel's LogRelIntroLiftProp.v's
    [RedTmEq_cLift_prop], instantiated at this system's relation. Until
    2026-11-19 that section was the file
    LogicalRelation/Introductions/Lift.v.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Universe,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Inversion
  Reduction.
From Loquat.LibLogRel Require LogRelIntroUniverseProp LogRelIntroLiftProp.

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
      level of their universe, after any number of lifts on each side,
      and their lifts reduce to convertible codes. *)
  Theorem RedTmEq_U_El_lifts {l Γ j a b} n m :
    [Γ ||-<l> a ≅ b : U j] -> [Γ ||-<j> tEl (lifts n a) ≅ tEl (lifts m b)].
  Proof.
    intros [R [h hab]]; destruct (LogRel_U_inv h) as [_ hE].
    apply hE in hab; destruct hab as [_ hrel]; exact (hrel n m).
  Qed.

  Theorem RedTmEq_U_El {l Γ j a b} :
    [Γ ||-<l> a ≅ b : U j] -> [Γ ||-<j> tEl a ≅ tEl b].
  Proof. exact (RedTmEq_U_El_lifts 0 0). Qed.

  Theorem RedTmEq_U_code {l Γ j a b} n :
    [Γ ||-<l> a ≅ b : U j] -> UCodeEq (n + j) Γ (lifts n a) (lifts n b).
  Proof.
    intros [R [h hab]]; destruct (LogRel_U_inv h) as [_ hE].
    apply hE in hab; destruct hab as [hcode _]; exact (hcode n).
  Qed.

  Theorem RedTmEq_U_conv_lifts {l Γ j a b} n :
    [Γ ||-<l> a ≅ b : U j] ->
    inhabited ([Γ |- lifts n a ≅ lifts n b : U (n + j)]).
  Proof.
    exact (LogRelIntroUniverseProp.RedTmEq_U_conv_lifts_prop (fun _ _ h => wft_U h)
      (fun _ _ h => convty_uni h) RedTmEq (fun _ _ _ _ _ n h => RedTmEq_U_code n h) n).
  Qed.

  (** Codes whose lifts reduce to convertible codes, with reducibly
      convertible decodings after any lifts, are reducibly equal. *)
  Theorem RedTmEq_U_intro {l Γ j a b} :
    j < l ->
    (forall n, UCodeEq (n + j) Γ (lifts n a) (lifts n b)) ->
    (forall n m, [Γ ||-<j> tEl (lifts n a) ≅ tEl (lifts m b)]) ->
    [Γ ||-<l> a ≅ b : U j].
  Proof.
    intros hj hc hEl.
    destruct (escape_RedTyEq (hEl 0 0)) as [[tyA _ _]].
    destruct (RedTyEq_U (wfc_wft tyA) hj) as [R h].
    exists R; split; [exact h|].
    apply (proj2 (LogRel_U_inv h)).
    exact (Build_URedTmEq _ _ _ _ _ hc hEl).
  Qed.

  (** The same, from the reductions of the lifts to codes [cL n] and
      [cR n], and of the decodings of those codes to reducibly
      convertible types. *)
  Theorem RedTmEq_U_intro_red {l Γ j a b} (cL cR TL TR : nat -> term) :
    j < l ->
    (forall n, inhabited ([Γ |- lifts n a :⤳*: cL n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- lifts n b :⤳*: cR n : U (n + j)])) ->
    (forall n, isCode (cL n)) -> (forall n, isCode (cR n)) ->
    (forall n, inhabited ([Γ |- cL n ≅ cR n : U (n + j)])) ->
    (forall n, inhabited ([Γ |- tEl (cL n) ⤳* TL n])) ->
    (forall n, inhabited ([Γ |- tEl (cR n) ⤳* TR n])) ->
    (forall n m, [Γ ||-<j> TL n ≅ TR m]) ->
    [Γ ||-<l> a ≅ b : U j].
  Proof.
    exact (LogRelIntroUniverseProp.RedTmEq_U_intro_red_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ hj c r => RedTmEq_U_intro hj c r)
      (fun _ _ _ _ _ _ h hA hB => RedTyEq_redSubst h hA hB)
      (fun _ _ _ _ h => redty_el h) cL cR TL TR).
  Qed.

End Universe.

Section Lift.
  Context `{GenericTypingProperties}.

  (** The lift of reducibly equal codes, at any level above that of its
      universe: LibLogRel's, at this relation. *)
  Theorem RedTmEq_cLift {l l' Γ j a a'} :
    S j < l' -> [Γ ||-<l> a ≅ a' : U j] ->
    [Γ ||-<l'> cLift a ≅ cLift a' : U (S j)].
  Proof.
    exact (LogRelIntroLiftProp.RedTmEq_cLift_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ hj c r => RedTmEq_U_intro hj c r)
      (fun _ _ _ _ _ n h => RedTmEq_U_code n h)
      (fun _ _ _ _ _ n m h => RedTmEq_U_El_lifts n m h)).
  Qed.

  (** The decoding of a lift is reducibly convertible to the decoding of
      the code, at the level of the code's universe. *)
  Theorem RedTyEq_El_lift {l Γ j a a'} :
    [Γ ||-<l> a ≅ a' : U j] -> [Γ ||-<j> tEl (cLift a) ≅ tEl a'].
  Proof. exact (RedTmEq_U_El_lifts 1 0). Qed.

End Lift.
