(** Injectivity and no-confusion of the type constructors of D5, from
    the logical relation: two convertible types in weak-head normal
    form have the same head, with convertible parts. D5's relation is
    in [Prop], so the parts' conversions are [inhabited] statements.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at commit
    9ca549d: type_hd_view from theories/TypingProperties/
    PropertiesDefinition.v, here a match on the two types rather than
    on their normal-form witnesses, with universes compared by level
    and neutral types, decodings of neutral codes, carrying no
    conversion; RedTyEq_hd_view and ty_conv_inj from _ty_conv_inj in
    theories/TypingProperties/LogRelConsequences.v, by cases on the
    derivation of the relation rather than on its reduced form; and
    the corollaries from theories/TypingProperties/
    TypeInjectivityConsequences.v.

    The file is D3's MLTTUniverses.TypingProperties.TypeConstructors,
    with the cases of unit, booleans and sums added.

    The Kripke families of the relation at the identity weakening and
    at the last variable, instKripke, instKripkeFam_at and
    instKripkeFam, are LibLogRel.LogRelInstKripkeProp's, abbreviated
    here at this system's relation, its symmetry, transitivity and
    escape, and the reflection of the last variable; they follow
    LogRel-Coq's theories/LogicalRelation/InstKripke.v at the same
    commit.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Symmetry Transitivity Neutral.
From Loquat.MLTTTarget.Validity Require Import Validity Escape.
From Loquat.MLTTTarget.Fundamental Require Import Definitions Fundamental.
From Loquat.LibLogRel Require LogRelInstKripkeProp.

(** LibLogRel's Kripke families at this system's relation. *)
Local Notation instKripke := (LogRelInstKripkeProp.instKripke_prop LogRel).
Local Notation instKripkeFam_at := (LogRelInstKripkeProp.instKripkeFam_at_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
  (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).
Local Notation instKripkeFam := (LogRelInstKripkeProp.instKripkeFam_prop LogRel
  (fun _ _ _ _ _ h => LogRel_sym h) (fun _ _ _ _ _ _ _ _ h h' => LogRel_trans h h')
  (fun _ _ _ _ _ h => escape h) (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).

(** ** The head view *)

Section HeadView.
  Context `{ta : tag} `{!ConvType ta} `{!ConvTerm ta}.

  (** What two convertible types in weak-head normal form share: the
      head, and convertible parts. *)
  Definition type_hd_view (Γ : context) (T T' : term) : Prop :=
    match T, T' with
    | tSort s, tSort s' => s = s'
    | tProd A B, tProd A' B' => inhabited ([Γ |- A' ≅ A] × [Γ,, A' |- B ≅ B'])
    | tNat, tNat => True
    | tEmpty, tEmpty => True
    | tEl _, tEl _ => True
    | tSig A B, tSig A' B' => inhabited ([Γ |- A ≅ A'] × [Γ,, A |- B ≅ B'])
    | tId A x y, tId A' x' y' =>
      inhabited ([× [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]])
    | tUnit, tUnit => True
    | tBool, tBool => True
    | tSum A B, tSum A' B' => inhabited ([Γ |- A ≅ A'] × [Γ |- B ≅ B'])
    | _, _ => False
    end.

End HeadView.

(** ** The view from the relation *)

Section RedTyEqView.
  Context `{GenericTypingProperties}.

  (** Reducibly convertible types in weak-head normal form share their
      head, with convertible parts. *)
  Theorem RedTyEq_hd_view {l Γ T T'} :
    whnf T -> whnf T' -> [Γ ||-<l> T ≅ T'] -> type_hd_view Γ T T'.
  Proof.
    intros wT wT' [R h]; unfold LogRel in h.
    destruct h as [Γ A B R hU hE|Γ A B R neA hE
      |Γ A B R ΠA RA RB hdom hcod hE|Γ A B R ΣA RA RB hdom hcod hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R IA RT hT hPER hx hy hE
      |Γ A B R NA hE|Γ A B R NA hE|Γ A B R SA RL RR hL hR hE].
    - rewrite (redtywf_whnf (URedTy_redL hU) wT),
        (redtywf_whnf (URedTy_redR hU) wT'); reflexivity.
    - rewrite (redtywf_whnf (neRedTy_redL _ _ _ neA) wT),
        (redtywf_whnf (neRedTy_redR _ _ _ neA) wT'); exact I.
    - rewrite (redtywf_whnf (redL _ _ _ _ ΠA) wT),
        (redtywf_whnf (redR _ _ _ _ ΠA) wT'); cbn.
      assert (wfΓ : [|- Γ]) by exact (wfc_wft (domTyL _ _ _ _ ΠA)).
      assert (hF : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<l> (domL ΠA)⟨ρ⟩ ≅ (domR ΠA)⟨ρ⟩])
        by (intros Δ ρ wfΔ; exact (ex_intro _ _ (hdom Δ ρ wfΔ))).
      assert (hG : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<l> a ≅ b : (domL ΠA)⟨ρ⟩] ->
        [Δ ||-<l> (codL ΠA)[a .: (ρ >> tRel)] ≅ (codR ΠA)[b .: (ρ >> tRel)]])
        by (intros Δ a b ρ wfΔ hab; exact (ex_intro _ _
          (hcod Δ a b ρ wfΔ (LogRel_irrel_tm hab (hdom Δ ρ wfΔ))))).
      destruct (escape_RedTyEq (instKripke wfΓ hF)) as [[_ _ cdom]].
      destruct (escape_RedTyEq (instKripkeFam_at wfΓ hF hG
        (domTyR _ _ _ _ ΠA) ltac:(symmetry; exact cdom))) as [[_ _ ccod]].
      constructor; split; [symmetry; exact cdom|exact ccod].
    - rewrite (redtywf_whnf (redL _ _ _ _ ΣA) wT),
        (redtywf_whnf (redR _ _ _ _ ΣA) wT'); cbn.
      assert (wfΓ : [|- Γ]) by exact (wfc_wft (domTyL _ _ _ _ ΣA)).
      assert (hF : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<l> (domL ΣA)⟨ρ⟩ ≅ (domR ΣA)⟨ρ⟩])
        by (intros Δ ρ wfΔ; exact (ex_intro _ _ (hdom Δ ρ wfΔ))).
      assert (hG : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] ->
        [Δ ||-<l> a ≅ b : (domL ΣA)⟨ρ⟩] ->
        [Δ ||-<l> (codL ΣA)[a .: (ρ >> tRel)] ≅ (codR ΣA)[b .: (ρ >> tRel)]])
        by (intros Δ a b ρ wfΔ hab; exact (ex_intro _ _
          (hcod Δ a b ρ wfΔ (LogRel_irrel_tm hab (hdom Δ ρ wfΔ))))).
      destruct (escape_RedTyEq (instKripke wfΓ hF)) as [[_ _ cdom]].
      destruct (escape_RedTyEq (instKripkeFam wfΓ hF hG)) as [[_ _ ccod]].
      constructor; split; [exact cdom|exact ccod].
    - rewrite (redtywf_whnf (NatRedTy_redL _ _ _ NA) wT),
        (redtywf_whnf (NatRedTy_redR _ _ _ NA) wT'); exact I.
    - rewrite (redtywf_whnf (EmptyRedTy_redL _ _ _ NA) wT),
        (redtywf_whnf (EmptyRedTy_redR _ _ _ NA) wT'); exact I.
    - rewrite (redtywf_whnf (IdRedTy_redL _ _ _ IA) wT),
        (redtywf_whnf (IdRedTy_redR _ _ _ IA) wT'); cbn.
      destruct (escape hT) as [[_ _ cT]].
      destruct (escapeTm hT hx) as [[_ _ cx]].
      destruct (escapeTm hT hy) as [[_ _ cy]].
      constructor; split; assumption.
    - rewrite (redtywf_whnf (UnitRedTy_redL _ _ _ NA) wT),
        (redtywf_whnf (UnitRedTy_redR _ _ _ NA) wT'); exact I.
    - rewrite (redtywf_whnf (BoolRedTy_redL _ _ _ NA) wT),
        (redtywf_whnf (BoolRedTy_redR _ _ _ NA) wT'); exact I.
    - rewrite (redtywf_whnf (SumRedTy_redL _ _ _ SA) wT),
        (redtywf_whnf (SumRedTy_redR _ _ _ SA) wT'); cbn.
      destruct (escape hL) as [[_ _ cL]].
      destruct (escape hR) as [[_ _ cR]].
      constructor; split; assumption.
  Qed.

End RedTyEqView.

(** ** Declarative typing *)

Section TypeConstructors.
  Import DeclarativeTypingData WeakDeclarativeTypingProperties
    WeakDeclarativeTypingData.

  (** Convertible types in weak-head normal form share their head, with
      convertible parts. *)
  Theorem ty_conv_inj {Γ T T'} :
    whnf T -> whnf T' -> [Γ |- T ≅ T'] -> type_hd_view Γ T T'.
  Proof.
    intros wT wT' h.
    destruct (Fundamental (H := DeclarativeTypingProperties))
      as (_ & _ & _ & hfund & _).
    destruct (hfund _ _ _ h) as [l hv].
    exact (RedTyEq_hd_view wT wT' (VTyEq_RedTyEq hv)).
  Qed.

  Corollary univ_ty_inj {Γ j j'} : [Γ |- U j ≅ U j'] -> j = j'.
  Proof. intros h; exact (ty_conv_inj whnf_tSort whnf_tSort h). Qed.

  Corollary prod_ty_inj {Γ A B A' B'} :
    [Γ |- tProd A B ≅ tProd A' B'] ->
    inhabited ([Γ |- A' ≅ A] × [Γ,, A' |- B ≅ B']).
  Proof. intros h; exact (ty_conv_inj whnf_tProd whnf_tProd h). Qed.

  Corollary sig_ty_inj {Γ A B A' B'} :
    [Γ |- tSig A B ≅ tSig A' B'] ->
    inhabited ([Γ |- A ≅ A'] × [Γ,, A |- B ≅ B']).
  Proof. intros h; exact (ty_conv_inj whnf_tSig whnf_tSig h). Qed.

  Corollary id_ty_inj {Γ A A' x x' y y'} :
    [Γ |- tId A x y ≅ tId A' x' y'] ->
    inhabited ([× [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]]).
  Proof. intros h; exact (ty_conv_inj whnf_tId whnf_tId h). Qed.

  Corollary sum_ty_inj {Γ A B A' B'} :
    [Γ |- tSum A B ≅ tSum A' B'] -> inhabited ([Γ |- A ≅ A'] × [Γ |- B ≅ B']).
  Proof. intros h; exact (ty_conv_inj whnf_tSum whnf_tSum h). Qed.

  (** No confusion, for example between Π types and natural numbers. *)
  Example prod_nat_noconf {Γ A B} : [Γ |- tProd A B ≅ tNat] -> False.
  Proof. intros h; exact (ty_conv_inj whnf_tProd whnf_tNat h). Qed.

End TypeConstructors.
