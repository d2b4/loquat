(** Validity of pairs, for the Prop-valued logical relations of D3 and
    D5, generic over the terms and over the relation: pairs of valid
    components, annotated by types valid-convertible to the Σ type's
    parts, are valid ([VTmEq_pair_prop]), and so are the β rules of the
    projections ([VTmEq_fst_beta_prop], [VTmEq_snd_beta_prop]). The
    relation's rules for Σ types and pairs, the expansion of a
    projection of a pair, the validity of Σ types, and the laws of
    ValidityProp, ValidityStructuralProp and ValiditySubstitutionProp
    that the proofs read, are hypotheses, which each system proves of
    its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (pairFstValid, pairSndValid, pairCongValid). Moved here from D3's
    Validity/Introductions/SigmaPair.v and its copy in MLTTTarget, with
    the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments GenericProperties
  ValidityProp ValidityStructuralProp ValiditySubstitutionProp ValidityIntroPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws SubstLemmas PiLaws
  SigIdLaws RawWeakening WellWeakening.
Import UnscopedNotations.

Section ValidityIntroSigmaPairProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst) (Snd := Snd)
      (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws of ValidityProp, ValidityStructuralProp and
      ValiditySubstitutionProp that the proofs read. *)
  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis ty_trans : forall {l l' Γ A B C},
    RedTyEq l Γ A B -> RedTyEq l' Γ B C -> RedTyEq l Γ A C.
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'.

  (** Σ types are valid, and the relation's rules for Σ types, pairs
      and the expansion of a projection of a pair. *)
  Hypothesis sig_valid : forall {l Γ F F' G G'},
    VTyEq RedTyEq RedTmEq l Γ F F' -> VTyEq RedTyEq RedTmEq l (F :: Γ) G G' ->
    VTyEq RedTyEq RedTmEq l Γ (Sig F G) (Sig F' G').
  Hypothesis ty_sig : forall {l Γ F F' G G'}, [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
    RedTyEq l Γ (Sig F G) (Sig F' G').
  Hypothesis tm_pair : forall {l Γ A A' B B' a a' b b'},
    RedTyEq l Γ (Sig A B) (Sig A' B') -> RedTmEq l Γ a a' A A ->
    RedTmEq l Γ b b' B[a..] B[a..] ->
    RedTmEq l Γ (Pair A B a b) (Pair A' B' a' b') (Sig A B) (Sig A B).
  Hypothesis tm_fst_beta : forall {l Γ A B a a' b},
    [Γ |- A] -> [A :: Γ |- B] -> [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ |- a' : A] ->
    RedTmEq l Γ a a' A A -> RedTmEq l Γ (Fst (Pair A B a b)) a' A A.
  Hypothesis tm_snd_beta : forall {l Γ A B a b b'},
    [Γ |- A] -> [A :: Γ |- B] -> [Γ |- a : A] -> [Γ |- b : B[a..]] ->
    [Γ |- b' : B[(Fst (Pair A B a b))..]] ->
    RedTmEq l Γ b b' B[(Fst (Pair A B a b))..] B[(Fst (Pair A B a b))..] ->
    RedTmEq l Γ (Snd (Pair A B a b)) b' B[(Fst (Pair A B a b))..] B[(Fst (Pair A B a b))..].

  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).
  Local Notation crefl := (VCtx_refl_l_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_trans) (@tm_conv)).
  Local Notation VCtx_wf := (VCtx_wf_prop RedTyEq RedTmEq).
  Local Notation VCtx_wk := (VCtx_wk_prop RedTyEq RedTmEq (@tm_wk)).
  Local Notation VCtx_scons := (VCtx_scons_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VCtx_up := (VLaws VCtx_up_prop (@tm_wk) (@escape_ty) (@var0)).
  Local Notation Sig_subst' := (Sig_subst (SigIdLaws := SILaws)).
  Local Notation Pair_subst' := (Pair_subst (SigIdLaws := SILaws)).
  Local Notation Fst_subst' := (Fst_subst (SigIdLaws := SILaws)).
  Local Notation Snd_subst' := (Snd_subst (SigIdLaws := SILaws)).
  Local Notation singleSubstComm' :=
    (@singleSubstComm' term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).

  Local Notation VTrans X := (VLaws X (@ty_trans)).
  Local Notation singleSubstComm :=
    (@singleSubstComm term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).
  Local Notation up_single_subst :=
    (@up_single_subst term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).
  Local Notation up_subst_fun_subst :=
    (up_subst_fun_subst (PLaws := PLaws) subst_fun up_ren_fun up_subst_fun).
  Local Notation subst_pair' := (subst_pair (SILaws := SILaws) subst_fun up_ren_fun up_subst_fun).
  Local Notation subst_wk := subst_wk_prop.
  Local Notation up_subst_scons_wk := (up_subst_scons_wk_prop (PLaws := PLaws)).

  (** ** Pairs *)

  Theorem VTmEq_pair_prop {l Γ A A' A'' B B' B'' a a' b b'} :
    VTyEq l Γ A A' -> VTyEq l Γ A A'' -> VTyEq l (A :: Γ) B B' -> VTyEq l (A :: Γ) B B'' ->
    VTmEq l Γ a a' A -> VTmEq l Γ b b' B[a..] ->
    VTmEq l Γ (Pair A' B' a b) (Pair A'' B'' a' b') (Sig A B).
  Proof.
    intros hA' hA'' hB' hB'' ha hb.
    pose proof (VTrans VTyEq_trans_prop (VSym VTyEq_sym_prop hA') hA'') as hA'A''.
    pose proof (VTrans VTyEq_trans_prop (VSym VTyEq_sym_prop hB') hB'') as hB'B''.
    pose proof (sig_valid hA' hB') as hΣ'.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hB') as [S' h'].
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hA') as [S h]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    pose proof (crefl h hσ) as hσσ.
    split; [exact (VAt VTyEq_at_prop (VTrans VTyEq_refl_l_prop hΣ') h _ _ _ hσ)|].
    (* The pair's own Σ types are reducibly convertible. *)
    assert (hΣ : RedTyEq l Δ (Sig A'[σ] B'[Rel 0 .: σ >> ren1 ↑])
      (Sig A''[σ'] B''[Rel 0 .: σ' >> ren1 ↑])).
    { apply (ty_sig wfΔ).
      - intros Δ' ρ wfΔ'; rewrite 2!(subst_wk ρ).
        exact (VAt VTyEq_at_prop hA'A'' h _ _ _ (VCtx_wk ρ h wfΔ' hσ)).
      - intros Δ' x y ρ wfΔ' hxy.
        pose proof (VCtx_wk ρ h wfΔ' hσσ) as hσρ.
        pose proof (VAt VTyEq_at_prop hA' h _ _ _ hσρ) as hAA'ρ.
        rewrite (subst_wk ρ) in hxy; rewrite 2!(up_subst_scons_wk ρ).
        exact (VAt VTyEq_at_prop hB'B'' h' _ _ _
          (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) (tm_conv hAA'ρ hxy))). }
    destruct (VAt VTmEq_at_prop ha h _ _ _ hσ) as [_ haσ].
    destruct (VAt VTmEq_at_prop ha h _ _ _ hσσ) as [_ haσσ].
    destruct (VAt VTmEq_at_prop hb h _ _ _ hσ) as [_ hbσ].
    pose proof (VAt VTyEq_at_prop (VSym VTyEq_sym_prop hA') h _ _ _ hσσ) as hA'A.
    pose proof (VAt VTyEq_at_prop (VSym VTyEq_sym_prop hB') h' _ _ _
      (VCtx_scons h' h hσσ (tm_trans haσσ (tm_sym haσσ)))) as hB'B.
    rewrite singleSubstComm in hbσ.
    pose proof (tm_conv hB'B hbσ) as hbσ'.
    rewrite 2!Pair_subst'.
    apply (tm_conv (l' := l) (VAt VTyEq_at_prop hΣ' h _ _ _ hσσ)).
    rewrite Sig_subst'.
    apply (tm_pair hΣ (tm_conv hA'A haσ)).
    rewrite up_subst_fun_subst, up_single_subst.
    exact hbσ'.
  Qed.

  (** ** β rules of the projections *)

  Theorem VTmEq_fst_beta_prop {l Γ A B a b} :
    VTyEq l (A :: Γ) B B -> VTmEq l Γ a a A -> VTmEq l Γ b b B[a..] ->
    VTmEq l Γ (Fst (Pair A B a b)) a A.
  Proof.
    intros hB ha hb.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hB) as [S' h'].
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VAt VTmEq_at_prop ha h _ _ _ hσ) as [hAσ haσ].
    split; [exact hAσ|].
    pose proof (crefl h hσ) as hσσ.
    destruct (VCtx_up h' h hσσ) as [_ hup].
    destruct (escape_ty (VAt VTyEq_at_prop hB h' _ _ _ hup)) as [[tyB _ _]].
    destruct (escape_ty (proj1 (VAt VTmEq_at_prop ha h _ _ _ hσσ))) as [[tyA _ _]].
    destruct (escape_tm haσ) as [[tya tya' _]].
    destruct (VAt VTmEq_at_prop hb h _ _ _ hσσ) as [_ hbσ].
    destruct (escape_tm hbσ) as [[tyb _ _]].
    rewrite singleSubstComm' in tyb.
    rewrite Fst_subst', subst_pair'.
    exact (tm_fst_beta tyA tyB tya tyb tya' haσ).
  Qed.

  Theorem VTmEq_snd_beta_prop {l Γ A B a b} :
    VTyEq l (A :: Γ) B B -> VTmEq l Γ a a A -> VTmEq l Γ b b B[a..] ->
    VTmEq l Γ (Snd (Pair A B a b)) b B[(Fst (Pair A B a b))..].
  Proof.
    intros hB ha hb.
    pose proof (VTrans VTmEq_conv_prop
      (VAt VTyEq_subst1_prop hB (VTmEq_fst_beta_prop hB ha hb)) hb) as hb'.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hB) as [S' h'].
    destruct hb' as [S [h hb'σ]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hb'σ _ _ _ hσ) as [hTσ hbσ].
    split; [exact hTσ|].
    pose proof (crefl h hσ) as hσσ.
    destruct (VCtx_up h' h hσσ) as [_ hup].
    destruct (escape_ty (VAt VTyEq_at_prop hB h' _ _ _ hup)) as [[tyB _ _]].
    destruct (VAt VTmEq_at_prop ha h _ _ _ hσσ) as [hAσ haσ].
    destruct (escape_ty hAσ) as [[tyA _ _]].
    destruct (escape_tm haσ) as [[tya _ _]].
    destruct (VAt VTmEq_at_prop hb h _ _ _ hσσ) as [_ hbσσ].
    destruct (escape_tm hbσσ) as [[tyb _ _]].
    destruct (escape_tm hbσ) as [[_ tyb' _]].
    rewrite singleSubstComm' in tyb, tyb', hbσ; rewrite singleSubstComm'.
    rewrite Fst_subst', subst_pair' in tyb', hbσ; rewrite Snd_subst', Fst_subst', subst_pair'.
    exact (tm_snd_beta tyA tyB tya tyb tyb' hbσ).
  Qed.

End ValidityIntroSigmaPairProp.
