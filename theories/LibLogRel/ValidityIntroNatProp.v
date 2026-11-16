(** Validity of the natural numbers, for the Prop-valued logical
    relations of D3 and D5, generic over the terms and over the
    relation: in a valid context, ℕ is a valid type at every level
    ([VTyEq_nat_prop]), zero and the successors of valid terms are
    valid ([VTmEq_zero_prop], [VTmEq_succ_prop]), and the code of ℕ is a
    valid term of each universe below the level ([VTmEq_nat_code_prop]);
    the type of the recursor's successor case is valid when its motive
    is ([VTyEq_elimSuccHypTy_prop]), the recursor maps valid arguments
    to valid results ([VTmEq_natElim_prop]), and its β rules are valid
    ([VTmEq_natElim_zero_prop], [VTmEq_natElim_succ_prop]). The
    relation's rules for the universe, ℕ, zero, the successor, the code
    and the recursor, and the reductions of the β rules, are
    hypotheses, which each system proves of its own relation (its
    LogicalRelation/Introductions/Nat.v) and typing; so are the
    validity of Π types, arrows and applications and the closure of
    validity under a reduction on the left (its
    Validity/Introductions/Pi.v and Validity/Expansion.v), and the
    substitution equations of the formers.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Nat.v at commit 9ca549d (natValid,
    natValidU, zeroValid, succValid, natElimCongValid,
    natElimZeroValid, natElimSuccValid). Moved here from D3's
    Validity/Introductions/Nat.v and its copy in MLTTTarget, with the
    terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments GenericProperties
  ValidityProp ValidityStructuralProp ValiditySubstitutionProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws
  SubstLemmas PiLaws WellWeakening.
Import UnscopedNotations.

Section ValidityIntroNatProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{Sort : HasSort term} {FLaws : FormerLaws (Sort := Sort)}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Local Notation tNat := (Nat : term).
  Local Notation tZero := (Zero : term).

  (** The code of ℕ at each level, and the type of the recursor's
      successor case. *)
  Variable code : nat -> term.
  Variable elimSuccHypTy : term -> term.

  Hypothesis Nat_subst : forall σ : nat -> term, tNat[σ] = tNat.
  Hypothesis Zero_subst : forall σ : nat -> term, tZero[σ] = tZero.
  Hypothesis Succ_subst : forall n (σ : nat -> term), (Succ n)[σ] = Succ n[σ].
  Hypothesis code_subst : forall j (σ : nat -> term), (code j)[σ] = code j.
  Hypothesis NatElim_subst : forall P hz hs n (σ : nat -> term),
    (NatElim P hz hs n)[σ] = NatElim P[up_subst_fun σ] hz[σ] hs[σ] n[σ].
  Hypothesis elimSuccHypTy_eq : forall P,
    elimSuccHypTy P = Prod tNat (Prod P (P[Succ (Rel 0) .: ↑ >> ids])⟨↑⟩).
  Hypothesis elimSuccHypTy_subst : forall P (σ : nat -> term),
    (elimSuccHypTy P)[σ] = elimSuccHypTy P[up_subst_fun σ].
  Hypothesis succ_scons_subst : forall P (σ : nat -> term),
    P[Succ (Rel 0) .: ↑ >> ids][σ] = P[Succ (σ 0) .: ↑ >> σ].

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

  (** The relation's rules for the universe, ℕ, zero, the successor,
      the code and the recursor. *)
  Hypothesis ty_U : forall {l Γ j},
    [|- Γ] -> j < l -> RedTyEq l Γ (Sort j) (Sort j).
  Hypothesis ty_nat : forall {l Γ}, [|- Γ] -> RedTyEq l Γ tNat tNat.
  Hypothesis tm_zero : forall {l Γ}, [|- Γ] -> RedTmEq l Γ tZero tZero tNat tNat.
  Hypothesis tm_succ : forall {l Γ n n'},
    RedTmEq l Γ n n' tNat tNat -> RedTmEq l Γ (Succ n) (Succ n') tNat tNat.
  Hypothesis tm_code : forall {l Γ j},
    [|- Γ] -> j < l -> RedTmEq l Γ (code j) (code j) (Sort j) (Sort j).
  Hypothesis tm_natElim : forall {l Γ P Q hz hz' hs hs' n n'},
    [tNat :: Γ |- P] -> [tNat :: Γ |- Q] -> [tNat :: Γ |- P ≅ Q] ->
    (forall m m', RedTmEq l Γ m m' tNat tNat -> RedTyEq l Γ P[m..] Q[m'..]) ->
    RedTmEq l Γ hz hz' P[tZero..] P[tZero..] ->
    RedTyEq l Γ (elimSuccHypTy P) (elimSuccHypTy Q) ->
    RedTmEq l Γ hs hs' (elimSuccHypTy P) (elimSuccHypTy P) ->
    RedTmEq l Γ n n' tNat tNat ->
    RedTmEq l Γ (NatElim P hz hs n) (NatElim Q hz' hs' n') P[n..] P[n..].

  (** The reductions of the β rules. *)
  Variable RedTm : list term -> term -> term -> term -> Type.
  Hypothesis red_natElim_zero : forall {Γ P hz hs},
    [tNat :: Γ |- P] -> [Γ |- hz : P[tZero..]] -> [Γ |- hs : elimSuccHypTy P] ->
    RedTm Γ (NatElim P hz hs tZero) hz P[tZero..].
  Hypothesis red_natElim_succ : forall {Γ P hz hs n},
    [tNat :: Γ |- P] -> [Γ |- hz : P[tZero..]] -> [Γ |- hs : elimSuccHypTy P] ->
    [Γ |- n : tNat] ->
    RedTm Γ (NatElim P hz hs (Succ n)) (App (App hs n) (NatElim P hz hs n)) P[(Succ n)..].

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  (** Π types, arrows and applications are valid, and validity is
      closed under a reduction on the left. *)
  Hypothesis prod_valid : forall {l Γ F F' G G'},
    VTyEq l Γ F F' -> VTyEq l (F :: Γ) G G' -> VTyEq l Γ (Prod F G) (Prod F' G').
  Hypothesis arr_valid : forall {l Γ A A' B B'},
    VTyEq l Γ A A' -> VTyEq l Γ B B' -> VTyEq l Γ (Prod A B⟨↑⟩) (Prod A' B'⟨↑⟩).
  Hypothesis app_valid : forall {l Γ F G t t' u u'},
    VTmEq l Γ t t' (Prod F G) -> VTmEq l Γ u u' F -> VTmEq l Γ (App t u) (App t' u') G[u..].
  Hypothesis red_valid : forall {l Γ t t' u A S},
    VCtx Γ S -> VTmEq l Γ t u A ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited (RedTm Δ t'[σ] t[σ] A[σ])) ->
    VTmEq l Γ t' u A.

  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).
  Local Notation crefl := (VCtx_refl_l_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_trans) (@tm_conv)).
  Local Notation VCtx_wf := (VCtx_wf_prop RedTyEq RedTmEq).
  Local Notation VCtx_scons := (VCtx_scons_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VCtx_up := (VLaws VCtx_up_prop (@tm_wk) (@escape_ty) (@var0)).
  Local Notation singleSubstComm' :=
    (@singleSubstComm' term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).
  Local Notation up_single_subst :=
    (@up_single_subst term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).
  Local Notation shift_one_eq :=
    (@shift_one_eq term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).

  Theorem VTyEq_nat_prop {l Γ} : VCtxOk Γ -> VTyEq l Γ tNat tNat.
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite !Nat_subst; exact (ty_nat wfΔ).
  Qed.

  Theorem VTmEq_zero_prop {l Γ} : VCtxOk Γ -> VTmEq l Γ tZero tZero tNat.
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite !Nat_subst, !Zero_subst; split; [exact (ty_nat wfΔ)|exact (tm_zero wfΔ)].
  Qed.

  Theorem VTmEq_succ_prop {l Γ n n'} :
    VTmEq l Γ n n' tNat -> VTmEq l Γ (Succ n) (Succ n') tNat.
  Proof.
    intros [S [h hn]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (hn _ _ _ hσ) as [hN hnσ].
    rewrite !Succ_subst; repeat rewrite Nat_subst in *.
    split; [exact hN|exact (tm_succ hnσ)].
  Qed.

  Theorem VTmEq_nat_code_prop {l Γ j} :
    VCtxOk Γ -> j < l -> VTmEq l Γ (code j) (code j) (Sort j).
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite !(Sort_subst (FormerLaws := FLaws)), !code_subst.
    split; [exact (ty_U wfΔ hj)|exact (tm_code wfΔ hj)].
  Qed.

  (** The type of the successor case. *)
  Theorem VTyEq_elimSuccHypTy_prop {l Γ P Q} :
    VTyEq l (tNat :: Γ) P Q -> VTyEq l Γ (elimSuccHypTy P) (elimSuccHypTy Q).
  Proof.
    intros hPQ; pose proof hPQ as [S' [h' hPQ']].
    inversion h' as [|Γ0 A0 l0 S S1 h hA hS]; subst.
    rewrite !elimSuccHypTy_eq.
    apply (prod_valid (VTyEq_nat_prop (ex_intro _ S h))), (arr_valid hPQ).
    exists S'; split; [exact h'|]; intros Δ σ σ' hσ.
    destruct (proj1 (hS _ _ _) hσ) as [htl hhd].
    rewrite Nat_subst in hhd.
    assert (hsσ : S' Δ (Succ (σ 0) .: ↑ >> σ) (Succ (σ' 0) .: ↑ >> σ')).
    { apply (VAt VCtx_scons_prop (l := l0) h' h htl); rewrite Nat_subst; exact (tm_succ hhd). }
    rewrite !succ_scons_subst; exact (hPQ' _ _ _ hsσ).
  Qed.

  (** The recursor. *)
  Theorem VTmEq_natElim_prop {l Γ P Q hz hz' hs hs' n n'} :
    VTyEq l (tNat :: Γ) P Q ->
    VTmEq l Γ hz hz' P[tZero..] ->
    VTmEq l Γ hs hs' (elimSuccHypTy P) ->
    VTmEq l Γ n n' tNat ->
    VTmEq l Γ (NatElim P hz hs n) (NatElim Q hz' hs' n') P[n..].
  Proof.
    intros hPQ hhz hhs hn.
    pose proof (VTyEq_elimSuccHypTy_prop hPQ) as hSuc.
    pose proof (VAt VTyEq_subst1_prop (VLaws (VTyEq_refl_l_prop) (@ty_trans) hPQ)
      (VLaws VTmEq_trans_prop hn (VSym VTmEq_sym_prop hn))) as hPn.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hPQ) as [S' h'].
    destruct hn as [S [h hn]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VAt VTyEq_at_prop hPn h _ _ _ hσ)|].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_ty (VAt VTyEq_at_prop hPQ h' _ _ _ hup)) as [[tyP tyQ cPQ]].
    destruct (VAt VTmEq_at_prop hhz h _ _ _ hσ) as [_ hzσ].
    pose proof (VAt VTyEq_at_prop hSuc h _ _ _ hσ) as hSucσ.
    destruct (VAt VTmEq_at_prop hhs h _ _ _ hσ) as [_ hsσ].
    destruct (hn _ _ _ hσ) as [_ hnσ].
    rewrite Nat_subst in tyP, tyQ, cPQ, hnσ.
    rewrite 2!elimSuccHypTy_subst in hSucσ.
    rewrite elimSuccHypTy_subst in hsσ.
    rewrite singleSubstComm', Zero_subst in hzσ.
    rewrite singleSubstComm', !NatElim_subst.
    refine (tm_natElim tyP tyQ cPQ _ hzσ hSucσ hsσ hnσ).
    intros m m' hm; rewrite 2!up_single_subst.
    apply (VAt VTyEq_at_prop hPQ h'), (VAt VCtx_scons_prop (l := l) h' h hσ).
    rewrite Nat_subst; exact hm.
  Qed.

  (** ** The β rules of the recursor *)

  (** The typing of the recursor's arguments under a substitution. *)
  Lemma VTmEq_natElim_ty_prop {l Γ P hz hs S Δ σ σ'} :
    VTyEq l (tNat :: Γ) P P -> VTmEq l Γ hz hz P[tZero..] ->
    VTmEq l Γ hs hs (elimSuccHypTy P) -> VCtx Γ S -> S Δ σ σ' ->
    inhabited ([tNat :: Δ |- P[up_subst_fun σ]] *
      [Δ |- hz[σ] : P[up_subst_fun σ][tZero..]] *
      [Δ |- hs[σ] : elimSuccHypTy P[up_subst_fun σ]]).
  Proof.
    intros hP hhz hhs h hσ; destruct (VTyEq_ctx_prop RedTyEq RedTmEq hP) as [S' h'].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_ty (VAt VTyEq_at_prop hP h' _ _ _ (crefl h' hup))) as [[tyP _ _]].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hhz h _ _ _ hσ))) as [[tyz _ _]].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hhs h _ _ _ hσ))) as [[tys _ _]].
    rewrite Nat_subst in tyP.
    rewrite singleSubstComm', Zero_subst in tyz; rewrite elimSuccHypTy_subst in tys.
    exact (inhabits (tyP, tyz, tys)).
  Qed.

  Theorem VTmEq_natElim_zero_prop {l Γ P hz hs} :
    VTyEq l (tNat :: Γ) P P -> VTmEq l Γ hz hz P[tZero..] ->
    VTmEq l Γ hs hs (elimSuccHypTy P) ->
    VTmEq l Γ (NatElim P hz hs tZero) hz P[tZero..].
  Proof.
    intros hP hhz hhs; destruct (VTmEq_ctx_prop RedTyEq RedTmEq hhz) as [S h].
    apply (red_valid h hhz); intros Δ σ σ' hσ.
    destruct (VTmEq_natElim_ty_prop hP hhz hhs h hσ) as [[[tyP tyz] tys]].
    rewrite singleSubstComm', Zero_subst, NatElim_subst, Zero_subst.
    exact (inhabits (red_natElim_zero tyP tyz tys)).
  Qed.

  Theorem VTmEq_natElim_succ_prop {l Γ P hz hs n} :
    VTyEq l (tNat :: Γ) P P -> VTmEq l Γ hz hz P[tZero..] ->
    VTmEq l Γ hs hs (elimSuccHypTy P) -> VTmEq l Γ n n tNat ->
    VTmEq l Γ (NatElim P hz hs (Succ n)) (App (App hs n) (NatElim P hz hs n)) P[(Succ n)..].
  Proof.
    intros hP hhz hhs hn; destruct (VTmEq_ctx_prop RedTyEq RedTmEq hn) as [S h].
    pose proof hhs as hhs'; rewrite elimSuccHypTy_eq in hhs'.
    pose proof (app_valid hhs' hn) as hsn.
    rewrite (subst_arr (PLaws := PLaws)), succ_scons_subst in hsn.
    replace P[Succ ((n..) 0) .: ↑ >> (n..)] with P[(Succ n)..] in hsn
      by (apply subst_ext; intros [|k]; reflexivity).
    pose proof (app_valid hsn (VTmEq_natElim_prop hP hhz hhs hn)) as happ.
    rewrite shift_one_eq in happ.
    apply (red_valid h happ); intros Δ σ σ' hσ.
    destruct (VTmEq_natElim_ty_prop hP hhz hhs h hσ) as [[[tyP tyz] tys]].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hn h _ _ _ hσ))) as [[tyn _ _]].
    rewrite Nat_subst in tyn.
    rewrite singleSubstComm', Succ_subst, !NatElim_subst, Succ_subst,
      !(App_subst (PiLaws := PLaws)), NatElim_subst.
    exact (inhabits (red_natElim_succ tyP tyz tys tyn)).
  Qed.

End ValidityIntroNatProp.
