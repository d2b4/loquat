(** The validity of the eliminator of D5-Ind's family, generic over the
    terms and over a Prop-valued reducibility relation at numbered
    levels in D5's form ([L], D5's LogRel), over LibLogRel's
    ValidityProp.v: the eliminator at valid parameters, a valid motive,
    valid branches, valid indices and a valid scrutinee is valid at the
    motive's instance at the indices and the scrutinee ([VTmEq_Elim]),
    by Families/LogRelElim.v's [elim_rel] under related substitutions,
    given that the declaration is valid at related parameters and the
    eliminator's judgments that [elim_rel] takes at the substituted
    data ([ElimJudg]), and the validity of that instance. Part (i6d4c)
    of docs/plans/d5-families.md.

    Source: Written here, over LibLogRel's ValidityProp.v ([VCtx],
    [VTyEq], [VTmEq]), Families/ValidityTele.v's [VTele] and
    Families/LogRelElim.v's [elim_rel], as Families/ValidityCon.v is
    over Families/LogRelDeclConRed.v's [con_red].

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  LogRelPreludeProp LogRelPropLaws RedTypeProperties RedTermBaseProperties ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws
  Lifts RawWeakening WellWeakening WellWeakeningLemmas.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws SchemaSubst Congruence LogRelTele
  LogRelInd LogRelIndTm LogRelIndRed IotaEta LogRelDeclTy LogRelElim ValidityTele.
Import UnscopedNotations.

Section ValidityElim.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term} {red : term -> term -> Set}
  {isLift : term -> bool}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  (Σ : fsig term).

(** The reducibility relation, its irrelevance, its laws, and the rules
    that Families/LogRelElim.v's [elim_rel] takes. *)
Variable L : nat -> RedRel term.

Hypothesis L_equiv : forall l Γ A B R R', L l Γ A B R -> RelEquiv R R' -> L l Γ A B R'.
Hypothesis L_irr : forall l l' Γ A B B' R R', L l Γ A B R -> L l' Γ A B' R' -> RelEquiv R R'.

Local Notation RedTyEq := (RedTyEqL L).
Local Notation RedTmEq := (RedTmEqL L).

Context {RL : RedRelLaws RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').
Hypothesis tm_lam : forall {l Γ F G A A'} {t u : term},
  RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- A'] -> [Γ |- F ≅ A] -> [Γ |- F ≅ A'] ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  RedTmEq l Γ (Lam A t) (Lam A' u) (Prod F G) (Prod F G).
Hypothesis tm_beta : forall {l Γ F G A} {t u : term},
  RedTyEq l Γ (Prod F G) (Prod F G) -> [Γ |- A] -> [Γ |- F ≅ A] ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]) ->
  forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
  RedTmEq l Δ (App (Lam A t)⟨ρ⟩ a) u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)].
Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].
Hypothesis tm_neu : forall {l Γ A n n'}, RedTyEq l Γ A A -> isLift n = false -> isLift n' = false ->
  [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] -> RedTmEq l Γ n n' A A.
Hypothesis isLift_Elim : forall d ps P bs is t, isLift (Elim d ps P bs is t) = false.

Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

(** The family [d], declared by [D], at the level [l], with motives
    into the universe at [um]. *)
Variables (l um d : nat) (D : decl term).

Local Notation np := (length (d_pars D)).

Hypothesis hD : nth_error Σ d = Some D.
Hypothesis ind_rel : forall Δ A B (IA : IndRedTy Σ Δ A B) RI RA RD,
  IndRedAdequate IA RI RA RD (L l) -> L l Δ A B (IndRedTmEqTop IA RI RA RD).
Hypothesis scIdx : tele_scoped np (d_idx D).
Hypothesis tm_el : forall Δ t t', [|- Δ] ->
  RedTmEq l Δ t t' (Sort um) (Sort um) -> RedTyEq l Δ (El t) (El t').
Hypothesis hcS : forall k c, nth_error (d_ctors D) k = Some c -> ctor_scoped np c.
Hypothesis recLenS : forall k c r o ix, nth_error (d_ctors D) k = Some c ->
  nth_error (c_recs c) r = Some (o, ix) -> length ix = length (d_idx D).

(** * The eliminator's judgments *)

(** The eliminator's judgments at the parameters [psL] and [psR], the
    motives [PL] and [PR] and the branches [bsL] and [bsR] of [Δ] that
    [elim_rel] takes, in every weakening of [Δ]: the parameters'
    reflexivity, neutral conversion at the family, a constructor's
    conversion to its η-expansion, the eliminations' typing and neutral
    conversion at neutrals, their reductions along their scrutinees'
    and by the ι-rule. *)
Section Judg.

Variables (Δ : list term) (psL psR : list term) (PL PR : term) (bsL bsR : list term).

Local Notation RI := (teleRel L l (Γ := Δ) (d_idx D) psL psR).
Local Notation IndAt ρ is := (Ind d (map (ren1 ρ) psL) is).
Local Notation ElimL ρ is n := (Elim d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) is n).
Local Notation ElimR ρ is n := (Elim d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) is n).
Local Notation conEta ρ k c xs ys :=
  (Con d k (map (ren1 ρ) psL) (eta_args (map (ren1 ρ) psL) c (xs ++ ys))).

Record ElimJudg : Type := {
  ej_parsRefl Δ' (ρ : Δ' ≤ Δ) : [|- Δ'] ->
    tele_conv Δ' nil (map (ren1 ρ) psL) (map (ren1 ρ) psL) (d_pars D) ;
  ej_neConv Δ' (ρ : Δ' ≤ Δ) is n n' : [Δ' |- n ~ n' : IndAt ρ is] ->
    [Δ' |- n ≅ n' : IndAt ρ is] ;
  ej_conEtaTy Δ' (ρ : Δ' ≤ Δ) is k c ps xs ys : [|- Δ'] ->
    nth_error (d_ctors D) k = Some c -> tele_conv Δ' nil ps (map (ren1 ρ) psL) (d_pars D) ->
    length xs = length (c_args c) -> length ys = length (c_recs c) ->
    [Δ' |- Con d k ps (xs ++ ys) : IndAt ρ is] -> [Δ' |- conEta ρ k c xs ys : IndAt ρ is] ;
  ej_conEtaConv Δ' (ρ : Δ' ≤ Δ) is k c ps xs ys : [|- Δ'] ->
    nth_error (d_ctors D) k = Some c -> tele_conv Δ' nil ps (map (ren1 ρ) psL) (d_pars D) ->
    length xs = length (c_args c) -> length ys = length (c_recs c) ->
    [Δ' |- Con d k ps (xs ++ ys) : IndAt ρ is] ->
    [Δ' |- Con d k ps (xs ++ ys) ≅ conEta ρ k c xs ys : IndAt ρ is] ;
  ej_elimNeTyL Δ' (ρ : Δ' ≤ Δ) is n : [|- Δ'] -> length is = length (d_idx D) ->
    [Δ' |- n : IndAt ρ is] -> [Δ' |- ElimL ρ is n : motive_at PL⟨ρ⟩ is n] ;
  ej_elimNeTyR Δ' (ρ : Δ' ≤ Δ) is is' n n' : [|- Δ'] -> PreRel RI ρ is is' ->
    length is = length (d_idx D) -> [Δ' |- n ≅ n' : IndAt ρ is] ->
    [Δ' |- n' : IndAt ρ is] -> [Δ' |- ElimR ρ is' n' : motive_at PL⟨ρ⟩ is n] ;
  ej_elimNeConv Δ' (ρ : Δ' ≤ Δ) is is' n n' : [|- Δ'] -> PreRel RI ρ is is' ->
    length is = length (d_idx D) -> [Δ' |- n ~ n' : IndAt ρ is] ->
    [Δ' |- ElimL ρ is n ~ ElimR ρ is' n' : motive_at PL⟨ρ⟩ is n] ;
  ej_elimRedL Δ' (ρ : Δ' ≤ Δ) is t nf : [|- Δ'] -> length is = length (d_idx D) ->
    [Δ' |- t :⤳*: nf : IndAt ρ is] ->
    [Δ' |- ElimL ρ is t ⤳* ElimL ρ is nf : motive_at PL⟨ρ⟩ is t] ;
  ej_elimRedR Δ' (ρ : Δ' ≤ Δ) is is' t u nfL nfR : [|- Δ'] -> PreRel RI ρ is is' ->
    length is = length (d_idx D) -> [Δ' |- t :⤳*: nfL : IndAt ρ is] ->
    [Δ' |- u :⤳*: nfR : IndAt ρ is] -> [Δ' |- nfL ≅ nfR : IndAt ρ is] ->
    [Δ' |- ElimR ρ is' u ⤳* ElimR ρ is' nfR : motive_at PL⟨ρ⟩ is t] ;
  ej_iotaL Δ' (ρ : Δ' ≤ Δ) is k c ps xs ys : [|- Δ'] ->
    nth_error (d_ctors D) k = Some c -> length is = length (d_idx D) ->
    [Δ' |- Con d k ps (xs ++ ys) : IndAt ρ is] ->
    [Δ' |- ElimL ρ is (Con d k ps (xs ++ ys)) ⤳*
      iota_eta d (map (ren1 ρ) psL) PL⟨ρ⟩ (map (ren1 ρ) bsL) k c (xs ++ ys) :
      motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))] ;
  ej_iotaR Δ' (ρ : Δ' ≤ Δ) is is' k c ps ps' xs xs' ys ys' : [|- Δ'] ->
    nth_error (d_ctors D) k = Some c -> PreRel RI ρ is is' -> length is = length (d_idx D) ->
    [Δ' |- Con d k ps (xs ++ ys) : IndAt ρ is] ->
    [Δ' |- Con d k ps (xs ++ ys) ≅ Con d k ps' (xs' ++ ys') : IndAt ρ is] ->
    [Δ' |- ElimR ρ is' (Con d k ps' (xs' ++ ys')) ⤳*
      iota_eta d (map (ren1 ρ) psR) PR⟨ρ⟩ (map (ren1 ρ) bsR) k c (xs' ++ ys') :
      motive_at PL⟨ρ⟩ is (Con d k ps (xs ++ ys))] }.

End Judg.

(** * Renaming the branches *)

(** A renaming of a branch is the branch of the renamed list, and of
    its type the type at the renamed parameters and motive. *)
Lemma nth_ren (ξ : nat -> nat) i ts : i < length ts ->
  ren1 ξ (nth i ts fam_dflt) = nth i (map (ren1 ξ) ts) fam_dflt.
Proof.
  intros hi; rewrite ren_as_subst, nth_subst by exact hi.
  f_equal; apply map_ext; intros u; symmetry; apply ren_as_subst.
Qed.

Lemma branch_ty_ren (ξ : nat -> nat) ps P k c : length ps = np -> ctor_scoped np c ->
  ren1 ξ (branch_ty d D ps P k c) = branch_ty d D (map (ren1 ξ) ps) (ren1 ξ P) k c.
Proof.
  intros hp hc; rewrite ren_as_subst, branch_ty_subst by assumption.
  rewrite <- ren_as_subst; f_equal; apply map_ext; intros u; symmetry; apply ren_as_subst.
Qed.

(** The same, at a weakening. *)
Lemma nth_wk {Δ Δ'} (ρ : Δ' ≤ Δ) i ts : i < length ts ->
  (nth i ts fam_dflt)⟨ρ⟩ = nth i (map (ren1 ρ) ts) fam_dflt.
Proof. exact (nth_ren ρ i ts). Qed.

Lemma branch_ty_wk {Δ Δ'} (ρ : Δ' ≤ Δ) ps P k c : length ps = np -> ctor_scoped np c ->
  (branch_ty d D ps P k c)⟨ρ⟩ = branch_ty d D (map (ren1 ρ) ps) P⟨ρ⟩ k c.
Proof. exact (branch_ty_ren ρ ps P k c). Qed.

(** * The eliminator *)

(** The eliminator at valid parameters, a valid motive, valid branches,
    valid indices and a valid scrutinee is valid at the motive's
    instance at the indices and the scrutinee, given the validity of
    that instance. *)
Theorem VTmEq_Elim Γ ps ps' P P' bs bs' is is' t t' :
  length ps = np -> length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
  length is = length (d_idx D) ->
  (forall Δ psL psR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     DeclValid L l Δ d D psL psR) ->
  (forall Δ psL psR PL PR bsL bsR, [|- Δ] -> PreRel (parRel L l (Γ := Δ) D) wk_id psL psR ->
     RedTmEq l Δ PL PR (motive_ty d D psL um) (motive_ty d D psL um) ->
     (forall Δ' (ρ : Δ' ≤ Δ) k c, [|- Δ'] -> nth_error (d_ctors D) k = Some c ->
       RedTmEq l Δ' (nth k (map (ren1 ρ) bsL) fam_dflt) (nth k (map (ren1 ρ) bsR) fam_dflt)
         (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c)
         (branch_ty d D (map (ren1 ρ) psL) PL⟨ρ⟩ k c)) ->
     ElimJudg Δ psL psR PL PR bsL bsR) ->
  VTele L l Γ (d_pars D) nil nil ps ps' ->
  VTmEq l Γ P P' (motive_ty d D ps um) ->
  (forall k c, nth_error (d_ctors D) k = Some c ->
     VTmEq l Γ (nth k bs fam_dflt) (nth k bs' fam_dflt) (branch_ty d D ps P k c)) ->
  VTele L l Γ (d_idx D) ps ps' is is' ->
  VTmEq l Γ t t' (Ind d ps is) ->
  VTyEq l Γ (motive_at P is t) (motive_at P is t) ->
  VTmEq l Γ (Elim d ps P bs is t) (Elim d ps' P' bs' is' t') (motive_at P is t).
Proof.
  intros lenP lenB lenB' lenI hDV hJ (S1 & hS1 & hp) (S2 & hS2 & hP) hB (S3 & hS3 & hi)
    (S4 & hS4 & ht) (S5 & hS5 & hA).
  exists S1; split; [exact hS1|]; intros Δ σ σ' hσ.
  destruct (VCtx_wf_prop _ _ hS1 hσ) as [wfΔ].
  assert (tr : forall S, VCtx RedTyEq RedTmEq Γ S -> S Δ σ σ')
    by (intros S hS; exact (proj1 (VCtx_irrel_prop _ _ hS1 hS Δ σ σ') hσ)).
  split; [exact (hA Δ σ σ' (tr _ hS5))|].
  pose proof (hp Δ σ σ' hσ) as hpp.
  pose proof (PreRel_length _ _ _ _ hpp) as eP; rewrite !length_map in eP.
  pose proof (proj2 (hP Δ σ σ' (tr _ hS2))) as hmot.
  rewrite motive_ty_subst in hmot by first [exact lenP | exact scIdx].
  pose proof (hi Δ σ σ' (tr _ hS3)) as hii.
  pose proof (proj2 (ht Δ σ σ' (tr _ hS4))) as htt.
  rewrite Ind_subst in htt.
  (* The branches, related in every weakening. *)
  assert (hbs : forall Δ' (ρ : Δ' ≤ Δ) k c, [|- Δ'] -> nth_error (d_ctors D) k = Some c ->
    RedTmEq l Δ' (nth k (map (ren1 ρ) (map (subst1 σ) bs)) fam_dflt)
      (nth k (map (ren1 ρ) (map (subst1 σ') bs')) fam_dflt)
      (branch_ty d D (map (ren1 ρ) (map (subst1 σ) ps)) P[σ]⟨ρ⟩ k c)
      (branch_ty d D (map (ren1 ρ) (map (subst1 σ) ps)) P[σ]⟨ρ⟩ k c)).
  { intros Δ' ρ k c wfΔ' hc.
    assert (hk : k < length (d_ctors D)) by (apply nth_error_Some; congruence).
    destruct (hB k c hc) as (S6 & hS6 & hb).
    pose proof (rr_tm_wk ρ wfΔ' (proj2 (hb Δ σ σ' (tr _ hS6)))) as h.
    rewrite (branch_ty_subst d D ps P k c σ lenP (hcS k c hc)), !nth_subst in h
      by (rewrite ?lenB, ?lenB'; exact hk).
    rewrite branch_ty_wk, !nth_wk in h
      by (rewrite ?length_map, ?lenB, ?lenB'; first [exact hk | exact (hcS k c hc) | lia]).
    exact h. }
  pose proof (elim_rel Σ L L_equiv L_irr (@ty_prod) (@tm_lam) (@tm_beta) (@tm_app) (@tm_neu)
    isLift_Elim l um Δ d D _ _ hD (hDV Δ _ _ wfΔ hpp) ind_rel scIdx tm_el
    ltac:(rewrite length_map; exact lenP) ltac:(rewrite length_map; lia) hcS recLenS
    P[σ] P'[σ'] (map (subst1 σ) bs) (map (subst1 σ') bs') hmot hbs) as hE.
  destruct (hJ Δ _ _ _ _ _ _ wfΔ hpp hmot hbs) as [j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11].
  pose proof (hE j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 Δ wk_id _ _ t[σ] t'[σ'] wfΔ hii
    ltac:(rewrite length_map; exact lenI) ltac:(rewrite map_wk_id; exact htt)) as h.
  rewrite !map_wk_id, !wk_id_ren_on in h.
  rewrite !Elim_subst, motive_at_subst; exact h.
Qed.

End ValidityElim.
