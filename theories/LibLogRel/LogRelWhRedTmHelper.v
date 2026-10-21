(** Access to the weak-head normal forms of the reducibility of terms
    at Π, Σ, identity types and natural numbers, for the logical
    relation of the systems built from LogRel-Coq that have Σ and
    identity types, generic over the terms. The facts of weak-head
    normal forms it uses are the classes WhRedLaws
    (LibLogRel.GenericDeterminism) and WhTermLaws, written here, of
    which each system's LogicalRelation/Definition/Helper.v gives an
    instance.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Definition/Pi.v, Sig.v, Id.v, Nat.v and
    Helper.v at commit 9ca549d: whred, whredL and whredR of PiRedTmEq,
    whnf, whred, whredL and whredR of SigRedTmEq, whnfL, whnfR, whredL
    and whredR of IdRedTmEq and NatRedTmEq, and the instances of
    WhRedTm and WhRedTmRel built from them. Moved here from the copies
    of those files, and of HelperSigId.v, in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term
    formers found by instance resolution (LibLogRel.TermFormers), the
    normal-form constructors replaced by the fields of WhRedLaws and
    WhTermLaws.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.ConvNeuBaseProperties,
    LibLogRel.GenericDeterminism, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelNe, LibLogRel.LogRelPoly, LibLogRel.LogRelPi,
    LibLogRel.LogRelNat, LibLogRel.LogRelSig, LibLogRel.LogRelId,
    LibLogRel.LogRelHelper, LibLogRel.LogRelHelperId,
    LibLogRel.AutoSubst, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Tactics TermFormers JudgmentNotations GenericJudgments
  ConvNeuBaseProperties GenericDeterminism LogRelPrelude LogRelNe LogRelPoly
  LogRelPi LogRelNat LogRelSig LogRelId LogRelHelper LogRelHelperId.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.

Set Universe Polymorphism.

(** ** Weak-head normal terms at the formers *)

(** Functions, pairs, reflexivity, zero and successors are weak-head
    normal forms. *)

Class WhTermLaws {term : Set} (whnf : term -> Type)
  `{Lam : HasLam term} `{Zero : HasZero term} `{Succ : HasSucc term}
  `{Pair : HasPair term} `{Refl : HasRefl term} := {
  whnf_Lam {A t} : whnf (Lam A t) ;
  whnf_Zero : whnf Zero ;
  whnf_Succ {n} : whnf (Succ n) ;
  whnf_Pair {A B a b} : whnf (Pair A B a b) ;
  whnf_Refl {A x} : whnf (Refl A x) ;
}.

Section WhRedTmHelper.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {whnf whne : term -> Type} {red : term -> term -> Set}
    `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}.

  (** Neutrals are weak-head normal forms, on either side. *)

  Definition NeNf_whnfL {Γ : list term} {A k l : term}
    (h : [Γ |- k ~ l : A]) : whnf k :=
    whnf_of_whne (convneu_whne h).

  Definition NeNf_whnfR {Γ : list term} {A k l : term}
    (h : [Γ |- k ~ l : A]) : whnf l :=
    whnf_of_whne (convneu_whne (PER_Symmetric (PER := convneu_equiv) _ _ h)).

  (** *** Π types *)

  Definition isLRFun_whnf {Γ : list term} {A B t : term}
    {ΠA : PiRedTyPack (Prod := Prod) Γ A B} :
    isLRFun (Lam := Lam) ΠA t -> whnf t.
  Proof.
    intros [|?]; [exact whnf_Lam | now eapply NeNf_whnfL].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition PiRedTm_whred {Γ : list term} {A B t : term}
    {ΠA : PiRedTyPack (Prod := Prod) Γ A B}
    (h : PiRedTm (Lam := Lam) ΠA t) :
    TermRedWhnf whnf Γ (PiRedTyPack.outTy ΠA) t :=
    {| tmred_whnf_red := PiRedTmEq.red h ;
       tmred_whnf_whnf := isLRFun_whnf (PiRedTmEq.isfun h) |}.

  Definition PiRedTmEq_whredL {Γ : list term} {A B t u : term}
    {ΠA : PiRedTyPack (Prod := Prod) Γ A B}
    (h : PiRedTmEq (Lam := Lam) (App := App) ΠA t u) :
    TermRedWhnf whnf Γ (PiRedTyPack.outTy ΠA) t :=
    PiRedTm_whred (PiRedTmEq.redL h).

  Definition PiRedTmEq_whredR {Γ : list term} {A B t u : term}
    {ΠA : PiRedTyPack (Prod := Prod) Γ A B}
    (h : PiRedTmEq (Lam := Lam) (App := App) ΠA t u) :
    TermRedWhnf whnf Γ (PiRedTyPack.outTy ΠA) u :=
    PiRedTm_whred (PiRedTmEq.redR h).

  Definition PiRedTmWhRed {Γ l A B} (ΠA : PiRedTy Γ l A B) :
    WhRedTm (whnf := whnf) Γ (outTyL ΠA) (PiRedTm (Lam := Lam) ΠA) :=
    fun t => PiRedTm_whred.

  Definition PiRedTmWhRedRel {Γ l A B} (ΠA : PiRedTy Γ l A B) :
    WhRedTmRel (whnf := whnf) Γ (outTyL ΠA) (PiRedTmEq (Lam := Lam) (App := App) ΠA) :=
    {| whredtmL := fun t u Rtu => PiRedTmEq_whredL Rtu ;
       whredtmR := fun t u Rtu => PiRedTmEq_whredR Rtu ;
       whredtm_conv := fun t u h => PiRedTmEq.eq h |}.

  (** *** Σ types *)

  Definition isLRPair_whnf {Γ : list term} {A B t : term}
    {ΣA : SigRedTyPack (Sig := Sig) Γ A B} :
    isLRPair (Pair := Pair) ΣA t -> whnf t.
  Proof.
    intros [|?]; [exact whnf_Pair | now eapply NeNf_whnfL].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition SigRedTm_whred {Γ : list term} {A B t : term}
    {ΣA : SigRedTyPack (Sig := Sig) Γ A B}
    (h : SigRedTm (Pair := Pair) ΣA t) :
    TermRedWhnf whnf Γ (SigRedTyPack.outTy ΣA) t :=
    {| tmred_whnf_red := SigRedTmEq.red h ;
       tmred_whnf_whnf := isLRPair_whnf (SigRedTmEq.ispair h) |}.

  Definition SigRedTmEq_whredL {Γ : list term} {A B t u : term}
    {ΣA : SigRedTyPack (Sig := Sig) Γ A B}
    (h : SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd) ΣA t u) :
    TermRedWhnf whnf Γ (SigRedTyPack.outTy ΣA) t :=
    SigRedTm_whred (SigRedTmEq.redL h).

  Definition SigRedTmEq_whredR {Γ : list term} {A B t u : term}
    {ΣA : SigRedTyPack (Sig := Sig) Γ A B}
    (h : SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd) ΣA t u) :
    TermRedWhnf whnf Γ (SigRedTyPack.outTy ΣA) u :=
    SigRedTm_whred (SigRedTmEq.redR h).

  Definition SigRedTmWhRed {Γ l A B} (ΣA : SigRedTy Γ l A B) :
    WhRedTm (whnf := whnf) Γ (outTyL ΣA) (SigRedTm (Pair := Pair) ΣA) :=
    fun t => SigRedTm_whred.

  Definition SigRedTmWhRedRel {Γ l A B} (ΣA : SigRedTy Γ l A B) :
    WhRedTmRel (whnf := whnf) Γ (outTyL ΣA)
      (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd) ΣA) :=
    {| whredtmL := fun t u Rtu => SigRedTmEq_whredL Rtu ;
       whredtmR := fun t u Rtu => SigRedTmEq_whredR Rtu ;
       whredtm_conv := fun t u h => SigRedTmEq.eq h |}.

  (** *** Identity types *)

  Definition IdPropEq_whnfL {Γ : list term} {A B t u : term}
    {IA : IdRedTyPack.IdRedTyPack (Id := Id) Γ A B} :
    LogRelId.IdRedTmEq.IdPropEq (Refl := Refl) IA t u -> whnf t.
  Proof.
    intros [|?? []]; [exact whnf_Refl | now eapply NeNf_whnfL].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition IdPropEq_whnfR {Γ : list term} {A B t u : term}
    {IA : IdRedTyPack.IdRedTyPack (Id := Id) Γ A B} :
    LogRelId.IdRedTmEq.IdPropEq (Refl := Refl) IA t u -> whnf u.
  Proof.
    intros [|?? []]; [exact whnf_Refl | now eapply NeNf_whnfR].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition IdRedTmEq_whredL {Γ : list term} {A B t u : term}
    {IA : IdRedTyPack.IdRedTyPack (Id := Id) Γ A B}
    (h : LogRelId.IdRedTmEq.IdRedTmEq (Refl := Refl) IA t u) :
    TermRedWhnf whnf Γ (IdRedTyPack.outTy IA) t :=
    {| tmred_whnf_red := LogRelId.IdRedTmEq.redL h ;
       tmred_whnf_whnf := IdPropEq_whnfL (LogRelId.IdRedTmEq.prop h) |}.

  Definition IdRedTmEq_whredR {Γ : list term} {A B t u : term}
    {IA : IdRedTyPack.IdRedTyPack (Id := Id) Γ A B}
    (h : LogRelId.IdRedTmEq.IdRedTmEq (Refl := Refl) IA t u) :
    TermRedWhnf whnf Γ (IdRedTyPack.outTy IA) u :=
    {| tmred_whnf_red := LogRelId.IdRedTmEq.redR h ;
       tmred_whnf_whnf := IdPropEq_whnfR (LogRelId.IdRedTmEq.prop h) |}.

  Definition IdRedTmWhRedRel {Γ l A B} (IA : IdRedTy.IdRedTy Γ l A B) :
    WhRedTmRel (whnf := whnf) Γ (IdRedTyPack.outTy (IdRedTy.toPack IA))
      (IdRedTy.IdRedTmEq IA) :=
    {| whredtmL := fun t u Rtu => IdRedTmEq_whredL Rtu ;
       whredtmR := fun t u Rtu => IdRedTmEq_whredR Rtu ;
       whredtm_conv := fun t u h => LogRelId.IdRedTmEq.eq h |}.

  (** *** Natural numbers *)

  Definition NatPropEq_whnfL {Γ : list term} {t u : term} :
    NatRedTmEq.NatPropEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ t u ->
    whnf t.
  Proof.
    intros [| |?? []]; [exact whnf_Zero | exact whnf_Succ | now eapply NeNf_whnfL].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition NatPropEq_whnfR {Γ : list term} {t u : term} :
    NatRedTmEq.NatPropEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ t u ->
    whnf u.
  Proof.
    intros [| |?? []]; [exact whnf_Zero | exact whnf_Succ | now eapply NeNf_whnfR].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition NatRedTmEq_whredL {Γ : list term} {t u : term} :
    NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ t u ->
    TermRedWhnf whnf Γ Nat t.
  Proof.
    intros []; econstructor; tea; now eapply NatPropEq_whnfL.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition NatRedTmEq_whredR {Γ : list term} {t u : term} :
    NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ t u ->
    TermRedWhnf whnf Γ Nat u.
  Proof.
    intros []; econstructor; tea; now eapply NatPropEq_whnfR.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition NatRedTmEqWhRed {Γ} :
    WhRedTmRel (whnf := whnf) Γ Nat
      (NatRedTmEq.NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ).
  Proof.
    unshelve econstructor.
    - intros t u; exact NatRedTmEq_whredL.
    - intros t u; exact NatRedTmEq_whredR.
    - intros t u []; cbn; assumption.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

End WhRedTmHelper.

(** The instances are given by refinement under the class alone, as in
    LibLogRel.LogRelWhRedTm. *)

#[export] Hint Extern 0 (WhRedTm _ _ _) =>
  notypeclasses refine (PiRedTmWhRed _) : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine (PiRedTmWhRedRel _) : typeclass_instances.
#[export] Hint Extern 0 (WhRedTm _ _ _) =>
  notypeclasses refine (SigRedTmWhRed _) : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine (SigRedTmWhRedRel _) : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine (IdRedTmWhRedRel _) : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine NatRedTmEqWhRed : typeclass_instances.
