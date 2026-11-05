(** Validity for the systems built from LogRel-Coq that have Σ and
    identity types, generic over the terms: valid contexts, and the
    types, terms and reductions that are reducible under every pair of
    related substitutions, so that validity is the logical relation
    closed under substitution.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Validity.v at commit 9ca549d, up to its section
    Inductions, which is in LibLogRel.ValidityInduction. Moved here from
    the copies of Validity/Validity.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers, substitution and variables found by instance resolution,
    as in LibLogRel.LogRelDef.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.NotationsLogRel,
    LibLogRel.LogRelPrelude, LibLogRel.LogRelUniverse,
    LibLogRel.LogRelDef, LibLogRel.AutoSubst.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations
  NotationsLogRel LogRelPrelude LogRelUniverse LogRelDef.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.

Import UnscopedNotations.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Create HintDb substitution.
#[global] Hint Constants Opaque : substitution.
#[global] Hint Variables Transparent : substitution.
Ltac substitution := eauto with substitution.


(* The type of our inductively defined validity relation:
  for some R : VRel, R Γ Γ' eqSubst says
  that according to R, Γ and Γ' are validly convertible and the associated
  substitution equality is eqSubst.
  One should think of VRel as a functional relation taking two arguments Γ, Γ'
  and returning eqSubst as an output *)

Definition VRel@{i j | i < j +} {term : Set} `{ta : tag} `{!WfContext term ta} :=
  forall
    (Γ Γ' : list term)
    (eqSubst : forall (Δ : list term) (wfΔ : [|- Δ ]) (σ σ' : nat -> term) , Type@{i})
    , Type@{j}.

(* A VPack contains the data corresponding to the codomain of VRel seen as a functional relation *)

Module VPack.

  Record VPack@{i} {term : Set} `{ta : tag} `{!WfContext term ta} {Γ Γ' : list term} :=
  {
    eqSubst : forall (Δ : list term) (wfΔ : [|- Δ ]) (σ σ' : nat -> term) , Type@{i} ;
  }.

  Arguments VPack : clear implicits.
  Arguments VPack {_ _ _}.
  Arguments Build_VPack {_ _ _}.
End VPack.

Export VPack(VPack,Build_VPack).

Notation "[ P | Δ ||-v σ : Γ | wfΔ ]" := (VPack.eqSubst (Γ:=Γ) P Δ wfΔ σ σ) (at level 0, P, Δ, σ, Γ, wfΔ at level 50).
Notation "[ P | Δ ||-v σ : Γ ≅ Γ' | wfΔ ]" := (VPack.eqSubst (Γ:=Γ) (Γ':=Γ') P Δ wfΔ σ σ) (at level 0, P, Δ, σ, Γ, Γ', wfΔ at level 50).
Notation "[ P | Δ ||-v σ ≅ σ' : Γ | wfΔ ]" := (VPack.eqSubst (Γ:=Γ) P Δ wfΔ σ σ') (at level 0, P, Δ, σ, σ', Γ, wfΔ at level 50).
Notation "[ P | Δ ||-v σ ≅ σ' : Γ ≅ Γ' | wfΔ ]" := (VPack.eqSubst (Γ:=Γ) (Γ':=Γ') P Δ wfΔ σ σ') (at level 0, P, Δ, σ, σ', Γ, Γ', wfΔ at level 50).

(* An VPack it adequate wrt. a VRel when its three unpacked components are *)
#[universes(polymorphic)] Definition VPackAdequate@{i j} {term : Set} `{ta : tag} `{!WfContext term ta}
  (R : VRel@{i j}) {Γ Γ' : list term} (P : VPack@{i} Γ Γ') : Type@{j} :=
  R Γ Γ' P.(VPack.eqSubst).

Arguments VPackAdequate {_ _ _} _ {_ _} _ /.

Module VAd.

  Record > VAdequate {term : Set} `{ta : tag} `{!WfContext term ta} {R : VRel} {Γ Γ' : list term} :=
  {
    pack :> VPack Γ Γ' ;
    adequate :> VPackAdequate R pack
  }.

  Arguments VAdequate : clear implicits.
  Arguments VAdequate {_ _ _}.
  Arguments Build_VAdequate {_ _ _ _ _ _}.

End VAd.

Export VAd(VAdequate,Build_VAdequate).
(* These coercions would be defined using the >/:> syntax in the definition of the record,
  but this fails here due to the module being only partially exported *)
Coercion VAd.pack : VAdequate >-> VPack.
Coercion VAd.adequate : VAdequate >-> VPackAdequate.

Notation "[ R | ||-v Γ ]"                            := (VAdequate R Γ Γ) (at level 0, R, Γ at level 50).
Notation "[ R | ||-v Γ ≅ Γ' ]"                       := (VAdequate R Γ Γ') (at level 0, R, Γ, Γ' at level 50).
Notation "[ R | Δ ||-v σ : Γ | RΓ | wfΔ ]"           := (RΓ.(@VAd.pack _ _ _ R Γ _).(VPack.eqSubst) Δ wfΔ σ σ) (at level 0, R, Δ, σ, Γ, RΓ, wfΔ at level 50).
Notation "[ R | Δ ||-v σ ≅ σ' : Γ | RΓ | wfΔ ]" := (RΓ.(@VAd.pack _ _ _ R Γ _).(VPack.eqSubst) Δ  wfΔ σ σ') (at level 0, R, Δ, σ, σ', Γ, RΓ, wfΔ at level 50).

Definition emptyEqSubst@{u} {term : Set} `{ta : tag} `{!WfContext term ta} : forall (Δ : list term) (wfΔ : [|- Δ]) (σ σ' : nat -> term), Type@{u} := fun _ _ _ _ => unit.
Definition emptyVPack {term : Set} `{ta : tag} `{!WfContext term ta} : VPack (@nil term) nil :=
  Build_VPack _ _ emptyEqSubst.

Section Validity.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{WfContext term ta} `{WfType term ta} `{Typing term ta}
    `{ConvType term ta} `{ConvTerm term ta} `{ConvNeuConv term ta}
    `{RedType term ta} `{RedTerm term ta}.

  Record typeValidity@{u i j k l}
    (Γ Γ' : list term) (VΓ : VPack@{u} Γ Γ')
    (l : TypeLevel) (A A' : term) :=
    {
      validTyExt : forall {Δ : list term}(wfΔ : [|- Δ ])
        {σ σ' : nat -> term}
        (vσσ' : [ VΓ | Δ ||-v σ ≅ σ' : Γ | wfΔ ])
        , [LogRel@{i j k l} l | Δ ||- A [ σ ] ≅ A' [ σ' ] ]
    }.

  #[global] Arguments validTyExt {_ _ _ _ _ _} _ {_} _ {_ _} _.

  Section snocValid.
    Universe u i j k l.
    Context {Γ Γ': list term} {VΓ : VPack@{u} Γ Γ'} {A A' : term} {l : TypeLevel}
    {vA : typeValidity@{u i j k l} Γ Γ' VΓ l A A'}.

    Record snocEqSubst {Δ : list term} {wfΔ : [|- Δ]} {σ σ' : nat -> term} : Type :=
      {
        eqTail : [ VΓ | Δ ||-v ↑ >> σ ≅ ↑ >> σ' : Γ | wfΔ ] ;
        eqHead : [ Δ ||-< l > σ var_zero ≅ σ' var_zero : A[↑ >> σ] | validTyExt vA wfΔ eqTail ]
      }.

    Definition snocVPack := Build_VPack@{u} (Γ ,, A) (Γ',,A') (@snocEqSubst).
  End snocValid.

  #[global] Arguments snocEqSubst : clear implicits.
  #[global] Arguments snocVPack : clear implicits.

  Unset Elimination Schemes.

  Inductive VR@{i j k l} : VRel@{k l} :=
    | VREmpty : VR nil nil emptyEqSubst@{k}
    | VRSnoc : forall {Γ Γ' A A' l}
      (VΓ : VPack@{k} Γ Γ')
      (VΓad : VPackAdequate@{k l} VR VΓ)
      (VA : typeValidity@{k i j k l} Γ Γ' VΓ l A A'),
      VR (Γ ,, A) (Γ',,A') (snocEqSubst Γ Γ' VΓ A A' l VA).

  Set Elimination Schemes.

  Notation "[||-v Γ ≅ Γ' ]" := [ VR | ||-v Γ ≅ Γ' ] (at level 0, Γ, Γ' at level 50).
  Notation "[ Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ]" := [ VR | Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ] (at level 0, Δ, σ, σ', Γ, VΓ, wfΔ at level 50).
  Notation "[ Γ ||-v< l > A ≅ B | VΓ ]" := (typeValidity Γ _ VΓ l A B) (at level 0, Γ, l , A, B, VΓ at level 50).

  Definition validEmpty@{i j k l} : [VR@{i j k l}| ||-v nil ] := Build_VAdequate emptyVPack VREmpty.

  Definition validSnoc@{i j k l} {Γ Γ'} {A A' l}
    (VΓ : [VR@{i j k l}| ||-v Γ ≅ Γ']) (VA : [Γ ||-v< l > A ≅ A' | VΓ])
    : [||-v Γ ,, A ≅ Γ' ,, A'] :=
    Build_VAdequate (snocVPack Γ Γ' VΓ A A' l VA) (VRSnoc VΓ VΓ VA).

  Record termEqValidity@{i j k l} {Γ Γ' l} {A A' : term}
    {VΓ : [VR@{i j k l}| ||-v Γ ≅ Γ']}
    {VA : typeValidity@{k i j k l} Γ Γ' VΓ l A A'} {t u} : Type :=
    {
      validTmExt : forall {Δ}(wfΔ : [|- Δ]) {σ σ'}
         (Vσσ' : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ]),
        [Δ ||-<l> t[σ] ≅ u[σ'] : A[σ] | validTyExt VA wfΔ Vσσ']
    }.

  Record tmEqValidity {Γ Γ' l} {t t' A A' : term} {VΓ : [||-v Γ ≅ Γ']} : Type :=
    {
      Vty  : [Γ ||-v< l > A ≅ A' | VΓ] ;
      Veq  : @termEqValidity Γ Γ' l A A' VΓ Vty t t'
    }.

  Record redValidity {Γ Γ'} {t u A : term} {VΓ : [||-v Γ ≅ Γ']} : Type :=
    {
      validRed : forall {Δ} (wfΔ : [|- Δ]) {σ σ'} (Vσσ' : [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ]),
        [Δ |- t[σ] ⤳* u[σ] : A[σ]]
    }.

  #[global] Arguments termEqValidity : clear implicits.
  #[global] Arguments Build_termEqValidity : clear implicits.
  #[global] Arguments tmEqValidity : clear implicits.
  #[global] Arguments Build_tmEqValidity : clear implicits.
  #[global] Arguments redValidity : clear implicits.
  #[global] Arguments Build_redValidity : clear implicits.

End Validity.

Notation "[ P | Γ ||-v< l > A ≅ B ]" := (typeValidity Γ _ P l A B) (at level 0, P, Γ, l, A, B at level 50).

Notation "[||-v Γ ]"                        := [ VR | ||-v Γ ] (at level 0, Γ at level 50).
Notation "[||-v Γ ≅ Γ' ]"                   := [ VR | ||-v Γ ≅ Γ' ] (at level 0, Γ, Γ' at level 50).
Notation "[ Δ ||-v σ : Γ | VΓ | wfΔ ]"      := [ VR | Δ ||-v σ : Γ | VΓ | wfΔ ]  (at level 0, Δ, σ, Γ, VΓ, wfΔ at level 50).
Notation "[ Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ]" := [ VR | Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ] (at level 0, Δ, σ, σ', Γ, VΓ, wfΔ at level 50).
Notation "[ Γ ||-v< l > A | VΓ ]"           := [ VΓ | Γ ||-v< l > A ≅ A ] (at level 0, Γ, l , A, VΓ at level 50).
Notation "[ Γ ||-v< l > A ≅ B | VΓ ]"       := [ VΓ | Γ ||-v< l > A ≅ B ] (at level 0, Γ, l , A, B, VΓ at level 50).

Notation "[ Γ ||-v< l > t : A | VΓ | VA ]"     := (termEqValidity Γ _ l A _ VΓ VA t t) (at level 0, Γ, l, t, A, VΓ, VA at level 50).
Notation "[ Γ ||-v< l > t ≅ u : A | VΓ | VA ]" := (termEqValidity Γ _ l A _ VΓ VA t u) (at level 0, Γ, l, t, u, A, VΓ, VA at level 50).
Notation "[ Γ ||-v< l > t ≅ u : A | VΓ ]"      := (tmEqValidity Γ _ l t u A _ VΓ) (at level 0, Γ, l, t, u, A, VΓ at level 50).
Notation "[ Γ ||-v t ⤳* u : A | VΓ ]"      := (redValidity Γ _ t u A VΓ) (at level 0, Γ, t, u, A, VΓ at level 50).
