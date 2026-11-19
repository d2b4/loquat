(** Arguments related along an iterated Π-type, for the logical
    relation of D5-Ind, generic over the terms: arguments related along
    the domains of [Pis D B] and [Pis D' B'], each at its domain
    instantiated by the arguments before it ([PisRel]), are related
    along them as Π-types in the sense of LibLogRel's [AppsRel], at
    their instances ([PisRel_apps]), so that LibLogRel's [appsTerm]
    relates two functions related at [Pis D B] and [Pis D' B'] applied
    to them. The motive and the branches of D5-Ind's eliminator are
    such functions; this is the first of the two parts the experiment's
    verdict lists as not shown (the motive's and branches' meanings
    from their computed types).

    Source: Written here, following LibLogRel's appcongTerm and its
    iteration appsTerm (LibLogRel/LogRelIntroApplication.v, adapted from
    LogRel-Coq at commit 9ca549d), along the telescope by Pis_subst
    (Families/SchemaLaws.v) (docs/plans/d5-families.md, part (i6a)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations
  LogRelUniverse LogRelDef LogRelIntroApplication.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws PiLaws.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws.

Section Apps.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {SLaws : SubstitutionLaws term}
  `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
  `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
  `{Empty : HasEmpty term} `{Sig : HasSig term} `{Pair : HasPair term}
  `{Fst : HasFst term} `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}.

(** [tele_at D u]: the telescope [D] with its first variable, bound
    before it, instantiated by [u]. *)
Definition tele_at (D : list term) (u : term) : list term :=
  mapi (fun j A => A[upn_subst j (u..)]) 0 D.

(** [pis_inst D B us]: the type of a function of type [Pis D B] applied
    to [us], whose remaining domains are those of [D] after [us]. *)
Fixpoint pis_inst (D : list term) (B : term) (us : list term) {struct us} : term :=
  match us, D with
  | cons u us, cons _ D => pis_inst (tele_at D u) (B[upn_subst (length D) (u..)]) us
  | _, _ => Pis D B
  end.

(** [PisRel Γ l D D' B B' us us']: the arguments [us] and [us'] are
    related along the domains of [Pis D B] and [Pis D' B'], each at its
    domain instantiated by the arguments before it. *)
Fixpoint PisRel (Γ : list term) (l : TypeLevel) (D D' : list term) (B B' : term)
  (us us' : list term) {struct us} : Type :=
  match us, us', D, D' with
  | nil, nil, _, _ => unit
  | cons u us, cons u' us', cons A D, cons A' D' =>
    ∑ (RA : [Γ ||-<l> A ≅ A']), [Γ ||-<l> u ≅ u' : A | RA] ×
      PisRel Γ l (tele_at D u) (tele_at D' u')
        (B[upn_subst (length D) (u..)]) (B'[upn_subst (length D') (u'..)]) us us'
  | _, _, _, _ => False
  end.

(** Arguments related along [Pis D B] and [Pis D' B'] are related along
    them as Π-types, at their instances: LibLogRel's [AppsRel], by
    which [appsTerm] (LibLogRel/LogRelIntroApplication.v) relates two
    functions related at [Pis D B] and [Pis D' B'] applied to them. *)
Lemma PisRel_apps {Γ l} us : forall {us' D D' B B'}, PisRel Γ l D D' B B' us us' ->
  AppsRel Γ l (Pis D B) (Pis D' B') us us' (pis_inst D B us) (pis_inst D' B' us').
Proof.
  induction us as [|u us IH]; intros us' D D' B B' Rus.
  - destruct us'; [split; reflexivity | destruct Rus].
  - destruct us' as [|u' us'], D as [|A D], D' as [|A' D']; cbn in Rus;
      try contradiction Rus.
    destruct Rus as (RA & Ru & Rus).
    exists A, A', (Pis D B), (Pis D' B'), RA.
    refine (eq_refl, eq_refl, Ru, _).
    rewrite 2!Pis_subst; exact (IH _ _ _ _ _ Rus).
Qed.

(** * Examples *)

(** One argument instantiates the codomain by it. *)
Example pis_inst_one A B u : pis_inst (cons A nil) B (cons u nil) = B[u..].
Proof. reflexivity. Qed.

End Apps.
