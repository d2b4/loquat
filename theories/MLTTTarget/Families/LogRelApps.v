(** Iterated Π-types and arguments related along them, for the logical
    relation of D5-Ind, generic over the terms and over the relation,
    in D5's form: a Prop-valued relation at numbered levels
    ([RedTyEq], [RedTmEq]), whose rules for Π types, the type from its
    domain and codomain and application, are hypotheses that D5 proves
    of its own relation (LogicalRelation/Introductions/Pi.v's
    [RedTyEq_prod] and [RedTmEq_app]). Iterated Π-types [Pis D B]
    reducible piece by piece are reducible ([ProdsRed],
    [ProdsRed_red]); functions related at a Π-type, applied to
    arguments related along it, are related at the codomain
    ([AppsRel], [appsTerm]); and arguments related along the domains
    of [Pis D B], each at its domain instantiated by the arguments
    before it ([PisRel]), are so related ([PisRel_apps]). The motive
    and the branches of D5-Ind's eliminator are such functions, their
    types such Π-types (docs/plans/d5-families.md, parts (i6a) and
    (i6b1), restated here over D5's form).

    Source: Written here, following LibLogRel's appcongTerm
    (LogRelIntroApplication.v) and LRPiPoly0 (LogRelIntroPi.v), both
    adapted from LogRel-Coq at commit 9ca549d, iterated along a
    telescope, and the setting of LibLogRel's ValidityIntroPiProp.v.

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityIntroPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws.
Import UnscopedNotations.

Section Apps.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  `{ta : tag} `{!WfContext term ta}.

(** The relation: reducibly convertible types, and reducibly equal
    terms at two types, at a level. *)
Variable RedTyEq : nat -> list term -> term -> term -> Prop.
Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

(** Its rules for Π types. *)
Hypothesis ty_prod : forall {l Γ F F' G G'}, [|- Γ] ->
  (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
  (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
  RedTyEq l Γ (Prod F G) (Prod F' G').
Hypothesis tm_app : forall {l Γ F G t t' u u'},
  RedTmEq l Γ t t' (Prod F G) (Prod F G) -> RedTmEq l Γ u u' F F ->
  RedTmEq l Γ (App t u) (App t' u') G[u..] G[u..].

(** * Iterated Π-types *)

(** [ProdsRed Γ l D D' B B' σ σ']: the iterated Π-types [Pis D B] and
    [Pis D' B'], at [σ] and [σ'], reducible piece by piece, as
    [ty_prod] asks of a Π type: each domain in every weaker context,
    and the rest at every two arguments related there, the
    substitutions weakened and extended by them; the codomains at the
    end. *)
Fixpoint ProdsRed (Γ : list term) (l : nat) (D D' : list term) (B B' : term)
  (σ σ' : nat -> term) : Prop :=
  match D, D' with
  | nil, nil => RedTyEq l Γ B[σ] B'[σ']
  | cons A D, cons A' D' =>
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ A[σ]⟨ρ⟩ A'[σ']⟨ρ⟩) /\
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b A[σ]⟨ρ⟩ A[σ]⟨ρ⟩ ->
      ProdsRed Δ l D D' B B' (a .: (fun n => (σ n)⟨ρ⟩)) (b .: (fun n => (σ' n)⟨ρ⟩)))
  | _, _ => False
  end.

(** Iterated Π-types reducible piece by piece are reducible. *)
Lemma ProdsRed_red {l} D : forall {Γ D' B B' σ σ'}, [|- Γ] -> ProdsRed Γ l D D' B B' σ σ' ->
  RedTyEq l Γ (Pis D B)[σ] (Pis D' B')[σ'].
Proof.
  induction D as [|A D IH]; intros Γ D' B B' σ σ' wfΓ R;
    destruct D' as [|A' D']; cbn in R; [exact R|destruct R|destruct R|].
  destruct R as (shp & pos).
  cbn [Pis List.fold_right]; rewrite 2!Prod_subst.
  apply (ty_prod wfΓ shp).
  intros Δ a b ρ h ha; rewrite 2!up_subst_scons_wk_prop.
  exact (IH _ _ _ _ _ _ h (pos Δ a b ρ h ha)).
Qed.

(** * Application along a list of arguments *)

(** [AppsRel Γ l T us us' V]: the arguments [us] and [us'] are related
    along the Π-types from [T], each at the domain of the Π-type that
    the arguments before it give, and [V] is the codomain the last of
    them gives. *)
Fixpoint AppsRel (Γ : list term) (l : nat) (T : term) (us us' : list term) (V : term)
  {struct us} : Prop :=
  match us, us' with
  | nil, nil => T = V
  | cons u us, cons u' us' =>
    exists A G, T = Prod A G /\ RedTmEq l Γ u u' A A /\ AppsRel Γ l G[u..] us us' V
  | _, _ => False
  end.

(** Functions related at [T], applied to arguments related along it,
    are related at the codomain: [tm_app] at each argument. *)
Lemma appsTerm {Γ l} us : forall {us' T V t t'},
  RedTmEq l Γ t t' T T -> AppsRel Γ l T us us' V ->
  RedTmEq l Γ (List.fold_left App us t) (List.fold_left App us' t') V V.
Proof.
  induction us as [|u us IH]; intros us' T V t t' Rt Rus;
    destruct us' as [|u' us']; cbn in Rus; try contradiction Rus.
  - subst; exact Rt.
  - destruct Rus as (A & G & -> & Ru & Rus).
    exact (IH _ _ _ _ _ (tm_app Rt Ru) Rus).
Qed.

(** * Arguments along an iterated Π-type *)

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

(** [PisRel Γ l D B us us']: the arguments [us] and [us'] are related
    along the domains of [Pis D B], each at its domain instantiated by
    the arguments before it. *)
Fixpoint PisRel (Γ : list term) (l : nat) (D : list term) (B : term)
  (us us' : list term) {struct us} : Prop :=
  match us, us', D with
  | nil, nil, _ => True
  | cons u us, cons u' us', cons A D =>
    RedTmEq l Γ u u' A A /\
    PisRel Γ l (tele_at D u) (B[upn_subst (length D) (u..)]) us us'
  | _, _, _ => False
  end.

(** Arguments related along [Pis D B] are related along it as Π-types,
    at its instance, so that [appsTerm] relates two functions related
    at [Pis D B] applied to them. *)
Lemma PisRel_apps {Γ l} us : forall {us' D B}, PisRel Γ l D B us us' ->
  AppsRel Γ l (Pis D B) us us' (pis_inst D B us).
Proof.
  induction us as [|u us IH]; intros us' D B Rus.
  - destruct us'; [reflexivity | destruct Rus].
  - destruct us' as [|u' us'], D as [|A D]; cbn in Rus; try contradiction Rus.
    destruct Rus as (Ru & Rus).
    exists A, (Pis D B); split; [reflexivity|]; split; [exact Ru|].
    rewrite Pis_subst; exact (IH _ _ _ Rus).
Qed.

(** * Examples *)

(** No domains: the codomains' reducibility. *)
Example ProdsRed_nil Γ l B B' σ σ' :
  ProdsRed Γ l nil nil B B' σ σ' = RedTyEq l Γ B[σ] B'[σ'].
Proof. reflexivity. Qed.

(** One argument instantiates the codomain by it. *)
Example pis_inst_one A B u : pis_inst (cons A nil) B (cons u nil) = B[u..].
Proof. reflexivity. Qed.

End Apps.
