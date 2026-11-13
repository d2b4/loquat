(** The twelve lemmas of `KanSystems.v` at a row, over any cubical
    rung's judgments: a module type [KanJudgments], the section
    variables and hypotheses of `KanSystems.v`, and a functor [Make]
    over it, which takes each lemma at the row and gives the row's
    [tm_eq_cof_le] its own name. A rung's `RowTyping.v` gives the
    fields, and its `KanSystems.v` includes [Make] at that row, in place
    of the [gen] block and the [tm_eq_cof_le] each rung restated.

    Source: Written here: the lemmas are `KanSystems.v`'s, whose header
    gives their sources; the module type and functor follow the reuse
    pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require KanSystems.

(** C1a's dimensions, cofibrations, entailment and order, the row's
    path types, path application, systems and judgments, and the rules
    and laws the proofs of `KanSystems.v` use. *)
Module Type KanJudgments.
  Parameter Inline dim cof : Type.
  Parameter Inline d0 d1 : dim.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline cbot : cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.
  Parameter Inline ty tm : Type.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline abort : tm.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.

  (** ** C1a's rules and laws of entailment and order *)
  Parameter Inline E_hyp : forall phi a, In a phi -> entails phi a.
  Parameter Inline entails_refl : forall phi r, entails phi (ceq r r).
  Parameter Inline E_or_l : forall phi a b, entails phi a -> entails phi (cor a b).
  Parameter Inline E_or_r : forall phi a b, entails phi b -> entails phi (cor a b).
  Parameter Inline entails_bot01 : forall psi r,
    entails psi (ceq r d0) -> entails psi (ceq r d1) -> entails psi cbot.
  Parameter Inline entails_weaken : forall phi a, entails phi a ->
    forall psi, incl phi psi -> entails psi a.
  Parameter Inline cof_le_incl : forall phi psi, incl phi psi -> cof_le psi phi.

  (** ** The row's rules and laws *)
  Parameter Inline wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A.
  Parameter Inline has_ty_cof_le : forall phi Gamma t A, has_ty phi Gamma t A ->
    forall psi, cof_le psi phi -> has_ty psi Gamma t A.
  Parameter Inline tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
  Parameter Inline has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A.
  Parameter Inline tm_eq_or : forall phi Gamma a b t u A,
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty phi Gamma t A -> has_ty phi Gamma u A ->
    tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A ->
    tm_eq phi Gamma t u A.
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline T_papp : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma t (TPath A a0 a1) ->
    has_ty phi Gamma (papp t r) (ty_dsubst1 r A).
  Parameter Inline T_split : forall phi Gamma A a t b u,
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A.
  Parameter Inline E_refl : forall phi Gamma t A,
    has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline E_sym : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_papp : forall phi Gamma A a0 a1 t t' r r',
    tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A).
  Parameter Inline E_papp0 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A).
  Parameter Inline E_papp1 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A).
  Parameter Inline E_absurd : forall phi Gamma t A,
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A.
  Parameter Inline E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    tm_eq phi Gamma (tsplit a t b u) t A.
  Parameter Inline E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    tm_eq phi Gamma (tsplit a t b u) u A.
End KanJudgments.

Module Make (Import R : KanJudgments).

(** [gen x] applies the library's [x] to the row's fields, so that each
    lemma below has the row's statement. *)
Local Notation gen x := (x dim cof d0 d1 ceq cor cbot entails cof_le
  ty tm ty_dsubst1 TPath papp tsplit abort wf_ty has_ty ty_eq tm_eq
  E_hyp entails_refl E_or_l E_or_r entails_bot01 entails_weaken
  cof_le_incl wf_ty_cof_le has_ty_cof_le tm_eq_cof_le has_ty_cof_cut
  tm_eq_or T_conv T_papp T_split E_refl E_sym E_trans E_conv E_papp
  E_papp0 E_papp1 E_absurd E_split_l E_split_r).

(** * Weakening the cofibrations *)

(** The row's own law, which the rungs' files take from the row. *)
Definition tm_eq_cof_le := R.tm_eq_cof_le.

Definition has_ty_incl := gen Loquat.LibCubical.KanSystems.has_ty_incl.
Definition wf_ty_incl := gen Loquat.LibCubical.KanSystems.wf_ty_incl.
Definition tm_eq_incl := gen Loquat.LibCubical.KanSystems.tm_eq_incl.

(** * A path and its endpoints

    A system of three parts, typed at [A']: on [α], a path [t'] in the
    line [D] applied to [e]; on [e = 0] and [e = 1], the endpoints of
    that path. Each lemma takes [psi Gamma al e A' D t' a0' a1'] and the
    hypotheses of `KanSystems.v`'s section [Split] on them. *)

Definition ends_typed := gen Loquat.LibCubical.KanSystems.ends_typed.
Definition ends_split_typed := gen Loquat.LibCubical.KanSystems.ends_split_typed.
Definition app_typed := gen Loquat.LibCubical.KanSystems.app_typed.

(** A path in [D] applied to [e] is its endpoint where [e] is one. *)
Definition app_ends := gen Loquat.LibCubical.KanSystems.app_ends.

(** Where [e] is one, the system of the two endpoints is the endpoint. *)
Definition split_ends := gen Loquat.LibCubical.KanSystems.split_ends.

Definition split3_typed := gen Loquat.LibCubical.KanSystems.split3_typed.

(** Where [e] is one, the system is the endpoint. *)
Definition split3_ends := gen Loquat.LibCubical.KanSystems.split3_ends.

(** The system equals [b'] applied to [e], when [b'] is a path in [D]
    equal to [t'] on [α]. *)
Definition split3_eq := gen Loquat.LibCubical.KanSystems.split3_eq.

End Make.
