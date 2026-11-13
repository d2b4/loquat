(** The type of proofs that a function is an equivalence, typed: the
    seven lemmas of `IsEquivTyping.v` at a row, over any cubical rung's
    judgments with universes: a module type [IsEquivJudgments], the
    section variables and hypotheses of `IsEquivTyping.v`, and a
    functor [Make] over it, which takes each lemma at the row. A rung's
    `RowIsEquivTyping.v` gives the fields, and its `IsEquivTyping.v`
    includes [Make] at that row, in place of the [gen] block each rung
    restated.

    Two fields differ from the section's hypotheses: [equiv_is_equiv]
    is its [equiv_def], renamed, as `GlueTypingRow.v`'s [equiv_def]
    states [equiv] by [equiv_snd]; and the section's [ty_ren_up_shift]
    is proved here from [ty_ren_comp] and [ty_ren_ext], which the rows
    already hold.

    Source: Written here: the lemmas are `IsEquivTyping.v`'s, whose
    header gives their sources; the module type and functor follow the
    reuse pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.LibCubical Require IsEquivTyping.

(** The row's syntax, judgments and definitions, and the laws, rules
    and lemmas the proofs of `IsEquivTyping.v` use. *)
Module Type IsEquivJudgments.
  Parameter Inline cof ty tm : Type.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline tm_subst1 : tm -> tm -> tm.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline TU : nat -> ty.
  Parameter Inline TEl : tm -> ty.
  Parameter Inline contractible : ty -> ty.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline is_equiv : ty -> ty -> tm -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline pair : tm -> tm -> tm.
  Parameter Inline id_fun : tm.
  Parameter Inline id_is_equiv : ty -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.

  (** ** The row's definitions and computations, which it proves by
      [eq_refl] *)
  Parameter Inline ty_ren_pi : forall xi A B,
    ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B).
  Parameter Inline ty_ren_U : forall xi l, ty_ren xi (TU l) = TU l.
  Parameter Inline is_equiv_def : forall T B f, is_equiv T B f =
    TPi B (contractible (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0))).
  Parameter Inline equiv_is_equiv : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B)) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)).

  (** ** The row's laws *)
  Parameter Inline ty_ren_ext : forall A xi zeta,
    (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A.
  Parameter Inline ty_ren_comp : forall A xi zeta,
    ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A.
  Parameter Inline is_equiv_subst1 : forall T B f,
    ty_subst1 f (is_equiv (ty_ren S T) (ty_ren S B) (var 0)) = is_equiv T B f.
  Parameter Inline is_equiv_El_subst1 : forall u,
    ty_subst1 u (is_equiv (TEl (var 0)) (TEl (var 0)) id_fun) = is_equiv (TEl u) (TEl u) id_fun.
  Parameter Inline id_is_equiv_El_subst1 : forall u,
    tm_subst1 u (id_is_equiv (TEl (var 0))) = id_is_equiv (TEl u).

  (** ** The row's rules *)
  Parameter Inline in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A).
  Parameter Inline C_cons : forall phi Gamma A,
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline W_U : forall phi Gamma l, wf_ctx phi Gamma -> wf_ty phi Gamma (TU l).
  Parameter Inline W_El : forall phi Gamma l a,
    has_ty phi Gamma a (TU l) -> wf_ty phi Gamma (TEl a).
  Parameter Inline T_var : forall phi Gamma n A,
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A.
  Parameter Inline T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    has_ty phi Gamma (pair u v) (TSigma A B).
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline TE_pi : forall phi Gamma A A' B B',
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi A B) (TPi A' B').
  Parameter Inline TE_trans : forall phi Gamma A B C,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C.

  (** ** The lemmas of the row's judgments that the proofs use *)
  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline has_ty_wf_ctx : forall phi Gamma t A,
    has_ty phi Gamma t A -> wf_ctx phi Gamma.
  Parameter Inline wf_sigma_inv : forall phi Gamma A B, wf_ty phi Gamma (TSigma A B) ->
    wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline wf_ty_weaken : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) -> wf_ty phi (B :: Gamma) (ty_ren S A).
  Parameter Inline has_ty_weaken : forall phi Gamma t A B,
    has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
    has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
  Parameter Inline ty_eq_weaken : forall phi Gamma A B C,
    wf_ctx phi (C :: Gamma) -> ty_eq phi Gamma A B ->
    ty_eq phi (C :: Gamma) (ty_ren S A) (ty_ren S B).
  Parameter Inline wf_ty_subst1 : forall phi Gamma A B v,
    wf_ctx phi Gamma -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma v A -> wf_ty phi Gamma (ty_subst1 v B).
  Parameter Inline ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C ->
    has_ty phi Gamma u B -> tm_eq phi Gamma u u' B ->
    ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C).
  Parameter Inline tm_eq_subst1_arg : forall phi Gamma t A u u' B,
    wf_ctx phi Gamma -> has_ty phi (B :: Gamma) t A -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> tm_eq phi Gamma (tm_subst1 u t) (tm_subst1 u' t) (ty_subst1 u A).
  Parameter Inline contractible_eq : forall phi Gamma X X',
    wf_ty phi Gamma X -> ty_eq phi Gamma X X' ->
    ty_eq phi Gamma (contractible X) (contractible X').
  Parameter Inline hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    wf_ty phi Gamma (hfiber T B f b).
  Parameter Inline hfiber_eq : forall phi Gamma T T' B B' f b,
    wf_ty phi Gamma T -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    ty_eq phi Gamma (hfiber T B f b) (hfiber T' B' f b).
  Parameter Inline equiv_wf : forall phi Gamma T B,
    wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma (equiv T B).
  Parameter Inline id_is_equiv_typed : forall phi Gamma A, wf_ty phi Gamma A ->
    has_ty phi Gamma (id_is_equiv A) (is_equiv A A id_fun).
End IsEquivJudgments.

Module Make (Import R : IsEquivJudgments).

(** The section's [ty_ren_up_shift], from the row's laws of renaming. *)
Local Definition ren_up_shift xi C : ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C) :=
  eq_trans (ty_ren_comp C (up_ren xi) S)
    (eq_trans (ty_ren_ext C _ _ (fun n => eq_refl)) (eq_sym (ty_ren_comp C S xi))).

(** [gen x] applies the library's [x] to the row's fields, so that each
    lemma below has the row's statement. *)
Local Notation gen x := (x cof ty tm ty_ren tm_ren ty_subst1 tm_subst1
  TPi TSigma TU TEl contractible hfiber equiv is_equiv var pair id_fun id_is_equiv
  in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq
  ty_ren_pi ty_ren_U is_equiv_def equiv_is_equiv
  ren_up_shift is_equiv_subst1 is_equiv_El_subst1 id_is_equiv_El_subst1
  in_here C_cons W_U W_El T_var T_pair T_conv E_conv TE_pi TE_trans
  wf_ty_wf_ctx has_ty_wf_ctx wf_sigma_inv wf_ty_weaken
  has_ty_weaken ty_eq_weaken wf_ty_subst1 ty_eq_subst1_arg tm_eq_subst1_arg
  contractible_eq hfiber_wf hfiber_eq equiv_wf id_is_equiv_typed).

(** * Proofs that a function is an equivalence *)

Definition is_equiv_fam_wf := gen Loquat.LibCubical.IsEquivTyping.is_equiv_fam_wf.
Definition is_equiv_wf := gen Loquat.LibCubical.IsEquivTyping.is_equiv_wf.
Definition pair_equiv_typed := gen Loquat.LibCubical.IsEquivTyping.pair_equiv_typed.
Definition is_equiv_eq_fun := gen Loquat.LibCubical.IsEquivTyping.is_equiv_eq_fun.
Definition is_equiv_eq_ty := gen Loquat.LibCubical.IsEquivTyping.is_equiv_eq_ty.

(** Under types equal to [T] and [B], and a function equal to [f]. *)
Definition is_equiv_eq := gen Loquat.LibCubical.IsEquivTyping.is_equiv_eq.

(** * The identity's proof at equal codes *)

(** By functionality in the code, a variable of [TU l]. *)
Definition id_is_equiv_code_eq := gen Loquat.LibCubical.IsEquivTyping.id_is_equiv_code_eq.

End Make.
