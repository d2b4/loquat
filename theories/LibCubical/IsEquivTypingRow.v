(** The type [is_equiv T B f] of a row's proofs that a function is an
    equivalence, typed, over any cubical rung's judgments with
    universes: well-formed, the family of [equiv T B] over functions,
    equal at equal types and equal functions; a function paired with
    such a proof is an equivalence; and the identity's proof is equal at
    equal codes. A module type [IsEquivJudgments] holds the row's
    syntax, judgments and definitions and the laws, rules and lemmas the
    proofs use, and a functor [Make] over it proves the seven lemmas. A
    rung's `RowIsEquivTyping.v` gives the fields, and its
    `IsEquivTyping.v` includes [Make] at that row.

    Two fields differ from the hypotheses of the section file it
    replaces: [equiv_is_equiv] was its [equiv_def], renamed, as
    `GlueTypingRow.v`'s [equiv_def] states [equiv] by [equiv_snd]; and
    its [ty_ren_up_shift] is proved here from [ty_ren_comp] and
    [ty_ren_ext], which the rows already hold.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (Voevodsky's equivalences, p. 443); the
    proofs are those of C4's and C5's [IsEquivTyping.v]
    (CartesianUniverses, CartesianTarget), whose equalities come from
    `EquivTypingRow.v`'s, for the types, and from the row's
    functionality, for the function and the code; folded from a section
    file of the shared library into this functor on 2026-11-13 (owner
    decision of that day, decisions.md); the module type and functor
    follow the reuse pilot (`docs/experiments/cubical-reuse.md`,
    "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.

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

(** [ty_ren_up_shift] of the section file this functor replaces, from
    the row's laws of renaming. *)
Local Definition ren_up_shift xi C : ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C) :=
  eq_trans (ty_ren_comp C (up_ren xi) S)
    (eq_trans (ty_ren_ext C _ _ (fun n => eq_refl)) (eq_sym (ty_ren_comp C S xi))).

(** * Proofs that a function is an equivalence *)

Lemma is_equiv_fam_wf phi Gamma T B :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  wf_ty phi (TPi T (ty_ren S B) :: Gamma) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)).
Proof.
  intros HT HB; pose proof (equiv_wf _ _ _ _ HT HB) as HE; rewrite equiv_is_equiv in HE.
  exact (proj2 (wf_sigma_inv _ _ _ _ HE)).
Qed.

Lemma is_equiv_wf phi Gamma T B f :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  wf_ty phi Gamma (is_equiv T B f).
Proof.
  intros HT HB Hf; rewrite <- is_equiv_subst1.
  exact (wf_ty_subst1 _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HT) (is_equiv_fam_wf _ _ _ _ HT HB) Hf).
Qed.

Lemma pair_equiv_typed phi Gamma T B f e :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma e (is_equiv T B f) -> has_ty phi Gamma (pair f e) (equiv T B).
Proof.
  intros HT HB Hf He; pose proof (equiv_wf _ _ _ _ HT HB) as HE; rewrite equiv_is_equiv in HE |- *.
  destruct (wf_sigma_inv _ _ _ _ HE) as [HP HF].
  apply T_pair; [exact HP | exact HF | exact Hf |].
  rewrite is_equiv_subst1; exact He.
Qed.

Lemma is_equiv_eq_fun phi Gamma T B f f' :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  tm_eq phi Gamma f f' (TPi T (ty_ren S B)) ->
  ty_eq phi Gamma (is_equiv T B f) (is_equiv T B f').
Proof.
  intros HT HB Hf E; rewrite <- (is_equiv_subst1 T B f), <- (is_equiv_subst1 T B f').
  exact (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HT)
    (is_equiv_fam_wf _ _ _ _ HT HB) Hf E).
Qed.

Lemma is_equiv_eq_ty phi Gamma T T' B B' f :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  ty_eq phi Gamma (is_equiv T B f) (is_equiv T' B' f).
Proof.
  intros HT HB ET EB Hf; pose proof (wf_ty_wf_ctx _ _ _ HT) as HG.
  assert (HG1 : wf_ctx phi (B :: Gamma)) by now apply C_cons.
  assert (Hf1 : has_ty phi (B :: Gamma) (tm_ren S f)
    (TPi (ty_ren S T) (ty_ren S (ty_ren S B)))).
  { pose proof (has_ty_weaken _ _ _ _ _ Hf HG1) as H.
    rewrite ty_ren_pi, ren_up_shift in H; exact H. }
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B))
    by (apply T_var; [exact HG1 | apply in_here]).
  rewrite (is_equiv_def T B f), (is_equiv_def T' B' f); apply TE_pi; [exact HB | exact EB |].
  apply contractible_eq.
  - apply hfiber_wf; [now apply wf_ty_weaken | now apply wf_ty_weaken | exact Hf1 | exact Hv].
  - apply hfiber_eq; [now apply wf_ty_weaken | now apply ty_eq_weaken | now apply ty_eq_weaken
      | exact Hf1 | exact Hv].
Qed.

(** Under types equal to [T] and [B], and a function equal to [f]. *)
Lemma is_equiv_eq phi Gamma T T' B B' f f' :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma T' -> wf_ty phi Gamma B' ->
  ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> tm_eq phi Gamma f f' (TPi T (ty_ren S B)) ->
  ty_eq phi Gamma (is_equiv T B f) (is_equiv T' B' f').
Proof.
  intros HT HB HT' HB' ET EB Hf E; pose proof (wf_ty_wf_ctx _ _ _ HT) as HG.
  assert (EP : ty_eq phi Gamma (TPi T (ty_ren S B)) (TPi T' (ty_ren S B'))).
  { apply TE_pi; [exact HT | exact ET |]; apply ty_eq_weaken; [now apply C_cons | exact EB]. }
  apply TE_trans with (is_equiv T' B' f); [now apply is_equiv_eq_ty |].
  apply is_equiv_eq_fun; [exact HT' | exact HB' | now apply T_conv with (TPi T (ty_ren S B)) |].
  now apply E_conv with (TPi T (ty_ren S B)).
Qed.

(** * The identity's proof at equal codes *)

(** By functionality in the code, a variable of [TU l]. *)
Lemma id_is_equiv_code_eq phi Gamma l u u' :
  has_ty phi Gamma u (TU l) -> tm_eq phi Gamma u u' (TU l) ->
  tm_eq phi Gamma (id_is_equiv (TEl u)) (id_is_equiv (TEl u')) (is_equiv (TEl u) (TEl u) id_fun).
Proof.
  intros Hu E; pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  assert (HG1 : wf_ctx phi (TU l :: Gamma)) by (apply C_cons; [exact HG | now apply W_U]).
  assert (Hin : in_ctx (TU l :: Gamma) 0 (TU l))
    by (pose proof (in_here Gamma (TU l)) as H; rewrite ty_ren_U in H; exact H).
  assert (Hv : has_ty phi (TU l :: Gamma) (id_is_equiv (TEl (var 0)))
    (is_equiv (TEl (var 0)) (TEl (var 0)) id_fun))
    by (apply id_is_equiv_typed, (W_El _ _ l), T_var; [exact HG1 | exact Hin]).
  pose proof (tm_eq_subst1_arg _ _ _ _ _ _ _ HG Hv Hu E) as H.
  rewrite !id_is_equiv_El_subst1, is_equiv_El_subst1 in H; exact H.
Qed.

End Make.
