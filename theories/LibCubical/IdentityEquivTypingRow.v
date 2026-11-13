(** The identity equivalence of any type, typed, over any cubical rung's
    judgments: [contractible] and [equiv] well-formed, and the identity
    equivalence in [equiv A A]. A module type [IdentityEquivJudgments]
    holds the row's syntax, judgments and definitions and the laws,
    rules and lemmas the proofs use, and a functor [Make] over it proves
    the five lemmas. A rung's `RowIdentityEquivTyping.v` gives the
    fields, and its `IdentityEquivTyping.v` includes [Make] at that row.

    The field [equiv_def] states [equiv] as the proofs use it; a row
    whose [equiv_def] is [eq_refl] meets it and `GlueTypingRow.v`'s,
    which states [equiv] by [equiv_snd], at once.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); the proofs are those of C4's and C5's
    [IdentityEquivTyping.v] (CartesianUniverses, CartesianTarget), which
    state at any type the typing at [bool] of C3's [IdentityEquiv.v]
    (CartesianCircle), folded from a section file of the shared library
    into this functor on 2026-11-13 (owner decision of that day,
    decisions.md); the module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)


(** C1a's dimensions and cofibrations, the row's syntax, judgments and
    definitions, and the laws, rules and lemmas the proofs of
    `IdentityEquivTyping.v` use; [fibX A] is the homotopy fiber of the
    identity of [A] over the term index 0. *)
Module Type IdentityEquivJudgments.
  Parameter Inline dim cof : Type.
  Parameter Inline d0 d1 : dim.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline ty tm : Type.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline contractible : ty -> ty.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline equiv : ty -> ty -> ty.
  Parameter Inline is_equiv : ty -> ty -> tm -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline lam plam : tm -> tm.
  Parameter Inline pair : tm -> tm -> tm.
  Parameter Inline id_fun centre : tm.
  Parameter Inline contraction id_is_equiv id_equiv : ty -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.

  Notation fibX A := (hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0)).

  (** ** The row's definitions, which it proves by [eq_refl] *)
  Parameter Inline contractible_def : forall A, contractible A =
    TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))).
  Parameter Inline equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))).
  Parameter Inline id_is_equiv_def : forall A,
    id_is_equiv A = lam (pair centre (contraction (ty_ren S A))).
  Parameter Inline id_equiv_def : forall A, id_equiv A = pair id_fun (id_is_equiv A).
  Parameter Inline is_equiv_id_fun : forall A,
    is_equiv A A id_fun = TPi A (contractible (fibX A)).

  (** ** The row's laws *)
  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline ty_ren_pi2 : forall T B,
    ty_ren S (ty_ren S (TPi T (ty_ren S B))) =
    TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))).
  Parameter Inline contraction_type_eq : forall A,
    TPi (fibX A) (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))
    = ty_subst1 centre (TPi (ty_ren S (fibX A))
        (TPath (ty_dshift (ty_ren S (ty_ren S (fibX A)))) (var 1) (var 0))).
  Parameter Inline equiv_snd_id : forall A,
    ty_subst1 id_fun (TPi (ty_ren S A)
      (contractible (hfiber (ty_ren S (ty_ren S A)) (ty_ren S (ty_ren S A)) (var 1) (var 0))))
    = is_equiv A A id_fun.

  (** ** The row's rules *)
  Parameter Inline in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A).
  Parameter Inline in_there : forall Gamma A B n,
    in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).
  Parameter Inline C_cons : forall phi Gamma A,
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline W_pi : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TPi A B).
  Parameter Inline W_sigma : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TSigma A B).
  Parameter Inline W_path : forall phi Gamma A a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1).
  Parameter Inline T_var : forall phi Gamma n A,
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A.
  Parameter Inline T_lam : forall phi Gamma A B t,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi (A :: Gamma) t B -> has_ty phi Gamma (lam t) (TPi A B).
  Parameter Inline T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    has_ty phi Gamma (pair u v) (TSigma A B).

  (** ** The lemmas of the row's judgments that the proofs use *)
  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline wf_ty_weaken : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) -> wf_ty phi (B :: Gamma) (ty_ren S A).
  Parameter Inline wf_ty_dshift : forall phi Gamma A, wf_ty phi Gamma A ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A).
  Parameter Inline wf_sigma_inv : forall phi Gamma A B, wf_ty phi Gamma (TSigma A B) ->
    wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    wf_ty phi Gamma (hfiber T B f b).
  Parameter Inline id_fun_typed : forall phi Gamma A, wf_ty phi Gamma A ->
    has_ty phi Gamma id_fun (TPi A (ty_ren S A)).
  Parameter Inline fibX_wf : forall phi Gamma A,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) (fibX A).
  Parameter Inline centre_typed : forall phi Gamma A,
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) centre (fibX A).
  Parameter Inline contraction_typed : forall phi Gamma A, wf_ty phi Gamma A ->
    has_ty phi (A :: Gamma) (contraction (ty_ren S A))
      (TPi (fibX A)
         (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))).
End IdentityEquivJudgments.

Module Make (Import R : IdentityEquivJudgments).

Lemma contractible_wf phi Gamma X : wf_ty phi Gamma X -> wf_ty phi Gamma (contractible X).
Proof.
  intros HX; pose proof (wf_ty_wf_ctx _ _ _ HX) as HG.
  assert (HG1 : wf_ctx phi (X :: Gamma)) by now apply C_cons.
  assert (HSX : wf_ty phi (X :: Gamma) (ty_ren S X)) by now apply wf_ty_weaken.
  assert (HG2 : wf_ctx phi (ty_ren S X :: X :: Gamma)) by now apply C_cons.
  rewrite contractible_def; apply W_sigma; [exact HX |]; apply W_pi; [exact HSX |].
  apply W_path.
  - apply wf_ty_dshift, wf_ty_weaken; [| exact HG2]; now apply wf_ty_weaken.
  - rewrite ty_dsubst1_shift; apply T_var; [exact HG2 | apply in_there, in_here].
  - rewrite ty_dsubst1_shift; apply T_var; [exact HG2 | apply in_here].
Qed.

Lemma id_is_equiv_body_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty phi (A :: Gamma) (pair centre (contraction (ty_ren S A))) (contractible (fibX A)).
Proof.
  intros HA; pose proof (fibX_wf _ _ _ HA) as HX.
  pose proof (contractible_wf _ _ _ HX) as HC; rewrite contractible_def in HC.
  destruct (wf_sigma_inv _ _ _ _ HC) as [_ HP].
  rewrite contractible_def; apply T_pair; [exact HX | exact HP | now apply centre_typed |].
  rewrite <- contraction_type_eq; now apply contraction_typed.
Qed.

Lemma id_is_equiv_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma (id_is_equiv A) (is_equiv A A id_fun).
Proof.
  intros HA; pose proof (fibX_wf _ _ _ HA) as HX.
  rewrite id_is_equiv_def, is_equiv_id_fun; apply T_lam;
    [exact HA | exact (contractible_wf _ _ _ HX) |].
  exact (id_is_equiv_body_typed _ _ _ HA).
Qed.

Lemma equiv_wf phi Gamma T B :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma (equiv T B).
Proof.
  intros HT HB; pose proof (wf_ty_wf_ctx _ _ _ HT) as HG.
  assert (HG1 : wf_ctx phi (T :: Gamma)) by now apply C_cons.
  assert (HP : wf_ty phi Gamma (TPi T (ty_ren S B)))
    by (apply W_pi; [exact HT | now apply wf_ty_weaken]).
  assert (HG2 : wf_ctx phi (TPi T (ty_ren S B) :: Gamma)) by now apply C_cons.
  assert (HSB2 : wf_ty phi (TPi T (ty_ren S B) :: Gamma) (ty_ren S B))
    by now apply wf_ty_weaken.
  assert (HG3 : wf_ctx phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma))
    by now apply C_cons.
  assert (Hf : has_ty phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) (var 1)
    (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))).
  { apply T_var; [exact HG3 |]; rewrite <- ty_ren_pi2; apply in_there, in_here. }
  rewrite equiv_def; apply W_sigma; [exact HP |]; apply W_pi; [exact HSB2 |].
  apply contractible_wf, hfiber_wf;
    [| | exact Hf | apply T_var; [exact HG3 | apply in_here]];
    repeat (apply wf_ty_weaken; [| assumption]); assumption.
Qed.

Lemma id_equiv_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma (id_equiv A) (equiv A A).
Proof.
  intros HA; pose proof (equiv_wf _ _ _ _ HA HA) as HE; rewrite equiv_def in HE |- *.
  destruct (wf_sigma_inv _ _ _ _ HE) as [HP HF].
  rewrite id_equiv_def; apply T_pair; [exact HP | exact HF | now apply id_fun_typed |].
  rewrite equiv_snd_id; now apply id_is_equiv_typed.
Qed.

End Make.
