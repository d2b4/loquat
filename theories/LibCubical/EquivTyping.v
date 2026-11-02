(** Equal types of equivalences, generic over the terms and the
    judgments: [contractible], [hfiber] and [equiv] of equal types are
    equal, and a homotopy fiber of a typed function at a typed point is a
    type. As in [ComPiSigmaTyping.v], each lemma takes C1a's
    cofibrations, the row's syntax, judgments and definitions, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions of [contractible], [hfiber] and [equiv], and its
    renaming through Π, are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C4's [EquivTyping.v]
    (CartesianGlue, CartesianCircle, CartesianUniverses), written for
    the definitions of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.7 (pp. 442–443).

    System: LibCubical. Layer: syntactic metatheory.
    Dependencies: LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Import Renamings.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section EquivTyping.

(** C1a's dimension terms and cofibrations. *)
Variables (dim cof : Type) (d0 d1 : dim) (cshift_ctx : list cof -> list cof).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dsubst1 : dim -> ty -> ty) (ty_dshift : ty -> ty) (dshift_ctx : list ty -> list ty)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty)
  (TPi TSigma : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (var : nat -> tm) (app : tm -> tm -> tm)
  (contractible : ty -> ty) (hfiber : ty -> ty -> tm -> tm -> ty) (equiv : ty -> ty -> ty)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (ty_ren_pi : forall xi A B, ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B))
  (contractible_def : forall A, contractible A =
    TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))))
  (hfiber_def : forall T B f b, hfiber T B f b =
    TSigma T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b)))
  (equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0))))).

(** The row's laws. *)
Hypotheses
  (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
  (ty_ren_comp : forall A xi zeta, ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A)
  (ty_ren_ext : forall A xi zeta, (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A)
  (ty_subst1_var0_shift : forall B, ty_subst1 (var 0) (ty_ren (up_ren S) B) = B).

(** The row's rules. *)
Hypotheses
  (in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A))
  (in_there : forall Gamma A B n, in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A))
  (C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma))
  (W_pi : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TPi A B))
  (W_sigma : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> wf_ty phi Gamma (TSigma A B))
  (W_path : forall phi Gamma A a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1))
  (T_var : forall phi Gamma n A, wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A)
  (T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A -> has_ty phi Gamma (app t u) (ty_subst1 u B))
  (TE_pi : forall phi Gamma A A' B B',
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi A B) (TPi A' B'))
  (TE_sigma : forall phi Gamma A A' B B',
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TSigma A B) (TSigma A' B'))
  (TE_path : forall phi Gamma A A' a0 a0' a1 a1',
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1'))
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma)
  (wf_ty_dshift : forall phi Gamma A,
    wf_ty phi Gamma A -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A))
  (wf_ty_weaken : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) -> wf_ty phi (B :: Gamma) (ty_ren S A))
  (has_ty_weaken : forall phi Gamma t A B,
    has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
    has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A))
  (ty_eq_weaken : forall phi Gamma A B C,
    wf_ctx phi (C :: Gamma) -> ty_eq phi Gamma A B ->
    ty_eq phi (C :: Gamma) (ty_ren S A) (ty_ren S B))
  (ty_eq_dshift : forall phi Gamma A B,
    ty_eq phi Gamma A B ->
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift B)).

(** * Equal types of equivalences *)

Lemma contractible_eq phi Gamma X X' :
  wf_ty phi Gamma X -> ty_eq phi Gamma X X' ->
  ty_eq phi Gamma (contractible X) (contractible X').
Proof.
  intros HX E; pose proof (wf_ty_wf_ctx _ _ _ HX) as HG.
  assert (HG1 : wf_ctx phi (X :: Gamma)) by now apply C_cons.
  assert (HSX : wf_ty phi (X :: Gamma) (ty_ren S X)) by now apply wf_ty_weaken.
  assert (HG2 : wf_ctx phi (ty_ren S X :: X :: Gamma)) by now apply C_cons.
  rewrite !contractible_def; apply TE_sigma; [exact HX | exact E |].
  apply TE_pi; [exact HSX | now apply ty_eq_weaken |].
  apply TE_path.
  - apply ty_eq_dshift, ty_eq_weaken; [exact HG2 |]; now apply ty_eq_weaken.
  - rewrite ty_dsubst1_shift; apply E_refl, T_var; [exact HG2 | apply in_there, in_here].
  - rewrite ty_dsubst1_shift; apply E_refl, T_var; [exact HG2 | apply in_here].
Qed.

(** The two ends of the path of a homotopy fiber, typed. *)
Lemma hfiber_ends phi Gamma T B f b :
  wf_ty phi Gamma T -> has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  has_ty phi (T :: Gamma) (app (tm_ren S f) (var 0)) (ty_ren S B) /\
  has_ty phi (T :: Gamma) (tm_ren S b) (ty_ren S B).
Proof.
  intros HT Hf Hb; assert (HG1 : wf_ctx phi (T :: Gamma)) by
    (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HT) | exact HT]).
  split; [| now apply has_ty_weaken].
  pose proof (has_ty_weaken _ _ _ _ T Hf HG1) as Hf'; rewrite ty_ren_pi in Hf'.
  rewrite <- (ty_subst1_var0_shift (ty_ren S B)).
  apply (T_app _ _ (ty_ren S T)); [exact Hf' | now apply T_var; [| apply in_here]].
Qed.

Lemma hfiber_wf phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  wf_ty phi Gamma (hfiber T B f b).
Proof.
  intros HT HB Hf Hb; destruct (hfiber_ends _ _ _ _ _ _ HT Hf Hb) as [H0 H1].
  assert (HG1 : wf_ctx phi (T :: Gamma)) by
    (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HT) | exact HT]).
  rewrite hfiber_def; apply W_sigma; [exact HT |].
  apply W_path; [| rewrite ty_dsubst1_shift; assumption ..].
  exact (wf_ty_dshift _ _ _ (wf_ty_weaken _ _ _ _ HB HG1)).
Qed.

Lemma hfiber_eq phi Gamma T T' B B' f b :
  wf_ty phi Gamma T -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  ty_eq phi Gamma (hfiber T B f b) (hfiber T' B' f b).
Proof.
  intros HT ET EB Hf Hb; destruct (hfiber_ends _ _ _ _ _ _ HT Hf Hb) as [H0 H1].
  assert (HG1 : wf_ctx phi (T :: Gamma)) by
    (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HT) | exact HT]).
  rewrite !hfiber_def; apply TE_sigma; [exact HT | exact ET |].
  apply TE_path; [now apply ty_eq_dshift, ty_eq_weaken | |];
    rewrite ty_dsubst1_shift; now apply E_refl.
Qed.

Lemma equiv_eq phi Gamma T T' B B' :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  ty_eq phi Gamma (equiv T B) (equiv T' B').
Proof.
  intros HT HB ET EB; pose proof (wf_ty_wf_ctx _ _ _ HT) as HG.
  assert (HG1 : wf_ctx phi (T :: Gamma)) by now apply C_cons.
  assert (HSB : wf_ty phi (T :: Gamma) (ty_ren S B)) by now apply wf_ty_weaken.
  assert (HP : wf_ty phi Gamma (TPi T (ty_ren S B))) by now apply W_pi.
  assert (HG2 : wf_ctx phi (TPi T (ty_ren S B) :: Gamma)) by now apply C_cons.
  assert (HSB2 : wf_ty phi (TPi T (ty_ren S B) :: Gamma) (ty_ren S B))
    by now apply wf_ty_weaken.
  assert (HG3 : wf_ctx phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma)) by now apply C_cons.
  assert (HSST : wf_ty phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) (ty_ren S (ty_ren S T)))
    by (apply wf_ty_weaken; [apply wf_ty_weaken |]; assumption).
  assert (HSSB : wf_ty phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) (ty_ren S (ty_ren S B)))
    by (apply wf_ty_weaken; [apply wf_ty_weaken |]; assumption).
  assert (Hf : has_ty phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) (var 1)
    (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))).
  { apply T_var; [exact HG3 |].
    replace (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))
      with (ty_ren S (ty_ren S (TPi T (ty_ren S B)))); [apply in_there, in_here |].
    rewrite !ty_ren_pi; f_equal; rewrite !ty_ren_comp; now apply ty_ren_ext. }
  assert (Hb : has_ty phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) (var 0)
    (ty_ren S (ty_ren S B))) by (apply T_var; [exact HG3 | apply in_here]).
  rewrite !equiv_def; apply TE_sigma; [exact HP | apply TE_pi; [exact HT | exact ET |] |].
  - now apply ty_eq_weaken.
  - apply TE_pi; [exact HSB2 | now apply ty_eq_weaken |].
    apply contractible_eq; [now apply hfiber_wf |].
    apply hfiber_eq; [exact HSST | | | exact Hf | exact Hb];
      (apply ty_eq_weaken; [exact HG3 |]); now apply ty_eq_weaken.
Qed.

End EquivTyping.
