(** Equal types of equivalences in C4: [contractible], [hfiber] and
    [equiv] of equal types are equal, and a homotopy fiber of a typed
    function at a typed point is a type; with the context that a
    judgment presupposes, and weakening of an equality of types by a
    term variable and by a dimension. For the typing of the identity
    equivalence (IdentityTyping.v).

    Source: Written here, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 (pp. 442–443); the
    context presupposed as in C1c's [Presupposition.v]
    (CartesianPiSigma); C3's [EquivTyping.v] (CartesianCircle), whose
    statements and proofs hold unchanged over C4's judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export Substitution.
Import ListNotations.

(** * Contexts and weakening *)

Lemma judg_wf_ctx :
  (forall phi Gamma, wf_ctx phi Gamma -> wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> wf_ctx phi Gamma) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> wf_ctx phi Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

Corollary wf_ty_wf_ctx phi Gamma A : wf_ty phi Gamma A -> wf_ctx phi Gamma.
Proof. apply judg_wf_ctx. Qed.

Lemma ty_eq_weaken phi Gamma A B C :
  wf_ctx phi (C :: Gamma) -> ty_eq phi Gamma A B ->
  ty_eq phi (C :: Gamma) (ty_ren S A) (ty_ren S B).
Proof. intros HC H; exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift _ _) HC H). Qed.

Lemma ty_eq_dshift phi Gamma A B :
  ty_eq phi Gamma A B ->
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H dshift). Qed.

(** * Equal types of equivalences *)

Lemma contractible_eq phi Gamma X X' :
  wf_ty phi Gamma X -> ty_eq phi Gamma X X' ->
  ty_eq phi Gamma (contractible X) (contractible X').
Proof.
  intros HX E; pose proof (wf_ty_wf_ctx _ _ _ HX) as HG.
  assert (HG1 : wf_ctx phi (X :: Gamma)) by now apply C_cons.
  assert (HSX : wf_ty phi (X :: Gamma) (ty_ren S X)) by now apply wf_ty_weaken.
  assert (HG2 : wf_ctx phi (ty_ren S X :: X :: Gamma)) by now apply C_cons.
  unfold contractible; apply TE_sigma; [exact HX | exact E |].
  apply TE_pi; [exact HSX | now apply ty_eq_weaken |].
  apply TE_path.
  - apply ty_eq_dshift, ty_eq_weaken; [exact HG2 |]; now apply ty_eq_weaken.
  - rewrite ty_dsubst1_shift; apply Typing.E_refl, T_var; [exact HG2 | apply in_there, in_here].
  - rewrite ty_dsubst1_shift; apply Typing.E_refl, T_var; [exact HG2 | apply in_here].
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
  pose proof (has_ty_weaken _ _ _ _ T Hf HG1) as Hf'; cbn in Hf'.
  rewrite <- (ty_subst1_var0_shift (ty_ren S B)).
  apply (T_app _ _ (ty_ren S T)); [exact Hf' | now apply T_var; [| constructor]].
Qed.

Lemma hfiber_wf phi Gamma T B f b :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  wf_ty phi Gamma (hfiber T B f b).
Proof.
  intros HT HB Hf Hb; destruct (hfiber_ends _ _ _ _ _ _ HT Hf Hb) as [H0 H1].
  assert (HG1 : wf_ctx phi (T :: Gamma)) by
    (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HT) | exact HT]).
  unfold hfiber; apply W_sigma; [exact HT |].
  apply W_path; [| rewrite ty_dsubst1_shift; assumption ..].
  exact (proj1 (proj2 judg_dsubst) _ _ _ (wf_ty_weaken _ _ _ _ HB HG1) dshift).
Qed.

Lemma hfiber_eq phi Gamma T T' B B' f b :
  wf_ty phi Gamma T -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  ty_eq phi Gamma (hfiber T B f b) (hfiber T' B' f b).
Proof.
  intros HT ET EB Hf Hb; destruct (hfiber_ends _ _ _ _ _ _ HT Hf Hb) as [H0 H1].
  assert (HG1 : wf_ctx phi (T :: Gamma)) by
    (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HT) | exact HT]).
  unfold hfiber; apply TE_sigma; [exact HT | exact ET |].
  apply TE_path; [now apply ty_eq_dshift, ty_eq_weaken | |];
    rewrite ty_dsubst1_shift; now apply Typing.E_refl.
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
      with (ty_ren S (ty_ren S (TPi T (ty_ren S B)))); [repeat constructor |].
    cbn; f_equal; rewrite !ty_ren_comp; now apply ty_ren_ext. }
  assert (Hb : has_ty phi (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) (var 0)
    (ty_ren S (ty_ren S B))) by (apply T_var; [exact HG3 | constructor]).
  unfold equiv; apply TE_sigma; [exact HP | apply TE_pi; [exact HT | exact ET |] |].
  - now apply ty_eq_weaken.
  - apply TE_pi; [exact HSB2 | now apply ty_eq_weaken |].
    apply contractible_eq; [now apply hfiber_wf |].
    apply hfiber_eq; [exact HSST | | | exact Hf | exact Hb];
      (apply ty_eq_weaken; [exact HG3 |]); now apply ty_eq_weaken.
Qed.
