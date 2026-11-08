(** The type [is_equiv T B f] of C5's proofs that a function is an
    equivalence, typed: well-formed, the family of [equiv T B] over
    functions, and equal at equal types and equal functions; a function
    paired with such a proof is an equivalence; and the identity's
    proof is equal at equal codes, which the typing of [com_u]
    ([ComUTyping.v]) needs.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (Voevodsky's equivalences, p. 443). The
    equalities come from [EquivTyping.v]'s, for the types, and from
    [Functionality.v], for the function and the code.

    C4's [IsEquivTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export IdentityEquivTyping Functionality.
Import ListNotations.

(** * Proofs that a function is an equivalence *)

Lemma is_equiv_subst1 T B f :
  ty_subst1 f (is_equiv (ty_ren S T) (ty_ren S B) (var 0)) = is_equiv T B f.
Proof.
  pose proof (ty_subst1_shift f) as E; unfold ty_subst1 in *.
  now rewrite ty_subst_is_equiv, !E.
Qed.

Lemma is_equiv_fam_wf phi Gamma T B :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  wf_ty phi (TPi T (ty_ren S B) :: Gamma) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)).
Proof.
  intros HT HB; pose proof (equiv_wf _ _ _ _ HT HB) as HE; unfold equiv in HE.
  inversion HE as [| | ? ? ? ? _ HF | | | | | | | | | | ]; subst; exact HF.
Qed.

Lemma is_equiv_wf phi Gamma T B f :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  wf_ty phi Gamma (is_equiv T B f).
Proof.
  intros HT HB Hf; pose proof (wf_ty_wf_ctx _ _ _ HT) as HG; rewrite <- is_equiv_subst1.
  apply (wf_ty_subst _ _ _ _ _ (is_equiv_fam_wf _ _ _ _ HT HB)); [| exact HG].
  now apply subst_ok_one.
Qed.

Lemma pair_equiv_typed phi Gamma T B f e :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma e (is_equiv T B f) -> has_ty phi Gamma (pair f e) (equiv T B).
Proof.
  intros HT HB Hf He; pose proof (equiv_wf _ _ _ _ HT HB) as HE; unfold equiv in HE |- *.
  inversion HE as [| | ? ? ? ? HP HF | | | | | | | | | | ]; subst.
  apply T_pair; [exact HP | exact HF | exact Hf |].
  eapply has_ty_at; [exact He | symmetry; apply is_equiv_subst1].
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
  { eapply has_ty_at; [exact (has_ty_weaken _ _ _ _ _ Hf HG1) |].
    cbn [ty_ren]; now rewrite ty_ren_up_shift. }
  assert (Hv : has_ty phi (B :: Gamma) (var 0) (ty_ren S B))
    by (apply T_var; [exact HG1 | apply in_here]).
  unfold is_equiv; apply TE_pi; [exact HB | exact EB |].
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
  intros Hu E; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hu) as HG.
  assert (HG1 : wf_ctx phi (TU l :: Gamma)) by (apply C_cons; [exact HG | now apply W_U]).
  assert (Hv : has_ty phi (TU l :: Gamma) (id_is_equiv (TEl (var 0)))
    (is_equiv (TEl (var 0)) (TEl (var 0)) id_fun))
    by (apply id_is_equiv_typed, (W_El _ _ l), T_var; [exact HG1 | apply in_here]).
  pose proof (tm_eq_subst1_arg _ _ _ _ _ _ _ HG Hv Hu E) as H.
  unfold ty_subst1 in H; rewrite !tm_subst_id_is_equiv, ty_subst_is_equiv in H.
  exact H.
Qed.

