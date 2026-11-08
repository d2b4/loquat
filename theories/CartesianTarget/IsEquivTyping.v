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

    The proofs are LibCubical.IsEquivTyping's, taken at this row's
    judgments; the row keeps the laws of its syntax that the library
    takes.

    C4's [IsEquivTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export IdentityEquivTyping Functionality.
From Loquat.CartesianTarget Require Import Inversion.
From Loquat.LibCubical Require IsEquivTyping.
Import ListNotations.

(** * Laws of this row's syntax, which the library takes *)

Lemma is_equiv_subst1 T B f :
  ty_subst1 f (is_equiv (ty_ren S T) (ty_ren S B) (var 0)) = is_equiv T B f.
Proof.
  pose proof (ty_subst1_shift f) as E; unfold ty_subst1 in *.
  now rewrite ty_subst_is_equiv, !E.
Qed.

Lemma is_equiv_El_subst1 u :
  ty_subst1 u (is_equiv (TEl (var 0)) (TEl (var 0)) id_fun) = is_equiv (TEl u) (TEl u) id_fun.
Proof. unfold ty_subst1; now rewrite ty_subst_is_equiv. Qed.

Lemma id_is_equiv_El_subst1 u :
  tm_subst (scons u var) (id_is_equiv (TEl (var 0))) = id_is_equiv (TEl u).
Proof. now rewrite tm_subst_id_is_equiv. Qed.

(** The lemmas below are LibCubical.IsEquivTyping's, taken at this row's
    syntax, judgments, definitions, rules and lemmas: [gen x] applies
    the library's [x] to them. *)

Local Notation gen x := (x cof ty tm ty_ren tm_ren ty_subst1 (fun u t => tm_subst (scons u var) t)
  TPi TSigma TU TEl contractible hfiber equiv is_equiv var pair id_fun id_is_equiv
  in_ctx wf_ctx wf_ty has_ty ty_eq tm_eq
  (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
  ty_ren_up_shift is_equiv_subst1 is_equiv_El_subst1 id_is_equiv_El_subst1
  in_here C_cons W_U W_El T_var T_pair T_conv E_conv TE_pi TE_trans
  wf_ty_wf_ctx (proj1 (proj2 (proj2 judg_wf_ctx))) wf_sigma_inv wf_ty_weaken
  has_ty_weaken ty_eq_weaken wf_ty_subst1 ty_eq_subst1_arg tm_eq_subst1_arg
  contractible_eq hfiber_wf hfiber_eq equiv_wf id_is_equiv_typed).

(** * Proofs that a function is an equivalence *)

Lemma is_equiv_fam_wf phi Gamma T B :
  wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  wf_ty phi (TPi T (ty_ren S B) :: Gamma) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)).
Proof. apply (gen LibCubical.IsEquivTyping.is_equiv_fam_wf). Qed.

Lemma is_equiv_wf phi Gamma T B f :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  wf_ty phi Gamma (is_equiv T B f).
Proof. apply (gen LibCubical.IsEquivTyping.is_equiv_wf). Qed.

Lemma pair_equiv_typed phi Gamma T B f e :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  has_ty phi Gamma e (is_equiv T B f) -> has_ty phi Gamma (pair f e) (equiv T B).
Proof. apply (gen LibCubical.IsEquivTyping.pair_equiv_typed). Qed.

Lemma is_equiv_eq_fun phi Gamma T B f f' :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  tm_eq phi Gamma f f' (TPi T (ty_ren S B)) ->
  ty_eq phi Gamma (is_equiv T B f) (is_equiv T B f').
Proof. apply (gen LibCubical.IsEquivTyping.is_equiv_eq_fun). Qed.

Lemma is_equiv_eq_ty phi Gamma T T' B B' f :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) ->
  ty_eq phi Gamma (is_equiv T B f) (is_equiv T' B' f).
Proof. apply (gen LibCubical.IsEquivTyping.is_equiv_eq_ty). Qed.

(** Under types equal to [T] and [B], and a function equal to [f]. *)
Lemma is_equiv_eq phi Gamma T T' B B' f f' :
  wf_ty phi Gamma T -> wf_ty phi Gamma B -> wf_ty phi Gamma T' -> wf_ty phi Gamma B' ->
  ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> tm_eq phi Gamma f f' (TPi T (ty_ren S B)) ->
  ty_eq phi Gamma (is_equiv T B f) (is_equiv T' B' f').
Proof. apply (gen LibCubical.IsEquivTyping.is_equiv_eq). Qed.

(** * The identity's proof at equal codes *)

(** By functionality in the code, a variable of [TU l]. *)
Lemma id_is_equiv_code_eq phi Gamma l u u' :
  has_ty phi Gamma u (TU l) -> tm_eq phi Gamma u u' (TU l) ->
  tm_eq phi Gamma (id_is_equiv (TEl u)) (id_is_equiv (TEl u')) (is_equiv (TEl u) (TEl u) id_fun).
Proof. apply (gen LibCubical.IsEquivTyping.id_is_equiv_code_eq). Qed.
