(** Distinct type formers of C4 (C4's Norm, part (n4a),
    docs/plans/c4-norm.md): under no cofibration hypotheses, types with
    different heads among [bool], Π, Σ, path types, the circle and the
    universes are never equal, and two universes that are equal have one
    level. Both sides of an equal pair are related by the completeness
    model at the identity substitution and the environment of reflected
    variables (NbeFundamental.v, NbeSemComplete.v), whose relation has
    no clause between different heads. No inversion of type equality is
    used, which is needed since a decoding [TEl a] may equal a type of
    any head.

    Source: Written here, following C4-SNe's Completeness.v
    (CartesianUniverses_SNe), its theorems [ty_eq_bool_path],
    [ty_eq_bool_U] and [ty_eq_path_U], at all of C4's type formers.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundamental,
    CartesianUniverses.NbeSemComplete, CartesianUniverses.Typing,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeFundamental.
From Loquat.CartesianUniverses Require Import NbeSemComplete Typing ContextLaws SyntaxLaws.
Import ListNotations.

(** * Heads of type formers *)

(** The head of a type former, a universe's with its level; decodings
    and Glue types have none, since they may equal a type of any head. *)
Definition former_head (A : ty) : option nat :=
  match A with
  | TBool => Some 0
  | TPi _ _ => Some 1
  | TSigma _ _ => Some 2
  | TPath _ _ _ => Some 3
  | TS1 => Some 4
  | TU j => Some (5 + j)
  | _ => None
  end.

(** The relation at a type has no clause between different heads. *)
Lemma teq_former l A rho delta B rho' delta' R : teq l A rho delta B rho' delta' R ->
  forall n m, former_head A = Some n -> former_head B = Some m -> n = m.
Proof.
  intros D n m Ha Hb; destruct A, B; cbn in Ha, Hb; try discriminate;
    injection Ha as <-; injection Hb as <-; try reflexivity;
    inversion D; subst; reflexivity.
Qed.

(** * Distinct formers are not equal *)

Theorem ty_eq_former Gamma A B n m : ty_eq [] Gamma A B ->
  former_head A = Some n -> former_head B = Some m -> n = m.
Proof.
  intros H Ha Hb.
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ H) dvar) as Hs.
  rewrite dctx_id, !ty_dsubst_id in Hs; destruct Hs as (HG & l & Hl).
  assert (Hsat : Instances.sat dvar []) by apply Instances.sat_nil.
  assert (Gr : cereg (cenv_ctx Gamma (fun k => k))) by apply cereg_cenv_ctx.
  destruct (Hl _ _ _ _ _ Hsat Gr Gr (csub_per_env _ (csem_ctx_csctx _ _ _ HG Hsat))) as (R & D).
  rewrite !ty_subst_id in D; exact (teq_former _ _ _ _ _ _ _ _ D _ _ Ha Hb).
Qed.

Corollary ty_eq_U_level Gamma l j : ty_eq [] Gamma (TU l) (TU j) -> l = j.
Proof.
  intros H; pose proof (ty_eq_former _ _ _ _ _ H eq_refl eq_refl) as E; injection E as E; exact E.
Qed.

Corollary ty_eq_bool_pi Gamma A B : ~ ty_eq [] Gamma TBool (TPi A B).
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_bool_U Gamma l : ~ ty_eq [] Gamma TBool (TU l).
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_pi_sigma Gamma A B A' B' : ~ ty_eq [] Gamma (TPi A B) (TSigma A' B').
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_path_s1 Gamma A a0 a1 : ~ ty_eq [] Gamma (TPath A a0 a1) TS1.
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.
