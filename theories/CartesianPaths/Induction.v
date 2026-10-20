(** What the stability proofs of C1b share: a combined induction over
    its five judgments, the action of the three substitutions on the
    right side of the Kan equation of path types, and the substitution
    of dimension terms in a context.

    Source: Written here, for the judgments of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, as `Typing.v` states them;
    the Kan equation of path types is the paper's in §2.10, p. 447.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.Typing, CartesianPaths.SubstLaws,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Stability.
From Loquat.CartesianPaths Require Export Typing SubstLaws.
Import ListNotations.

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with has_ty_mut := Induction for has_ty Sort Prop
  with ty_eq_mut := Induction for ty_eq Sort Prop
  with tm_eq_mut := Induction for tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut,
  tm_eq_mut.

(** * The Kan equation of path types *)

Lemma dswap_comp sigma n :
  dsubst (dup (dup sigma)) (dswap n) = dsubst dswap (dup (dup sigma) n).
Proof.
  destruct n as [|[|n]]; simpl; try reflexivity.
  now destruct (sigma n).
Qed.

Lemma dins1_comp sigma n :
  dsubst (dup (dup sigma)) (dins1 n) = dsubst dins1 (dup sigma n).
Proof.
  destruct n as [|n]; simpl; try reflexivity.
  now destruct (sigma n).
Qed.

Lemma tm_dsubst_com_path sigma A a0 a1 r r' a t b :
  tm_dsubst sigma (com_path A a0 a1 r r' a t b)
  = com_path (ty_dsubst (dup (dup sigma)) A) (tm_dsubst (dup sigma) a0)
      (tm_dsubst (dup sigma) a1) (dsubst sigma r) (dsubst sigma r')
      (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  unfold com_path; simpl.
  rewrite !dsubst_up_shift, !csubst_up_shift, !tm_dsubst_up_shift.
  rewrite !ty_dsubst_comp, !tm_dsubst_comp.
  now rewrite (ty_dsubst_ext A _ _ (dswap_comp sigma)),
    !(tm_dsubst_ext _ _ _ (dins1_comp sigma)).
Qed.

Lemma tm_ren_com_path xi A a0 a1 r r' a t b :
  tm_ren xi (com_path A a0 a1 r r' a t b)
  = com_path (ty_ren xi A) (tm_ren xi a0) (tm_ren xi a1) r r' a
      (tm_ren xi t) (tm_ren xi b).
Proof.
  unfold com_path, tm_dshift; simpl.
  now rewrite <- ?ty_dsubst_ren, <- ?tm_dsubst_ren.
Qed.

Lemma tm_subst_com_path tau A a0 a1 r r' a t b :
  tm_subst tau (com_path A a0 a1 r r' a t b)
  = com_path (ty_subst (dlift (dlift tau)) A) (tm_subst (dlift tau) a0)
      (tm_subst (dlift tau) a1) r r' a (tm_subst (dlift tau) t)
      (tm_subst tau b).
Proof.
  unfold com_path; simpl.
  rewrite tm_subst_dshift, !ty_dsubst_subst, !tm_dsubst_subst.
  assert (E1 : forall n, tm_dsubst dswap (dlift (dlift tau) n) = dlift (dlift tau) n)
    by (intros n; unfold dlift, tm_dshift; rewrite !tm_dsubst_comp;
        now apply tm_dsubst_ext).
  assert (E2 : forall n, tm_dsubst dins1 (dlift tau n) = dlift (dlift tau) n)
    by (intros n; unfold dlift, tm_dshift; rewrite !tm_dsubst_comp;
        now apply tm_dsubst_ext).
  now rewrite (ty_subst_ext _ _ _ E1), !(tm_subst_ext _ _ _ E2).
Qed.

(** * Contexts under a substitution of dimension terms *)

Lemma in_ctx_dsubst sigma Gamma n A :
  in_ctx Gamma n A -> in_ctx (map (ty_dsubst sigma) Gamma) n (ty_dsubst sigma A).
Proof.
  induction 1; simpl; rewrite ty_dsubst_ren; now constructor.
Qed.

Lemma in_ctx_dshift_inv Gamma n B :
  in_ctx (dshift_ctx Gamma) n B ->
  exists A, in_ctx Gamma n A /\ B = ty_dshift A.
Proof.
  revert n B; induction Gamma as [|C Gamma IH]; intros n B H;
    inversion H; subst.
  - exists (ty_ren S C); split; [constructor | apply ty_ren_dshift].
  - destruct (IH _ _ H4) as [A' [HA ->]].
    exists (ty_ren S A'); split; [now constructor | apply ty_ren_dshift].
Qed.

Lemma dshift_ctx_dsubst sigma Gamma :
  dshift_ctx (map (ty_dsubst sigma) Gamma)
  = map (ty_dsubst (dup sigma)) (dshift_ctx Gamma).
Proof.
  unfold dshift_ctx; rewrite !map_map; apply map_ext; intros A.
  symmetry; apply ty_dsubst_up_shift.
Qed.

Lemma cshift_ctx_dsubst sigma phi :
  cshift_ctx (map (csubst sigma) phi) = map (csubst (dup sigma)) (cshift_ctx phi).
Proof. apply map_cshift_csubst. Qed.
