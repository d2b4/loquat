(** Equal dimensions in the judgments of C2-Plain: when the cofibrations
    entail [x = σ(x)] for every dimension variable [x], a well-formed
    type is judgmentally equal to its image under [σ], a typed term to
    its image, and a Glue type's open terms to theirs, under the binder
    of their argument. Part (r1) of the experiment "Uniqueness of (a′)'s
    normal forms on C2-Plain"
    (docs/experiments/plainness-uniqueness.md).

    Source: Written here, following C2's DimConv.v (CartesianGlue) for
    the fragment, and through it Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, MSCS 31, 2021, published version, §2.5 (judgmental
    equality, pp. 440–441). Departure from C2: [unglue]'s congruence
    asks its equivalences' open terms equal, which the Glue type's
    formation types, so the motive at types carries them ([dopen_eq]),
    as Functionality.v's [open_eq] does for substitutions of terms.

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.Typing, CartesianInterval.Unifiers,
    CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval Require Export Unifiers.
From Loquat.CartesianGlue_Plain Require Export Typing.
Import ListNotations.

(** [dopen_eq φ Γ A σ]: if [A] is a Glue type, the open terms of its
    equivalence equal their images under [σ], under the binder of
    their argument. *)
Definition dopen_eq (phi : list cof) (Gamma : list ty) (A : ty) (sigma : nat -> dim) : Prop :=
  forall a T f g B, A = TGlue a T (qeqv f g) B ->
  tm_eq (a :: phi) (T :: Gamma) f (tm_dsubst sigma f) (ty_ren S B) /\
  tm_eq (a :: phi) (B :: Gamma) g (tm_dsubst sigma g) (ty_ren S T).

Theorem judg_dsubst_conv :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
     entails_unifier phi sigma ->
     ty_eq phi Gamma A (ty_dsubst sigma A) /\ dopen_eq phi Gamma A sigma) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
     entails_unifier phi sigma -> tm_eq phi Gamma t (tm_dsubst sigma t) A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *)
    intros phi Gamma HG _ sigma _; split; [apply TE_refl, W_bool, HG |].
    intros ? ? ? ? ? E; discriminate E.
  - (* W_glue *)
    intros phi Gamma a T f g B HB IHB HT IHT Hf IHf Hg IHg sigma Hs.
    destruct (entails_csubst_conv phi sigma a Hs) as [Ha1 Ha2].
    pose proof (unifier_cons _ _ a Hs) as Hs'.
    pose proof (IHf _ Hs') as Hff; pose proof (IHg _ Hs') as Hgg.
    split; [| intros ? ? ? ? ? E; injection E as <- <- <- <- <-; exact (conj Hff Hgg)].
    exact (TE_glue _ _ _ _ _ _ _ _ _ _ _ _ (W_glue _ _ _ _ _ _ _ HB HT Hf Hg) Ha1 Ha2
      (proj1 (IHT _ Hs')) Hff Hgg (proj1 (IHB _ Hs))).
  - (* T_var *) intros phi Gamma n A HG _ Hn sigma _; exact (E_refl _ _ _ _ (T_var _ _ _ _ HG Hn)).
  - (* T_true *) intros phi Gamma HG _ sigma _; exact (E_refl _ _ _ _ (T_true _ _ HG)).
  - (* T_false *) intros phi Gamma HG _ sigma _; exact (E_refl _ _ _ _ (T_false _ _ HG)).
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ IHC _ IHu _ IHv1 _ IHv2 sigma Hs.
    exact (E_if _ _ _ _ _ _ _ _ _ _ (proj1 (IHC _ Hs)) (IHu _ Hs) (IHv1 _ Hs) (IHv2 _ Hs)).
  - (* T_glue *)
    intros phi Gamma a T f g B t u HW _ _ IHu _ IHt Htu _ sigma Hs.
    destruct (entails_csubst_conv phi sigma a Hs) as [Ha1 Ha2].
    exact (E_glue _ _ _ _ _ _ _ _ _ _ _ _ HW Ha1 Ha2 (IHt _ (unifier_cons _ _ a Hs)) (IHu _ Hs)
      Htu).
  - (* T_unglue *)
    intros phi Gamma a T f g B h HW IHW Hh IHh sigma Hs.
    destruct (entails_csubst_conv phi sigma a Hs) as [Ha1 Ha2].
    destruct (proj2 (IHW _ Hs) _ _ _ _ _ eq_refl) as [Hff Hgg].
    exact (E_unglue _ _ _ _ _ _ _ _ _ _ _ _ HW Hh Ha1 Ha2 Hff Hgg (IHh _ Hs)).
  - (* T_abort *)
    intros phi Gamma A Hb HA _ sigma _; exact (E_refl _ _ _ _ (T_abort _ _ _ Hb HA)).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht IHt Hu IHu Htu _ sigma Hs.
    destruct (entails_csubst_conv phi sigma a Hs) as [Ha1 Ha2].
    destruct (entails_csubst_conv phi sigma b Hs) as [Hb1 Hb2].
    exact (E_split _ _ _ _ _ _ _ _ _ _ _ (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) Ha1 Ha2 Hb1 Hb2
      (IHt _ (unifier_cons _ _ a Hs)) (IHu _ (unifier_cons _ _ b Hs))).
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ sigma Hs; exact (E_conv _ _ _ _ _ _ (IHt _ Hs) HAB).
Qed.

Corollary ty_eq_dsubst_conv phi Gamma A sigma :
  wf_ty phi Gamma A -> entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A).
Proof. intros H Hs; exact (proj1 (proj1 (proj2 judg_dsubst_conv) _ _ _ H _ Hs)). Qed.

Corollary tm_eq_dsubst_conv phi Gamma t A sigma :
  has_ty phi Gamma t A -> entails_unifier phi sigma -> tm_eq phi Gamma t (tm_dsubst sigma t) A.
Proof. intros H Hs; exact (proj1 (proj2 (proj2 judg_dsubst_conv)) _ _ _ _ H _ Hs). Qed.

(** * Examples *)

(** Under [i = 0], the Glue type over [bool] along [i = 0], with the
    identity for both open terms, equals its instance at [i := 0]. *)
Example ty_eq_dsubst_glue :
  ty_eq [ceq (dvar 0) d0] [] (TGlue (ceq (dvar 0) d0) TBool (qeqv (var 0) (var 0)) TBool)
    (TGlue (ceq d0 d0) TBool (qeqv (var 0) (var 0)) TBool).
Proof.
  set (phi := [ceq (dvar 0) d0]).
  assert (Hv : forall psi, has_ty psi [TBool] (var 0) TBool)
    by (intros psi; apply T_var; [apply C_cons; [apply C_nil | apply W_bool, C_nil]
                                 | apply (in_here _ TBool)]).
  assert (HW : wf_ty phi [] (TGlue (ceq (dvar 0) d0) TBool (qeqv (var 0) (var 0)) TBool))
    by (apply W_glue; [apply W_bool, C_nil | apply W_bool, C_nil | apply Hv | apply Hv]).
  refine (ty_eq_dsubst_conv _ _ _ (fun k => match k with 0 => d0 | _ => dvar k end) HW _).
  intros [| k]; [apply entails_head | apply Entailment.E_refl].
Qed.
