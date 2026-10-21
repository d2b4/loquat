(** Inversion of the typing judgment of C1b: a derivation of [t : B]
    ends, up to conversion, in the rule of [t]'s head; and under
    inconsistent cofibrations a typed term has every well-formed type.

    Source: Written here, for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. The rule [T_conv] can follow any rule, so the type the
    head's rule gives is related to [B] by equality or by judgmental
    equality: C1b has no lemma that a typed term's type is well formed,
    which reflexivity would need. Under [0 = 1] the type can change to
    any well-formed one, through [TE_absurd], once the derivation is
    rebuilt at a type known to be well formed.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.Normalization, CartesianPaths.CtxConv,
    CartesianPaths.Injectivity, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianPaths Require Export CtxConv Injectivity.
From Loquat.CartesianPaths Require Import Normalization.
Import ListNotations.

(** * The last rule of a derivation *)

(** Equal, or judgmentally equal. *)
Definition ty_eq_rc (phi : list cof) (Gamma : list ty) (A B : ty) : Prop :=
  A = B \/ ty_eq phi Gamma A B.

(** The premises of the rule of [t]'s head, with [X] the type it
    gives. *)
Definition typed_as (phi : list cof) (Gamma : list ty) (t : tm) (X : ty) : Prop :=
  match t with
  | var n => wf_ctx phi Gamma /\ in_ctx Gamma n X
  | ttrue | tfalse => wf_ctx phi Gamma /\ X = TBool
  | tif C u v1 v2 =>
      wf_ty phi (TBool :: Gamma) C /\ has_ty phi Gamma u TBool /\
      has_ty phi Gamma v1 (ty_subst1 ttrue C) /\
      has_ty phi Gamma v2 (ty_subst1 tfalse C) /\ X = ty_subst1 u C
  | plam t =>
      exists A a0 a1, X = TPath A a0 a1 /\
        has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A /\
        tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) /\
        tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A)
  | papp t r =>
      exists A a0 a1, has_ty phi Gamma t (TPath A a0 a1) /\ X = ty_dsubst1 r A
  | com A r r' a t b => kan_ok phi Gamma A r r' a t b /\ X = ty_dsubst1 r' A
  | abort => entails phi cbot /\ wf_ty phi Gamma X
  | tsplit a t b u =>
      entails phi (cor a b) /\ wf_ty phi Gamma X /\
      has_ty (a :: phi) Gamma t X /\ has_ty (b :: phi) Gamma u X /\
      tm_eq (b :: a :: phi) Gamma t u X
  end.

Theorem has_ty_inv phi Gamma t B :
  has_ty phi Gamma t B -> exists X, typed_as phi Gamma t X /\ ty_eq_rc phi Gamma X B.
Proof.
  induction 1 as [| | | | | | | | | phi Gamma t A B _ (X & HX & HXA) HAB];
    try solve [eexists; split; [simpl; eauto 10 | left; reflexivity]].
  - eexists; split; [simpl; repeat split; eauto | left; reflexivity].
  - exists X; split; [exact HX | right].
    destruct HXA as [-> | HXA]; [exact HAB | exact (TE_trans _ _ _ _ _ HXA HAB)].
Qed.

(** The rule of [t]'s head gives [t] its type. *)
Lemma typed_as_has_ty phi Gamma t X : typed_as phi Gamma t X -> has_ty phi Gamma t X.
Proof.
  destruct t; simpl.
  - intros [HG Hn]; now apply T_var.
  - intros [HG ->]; now apply T_true.
  - intros [HG ->]; now apply T_false.
  - intros (HC & Hu & H1 & H2 & ->); now apply T_if.
  - intros (A & a0 & a1 & -> & Ht & H0 & H1); now apply T_plam.
  - intros (A & a0 & a1 & Ht & ->); eapply T_papp; exact Ht.
  - intros [Hk ->]; now apply has_ty_kan.
  - intros [Hbot HX]; now apply T_abort.
  - intros (Hab & HX & Ht & Hu & Htu); now apply T_split.
Qed.

(** * Retyping under inconsistent cofibrations *)

Lemma entails_cshift_bot phi :
  entails phi cbot -> entails (cshift_ctx phi) cbot.
Proof. intros H; exact (entails_shift _ _ H). Qed.

Lemma entails_bot_cons phi a : entails phi cbot -> entails (a :: phi) cbot.
Proof. intros H; exact (entails_weaken _ _ H _ (incl_tl _ (incl_refl _))). Qed.

Lemma wf_ty_subst1 phi Gamma C u :
  wf_ty phi (TBool :: Gamma) C -> has_ty phi Gamma u TBool ->
  wf_ty phi Gamma (ty_subst1 u C).
Proof.
  intros HC Hu; pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  exact (wf_ty_subst _ _ _ _ _ HC (subst_ok_one _ _ _ _ HG Hu) HG).
Qed.

(** The path type [Path bool true true], well formed in any
    well-formed context. *)
Lemma wf_ty_path_bool phi Gamma :
  wf_ctx phi Gamma -> wf_ty phi Gamma (TPath TBool ttrue ttrue).
Proof.
  intros HG; apply W_path; [apply W_bool, wf_ctx_dshift, HG | |]; now apply T_true.
Qed.

Theorem has_ty_absurd phi Gamma t A B :
  entails phi cbot -> has_ty phi Gamma t A -> wf_ty phi Gamma B -> has_ty phi Gamma t B.
Proof.
  intros Hbot Ht; revert Hbot B; induction Ht as
    [phi Gamma n A HG Hn | phi Gamma HG | phi Gamma HG
    | phi Gamma C u v1 v2 HC Hu _ H1 _ H2 _
    | phi Gamma A t a0 a1 Ht IHt H0 H1
    | phi Gamma A a0 a1 t r Ht IHt
    | phi Gamma A r r' a t b HA Ht _ Hb _ Htb
    | phi Gamma A Hbot' HA
    | phi Gamma A a t b u Hab HA Ht IHt Hu IHu Htu
    | phi Gamma t A B' Ht IHt HAB];
    intros Hbot B HB.
  - apply (T_conv _ _ _ A); [now apply T_var |].
    apply TE_absurd; [exact Hbot | exact (in_ctx_wf _ _ _ _ HG Hn) | exact HB].
  - apply (T_conv _ _ _ TBool); [now apply T_true |].
    apply TE_absurd; [exact Hbot | apply W_bool, HG | exact HB].
  - apply (T_conv _ _ _ TBool); [now apply T_false |].
    apply TE_absurd; [exact Hbot | apply W_bool, HG | exact HB].
  - apply (T_conv _ _ _ (ty_subst1 u C)); [now apply T_if |].
    apply TE_absurd; [exact Hbot | exact (wf_ty_subst1 _ _ _ _ HC Hu) | exact HB].
  - pose proof (has_ty_wf_ctx _ _ _ _ Ht) as HG'.
    assert (Ht' : has_ty (cshift_ctx phi) (dshift_ctx Gamma) t TBool)
      by (apply IHt; [apply entails_cshift_bot, Hbot | apply W_bool, HG']).
    pose proof (has_ty_dsubst1 _ _ _ _ d0 Ht') as Ht0.
    pose proof (has_ty_dsubst1 _ _ _ _ d1 Ht') as Ht1.
    apply (T_conv _ _ _ (TPath TBool (tm_dsubst1 d0 t) (tm_dsubst1 d1 t))).
    + apply T_plam; [exact Ht' | apply E_refl, Ht0 | apply E_refl, Ht1].
    + apply TE_absurd; [exact Hbot | apply W_path; [apply W_bool, HG' | exact Ht0 | exact Ht1]
        | exact HB].
  - pose proof (has_ty_wf_ctx _ _ _ _ Ht) as HG.
    apply (T_conv _ _ _ TBool); [| apply TE_absurd; [exact Hbot | apply W_bool, HG | exact HB]].
    apply (T_papp _ _ TBool ttrue ttrue t r), IHt; [exact Hbot | apply wf_ty_path_bool, HG].
  - apply (T_conv _ _ _ (ty_dsubst1 r' A)); [now apply T_com |].
    apply TE_absurd; [exact Hbot | apply wf_ty_dsubst1, HA | exact HB].
  - now apply T_abort.
  - apply T_split; [exact Hab | exact HB | | |].
    + apply IHt; [now apply entails_bot_cons | now apply wf_ty_cof_cons].
    + apply IHu; [now apply entails_bot_cons | now apply wf_ty_cof_cons].
    + apply (E_conv _ _ _ _ A); [exact Htu |].
      apply TE_absurd; [now apply entails_bot_cons, entails_bot_cons
        | now apply wf_ty_cof_cons, wf_ty_cof_cons | now apply wf_ty_cof_cons, wf_ty_cof_cons].
  - now apply IHt.
Qed.
