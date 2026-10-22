(** Inversion of the typing judgment of C1c: a derivation of [t : B]
    ends, up to equality of types, in the rule of [t]'s head; and a
    [λ], a pair or a path abstraction typed at a type of its own head
    has its body, components or line typed at that type's parts.

    Source: Written here, following C1b's [Inversion.v]
    (CartesianPaths), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. The rule [T_conv] can follow any rule, so the type the
    head's rule gives is judgmentally equal to [B]; unlike C1b, C1c
    proves that a typed term's type is well formed (Presupposition.v),
    so reflexivity covers a derivation that ends in the head's rule.
    The families of two equal Π or Σ types are equal under the binder,
    from Injectivity.v's comparison at each typed argument, read in the
    context extended by the domain at its variable; under inconsistent
    cofibrations every two well-formed types are equal.

    System: CartesianPiSigma. Layer: syntactic metatheory.
    Dependencies: CartesianPiSigma.Presupposition,
    CartesianPiSigma.Injectivity, CartesianPiSigma.TypingInversion,
    CartesianPiSigma.KanTyping, CartesianPiSigma.Renaming,
    CartesianPiSigma.ContextLaws, CartesianPiSigma.SubstLaws,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianPiSigma Require Export Presupposition Injectivity KanTyping.
From Loquat.CartesianPiSigma Require Import TypingInversion Renaming ContextLaws SubstLaws.
Import ListNotations.

(** * The last rule of a derivation *)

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
  | lam t =>
      exists A B, X = TPi A B /\ wf_ty phi Gamma A /\ has_ty phi (A :: Gamma) t B
  | app t u =>
      exists A B, has_ty phi Gamma t (TPi A B) /\ has_ty phi Gamma u A /\
        X = ty_subst1 u B
  | pair u v =>
      exists A B, X = TSigma A B /\ wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B /\
        has_ty phi Gamma u A /\ has_ty phi Gamma v (ty_subst1 u B)
  | fst t => exists B, has_ty phi Gamma t (TSigma X B)
  | snd t => exists A B, has_ty phi Gamma t (TSigma A B) /\ X = ty_subst1 (fst t) B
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

Lemma typed_as_has_ty phi Gamma t X : typed_as phi Gamma t X -> has_ty phi Gamma t X.
Proof.
  destruct t; cbn.
  - intros [HG Hn]; now apply T_var.
  - intros [HG ->]; now apply T_true.
  - intros [HG ->]; now apply T_false.
  - intros (HC & Hu & H1 & H2 & ->); now apply T_if.
  - intros (A & B & -> & HA & Ht); now apply T_lam.
  - intros (A & B & Ht & Hu & ->); eapply T_app; eassumption.
  - intros (A & B & -> & HA & HB & Hu & Hv); now apply T_pair.
  - intros (B & Ht); eapply T_fst; exact Ht.
  - intros (A & B & Ht & ->); eapply T_snd; exact Ht.
  - intros (A & a0 & a1 & -> & Ht & H0 & H1); now apply T_plam.
  - intros (A & a0 & a1 & Ht & ->); eapply T_papp; exact Ht.
  - intros [Hk ->]; now apply has_ty_kan.
  - intros [Hbot HX]; now apply T_abort.
  - intros (Hab & HX & Ht & Hu & Htu); now apply T_split.
Qed.

Theorem has_ty_inv phi Gamma t B :
  has_ty phi Gamma t B -> exists X, typed_as phi Gamma t X /\ ty_eq phi Gamma X B.
Proof.
  intros H; assert (Hrc : exists X, typed_as phi Gamma t X /\ (X = B \/ ty_eq phi Gamma X B)).
  { induction H as [| | | | | | | | | | | | | | phi Gamma t A B _ (X & HX & HXA) HAB];
      [solve [eexists; split; [cbn; repeat split; eauto 10 | left; reflexivity]] .. |].
    exists X; split; [exact HX | right].
    destruct HXA as [-> | HXA]; [exact HAB | exact (TE_trans _ _ _ _ _ HXA HAB)]. }
  destruct Hrc as (X & HX & [-> | HXB]); [| now exists X].
  exists B; split; [exact HX | exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ H))].
Qed.

(** * Families under the binder *)

(** Two families equal at the variable of their domain are equal under
    the binder. *)
Lemma fam_eq_binder phi Gamma A B A' B' :
  wf_ty phi Gamma A ->
  fam_eq phi (A :: Gamma) (ty_ren S A) (ty_ren (up_ren S) B) (ty_ren S A')
    (ty_ren (up_ren S) B') ->
  ty_eq phi (A :: Gamma) B B'.
Proof.
  intros HA [_ H]; pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  specialize (H (var 0) HG' (T_var _ _ _ _ HG' (in_here _ _))).
  now rewrite !ty_subst1_var0_shift in H.
Qed.

Section Heads.

Variables (phi : list cof) (Gamma : list ty) (A B A' B' : ty).

(** Under inconsistent cofibrations, the parts of two well-formed
    types of one binding head are equal. *)
Lemma binder_absurd :
  entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  wf_ty phi Gamma A' -> wf_ty phi (A' :: Gamma) B' ->
  ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  intros Hbot HA HB HA' HB'; pose proof (wf_ty_wf_ctx _ _ _ HA) as HG.
  assert (E : ty_eq phi Gamma A A') by exact (TE_absurd _ _ _ _ Hbot HA HA').
  split; [exact E |]; apply TE_absurd; [exact Hbot | exact HB |].
  exact (wf_ty_binder _ _ _ _ HG HA E _ HB').
Qed.

Theorem pi_inj :
  ty_eq phi Gamma (TPi A B) (TPi A' B') -> ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA HB]%wf_pi_inv [HA' HB']%wf_pi_inv].
  pose proof (wf_ty_wf_ctx _ _ _ HA) as HG.
  destruct (ty_eq_inv _ _ _ _ E) as [Hbot | [EA _]]; [now apply binder_absurd |].
  split; [exact EA |].
  pose proof (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) (C_cons _ _ _ HG HA) E) as E'.
  destruct (ty_eq_inv _ _ _ _ E') as [Hbot | Hf]; [now apply binder_absurd |].
  exact (fam_eq_binder _ _ _ _ _ _ HA Hf).
Qed.

Theorem sigma_inj :
  ty_eq phi Gamma (TSigma A B) (TSigma A' B') ->
  ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA HB]%wf_sigma_inv [HA' HB']%wf_sigma_inv].
  pose proof (wf_ty_wf_ctx _ _ _ HA) as HG.
  destruct (ty_eq_inv _ _ _ _ E) as [Hbot | [EA _]]; [now apply binder_absurd |].
  split; [exact EA |].
  pose proof (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) (C_cons _ _ _ HG HA) E) as E'.
  destruct (ty_eq_inv _ _ _ _ E') as [Hbot | Hf]; [now apply binder_absurd |].
  exact (fam_eq_binder _ _ _ _ _ _ HA Hf).
Qed.

End Heads.

(** * Introductions at a type of their head *)

Theorem lam_inv phi Gamma t A B :
  has_ty phi Gamma (lam t) (TPi A B) -> has_ty phi (A :: Gamma) t B.
Proof.
  intros H; pose proof (has_ty_wf_ty _ _ _ _ H) as [HA _]%wf_pi_inv.
  destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & Ht) & E).
  destruct (pi_inj _ _ _ _ _ _ E) as [EA EB].
  exact (has_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA (TE_sym _ _ _ _ EA) _ _
    (T_conv _ _ _ _ _ Ht EB)).
Qed.

Theorem pair_inv phi Gamma u v A B :
  has_ty phi Gamma (pair u v) (TSigma A B) ->
  has_ty phi Gamma u A /\ has_ty phi Gamma v (ty_subst1 u B).
Proof.
  intros H; destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & HB' & Hu & Hv) & E).
  destruct (sigma_inj _ _ _ _ _ _ E) as [EA EB]; split; [exact (T_conv _ _ _ _ _ Hu EA) |].
  exact (T_conv _ _ _ _ _ Hv (ty_eq_subst1 _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA') EB Hu)).
Qed.

Theorem plam_inv phi Gamma t A a0 a1 :
  has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A /\
  tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) /\
  tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A).
Proof.
  intros H; pose proof (has_ty_wf_ty _ _ _ _ H) as (HA & H0 & H1)%wf_path_inv.
  destruct (has_ty_inv _ _ _ _ H) as (X & (A' & b0 & b1 & -> & Ht & E0 & E1) & E).
  destruct (ty_eq_inv _ _ _ _ E) as [Hbot | (EA & F0 & F1)].
  - pose proof (has_ty_wf_ty _ _ _ _ Ht) as HA'.
    assert (Ht' : has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A)
      by exact (T_conv _ _ _ _ _ Ht (TE_absurd _ _ _ _ (entails_cshift_bot _ Hbot) HA' HA)).
    split; [exact Ht' | split].
    + apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; auto using has_ty_dsubst1.
    + apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; auto using has_ty_dsubst1.
  - split; [exact (T_conv _ _ _ _ _ Ht EA) | split].
    + apply (E_conv _ _ _ _ (ty_dsubst1 d0 A')); [exact (E_trans _ _ _ _ _ _ E0 F0) |].
      now apply ty_eq_dsubst1.
    + apply (E_conv _ _ _ _ (ty_dsubst1 d1 A')); [exact (E_trans _ _ _ _ _ _ E1 F1) |].
      now apply ty_eq_dsubst1.
Qed.
