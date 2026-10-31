(** Inversion of the typing judgment of C3: a derivation of [t : B]
    ends, up to equality of types, in the rule of [t]'s head; and a
    [λ], a pair or a path abstraction typed, under no cofibration
    hypotheses, at a type of its own head has its body, components or
    line typed at that type's parts. Part (d5) of C3's Dec
    (docs/plans/c3-dec.md): the decision of type equality
    (TypeDecision.v) reads [pi_inj] and [sigma_inj].

    Source: Written here, following C2's Inversion.v (CartesianGlue),
    which follows C1c's Inversion.v (CartesianPiSigma), with the rules
    of [base], [loop] and [s1ind]. As in C2, the injectivity of type
    formers (Injectivity.v) holds under no cofibration hypotheses,
    where the view of a type by its head is total, so the inversions
    at a type of the term's head, and [pi_inj] and [sigma_inj], are
    stated there.

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.Presupposition,
    CartesianCircle.Injectivity, CartesianCircle.KanTyping,
    CartesianCircle.TypingInversion, CartesianCircle.Renaming,
    CartesianCircle.ContextLaws, CartesianCircle.DimStability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export Presupposition Injectivity KanTyping.
From Loquat.CartesianCircle Require Import TypingInversion Renaming ContextLaws DimStability.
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
  | glue a t u =>
      exists T f B, X = TGlue a T f B /\ wf_ty phi Gamma (TGlue a T f B) /\
        has_ty phi Gamma u B /\ has_ty (a :: phi) Gamma t T /\
        tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B
  | unglue a f g =>
      exists T B, X = B /\ has_ty (a :: phi) Gamma f (equiv T B) /\
        has_ty phi Gamma g (TGlue a T f B)
  | tbase | tloop _ => wf_ctx phi Gamma /\ X = TS1
  | s1ind C b l x =>
      wf_ty phi (TS1 :: Gamma) C /\ has_ty phi Gamma b (ty_subst1 tbase C) /\
      has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) /\
      tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) /\
      tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) /\
      has_ty phi Gamma x TS1 /\ X = ty_subst1 x C
  | abort => entails phi cbot /\ wf_ty phi Gamma X
  | tsplit a t b u =>
      entails phi (cor a b) /\ wf_ty phi Gamma X /\
      has_ty (a :: phi) Gamma t X /\ has_ty (b :: phi) Gamma u X /\
      tm_eq (b :: a :: phi) Gamma t u X
  end.

Theorem has_ty_inv phi Gamma t B :
  has_ty phi Gamma t B -> exists X, typed_as phi Gamma t X /\ ty_eq phi Gamma X B.
Proof.
  intros H; assert (Hrc : exists X, typed_as phi Gamma t X /\ (X = B \/ ty_eq phi Gamma X B)).
  { induction H as [| | | | | | | | | | | | | | | | | | | phi Gamma t A B _ (X & HX & HXA) HAB];
      [solve [eexists; split; [cbn; repeat split; eauto 10 | left; reflexivity]] .. |].
    exists X; split; [exact HX | right].
    destruct HXA as [-> | HXA]; [exact HAB | exact (TE_trans _ _ _ _ _ HXA HAB)]. }
  destruct Hrc as (X & HX & [-> | HXB]); [| now exists X].
  exists B; split; [exact HX | exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ H))].
Qed.

(** * Families under the binder *)

(** Two families equal at the variable of their domain are equal under
    the binder. *)
Lemma fam_eq_binder Gamma A B A' B' :
  wf_ty [] Gamma A ->
  fam_eq [] (A :: Gamma) (ty_ren S A) (ty_ren (up_ren S) B) (ty_ren S A')
    (ty_ren (up_ren S) B') ->
  ty_eq [] (A :: Gamma) B B'.
Proof.
  intros HA [_ H]; pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  specialize (H (var 0) HG' (T_var _ _ _ _ HG' (in_here _ _))).
  now rewrite !ty_subst1_var0_shift in H.
Qed.

Theorem pi_inj Gamma A B A' B' :
  ty_eq [] Gamma (TPi A B) (TPi A' B') -> ty_eq [] Gamma A A' /\ ty_eq [] (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA _]%wf_pi_inv _].
  pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  split; [exact (proj1 (pi_eq_inv _ _ _ _ _ E)) |].
  apply (fam_eq_binder _ _ _ A' _ HA), pi_eq_inv.
  exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) HG' E).
Qed.

Theorem sigma_inj Gamma A B A' B' :
  ty_eq [] Gamma (TSigma A B) (TSigma A' B') ->
  ty_eq [] Gamma A A' /\ ty_eq [] (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [[HA _]%wf_sigma_inv _].
  pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HG'.
  split; [exact (proj1 (sigma_eq_inv _ _ _ _ _ E)) |].
  apply (fam_eq_binder _ _ _ A' _ HA), sigma_eq_inv.
  exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift Gamma A) HG' E).
Qed.

(** * Introductions at a type of their head *)

Theorem lam_inv Gamma t A B :
  has_ty [] Gamma (lam t) (TPi A B) -> has_ty [] (A :: Gamma) t B.
Proof.
  intros H; pose proof (has_ty_wf_ty _ _ _ _ H) as [HA _]%wf_pi_inv.
  destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & Ht) & E).
  destruct (pi_inj _ _ _ _ _ E) as [EA EB].
  exact (has_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA (TE_sym _ _ _ _ EA) _ _
    (T_conv _ _ _ _ _ Ht EB)).
Qed.

Theorem pair_inv Gamma u v A B :
  has_ty [] Gamma (pair u v) (TSigma A B) ->
  has_ty [] Gamma u A /\ has_ty [] Gamma v (ty_subst1 u B).
Proof.
  intros H; destruct (has_ty_inv _ _ _ _ H) as (X & (A' & B' & -> & HA' & HB' & Hu & Hv) & E).
  destruct (sigma_inj _ _ _ _ _ E) as [EA EB]; split; [exact (T_conv _ _ _ _ _ Hu EA) |].
  exact (T_conv _ _ _ _ _ Hv (ty_eq_subst1 _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA') EB Hu)).
Qed.

Theorem plam_inv Gamma t A a0 a1 :
  has_ty [] Gamma (plam t) (TPath A a0 a1) ->
  has_ty [] (dshift_ctx Gamma) t A /\
  tm_eq [] Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) /\
  tm_eq [] Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A).
Proof.
  intros H; destruct (has_ty_inv _ _ _ _ H) as (X & (A' & b0 & b1 & -> & Ht & E0 & E1) & E).
  destruct (path_eq_inv _ _ _ _ _ _ _ E) as (EA & F0 & F1).
  split; [exact (T_conv _ _ _ _ _ Ht EA) | split].
  - apply (E_conv _ _ _ _ (ty_dsubst1 d0 A')); [exact (E_trans _ _ _ _ _ _ E0 F0) |].
    now apply ty_eq_dsubst1.
  - apply (E_conv _ _ _ _ (ty_dsubst1 d1 A')); [exact (E_trans _ _ _ _ _ _ E1 F1) |].
    now apply ty_eq_dsubst1.
Qed.
