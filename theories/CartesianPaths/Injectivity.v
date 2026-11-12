(** Inversion of the judgmental equality of types of C1b: two equal
    path types have equal lines and equal endpoints, and [bool] equals
    no path type, unless the cofibrations of the context are
    inconsistent.

    Source: Written here, for Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, §3, rule Pa-E (p. 7), whose forced equality of
    path types asks for forced equality of their types and endpoints;
    C1b's path types are dependent over their dimension, so here their
    lines are compared under it, and the endpoints at the line's ends,
    where the paper's [Path A a0 a1] has one type [A]. C1b has no
    reduction of types, so the inversion is proved on derivations; the
    rule [TE_split] is inverted through [tm_eq_or], and the rules that
    hold under inconsistent cofibrations make the exception.

    System: CartesianPaths. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export DimStability Restriction.
Import ListNotations.

(** * The view of an equality of types *)

(** What an equality of two path types gives: equal lines and
    endpoints. *)
Definition path_eq (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm)
  (B : ty) (b0 b1 : tm) : Prop :=
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B /\
  tm_eq phi Gamma a0 b0 (ty_dsubst1 d0 A) /\
  tm_eq phi Gamma a1 b1 (ty_dsubst1 d1 A).

(** What an equality of types gives, by their heads. *)
Definition head_eq (phi : list cof) (Gamma : list ty) (A B : ty) : Prop :=
  match A, B with
  | TBool, TBool => True
  | TPath A a0 a1, TPath B b0 b1 => path_eq phi Gamma A a0 a1 B b0 b1
  | _, _ => False
  end.

(** * Path types *)

Lemma wf_path_inv phi Gamma A a0 a1 :
  wf_ty phi Gamma (TPath A a0 a1) ->
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
  has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
Proof. intros H; inversion H; subst; auto. Qed.

Lemma path_eq_refl phi Gamma A a0 a1 :
  wf_ty phi Gamma (TPath A a0 a1) -> path_eq phi Gamma A a0 a1 A a0 a1.
Proof.
  intros (HA & H0 & H1)%wf_path_inv.
  repeat split; auto using TE_refl, E_refl.
Qed.

Lemma path_eq_sym phi Gamma A a0 a1 B b0 b1 :
  path_eq phi Gamma A a0 a1 B b0 b1 -> path_eq phi Gamma B b0 b1 A a0 a1.
Proof.
  intros (HAB & H0 & H1); repeat split; [now apply TE_sym | |];
    eapply E_conv; [apply E_sym, H0 | | apply E_sym, H1 |];
    now apply ty_eq_dsubst1.
Qed.

Lemma path_eq_trans phi Gamma A a0 a1 B b0 b1 C c0 c1 :
  path_eq phi Gamma A a0 a1 B b0 b1 -> path_eq phi Gamma B b0 b1 C c0 c1 ->
  path_eq phi Gamma A a0 a1 C c0 c1.
Proof.
  intros (HAB & HA0 & HA1) (HBC & HB0 & HB1); repeat split.
  - now apply TE_trans with B.
  - apply E_trans with b0; [assumption |].
    apply E_conv with (ty_dsubst1 d0 B); [assumption |].
    now apply ty_eq_dsubst1, TE_sym.
  - apply E_trans with b1; [assumption |].
    apply E_conv with (ty_dsubst1 d1 B); [assumption |].
    now apply ty_eq_dsubst1, TE_sym.
Qed.

(** Under inconsistent cofibrations, any two path types are equal. *)
Lemma path_eq_absurd phi Gamma A a0 a1 B b0 b1 :
  entails phi cbot ->
  wf_ty phi Gamma (TPath A a0 a1) -> wf_ty phi Gamma (TPath B b0 b1) ->
  path_eq phi Gamma A a0 a1 B b0 b1.
Proof.
  intros Hbot (HA & HA0 & HA1)%wf_path_inv (HB & HB0 & HB1)%wf_path_inv.
  assert (HAB : ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B)
    by (apply TE_absurd; auto; exact (entails_shift _ _ Hbot)).
  repeat split; [assumption | |].
  - apply (E_trans _ _ _ abort); [now apply E_absurd | apply E_sym].
    apply E_absurd; [assumption |]; eapply T_conv; [apply HB0 |].
    now apply ty_eq_dsubst1, TE_sym.
  - apply (E_trans _ _ _ abort); [now apply E_absurd | apply E_sym].
    apply E_absurd; [assumption |]; eapply T_conv; [apply HB1 |].
    now apply ty_eq_dsubst1, TE_sym.
Qed.

(** Path types equal on each side of a disjunction are equal. *)
Lemma path_eq_or phi Gamma a b A a0 a1 B b0 b1 :
  entails phi (cor a b) ->
  wf_ty phi Gamma (TPath A a0 a1) -> wf_ty phi Gamma (TPath B b0 b1) ->
  path_eq (a :: phi) Gamma A a0 a1 B b0 b1 ->
  path_eq (b :: phi) Gamma A a0 a1 B b0 b1 ->
  path_eq phi Gamma A a0 a1 B b0 b1.
Proof.
  intros Hab (HA & HA0 & HA1)%wf_path_inv (HB & HB0 & HB1)%wf_path_inv
    (HABa & H0a & H1a) (HABb & H0b & H1b).
  assert (HAB : ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B).
  { apply (TE_split _ _ _ _ (cshift a) (cshift b)); auto.
    exact (entails_shift _ _ Hab). }
  repeat split; [assumption | |].
  - apply (tm_eq_or _ _ a b); auto using wf_ty_dsubst1.
    eapply T_conv; [apply HB0 |]; now apply ty_eq_dsubst1, TE_sym.
  - apply (tm_eq_or _ _ a b); auto using wf_ty_dsubst1.
    eapply T_conv; [apply HB1 |]; now apply ty_eq_dsubst1, TE_sym.
Qed.

(** * Inversion *)

Theorem ty_eq_inv phi Gamma A B :
  ty_eq phi Gamma A B -> entails phi cbot \/ head_eq phi Gamma A B.
Proof.
  induction 1 as [phi Gamma A HA | phi Gamma A B _ IH
    | phi Gamma A B C _ IH1 _ IH2 | phi Gamma A A' a0 a0' a1 a1' HAA' _ H0 H1
    | phi Gamma A B Hbot _ _ | phi Gamma A B a b Hab HA HB _ IHa _ IHb].
  - right; destruct A; [exact I | now apply path_eq_refl].
  - destruct IH as [Hbot | IH]; [now left | right].
    destruct A, B; try contradiction; [exact I | now apply path_eq_sym].
  - destruct IH1 as [Hbot | IH1]; [now left |].
    destruct IH2 as [Hbot | IH2]; [now left | right].
    destruct A, B, C; try contradiction; [exact I |].
    eapply path_eq_trans; eassumption.
  - right; now repeat split.
  - now left.
  - destruct IHa as [Ha | Ha], IHb as [Hb | Hb].
    + left; now apply (E_or_elim _ a b).
    + right; destruct A, B; try contradiction; [exact I |].
      apply (path_eq_or _ _ a b); auto.
      apply path_eq_absurd; auto using wf_ty_cof_cons.
    + right; destruct A, B; try contradiction; [exact I |].
      apply (path_eq_or _ _ a b); auto.
      apply path_eq_absurd; auto using wf_ty_cof_cons.
    + right; destruct A, B; try contradiction; [exact I |].
      now apply (path_eq_or _ _ a b).
Qed.

(** * In consistent cofibrations *)

Corollary path_eq_inv phi Gamma A a0 a1 B b0 b1 :
  ~ entails phi cbot ->
  ty_eq phi Gamma (TPath A a0 a1) (TPath B b0 b1) ->
  path_eq phi Gamma A a0 a1 B b0 b1.
Proof. intros Hc H; now destruct (ty_eq_inv _ _ _ _ H). Qed.

Corollary bool_path_neq phi Gamma A a0 a1 :
  ~ entails phi cbot -> ~ ty_eq phi Gamma TBool (TPath A a0 a1).
Proof. intros Hc H; now destruct (ty_eq_inv _ _ _ _ H). Qed.
