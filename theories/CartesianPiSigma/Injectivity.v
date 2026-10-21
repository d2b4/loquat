(** Inversion of the judgmental equality of types of C1c: two equal Π
    or Σ types have equal domains and families equal at every typed
    argument, two equal path types have equal lines and endpoints, and
    types of different heads are not equal, unless the cofibrations of
    the context are inconsistent.

    Source: Written here, following C1b's [Injectivity.v] and the case
    split on a disjunction of C1b's [Restriction.v], for Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3 (p. 6),
    whose forced equality of Π, Σ and path types asks for forced
    equality of their parts. C1c has no reduction of types, so the
    inversion is proved on derivations; the rule [TE_split] is inverted
    through [tm_eq_or], and the rules that hold under inconsistent
    cofibrations make the exception. Departure: the families of Π and
    Σ types are compared at each typed argument, not under the binder,
    since the lemma that an equality presupposes the typing of its
    sides, which the symmetry of an equality under the binder would
    need to convert its context, is proved from this file
    (Presupposition.v).

    System: CartesianPiSigma. Layer: syntactic metatheory.
    Dependencies: CartesianPiSigma.Substitution,
    CartesianPiSigma.DimStability, CartesianPiSigma.CofStability,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianPiSigma Require Export Substitution DimStability CofStability.
Import ListNotations.

(** * Substitution of one term, and case analysis on a cofibration *)

Lemma wf_ty_subst1 phi Gamma A B v :
  wf_ctx phi Gamma -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma v A ->
  wf_ty phi Gamma (ty_subst1 v B).
Proof.
  intros HG HB Hv.
  exact (proj1 (proj2 judg_subst) _ _ _ HB _ _ (subst_ok_one _ _ _ _ HG Hv) HG).
Qed.

Lemma ty_eq_subst1 phi Gamma A B B' v :
  wf_ctx phi Gamma -> ty_eq phi (A :: Gamma) B B' -> has_ty phi Gamma v A ->
  ty_eq phi Gamma (ty_subst1 v B) (ty_subst1 v B').
Proof.
  intros HG HB Hv.
  exact (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ HB _ _
    (subst_ok_one _ _ _ _ HG Hv) HG).
Qed.

Lemma wf_ty_cof_cons phi a Gamma A : wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
Proof.
  intros H; apply (proj1 (proj2 judg_cof_le) _ _ _ H).
  apply cof_le_incl; intros x Hx; now right.
Qed.

(** Two terms equal on each side of a disjunction are equal. *)
Lemma tm_eq_or phi Gamma a b t u A :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hab HA Ht Hu Ha Hb.
  apply (E_trans _ _ _ (tsplit a t b t)); [now apply E_split_eta |].
  apply (E_trans _ _ _ (tsplit a u b u)); [| apply E_sym; now apply E_split_eta].
  apply E_split; auto using E_hyp, in_eq.
  apply T_split; auto using has_ty_cof_weaken.
  apply Typing.E_refl; auto using has_ty_cof_weaken.
Qed.

(** * The view of an equality of types *)

(** What an equality of two Π or two Σ types gives: equal domains, and
    families equal at each argument. *)
Definition fam_eq (phi : list cof) (Gamma : list ty) (A B A' B' : ty) : Prop :=
  ty_eq phi Gamma A A' /\
  forall v, wf_ctx phi Gamma -> has_ty phi Gamma v A ->
    ty_eq phi Gamma (ty_subst1 v B) (ty_subst1 v B').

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
  | TPi A B, TPi A' B' => fam_eq phi Gamma A B A' B'
  | TSigma A B, TSigma A' B' => fam_eq phi Gamma A B A' B'
  | TPath A a0 a1, TPath B b0 b1 => path_eq phi Gamma A a0 a1 B b0 b1
  | _, _ => False
  end.

(** * Π and Σ types *)

Lemma wf_pi_inv phi Gamma A B :
  wf_ty phi Gamma (TPi A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_sigma_inv phi Gamma A B :
  wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma fam_eq_refl phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> fam_eq phi Gamma A B A B.
Proof.
  intros HA HB; split; [now apply TE_refl |].
  intros v HG Hv; apply TE_refl; exact (wf_ty_subst1 _ _ _ _ _ HG HB Hv).
Qed.

Lemma fam_eq_sym phi Gamma A B A' B' :
  fam_eq phi Gamma A B A' B' -> fam_eq phi Gamma A' B' A B.
Proof.
  intros [HA HB]; split; [now apply TE_sym |].
  intros v HG Hv; apply TE_sym, HB; [exact HG |].
  apply (T_conv _ _ _ A'); [exact Hv | now apply TE_sym].
Qed.

Lemma fam_eq_trans phi Gamma A B A' B' A'' B'' :
  fam_eq phi Gamma A B A' B' -> fam_eq phi Gamma A' B' A'' B'' ->
  fam_eq phi Gamma A B A'' B''.
Proof.
  intros [HA HB] [HA' HB']; split; [now apply TE_trans with A' |].
  intros v HG Hv; apply TE_trans with (ty_subst1 v B'); [now apply HB |].
  apply HB'; [exact HG | now apply (T_conv _ _ _ A)].
Qed.

(** Under inconsistent cofibrations, any two families are equal. *)
Lemma fam_eq_absurd phi Gamma A B A' B' :
  entails phi cbot ->
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  wf_ty phi Gamma A' -> wf_ty phi (A' :: Gamma) B' ->
  fam_eq phi Gamma A B A' B'.
Proof.
  intros Hbot HA HB HA' HB'; assert (E : ty_eq phi Gamma A A') by now apply TE_absurd.
  split; [exact E |]; intros v HG Hv; apply TE_absurd; [exact Hbot | |].
  - exact (wf_ty_subst1 _ _ _ _ _ HG HB Hv).
  - exact (wf_ty_subst1 _ _ _ _ _ HG HB' (T_conv _ _ _ _ _ Hv E)).
Qed.

(** Families equal on each side of a disjunction are equal. *)
Lemma fam_eq_or phi Gamma a b A B A' B' :
  entails phi (cor a b) ->
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  wf_ty phi Gamma A' -> wf_ty phi (A' :: Gamma) B' ->
  fam_eq (a :: phi) Gamma A B A' B' -> fam_eq (b :: phi) Gamma A B A' B' ->
  fam_eq phi Gamma A B A' B'.
Proof.
  intros Hab HA HB HA' HB' [Ea Fa] [Eb Fb].
  assert (E : ty_eq phi Gamma A A') by now apply (TE_split _ _ _ _ a b).
  split; [exact E |]; intros v HG Hv; apply (TE_split _ _ _ _ a b); [exact Hab | | | |].
  - exact (wf_ty_subst1 _ _ _ _ _ HG HB Hv).
  - exact (wf_ty_subst1 _ _ _ _ _ HG HB' (T_conv _ _ _ _ _ Hv E)).
  - apply Fa; [now apply wf_ctx_cof_weaken | now apply has_ty_cof_weaken].
  - apply Fb; [now apply wf_ctx_cof_weaken | now apply has_ty_cof_weaken].
Qed.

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
  repeat split; auto using TE_refl, Typing.E_refl.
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

(** The view of two types each equal under one side of a disjunction,
    or inconsistent there. *)
Lemma head_eq_or phi Gamma a b A B :
  entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  entails (a :: phi) cbot \/ head_eq (a :: phi) Gamma A B ->
  entails (b :: phi) cbot \/ head_eq (b :: phi) Gamma A B ->
  entails phi cbot \/ head_eq phi Gamma A B.
Proof.
  intros Hab HA HB Ia Ib.
  destruct Ia as [Ha | Ha], Ib as [Hb | Hb]; [left; now apply (E_or_elim _ a b) | right..];
    destruct A, B; try contradiction; try exact I;
    repeat match goal with
    | H : wf_ty _ _ (TPi _ _) |- _ => apply wf_pi_inv in H as [? ?]
    | H : wf_ty _ _ (TSigma _ _) |- _ => apply wf_sigma_inv in H as [? ?]
    end;
    first [ apply (fam_eq_or _ _ a b) | apply (path_eq_or _ _ a b) ]; auto;
    first [ apply fam_eq_absurd | apply path_eq_absurd ]; auto using wf_ty_cof_cons.
Qed.

Theorem ty_eq_inv phi Gamma A B :
  ty_eq phi Gamma A B -> entails phi cbot \/ head_eq phi Gamma A B.
Proof.
  induction 1 as [phi Gamma A HA | phi Gamma A B _ IH
    | phi Gamma A B C _ IH1 _ IH2 | phi Gamma A A' B B' HA HAA' _ HBB' _
    | phi Gamma A A' B B' HA HAA' _ HBB' _
    | phi Gamma A A' a0 a0' a1 a1' HAA' _ H0 H1
    | phi Gamma A B Hbot _ _ | phi Gamma A B a b Hab HA HB _ IHa _ IHb].
  - right; destruct A; [exact I | | | now apply path_eq_refl].
    + apply wf_pi_inv in HA as [? ?]; now apply fam_eq_refl.
    + apply wf_sigma_inv in HA as [? ?]; now apply fam_eq_refl.
  - destruct IH as [Hbot | IH]; [now left | right].
    destruct A, B; try contradiction; try exact I;
      first [ now apply fam_eq_sym | now apply path_eq_sym ].
  - destruct IH1 as [Hbot | IH1]; [now left |].
    destruct IH2 as [Hbot | IH2]; [now left | right].
    destruct A, B, C; try contradiction; try exact I;
      first [ eapply fam_eq_trans; eassumption | eapply path_eq_trans; eassumption ].
  - right; split; [exact HAA' |]; intros v HG Hv; exact (ty_eq_subst1 _ _ _ _ _ _ HG HBB' Hv).
  - right; split; [exact HAA' |]; intros v HG Hv; exact (ty_eq_subst1 _ _ _ _ _ _ HG HBB' Hv).
  - right; now repeat split.
  - now left.
  - exact (head_eq_or _ _ _ _ _ _ Hab HA HB IHa IHb).
Qed.

(** * In consistent cofibrations *)

Corollary pi_eq_inv phi Gamma A B A' B' :
  ~ entails phi cbot -> ty_eq phi Gamma (TPi A B) (TPi A' B') ->
  fam_eq phi Gamma A B A' B'.
Proof. intros Hc H; now destruct (ty_eq_inv _ _ _ _ H). Qed.

Corollary sigma_eq_inv phi Gamma A B A' B' :
  ~ entails phi cbot -> ty_eq phi Gamma (TSigma A B) (TSigma A' B') ->
  fam_eq phi Gamma A B A' B'.
Proof. intros Hc H; now destruct (ty_eq_inv _ _ _ _ H). Qed.

Corollary path_eq_inv phi Gamma A a0 a1 B b0 b1 :
  ~ entails phi cbot ->
  ty_eq phi Gamma (TPath A a0 a1) (TPath B b0 b1) ->
  path_eq phi Gamma A a0 a1 B b0 b1.
Proof. intros Hc H; now destruct (ty_eq_inv _ _ _ _ H). Qed.

(** Types of different heads are not equal. *)
Example bool_pi_neq A B : ~ ty_eq [] [] TBool (TPi A B).
Proof.
  intros H; destruct (ty_eq_inv _ _ _ _ H) as [Hc | Hc]; [| exact Hc].
  discriminate (entails_sound _ _ Hc dvar (fun c (Hin : In c []) => match Hin with end)).
Qed.
