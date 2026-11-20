(** Weakening in the middle of a context of D5, for D5-Lvl's weakening
    of the signature (part (l3c2) of docs/plans/d5-levels.md, Stab): a
    judgment in [Δ ++ Θ] holds in [Δ' ++ Ξ ++ Θ], its terms renamed by
    [mid (length Δ) (length Ξ)], which fixes the variables of [Δ] and
    shifts the others past [Ξ], and [Δ'] being [Δ] so renamed
    ([wk_mid_all]); and the elaborated context of a signature [P ++ T]
    is that of [T] after some types [X], a constant of [T] elaborated
    in it being its elaboration in [T] shifted past [X]
    ([sig_app_ctx]).

    Source: Written here, on D5's weakening along a well-formed
    weakening ([typing_wk], TypingProperties/DeclarativeProperties.v),
    built from [wk_step] and [wk_up], and D5-Sig's elaboration
    (Signature/Judgments.v).

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties DeclarativeBoundaries.
From Loquat.MLTTTarget.Signature Require Import Judgments.
Import DeclarativeTypingData.

(** * The elaborated context of a signature extended in front *)

Lemma sig_app_ctx P T : { X : context & (sig_ctx (P ++ T) = X ++ sig_ctx T) ×
  (forall m, sig_subst (P ++ T) (length P + m) = (sig_subst T m)⟨Nat.add (length X)⟩) }.
Proof.
  induction P as [|e P [X [HX Hs]]].
  - exists nil; split; [reflexivity |]; intros m; cbn; now rewrite rinstId'_term.
  - destruct e as [A|A t|A t]; cbn.
    1,2: exists (cons (A[sig_subst (P ++ T)]) X); split; [now rewrite HX |].
    1,2: intros m; cbn; unfold funcomp; rewrite Hs, renRen_term; apply extRen_term; intros; reflexivity.
    exists X; split; [exact HX |]; intros m; exact (Hs m).
Qed.

(** * Weakening in the middle of a context *)

(** The renaming that fixes the variables below [n] and shifts the
    others by [k]. *)
Definition mid (n k : nat) : nat -> nat := fun m => if Nat.ltb m n then m else k + m.

Lemma mid_lt n k m : m < n -> mid n k m = m.
Proof. intros H; unfold mid; destruct (Nat.ltb_spec m n); lia. Qed.

Lemma mid_add n k m : mid n k (n + m) = n + (k + m).
Proof. unfold mid; destruct (Nat.ltb_spec (n + m) n); lia. Qed.

(** A context's types, each renamed past the types after it. *)
Fixpoint ctx_mid (k : nat) (Δ : context) : context :=
  match Δ with nil => nil | cons A Δ' => cons A⟨mid (length Δ') k⟩ (ctx_mid k Δ') end.

(** Weakening past the types [Ξ], a shift by their number. *)
Lemma wk_steps (Θ Ξ : context) : { ρ : (Ξ ++ Θ) ≤ Θ & forall m, wk_to_ren ρ.(wk) m = length Ξ + m }.
Proof.
  induction Ξ as [|A Ξ [ρ Hρ]]; cbn.
  - exists wk_id; intros m; cbn; apply wk_to_ren_id.
  - exists (wk_step A ρ); intros m; cbn; unfold funcomp; now rewrite Hρ.
Qed.

(** Weakening past [Ξ] under [Δ], whose renaming is [mid]. *)
Lemma wk_mid (Θ Ξ Δ : context) :
  { ρ : (ctx_mid (length Ξ) Δ ++ Ξ ++ Θ) ≤ (Δ ++ Θ) & forall m, wk_to_ren ρ.(wk) m = mid (length Δ) (length Ξ) m }.
Proof.
  induction Δ as [|A Δ [ρ Hρ]]; cbn.
  - destruct (wk_steps Θ Ξ) as [ρ Hρ]; exists ρ; intros m; rewrite Hρ; unfold mid; destruct (Nat.ltb_spec m 0); lia.
  - assert (E : A⟨ρ⟩ = A⟨mid (length Δ) (length Ξ)⟩) by (apply extRen_term; exact Hρ).
    rewrite <- E; exists (wk_up A ρ); intros [|m]; cbn; [reflexivity |].
    unfold funcomp; rewrite Hρ; unfold mid; destruct (Nat.ltb_spec m (length Δ)), (Nat.ltb_spec (S m) (S (length Δ))); lia.
Qed.

(** The context so weakened is well formed. *)
Lemma wf_mid Θ Ξ Δ : [|-[de] Ξ ++ Θ] -> [|-[de] Δ ++ Θ] -> [|-[de] ctx_mid (length Ξ) Δ ++ Ξ ++ Θ].
Proof.
  induction Δ as [|A Δ IH]; cbn; intros HΞ HΔ; [exact HΞ |].
  pose proof (IH HΞ (boundary_ctx_ctx HΔ)) as H.
  destruct (wk_mid Θ Ξ Δ) as [ρ Hρ].
  assert (K : [ctx_mid (length Ξ) Δ ++ Ξ ++ Θ |-[de] A⟨ρ⟩])
    by (apply typing_wk; [exact (boundary_ctx_tip HΔ) | exact H]).
  replace A⟨ρ⟩ with A⟨mid (length Δ) (length Ξ)⟩ in K by (symmetry; apply extRen_term; exact Hρ).
  now apply concons.
Qed.

(** D5's four judgments, so weakened. *)
Lemma wk_mid_all Θ Ξ Δ : [|-[de] Ξ ++ Θ] -> [|-[de] Δ ++ Θ] ->
  [|-[de] ctx_mid (length Ξ) Δ ++ Ξ ++ Θ] ×
  (forall A, [Δ ++ Θ |-[de] A] -> [ctx_mid (length Ξ) Δ ++ Ξ ++ Θ |-[de] A⟨mid (length Δ) (length Ξ)⟩]) ×
  (forall t A, [Δ ++ Θ |-[de] t : A] ->
    [ctx_mid (length Ξ) Δ ++ Ξ ++ Θ |-[de] t⟨mid (length Δ) (length Ξ)⟩ : A⟨mid (length Δ) (length Ξ)⟩]) ×
  (forall A B, [Δ ++ Θ |-[de] A ≅ B] ->
    [ctx_mid (length Ξ) Δ ++ Ξ ++ Θ |-[de] A⟨mid (length Δ) (length Ξ)⟩ ≅ B⟨mid (length Δ) (length Ξ)⟩]) ×
  (forall t u A, [Δ ++ Θ |-[de] t ≅ u : A] ->
    [ctx_mid (length Ξ) Δ ++ Ξ ++ Θ |-[de] t⟨mid (length Δ) (length Ξ)⟩ ≅ u⟨mid (length Δ) (length Ξ)⟩ : A⟨mid (length Δ) (length Ξ)⟩]).
Proof.
  intros HΞ HΔ; pose proof (wf_mid Θ Ξ Δ HΞ HΔ) as H.
  destruct (wk_mid Θ Ξ Δ) as [ρ Hρ].
  assert (E : forall t, t⟨ρ⟩ = t⟨mid (length Δ) (length Ξ)⟩) by (intros; apply extRen_term; exact Hρ).
  repeat split; [exact H | ..]; intros; rewrite <- !E; apply typing_wk; assumption.
Qed.
