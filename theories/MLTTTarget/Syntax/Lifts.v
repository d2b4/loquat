(** Iterated lifts of D5's codes: [lifts n a] lifts the code [a] [n]
    times, from [U j] to [U (n + j)]. The universe case of the logical
    relation quantifies over them.

    Source: Written here. The file is D3's
    MLTTUniverses.Syntax.Lifts, unchanged but for its imports, which
    give D5's terms.

    System: MLTTTarget. Layer: syntax.
    Dependencies: MLTTTarget.AutoSubst.Extra,
    MLTTTarget.Syntax.Context, MLTTTarget.Syntax.NormalForms,
    MLTTTarget.Syntax.WeakeningLemmas, LibLogRel.Syntax.WellWeakening.

    License: MIT. *)

From Loquat.MLTTTarget.AutoSubst Require Import Extra.
From Loquat.MLTTTarget.Syntax Require Import Context NormalForms
  WeakeningLemmas.
From Loquat.LibLogRel.Syntax Require Import WellWeakening.

(** [lifts n a] is [cLift] applied [n] times to [a]. *)
Fixpoint lifts (n : nat) (a : term) : term :=
  match n with
  | 0 => a
  | S n => cLift (lifts n a)
  end.

Lemma lifts_subst n a σ : (lifts n a)[σ] = lifts n (a[σ]).
Proof. induction n as [|n ih]; cbn; [reflexivity|now rewrite ih]. Qed.

Lemma lifts_ren n a (ρ : nat -> nat) : (lifts n a)⟨ρ⟩ = lifts n (a⟨ρ⟩).
Proof. induction n as [|n ih]; cbn; [reflexivity|now rewrite ih]. Qed.

Lemma lifts_wk n a {Γ Δ} (ρ : Δ ≤ Γ) : (lifts n a)⟨ρ⟩ = lifts n (a⟨ρ⟩).
Proof. apply lifts_ren. Qed.

(** The same under a decoding. *)
Lemma el_lifts_subst n a σ : (tEl (lifts n a))[σ] = tEl (lifts n (a[σ])).
Proof. exact (f_equal tEl (lifts_subst n a σ)). Qed.

Lemma el_lifts_wk n a {Γ Δ} (ρ : Δ ≤ Γ) :
  (tEl (lifts n a))⟨ρ⟩ = tEl (lifts n (a⟨ρ⟩)).
Proof. exact (f_equal tEl (lifts_wk n a ρ)). Qed.

(** Lifting a lift lifts once more. *)
Lemma lifts_cLift n a : lifts n (cLift a) = lifts (S n) a.
Proof. induction n as [|n ih]; cbn; [reflexivity|now rewrite ih]. Qed.

Lemma whne_lifts n a : whne a -> whne (lifts n a).
Proof. intros h; induction n as [|n ih]; cbn; [exact h|now constructor]. Qed.
