(** Entailment of cofibrations: the judgment [φ ⊢ α] that a formula
    context, a list of cofibrations read as their conjunction, entails a
    cofibration, with examples.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4, the rules for [φ ⊢Ψ α] (p. 439); the
    examples of the left and top sides of a square are theirs (p. 438).

    The rules are the paper's natural deduction rules for hypotheses,
    ∨, ∀, the false equation [0 = 1] and reflexivity. The paper obtains
    the judgmental equality of dimension terms by equality reflection,
    [Ψ; φ ⊢ r ≡ r' : 𝕀] from [φ ⊢Ψ r = r'], and uses it through a
    conversion rule; here that equality is entailment of [r = r'], and
    the transport rule, which the paper derives and Riehl and Shulman
    (A type theory for synthetic ∞-categories, 2017) take as defining,
    stands for equality reflection and conversion together. The paper's
    weakening and cut, which it lists as admissible, are proved in
    [Stability.v]. Context extension [φ, α] is [α :: φ].

    The last rule, [E_all_fresh], is not the paper's: a dimension
    variable bound by ∀ equals no term that does not mention it, so
    [∀x.(x = r ∨ α)] gives [∀x.α]. It holds in the cube model, where ∀
    quantifies over a fresh variable, and the paper's rules do not
    derive it: they also hold in the model with the two points 0 and
    1, where [∀x.(x = 0 ∨ x = 1)] is true, so they cannot derive
    [∀x.(x = 0 ∨ x = 1) ⊢ 0 = 1]. With it, entailment is decidable and
    agrees with the cube model ([Decision.v]).

    System: CartesianInterval. Layer: specification.
    Dependencies: CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Syntax.
Import ListNotations.

(** * The rules *)

Inductive entails : list cof -> cof -> Prop :=
| E_hyp phi a :
    In a phi -> entails phi a
| E_or_l phi a b :
    entails phi a -> entails phi (cor a b)
| E_or_r phi a b :
    entails phi b -> entails phi (cor a b)
| E_or_elim phi a b c :
    entails (a :: phi) c -> entails (b :: phi) c ->
    entails phi (cor a b) -> entails phi c
| E_all_intro phi a :
    entails (map cshift phi) a -> entails phi (call a)
| E_all_elim phi a r :
    entails phi (call a) -> entails phi (csubst1 r a)
| E_absurd phi c :
    entails phi cbot -> entails phi c
| E_refl phi r :
    entails phi (ceq r r)
| E_transport phi a r s :
    entails phi (ceq r s) -> entails phi (csubst1 r a) ->
    entails phi (csubst1 s a)
| E_all_fresh phi a r :
    entails phi (call (cor (ceq (dvar 0) (dshift_dim r)) a)) ->
    entails phi (call a).

(** The newest hypothesis is entailed. *)
Lemma entails_head phi a : entails (a :: phi) a.
Proof. apply E_hyp; now left. Qed.

(** * Equality of dimension terms *)

(** The paper's [Ψ; φ ⊢ r ≡ r' : 𝕀], which equality reflection makes
    entailment of [r = r']. *)
Definition dim_conv (phi : list cof) (r s : dim) : Prop :=
  entails phi (ceq r s).

Lemma dim_conv_refl phi r : dim_conv phi r r.
Proof. apply E_refl. Qed.

Lemma dim_conv_sym phi r s : dim_conv phi r s -> dim_conv phi s r.
Proof.
  intros H.
  pose proof (E_transport phi (ceq (dvar 0) (dshift_dim r)) r s H) as T.
  unfold csubst1 in T; simpl in T; rewrite !dsubst_shift_dim in T.
  exact (T (E_refl phi r)).
Qed.

Lemma dim_conv_trans phi r s t :
  dim_conv phi r s -> dim_conv phi s t -> dim_conv phi r t.
Proof.
  intros Hrs Hst.
  pose proof (E_transport phi (ceq (dshift_dim r) (dvar 0)) s t Hst) as T.
  unfold csubst1 in T; simpl in T; rewrite !dsubst_shift_dim in T.
  exact (T Hrs).
Qed.

(** A dimension term equal to both endpoints entails [0 = 1]. *)
Lemma entails_bot01 psi r :
  entails psi (ceq r d0) -> entails psi (ceq r d1) -> entails psi cbot.
Proof. intros H0 H1; exact (E_transport psi (ceq (dvar 0) d1) r d0 H0 H1). Qed.

(** * Examples *)

(** The left side of a square lies in its left and top sides:
    [x = 0 ⊢x,y (x = 0) ∨ (y = 1)], with [y] index 0 and [x] index 1. *)
Example left_in_left_or_top :
  entails [ceq (dvar 1) d0] (cor (ceq (dvar 1) d0) (ceq (dvar 0) d1)).
Proof. apply E_or_l, E_hyp; now left. Qed.

(** The top-left corner lies in the left side:
    [x = 0, y = 1 ⊢x,y x = 0]. *)
Example corner_in_left :
  entails [ceq (dvar 0) d1; ceq (dvar 1) d0] (ceq (dvar 1) d0).
Proof. apply E_hyp; right; now left. Qed.

(** Disjunction commutes: [x = 0 ∨ x = 1 ⊢x x = 1 ∨ x = 0]. *)
Example or_comm_example :
  entails [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)]
    (cor (ceq (dvar 0) d1) (ceq (dvar 0) d0)).
Proof.
  apply (E_or_elim _ (ceq (dvar 0) d0) (ceq (dvar 0) d1)).
  - apply E_or_r, E_hyp; now left.
  - apply E_or_l, E_hyp; now left.
  - apply E_hyp; now left.
Qed.

(** Every dimension equals itself: [⊢ ∀x:𝕀. x = x]. *)
Example all_refl : entails [] (call (ceq (dvar 0) (dvar 0))).
Proof. apply E_all_intro, E_refl. Qed.

(** The false equation entails anything. *)
Example absurd_example : entails [cbot] (ceq (dvar 0) d1).
Proof. apply E_absurd, E_hyp; now left. Qed.

(** A dimension equal to every dimension is absurd:
    [∀x:𝕀. x = y ⊢y 0 = 1], instantiating [x] at [0] and at [1]. *)
Example all_eq_absurd : entails [call (ceq (dvar 0) (dvar 1))] cbot.
Proof.
  set (phi := [call (ceq (dvar 0) (dvar 1))]).
  assert (H : entails phi (call (ceq (dvar 0) (dvar 1))))
    by (apply E_hyp; now left).
  apply (dim_conv_trans phi d0 (dvar 0) d1).
  - exact (E_all_elim phi _ d0 H).
  - apply dim_conv_sym; exact (E_all_elim phi _ d1 H).
Qed.
