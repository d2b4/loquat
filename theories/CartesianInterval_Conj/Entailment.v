(** Entailment of cofibrations with conjunction, [φ ⊢Ψ α], and the
    judgment that two cofibrations are equal, [Ψ; φ ⊢ α ≡ β cofib].

    Source: Written here, following C1a's [Entailment.v], whose rules
    follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.4 (p. 439), with the four rules for cofibrations of
    §2.16 (p. 454): the formation of conjunction, which is [Syntax.v]'s
    constructor [cand], its introduction and elimination, and
    "propositional univalence", interprovable cofibrations are equal.

    The rules are C1a's, with [E_and_intro] and [E_and_elim] added.
    The paper's elimination concludes any judgment [J] from one under
    [φ, α, β]; here the only judgment is entailment. C1a's
    [E_all_fresh] is kept as it is: a conjunct [x = r] is reached by
    the elimination of conjunction under ∀ ([Examples.v]).

    The paper's equality of cofibrations has the one rule, so it is
    defined here as interprovability ([cof_eq]); that it is an
    equivalence, a congruence, and respected by entailment is proved in
    [Stability.v].

    System: CartesianInterval_Conj. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export Syntax.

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
| E_and_intro phi a b :
    entails phi a -> entails phi b -> entails phi (cand a b)
| E_and_elim phi a b c :
    entails phi (cand a b) -> entails (b :: a :: phi) c -> entails phi c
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

(** The paper's [Ψ; φ ⊢ α ≡ β cofib]: [α] and [β] are interprovable
    under [φ]. *)
Definition cof_eq (phi : list cof) (a b : cof) : Prop :=
  entails (a :: phi) b /\ entails (b :: phi) a.

(** * Derived rules *)

(** A dimension equal to both endpoints makes the hypotheses
    inconsistent. *)
Lemma entails_bot01 psi r :
  entails psi (ceq r d0) -> entails psi (ceq r d1) -> entails psi cbot.
Proof. intros H0 H1; exact (E_transport psi (ceq (dvar 0) d1) r d0 H0 H1). Qed.

(** The newest hypothesis is entailed. *)
Lemma entails_head phi a : entails (a :: phi) a.
Proof. apply E_hyp; now left. Qed.

(** The two projections of a conjunction. *)
Lemma entails_and_l phi a b : entails phi (cand a b) -> entails phi a.
Proof. intros H; apply (E_and_elim _ a b _ H), E_hyp; right; now left. Qed.

Lemma entails_and_r phi a b : entails phi (cand a b) -> entails phi b.
Proof. intros H; apply (E_and_elim _ a b _ H), entails_head. Qed.

(** The paper's [Ψ; φ ⊢ r ≡ r' : 𝕀], which equality reflection makes
    entailment of [r = r']. *)
Definition dim_conv (phi : list cof) (r s : dim) : Prop :=
  entails phi (ceq r s).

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
