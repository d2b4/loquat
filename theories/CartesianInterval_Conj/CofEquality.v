(** The laws of the equality of cofibrations: an equivalence, a
    congruence for the connectives, stable under weakening and
    substitution, and respected by entailment on both sides.

    Source: Written here. The laws are what Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.16, use of its rule of
    "propositional univalence" (p. 454) in the Kan operation of
    identity types (p. 455): that a judgment under [α] holds under an
    equal [β].

    System: CartesianInterval_Conj. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export Stability.

Lemma cof_eq_refl phi a : cof_eq phi a a.
Proof. split; apply entails_head. Qed.

Lemma cof_eq_sym phi a b : cof_eq phi a b -> cof_eq phi b a.
Proof. intros [H1 H2]; now split. Qed.

Lemma cof_eq_trans phi a b c : cof_eq phi a b -> cof_eq phi b c -> cof_eq phi a c.
Proof.
  intros [Hab Hba] [Hbc Hcb]; split.
  - exact (entails_hyp_le _ _ _ _ Hab Hbc).
  - exact (entails_hyp_le _ _ _ _ Hcb Hba).
Qed.

(** Equal cofibrations are entailed together, and as hypotheses entail
    the same: a judgment under one holds under the other. *)
Theorem cof_eq_entails phi a b : cof_eq phi a b -> entails phi a -> entails phi b.
Proof. intros [Hab _] Ha; exact (entails_cut _ _ _ Ha Hab). Qed.

Theorem cof_eq_hyp phi a b c :
  cof_eq phi a b -> entails (a :: phi) c -> entails (b :: phi) c.
Proof. intros [_ Hba] Hc; exact (entails_hyp_le _ _ _ _ Hba Hc). Qed.

Lemma cof_eq_weaken phi psi a b : cof_eq phi a b -> incl phi psi -> cof_eq psi a b.
Proof.
  intros [Hab Hba] Hinc; split; (eapply entails_weaken; [eassumption|]);
    apply incl_cons; [now left | | now left |]; now apply incl_tl.
Qed.

Lemma cof_eq_le phi psi a b : cof_eq phi a b -> cof_le psi phi -> cof_eq psi a b.
Proof.
  intros [Hab Hba] Hle; split;
    [exact (entails_le _ _ _ Hab (cof_le_cons _ _ _ Hle))
    | exact (entails_le _ _ _ Hba (cof_le_cons _ _ _ Hle))].
Qed.

Theorem cof_eq_subst phi a b sigma :
  cof_eq phi a b ->
  cof_eq (map (csubst sigma) phi) (csubst sigma a) (csubst sigma b).
Proof. intros [Hab Hba]; split; [exact (entails_subst _ _ Hab sigma) | exact (entails_subst _ _ Hba sigma)]. Qed.

(** A congruence for the connectives. *)
Lemma cof_eq_or phi a a' b b' :
  cof_eq phi a a' -> cof_eq phi b b' -> cof_eq phi (cor a b) (cor a' b').
Proof.
  intros [Ha Ha'] [Hb Hb']; split.
  - apply (E_or_elim _ a b); [| | apply entails_head].
    + apply E_or_l; apply (entails_weaken _ _ Ha); intros x [<- | Hx]; [now left | right; now right].
    + apply E_or_r; apply (entails_weaken _ _ Hb); intros x [<- | Hx]; [now left | right; now right].
  - apply (E_or_elim _ a' b'); [| | apply entails_head].
    + apply E_or_l; apply (entails_weaken _ _ Ha'); intros x [<- | Hx]; [now left | right; now right].
    + apply E_or_r; apply (entails_weaken _ _ Hb'); intros x [<- | Hx]; [now left | right; now right].
Qed.

Lemma cof_eq_and phi a a' b b' :
  cof_eq phi a a' -> cof_eq phi b b' -> cof_eq phi (cand a b) (cand a' b').
Proof.
  intros [Ha Ha'] [Hb Hb']; split.
  - apply (E_and_elim _ a b); [apply entails_head|].
    apply E_and_intro; [apply (entails_weaken _ _ Ha) | apply (entails_weaken _ _ Hb)];
      intros x [<- | Hx]; [right; now left | now right; right; right | now left | now right; right; right].
  - apply (E_and_elim _ a' b'); [apply entails_head|].
    apply E_and_intro; [apply (entails_weaken _ _ Ha') | apply (entails_weaken _ _ Hb')];
      intros x [<- | Hx]; [right; now left | now right; right; right | now left | now right; right; right].
Qed.

Lemma cof_eq_all phi a b :
  cof_eq (cshift_ctx phi) a b -> cof_eq phi (call a) (call b).
Proof.
  intros [Hab Hba]; split; (eapply all_mono; [apply entails_head|]); simpl.
  - apply (entails_weaken _ _ Hab); intros x [<- | Hx]; [now left | right; now right].
  - apply (entails_weaken _ _ Hba); intros x [<- | Hx]; [now left | right; now right].
Qed.
