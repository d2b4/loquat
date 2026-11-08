(** Examples of entailment with conjunction and of equal cofibrations:
    equations that the paper names, C1a's rule [E_all_fresh] reached
    through a conjunction, and the two equations of cofibrations that
    the Kan operation of identity types needs at its boundary.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version: the equations [(α ∨ (0 = 1)) ≡ α] and
    [(α₁ ∨ α₂) ≡ (α₂ ∨ α₁)] of §2.4 (p. 438), and the Kan operation of
    §2.16 (p. 455), whose cofibration [(α ∧ αt⟨r'/z⟩) ∨ (r = r' ∧ αb)]
    must equal [αb] under [r = r'] and [αt⟨r'/z⟩] under [α].

    System: CartesianInterval_Conj. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Stability.
Import ListNotations.

(** * Conjunction *)

(** Conjunction commutes: [x = 0 ∧ y = 1 ⊢x,y y = 1 ∧ x = 0]. *)
Example and_comm_example :
  entails [cand (ceq (dvar 1) d0) (ceq (dvar 0) d1)]
    (cand (ceq (dvar 0) d1) (ceq (dvar 1) d0)).
Proof.
  apply (E_and_elim _ (ceq (dvar 1) d0) (ceq (dvar 0) d1)); [apply entails_head|].
  apply E_and_intro; [apply entails_head | apply E_hyp; right; now left].
Qed.

(** A disjunct whose conjunct puts the bound variable equal to another
    term is dropped under ∀: [∀x.((x = y ∧ y = 0) ∨ y = 1) ⊢y ∀x.y = 1],
    with [x] index 0 under the binder and [y] index 1 there. *)
Example all_fresh_and :
  entails [call (cor (cand (ceq (dvar 0) (dvar 1)) (ceq (dvar 1) d0)) (ceq (dvar 1) d1))]
    (call (ceq (dvar 1) d1)).
Proof.
  apply (E_all_fresh _ _ (dvar 0)).
  apply (all_mono _ (cor (cand (ceq (dvar 0) (dvar 1)) (ceq (dvar 1) d0)) (ceq (dvar 1) d1)));
    [apply entails_head|].
  apply (E_or_elim _ (cand (ceq (dvar 0) (dvar 1)) (ceq (dvar 1) d0)) (ceq (dvar 1) d1));
    [| apply E_or_r, entails_head | apply entails_head].
  apply E_or_l; exact (entails_and_l _ _ _ (entails_head _ _)).
Qed.

(** * Equal cofibrations *)

(** [(α ∨ (0 = 1)) ≡ α], the paper's p. 438. *)
Example or_bot_eq phi a : cof_eq phi (cor a cbot) a.
Proof.
  split; [| apply E_or_l, entails_head].
  apply (E_or_elim _ a cbot); [apply entails_head | apply E_absurd, entails_head | apply entails_head].
Qed.

(** [(α₁ ∨ α₂) ≡ (α₂ ∨ α₁)], the paper's p. 438. *)
Example or_comm_eq phi a b : cof_eq phi (cor a b) (cor b a).
Proof.
  split; [apply (E_or_elim _ a b) | apply (E_or_elim _ b a)];
    solve [apply E_or_l, entails_head | apply E_or_r, entails_head | apply entails_head].
Qed.

(** * The boundary of the Kan operation of identity types *)

(** Under [r = r'], the cofibration of a composition in an identity
    type equals the cofibration [αb] of its base, given that the tube's
    cofibration [αt], under the bound [z], equals [αb] t [z := r] where
    [α] holds. *)
Example id_kan_boundary_base phi a t b r r' :
  cof_eq (a :: phi) (csubst1 r t) b ->
  cof_eq (ceq r r' :: phi)
    (cor (cand a (csubst1 r' t)) (cand (ceq r r') b)) b.
Proof.
  intros [Hfw _]; split.
  - apply (E_or_elim _ (cand a (csubst1 r' t)) (cand (ceq r r') b));
      [| exact (entails_and_r _ _ _ (entails_head _ _)) | apply entails_head].
    apply (E_and_elim _ a (csubst1 r' t)); [apply entails_head|].
    apply (entails_cut _ (csubst1 r t)).
    + apply (E_transport _ _ r'); [| apply entails_head].
      apply dim_conv_sym, E_hyp; do 4 right; now left.
    + apply (entails_weaken _ _ Hfw); intros c [<- | [<- | Hc]];
        [now left | right; right; now left | do 6 right; exact Hc].
  - apply E_or_r, E_and_intro; [apply E_hyp; right; now left | apply entails_head].
Qed.

(** Under [α], it equals the tube's cofibration t [z := r'], given that
    this equals [αb] where [α] and [r = r'] hold. *)
Example id_kan_boundary_tube phi a t b r r' :
  cof_eq (ceq r r' :: a :: phi) (csubst1 r' t) b ->
  cof_eq (a :: phi)
    (cor (cand a (csubst1 r' t)) (cand (ceq r r') b)) (csubst1 r' t).
Proof.
  intros [_ Hbw]; split.
  - apply (E_or_elim _ (cand a (csubst1 r' t)) (cand (ceq r r') b));
      [exact (entails_and_r _ _ _ (entails_head _ _)) | | apply entails_head].
    apply (E_and_elim _ (ceq r r') b); [apply entails_head|].
    apply (entails_weaken _ _ Hbw); intros c [<- | [<- | [<- | Hc]]];
      [now left | right; now left | do 4 right; now left | do 5 right; exact Hc].
  - apply E_or_l, E_and_intro; [apply E_hyp; right; now left | apply entails_head].
Qed.
