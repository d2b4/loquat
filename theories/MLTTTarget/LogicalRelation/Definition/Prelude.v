(** The shape of D5's logical relation: a reducibility relation in
    [Prop] between two types, with the reducible equality of their
    terms as an argument, and equivalence of term relations, up to
    which every case of the relation holds.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Prelude.v at commit 9ca549d, its
    RedRel, here valued in Prop; and McTT (Jang, Gaulin, Hu and
    Pientka, McTT: A Verified Kernel for a Proof Assistant, ICFP 2025),
    file theories/Core/Semantic/PER/Definitions.v at commit 2643df3,
    whose per_univ_elem is a Prop-valued relation with its
    term relation as an argument, taken up to equivalence.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Prelude,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.

(** [R Γ A B eqTm] says that [A] and [B] are reducibly convertible in
    [Γ], with reducible equality of terms [eqTm]. Since [eqTm] is a
    relation in [Prop], a reducibility relation quantifies over the
    relations of every level without a larger Rocq universe; McTT's
    model of universes uses [Prop]'s impredicativity in the same way. *)
Definition RedRel : Type :=
  context -> term -> term -> (term -> term -> Prop) -> Prop.

(** Two term relations are equivalent when they relate the same terms.
    Each case of the logical relation accepts any relation equivalent
    to the one it defines, as McTT's does, so that no lemma needs
    extensionality of relations. *)
Definition RelEquiv (R R' : term -> term -> Prop) : Prop :=
  forall t u, R t u <-> R' t u.

Lemma RelEquiv_refl R : RelEquiv R R.
Proof. intros t u; reflexivity. Qed.

Lemma RelEquiv_sym R R' : RelEquiv R R' -> RelEquiv R' R.
Proof. intros h t u; symmetry; apply h. Qed.

Lemma RelEquiv_trans R R' R'' :
  RelEquiv R R' -> RelEquiv R' R'' -> RelEquiv R R''.
Proof. intros h h' t u; etransitivity; [apply h | apply h']. Qed.
