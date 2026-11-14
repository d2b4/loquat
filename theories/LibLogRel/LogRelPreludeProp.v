(** The shape of the logical relations of D3 and D5, generic over the
    terms: a reducibility relation in [Prop] between two types, with
    the reducible equality of their terms as an argument, and
    equivalence of term relations, up to which every case of the
    relation holds. Each of those systems'
    LogicalRelation/Definition/Prelude.v re-exports these and names the
    reducibility relation for its terms.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Prelude.v at commit 9ca549d, its
    RedRel, here valued in Prop; and McTT (Jang, Gaulin, Hu and
    Pientka, McTT: A Verified Kernel for a Proof Assistant, ICFP 2025),
    file theories/Core/Semantic/PER/Definitions.v at commit 2643df3,
    whose per_univ_elem is a Prop-valued relation with its
    term relation as an argument, taken up to equivalence. Moved here
    from the copies of that file in MLTTUniverses and MLTTTarget, with
    the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

(** [RedRel term Γ A B eqTm] says that [A] and [B] are reducibly
    convertible in [Γ], with reducible equality of terms [eqTm]. Since
    [eqTm] is a relation in [Prop], a reducibility relation quantifies
    over the relations of every level without a larger Rocq universe;
    McTT's model of universes uses [Prop]'s impredicativity in the same
    way. *)
Definition RedRel (term : Set) : Type :=
  list term -> term -> term -> (term -> term -> Prop) -> Prop.

(** Two term relations are equivalent when they relate the same terms.
    Each case of the logical relation accepts any relation equivalent
    to the one it defines, as McTT's does, so that no lemma needs
    extensionality of relations. *)
Definition RelEquiv {term : Set} (R R' : term -> term -> Prop) : Prop :=
  forall t u, R t u <-> R' t u.

Lemma RelEquiv_refl {term : Set} (R : term -> term -> Prop) : RelEquiv R R.
Proof. intros t u; apply iff_refl. Qed.

Lemma RelEquiv_sym {term : Set} (R R' : term -> term -> Prop) : RelEquiv R R' -> RelEquiv R' R.
Proof. intros h t u; apply iff_sym, h. Qed.

Lemma RelEquiv_trans {term : Set} (R R' R'' : term -> term -> Prop) :
  RelEquiv R R' -> RelEquiv R' R'' -> RelEquiv R R''.
Proof. intros h h' t u; exact (iff_trans (h t u) (h' t u)). Qed.
