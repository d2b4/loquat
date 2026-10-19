(** Notations for the judgments of the systems built from LogRel-Coq,
    typing, conversion, neutral conversion and reduction, as classes
    indexed by a tag, so that declarative and algorithmic judgments
    share them, generic over the terms: each class takes the type of
    terms as its first parameter, which the systems fill in with their
    own.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Notations.v at commit 9ca549d, without the classes of the
    logical relation and validity. Moved here from the copies of
    Notations.v in MLTT, MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses
    and MLTTTarget, with the terms made a parameter of each class and
    of the inductive [class].

    System: LibLogRel. Layer: specification.
    Dependencies: none.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

(** We have several families of definitions. We discriminate them by using an opaque tag as a phantom type.

All notations come in two versions: the tagged and the untagged one. The untagged one can be used in input only,
ideally wisely in cases where there is only one instance at hand. The tagged one is used systematically in printing,
and can be used in input when disambiguation is desired. *)

Variant tag := mkTag.

(** The classes of a judgment: a type, or a term of the given type. *)
Inductive class (term : Set) := istype | isterm : term -> class term.
Arguments istype {term}.
Arguments isterm {term}.

Declare Scope typing_scope.
Delimit Scope typing_scope with ty.

Declare Scope declarative_scope.
Delimit Scope declarative_scope with de.
Close Scope declarative_scope.

Open Scope typing_scope.

(** ** Typing *)
Class WfContext (term : Set) (ta : tag) := wf_context : list term -> Set.
Class WfType (term : Set) (ta : tag) := wf_type : list term -> term -> Set.
Class Typing (term : Set) (ta : tag) := typing : list term -> term -> term -> Set.
Class Inferring (term : Set) (ta : tag) := inferring : list term -> term -> term -> Set.
Class InferringRed (term : Set) (ta : tag) := infer_red : list term -> term -> term -> Set.
Class Checking (term : Set) (ta : tag) := check : list term -> term -> term -> Set.
Class ConvType (term : Set) (ta : tag) := conv_type : list term -> term -> term -> Set.
Class ConvTypeRed (term : Set) (ta : tag) := conv_type_red : list term -> term -> term -> Set.
Class ConvTerm (term : Set) (ta : tag) := conv_term : list term -> term -> term -> term -> Set.
Class ConvTermRed (term : Set) (ta : tag) := conv_term_red : list term -> term -> term -> term -> Set.
Class ConvNeu (term : Set) (ta : tag) := conv_neu : list term -> term -> term -> term -> Set.
Class ConvNeuRed (term : Set) (ta : tag) := conv_neu_red : list term -> term -> term -> term -> Set.
Class ConvNeuConv (term : Set) (ta : tag) := conv_neu_ty : list term -> term -> term -> term -> Set.

(** The context Γ is well-formed *)
Notation "[ |- Γ ]" := (wf_context Γ)
  (at level 0, Γ at level 50, only parsing) : typing_scope.
Notation "[ |-[ ta  ] Γ ]" := (wf_context (ta := ta) Γ)
  (at level 0, ta, Γ at level 50) : typing_scope.
(** The contexts Γ and Δ are convertible *)
Reserved Notation "[ |- Γ ≅ Δ ]" (at level 0, Γ, Δ at level 50).
Reserved Notation "[ |-[ ta  ] Γ ≅ Δ ]" (at level 0, ta, Γ, Δ at level 50).
(** The type A is well-formed in Γ *)
Notation "[ Γ |- A ]" := (wf_type Γ A)
  (at level 0, Γ, A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ]" := (wf_type (ta := ta) Γ A)
  (at level 0, ta, Γ, A at level 50) : typing_scope.

(** The term t has type A in Γ *)
Notation "[ Γ |- t : A ]" := (typing Γ A t)
  (at level 0, Γ, t, A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t : A ]" :=
  (typing (ta := ta) Γ A t) (at level 0, ta, Γ, t, A at level 50) : typing_scope.

(** Term or type t is well-formed at class A in Γ *)
Reserved Notation "[ Γ |- t ∈ A ]" (at level 0, Γ, t, A at level 50).
(** Term or type t is well-formed at class A in Γ *)
Reserved Notation "[ Γ |-[ ta  ] t ∈ A ]" (at level 0, ta, Γ, t, A at level 50).

(** The term t checks against type A in Γ *)
Notation "[ Γ |- t ◃ A ]" := (check Γ A t)
  (at level 0, Γ, t, A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t ◃ A ]" :=
  (check (ta := ta) Γ A t) (at level 0, ta, Γ, t, A at level 50) : typing_scope.
(** The term t infers A in Γ *)
Notation "[ Γ |- t ▹ A ]" := (inferring Γ A t)
  (at level 0, Γ, t, A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t ▹ A ]" :=
  (inferring (ta := ta) Γ A t) (at level 0, ta, Γ, t, A at level 50) : typing_scope.
(** The term t infers the reduced A in Γ *)
Notation "[ Γ |- t ▹h A ]" := (infer_red Γ A t) (at level 0, Γ, t, A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t ▹h A ]" := (infer_red (ta := ta) Γ A t) (at level 0, ta, Γ, t, A at level 50) : typing_scope.
(** Types A and B are convertible in Γ *)
Notation "[ Γ |- A ≅ B ]" := (conv_type Γ A B)
  (at level 0, Γ, A, B at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ≅ B ]" := (conv_type (ta := ta) Γ A B)
  (at level 0, ta, Γ, A, B at level 50) : typing_scope.
(** Types in whnf A and B are convertible in Γ *)
Notation "[ Γ |- A '≅h' B ]" := (conv_type_red Γ A B) (at level 0, Γ, A, B at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A '≅h' B ]" := (conv_type_red (ta := ta) Γ A B) (at level 0, ta, Γ, A, B at level 50) : typing_scope.
(** Terms t and t' are convertible in Γ *)
Notation "[ Γ |- t ≅ t' : A ]" := (conv_term Γ A t t')
  (at level 0, Γ, t, t', A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t ≅ t' : A ]" := (conv_term (ta := ta) Γ A t t')
  (at level 0, ta, Γ, t, t', A at level 50) : typing_scope.
(** Terms or types t and t' are convertible at class A in Γ *)
Reserved Notation "[ Γ |- t ≅ u ∈ A ]" (at level 0, Γ, t, u, A at level 50).
(** Terms or types t and t' are convertible at class A in Γ *)
Reserved Notation "[ Γ |-[ ta  ] t ≅ u ∈ A ]" (at level 0, ta, Γ, t, u, A at level 50).
(** Whnfs t and t' are convertible in Γ *)
Notation "[ Γ |- t '≅h' t' : A ]" := (conv_term_red Γ A t t') (at level 0, Γ, t, t', A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t '≅h' t' : A ]" := (conv_term_red (ta := ta) Γ A t t') (at level 0, ta, Γ, t, t', A at level 50) : typing_scope.
(** Neutral n and n' are convertible in Γ, inferring the type A *)
Notation "[ Γ |- n ~ n' ▹ A ]" := (conv_neu Γ A n n')
  (at level 0, Γ, n, n', A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] n ~ n' ▹ A ]" := (conv_neu (ta := ta) Γ A n n')
  (at level 0, ta, Γ, n, n', A at level 50) : typing_scope.
(** Neutral n and n' are convertible in Γ, inferring the reduced type A *)
Notation "[ Γ |- n '~h' n' ▹ A ]" := (conv_neu_red Γ A n n') (at level 0, Γ, n, n', A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] n '~h' n' ▹ A ]" := (conv_neu_red (ta := ta) Γ A n n') (at level 0, ta, Γ, n, n', A at level 50) : typing_scope.
(** Neutral n and n' are convertible in Γ at type A *)
Notation "[ Γ |- n ~ n' : A ]" := (conv_neu_ty Γ A n n')
  (at level 0, Γ, n, n', A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] n ~ n' : A ]" := (conv_neu_ty (ta := ta) Γ A n n')
  (at level 0, ta, Γ, n, n', A at level 50) : typing_scope.

(** ** Untyped Conversion *)

(** Types/terms t and u are convertible *)
Reserved Notation "[ t ≅ u ]" (at level 0, t, u at level 50).
(** Types/terms in whnf t and u are convertible *)
Reserved Notation "[ t '≅h' u ]" (at level 0, t, u at level 50).
(** Neutrals n and n' are convertible *)
Reserved Notation "[ n ~ n' ]" (at level 0, n, n' at level 50).


(** ** Reductions *)
Class RedType (term : Set) (ta : tag) := red_ty : list term -> term -> term -> Set.
Class OneStepRedTerm (term : Set) (ta : tag) := osred_tm : list term -> term -> term -> term -> Set.
Class RedTerm (term : Set) (ta : tag) := red_tm : list term -> term -> term -> term -> Set.

(** Term t untyped one-step weak-head reduces to term t' *)
Reserved Notation "[ t ⤳ t' ]" (at level 0, t, t' at level 50).
(** Term t untyped multi-step weak-head reduces to term t' *)
Reserved Notation "[ t ⤳* t' ]" (at level 0, t, t' at level 50).

(** Type A one-step weak-head reduces to type B in Γ *)
Reserved Notation "[ Γ |- A ⤳ B ]" (at level 0, Γ, A, B at level 50).
(** Term or type t one-step weak-head reduces to term or type type u at class A in Γ *)
Reserved Notation "[ Γ |- t ⤳ u ∈ A ]" (at level 0, Γ, t, u, A at level 50).
(** Term or type t multi-step weak-head reduces to term or type type u at class A in Γ *)
Reserved Notation "[ Γ |- t ⤳* u ∈ A ]" (at level 0, Γ, t, u, A at level 50).
(** Term t one-step weak-head reduces to term u at type A in Γ *)
Notation "[ Γ |- t ⤳ u : A ]" := (osred_tm Γ A t u) (at level 0, Γ, t, u, A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t ⤳ u : A ]" := (osred_tm (ta:=ta) Γ A t u) (at level 0, ta,Γ, t, u, A at level 50) : typing_scope.
(** Type A multi-step weak-head reduces to type B in Γ *)
Notation "[ Γ |- A ⤳* B ]" := (red_ty Γ A B) (at level 0, Γ, A, B at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ⤳* B ]" := (red_ty (ta := ta) Γ A B)
(at level 0, ta, Γ, A, B at level 50) : typing_scope.
(** Term t multi-step weak-head reduces to term t' at type A in Γ *)
Notation "[ Γ |- t ⤳* t' : A ]" := (red_tm Γ A t t')
(at level 0, Γ, t, t', A at level 50, only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t ⤳* t' : A ]" := (red_tm (ta := ta) Γ A t t')
(at level 0, ta, Γ, t, t', A at level 50) : typing_scope.
(** Set A weak-head normalizes to B in Γ, ie it multi-step reduces to the weak-head normal form B*)
Reserved Notation "[ Γ |- A ↘ B ]" (at level 0, Γ, A, B at level 50).
Reserved Notation "[ Γ |-[ ta  ] A ↘ B ]" (at level 0, ta, Γ, A, B at level 50).
(** Term t weak-head normalizes to u at type A in Γ *)
Reserved Notation "[ Γ |- t ↘ u : A ]" (at level 0, Γ, t, u, A at level 50).
Reserved Notation "[ Γ |-[ ta  ] t ↘ u : A ]" (at level 0, ta, Γ, t, u, A at level 50).

(** ** Substitutions *)

(** Substitution σ is of type Δ in context Γ*)
Reserved Notation "[ Γ '|-s' σ : Δ ]" (at level 0, Γ, σ, Δ at level 50).
Reserved Notation "[ Γ |-[ ta  ']s' σ : Δ ]" (at level 0, ta, Γ, σ, Δ at level 50).
(** Substitutions σ and τ are convertible at types Δ in context Γ *)
Reserved Notation "[ Γ '|-s' σ ≅ τ : Δ ]" (at level 0, Γ, σ, τ, Δ at level 50).
Reserved Notation "[ Γ |-[ ta  ']s' σ ≅ τ : Δ ]" (at level 0, ta, Γ, σ, τ, Δ at level 50).

(** ** Extra typing conditions *)
(** Types A and B are well-formed and convertible in Γ *)
Reserved Notation "[ Γ |- A :≅: B ]" (at level 0, Γ, A, B at level 50).
Reserved Notation "[ Γ |-[ ta  ] A :≅: B ]" (at level 0, ta, Γ, A, B at level 50).
(** Terms t and u are well-typed and convertible at type A in Γ *)
Reserved Notation "[ Γ |- t :≅: u : A ]" (at level 0, Γ, t, u, A at level 50).
Reserved Notation "[ Γ |-[ ta  ] t :≅: u : A ]" (at level 0, ta, Γ, t, u, A at level 50).
(** Set A and B are well-formed and A weak-head reduces to B in Γ *)
Reserved Notation "[ Γ |- A :⤳*: B ]" (at level 0, Γ, A, B at level 50).
Reserved Notation "[ Γ |-[ ta  ] A :⤳*: B ]" (at level 0, ta, Γ, A, B at level 50).
(** Terms t and u have type A in Γ and t weak-head reduces to u *)
Reserved Notation "[ Γ |- t :⤳*: u : A ]" (at level 0, Γ, t, u, A at level 50).
Reserved Notation "[ Γ |-[ ta  ] t :⤳*: u : A ]" (at level 0, ta, Γ, t, u, A at level 50).

(** ** Weakenings *)
(** Well-formed weakening *)
Reserved Notation "Γ ≤ Δ" (at level 40).
(** Composition of weakenings *)
Reserved Notation "ρ ∘w ρ'" (at level 50).
