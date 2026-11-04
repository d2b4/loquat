(** The axioms of D4 and D5 as variables, generic over the terms: in
    [axioms n] univalence and resizing at each level up to [n] are
    variables of their types, and they stay so after any extension of
    the context, so that in every well-formed context with the axioms
    they are variables of their types at every instance of the generic
    typing interface.

    Source: Written here, for the axioms of LibLogRel.UnivalenceAxioms.
    Moved here from D4's Weakening.v and D5's AxiomsWeakening.v
    (MLTTUnivalence, MLTTTarget), with the terms made a parameter and
    the term formers found by instance resolution
    (LibLogRel.TermFormers).

    System: LibLogRel. Layer: syntactic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.SigIdTypingProperties, LibLogRel.AutoSubst,
    LibLogRel.Syntax, LibLogRel.UnivalenceAxioms, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  SigIdTypingProperties UnivalenceAxioms.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess Lifts PiLaws FormerLaws SigIdLaws.
Import UnscopedNotations.

(** ** Where the axioms are *)

(** In [axioms n], resizing at level [l] is at index [2 * (n - l)] and
    univalence at the next index. *)
Definition resize_index (n l : nat) : nat := 2 * (n - l).
Definition ua_index (n l : nat) : nat := S (2 * (n - l)).

Section AxiomsInContext.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Sig : HasSig term}
  `{Id : HasId term} `{App : HasApp term} `{Sort : HasSort term}
  `{El : HasEl term} `{Lift : HasLift term} `{Lam : HasLam term}
  `{Pair : HasPair term} `{Fst : HasFst term} `{Snd : HasSnd term}
  `{Refl : HasRefl term} `{IdElim : HasIdElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {FLaws : FormerLaws (Sort := Sort)}
  {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
    (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
  {LLaws : LiftLaws (Lift := Lift) (El := El)}.

(** A variable of a closed type keeps its type after the context is
    extended. *)
Lemma in_ctx_app_closed {Γ n} {d : term} Ξ :
  (forall ρ, d⟨ρ⟩ = d) -> in_ctx Γ n d -> in_ctx (Γ ,,, Ξ) (length Ξ + n) d.
Proof.
  intros Hd H; induction Ξ as [|A Ξ IH]; cbn; [exact H|].
  rewrite <- (Hd ↑); now constructor.
Qed.

Lemma in_axioms_UA n l : l <= n -> in_ctx (axioms n) (ua_index n l) (UA l).
Proof.
  unfold ua_index; induction n as [|n IH]; intros Hl; cbn [axioms].
  - assert (l = 0) as -> by lia; cbn.
    refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_here _ _)) _ _).
    now rewrite !UA_ren.
  - destruct (Nat.eq_dec l (S n)) as [->|Hne].
    + rewrite Nat.sub_diag; cbn.
      refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_here _ _)) _ _).
      now rewrite !UA_ren.
    + replace (S (2 * (S n - l))) with (S (S (S (2 * (n - l))))) by lia.
      refine (eq_rect _ (in_ctx _ _)
        (in_there _ _ _ _ (in_there _ _ _ _ (IH _))) _ _).
      * lia.
      * now rewrite !UA_ren.
Qed.

Lemma in_axioms_Resize n l : l <= n ->
  in_ctx (axioms n) (resize_index n l) (Resize l).
Proof.
  unfold resize_index; induction n as [|n IH]; intros Hl; cbn [axioms].
  - assert (l = 0) as -> by lia; cbn.
    refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
    now rewrite !Resize_ren.
  - destruct (Nat.eq_dec l (S n)) as [->|Hne].
    + rewrite Nat.sub_diag; cbn.
      refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
      now rewrite !Resize_ren.
    + replace (2 * (S n - l)) with (S (S (2 * (n - l)))) by lia.
      refine (eq_rect _ (in_ctx _ _)
        (in_there _ _ _ _ (in_there _ _ _ _ (IH _))) _ _).
      * lia.
      * now rewrite !Resize_ren.
Qed.

End AxiomsInContext.

(** ** The axioms in a context with the axioms *)

Section AxiomVariables.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  {elimSuccHypTy : term -> term}
  `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
  `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
  `{Zero : HasZero term} `{Succ : HasSucc term}
  `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
  `{EmptyElim : HasEmptyElim term}
  `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
  `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
  `{IdElim : HasIdElim term}
  `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {FLaws : FormerLaws (Sort := Sort)}
  {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
    (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
  {LLaws : LiftLaws (Lift := Lift) (El := El)}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
    (ta := ta)}.

Theorem ty_ua_axiom {Γ} (D : AxiomsContext Γ) l : l <= axioms_level D -> [|- Γ] ->
  [Γ |- Rel (length (local_context D) + ua_index (axioms_level D) l) : UA l].
Proof.
  destruct D as [n Ξ ->]; cbn; intros Hl HΓ.
  apply ty_var; [exact HΓ|]; apply in_ctx_app_closed; [apply UA_ren|].
  now apply in_axioms_UA.
Qed.

Theorem ty_resize_axiom {Γ} (D : AxiomsContext Γ) l : l <= axioms_level D -> [|- Γ] ->
  [Γ |- Rel (length (local_context D) + resize_index (axioms_level D) l) : Resize l].
Proof.
  destruct D as [n Ξ ->]; cbn; intros Hl HΓ.
  apply ty_var; [exact HΓ|]; apply in_ctx_app_closed; [apply Resize_ren|].
  now apply in_axioms_Resize.
Qed.

End AxiomVariables.
