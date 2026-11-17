(** Function extensionality as a type, generic over the terms, beside
    univalence and resizing of LibLogRel.UnivalenceAxioms: weak function
    extensionality at the universe of level l,
    Π (A : U l) (P : El A → U l),
      (Π (x : El A), isContr (El (P x))) → isContr (Π (x : El A), El (P x)),
    a closed type; the context that assumes it at every level up to a
    bound, without univalence (funext_axioms, FunextContext); and where
    each level sits in that context.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), §4.9, Definition 4.9.1
    (p. 146), weak function extensionality, over Tarski universes, the
    type A a code of the universe and the family P a map into it. §4.9
    shows that univalence implies it (Theorem 4.9.4) and that it implies
    the function extensionality of Axiom 2.9.3 (Theorem 4.9.5), without
    univalence; neither is proved here. Contractibility is
    LibLogRel.UnivalenceAxioms's.

    System: LibLogRel. Layer: specification.

    License: MIT. *)

From Stdlib Require Import Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers UnivalenceAxioms.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess Lifts PiLaws FormerLaws SigIdLaws WellWeakeningLemmas.

Open Scope asubst_scope.

Section FunextAxiom.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Sig : HasSig term}
  `{Id : HasId term} `{App : HasApp term} `{Sort : HasSort term}
  `{El : HasEl term}.

(** Weak function extensionality for the universe of level [l]: a
    family of contractible types over a code has a contractible type of
    sections. The variables are [A] (2), [P] (1) and the witness of the
    family's contractibility (0); the arrows are written out. *)
Definition Funext (l : nat) : term :=
  Prod (Sort l)
    (Prod (Prod (El (Rel 0)) (Sort l))
      (Prod (Prod (El (Rel 1)) (isContr (El (App (Rel 1) (Rel 0)))))
        (isContr (Prod (El (Rel 2)) (El (App (Rel 2) (Rel 0))))))).

(** The context that assumes function extensionality for every level up
    to [n], lowest level first. *)
Fixpoint funext_axioms (n : nat) : list term :=
  match n with
  | 0 => ε ,, Funext 0
  | S m => funext_axioms m ,, Funext (S m)
  end.

(** A context with function extensionality extends [funext_axioms n]
    for some [n]. *)
Record FunextContext (Γ : list term) : Type := {
  funext_level : nat ;
  funext_local : list term ;
  extends_funext : Γ = funext_axioms funext_level ,,, funext_local
}.

Definition funext_axioms_FunextContext n : FunextContext (funext_axioms n) :=
  {| funext_level := n ; funext_local := ε ; extends_funext := eq_refl |}.

Definition FunextContext_cons {Γ} (A : term) (H : FunextContext Γ) :
  FunextContext (Γ ,, A) :=
  {| funext_level := funext_level _ H ;
     funext_local := funext_local _ H ,, A ;
     extends_funext := f_equal (cons A) (extends_funext _ H) |}.

End FunextAxiom.

Arguments funext_level {term RenT Rel Prod Sig Id App Sort El Γ}.
Arguments funext_local {term RenT Rel Prod Sig Id App Sort El Γ}.
Arguments extends_funext {term RenT Rel Prod Sig Id App Sort El Γ}.

(** In [funext_axioms n], function extensionality at level [l] is at
    index [n - l]. *)
Definition funext_index (n l : nat) : nat := n - l.

Section FunextSubst.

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

(** Pushes a renaming or a substitution through the formers. *)
Local Ltac push := repeat progress (
  rewrite ?(@Prod_ren _ _ _ _ _ _ _ PLaws),
    ?(@App_ren _ _ _ _ _ _ _ PLaws),
    ?(@Rel_ren _ _ _ _ _ _ _ PLaws),
    ?(@Sort_ren _ _ _ _ FLaws),
    ?(@El_ren _ _ _ _ _ LLaws),
    ?(@Prod_subst _ _ _ _ _ _ _ PLaws),
    ?(@App_subst _ _ _ _ _ _ _ PLaws),
    ?(@Rel_subst _ _ _ _ _ _ _ PLaws),
    ?(@Sort_subst _ _ _ _ FLaws),
    ?(@El_subst _ _ _ _ _ LLaws),
    ?isContr_ren, ?isContr_subst; cbn).

(** Function extensionality is closed. *)
Lemma Funext_ren l ρ : (Funext l)⟨ρ⟩ = Funext l.
Proof. unfold Funext; now push. Qed.

Lemma Funext_subst l σ : (Funext l)[σ] = Funext l.
Proof. unfold Funext; now push. Qed.

(** Where function extensionality sits in [funext_axioms n]. *)
Lemma in_funext_axioms n l : l <= n ->
  in_ctx (funext_axioms n) (funext_index n l) (Funext l).
Proof.
  unfold funext_index; induction n as [|n IH]; intros Hl; cbn [funext_axioms].
  - assert (l = 0) as -> by lia; cbn.
    refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
    now rewrite Funext_ren.
  - destruct (Nat.eq_dec l (S n)) as [->|Hne].
    + rewrite Nat.sub_diag.
      refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
      now rewrite Funext_ren.
    + replace (S n - l) with (S (n - l)) by lia.
      refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (IH _)) _ _).
      * lia.
      * now rewrite Funext_ren.
Qed.

End FunextSubst.
