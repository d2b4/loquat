(** Lemmas on well-formed weakenings and substitution, generic over
    the terms: renaming by a weakening commutes with single and double
    substitution, a shifted term ignores the first substitute, and
    renaming then substituting is substituting.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Weakening.v at commit 9ca549d: subst_ren_wk_up,
    subst1_ren_wk_up, subst_ren_wk_up2, subst_ren_subst_mixed,
    subst_ren_subst_mixed2, wk_up_ren_subst, shift_subst_scons,
    shift_subst1, var0_wk1_id, eq_subst_scons, wk1_subst and ren_subst;
    subst_scons_wk_id, its converse at the identity weakening, and
    subst_shift_ren_wk_up, for the branches of the eliminator of sums,
    are written here. Moved here from the copies of Syntax/WeakeningLemmas.v in MLTT,
    MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and MLTTTarget, with
    the terms, their renaming, substitution and variables, and the laws
    of renaming and substitution made section variables; the variables
    of the terms are [ids] where the copies wrote their constructor,
    and the proofs that used AutoSubst's simplification use the laws
    instead. shift_subst1 is LibLogRel.Syntax.SubstLemmas's
    shift_one_eq.

    System: LibLogRel. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RawWeakening RenamingLaws
  SubstitutionLaws WellWeakening WellWeakeningLemmas.
From Loquat.LibLogRel.Syntax Require SubstLemmas.
Import UnscopedNotations.

Section WeakeningSubstLemmas.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

(** Every lemma takes every section variable, so that each system
    names it for its terms in the same way. *)
Local Set Default Proof Using "All".

(** Renaming by a well-formed weakening is a substitution. *)
Local Lemma ren_wk_subst {Γ Δ : list term} (ρ : Γ ≤ Δ) (t : term) :
  t⟨ρ⟩ = t[ρ >> ids].
Proof. exact (ren_as_subst _ t). Qed.

(** Turns every renaming into a substitution and composes the
    substitutions, then compares them at each variable, a side with no
    substitution substituted by the variables. *)
Local Ltac subst_step :=
  rewrite ?ren_wk_subst, ?ren_as_subst, ?subst_comp;
  first
    [ reflexivity
    | first
        [ apply subst_ext
        | etransitivity; [|apply subst_ids]; apply subst_ext
        | symmetry; etransitivity; [|apply subst_ids]; apply subst_ext ];
      intros [|[|?]]; cbn;
      rewrite ?wk_compose_compose, ?wk_to_ren_id, ?subst_var; cbn ].

Local Ltac subst_pointwise := subst_step; try subst_step; try reflexivity.

Lemma subst_ren_wk_up {Γ Δ P A n} (ρ : Γ ≤ Δ) :
  P[n..]⟨ρ⟩ = P⟨wk_up A ρ⟩[n⟨ρ⟩..].
Proof. subst_pointwise. Qed.

Lemma subst1_ren_wk_up {Γ Δ P A n} (ρ : Γ ≤ Δ) :
  P[n .: ρ >> ids] = P⟨wk_up A ρ⟩[n..].
Proof. subst_pointwise. Qed.

Lemma subst_ren_wk_up2 {Γ Δ P A B a b} (ρ : Γ ≤ Δ) :
  P[a .: b..]⟨ρ⟩ = P⟨wk_up A (wk_up B ρ)⟩[a⟨ρ⟩ .: b⟨ρ⟩..].
Proof. subst_pointwise. Qed.

Lemma subst_ren_subst_mixed {Γ Δ P n} (ρ : Γ ≤ Δ) :
  P[n..]⟨ρ⟩ = P[n⟨ρ⟩ .: ρ >> ids].
Proof. subst_pointwise. Qed.

Lemma subst_ren_subst_mixed2 {Γ Δ P a b} (ρ : Γ ≤ Δ) :
  P[a .: b..]⟨ρ⟩ = P[a⟨ρ⟩ .: (b⟨ρ⟩ .: ρ >> ids)].
Proof. subst_pointwise. Qed.

Lemma wk_up_ren_subst {Γ Δ Ξ P A n} (ρ : Γ ≤ Δ) (ρ' : Δ ≤ Ξ) :
  P[n .: ρ ∘w ρ' >> ids] = P⟨wk_up A ρ'⟩[n .: ρ >> ids].
Proof. subst_pointwise. Qed.

Lemma shift_subst_scons {B a Γ Δ} (ρ : Δ ≤ Γ) :
  B⟨↑⟩[a .: ρ >> ids] = B⟨ρ⟩.
Proof. subst_pointwise. Qed.

(** A term substituted for the first variable, keeping the others,
    under a weakening lifted past one binder. *)
Lemma subst_shift_ren_wk_up {Γ Δ P A B t} (ρ : Γ ≤ Δ) :
  P[t .: ↑ >> ids]⟨wk_up A ρ⟩ = P⟨wk_up B ρ⟩[t⟨wk_up A ρ⟩ .: ↑ >> ids].
Proof. subst_pointwise. Qed.

(** [SubstLemmas.shift_one_eq], with the substitution and lifting
    functions taken to be the ones the laws are stated with. *)
Lemma shift_subst1 {B a} : B⟨↑⟩[a..] = B.
Proof.
  exact (SubstLemmas.shift_one_eq (fun σ t => t[σ]) up_ren
    (fun σ => ids 0 .: σ >> ren1 ↑) (FLaws := ltac:(now constructor)) B a).
Qed.

Lemma var0_wk1_id {Γ A t} : t[ids 0 .: @wk1 _ _ _ Γ A >> ids] = t.
Proof. subst_pointwise. Qed.

Lemma eq_subst_scons {Γ} a B :
  B[a..] = B[a⟨(wk_id (Γ := Γ))⟩ .: (wk_id (Γ := Γ)) >> ids].
Proof. subst_pointwise. Qed.

Lemma subst_scons_wk_id {Γ} a B :
  B[a .: (wk_id (Γ := Γ)) >> ids] = B[a..].
Proof. subst_pointwise. Qed.

Lemma wk1_subst A Γ F σ : (A⟨@wk1 _ _ _ Γ F⟩)[σ] = A[↑ >> σ].
Proof. subst_pointwise. Qed.

Lemma ren_subst {Γ Δ} A (ρ : Γ ≤ Δ) σ : A⟨ρ⟩[σ] = A[ρ >> σ].
Proof. subst_pointwise. Qed.

End WeakeningSubstLemmas.

(** ** Equations that name the substitution and lifting of renamings
    that AutoSubst generates for the terms *)

Section WeakeningSubstFunctions.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  (subst_fun : (nat -> term) -> term -> term)
  (up_ren_fun : (nat -> nat) -> nat -> nat)
  (up_subst_fun : (nat -> term) -> nat -> term)
  {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}.

Local Set Default Proof Using "All".

(** The substitution of a term for the first variable, keeping the
    others, as the systems write it with their substitution. *)
Local Notation "s [ t ]⇑" := (subst_fun (scons t (shift >> ids)) s)
  (at level 7, left associativity).

(** The laws of the functions, with the functions given, so that
    rewriting finds them. *)
Local Definition subst_fun_eq' := subst_fun_eq (subst_fun := subst_fun).
Local Definition up_ren_fun_eq' := up_ren_fun_eq (up_ren_fun := up_ren_fun).

(** As [subst_step] above, unfolding also the functions. *)
Local Ltac subst_fun_step :=
  rewrite ?subst_fun_eq', ?ren_wk_subst, ?ren_as_subst, ?subst_comp;
  first
    [ reflexivity
    | first
        [ apply subst_ext
        | etransitivity; [|apply subst_ids]; apply subst_ext
        | symmetry; etransitivity; [|apply subst_ids]; apply subst_ext ];
      intros [|[|?]];
      repeat progress (cbv [funcomp shift]; cbn;
        rewrite ?wk_compose_compose, ?wk_to_ren_id, ?subst_var,
          ?up_ren_fun_eq') ].

Local Ltac subst_fun_pointwise :=
  subst_fun_step; try subst_fun_step; try subst_fun_step; try reflexivity.

Lemma upren_subst_rel0 t : t[(ids 0)]⇑ = t.
Proof. subst_fun_pointwise. Qed.

(** The laws of WellWeakeningLemmas at [up_ren], read at the systems'
    lifting of renamings. *)
Local Lemma up_ren_fun_ren ξ (t : term) : t⟨up_ren ξ⟩ = t⟨up_ren_fun ξ⟩.
Proof. apply ren_ext; intros n; symmetry; apply up_ren_fun_eq'. Qed.

Lemma shift_upRen ρ t : t⟨ρ⟩⟨↑⟩ = t⟨↑⟩⟨up_ren_fun ρ⟩.
Proof. now rewrite <- up_ren_fun_ren, shift_up_ren. Qed.

Lemma wk_up_ren_on Γ Δ (ρ : Γ ≤ Δ) F (H : term) :
  H⟨wk_up F ρ⟩ = H⟨up_ren_fun ρ⟩.
Proof. now rewrite <- up_ren_fun_ren, wk_up_up_ren. Qed.

Lemma wk_up_wk1_ren_on Γ F G (H : term) :
  H⟨wk_up F (@wk1 _ _ _ Γ G)⟩ = H⟨up_ren_fun ↑⟩.
Proof. now rewrite <- up_ren_fun_ren, wk_up_wk1_ren. Qed.

Lemma liftSubstComm Γ F G t σ : G[t]⇑[σ] = G[t[σ] .: @wk1 _ _ _ Γ F >> σ].
Proof. subst_fun_pointwise. Qed.

End WeakeningSubstFunctions.
