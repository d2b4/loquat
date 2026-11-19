(** The ι-reduct of D5-Ind's eliminator with the constructor's
    infinitary recursive arguments η-expanded, generic over the terms:
    an infinitary recursive argument [y], of domain [A], is passed to
    the branch, and to its induction hypothesis, as [λ A. y⟨↑⟩ 0]
    ([eta_rec], [eta_args]); the induction hypotheses are computed
    from the arguments as given ([iota_eta]). By Π's η-rule the reduct
    is convertible to the ι-rule's right side ([iota_rhs] of
    Families/Schema.v); it is the form in which the branch's Π relation
    meets the family's case, which relates only the applications of an
    infinitary argument. With the reduct's lists' lengths, prefixes
    and entries, and the expansion's body at a point.

    Source: Written here, for the ι-rule of Families/Schema.v
    (docs/plans/d5-families.md, part (i6d3a); the decision of
    2026-11-19 in docs/process/decisions.md).

    System: MLTTTarget (row D5-Ind). Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws.
From Loquat.MLTTTarget.Families Require Import Schema Scoping BranchTele BranchInst.
Import UnscopedNotations.

Section Eta.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  `{Lam : HasLam term} `{App : HasApp term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}.

(** A recursive argument [y], η-expanded if infinitary, its domain
    instantiated by the parameters and non-recursive arguments
    [pre]. *)
Definition eta_rec (pre : list term) (ra : recarg term) (y : term) : term :=
  match ra with
  | (None, _) => y
  | (Some A, _) => Lam (subst1 (inst pre) A) (App (lift_by 1 y) (ids 0))
  end.

(** A constructor's arguments [xs] at the parameters [ps], its
    recursive ones η-expanded. *)
Definition eta_args (ps : list term) (c : ctor term) (xs : list term) : list term :=
  let n := length (c_args c) in
  firstn n xs ++ mapi (fun r ra => eta_rec (ps ++ firstn n xs) ra (nth (n + r) xs fam_dflt)) 0 (c_recs c).

(** The ι-reduct: the branch applied to the η-expanded arguments and to
    the induction hypotheses at the arguments as given, so that an
    infinitary one's hypothesis at a point is the eliminator at the
    argument applied there. *)
Definition iota_eta (d : nat) (ps : list term) (P : term) (bs : list term) (k : nat)
    (c : ctor term) (xs : list term) : term :=
  apps (nth k bs fam_dflt) (eta_args ps c xs ++ ih_vals d ps P bs c xs).

End Eta.

Section Laws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}.

Variable c : ctor term.

Local Notation n := (length (c_args c)).
Local Notation m := (length (c_recs c)).

Lemma length_eta_args ps xs : n <= length xs -> length (eta_args ps c xs) = n + m.
Proof.
  intros h; unfold eta_args; rewrite length_app, length_mapi, length_firstn, Nat.min_l by exact h.
  reflexivity.
Qed.

(** The non-recursive arguments are unchanged. *)
Lemma firstn_eta_args ps xs : n <= length xs -> firstn n (eta_args ps c xs) = firstn n xs.
Proof.
  intros h; unfold eta_args; rewrite firstn_app, length_firstn, Nat.min_l, Nat.sub_diag by exact h.
  rewrite firstn_firstn, Nat.min_id; cbn [firstn]; apply app_nil_r.
Qed.

Lemma nth_eta_args_arg ps xs j : j < n -> n <= length xs ->
  nth j (eta_args ps c xs) fam_dflt = nth j xs fam_dflt.
Proof.
  intros hj h; unfold eta_args; rewrite app_nth1 by (rewrite length_firstn; lia).
  rewrite nth_firstn; destruct (Nat.ltb_spec j n); [reflexivity|lia].
Qed.

(** The [r]-th recursive argument, η-expanded if infinitary. *)
Lemma nth_eta_args_rec ps xs r ra : n <= length xs -> nth_error (c_recs c) r = Some ra ->
  nth (n + r) (eta_args ps c xs) fam_dflt = eta_rec (ps ++ firstn n xs) ra (nth (n + r) xs fam_dflt).
Proof.
  intros h er; unfold eta_args; rewrite app_nth2 by (rewrite length_firstn; lia).
  rewrite length_firstn, Nat.min_l by exact h; replace (n + r - n) with r by lia.
  apply nth_error_nth; rewrite nth_error_mapi, er; reflexivity.
Qed.

(** The expansion's body at a point [a] and a renaming [ξ]: the
    argument renamed, applied to [a]. *)
Lemma eta_body_inst (y a : term) (ξ : nat -> nat) :
  (App (lift_by 1 y) (ids 0))[a .: ξ >> ids] = App y⟨ξ⟩ a.
Proof. rewrite App_subst, lift1_subst_scons, subst_var; reflexivity. Qed.

End Laws.

(** A finitary recursive argument is passed as it is. *)
Example eta_rec_fin {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  `{Lam : HasLam term} `{App : HasApp term} (pre ix : list term) (y : term) :
  eta_rec pre (None, ix) y = y.
Proof. reflexivity. Qed.
