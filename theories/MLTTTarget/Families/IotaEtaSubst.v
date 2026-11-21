(** The ι-reduct of Families/IotaEta.v commutes with substitution, for
    a constructor scoped over its parameters, as many parameters as the
    family declares, a branch for the constructor and as many arguments
    as it takes ([iota_eta_subst]); with the η-expanded arguments'
    substitution ([eta_rec_subst], [eta_args_subst]). D5-Ind's untyped
    reduction reads it at a renaming (docs/plans/d5-families.md, part
    (i7b5)).

    Source: Written here, following SchemaSubst.v's [iota_rhs_subst],
    the same law at the ι-rule's right side, whose induction
    hypotheses' law ([ih_vals_subst_gen]) it takes.

    System: MLTTTarget (row D5-Ind). Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws SchemaSubst IotaEta.

Section Laws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.

Section Ctor.

Variable c : ctor term.
Local Notation n := (length (c_args c)).
Local Notation m := (length (c_recs c)).

(** A recursive argument, η-expanded if infinitary, commutes with
    substitution, its domain living under the parameters and the
    non-recursive arguments. *)
Lemma eta_rec_subst ps xs ra y (σ : nat -> term) :
  n <= length xs -> recarg_scoped (n + length ps) ra ->
  subst1 σ (eta_rec (ps ++ firstn n xs) ra y) =
  eta_rec (map (subst1 σ) ps ++ firstn n (map (subst1 σ) xs)) ra (subst1 σ y).
Proof.
  intros Hn Hra; destruct ra as [[A|] ix]; cbn [eta_rec]; [|reflexivity].
  destruct Hra as [HA _].
  rewrite Lam_subst, up_subst_eq. f_equal.
  - apply inst_pre_subst; [exact Hn | exact HA].
  - change (up_subst σ) with (upn_subst 1 σ).
    rewrite App_subst, lift_by_upn, subst_var, upn_subst_low by lia. reflexivity.
Qed.

Lemma eta_recs_subst_gen ps xs k recs (σ : nat -> term) :
  n + k + length recs <= length xs ->
  Forall (recarg_scoped (n + length ps)) recs ->
  map (subst1 σ) (mapi (fun r ra => eta_rec (ps ++ firstn n xs) ra (nth (n + r) xs fam_dflt)) k recs) =
  mapi (fun r ra => eta_rec (map (subst1 σ) ps ++ firstn n (map (subst1 σ) xs)) ra
    (nth (n + r) (map (subst1 σ) xs) fam_dflt)) k recs.
Proof.
  intros Hk Hrecs. revert k Hk.
  induction Hrecs as [|ra recs Hra _ IH]; intros k Hk; cbn in *; [reflexivity|].
  rewrite eta_rec_subst, nth_subst by (auto; lia). f_equal. apply IH. lia.
Qed.

(** The constructor's arguments, η-expanded. *)
Lemma eta_args_subst ps xs (σ : nat -> term) :
  ctor_scoped (length ps) c -> n + m <= length xs ->
  map (subst1 σ) (eta_args ps c xs) = eta_args (map (subst1 σ) ps) c (map (subst1 σ) xs).
Proof.
  intros (_ & Hrecs & _) Hxs. unfold eta_args.
  rewrite map_app. f_equal; [symmetry; apply firstn_map |].
  apply eta_recs_subst_gen; [lia | exact Hrecs].
Qed.

End Ctor.

(** The ι-reduct commutes with substitution, for a branch for each
    constructor and as many arguments as it takes. *)
Lemma iota_eta_subst (d : nat) (D : decl term) (ps : list term) (P : term) (bs : list term) (k : nat)
  (c : ctor term) (xs : list term) (σ : nat -> term) :
  length ps = length (d_pars D) -> ctor_scoped (length (d_pars D)) c ->
  k < length bs -> length (c_args c) + length (c_recs c) <= length xs ->
  subst1 σ (iota_eta d ps P bs k c xs) =
  iota_eta d (map (subst1 σ) ps) (subst1 σ P) (map (subst1 σ) bs) k c (map (subst1 σ) xs).
Proof.
  intros Hps Hc Hk Hxs. unfold iota_eta, ih_vals.
  rewrite apps_subst, nth_subst, map_app by exact Hk. f_equal. f_equal.
  - apply eta_args_subst; [now rewrite Hps | exact Hxs].
  - apply (ih_vals_subst_gen d D); auto; [lia | apply Hc].
Qed.

End Laws.
