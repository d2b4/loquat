(** Scoping and substitution for the schema of inductive families of
    D5-Ind, generic over the terms: lifts and substitutions under
    binders, the instantiation of a telescope's variables, and when a
    term lives under a number of variables (scoped), stated by
    substitutions that agree below the bound, so that it needs no
    induction over the terms. A telescope instantiated at parameters
    commutes with any substitution of the context.

    Source: Written here, for the scoping that the scratch file
    SchemaSubst.v of the experiment "Inductive families on a small
    system" (docs/experiments/inductive-families.md, as of its batch
    6) stated as a boolean function on its own syntax
    (docs/plans/d5-families.md, part (i2)).

    System: MLTTTarget (row D5-Ind). Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
From Loquat.MLTTTarget.Families Require Import Schema.
Import ListNotations.

Section Basics.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

Lemma lift_by_as_subst n (t : term) :
  lift_by n t = subst1 (fun i => ids (n + i)) t.
Proof. unfold lift_by. now rewrite ren_as_subst. Qed.

Lemma upn_subst_low j (σ : nat -> term) i : i < j -> upn_subst j σ i = ids i.
Proof.
  revert i; induction j as [|j IH]; intros i Hi; [lia|].
  destruct i as [|i]; cbn; [reflexivity|].
  unfold funcomp. rewrite IH by lia.
  rewrite ren_as_subst, subst_var. reflexivity.
Qed.

Lemma upn_subst_high j (σ : nat -> term) i :
  upn_subst j σ (j + i) = lift_by j (σ i).
Proof.
  induction j as [|j IH]; cbn.
  - unfold lift_by. rewrite <- ren_id at 1. apply ren_ext. now intros k.
  - unfold funcomp. rewrite IH. unfold lift_by. rewrite ren_comp.
    apply ren_ext. intros k. reflexivity.
Qed.

Lemma upn_subst_add j k (σ : nat -> term) :
  upn_subst j (upn_subst k σ) = upn_subst (j + k) σ.
Proof. induction j as [|j IH]; cbn; congruence. Qed.

(** Substituting under [j] binders after a lift by [j]. *)
Lemma lift_by_upn j (σ : nat -> term) t :
  subst1 (upn_subst j σ) (lift_by j t) = lift_by j (subst1 σ t).
Proof.
  rewrite !lift_by_as_subst, !subst_comp. apply subst_ext. intros i.
  unfold funcomp. rewrite subst_var, upn_subst_high.
  now rewrite lift_by_as_subst.
Qed.

(** [t] lives under [n] variables: substitutions that agree below [n]
    act on it alike. *)
Definition scoped (n : nat) (t : term) : Prop :=
  forall σ τ : nat -> term, (forall i, i < n -> σ i = τ i) -> subst1 σ t = subst1 τ t.

Lemma inst_from_snoc k ts (t : term) : inst_from k (ts ++ [t]) = scons t (inst_from k ts).
Proof. unfold inst_from. now rewrite fold_left_app. Qed.

Lemma inst_from_subst k k' (σ : nat -> term) ts i : i < length ts ->
  subst1 σ (inst_from k ts i) = inst_from k' (map (subst1 σ) ts) i.
Proof.
  revert i; induction ts as [|t ts IH] using rev_ind; intros i Hi; cbn in Hi; [lia|].
  rewrite map_app; cbn [map]; rewrite !inst_from_snoc.
  rewrite length_app in Hi; cbn in Hi.
  destruct i as [|i]; cbn; [reflexivity|]. apply IH. lia.
Qed.

(** A telescope's entry under [j] binders, its parameters instantiated,
    then substituted. *)
Lemma inst_upn_subst j (σ : nat -> term) ps A :
  scoped (j + length ps) A ->
  subst1 (upn_subst j σ) (subst1 (upn_subst j (inst ps)) A) =
  subst1 (upn_subst j (inst (map (subst1 σ) ps))) A.
Proof.
  intros HA. rewrite subst_comp. apply HA. intros i Hi. unfold funcomp.
  destruct (Nat.lt_ge_cases i j) as [Hl|Hl].
  - rewrite !upn_subst_low, subst_var by lia. now apply upn_subst_low.
  - replace i with (j + (i - j)) by lia.
    rewrite !upn_subst_high, lift_by_upn. f_equal.
    apply inst_from_subst. lia.
Qed.

(** ** Scoping *)

Lemma scoped_mono n n' (t : term) : n <= n' -> scoped n t -> scoped n' t.
Proof. intros Hn Ht σ τ Hστ. apply Ht. intros i Hi. apply Hστ. lia. Qed.

Lemma scoped_ids n i : i < n -> scoped n (ids i).
Proof. intros Hi σ τ Hστ. rewrite !subst_var. now apply Hστ. Qed.

Lemma scoped_lift_by r n (t : term) : scoped n t -> scoped (r + n) (lift_by r t).
Proof.
  intros Ht σ τ Hστ. rewrite lift_by_as_subst, !subst_comp. apply Ht.
  intros i Hi. unfold funcomp. rewrite !subst_var. apply Hστ. lia.
Qed.

Lemma map_subst_scoped n (ts : list term) (σ τ : nat -> term) :
  Forall (scoped n) ts -> (forall i, i < n -> σ i = τ i) ->
  map (subst1 σ) ts = map (subst1 τ) ts.
Proof.
  intros Hts Hστ. induction Hts as [|t ts Ht _ IH]; cbn; [reflexivity|].
  now rewrite (Ht σ τ Hστ), IH.
Qed.

Lemma up_subst_agree n (σ τ : nat -> term) :
  (forall i, i < n -> σ i = τ i) ->
  forall i, i < S n -> up_subst σ i = up_subst τ i.
Proof.
  intros Hστ [|i] Hi; cbn; [reflexivity|]. unfold funcomp.
  rewrite Hστ by lia. reflexivity.
Qed.
(** A telescope whose [j]-th entry lives under [n + j] variables. *)
Fixpoint tele_scoped (n : nat) (D : list term) : Prop :=
  match D with [] => True | A :: D => scoped n A /\ tele_scoped (S n) D end.

Lemma tele_scoped_app n L1 L2 :
  tele_scoped n L1 -> tele_scoped (length L1 + n) L2 -> tele_scoped n (L1 ++ L2).
Proof.
  revert n; induction L1 as [|A L1 IH]; intros n H1 H2; cbn in *; [exact H2|].
  split; [apply H1|]. apply IH; [apply H1|].
  now replace (length L1 + S n) with (S (length L1 + n)) by lia.
Qed.

(** A telescope instantiated at parameters [ps], then substituted. *)
Lemma inst_tele_subst_gen k ps D (σ : nat -> term) :
  tele_scoped (k + length ps) D ->
  mapi (fun j A => subst1 (upn_subst j σ) A) k
    (mapi (fun j A => subst1 (upn_subst j (inst ps)) A) k D) =
  mapi (fun j A => subst1 (upn_subst j (inst (map (subst1 σ) ps))) A) k D.
Proof.
  revert k; induction D as [|A D IH]; intros k HD; cbn in *; [reflexivity|].
  destruct HD as [HA HD]. rewrite inst_upn_subst by exact HA.
  f_equal. now apply IH.
Qed.

Lemma inst_tele_subst ps D (σ : nat -> term) :
  tele_scoped (length ps) D ->
  mapi (fun j A => subst1 (upn_subst j σ) A) 0 (inst_tele ps D) =
  inst_tele (map (subst1 σ) ps) D.
Proof. exact (inst_tele_subst_gen 0 ps D σ). Qed.

Lemma length_mapi {A B : Type} (f : nat -> A -> B) j l : length (mapi f j l) = length l.
Proof. revert j; induction l; intros j; cbn; congruence. Qed.


Lemma lift_ids_upn m i K (σ : nat -> term) :
  m + i < K -> subst1 (upn_subst K σ) (lift_by m (ids i)) = lift_by m (ids i).
Proof.
  intros H. rewrite lift_by_as_subst, !subst_var. now apply upn_subst_low.
Qed.

(** Substituting under a binder and [w + n] variables after a renaming
    that skips [w] variables under the binder. *)
Lemma ren_upren_upn w n (σ : nat -> term) u :
  subst1 (upn_subst (S (w + n)) σ) (ren1 (up_ren (fun i => w + i)) u) =
  ren1 (up_ren (fun i => w + i)) (subst1 (upn_subst (S n) σ) u).
Proof.
  rewrite !ren_as_subst, !subst_comp. apply subst_ext.
  intros [|i]; unfold funcomp; rewrite subst_var.
  - change (up_ren (fun i => w + i) 0) with 0.
    rewrite !upn_subst_low by lia. now rewrite subst_var.
  - change (up_ren (fun i0 => w + i0) (S i)) with (S (w + i)).
    destruct (Nat.lt_ge_cases i n) as [Hl|Hl].
    + rewrite !upn_subst_low by lia. now rewrite subst_var.
    + replace (S (w + i)) with (S (w + n) + (i - n)) by lia.
      replace (S i) with (S n + (i - n)) by lia.
      rewrite !upn_subst_high, !lift_by_as_subst, subst_comp.
      apply subst_ext. intros j. unfold funcomp. rewrite subst_var.
      f_equal. unfold up_ren, scons, funcomp. cbn. lia.
Qed.

Lemma lift_by_0 (t : term) : lift_by 0 t = t.
Proof.
  unfold lift_by. transitivity (ren1 id t); [|apply ren_id].
  apply ren_ext. now intros i.
Qed.

Lemma lift_by_ids n i : lift_by n (ids i) = ids (n + i).
Proof. now rewrite lift_by_as_subst, subst_var. Qed.

Lemma subst_inst_nil (t : term) : subst1 (inst []) t = t.
Proof.
  transitivity (subst1 ids t); [|apply subst_ids].
  apply subst_ext. now intros i.
Qed.
End Basics.
