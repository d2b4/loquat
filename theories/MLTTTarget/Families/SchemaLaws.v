(** The schema of inductive families of D5-Ind under substitution,
    generic over the terms: a class of the laws by which the three
    forms commute with substitution, the scoping of a declaration's
    types (each under the parameters and the entries before it), and
    the induction hypotheses' and the branch types commuting with any
    substitution of the context, given that scoping.

    Source: Written here, following the scratch file SchemaSubst.v of
    the experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, as of its batch 6), its
    scoping stated by substitutions (Scoping.v) and the motive's
    results decoded by El (docs/plans/d5-families.md, part (i2)).

    System: MLTTTarget (row D5-Ind). Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws FormerLaws Lifts.
From Loquat.MLTTTarget.Families Require Import Schema Scoping.
Import ListNotations.

Class FamilyLaws {term : Set} `{Ind : HasInd term} `{Con : HasCon term}
  `{Elim : HasElim term} `{SubstT : Subst1 (nat -> term) term term} := {
  Ind_subst d ps is (σ : nat -> term) :
    subst1 σ (Ind d ps is) = Ind d (map (subst1 σ) ps) (map (subst1 σ) is) ;
  Con_subst d k ps xs (σ : nat -> term) :
    subst1 σ (Con d k ps xs) = Con d k (map (subst1 σ) ps) (map (subst1 σ) xs) ;
  Elim_subst d ps P bs is t (σ : nat -> term) :
    subst1 σ (Elim d ps P bs is t) =
    Elim d (map (subst1 σ) ps) (subst1 σ P) (map (subst1 σ) bs)
      (map (subst1 σ) is) (subst1 σ t) }.

Section Laws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.
Lemma up_subst_eq (σ : nat -> term) :
  scons (Rel 0) (funcomp (ren1 shift) σ) = up_subst σ.
Proof. unfold up_subst. now rewrite Rel_ids. Qed.

Lemma Pis_subst_gen k D B (σ : nat -> term) :
  subst1 (upn_subst k σ) (Pis D B) =
  Pis (mapi (fun j A => subst1 (upn_subst j σ) A) k D)
    (subst1 (upn_subst (k + length D) σ) B).
Proof.
  revert k; induction D as [|A D IH]; intros k; cbn.
  - now rewrite Nat.add_0_r.
  - rewrite Prod_subst, up_subst_eq. f_equal.
    change (up_subst (upn_subst k σ)) with (upn_subst (S k) σ).
    now rewrite IH, Nat.add_succ_r.
Qed.

Lemma Pis_subst D B (σ : nat -> term) :
  subst1 σ (Pis D B) =
  Pis (mapi (fun j A => subst1 (upn_subst j σ) A) 0 D)
    (subst1 (upn_subst (length D) σ) B).
Proof. exact (Pis_subst_gen 0 D B σ). Qed.

Lemma apps_subst t us (σ : nat -> term) :
  subst1 σ (apps t us) = apps (subst1 σ t) (map (subst1 σ) us).
Proof.
  unfold apps. revert t; induction us as [|u us IH]; intros t; cbn;
    [reflexivity|].
  now rewrite IH, App_subst.
Qed.

Lemma motive_at_subst P is t (σ : nat -> term) :
  subst1 σ (motive_at P is t) =
  motive_at (subst1 σ P) (map (subst1 σ) is) (subst1 σ t).
Proof.
  unfold motive_at. rewrite El_subst, apps_subst, map_app. reflexivity.
Qed.
Lemma scoped_Prod n (A B : term) : scoped n A -> scoped (S n) B -> scoped n (Prod A B).
Proof.
  intros HA HB σ τ Hστ. rewrite !Prod_subst, !up_subst_eq.
  rewrite (HA σ τ Hστ). f_equal. apply HB. now apply up_subst_agree.
Qed.

Lemma scoped_Ind n d (ps is : list term) :
  Forall (scoped n) ps -> Forall (scoped n) is -> scoped n (Ind d ps is).
Proof.
  intros Hps His σ τ Hστ. rewrite !Ind_subst.
  now rewrite (map_subst_scoped n ps σ τ), (map_subst_scoped n is σ τ).
Qed.

Lemma Forall_vars n m : n <= m -> Forall (scoped m) (vars n).
Proof.
  intros Hn. unfold vars. apply Forall_map, Forall_forall.
  intros i Hi%in_seq. apply scoped_ids. lia.
Qed.

(** ** A declaration's scoping *)

(** A recursive argument of a constructor whose non-recursive
    arguments and the parameters are [n] variables. *)
Definition recarg_scoped (n : nat) (ra : recarg term) : Prop :=
  match ra with
  | (None, ix) => Forall (scoped n) ix
  | (Some A, ix) => scoped n A /\ Forall (scoped (S n)) ix
  end.

Definition ctor_scoped (np : nat) (c : ctor term) : Prop :=
  let n := length (c_args c) + np in
  tele_scoped np (c_args c) /\ Forall (recarg_scoped n) (c_recs c)
  /\ Forall (scoped n) (c_ret c).

(** Every type of a declaration lives under the variables its position
    gives: the parameters before it, then the indices or the
    constructor's arguments before it. *)
Definition decl_scoped (D : decl term) : Prop :=
  let np := length (d_pars D) in
  tele_scoped 0 (d_pars D) /\ tele_scoped np (d_idx D)
  /\ Forall (ctor_scoped np) (d_ctors D).

Section Decl.

Variables (d : nat) (D : decl term).

Lemma rec_ty_scoped n ra :
  recarg_scoped (n + length (d_pars D)) ra ->
  scoped (n + length (d_pars D)) (rec_ty d D n ra).
Proof.
  destruct ra as [[A|] ix]; cbn.
  - intros [HA Hix]. apply scoped_Prod; [exact HA|].
    apply scoped_Ind; [|exact Hix].
    apply Forall_map, Forall_forall. intros t Ht.
    apply (scoped_lift_by (S n) (length (d_pars D))).
    eapply Forall_forall; [apply Forall_vars|]; eauto.
  - intros Hix. apply scoped_Ind; [|exact Hix].
    apply Forall_map, Forall_forall. intros t Ht.
    apply (scoped_lift_by n (length (d_pars D))).
    eapply Forall_forall; [apply Forall_vars|]; eauto.
Qed.

Lemma rec_tele_scoped n k recs :
  Forall (recarg_scoped (n + length (d_pars D))) recs ->
  tele_scoped (k + (n + length (d_pars D)))
    (mapi (fun r ra => lift_by r (rec_ty d D n ra)) k recs).
Proof.
  intros Hrecs. revert k; induction Hrecs as [|ra recs Hra _ IH]; intros k;
    cbn; [exact I|].
  split; [|apply (IH (S k))]. apply scoped_lift_by. now apply rec_ty_scoped.
Qed.

Lemma arg_tele_scoped c :
  ctor_scoped (length (d_pars D)) c ->
  tele_scoped (length (d_pars D)) (arg_tele d D c).
Proof.
  intros (Hargs & Hrecs & _). unfold arg_tele.
  apply tele_scoped_app; [exact Hargs|].
  exact (rec_tele_scoped _ 0 _ Hrecs).
Qed.

Lemma ih_ty_subst ps P n m r ra (σ : nat -> term) :
  r < m -> length ps = length (d_pars D) ->
  recarg_scoped (n + length (d_pars D)) ra ->
  subst1 (upn_subst r (upn_subst (n + m) σ)) (ih_ty ps P n m r ra) =
  ih_ty (map (subst1 σ) ps) (subst1 σ P) n m r ra.
Proof.
  clear d.
  intros Hr Hps Hra. rewrite upn_subst_add.
  replace (r + (n + m)) with (n + (m + r)) by lia.
  destruct ra as [[A|] ix]; cbn [ih_ty]; cbn in Hra; rewrite <- Hps in Hra.
  - destruct Hra as [HA Hix].
    rewrite Prod_subst, up_subst_eq.
    change (up_subst (upn_subst (n + (m + r)) σ))
      with (upn_subst (S (n + (m + r))) σ).
    f_equal.
    + rewrite (Nat.add_comm n (m + r)), <- upn_subst_add, lift_by_upn,
        inst_upn_subst by exact HA. reflexivity.
    + rewrite motive_at_subst. f_equal.
      * apply lift_by_upn.
      * rewrite map_map. apply map_ext_in. intros t Ht.
        rewrite (Nat.add_comm n (m + r)), ren_upren_upn, inst_upn_subst;
          [reflexivity|].
        now apply (proj1 (Forall_forall _ _) Hix).
      * rewrite App_subst, !subst_var, !upn_subst_low by lia. reflexivity.
  - rewrite motive_at_subst. f_equal.
    + apply lift_by_upn.
    + rewrite map_map. apply map_ext_in. intros t Ht.
      rewrite (Nat.add_comm n (m + r)), <- upn_subst_add, lift_by_upn,
        inst_upn_subst; [reflexivity|].
      now apply (proj1 (Forall_forall _ _) Hra).
    + rewrite subst_var. apply upn_subst_low. lia.
Qed.

Lemma ih_tele_subst_gen ps P n m k recs (σ : nat -> term) :
  k + length recs <= m -> length ps = length (d_pars D) ->
  Forall (recarg_scoped (n + length (d_pars D))) recs ->
  mapi (fun j A => subst1 (upn_subst j (upn_subst (n + m) σ)) A) k
    (mapi (ih_ty ps P n m) k recs) =
  mapi (ih_ty (map (subst1 σ) ps) (subst1 σ P) n m) k recs.
Proof.
  clear d.
  intros Hk Hps Hrecs. revert k Hk.
  induction Hrecs as [|ra recs Hra _ IH]; intros k Hk; cbn in *; [reflexivity|].
  rewrite ih_ty_subst by (auto; lia). f_equal. apply IH. lia.
Qed.

(** The branch types commute with substitution. *)
Lemma branch_ty_subst ps P k c (σ : nat -> term) :
  length ps = length (d_pars D) -> ctor_scoped (length (d_pars D)) c ->
  subst1 σ (branch_ty d D ps P k c) =
  branch_ty d D (map (subst1 σ) ps) (subst1 σ P) k c.
Proof.
  intros Hps Hc. pose proof (arg_tele_scoped c Hc) as Harg.
  destruct Hc as (_ & Hrecs & Hret). unfold branch_ty. cbv zeta.
  set (n := length (c_args c)) in *. set (m := length (c_recs c)) in *.
  rewrite Pis_subst, inst_tele_subst by now rewrite Hps.
  assert (Hlen : length (inst_tele ps (arg_tele d D c)) = n + m).
  { unfold inst_tele, arg_tele. rewrite length_mapi, length_app, length_mapi.
    reflexivity. }
  rewrite Hlen. f_equal.
  rewrite Pis_subst. unfold ih_tele. fold n m.
  rewrite ih_tele_subst_gen by (auto; lia). f_equal.
  rewrite length_mapi, upn_subst_add. fold m.
  replace (m + (n + m)) with (n + (m + m)) by lia.
  rewrite motive_at_subst. f_equal.
  - apply lift_by_upn.
  - rewrite map_map. apply map_ext_in. intros t Ht.
    rewrite (Nat.add_comm n (m + m)), <- upn_subst_add, lift_by_upn,
      inst_upn_subst; [reflexivity|].
    rewrite Hps. now apply (proj1 (Forall_forall _ _) Hret).
  - rewrite Con_subst, !map_map. f_equal.
    + apply map_ext. intros t. apply lift_by_upn.
    + apply map_ext_in. intros t Ht. unfold vars in Ht.
      apply in_map_iff in Ht as (i & <- & Hi%in_seq).
      apply lift_ids_upn. lia.
Qed.

End Decl.

End Laws.
