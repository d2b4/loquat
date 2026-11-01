(** Toward reflection, gluing and readback in C4's completeness model
    (C4's Norm, part (n3d7b3a), docs/plans/c4-norm.md): the neutral
    readings of a computation at a closure equal to an expected one
    ([cneu]), and the agreement of a computation with another at a
    stage ([cagree]); the statements of reflection, gluing, readback,
    eventual definedness and type readback at a closure and its
    relation, which a later part proves at every derivation of [teq_],
    at its left closure, the right one following by symmetry; and the
    move of a neutral reading to a closure at its head, where its
    reflection reads as at the unfolded type.

    Source: Written here, following C3's NbeGlue.v (CartesianCircle),
    whose [cneu], [cagree], [crefl_at], [cglue_at], [crb_at] and
    [cdef_at] are stated at one type, and whose [rreflect_head] and
    [cneu_head] move a neutral reading to the head of its closure.
    Departures:
    - C3's statements at a type quantify over its closures, at which
      [cper] is a fixpoint on the type; C4's relation is the index of a
      derivation of [teq_], so they are stated at a closure and a
      relation, and C3's [cper] at a later stage is a derivation at the
      shifted closure with its relation.
    - Reflection is by fuel (Evaluation.v), and at [TEl t] it reads
      [t] first, so a reflection at a Glue type whose cofibration holds
      or at a decoded [TEl t] agrees with the reflection at the
      unfolded type up to the fuel ([rcof]), not equally, and the head
      of a closure is reached by [teq_rhead]'s unfolding
      ([teq_rhead_reflect]), with the environment of the code [t] reads
      ([rcof_reflect_el]).
    - C3's [cagree] asks the readings of [c] at its stage to be cofinal
      with those of [x]; C4's asks [c] shifted by the stage to be
      cofinal with [x] at every stage, uniformly in the fuel ([ccof]),
      so that the second projections of cofinal pairs, which read the
      first projection at every later stage, are cofinal, and gluing at
      [Σ] needs no derivation to a neutral pair's family, which C4's
      clause at [Σ] cannot hold (the decision of 2026-11-01 on gluing
      at Σ).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAgree, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbePerIrrel, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbePerUnfold.
From Loquat.CartesianUniverses Require Export NbeAgree NbePerIrrel.
Import ListNotations.

(** * Reflection at an unfolded type *)

Lemma reflect_glue_on n a T f B rho delta e : decide [] (csubst delta a) = true ->
  reflect (S n) (TGlue a T f B) rho delta e = reflect n T rho delta e.
Proof. intros Ha; simpl; rewrite Ha; reflexivity. Qed.

Lemma reflect_el n t rho delta e : reflect (S n) (TEl t) rho delta e =
  match eval n t rho delta dvar with
  | RCode A' rho' delta' => reflect n A' rho' delta' e
  | RNf _ => RNf e
  | RBot => RBot
  | _ => RNf abort
  end.
Proof. reflexivity. Qed.

(** Reflection at a Glue type whose cofibration holds reads as at its
    [T], one fuel down. *)
Lemma rcof_reflect_glue_on a T f B rho delta e : cenv_mono rho -> decide [] (csubst delta a) = true ->
  rcof (fun m => reflect m (TGlue a T f B) (cat rho m) delta e) (fun m => reflect m T (cat rho m) delta e).
Proof.
  intros Hr Ha; split; intros m.
  - exists m; destruct m as [| n]; [exact I |]; rewrite (reflect_glue_on _ _ _ _ _ _ _ _ Ha).
    apply reflect_le; [lia | apply env_le_refl | apply seq_refl].
  - exists (S m); rewrite (reflect_glue_on _ _ _ _ _ _ _ _ Ha).
    apply reflect_le; [lia | intros k; apply Hr; lia | apply seq_refl].
Qed.

(** Reflection at [TEl t], where [t] reads a code at the identity stage,
    reads as at the code's decoding under the environment of the codes
    [t] reads, one fuel down. *)
Lemma rcof_reflect_el t rho delta A1 delta1 e : cenv_mono rho ->
  ccode (ceval t rho delta) dvar A1 delta1 ->
  rcof (fun m => reflect m (TEl t) (cat rho m) delta e)
    (fun m => reflect m A1 (cat (ccode_env (ceval t rho delta) dvar) m) delta1 e).
Proof.
  intros Hr (m1 & rho1 & E1); pose proof (cmono_eval t rho delta Hr) as Mc.
  split; intros m.
  - exists m; destruct m as [| n]; [exact I |]; rewrite reflect_el.
    pose proof (eval_le n (S n) t (cat rho (S n)) (cat rho (S n)) delta dvar ltac:(lia)
                  (env_le_refl _)) as L.
    change (eval (S n) t (cat rho (S n)) delta dvar) with (ceval t rho delta (S n) dvar) in L.
    destruct (ccode_shape _ _ _ _ _ _ Mc E1 (S n)) as [E | (rho' & delta' & E & Hd)];
      rewrite E in L.
    + destruct (eval n t (cat rho (S n)) delta dvar); simpl in L; try contradiction;
        try discriminate; exact I.
    + destruct (eval n t (cat rho (S n)) delta dvar) as [| | | | | | | A2 rho2 delta2 |] eqn:Er;
        simpl in L; try contradiction; try discriminate; try exact I.
      destruct L as (<- & Hd2 & Hl).
      apply reflect_le; [lia | | intros i; rewrite Hd2; apply Hd].
      intros k s; unfold cat, ccode_env; rewrite E; apply Hl.
  - exists (S (Nat.max m m1)); rewrite reflect_el.
    pose proof (Mc _ _ (Nat.le_max_r m m1) dvar) as L1; rewrite E1 in L1.
    destruct (rle_code_inv _ _ _ _ L1) as (rhoM & deltaM & EM & HdM).
    pose proof (eval_le (Nat.max m m1) (Nat.max m m1) t (cat rho (Nat.max m m1))
                  (cat rho (S (Nat.max m m1))) delta dvar (le_n _)
                  ltac:(intros k; apply Hr; lia)) as L2.
    change (eval (Nat.max m m1) t (cat rho (Nat.max m m1)) delta dvar)
      with (ceval t rho delta (Nat.max m m1) dvar) in L2.
    rewrite EM in L2; destruct (rle_code_inv _ _ _ _ L2) as (rhor & deltar & Er & Hdr).
    rewrite Er; apply reflect_le; [lia | | intros i; rewrite <- Hdr, <- HdM; reflexivity].
    intros k s; unfold cat, ccode_env.
    pose proof (rle_trans _ _ _ (Mc _ _ (Nat.le_max_l m m1) dvar) (eq_ind _ (fun b => rle b _) L2 _ (eq_sym EM)))
      as L3.
    rewrite Er in L3; exact (rd_cenv_rle _ _ k s L3).
Qed.

Section Neutral.

Variables (l : nat) (U : nat -> crel).

(** * Moving a right closure to its head, with its reflections *)

(** [teq_rhead], with the reflections at the right closure agreeing,
    up to the fuel, with those at its head. *)
Lemma teq_rhead_reflect A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho' -> lhead A rho delta ->
  exists A2 rho2 delta2, cereg rho2 /\ lhead A2 rho2 delta2 /\
    teq_ l U A rho delta A2 rho2 delta2 R /\
    forall e, rcof (fun m => reflect m A' (cat rho' m) delta' e)
                (fun m => reflect m A2 (cat rho2 m) delta2 e).
Proof.
  induction 1; intros Hr' Hl.
  all: try solve [eexists; exists rho', delta'; split; [eassumption | split; [| split; [econstructor; eassumption |
                    intros; apply rcof_refl]]]; (exact I || assumption)].
  - unfold lhead in Hl; congruence.
  - destruct (IHteq_ Hr' Hl) as (A2 & rho2 & delta2 & M & Hh & D & Hc).
    exists A2, rho2, delta2; split; [exact M | split; [exact Hh | split; [exact D |]]].
    intros e; exact (rcof_trans _ _ _ (rcof_reflect_glue_on _ _ _ _ _ _ e (cereg_mono _ Hr') H0) (Hc e)).
  - destruct (H dvar) as (A1 & delta1 & Hc0); destruct (Hl _ _ Hc0).
  - destruct (H0 dvar) as (A1 & delta1 & Hc0).
    destruct (H2 _ _ Hc0 (cereg_code _ _ (creg_eval _ _ _ Hr')) Hl)
      as (A2 & rho2 & delta2 & M & Hh & D & Hc).
    exists A2, rho2, delta2; split; [exact M | split; [exact Hh | split; [exact D |]]].
    intros e; exact (rcof_trans _ _ _ (rcof_reflect_el _ _ _ _ _ e (cereg_mono _ Hr') Hc0) (Hc e)).
  - exists (TEl t'), rho', delta'; split; [exact Hr' | split; [| split; [eapply teq_ne; eassumption |
      intros; apply rcof_refl]]].
    destruct H as (e & e' & _ & He' & _).
    apply (lhead_ne _ _ _ e' (cereg_mono _ Hr') He').
Qed.

(** * Neutral readings and agreement *)

(** [c] reads at the stage [σ], up to the fuel, the neutral [e]
    reflected at a closure equal to [(A, ρ, δ)]. *)
Definition cneu (A : ty) (rho : cenv) (delta : stage) (c : comp) (sigma : stage) (e : tm) : Prop :=
  exists A1 rho1 delta1 R1, cereg rho1 /\ teq_ l U A rho delta A1 rho1 delta1 R1 /\
    rcof (fun m => c m sigma) (fun m => reflect m A1 (cat rho1 m) delta1 e).

(** At the stage [σ], [c] agrees with [x] read at the identity stage:
    [c] shifted by [σ] is cofinal with [x], or they read the same
    neutral at closures equal to [(A, ρ, δ)]. *)
Definition cagree (A : ty) (rho : cenv) (delta : stage) (c : comp) (sigma : stage) (x : comp)
  : Prop :=
  ccof (comp_shift sigma c) x \/
  exists e, cneu A rho delta c sigma e /\ cneu A rho delta x dvar e.

(** The first disjunct of [cagree] relates the readings at its stage. *)
Lemma cagree_rcof c sigma x : creg c -> ccof (comp_shift sigma c) x ->
  rcof (fun m => c m sigma) (fun m => x m dvar).
Proof. intros Rc H; exact (rcof_trans _ _ _ (rcof_shift_id _ _ Rc) (ccof_rcof _ _ dvar H)). Qed.

(** A neutral reading at a closure at its head is one at a closure at
    its head. *)
Lemma cneu_head A rho delta c sigma e : lhead A rho delta -> cneu A rho delta c sigma e ->
  exists A1 rho1 delta1 R1, cereg rho1 /\ lhead A1 rho1 delta1 /\
    teq_ l U A rho delta A1 rho1 delta1 R1 /\
    rcof (fun m => c m sigma) (fun m => reflect m A1 (cat rho1 m) delta1 e).
Proof.
  intros Hl (A1 & rho1 & delta1 & R1 & G & D & H).
  destruct (teq_rhead_reflect _ _ _ _ _ _ _ D G Hl) as (A2 & rho2 & delta2 & M & Hh & D2 & Hc).
  exists A2, rho2, delta2, R1; split; [exact M | split; [exact Hh | split; [exact D2 |]]].
  exact (rcof_trans _ _ _ H (Hc e)).
Qed.

(** A neutral reading at a Glue type whose cofibration holds is one at
    its [T]. *)
Lemma cneu_glue_on a T f B rho delta c sigma e : decide [] (csubst delta a) = true ->
  cneu (TGlue a T f B) rho delta c sigma e -> cneu T rho delta c sigma e.
Proof.
  intros Ha (A1 & rho1 & delta1 & R1 & G & D & H).
  exists A1, rho1, delta1, R1; split; [exact G | split; [| exact H]].
  exact (teq_glue_l_inv l U _ _ _ _ _ _ _ _ _ _ Ha D).
Qed.

(** A neutral reading at [TEl t], where [t] reads a code at the
    identity stage, is one at the code's decoding. *)
Lemma cneu_el t rho delta A1 delta1 c sigma e : cenv_mono rho ->
  ccode (ceval t rho delta) dvar A1 delta1 ->
  cneu (TEl t) rho delta c sigma e -> cneu A1 (ccode_env (ceval t rho delta) dvar) delta1 c sigma e.
Proof.
  intros Hr Hc (A2 & rho2 & delta2 & R2 & G & D & H).
  exists A2, rho2, delta2, R2; split; [exact G | split; [| exact H]].
  exact (teq_el_l_inv l U _ _ _ _ _ _ _ _ _ Hr Hc D).
Qed.

(** * The statements at a closure *)

(** Reflection: computations that at each stage read the same neutral,
    other than the canonical forms of [bool] and the circle, at
    closures equal to the expected one, or are related from that stage
    on, are related. *)
Definition crefl_at (A : ty) (rho : cenv) (delta : stage) (R : crel) : Prop :=
  forall c c', creg c -> creg c' ->
  (forall sigma,
     (exists e, nterm e /\ cneu A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
                cneu A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e) \/
     exists R', teq_ l U A (cenv_shift sigma rho) (dcomp sigma delta)
                  A (cenv_shift sigma rho) (dcomp sigma delta) R' /\
                R' (comp_shift sigma c) (comp_shift sigma c')) ->
  R c c'.

(** Gluing: a computation that at each stage agrees with one related to
    a fixed related computation from that stage on is related to it. *)
Definition cglue_at (A : ty) (rho : cenv) (delta : stage) (R : crel) : Prop :=
  forall c d, creg c -> R d d ->
  (forall sigma, exists x R',
     teq_ l U A (cenv_shift sigma rho) (dcomp sigma delta) A (cenv_shift sigma rho) (dcomp sigma delta) R' /\
     R' x (comp_shift sigma d) /\ cagree A (cenv_shift sigma rho) (dcomp sigma delta) c sigma x) ->
  R c d.

End Neutral.

(** Readback: related computations read back alike, each at its own
    closure. *)
Definition crb_at (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv) (delta' : stage)
  (R : crel) : Prop :=
  forall c c', R c c' -> exists t, crb A rho delta c t /\ crb A' rho' delta' c' t.

(** Eventual definedness: a related computation reads, at each stage,
    something other than [RBot] at some fuel. *)
Definition cdef_at (R : crel) : Prop := forall c c', R c c' -> forall sigma, exists m, c m sigma <> RBot.

(** [(A, ρ, δ)] reads back as the type [T], at some fuel. *)
Definition crbty (A : ty) (rho : cenv) (delta : stage) (T : ty) : Prop :=
  exists m, readback_ty m A (cat rho m) delta = Some T.

(** Type readback: two closures read back as one type. *)
Definition crbty_at (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv) (delta' : stage)
  : Prop :=
  exists T, crbty A rho delta T /\ crbty A' rho' delta' T.

(** * Examples *)

(** A computation that reads the normal form [e] at the identity stage
    reads there the neutral [e] at [bool]. *)
Example cneu_bool_nf l U rho delta e : cereg rho ->
  cneu l U TBool rho delta (fun _ _ => RNf e) dvar e.
Proof.
  intros G; exists TBool, rho, delta, bool_rel; split; [exact G | split; [apply teq_bool, releq_refl |]].
  split; intros m.
  - exists 1; reflexivity.
  - exists m; destruct m; reflexivity.
Qed.
