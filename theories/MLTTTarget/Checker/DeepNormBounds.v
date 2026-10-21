(** Bounds on the heights of D5's deep normalisation derivations, for
    the recursion of [DeepNormType.v]: the height of a derivation; the
    problems, one per judgment of deep normalisation; the bounds on a
    problem's derivations, which hold in [Prop]; the relation [below]
    between problems, whose accessibility follows from a bound; and
    the tactics that case on a bounded derivation.

    Source: Written here, for the recursion on accessibility of
    MLTTTarget.Checker.DeepNormType.

    The file is D3's MLTTUniverses.Checker.DeepNormBounds, with the
    heights of the derivations of unit, booleans, sums and their codes,
    and a case of [close_bd] for premises stated up to conversion.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.TypingProperties.DeepNormDefinition,
    MLTTTarget.TypingProperties.DeepNormProperties,
    MLTTTarget.TypingProperties.NormalisationType, Stdlib.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeepNormDefinition DeepNormProperties NormalisationType.
From Stdlib Require Import Lia.

(** Positive types, the types of neutral normal forms, are decidable. *)
Lemma isPosType_dec A : isPosType A + (isPosType A -> False).
Proof.
  destruct (whne_dec A) as [w|w]; [left; now constructor|].
  destruct A; try solve [left; constructor].
  all: right; intros h; inversion h; eauto.
Qed.

(** ** The height of a derivation *)

Fixpoint ht_tm {Γ A t} (d : dnorm_tm Γ A t) {struct d} : nat :=
  match d with
  | termDeepRed _ _ d' => S (ht_nf d')
  end
with ht_nf {Γ A t} (d : dnf_tm Γ A t) {struct d} : nat :=
  match d with
  | termDeepZero | termDeepRefl | termDeepcU | termDeepcNat | termDeepcEmpty
  | termDeepUnit _ | termDeepTrue | termDeepFalse
  | termDeepcUnit | termDeepcBool => 1
  | termDeepSucc d | termDeepInl d | termDeepInr d => S (ht_tm d)
  | termDeepFun _ d => S (ht_tm d)
  | termDeepPair _ d1 d2 => S (ht_tm d1 + ht_tm d2)
  | termDeepcProd d1 d2 | termDeepcSig d1 d2 | termDeepcSum d1 d2 =>
      S (ht_tm d1 + ht_tm d2)
  | termDeepcId d1 d2 d3 => S (ht_tm d1 + ht_tm d2 + ht_tm d3)
  | termDeepNeu d _ => S (ht_neu d)
  end
with ht_neu {Γ A t} (d : dneu Γ A t) {struct d} : nat :=
  match d with
  | neuDeepVar _ => 1
  | neuDeepApp d1 d2 => S (ht_nr d1 + ht_tm d2)
  | neuDeepNatElim d1 d2 d3 d4 => S (ht_nr d1 + ht_ty d2 + ht_tm d3 + ht_tm d4)
  | neuDeepEmptyElim d1 d2 => S (ht_nr d1 + ht_ty d2)
  | neuDeepFst d | neuDeepSnd d | neuDeepLift d => S (ht_nr d)
  | neuDeepIdElim d1 d2 d3 => S (ht_nr d1 + ht_ty d2 + ht_tm d3)
  | neuDeepBoolElim d1 d2 d3 d4 | neuDeepSumElim d1 d2 d3 d4 =>
      S (ht_nr d1 + ht_ty d2 + ht_tm d3 + ht_tm d4)
  end
with ht_nr {Γ A t} (d : dneu_red Γ A t) {struct d} : nat :=
  match d with
  | neuDeepRed d _ _ => S (ht_neu d)
  end
with ht_ty {Γ A} (d : dnorm_ty Γ A) {struct d} : nat :=
  match d with
  | typeDeepNorm _ d => S (ht_nfty d)
  end
with ht_nfty {Γ A} (d : dnf_ty Γ A) {struct d} : nat :=
  match d with
  | typeDeepU | typeDeepNat | typeDeepEmpty | typeDeepUnit | typeDeepBool => 1
  | typeDeepPi d1 d2 | typeDeepSig d1 d2 | typeDeepSum d1 d2 =>
      S (ht_ty d1 + ht_ty d2)
  | typeDeepId d1 d2 d3 => S (ht_ty d1 + ht_tm d2 + ht_tm d3)
  | typeDeepEl _ d => S (ht_neu d)
  end.


(** ** Problems, bounds and solutions *)

(** A problem names a judgment of deep normalisation and its subjects;
    the type of a deep neutral is left out, since it is inferred. *)
Inductive prob : Type :=
| Ptm (Γ : context) (A t : term)
| Pnf (Γ : context) (A t : term)
| Pneu (Γ : context) (m : term)
| Pnr (Γ : context) (m : term)
| Pty (Γ : context) (A : term)
| Pnfty (Γ : context) (A : term).

(** [Bd p k]: the problem has a derivation of height at most [k]. *)
Definition Bd (p : prob) (k : nat) : Prop :=
  match p with
  | Ptm Γ A t => exists d : dnorm_tm Γ A t, ht_tm d <= k
  | Pnf Γ A t => exists d : dnf_tm Γ A t, ht_nf d <= k
  | Pneu Γ m => exists T (d : dneu Γ T m), ht_neu d <= k
  | Pnr Γ m => exists T (d : dneu_red Γ T m), ht_nr d <= k
  | Pty Γ A => exists d : dnorm_ty Γ A, ht_ty d <= k
  | Pnfty Γ A => exists d : dnf_ty Γ A, ht_nfty d <= k
  end.

Definition Ev (p : prob) : Prop := exists k, Bd p k.

Definition Out (p : prob) : Type :=
  match p with
  | Ptm Γ A t => dnorm_tm Γ A t
  | Pnf Γ A t => dnf_tm Γ A t
  | Pneu Γ m => ∑ T, dneu Γ T m
  | Pnr Γ m => ∑ T, dneu_red Γ T m
  | Pty Γ A => dnorm_ty Γ A
  | Pnfty Γ A => dnf_ty Γ A
  end.

(** [q] is below [p] when each bound of [p] bounds [q] less one: the
    premises of the derivations of [p] are below it. *)
Definition below (q p : prob) : Prop := forall k, Bd p (S k) -> Bd q k.

Lemma Bd_zero p : Bd p 0 -> False.
Proof.
  destruct p; cbn.
  all: intros h; repeat destruct h as [? h].
  all: lazymatch type of h with ?x <= 0 => destruct x eqn:e; [|lia] end.
  all: match type of e with ?f ?d = 0 => destruct d; discriminate end.
Qed.

Lemma Ev_below q p : below q p -> Ev p -> Ev q.
Proof.
  intros hb [[|k] h]; [exfalso; exact (Bd_zero p h)|].
  exists k; exact (hb k h).
Qed.

Lemma Bd_acc k : forall p, Bd p k -> Acc below p.
Proof.
  induction k as [|k IH]; intros p h; constructor; intros q hq.
  - exfalso; exact (Bd_zero p h).
  - exact (IH q (hq k h)).
Qed.

(** Open a bound on a problem: case on the derivation, with its
    indices generalised and then matched. *)
Ltac open_ev h :=
  let d := fresh "d" in let hd := fresh "hd" in
  cbn in h; repeat match type of h with ex (fun _ : term => _) => destruct h as [? h] end;
  destruct h as [d hd]; revert hd;
  lazymatch type of d with
  | _ ?G ?X ?Y =>
    let g := fresh "g" in let x := fresh "x" in let y := fresh "y" in
    remember G as g eqn:? in d |- *; remember X as x eqn:? in d |- *;
    remember Y as y eqn:? in d |- *
  | _ ?G ?X =>
    let g := fresh "g" in let x := fresh "x" in
    remember G as g eqn:? in d |- *; remember X as x eqn:? in d |- *
  end;
  destruct d; intros hd; cbn in hd; try discriminate;
  repeat (subst; match goal with
    | e : ?a = ?a |- _ => clear e
    | e : _ = _ |- _ => injection e; clear e; intros
    end); subst.

(** Close a case that a bound makes impossible. *)
Ltac absurd_case :=
  exfalso; solve [match goal with w : whne _ |- _ => inversion w end
    | match goal with i : isPosType _ |- _ =>
        inversion i; subst; match goal with w : whne _ |- _ => inversion w end end
    | match goal with d : dneu _ _ _, w : whne _ -> False |- _ =>
        exact (w (dneu_whne d)) end
    | match goal with h1 : dneu_red ?G _ ?t, h2 : dneu_red ?G _ ?t |- _ =>
        pose proof (dneu_red_uniq h1 h2); discriminate end
    | match goal with h : forall _ _, _ <> _ |- _ => now apply (h _ _ eq_refl) end
    | eauto | congruence].

(** Refute a problem whose bounds are all impossible. *)
Ltac refute ev :=
  exfalso; let k := fresh "k" in let h := fresh "h" in
  destruct ev as [k h]; open_ev h; absurd_case.

(** Close a bound by one of the premises in context. The last case
    takes a premise whose type the goal states in another, convertible
    form, as the branches of the eliminator of sums are stated. *)
Ltac close_bd :=
  cbn; match goal with
  | d : ?T |- exists _ : ?T, _ => exists d; lia
  | d : ?I ?G ?T ?m |- exists _, exists _ : ?I ?G _ ?m, _ => exists T, d; lia
  | d : dnorm_tm ?G ?A ?t |- exists _ : dnorm_tm ?G ?A' ?t, _ =>
      change A' with A; exists d; lia
  end.
