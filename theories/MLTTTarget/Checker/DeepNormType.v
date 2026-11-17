(** Deep normalisation in [Type] for D5, from the [inhabited] deep
    normalisation that completeness of algorithmic conversion gives:
    D5's logical relation is in [Prop], so its consequences are
    [inhabited], while a checker recurses on derivations. A derivation
    is rebuilt from the subjects of its judgment, which fix each step
    but the reductions to weak-head normal form, computed as in
    [NormalisationType.v], and the inferred types of neutrals, unique
    by [dnf_det]. The recursion is on the accessibility of a relation
    between problems, [below], read off the heights of the derivations
    that exist in [Prop].

    The derivations compute, so that the deciders built on them run by
    [vm_compute] (docs/experiments/decider-timing.md): the proofs are
    transparent, the recursion is guarded by [Acc_intro_generator] on
    [below_n], which is well-founded because it carries the bound, and
    the equations of terms that a derivation is cast along are decided
    again by [teq], since a cast along an opaque equation stops
    reduction.

    Source: Written here, following the recursion on accessibility of
    MLTTTarget.TypingProperties.NormalisationType for weak-head
    normal forms, over the deep normalisation that LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024) defines in
    theories/TypingProperties/NormalisationDefinition.v at commit
    9ca549d.

    The file is D3's MLTTUniverses.Checker.DeepNormType, with the
    cases of unit, booleans, sums and their codes; a weak-head normal
    form of the unit type is a deep normal form by η. Unlike D3's file,
    its derivations compute.

    System: MLTTTarget. Layer: algorithms.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.TypingProperties Require Import
  NormalisationDefinition DeepNormDefinition DeepNormProperties
  NormalisationType.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.Algorithmic Require Import ConvConvBasics
  DeepNormalisation.
From Loquat.MLTTTarget.Checker Require Import DeepNormBounds.
From Stdlib Require Import Lia.

Import DeclarativeTypingData.

(** ** Solving each problem from the problems below it *)

(** Each lemma takes a bound on its problem, [ev], and the solutions of
    the problems below it, [rec]. *)

(** An equation of terms, re-proved by deciding it, so that it computes. *)
Definition teq {t u : term} (e : t = u) : t = u :=
  match Equations.Prop.Classes.eq_dec t u with
  | left e' => e'
  | right n => False_ind _ (n e)
  end.

Lemma solve_tm Γ A t
  (ev : Ev (Ptm Γ A t))
  (rec : forall q, below q (Ptm Γ A t) -> Out q) :
  dnorm_tm Γ A t.
Proof.
  assert (nA : inhabited (normalising A)).
  { destruct ev as [k h]; open_ev h; pose proof (dnf_tm_whnf d) as [iA _].
    constructor; exists A'; [exact r|now apply isType_whnf]. }
  assert (nt : inhabited (normalising t)).
  { destruct ev as [k h]; open_ev h; pose proof (dnf_tm_whnf d) as [_ wt].
    constructor; exists t'; [exact r0|exact wt]. }
  destruct (normalising_type _ nA) as [A' rA wA].
  destruct (normalising_type _ nt) as [t' rt wt].
  econstructor; [exact rA|exact rt|].
  apply (rec (Pnf Γ A' t')); intros k h; open_ev h.
  pose proof (dnf_tm_whnf d) as [iA wt'].
  rewrite (whred_det _ _ _ wA (isType_whnf _ iA) rA r).
  rewrite (whred_det _ _ _ wt wt' rt r0).
  exists d; lia.
Defined. (* data: a derivation in Type, computed by reduction *)

Lemma solve_ty Γ A
  (ev : Ev (Pty Γ A))
  (rec : forall q, below q (Pty Γ A) -> Out q) :
  dnorm_ty Γ A.
Proof.
  assert (nA : inhabited (normalising A)).
  { destruct ev as [k h]; open_ev h.
    constructor; exists A'; [exact r|now eapply isType_whnf, dnf_ty_isType]. }
  destruct (normalising_type _ nA) as [A' rA wA].
  econstructor; [exact rA|].
  apply (rec (Pnfty Γ A')); intros k h; open_ev h.
  rewrite (whred_det _ _ _ wA (isType_whnf _ (dnf_ty_isType d)) rA r).
  exists d; lia.
Defined. (* data: a derivation in Type, computed by reduction *)

Lemma solve_nr Γ m
  (ev : Ev (Pnr Γ m))
  (rec : forall q, below q (Pnr Γ m) -> Out q) :
  ∑ T, dneu_red Γ T m.
Proof.
  destruct (rec (Pneu Γ m)) as [A dA].
  { intros k h; open_ev h; exists A, d; lia. }
  assert (nA : inhabited (normalising A)).
  { destruct ev as [k h]; open_ev h.
    rewrite <- (dneu_uniq d dA) in r.
    constructor; econstructor; eassumption. }
  destruct (normalising_type _ nA) as [A' rA wA].
  exists A'; econstructor; eassumption.
Defined. (* data: a derivation in Type, computed by reduction *)

Lemma solve_nfty Γ A
  (ev : Ev (Pnfty Γ A))
  (rec : forall q, below q (Pnfty Γ A) -> Out q) :
  dnf_ty Γ A.
Proof.
  destruct A; try solve [refute ev].
  all: try solve [constructor].
  - constructor; [apply (rec (Pty Γ A1))|apply (rec (Pty (Γ,, A1) A2))].
    all: intros k h; open_ev h; close_bd.
  - constructor; [apply (rec (Pty Γ A1))|apply (rec (Pty (Γ,, A1) A2))].
    all: intros k h; open_ev h; close_bd.
  - constructor; [apply (rec (Pty Γ A1))|apply (rec (Ptm Γ A1 A2))
      |apply (rec (Ptm Γ A1 A3))].
    all: intros k h; open_ev h; close_bd.
  - constructor; [apply (rec (Pty Γ A1))|apply (rec (Pty Γ A2))].
    all: intros k h; open_ev h; close_bd.
  - assert (w : whne (tEl A)).
    { apply inhabited_dec; [apply whne_dec|].
      destruct ev as [k h]; open_ev h; now constructor. }
    destruct (rec (Pneu Γ A)) as [T dT].
    { intros k h; open_ev h; exists T, d; lia. }
    econstructor; eassumption.
Defined. (* data: a derivation in Type, computed by reduction *)

Lemma solve_neu Γ m
  (ev : Ev (Pneu Γ m))
  (rec : forall q, below q (Pneu Γ m) -> Out q) :
  ∑ T, dneu Γ T m.
Proof.
  destruct m; try solve [refute ev].
  1: destruct (in_ctx_dec Γ n) as [[T h]|h]; [exists T; now constructor|refute ev].
  (** The other neutrals: first the type of the neutral in head
      position, whose shape the problem fixes. *)
  all: match goal with |- ∑ _, dneu _ _ ?m =>
    let n := match m with
      | tApp ?n _ => n | tNatElim _ _ _ ?n => n | tEmptyElim _ ?n => n
      | tFst ?n => n | tSnd ?n => n | tIdElim _ _ _ _ _ ?n => n
      | tBoolElim _ _ _ ?n => n | tSumElim _ _ _ _ _ ?n => n
      | cLift ?n => n end in
    destruct (rec (Pnr Γ n)) as [X dX]; [intros k h; open_ev h; close_bd|]
  end.
  all: destruct X; try solve [refute ev].
  all: eexists; econstructor; [exact dX|..].
  all: match goal with
    | |- dnorm_tm ?G ?A ?t => apply (rec (Ptm G A t))
    | |- dnorm_ty ?G ?A => apply (rec (Pty G A))
    end.
  all: intros k h; open_ev h.
  all: try match goal with d : dneu_red _ _ _ |- _ =>
    pose proof (dneu_red_uniq dX d) as e; injection e; intros; subst end.
  all: close_bd.
Defined. (* data: a derivation in Type, computed by reduction *)

(** A neutral at a positive type. *)
Lemma solve_nf_neu Γ A t
  (ev : Ev (Pnf Γ A t))
  (rec : forall q, below q (Pnf Γ A t) -> Out q) :
  whne t ->
  (forall A0 B0, A <> tProd A0 B0) -> (forall A0 B0, A <> tSig A0 B0) ->
  A <> tUnit ->
  dnf_tm Γ A t.
Proof.
  intros wn nP nS nU.
  assert (iP : isPosType A).
  { apply inhabited_dec; [apply isPosType_dec|].
    destruct ev as [k h]; open_ev h; first [constructor; assumption|absurd_case]. }
  destruct (rec (Pneu Γ t)) as [T dT].
  { intros k h; open_ev h; first [close_bd|absurd_case]. }
  eapply termDeepNeu; eassumption.
Defined. (* data: a derivation in Type, computed by reduction *)

(** A weak-head normal form at a type that is neither a function type
    nor a Σ-type: a neutral, a canonical form of [ℕ] or of an identity
    type, or a code. *)
Lemma solve_nf_pos Γ A t
  (ev : Ev (Pnf Γ A t))
  (rec : forall q, below q (Pnf Γ A t) -> Out q) :
  (forall A0 B0, A <> tProd A0 B0) -> (forall A0 B0, A <> tSig A0 B0) ->
  A <> tUnit ->
  dnf_tm Γ A t.
Proof.
  intros nP nS nU.
  destruct (whne_dec t) as [wn|wn]; [now apply solve_nf_neu|].
  destruct t; try solve [refute ev].
  all: lazymatch goal with
    | |- dnf_tm _ _ ?t =>
      let T := lazymatch t with
        | tZero => constr:(tNat) | tSucc _ => constr:(tNat)
        | cU ?l _ => constr:(U l) | cNat ?l => constr:(U l)
        | cEmpty ?l => constr:(U l) | tTrue => constr:(tBool)
        | tFalse => constr:(tBool) | cUnit ?l => constr:(U l)
        | cBool ?l => constr:(U l) | _ => constr:(tRel 0) end in
      lazymatch T with
      | tRel 0 => destruct A; try solve [refute ev]
      | _ => assert (e : A = T)
          by (apply teq; destruct ev as [k h]; open_ev h;
              first [reflexivity|absurd_case]);
        subst A
      end
    end.
  all: econstructor.
  all: match goal with |- dnorm_tm ?G ?A ?t => apply (rec (Ptm G A t)) end.
  all: intros k h; open_ev h; first [close_bd|absurd_case].
Defined. (* data: a derivation in Type, computed by reduction *)

Lemma solve_nf Γ A t
  (ev : Ev (Pnf Γ A t))
  (rec : forall q, below q (Pnf Γ A t) -> Out q) :
  dnf_tm Γ A t.
Proof.
  assert (wt : whnf t).
  { apply inhabited_dec; [apply whnf_dec|].
    destruct ev as [k h]; cbn in h; destruct h as [d _].
    constructor; exact (snd (dnf_tm_whnf d)). }
  destruct A; try solve [apply solve_nf_pos; [exact ev|exact rec|intros ? ? ?; discriminate..|discriminate]].
  all: econstructor; [exact wt|..].
  all: match goal with |- dnorm_tm ?G ?A ?t => apply (rec (Ptm G A t)) end.
  all: intros k h; open_ev h; first [close_bd|absurd_case].
Defined. (* data: a derivation in Type, computed by reduction *)

(** ** Derivations from bounds, by recursion on accessibility *)

Definition below_n (q p : prob) : Prop := below q p /\ Ev p.

Lemma below_n_wf : well_founded below_n.
Proof.
  intros p; constructor; intros q [hb [k h]].
  pose proof (Bd_acc k p h) as a.
  destruct a as [a]; specialize (a q hb); clear hb h.
  induction a as [q _ IH]; constructor; intros r hr; exact (IH r (proj1 hr)).
Qed.

Lemma solve (p : prob) : Ev p -> Out p.
Proof.
  intros ev.
  pose proof (Acc_intro_generator 40 below_n_wf p) as a.
  induction a as [p _ IH] in ev |- *.
  pose proof (fun q hq => IH q (conj hq ev) (Ev_below q p hq ev)) as rec.
  clear IH.
  destruct p; cbn.
  - exact (solve_tm _ _ _ ev rec).
  - exact (solve_nf _ _ _ ev rec).
  - exact (solve_neu _ _ ev rec).
  - exact (solve_nr _ _ ev rec).
  - exact (solve_ty _ _ ev rec).
  - exact (solve_nfty _ _ ev rec).
Defined. (* data: a derivation in Type, computed by reduction *)

Theorem dnorm_tm_type {Γ A t} : inhabited (dnorm_tm Γ A t) -> dnorm_tm Γ A t.
Proof.
  intros h; apply (solve (Ptm Γ A t)).
  destruct h as [d]; exists (ht_tm d), d; constructor.
Defined. (* data: a derivation in Type, computed by reduction *)

Theorem dnorm_ty_type {Γ A} : inhabited (dnorm_ty Γ A) -> dnorm_ty Γ A.
Proof.
  intros h; apply (solve (Pty Γ A)).
  destruct h as [d]; exists (ht_ty d), d; constructor.
Defined. (* data: a derivation in Type, computed by reduction *)

Theorem dneu_type {Γ T m} : inhabited (dneu Γ T m) -> dneu Γ T m.
Proof.
  intros h; destruct (solve (Pneu Γ m)) as [T' d'].
  - destruct h as [d]; exists (ht_neu d), T, d; constructor.
  - enough (e : T = T') by (rewrite e; exact d').
    apply teq; destruct h as [d]; exact (dneu_uniq d' d).
Defined. (* data: a derivation in Type, computed by reduction *)

(** Well-typed terms and well-formed types deeply normalise, in [Type]. *)

Corollary dnorm_tm_complete_type {Γ A t} :
  [Γ |-[de] t : A] -> dnorm_tm Γ A t.
Proof.
  intros h; exact (dnorm_tm_type (dnorm_tm_complete h)).
Defined. (* data: a derivation in Type, computed by reduction *)

Corollary dnorm_ty_complete_type {Γ A} :
  [Γ |-[de] A] -> dnorm_ty Γ A.
Proof.
  intros h; exact (dnorm_ty_type (dnorm_ty_complete h)).
Defined. (* data: a derivation in Type, computed by reduction *)
