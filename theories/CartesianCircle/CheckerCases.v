(** The cases of C3's type checker, one per rule: each decides a
    judgment about a term or type under given cofibration hypotheses
    from the decisions about its parts under the hypotheses each part
    lives under. Inference returns a principal type (one every other
    type of the term equals), plain, or refutes every type; checking
    decides typing at a well-formed plain type; types are decided well
    formed. Contexts are plain, so that equality is decided by
    Decision.v. This file holds the results, the helpers for
    inconsistent cofibrations and for the heads of types, and the cases
    of variables, booleans and [if]; CheckerTypes.v, CheckerRules.v,
    CheckerIntro.v, CheckerGlue.v and CheckerS1.v hold the others, and
    Checker.v
    the recursion. Part
    (d8b) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerCases.v]
    (CartesianGlue), unchanged but for its header and imports, which
    is written here, following C1c's [CheckerCases.v]
    (CartesianPiSigma), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. Departures from C1c: a part is decided under the
    hypotheses it lives under, since a [glue] or [unglue] is decided
    only under some (decision of 2026-10-23 on the checker's
    fragment); the head of a type is the one [whd] reads under the
    hypotheses (HypInversion.v), since a Glue type equals its partial
    type where its cofibration holds; and inferred types are plain.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Inversion, CartesianCircle.Decision,
    CartesianCircle.HypInversion, CartesianCircle.TypingInversion,
    CartesianCircle.TypeDecision, CartesianCircle.Whd, CartesianCircle.Plain,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export Inversion Decision HypInversion Whd.
From Loquat.CartesianCircle Require Import TypingInversion TypeDecision Plain.
Import ListNotations.

(** * Results *)

(** [T] is a principal type of [t]: [t] has it, and every type of [t]
    equals it. *)
Definition principal (phi : list cof) (Gamma : list ty) (t : tm) (T : ty) : Prop :=
  has_ty phi Gamma t T /\ forall X, has_ty phi Gamma t X -> ty_eq phi Gamma T X.

Definition inferred (phi : list cof) (Gamma : list ty) (t : tm) : Type :=
  {T | principal phi Gamma t T /\ plain_ty T} + {forall X, ~ has_ty phi Gamma t X}.

Definition checked (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Type :=
  {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.

Definition formed (phi : list cof) (Gamma : list ty) (A : ty) : Type :=
  {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.

(** A checked term with an inferred type: its type equals the given
    one, decided face by face. *)
Definition check_inferred phi Gamma t A :
  plain_ctx Gamma -> plain_ty A -> wf_ty phi Gamma A -> inferred phi Gamma t ->
  checked phi Gamma t A.
Proof.
  intros PG PA HA [[T [HTp PT]] | N]; [| right; apply N].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (ty_eq_dec_cof _ _ _ _ PG PT PA (has_ty_wf_ty _ _ _ _ HT) HA) as [E | NE].
  - left; exact (T_conv _ _ _ _ _ HT E).
  - right; intros H; exact (NE (Hp _ H)).
Defined. (* computes: a decider, run by reduction *)

(** * Inconsistent cofibrations *)

Lemma has_ty_absurd phi Gamma t A B :
  entails phi cbot -> has_ty phi Gamma t A -> wf_ty phi Gamma B -> has_ty phi Gamma t B.
Proof.
  intros Hbot Ht HB.
  exact (T_conv _ _ _ _ _ Ht (TE_absurd _ _ _ _ Hbot (has_ty_wf_ty _ _ _ _ Ht) HB)).
Qed.

(** Under [0 = 1] a term has every well-formed type once it has one. *)
Definition checked_absurd phi Gamma t A B :
  entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  checked phi Gamma t A -> checked phi Gamma t B.
Proof.
  intros Hbot HA HB [H | N]; [left; exact (has_ty_absurd _ _ _ _ _ Hbot H HB) |].
  right; intros H; exact (N (has_ty_absurd _ _ _ _ _ Hbot H HA)).
Defined. (* computes: a decider, run by reduction *)

(** Under [0 = 1] every typed term has the principal type [bool]. *)
Lemma principal_absurd phi Gamma t :
  entails phi cbot -> has_ty phi Gamma t TBool -> principal phi Gamma t TBool.
Proof.
  intros Hbot H; split; [exact H |]; intros X HX.
  exact (TE_absurd _ _ _ _ Hbot (has_ty_wf_ty _ _ _ _ H) (has_ty_wf_ty _ _ _ _ HX)).
Qed.

(** * Heads *)

(** The heads of a type as [whd] reads it. *)
Definition pi_view T : {A & {B | T = TPi A B}} + {forall A B, T <> TPi A B}.
Proof.
  destruct T; first [left; now do 2 eexists | right; discriminate].
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Definition sigma_view T : {A & {B | T = TSigma A B}} + {forall A B, T <> TSigma A B}.
Proof.
  destruct T; first [left; now do 2 eexists | right; discriminate].
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Definition path_view T :
  {A & {a0 & {a1 | T = TPath A a0 a1}}} + {forall A a0 a1, T <> TPath A a0 a1}.
Proof.
  destruct T; first [left; now do 3 eexists | right; discriminate].
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Definition glue_view T :
  {a & {T' & {f & {B | T = TGlue a T' f B}}}} + {forall a T' f B, T <> TGlue a T' f B}.
Proof.
  destruct T; first [left; now do 4 eexists | right; discriminate].
Defined. (* data: a witness in Type; matches and projections on it reduce *)

(** A type and its reading, both well formed and plain. *)
Lemma whd_ok phi Gamma A :
  wf_ty phi Gamma A -> plain_ty A ->
  wf_ty phi Gamma (whd phi A) /\ ty_eq phi Gamma A (whd phi A) /\ plain_ty (whd phi A).
Proof.
  intros HA PA; destruct (whd_eq_hyp _ _ _ HA) as [HW E].
  split; [exact HW |]; split; [exact E | exact (plain_whd _ _ PA)].
Qed.

(** * Variables *)

Fixpoint lookup (Gamma : list ty) (n : nat) : option ty :=
  match Gamma, n with
  | A :: _, 0 => Some (ty_ren S A)
  | _ :: Gamma, S n => option_map (ty_ren S) (lookup Gamma n)
  | [], _ => None
  end.

Lemma lookup_in_ctx Gamma n A : lookup Gamma n = Some A <-> in_ctx Gamma n A.
Proof.
  split.
  - revert n A; induction Gamma as [| B Gamma IH]; intros [| n] A; cbn; try discriminate.
    + intros [=<-]; constructor.
    + destruct (lookup Gamma n) as [A' |] eqn:E; cbn; [| discriminate].
      intros [=<-]; constructor; now apply IH.
  - induction 1 as [| Gamma A B n _ IH]; cbn; [reflexivity | now rewrite IH].
Qed.

Lemma lookup_plain Gamma n A : plain_ctx Gamma -> lookup Gamma n = Some A -> plain_ty A.
Proof.
  revert n A; induction Gamma as [| B Gamma IH]; intros [| n] A PG; cbn; try discriminate;
    inversion PG as [| ? ? PB PG']; subst.
  - intros [=<-]; now apply plain_ty_ren.
  - destruct (lookup Gamma n) as [A' |] eqn:E; cbn; [| discriminate].
    intros [=<-]; apply plain_ty_ren; exact (IH _ _ PG' E).
Qed.

Definition infer_var phi Gamma n :
  wf_ctx phi Gamma -> plain_ctx Gamma -> inferred phi Gamma (var n).
Proof.
  intros HG PG; destruct (lookup Gamma n) as [T |] eqn:E.
  - pose proof (lookup_plain _ _ _ PG E) as PT.
    apply lookup_in_ctx in E; left; exists T; split; [split; [now apply T_var |] | exact PT].
    intros X (Y & [_ HY] & HYX)%has_ty_inv; apply lookup_in_ctx in E, HY.
    rewrite E in HY; injection HY as ->; exact HYX.
  - right; intros X (Y & [_ HY] & _)%has_ty_inv; apply lookup_in_ctx in HY; congruence.
Defined. (* computes: a decider, run by reduction *)

(** * The decisions of parts *)

(** Each under the hypotheses [phi], for plain contexts and types. *)
Definition forms (phi : list cof) (A : ty) : Type :=
  forall Gamma, wf_ctx phi Gamma -> plain_ctx Gamma -> formed phi Gamma A.

Definition infers (phi : list cof) (t : tm) : Type :=
  forall Gamma, wf_ctx phi Gamma -> plain_ctx Gamma -> inferred phi Gamma t.

Definition checks (phi : list cof) (t : tm) : Type :=
  forall Gamma A, wf_ctx phi Gamma -> plain_ctx Gamma -> wf_ty phi Gamma A -> plain_ty A ->
    checked phi Gamma t A.

Definition chk_of_inf phi t (i : infers phi t) : checks phi t :=
  fun Gamma A HG PG HA PA => check_inferred phi Gamma t A PG PA HA (i Gamma HG PG).

Lemma wf_pi_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma (TPi TBool TBool).
Proof.
  intros HG; apply W_pi; apply W_bool; [exact HG | exact (C_cons _ _ _ HG (W_bool _ _ HG))].
Qed.

Lemma wf_sigma_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma (TSigma TBool TBool).
Proof.
  intros HG; apply W_sigma; apply W_bool; [exact HG | exact (C_cons _ _ _ HG (W_bool _ _ HG))].
Qed.

Lemma wf_path_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma (TPath TBool ttrue ttrue).
Proof. intros HG; apply W_path; [apply W_bool, wf_ctx_dshift, HG | |]; now apply T_true. Qed.

Lemma plain_ctx_cons A Gamma : plain_ty A -> plain_ctx Gamma -> plain_ctx (A :: Gamma).
Proof. intros PA PG; exact (Forall_cons _ PA PG). Qed.

Lemma plain_ctx_dshift Gamma : plain_ctx Gamma -> plain_ctx (dshift_ctx Gamma).
Proof. intros PG; exact (plain_ctx_dsubst dshift Gamma PG). Qed.

(** * Booleans and [if] *)

Lemma principal_bool phi Gamma t :
  wf_ctx phi Gamma -> t = ttrue \/ t = tfalse -> principal phi Gamma t TBool.
Proof.
  intros HG [-> | ->]; (split; [now constructor |]);
    intros X (Y & [_ ->] & E)%has_ty_inv; exact E.
Qed.

Definition infer_bool phi Gamma t :
  wf_ctx phi Gamma -> t = ttrue \/ t = tfalse -> inferred phi Gamma t.
Proof.
  intros HG Ht; left; exists TBool; split; [exact (principal_bool _ _ _ HG Ht) | exact I].
Defined. (* computes: a decider, run by reduction *)

Definition infer_if phi C u v1 v2 :
  plain_ty C -> plain_tm u -> forms phi C -> checks phi u -> checks phi v1 -> checks phi v2 ->
  infers phi (tif C u v1 v2).
Proof.
  intros PC Pu fC cu c1 c2 Gamma HG PG.
  pose proof (C_cons _ _ _ HG (W_bool _ _ HG)) as HG'.
  destruct (fC _ HG' (plain_ctx_cons TBool _ I PG)) as [HC | N];
    [| right; intros X H; apply if_inv in H; tauto].
  destruct (cu _ TBool HG PG (W_bool _ _ HG) I) as [Hu | N];
    [| right; intros X H; apply if_inv in H; tauto].
  destruct (c1 _ (ty_subst1 ttrue C) HG PG (wf_ty_subst1 _ _ _ _ _ HG HC (T_true _ _ HG))
    (plain_ty_subst1 ttrue C I PC)) as [H1 | N]; [| right; intros X H; apply if_inv in H; tauto].
  destruct (c2 _ (ty_subst1 tfalse C) HG PG (wf_ty_subst1 _ _ _ _ _ HG HC (T_false _ _ HG))
    (plain_ty_subst1 tfalse C I PC)) as [H2 | N]; [| right; intros X H; apply if_inv in H; tauto].
  left; exists (ty_subst1 u C); split;
    [split; [now apply T_if |] | exact (plain_ty_subst1 _ _ Pu PC)].
  intros X (Y & (_ & _ & _ & _ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)
