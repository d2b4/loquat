(** The cases of C1c's type checker, one per rule: each decides a
    judgment about a term or type from the decisions about its parts.
    Inference returns a principal type (one every other type of the
    term equals) or refutes every type; checking decides typing at a
    well-formed type; types are decided well formed. This file holds
    the results, the helpers for inconsistent cofibrations and for the
    heads of types, and the cases of types, variables, booleans and
    [if]; CheckerRules.v holds the others, and Checker.v the recursion.

    Source: Written here, following C1b's [Checker.v], [CheckerSound.v]
    and [CheckerComplete.v] (CartesianPaths), for the rules of
    [Typing.v], which follow Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §§2.4–2.13. Departure from C1b: the checker is
    a decider that carries its typings, not a boolean function with
    soundness and completeness proved apart, since equality of types
    is decided by normalization with a fuel (FaceDecision.v), which
    needs the typings of both sides to find it. As in C1b, under
    [0 = 1] a type with no rule of its own for a term (as [bool] for
    a [λ]) is accepted, since every two types are equal there.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.Inversion,
    CartesianPiSigma.FaceDecision, CartesianPiSigma.TypingInversion,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPiSigma Require Export Inversion FaceDecision.
From Loquat.CartesianPiSigma Require Import TypingInversion.
Import ListNotations.

(** * Results *)

(** [T] is a principal type of [t]: [t] has it, and every type of [t]
    equals it. *)
Definition principal (phi : list cof) (Gamma : list ty) (t : tm) (T : ty) : Prop :=
  has_ty phi Gamma t T /\ forall X, has_ty phi Gamma t X -> ty_eq phi Gamma T X.

Definition inferred (phi : list cof) (Gamma : list ty) (t : tm) : Type :=
  {T | principal phi Gamma t T} + {forall X, ~ has_ty phi Gamma t X}.

Definition checked (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Type :=
  {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.

Definition formed (phi : list cof) (Gamma : list ty) (A : ty) : Type :=
  {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.

(** A checked term with an inferred type: its type equals the given
    one, decided face by face. *)
Definition check_inferred phi Gamma t A :
  wf_ty phi Gamma A -> inferred phi Gamma t -> checked phi Gamma t A.
Proof.
  intros HA [[T HTp] | N]; [| right; apply N].
  pose proof (proj1 HTp) as HT; pose proof (proj2 HTp) as Hp.
  destruct (ty_eq_hyp_dec _ _ _ _ (has_ty_wf_ty _ _ _ _ HT) HA) as [E | NE].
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

(** In consistent cofibrations a type equal to one of a binding or
    path head has that head. *)
Lemma eq_pi_head phi Gamma T A B :
  ~ entails phi cbot -> ty_eq phi Gamma T (TPi A B) -> exists A' B', T = TPi A' B'.
Proof.
  intros Hc E; destruct (ty_eq_inv _ _ _ _ E) as [Hbot | H]; [contradiction |].
  destruct T; try contradiction; eauto.
Qed.

Lemma eq_sigma_head phi Gamma T A B :
  ~ entails phi cbot -> ty_eq phi Gamma T (TSigma A B) -> exists A' B', T = TSigma A' B'.
Proof.
  intros Hc E; destruct (ty_eq_inv _ _ _ _ E) as [Hbot | H]; [contradiction |].
  destruct T; try contradiction; eauto.
Qed.

Lemma eq_path_head phi Gamma T A a0 a1 :
  ~ entails phi cbot -> ty_eq phi Gamma T (TPath A a0 a1) -> exists A' b0 b1, T = TPath A' b0 b1.
Proof.
  intros Hc E; destruct (ty_eq_inv _ _ _ _ E) as [Hbot | H]; [contradiction |].
  destruct T; try contradiction; eauto.
Qed.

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

Definition infer_var phi Gamma n : wf_ctx phi Gamma -> inferred phi Gamma (var n).
Proof.
  intros HG; destruct (lookup Gamma n) as [T |] eqn:E.
  - apply lookup_in_ctx in E; left; exists T; split; [now apply T_var |].
    intros X (Y & [_ HY] & HYX)%has_ty_inv; apply lookup_in_ctx in E, HY.
    rewrite E in HY; injection HY as ->; exact HYX.
  - right; intros X (Y & [_ HY] & _)%has_ty_inv; apply lookup_in_ctx in HY; congruence.
Defined. (* computes: a decider, run by reduction *)

(** * The decisions of parts *)

Definition forms (A : ty) : Type := forall phi Gamma, wf_ctx phi Gamma -> formed phi Gamma A.

Definition infers (t : tm) : Type := forall phi Gamma, wf_ctx phi Gamma -> inferred phi Gamma t.

Definition checks (t : tm) : Type :=
  forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> checked phi Gamma t A.

Definition chk_of_inf t (i : infers t) : checks t :=
  fun phi Gamma A HG HA => check_inferred phi Gamma t A HA (i phi Gamma HG).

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

(** * Types *)

Definition form_pi A B : forms A -> forms B -> forms (TPi A B).
Proof.
  intros fA fB phi Gamma HG.
  destruct (fA _ _ HG) as [HA | N]; [| right; intros H; exact (N (proj1 (wf_pi_inv _ _ _ _ H)))].
  destruct (fB _ _ (C_cons _ _ _ HG HA)) as [HB | N]; [left; now apply W_pi |].
  right; intros H; exact (N (proj2 (wf_pi_inv _ _ _ _ H))).
Defined. (* computes: a decider, run by reduction *)

Definition form_sigma A B : forms A -> forms B -> forms (TSigma A B).
Proof.
  intros fA fB phi Gamma HG.
  destruct (fA _ _ HG) as [HA | N]; [| right; intros H; exact (N (proj1 (wf_sigma_inv _ _ _ _ H)))].
  destruct (fB _ _ (C_cons _ _ _ HG HA)) as [HB | N]; [left; now apply W_sigma |].
  right; intros H; exact (N (proj2 (wf_sigma_inv _ _ _ _ H))).
Defined. (* computes: a decider, run by reduction *)

Definition form_path A a0 a1 : forms A -> checks a0 -> checks a1 -> forms (TPath A a0 a1).
Proof.
  intros fA c0 c1 phi Gamma HG.
  destruct (fA _ _ (wf_ctx_dshift _ _ HG)) as [HA | N];
    [| right; intros H; exact (N (proj1 (wf_path_inv _ _ _ _ _ H)))].
  destruct (c0 _ _ (ty_dsubst1 d0 A) HG (wf_ty_dsubst1 _ _ _ _ HA)) as [H0 | N];
    [| right; intros H; exact (N (proj1 (proj2 (wf_path_inv _ _ _ _ _ H))))].
  destruct (c1 _ _ (ty_dsubst1 d1 A) HG (wf_ty_dsubst1 _ _ _ _ HA)) as [H1 | N];
    [left; now apply W_path |].
  right; intros H; exact (N (proj2 (proj2 (wf_path_inv _ _ _ _ _ H)))).
Defined. (* computes: a decider, run by reduction *)

(** * Booleans and [if] *)

Lemma principal_bool phi Gamma t :
  wf_ctx phi Gamma -> t = ttrue \/ t = tfalse -> principal phi Gamma t TBool.
Proof.
  intros HG [-> | ->]; (split; [now constructor |]);
    intros X (Y & [_ ->] & E)%has_ty_inv; exact E.
Qed.

Definition infer_if C u v1 v2 :
  forms C -> checks u -> checks v1 -> checks v2 -> infers (tif C u v1 v2).
Proof.
  intros fC cu c1 c2 phi Gamma HG.
  pose proof (C_cons _ _ _ HG (W_bool _ _ HG)) as HG'.
  destruct (fC _ _ HG') as [HC | N]; [| right; intros X H; apply if_inv in H; tauto].
  destruct (cu _ _ TBool HG (W_bool _ _ HG)) as [Hu | N];
    [| right; intros X H; apply if_inv in H; tauto].
  destruct (c1 _ _ (ty_subst1 ttrue C) HG (wf_ty_subst1 _ _ _ _ _ HG HC (T_true _ _ HG)))
    as [H1 | N]; [| right; intros X H; apply if_inv in H; tauto].
  destruct (c2 _ _ (ty_subst1 tfalse C) HG (wf_ty_subst1 _ _ _ _ _ HG HC (T_false _ _ HG)))
    as [H2 | N]; [| right; intros X H; apply if_inv in H; tauto].
  left; exists (ty_subst1 u C); split; [now apply T_if |].
  intros X (Y & (_ & _ & _ & _ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)

