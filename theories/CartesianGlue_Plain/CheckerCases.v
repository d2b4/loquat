(** The cases of C2-Plain's type checker that do not read a Glue type:
    its results, the reading of a type's head under the hypotheses, and
    the cases of variables, booleans, [if], [abort] and systems. Each
    decides a judgment about a term or type under given cofibration
    hypotheses from the decisions about its parts under the hypotheses
    each part lives under. Inference returns a principal type (one
    every other type of the term equals) or refutes every type;
    checking decides typing at a well-formed type; types are decided
    well formed. Equality is decided by FaceDecision.v. Part (b1) of
    C2-Plain's Dec beyond the experiments.

    Source: Written here, following C2's CheckerCases.v and the cases
    of [abort] and systems of its CheckerIntro.v (CartesianGlue), for
    the fragment's rules. Departures from C2: the inversions of typing
    at [if], booleans and [abort] are proved here, since C2-Plain has no
    general inversion of typing, and the head of a type is the one
    Injectivity.v's [whd] reads, whose laws are proved here.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.FaceDecision, CartesianGlue_Plain.Injectivity,
    CartesianGlue_Plain.Inversion, CartesianGlue_Plain.Substitution,
    CartesianGlue_Plain.SysFaces, CartesianGlue_Plain.Stability, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianGlue_Plain Require Import FaceDecision Injectivity Inversion Substitution SysFaces
  Stability.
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
  destruct (ty_eq_dec_cof _ _ _ _ (has_ty_wf_ty _ _ _ _ HT) HA) as [E | NE].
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

(** Under [0 = 1] every typed term has the principal type [bool]. *)
Lemma principal_absurd phi Gamma t :
  entails phi cbot -> has_ty phi Gamma t TBool -> principal phi Gamma t TBool.
Proof.
  intros Hbot H; split; [exact H |]; intros X HX.
  exact (TE_absurd _ _ _ _ Hbot (has_ty_wf_ty _ _ _ _ H) (has_ty_wf_ty _ _ _ _ HX)).
Qed.

(** * Heads *)

Definition glue_view T :
  {a & {T' & {e & {B | T = TGlue a T' e B}}}} + {forall a T' e B, T <> TGlue a T' e B}.
Proof.
  destruct T; first [left; now do 4 eexists | right; discriminate].
Defined. (* data: a witness in Type; matches and projections on it reduce *)

(** A type and its reading, both well formed: where a Glue type's
    cofibration holds, it equals its partial type. *)
Lemma whd_ok phi Gamma A :
  wf_ty phi Gamma A -> wf_ty phi Gamma (whd phi A) /\ ty_eq phi Gamma A (whd phi A).
Proof.
  induction A as [| | | | a T IHT e B _]; intros HA; cbn; try (split; [exact HA | now apply TE_refl]).
  destruct (Decision.entails_dec phi a) as [Ha | Na]; [| split; [exact HA | now apply TE_refl]].
  inversion HA as [| ? ? ? ? ? ? ? HB HT Hf Hg]; subst.
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  destruct (IHT HT') as [HW E]; split; [exact HW |].
  exact (TE_trans _ _ _ _ _ (TE_glue_face _ _ _ _ _ _ HA Ha) E).
Qed.

(** * Inversions *)

Lemma bool_inv phi Gamma t X :
  has_ty phi Gamma t X -> t = ttrue \/ t = tfalse -> ty_eq phi Gamma TBool X.
Proof.
  induction 1; intros [E | E]; try discriminate; eauto using TE_trans;
    now apply TE_refl, W_bool.
Qed.

Lemma if_ty_inv phi Gamma C u v1 v2 X :
  has_ty phi Gamma (tif C u v1 v2) X -> ty_eq phi Gamma (ty_subst1 u C) X.
Proof.
  intros H; remember (tif C u v1 v2) as w eqn:E; induction H; inversion E; subst.
  - apply TE_refl, (wf_ty_subst1 _ _ _ _ TBool); [exact (has_ty_wf_ctx _ _ _ _ H0) | exact H | exact H0].
  - exact (TE_trans _ _ _ _ _ (IHhas_ty eq_refl) H0).
Qed.

Lemma abort_inv phi Gamma X : has_ty phi Gamma abort X -> entails phi cbot.
Proof. intros H; remember abort as w eqn:E; induction H; inversion E; subst; auto. Qed.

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

Definition infer_var phi Gamma n :
  wf_ctx phi Gamma -> inferred phi Gamma (var n).
Proof.
  intros HG; destruct (lookup Gamma n) as [T |] eqn:E.
  - apply lookup_in_ctx in E; left; exists T; split; [now apply T_var |].
    intros X (Y & HY & HYX)%var_inv; apply lookup_in_ctx in E, HY.
    rewrite E in HY; injection HY as ->; exact HYX.
  - right; intros X (Y & HY & _)%var_inv; apply lookup_in_ctx in HY; congruence.
Defined. (* computes: a decider, run by reduction *)

(** * The decisions of parts *)

(** Each under the hypotheses [phi]. *)
Definition forms (phi : list cof) (A : ty) : Type :=
  forall Gamma, wf_ctx phi Gamma -> formed phi Gamma A.

Definition infers (phi : list cof) (t : tm) : Type :=
  forall Gamma, wf_ctx phi Gamma -> inferred phi Gamma t.

Definition checks (phi : list cof) (t : tm) : Type :=
  forall Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> checked phi Gamma t A.

Definition chk_of_inf phi t (i : infers phi t) : checks phi t :=
  fun Gamma A HG HA => check_inferred phi Gamma t A HA (i Gamma HG).

(** * Booleans and [if] *)

Lemma principal_bool phi Gamma t :
  wf_ctx phi Gamma -> t = ttrue \/ t = tfalse -> principal phi Gamma t TBool.
Proof.
  intros HG Ht; split; [destruct Ht as [-> | ->]; now constructor |].
  intros X HX; exact (bool_inv _ _ _ _ HX Ht).
Qed.

Definition infer_bool phi Gamma t :
  wf_ctx phi Gamma -> t = ttrue \/ t = tfalse -> inferred phi Gamma t.
Proof.
  intros HG Ht; left; exists TBool; exact (principal_bool _ _ _ HG Ht).
Defined. (* computes: a decider, run by reduction *)

Definition infer_if phi C u v1 v2 :
  forms phi C -> checks phi u -> checks phi v1 -> checks phi v2 -> infers phi (tif C u v1 v2).
Proof.
  intros fC cu c1 c2 Gamma HG.
  pose proof (C_cons _ _ _ HG (W_bool _ _ HG)) as HG'.
  destruct (fC _ HG') as [HC | N]; [| right; intros X H; apply if_inv in H; tauto].
  destruct (cu _ TBool HG (W_bool _ _ HG)) as [Hu | N];
    [| right; intros X H; apply if_inv in H; tauto].
  destruct (c1 _ (ty_subst1 ttrue C) HG (wf_ty_subst1 _ _ _ _ _ HG HC (T_true _ _ HG)))
    as [H1 | N]; [| right; intros X H; apply if_inv in H; tauto].
  destruct (c2 _ (ty_subst1 tfalse C) HG (wf_ty_subst1 _ _ _ _ _ HG HC (T_false _ _ HG)))
    as [H2 | N]; [| right; intros X H; apply if_inv in H; tauto].
  left; exists (ty_subst1 u C); split; [now apply T_if |].
  intros X H; exact (if_ty_inv _ _ _ _ _ _ _ H).
Defined. (* computes: a decider, run by reduction *)

(** * [abort] and systems *)

Definition check_abort phi : checks phi abort.
Proof.
  intros Gamma A HG HA; destruct (entails_dec phi cbot) as [Hbot | Hc];
    [left; now apply T_abort |].
  right; intros H; exact (Hc (abort_inv _ _ _ H)).
Defined. (* computes: a decider, run by reduction *)

Definition check_split phi a t b u :
  checks (a :: phi) t -> checks (b :: phi) u -> checks phi (tsplit a t b u).
Proof.
  intros ct cu Gamma A HG HA.
  destruct (entails_dec phi (cor a b)) as [Hab | N];
    [| right; intros H; apply split_inv in H; tauto].
  destruct (ct Gamma A (wf_ctx_cof_weaken _ _ _ HG) (wf_ty_cof_weaken _ _ _ _ HA))
    as [Ht | N]; [| right; intros H; apply split_inv in H; tauto].
  destruct (cu Gamma A (wf_ctx_cof_weaken _ _ _ HG) (wf_ty_cof_weaken _ _ _ _ HA))
    as [Hu | N]; [| right; intros H; apply split_inv in H; tauto].
  destruct (tm_eq_dec_cof (b :: a :: phi) Gamma t u A (has_ty_cof_weaken _ _ _ _ _ Ht)
              (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu _ (cof_le_mid _ _ _)))
    as [E | N]; [left; now apply T_split | right; intros H; apply split_inv in H; tauto].
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [if] at a constant motive infers the motive at the scrutinee. *)
Example if_principal :
  principal [] [] (tif TBool ttrue tfalse ttrue) TBool.
Proof.
  split.
  - apply (T_if _ _ TBool ttrue tfalse ttrue);
      [apply W_bool, C_cons; [apply C_nil | apply W_bool, C_nil] | ..];
      first [apply T_true, C_nil | apply T_false, C_nil].
  - intros X H; exact (if_ty_inv _ _ _ _ _ _ _ H).
Qed.
