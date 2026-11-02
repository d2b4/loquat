(** Inversions of C2-Plain's typing at [glue] and [unglue], and the
    reading of a Glue type under prime hypotheses that do not entail its
    cofibration: a type equal to it is read as a Glue type with an
    equivalent cofibration and equal parts (Injectivity.v's
    [ty_eq_inv]). So a [glue] checked at a type has parts typed at the
    parts of the type read, and an [unglue] has open terms equal to
    those of its argument's type read. CheckerGlue.v decides [glue] and
    [unglue] by them. Part (b2) of C2-Plain's Dec beyond the
    experiments.

    Source: Written here, following the inversions of C2's
    CheckerGlue.v and its HypInversion.v's [glue_inv_prime]
    (CartesianGlue), for the fragment's rules. Departures from C2: an
    equivalence is a pair [qeqv f g] of open terms, so [unglue]'s
    inversion gives its equivalence as such a pair, and its open terms
    are moved each to the context extended by the type of its argument
    read; C2-Plain has no general inversion of typing, so those of
    [glue] and [unglue] are proved here.

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.Injectivity,
    CartesianGlue_Plain.Inversion, CartesianGlue_Plain.Restriction,
    CartesianGlue_Plain.Substitution, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianGlue_Plain Require Import Injectivity Inversion Restriction Substitution.
Import ListNotations.

(** * Equivalences *)

(** Whether a term is a pair of open terms, an equivalence of the
    fragment. *)
Definition qeqv_view e : {f & {g | e = qeqv f g}} + {forall f g, e <> qeqv f g}.
Proof.
  refine (match e with pair (lam f) (lam g) => inleft (existT _ f (exist _ g eq_refl))
          | _ => inright _ end); intros f' g' E; discriminate E.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

(** * Inversions *)

Lemma glue_ty_inv phi Gamma a t u X :
  has_ty phi Gamma (glue a t u) X -> exists T f g B,
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) /\ has_ty phi Gamma u B /\
    has_ty (a :: phi) Gamma t T /\ tm_eq (a :: phi) Gamma (tm_subst1 t f) u B /\
    ty_eq phi Gamma (TGlue a T (qeqv f g) B) X.
Proof.
  intros H; remember (glue a t u) as w eqn:E; induction H; inversion E; subst.
  - exists T, f, g, B; repeat split; try assumption; now apply TE_refl.
  - destruct (IHhas_ty eq_refl) as (T & f & g & B' & Hw & Hu & Ht & Hf & HE).
    exists T, f, g, B'; repeat split; try assumption; exact (TE_trans _ _ _ _ _ HE H0).
Qed.

Lemma unglue_inv phi Gamma a e h X :
  has_ty phi Gamma (unglue a e h) X -> exists T f g B, e = qeqv f g /\
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) /\
    has_ty phi Gamma h (TGlue a T (qeqv f g) B) /\ ty_eq phi Gamma B X.
Proof.
  intros H; remember (unglue a e h) as w eqn:E; induction H; inversion E; subst.
  - exists T, f, g, B; repeat split; try assumption.
    exact (TE_refl _ _ _ (proj1 (wf_glue_inv _ _ _ _ _ _ _ H))).
  - destruct (IHhas_ty eq_refl) as (T & f & g & B' & -> & Hw & Hh & HE).
    exists T, f, g, B'; repeat split; try assumption; exact (TE_trans _ _ _ _ _ HE H0).
Qed.

Lemma unglue_qeqv_inv phi Gamma a f g h X :
  has_ty phi Gamma (unglue a (qeqv f g) h) X -> exists T B,
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) /\
    has_ty phi Gamma h (TGlue a T (qeqv f g) B) /\ ty_eq phi Gamma B X.
Proof.
  intros (T & f0 & g0 & B & E & H)%unglue_inv; unfold qeqv in E; injection E as -> ->.
  now exists T, B.
Qed.

(** Under prime hypotheses that do not entail [a], a type equal to a
    Glue type at [a] is read as a Glue type with equal parts. *)
Lemma glue_inv_prime phi Gamma a T e B X :
  cof_prime phi -> ~ entails phi a -> ty_eq phi Gamma (TGlue a T e B) X ->
  exists a' T' e' B', whd phi X = TGlue a' T' e' B' /\ glue_eq phi Gamma a T e B a' T' e' B'.
Proof.
  intros Hp Na E; pose proof (ty_eq_inv _ _ _ _ E _ Hp (cof_le_refl _)) as H.
  unfold head_eq in H; rewrite (whd_glue_out _ _ _ _ _ Na) in H.
  destruct (whd phi X) as [| | | | a' T' e' B']; try contradiction.
  now exists a', T', e', B'.
Qed.

(** Under absurd hypotheses, a term typed under a binder has every type
    under every binder. *)
Lemma has_ty_absurd_ctx phi Gamma A A' t B B' :
  entails phi cbot -> wf_ty phi Gamma A' -> wf_ty phi (A' :: Gamma) B' ->
  has_ty phi (A :: Gamma) t B -> has_ty phi (A' :: Gamma) t B'.
Proof.
  intros Hbot HA' HB' H; pose proof (has_ty_wf_ctx _ _ _ _ H) as HG.
  inversion HG as [| ? ? ? HG0 HA]; subst.
  pose proof (has_ty_binder _ _ _ _ HG0 HA' (TE_absurd _ _ _ _ Hbot HA' HA) _ _ H) as H'.
  exact (T_conv _ _ _ _ _ H' (TE_absurd _ _ _ _ Hbot (has_ty_wf_ty _ _ _ _ H') HB')).
Qed.

Lemma glue_check_inv phi Gamma a t u A a' T' f' g' B' :
  cof_prime phi -> ~ entails phi a -> whd phi A = TGlue a' T' (qeqv f' g') B' ->
  has_ty phi Gamma (glue a t u) A ->
  entails (a :: phi) a' /\ entails (a' :: phi) a /\ has_ty phi Gamma u B' /\
  has_ty (a :: phi) Gamma t T' /\ tm_eq (a :: phi) Gamma (tm_subst1 t f') u B'.
Proof.
  intros Hp Na EV H.
  destruct (glue_ty_inv _ _ _ _ _ _ H) as (T & f & g & B & HW & Hu & Ht & E & EX).
  destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na EX) as (a1 & T1 & e1 & B1 & EV' & G).
  rewrite EV in EV'; injection EV' as <- <- <- <-.
  destruct G as (Ha & Ha' & EB & ET & f0 & g0 & f1 & g1 & E0 & E1 & Ef & _).
  unfold qeqv in E0, E1; injection E0 as <- <-; injection E1 as <- <-.
  pose proof (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl _ a)) as EB'.
  split; [exact Ha |]; split; [exact Ha' |]; split; [exact (T_conv _ _ _ _ _ Hu EB) |].
  split; [exact (T_conv _ _ _ _ _ Ht ET) |].
  apply (E_conv _ _ _ _ B); [| exact EB'].
  apply (E_trans _ _ _ (tm_subst1 t f)); [| exact E].
  apply E_sym; pose proof (tm_eq_subst1 _ _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Ht) Ef Ht) as H1.
  now rewrite ty_subst1_shift in H1.
Qed.

Lemma unglue_infer_inv phi Gamma a f g h P X a' T' f' g' B' :
  cof_prime phi -> ~ entails phi a -> whd phi P = TGlue a' T' (qeqv f' g') B' ->
  (forall Y, has_ty phi Gamma h Y -> ty_eq phi Gamma P Y) ->
  has_ty phi Gamma (unglue a (qeqv f g) h) X ->
  entails (a :: phi) a' /\ entails (a' :: phi) a /\
  has_ty (a :: phi) (T' :: Gamma) f (ty_ren S B') /\
  has_ty (a :: phi) (B' :: Gamma) g (ty_ren S T') /\
  tm_eq (a :: phi) (T' :: Gamma) f f' (ty_ren S B') /\
  tm_eq (a :: phi) (B' :: Gamma) g g' (ty_ren S T') /\ ty_eq phi Gamma B' X.
Proof.
  intros Hp Na EV HP H.
  destruct (unglue_qeqv_inv _ _ _ _ _ _ _ H) as (T & B & HW & Hh & EX).
  destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na (TE_sym _ _ _ _ (HP _ Hh)))
    as (a1 & T1 & e1 & B1 & EV' & G).
  rewrite EV in EV'; injection EV' as <- <- <- <-.
  destruct G as (Ha & Ha' & EB & ET & f0 & g0 & f1 & g1 & E0 & E1 & Ef & Eg).
  unfold qeqv in E0, E1; injection E0 as <- <-; injection E1 as <- <-.
  pose proof (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl _ a)) as EB'.
  destruct (wf_glue_inv _ _ _ _ _ _ _ HW) as (_ & _ & Hf & Hg).
  assert (Mv : forall T0 T1 B0 B1 k k', ty_eq (a :: phi) Gamma T0 T1 ->
    ty_eq (a :: phi) Gamma B0 B1 -> tm_eq (a :: phi) (T0 :: Gamma) k k' (ty_ren S B0) ->
    tm_eq (a :: phi) (T1 :: Gamma) k k' (ty_ren S B1)).
  { intros T0 T1' B0 B1' k k' E1 E2 Ek; apply (open_eq_move _ _ a a _ T0 _ B0);
      [apply E_hyp, in_eq | exact (proj2 (ty_eq_wf_ty _ _ _ _ E1)) | now apply TE_sym
      | now apply TE_sym | exact Ek]. }
  split; [exact Ha |]; split; [exact Ha' |].
  split; [exact (proj1 (tm_eq_has_ty _ _ _ _ _ (Mv _ _ _ _ _ _ ET EB' (E_refl _ _ _ _ Hf)))) |].
  split; [exact (proj1 (tm_eq_has_ty _ _ _ _ _ (Mv _ _ _ _ _ _ EB' ET (E_refl _ _ _ _ Hg)))) |].
  split; [exact (Mv _ _ _ _ _ _ ET EB' Ef) |]; split; [exact (Mv _ _ _ _ _ _ EB' ET Eg) |].
  exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EB) EX).
Qed.
