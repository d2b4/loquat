(** Inversion of NumFuzz's typing: what a derivation of each value
    former gives, through any use of the rules that loosen error bounds
    and raise sensitivities; the canonical forms of closed values; and
    the results of monadic type, which are returns.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    typing rules of Fig. 2, p. 8, whose subsumption is assumed away at
    the start of each case of the proof of preservation (Lemma 4.15,
    p. 20, by Lemma 4.13).

    System: NumFuzz. Layer: syntactic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, Fuzz.Grade,
    Fuzz.Sensitivity, LibGrades.Grades, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require Sensitivity.
From Loquat.NumFuzz Require Import Syntax Typing.
Import ListNotations.

(** * Order on vectors *)

Lemma vle_vadd (g g' d d' : vec) :
  vle g g' -> vle d d' -> vle (vadd g d) (vadd g' d').
Proof. intros H1 H2 y. apply add_mono; [apply H1 | apply H2]. Qed.

Lemma vle_vscale s (g g' : vec) : vle g g' -> vle (vscale s g) (vscale s g').
Proof. intros H y. apply mul_mono; [apply le_refl | apply H]. Qed.

Lemma vle_vcons r (g g' : vec) : vle g g' -> vle (vcons r g) (vcons r g').
Proof. intros H [|y]; [apply le_refl | apply H]. Qed.

(** The results are values. *)
Lemma result_value {R Ops} (v : tm R Ops) : result v -> value v.
Proof. destruct 1; constructor; assumption. Qed.

Section Inversion.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).

(** * Generation *)

Lemma lam_inv G g A (e : tm) T : has_type G g (lam A e) T ->
  exists B, T = TArr A B /\ has_type (A :: G) (vcons gone g) e B.
Proof.
  intros H. remember (lam A e) as t eqn:Et.
  induction H; try discriminate Et.
  - injection Et as -> ->. eauto.
  - destruct (IHhas_type Et) as [? [? _]]. discriminate.
  - destruct (IHhas_type Et) as [B [-> HB]].
    exists B. split; [reflexivity |].
    eapply T_weak; [exact HB | now apply vle_vcons].
Qed.

Lemma wpair_inv G g (v w : tm) T : has_type G g (wpair v w) T ->
  exists A B, T = TWith A B /\ has_type G g v A /\ has_type G g w B.
Proof.
  intros H. remember (wpair v w) as t eqn:Et.
  induction H; try discriminate Et.
  - injection Et as -> ->. eauto.
  - destruct (IHhas_type Et) as [? [? [? _]]]. discriminate.
  - destruct (IHhas_type Et) as [A' [B [-> [HA HB]]]].
    exists A', B. split; [reflexivity |].
    split; eapply T_weak; eassumption.
Qed.

Lemma tpair_inv G g (v w : tm) T : has_type G g (tpair v w) T ->
  exists A B g1 g2, T = TTensor A B /\ vle (vadd g1 g2) g /\
    has_type G g1 v A /\ has_type G g2 w B.
Proof.
  intros H. remember (tpair v w) as t eqn:Et.
  induction H; try discriminate Et.
  - injection Et as -> ->. exists A, B, g, d. auto using Grades.vle_refl.
  - destruct (IHhas_type Et) as [? [? [? [? [? _]]]]]. discriminate.
  - destruct (IHhas_type Et) as [A' [B [g1 [g2 [-> [Hle Hv]]]]]].
    exists A', B, g1, g2. split; [reflexivity |].
    split; [eapply Grades.vle_trans; eassumption | exact Hv].
Qed.

Lemma inl_inv G g (v : tm) T : has_type G g (inl v) T ->
  exists A B, T = TSum A B /\ has_type G g v A.
Proof.
  intros H. remember (inl v) as t eqn:Et.
  induction H; try discriminate Et.
  - injection Et as ->. eauto.
  - destruct (IHhas_type Et) as [? [? [? _]]]. discriminate.
  - destruct (IHhas_type Et) as [A' [B [-> HA]]].
    exists A', B. split; [reflexivity | eapply T_weak; eassumption].
Qed.

Lemma inr_inv G g (v : tm) T : has_type G g (inr v) T ->
  exists A B, T = TSum A B /\ has_type G g v B.
Proof.
  intros H. remember (inr v) as t eqn:Et.
  induction H; try discriminate Et.
  - injection Et as ->. eauto.
  - destruct (IHhas_type Et) as [? [? [? _]]]. discriminate.
  - destruct (IHhas_type Et) as [A' [B [-> HB]]].
    exists A', B. split; [reflexivity | eapply T_weak; eassumption].
Qed.

Lemma box_inv G g s (v : tm) T : has_type G g (box s v) T ->
  exists A g0, T = TBang s A /\ vle (vscale s g0) g /\ has_type G g0 v A.
Proof.
  intros H. remember (box s v) as t eqn:Et.
  induction H; try discriminate Et.
  - injection Et as -> ->. exists A, g. auto using Grades.vle_refl.
  - destruct (IHhas_type Et) as [? [? [? _]]]. discriminate.
  - destruct (IHhas_type Et) as [A' [g0 [-> [Hle Hv]]]].
    exists A', g0. split; [reflexivity |].
    split; [eapply Grades.vle_trans; eassumption | exact Hv].
Qed.

Lemma ret_inv G g (v : tm) T : has_type G g (ret v) T ->
  exists r A, T = TMon r A /\ value v /\ has_type G g v A.
Proof.
  intros H. remember (ret v) as t eqn:Et.
  induction H; try discriminate Et.
  - destruct (IHhas_type Et) as [r' [A' [E HA]]].
    injection E as -> ->. eauto.
  - injection Et as ->. eauto.
  - destruct (IHhas_type Et) as [r [A' [-> [Hv HA]]]].
    exists r, A'. split; [reflexivity |].
    split; [exact Hv | eapply T_weak; eassumption].
Qed.

Lemma rnd_inv G g (v : tm) T : has_type G g (rnd v) T ->
  exists r, T = TMon r TNum.
Proof.
  intros H. remember (rnd v) as t eqn:Et.
  induction H; try discriminate Et; eauto.
  destruct (IHhas_type Et) as [r' E]. injection E as -> ->. eauto.
Qed.

(** * Canonical forms *)

(** The closed values of each type. A closed value of monadic type may
    be a computation that has not run, so nothing is said of it. *)
Definition canon (T : ty) (v : tm) : Prop :=
  match T with
  | TUnit => v = unit
  | TNum => exists k, v = const k
  | TWith _ _ => exists a b, v = wpair a b
  | TTensor _ _ => exists a b, v = tpair a b
  | TSum _ _ => (exists a, v = inl a) \/ (exists a, v = inr a)
  | TArr A _ => exists e, v = lam A e
  | TBang s _ => exists a, v = box s a
  | TMon _ _ => True
  end.

Lemma canonical g (v : tm) T : has_type [] g v T -> value v -> canon T v.
Proof.
  intros H. remember (@nil ty) as G eqn:EG.
  induction H; intros Hv; subst G; cbn;
    try (inversion Hv; fail); eauto.
  destruct x; discriminate.
Qed.

(** A result of monadic type, in any context, is a return. *)
Lemma result_mon G g (v : tm) r A :
  has_type G g v (TMon r A) -> result v -> exists w, v = ret w.
Proof.
  intros H. remember (TMon r A) as T eqn:ET. revert r A ET.
  induction H; intros r0 A0 ET Hr; try discriminate ET;
    try (inversion Hr; fail); eauto.
Qed.

End Inversion.
