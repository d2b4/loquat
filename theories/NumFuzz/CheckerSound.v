(** Soundness of NumFuzz's checker: a term has every type in the
    bounded type that synthesis gives it, at every vector meeting its
    bounds, and so a term that checks at a type and a vector has that
    type there.

    Source: Written here, following the algorithmic soundness of
    Kellison and Hsu (Numerical Fuzz: A Type System for Rounding Error
    Analysis, arXiv 2405.04612v2, Theorem 6.3, p. 27), for the checker
    of NumFuzz.Checker.

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, NumFuzz.Bounds,
    NumFuzz.ScaledBounds, NumFuzz.Annotated, NumFuzz.BoundedTypes,
    NumFuzz.BoundVectors, NumFuzz.Checker, Fuzz.Grade, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool Arith Lia.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Syntax Typing Bounds ScaledBounds
  Annotated BoundedTypes BoundVectors Checker.
Import ListNotations.

Section Soundness.

Context {R Ops : Type}.
Variable op_ty : Ops -> ty.
Variable eps : grade.

Local Notation atyped := (@atyped R Ops op_ty eps).
Local Notation synth := (@synth R Ops op_ty eps).
Local Notation check := (@check R Ops op_ty eps).

(** * Soundness *)

Lemma atyped_blift G g a A T :
  atyped G g a A -> bin T (blift A) -> atyped G g a T.
Proof.
  intros H. destruct A; cbn; intros E; try (subst; exact H).
  destruct T; try contradiction. destruct E as [E ->].
  eapply A_sub; eassumption.
Qed.

Theorem synth_sound a : forall G B u, synth G a = Some (B, u) ->
  forall T g, bin T B -> vsat (length G) g u -> atyped G g a T.
Proof.
  induction a as [x| | k | v IHv w IHw | v IHv w IHw | B1 v IHv | A1 v IHv
    | A1 e IHe | s v IHv | v IHv | v IHv | v IHv w IHw | v IHv | v IHv
    | A1 B1 v IHv e IHe | A1 B1 v IHv e IHe f IHf | A1 v IHv e IHe
    | A1 e IHe f IHf | A1 e IHe f IHf | o v IHv];
    intros G B u E T g HT Hg; cbn [Checker.synth] in E;
    repeat match goal with
    | E : None = Some _ |- _ => discriminate E
    | E : Some (_, _) = Some _ |- _ => injection E as <- <-
    | E : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:?
    | E : match ?c with _ => _ end = Some _ |- _ =>
        let H := fresh "E" in
        first [destruct c as [[? ?]|] eqn:H | destruct c eqn:H]
    | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
    | H : is_value _ = true |- _ => apply is_value_spec in H
    end.
  - (* avar *)
    eapply atyped_blift; [|exact HT]. econstructor; [eassumption|].
    specialize (Hg x). unfold bvar in Hg. rewrite Nat.eqb_refl in Hg.
    apply Hg, nth_error_Some. congruence.
  - cbn in HT. subst. constructor.
  - cbn in HT. subst. constructor.
  - (* awpair *)
    destruct T; try contradiction. destruct HT as [H1 H2].
    apply vsat_bmax in Hg as [Hg1 Hg2]. constructor; eauto.
  - (* atpair *)
    destruct T; try contradiction. destruct HT as [H1 H2].
    destruct (split_add _ _ _ _ Hg) as (g1 & g2 & Hg1 & Hg2 & Hle).
    eapply A_weak; [|exact Hle]. constructor; eauto.
  - destruct T; try contradiction. destruct HT as [H1 H2]. cbn in H2. subst.
    constructor; eauto.
  - destruct T; try contradiction. destruct HT as [H1 H2]. cbn in H1. subst.
    constructor; eauto.
  - (* alam *)
    destruct T; try contradiction. destruct HT as [H1 H2]. subst.
    constructor. eapply IHe; [eassumption | eassumption |].
    intros [|x] Hx; [exact s | apply Hg; cbn in Hx; lia].
  - (* abox *)
    destruct T; try contradiction. destruct HT as [H1 H2]. subst.
    destruct (split_mul _ _ _ _ Hg) as (g1 & Hg1 & Hle).
    eapply A_weak; [|exact Hle]. constructor; eauto.
  - (* arnd *)
    destruct T; try contradiction. destruct HT as [H1 H2]. cbn in H2. subst.
    eapply A_sub; [|exact H1]. constructor; eauto.
  - (* aret *)
    destruct T; try contradiction. destruct HT as [H1 H2].
    eapply A_sub; [|exact H1]. constructor; eauto.
  - (* aapp *)
    destruct (arr_of_sound _ _ _ _ E2 HT) as (T' & HT' & Hl).
    destruct (split_add _ _ _ _ Hg) as (g1 & g2 & Hg1 & Hg2 & Hle).
    eapply A_weak; [|exact Hle]. eapply atyped_blift; [|exact Hl].
    econstructor; eauto.
  - destruct (with_of_fst _ _ _ _ E1 HT) as (T1 & T2 & HT' & Hl).
    eapply atyped_blift; [|exact Hl]. econstructor; eauto.
  - destruct (with_of_snd _ _ _ _ E1 HT) as (T1 & T2 & HT' & Hl).
    eapply atyped_blift; [|exact Hl]. econstructor; eauto.
  - (* aletpair *)
    destruct (split_scaled _ _ _ _ _ (ge gzero) (ge gzero) inf Hg (sat_inf _))
      as (s & g1 & g2 & r & q & Hs & Hg1 & Hg2 & Hle & _).
    apply sat_bmax in Hs as [Hs0 Hs1].
    eapply A_weak; [|exact Hle]. econstructor; [eassumption | eauto |].
    eapply IHe; [eassumption | eassumption |].
    intros [|[|x]] Hx; [exact Hs0 | exact Hs1 | apply Hg2; cbn in Hx; lia].
  - (* acase *)
    destruct (bmeet_sound _ _ _ _ E3 HT) as [HT1 HT2].
    destruct (split_scaled _ _ _ _ _ (ge gzero) (ge gzero) inf Hg (sat_inf _))
      as (s & g1 & g2 & r & q & Hs & Hg1 & Hg2 & Hle & _).
    unfold bpos in Hs. apply sat_bmax in Hs as [Hs Hpos].
    apply sat_bmax in Hs as [Hs1 Hs2]. apply vsat_bmax in Hg2 as [Hd1 Hd2].
    eapply A_weak; [|exact Hle].
    econstructor; [eassumption | apply sat_gt0, Hpos | eauto | |].
    + eapply IHe; [eassumption | eassumption |].
      intros [|x] Hx; [exact Hs1 | apply Hd1; cbn in Hx; lia].
    + eapply IHf; [eassumption | eassumption |].
      intros [|x] Hx; [exact Hs2 | apply Hd2; cbn in Hx; lia].
  - (* aletbox *)
    destruct (split_scaled _ _ _ _ _ (ge gzero) (ge gzero) inf Hg (sat_inf _))
      as (t & g1 & g2 & r & q & Ht & Hg1 & Hg2 & Hle & _).
    apply (bdiv_some _ _ _ E3) in Ht.
    eapply A_weak; [|exact Hle]. econstructor; [eassumption | eauto |].
    eapply IHe; [eassumption | eassumption |].
    intros [|x] Hx; [exact Ht | apply Hg2; cbn in Hx; lia].
  - (* aletbind: one scale for the vector and the monad grade *)
    destruct T as [| | | | | | |m T]; try contradiction.
    destruct HT as [Hm HT].
    destruct (split_scaled _ _ _ _ _ _ _ _ Hg Hm)
      as (s & g1 & g2 & r & q & Hs & Hg1 & Hg2 & Hle & Hr & Hq & Hrq).
    destruct (mon_of_sound _ _ _ _ _ E2 Hr b7) as (r' & Hr' & Hrr).
    destruct (mon_of_sound _ _ _ _ _ E3 Hq HT) as (q' & Hq' & Hqq).
    eapply A_weak; [|exact Hle]. eapply A_sub; [|exact Hrq].
    eapply A_bind.
    + eapply A_sub; [|exact Hrr]. eauto.
    + eapply A_sub; [|exact Hqq]. eapply IHf; [eassumption | eassumption |].
      intros [|x] Hx; [exact Hs | apply Hg2; cbn in Hx; lia].
  - (* aletin *)
    destruct (split_scaled _ _ _ _ _ (ge gzero) (ge gzero) inf Hg (sat_inf _))
      as (s & g1 & g2 & r & q & Hs & Hg1 & Hg2 & Hle & _).
    unfold bpos in Hs. apply sat_bmax in Hs as [Hs Hpos].
    eapply A_weak; [|exact Hle].
    econstructor; [apply sat_gt0, Hpos | eauto |].
    eapply IHf; [eassumption | eassumption |].
    intros [|x] Hx; [exact Hs | apply Hg2; cbn in Hx; lia].
  - cbn in HT. subst. econstructor; eauto.
Qed.

Theorem check_sound G g a A : check G g a A = true -> atyped G g a A.
Proof.
  unfold Checker.check. destruct (synth G a) as [[B u]|] eqn:E; [|discriminate].
  destruct (bin_dec A B) as [HA|]; [|discriminate]. intros H.
  apply (synth_sound a G B u E A g HA). intros x Hx.
  rewrite forallb_forall in H. specialize (H x).
  destruct (sat_dec (g x) (u x)); [assumption|].
  discriminate H. apply in_seq. lia.
Qed.

(** * Examples *)

Example let_typed :
  atyped [TNum] (fun _ => gone) (aletin TNum (avar 0) aunit) TUnit.
Proof. apply check_sound. reflexivity. Qed.

End Soundness.
