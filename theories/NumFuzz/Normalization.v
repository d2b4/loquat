(** Normalization for NumFuzz: every closed well-typed term reduces to
    a result, and a closed computation to the return of a value, by the
    fundamental lemma of the logical relation of
    `NumFuzz/Reducibility.v`.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    termination theorem (Theorem 3.5, p. 10), by the fundamental lemma
    for open terms (Lemma 3.9 and its proof, p. 11). This is Tait's
    method (Intensional interpretations of functionals of finite type
    I, JSL 32, 1967), as in `Fuzz/Normalization.v`, with substitutions
    of values that need not be closed.

    System: NumFuzz. Layer: semantic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Sigma, NumFuzz.Typing,
    NumFuzz.Safety, NumFuzz.Reducibility, Fuzz.Grade, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Syntax Sigma Typing Safety Reducibility.
Import ListNotations.

Section Normalization.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).
Local Notation steps := (@steps R Ops op_fun rho).
Local Notation V := (V op_fun rho).
Local Notation E := (E op_fun rho).
Local Notation GV := (GV op_fun rho).

(** * The fundamental lemma *)

Theorem fundamental G g (e : tm) A : has_type G g e A ->
  forall sigma, GV G sigma ->
  E A (subst sigma e) /\ (value e -> V A (subst sigma e)).
Proof.
  induction 1; intros sigma Hs; cbn [subst].
  - (* T_var *)
    assert (HV : V A (sigma x)) by (apply (proj2 Hs); assumption).
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_unit *)
    assert (HV : V TUnit unit) by reflexivity.
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_const *)
    assert (HV : V TNum (const k)) by (cbn; eauto).
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_lam *)
    assert (HV : V (TArr A B) (lam A (subst (up sigma) e))).
    { exists (subst (up sigma) e). split; [reflexivity |].
      intros w Hw. rewrite subst1_scons.
      apply (IHhas_type _ (GV_cons _ _ _ _ _ _ Hs Hw)). }
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_app *)
    destruct (proj2 (IHhas_type1 _ Hs) H) as [e' [Ev Hb]].
    rewrite Ev. split; [| intros Hv; inversion Hv].
    eapply E_back; [apply S_beta |].
    apply Hb, (proj2 (IHhas_type2 _ Hs) H0).
  - (* T_wpair *)
    assert (HV : V (TWith A B) (wpair (subst sigma v) (subst sigma w))).
    { exists (subst sigma v), (subst sigma w). split; [reflexivity |].
      split; [apply (proj2 (IHhas_type1 _ Hs) H) |].
      apply (proj2 (IHhas_type2 _ Hs) H0). }
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_fst *)
    destruct (proj2 (IHhas_type _ Hs) H) as [a [b [Ev [Ha _]]]].
    rewrite Ev. split; [| intros Hv; inversion Hv].
    eapply E_back; [apply S_fst | apply V_E, Ha].
  - (* T_snd *)
    destruct (proj2 (IHhas_type _ Hs) H) as [a [b [Ev [_ Hb]]]].
    rewrite Ev. split; [| intros Hv; inversion Hv].
    eapply E_back; [apply S_snd | apply V_E, Hb].
  - (* T_tpair *)
    assert (HV : V (TTensor A B) (tpair (subst sigma v) (subst sigma w))).
    { exists (subst sigma v), (subst sigma w). split; [reflexivity |].
      split; [apply (proj2 (IHhas_type1 _ Hs) H) |].
      apply (proj2 (IHhas_type2 _ Hs) H0). }
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_letpair *)
    destruct (proj2 (IHhas_type1 _ Hs) H) as [a [b [Ev [Ha Hb]]]].
    rewrite Ev. split; [| intros Hv; inversion Hv].
    eapply E_back; [apply S_letpair |]. rewrite subst2_scons.
    apply (IHhas_type2 _ (GV_cons _ _ _ _ _ _ (GV_cons _ _ _ _ _ _ Hs Ha) Hb)).
  - (* T_inl *)
    assert (HV : V (TSum A B) (inl (subst sigma v))).
    { left. exists (subst sigma v).
      split; [reflexivity | apply (proj2 (IHhas_type _ Hs) H)]. }
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_inr *)
    assert (HV : V (TSum A B) (inr (subst sigma v))).
    { right. exists (subst sigma v).
      split; [reflexivity | apply (proj2 (IHhas_type _ Hs) H)]. }
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_case *)
    destruct (proj2 (IHhas_type1 _ Hs) H) as [[a [Ev Ha]] | [b [Ev Hb]]];
      rewrite Ev; split; try (intros Hv; inversion Hv).
    + eapply E_back; [apply S_case_inl |]. rewrite subst1_scons.
      apply (IHhas_type2 _ (GV_cons _ _ _ _ _ _ Hs Ha)).
    + eapply E_back; [apply S_case_inr |]. rewrite subst1_scons.
      apply (IHhas_type3 _ (GV_cons _ _ _ _ _ _ Hs Hb)).
  - (* T_box *)
    assert (HV : V (TBang s A) (box s (subst sigma v))).
    { exists (subst sigma v).
      split; [reflexivity | apply (proj2 (IHhas_type _ Hs) H)]. }
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_letbox *)
    destruct (proj2 (IHhas_type1 _ Hs) H) as [a [Ev Ha]].
    rewrite Ev. split; [| intros Hv; inversion Hv].
    eapply E_back; [apply S_letbox |]. rewrite subst1_scons.
    apply (IHhas_type2 _ (GV_cons _ _ _ _ _ _ Hs Ha)).
  - (* T_let *)
    destruct (proj1 (IHhas_type1 _ Hs)) as [r [Hr [Hres HA]]].
    split; [| intros Hv; inversion Hv].
    eapply E_back_steps; [apply steps_let, Hr |].
    eapply E_back; [apply S_let_result, Hres |]. rewrite subst1_scons.
    apply (IHhas_type2 _ (GV_cons _ _ _ _ _ _ Hs HA)).
  - (* T_sub *)
    exact (IHhas_type _ Hs).
  - (* T_ret *)
    assert (HV : V (TMon gzero A) (ret (subst sigma v))).
    { pose proof (proj2 (IHhas_type _ Hs) H) as HA.
      split; [constructor; eapply V_value; eassumption |].
      exists (subst sigma v). split; [constructor | exact HA]. }
    split; [apply V_E, HV | intros _; exact HV].
  - (* T_rnd *)
    destruct (proj2 (IHhas_type _ Hs) H) as [k Ev]. rewrite Ev.
    assert (Hst : steps (rnd (const k)) (ret (const (rho k)))).
    { econstructor; [apply S_rnd | constructor]. }
    assert (HV : V (TMon eps TNum) (rnd (const k))).
    { split; [repeat constructor |].
      exists (const (rho k)). split; [exact Hst | cbn; eauto]. }
    split; [| intros _; exact HV].
    eapply E_back_steps; [exact Hst |]. apply V_E.
    split; [repeat constructor |].
    exists (const (rho k)). split; [constructor | cbn; eauto].
  - (* T_bind *)
    destruct (E_mon _ _ _ _ _ (proj1 (IHhas_type1 _ Hs))) as [w [Hw HA]].
    assert (HE : E (TMon (gadd (gmul s r) q) B)
                   (letbind (subst sigma e) (subst (up sigma) f))).
    { eapply E_back_steps; [apply steps_bind, Hw |].
      eapply E_back; [apply S_bind_ret |]. rewrite subst1_scons.
      apply (IHhas_type2 _ (GV_cons _ _ _ _ _ _ Hs HA)). }
    split; [exact HE | intros Hv].
    split; [| apply E_mon in HE; exact HE].
    change (value (subst sigma (letbind e f))).
    apply value_subst; [apply (proj1 Hs) | exact Hv].
  - (* T_op *)
    split; [| intros Hv; inversion Hv].
    eapply E_back; [apply S_op |]. apply V_E. cbn. eauto.
  - (* T_weak *)
    exact (IHhas_type _ Hs).
Qed.

(** * Normalization *)

Lemma GV_id : GV [] var.
Proof. split; [constructor | intros [|x] A Hx; discriminate]. Qed.

Theorem normalization g (e : tm) A : has_type [] g e A ->
  exists v, steps e v /\ result v.
Proof.
  intros H.
  destruct (proj1 (fundamental _ _ _ _ H var GV_id)) as [v [Hs [Hr _]]].
  rewrite subst_id_ext in Hs by reflexivity. eauto.
Qed.

(** A closed computation reduces to the return of a value. *)
Corollary normalization_mon g (e : tm) r A : has_type [] g e (TMon r A) ->
  exists w, steps e (ret w) /\ value w.
Proof.
  intros H.
  destruct (E_mon _ _ _ _ _ (proj1 (fundamental _ _ _ _ H var GV_id)))
    as [w [Hs HA]].
  rewrite subst_id_ext in Hs by reflexivity. eauto using V_value.
Qed.

End Normalization.
