(** The map [ua] from an equivalence of two codes of C5's universe to
    a path between them in the universe: the line of Glue types over
    the faces [(i = 0) ∨ (i = 1)] that is [a] glued along [e] at [0] and
    [b] glued along the identity equivalence at [1], over the base [b],
    typed as a path from [a] to [b] ([ua_typed]). C5's Glue type takes
    one cofibration, so the two faces are one disjunction, and the line's
    code and equivalence are splits over it. Batch 1 of the experiment
    "Univalence in C5" (docs/experiments/univalence-c5.md). The last
    section types a line whose ends are given on the faces
    [(i = 0) ∨ (i = 1)] as a path ([plam_ends_typed],
    [plam_split_typed]), for the lines of the later Ua files.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, Example 8 (p. 14), the path
    [⟨i⟩ Glue [(i = 0) ↦ (A, f), (i = 1) ↦ (B, id_B)] B] of an
    equivalence [f : Equiv A B], at C5's codes ([cglue]) and its identity
    equivalence ([id_equiv]). Difference: the paper's system of two
    faces is here one face, their disjunction, with a split.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import IdentityEquivTyping Presupposition.
Import ListNotations.

(** * The term *)

(** The faces [i = 0] and [i = 1] of the line's dimension [i], index 0. *)
Definition ua_c0 : cof := ceq (dvar 0) d0.
Definition ua_c1 : cof := ceq (dvar 0) d1.

(** The line [i ↦ Glue [(i = 0) ↦ (a, e), (i = 1) ↦ (b, id)] b] as a
    code, its two faces one cofibration and its parts split over it. *)
Definition ua_line (a b e : tm) : tm :=
  cglue (cor ua_c0 ua_c1) (tsplit ua_c0 (tm_dshift a) ua_c1 (tm_dshift b))
    (tsplit ua_c0 (tm_dshift e) ua_c1 (id_equiv (TEl (tm_dshift b)))) (tm_dshift b).
Definition ua (a b e : tm) : tm := plam (ua_line a b e).

(** * Typing *)

(** Weakening by cofibrations, and the inconsistency of both faces. *)

Lemma ua_has_ty_le psi phi Gamma t A :
  has_ty phi Gamma t A -> CartesianInterval_Conj.Stability.cof_le psi phi -> has_ty psi Gamma t A.
Proof. intros H Hle; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H _ Hle). Qed.

Lemma ua_bot psi : entails (ua_c1 :: ua_c0 :: psi) cbot.
Proof.
  apply (CartesianInterval_Conj.Stability.entails_le [ua_c1; ua_c0]);
    [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
  apply CartesianInterval_Conj.Stability.cof_le_incl; intros x [<- | [<- | []]]; cbn; auto.
Qed.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; simpl in *; tauto.

(** The line's parts at any context, for codes [b] and [X] and an
    equivalence [e] from [El b] to [El X]: the system of codes [b] and
    [X], and the system of equivalences [e] and the identity, into
    [El X]. *)
Lemma ua_parts_at psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty (cor ua_c0 ua_c1 :: psi) G (tsplit ua_c0 b ua_c1 X) (TU l) /\
  has_ty (cor ua_c0 ua_c1 :: psi) G (tsplit ua_c0 e ua_c1 (id_equiv (TEl X)))
    (equiv (TEl (tsplit ua_c0 b ua_c1 X)) (TEl X)).
Proof.
  intros Hb HX He.
  pose proof (has_ty_wf_ctx _ _ _ _ Hb) as HG.
  assert (HU : wf_ty (cor ua_c0 ua_c1 :: psi) G (TU l)) by (apply W_U, wf_ctx_cof_weaken, HG).
  assert (Ht : has_ty (cor ua_c0 ua_c1 :: psi) G (tsplit ua_c0 b ua_c1 X) (TU l)).
  { apply T_split; [apply CartesianInterval_Conj.Entailment.E_hyp; now left | exact HU |
      eapply has_ty_incl; [exact Hb | inc_cof] | eapply has_ty_incl; [exact HX | inc_cof] |].
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply ua_bot.
    all: eapply has_ty_incl; [eassumption | inc_cof]. }
  split; [exact Ht |].
  assert (HEX : forall psi', List.incl psi psi' -> wf_ty psi' G (TEl X))
    by (intros psi' Hi; apply (W_El _ _ l); eapply has_ty_incl; [exact HX | exact Hi]).
  assert (He0 : has_ty (ua_c0 :: cor ua_c0 ua_c1 :: psi) G e (equiv (TEl (tsplit ua_c0 b ua_c1 X)) (TEl X))).
  { apply (T_conv _ _ _ (equiv (TEl b) (TEl X))); [eapply has_ty_incl; [exact He | inc_cof] |].
    apply equiv_eq; [apply (W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof] | apply HEX; inc_cof | |
      apply TE_refl, HEX; inc_cof].
    apply (TE_El _ _ l), E_sym, E_split_l; [eapply has_ty_incl; [exact Ht | inc_cof] |].
    apply CartesianInterval_Conj.Entailment.E_hyp; now left. }
  assert (Hi1 : has_ty (ua_c1 :: cor ua_c0 ua_c1 :: psi) G (id_equiv (TEl X))
    (equiv (TEl (tsplit ua_c0 b ua_c1 X)) (TEl X))).
  { apply (T_conv _ _ _ (equiv (TEl X) (TEl X))); [apply id_equiv_typed, HEX; inc_cof |].
    apply equiv_eq; [apply HEX; inc_cof | apply HEX; inc_cof | | apply TE_refl, HEX; inc_cof].
    apply (TE_El _ _ l), E_sym, E_split_r; [eapply has_ty_incl; [exact Ht | inc_cof] |].
    apply CartesianInterval_Conj.Entailment.E_hyp; now left. }
  apply T_split; [apply CartesianInterval_Conj.Entailment.E_hyp; now left | | exact He0 | exact Hi1 |].
  - apply IdentityEquivTyping.equiv_wf; [apply (W_El _ _ l), Ht | apply HEX; inc_cof].
  - apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply ua_bot.
    all: eapply has_ty_incl; [eassumption | inc_cof].
Qed.

(** The line's parts, typed under its dimension: the base [b], the
    system of codes [a] and [b], and the system of equivalences [e] and
    the identity, into the base. *)
Lemma ua_parts phi Gamma l a b e :
  has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
  has_ty phi Gamma e (equiv (TEl a) (TEl b)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift b) (TU l) /\
  has_ty (cor ua_c0 ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma) (tsplit ua_c0 (tm_dshift a) ua_c1 (tm_dshift b)) (TU l) /\
  has_ty (cor ua_c0 ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit ua_c0 (tm_dshift e) ua_c1 (id_equiv (TEl (tm_dshift b))))
    (equiv (TEl (tsplit ua_c0 (tm_dshift a) ua_c1 (tm_dshift b))) (TEl (tm_dshift b))).
Proof.
  intros Ha Hb He.
  pose proof (has_ty_dshift _ _ _ _ Ha) as Ha'; pose proof (has_ty_dshift _ _ _ _ Hb) as Hb'.
  pose proof (has_ty_dshift _ _ _ _ He) as He'.
  cbn [ty_dshift ty_dsubst] in Ha', Hb'.
  unfold ty_dshift in He'; rewrite ComGlueLaws.ty_dsubst_equiv in He'; cbn [ty_dsubst] in He'.
  split; [exact Hb' |]; exact (ua_parts_at _ _ _ _ _ _ Ha' Hb' He').
Qed.

(** The line is a code under its dimension. *)
Lemma ua_line_typed phi Gamma l a b e :
  has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
  has_ty phi Gamma e (equiv (TEl a) (TEl b)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (ua_line a b e) (TU l).
Proof.
  intros Ha Hb He; destruct (ua_parts _ _ _ _ _ _ Ha Hb He) as (Hb' & Ht & Hf).
  apply T_cglue; [exact Hb' | exact Ht | exact Hf].
Qed.

(** At a dimension [r] where [r = 0 ∨ r = 1] holds, the line is the
    system [r = 0 ↦ a, r = 1 ↦ b]. *)
(** A dimension weakened, then substituted. *)
Lemma ua_dsubst1_shift r t : tm_dsubst (dscons r dvar) (tm_dshift t) = t.
Proof. apply tm_dsubst1_shift. Qed.

Lemma ua_end phi Gamma l a b e r :
  has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
  has_ty phi Gamma e (equiv (TEl a) (TEl b)) ->
  entails phi (cor (ceq r d0) (ceq r d1)) ->
  has_ty phi Gamma (tsplit (ceq r d0) a (ceq r d1) b) (TU l) /\
  tm_eq phi Gamma (tm_dsubst1 r (ua_line a b e)) (tsplit (ceq r d0) a (ceq r d1) b) (TU l).
Proof.
  intros Ha Hb He Hr; destruct (ua_parts _ _ _ _ _ _ Ha Hb He) as (Hb' & Ht & Hf).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ht (dscons r dvar)) as Ht0.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hf (dscons r dvar)) as Hf0.
  cbn [map] in Ht0, Hf0; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in Ht0, Hf0.
  pose proof (has_ty_dsubst1 _ _ _ _ r Hb') as Hb0.
  rewrite ComGlueLaws.ty_dsubst_equiv in Hf0.
  unfold ua_line, tm_dsubst1, ty_dsubst1 in *; cbn [tm_dsubst ty_dsubst csubst ua_c0 ua_c1 dsubst dscons] in *.
  rewrite ?ua_dsubst1_shift in *.
  split; [exact (ua_has_ty_le _ _ _ _ _ Ht0 (CartesianInterval_Conj.Stability.cof_le_cut _ _ Hr)) |].
  exact (E_cglue_face _ _ _ _ _ _ _ Hb0 Ht0 Hf0 Hr).
Qed.

(** [ua a b e] is a path in the universe from [a] to [b]. *)
Theorem ua_typed phi Gamma l a b e :
  has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
  has_ty phi Gamma e (equiv (TEl a) (TEl b)) ->
  has_ty phi Gamma (ua a b e) (TPath (TU l) a b).
Proof.
  intros Ha Hb He; pose proof (ua_line_typed _ _ _ _ _ _ Ha Hb He) as H.
  assert (H0 : entails phi (cor (ceq d0 d0) (ceq d0 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le []); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros x []. }
  assert (H1 : entails phi (cor (ceq d1 d0) (ceq d1 d1))).
  { apply (CartesianInterval_Conj.Stability.entails_le []); [apply CartesianInterval_Conj.Decision.decide_sound; reflexivity |].
    apply CartesianInterval_Conj.Stability.cof_le_incl; intros x []. }
  apply T_plam; [apply W_U, (has_ty_wf_ctx _ _ _ _ H) | exact H | |].
  - destruct (ua_end _ _ _ _ _ _ d0 Ha Hb He H0) as [Hs Heq].
    apply (E_trans _ _ _ _ _ _ Heq), E_split_l; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl].
  - destruct (ua_end _ _ _ _ _ _ d1 Ha Hb He H1) as [Hs Heq].
    apply (E_trans _ _ _ _ _ _ Heq), E_split_r; [exact Hs | apply CartesianInterval_Conj.Entailment.E_refl].
Qed.


(** * Paths whose ends are the faces [(i = 0) ∨ (i = 1)]

    Used by the lines of UaUnglueEquiv.v, UaContrExt.v,
    UaEquivSigContr.v and UaContrProp.v, each built at a fresh dimension
    [i] from a partial element on the two faces. *)

(** A line [b] at a fresh dimension that is [x] where [i = 0] and [y]
    where [i = 1] is a path from [x] to [y]. *)
Lemma plam_ends_typed phi Gamma A x y b :
  wf_ty phi Gamma A ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) b (ty_dshift A) ->
  tm_eq (ua_c0 :: cshift_ctx phi) (dshift_ctx Gamma) b (tm_dshift x) (ty_dshift A) ->
  tm_eq (ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma) b (tm_dshift y) (ty_dshift A) ->
  has_ty phi Gamma (plam b) (TPath (ty_dshift A) x y).
Proof.
  intros HA Hb E0 E1.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E0 (dscons d0 dvar)) as F0.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E1 (dscons d1 dvar)) as F1.
  cbn [map] in F0, F1; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in F0, F1.
  apply T_plam; [exact (wf_ty_dshift _ _ _ HA) | exact Hb | |]; rewrite ty_dsubst1_shift.
  all: change (ty_dsubst (dscons ?r dvar) (ty_dshift A)) with (ty_dsubst1 r (ty_dshift A)) in F0, F1.
  all: rewrite ty_dsubst1_shift in F0, F1.
  all: unfold tm_dsubst1; rewrite ?ua_dsubst1_shift in *; cbn [csubst ua_c0 ua_c1 dsubst dscons] in F0, F1.
  - exact (KanSystems.tm_eq_cof_le _ _ _ _ _ _ F0
      (CartesianInterval_Conj.Stability.cof_le_cut _ _ (CartesianInterval_Conj.Entailment.E_refl _ _))).
  - exact (KanSystems.tm_eq_cof_le _ _ _ _ _ _ F1
      (CartesianInterval_Conj.Stability.cof_le_cut _ _ (CartesianInterval_Conj.Entailment.E_refl _ _))).
Qed.

(** The split [(i = 0) ↦ x, (i = 1) ↦ y] at a fresh dimension. *)
Lemma ua_split_typed phi Gamma A x y :
  wf_ty phi Gamma A -> has_ty phi Gamma x A -> has_ty phi Gamma y A ->
  has_ty (cor ua_c0 ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit ua_c0 (tm_dshift x) ua_c1 (tm_dshift y)) (ty_dshift A).
Proof.
  intros HA Hx Hy.
  pose proof (wf_ty_dshift _ _ _ HA) as HA'.
  pose proof (has_ty_dshift _ _ _ _ Hx) as Hx'; pose proof (has_ty_dshift _ _ _ _ Hy) as Hy'.
  assert (Hinc : forall c, incl (cshift_ctx phi) (c :: cor ua_c0 ua_c1 :: cshift_ctx phi))
    by (intros c ? ?; simpl; tauto).
  apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HA' | intros ? ?; simpl; tauto] |
    eapply has_ty_incl; [exact Hx' | apply Hinc] | eapply has_ty_incl; [exact Hy' | apply Hinc] |].
  apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply ua_bot.
  all: eapply has_ty_incl; [eassumption | intros ? ?; simpl; tauto].
Qed.

(** A line equal on [(i = 0) ∨ (i = 1)] to the split of [x] and [y] is a
    path from [x] to [y]. *)
Lemma plam_split_typed phi Gamma A x y b :
  wf_ty phi Gamma A ->
  has_ty (cor ua_c0 ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit ua_c0 (tm_dshift x) ua_c1 (tm_dshift y)) (ty_dshift A) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) b (ty_dshift A) ->
  tm_eq (cor ua_c0 ua_c1 :: cshift_ctx phi) (dshift_ctx Gamma) b
    (tsplit ua_c0 (tm_dshift x) ua_c1 (tm_dshift y)) (ty_dshift A) ->
  has_ty phi Gamma (plam b) (TPath (ty_dshift A) x y).
Proof.
  intros HA Hs Hb Eb; apply plam_ends_typed; [exact HA | exact Hb | |].
  - assert (Hle : cof_le (ua_c0 :: cshift_ctx phi) (cor ua_c0 ua_c1 :: cshift_ctx phi)).
    { apply CartesianInterval_Conj.Stability.cof_le_cons_r;
        [apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? ?; simpl; tauto |].
      apply CartesianInterval_Conj.Entailment.E_or_l, E_hyp; now left. }
    apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Eb Hle)), E_split_l;
      [exact (Loquat.CartesianTarget.RowTyping.R.has_ty_cof_le _ _ _ _ Hs _ Hle) | apply E_hyp; now left].
  - assert (Hle : cof_le (ua_c1 :: cshift_ctx phi) (cor ua_c0 ua_c1 :: cshift_ctx phi)).
    { apply CartesianInterval_Conj.Stability.cof_le_cons_r;
        [apply CartesianInterval_Conj.Stability.cof_le_incl; intros ? ?; simpl; tauto |].
      apply CartesianInterval_Conj.Entailment.E_or_r, E_hyp; now left. }
    apply (E_trans _ _ _ _ _ _ (KanSystems.tm_eq_cof_le _ _ _ _ _ _ Eb Hle)), E_split_r;
      [exact (Loquat.CartesianTarget.RowTyping.R.has_ty_cof_le _ _ _ _ Hs _ Hle) | apply E_hyp; now left].
Qed.
