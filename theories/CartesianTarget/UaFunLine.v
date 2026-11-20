(** Part (u4b1) of docs/plans/d4-d5-cons.md, in C5: at the dimension
    [i] of UaTyping.v's line of Glue types, now over [El X] with [El b]
    glued along [e] where [i = 0], the function
    [x ↦ glue [(i = 0) ↦ x, (i = 1) ↦ e x] (e x)] from [El b] into the
    line ([ua_fun], [ua_fun_typed]), the identity where [i = 0]
    ([ua_fun_end0]) and [e]'s function where [i = 1] ([ua_fun_end1]):
    the function of the line of equivalences from the identity to [e]
    that UaEquivLine.v completes with a proof that it is an equivalence.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, the term [glue [φ ↦ t] u] of Section 6.1
    (p. 13) in the Glue type of Example 8 (p. 14), at C5's split
    [(i = 0) ∨ (i = 1)].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing UaTyping Presupposition GlueTyping FiberTyping
  CofStability ComGlueLaws Renaming IdentityEquivTyping.
From Loquat Require CartesianInterval_Conj.Stability CartesianInterval_Conj.Entailment.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

Local Notation c0 := UaTyping.ua_c0.
Local Notation c1 := UaTyping.ua_c1.

(** * Two laws of equivalences *)

(** The identity equivalence's function. *)
Lemma id_equiv_fun_eq psi G A : wf_ty psi G A ->
  tm_eq psi G (equiv_fun (id_equiv A)) id_fun (TPi A (ty_ren S A)).
Proof.
  intros HA; pose proof (IdentityEquivTyping.equiv_wf _ _ _ _ HA HA) as HE; rewrite equiv_def in HE.
  destruct (wf_sigma_inv _ _ _ _ HE) as [HP HF].
  apply (Typing.E_fst_beta _ _ _ _ _ _ HP HF); [now apply id_fun_typed |].
  rewrite equiv_snd_id; now apply id_is_equiv_typed.
Qed.

(** [app (equiv_fun f) g] in both arguments. *)
Lemma tm_eq_equiv_app2 psi G T B f f' g g' :
  tm_eq psi G f f' (equiv T B) -> tm_eq psi G g g' T ->
  tm_eq psi G (app (equiv_fun f) g) (app (equiv_fun f') g') B.
Proof.
  intros Hf Hg.
  pose proof (Typing.E_app _ _ _ _ _ _ _ _ (Typing.E_fst _ _ _ _ _ _ Hf) Hg) as H.
  now rewrite ty_subst1_shift in H.
Qed.

(** * The glued element over [x : El b] *)

(** The type of [ua]'s line at its dimension [i], unfolded: [Glue] of
    [El b] along [e] where [i = 0] and of [El X] along the identity
    where [i = 1], over [El X]. *)
Definition ua_glue_ty (b X e : tm) : ty :=
  TGlue (cor c0 c1) (TEl (tsplit c0 b c1 X)) (tsplit c0 e c1 (id_equiv (TEl X))) (TEl X).

(** [glue [(i = 0) ↦ x, (i = 1) ↦ e x] (e x)]. *)
Definition ua_glue (e x : tm) : tm :=
  glue (cor c0 c1) (tsplit c0 x c1 (app (equiv_fun e) x)) (app (equiv_fun e) x).

Lemma ua_glue_ty_wf psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  wf_ty psi G (ua_glue_ty b X e).
Proof.
  intros Hb HX He; destruct (UaTyping.ua_parts_at _ _ _ _ _ _ Hb HX He) as (Ht & Hf).
  apply Typing.W_glue; [apply (Typing.W_El _ _ l), HX | apply (Typing.W_El _ _ l), Ht | exact Hf].
Qed.

(** The glued element's partial element, over [(i = 0) ∨ (i = 1)]. *)
Lemma ua_glue_split_typed psi G l b X e x :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G x (TEl b) ->
  has_ty (cor c0 c1 :: psi) G (tsplit c0 x c1 (app (equiv_fun e) x)) (TEl (tsplit c0 b c1 X)).
Proof.
  intros Hb HX He Hx; destruct (UaTyping.ua_parts_at _ _ _ _ _ _ Hb HX He) as (Ht & _).
  pose proof (GlueTyping.has_ty_equiv_app _ _ _ _ _ _ He Hx) as Hex.
  assert (Hx0 : has_ty (c0 :: cor c0 c1 :: psi) G x (TEl (tsplit c0 b c1 X))).
  { apply (Typing.T_conv _ _ _ (TEl b)); [eapply has_ty_incl; [exact Hx | inc_cof] |].
    apply TE_sym, (Typing.TE_El _ _ l), E_split_l; [eapply has_ty_incl; [exact Ht | inc_cof] | apply E_hyp; now left]. }
  assert (Hex1 : has_ty (c1 :: cor c0 c1 :: psi) G (app (equiv_fun e) x) (TEl (tsplit c0 b c1 X))).
  { apply (Typing.T_conv _ _ _ (TEl X)); [eapply has_ty_incl; [exact Hex | inc_cof] |].
    apply TE_sym, (Typing.TE_El _ _ l), E_split_r; [eapply has_ty_incl; [exact Ht | inc_cof] | apply E_hyp; now left]. }
  apply Typing.T_split; [apply E_hyp; now left | apply (Typing.W_El _ _ l), Ht | exact Hx0 | exact Hex1 |].
  apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try apply UaTyping.ua_bot.
  - eapply has_ty_incl; [exact Hx0 | inc_cof].
  - eapply has_ty_incl; [exact Hex1 | inc_cof].
Qed.

Lemma ua_glue_typed psi G l b X e x :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G x (TEl b) -> has_ty psi G (ua_glue e x) (ua_glue_ty b X e).
Proof.
  intros Hb HX He Hx; destruct (UaTyping.ua_parts_at _ _ _ _ _ _ Hb HX He) as (Ht & Hf).
  pose proof (GlueTyping.has_ty_equiv_app _ _ _ _ _ _ He Hx) as Hex.
  set (sb := tsplit c0 b c1 X) in *.
  assert (HEX : forall psi', List.incl psi psi' -> wf_ty psi' G (TEl X))
    by (intros psi' Hi; apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact HX | exact Hi]).
  assert (Esb0 : ty_eq (c0 :: cor c0 c1 :: psi) G (TEl sb) (TEl b)).
  { apply (Typing.TE_El _ _ l), E_split_l; [eapply has_ty_incl; [exact Ht | inc_cof] | apply E_hyp; now left]. }
  assert (Esb1 : ty_eq (c1 :: cor c0 c1 :: psi) G (TEl sb) (TEl X)).
  { apply (Typing.TE_El _ _ l), E_split_r; [eapply has_ty_incl; [exact Ht | inc_cof] | apply E_hyp; now left]. }
  pose proof (ua_glue_split_typed _ _ _ _ _ _ _ Hb HX He Hx) as Hs; fold sb in Hs.
  assert (Hf0 : has_ty (c0 :: cor c0 c1 :: psi) G (tsplit c0 e c1 (id_equiv (TEl X))) (equiv (TEl sb) (TEl X)))
    by (eapply has_ty_incl; [exact Hf | inc_cof]).
  assert (Hf1 : has_ty (c1 :: cor c0 c1 :: psi) G (tsplit c0 e c1 (id_equiv (TEl X))) (equiv (TEl sb) (TEl X)))
    by (eapply has_ty_incl; [exact Hf | inc_cof]).
  assert (Hs0 : has_ty (c0 :: cor c0 c1 :: psi) G (tsplit c0 x c1 (app (equiv_fun e) x)) (TEl sb))
    by (eapply has_ty_incl; [exact Hs | inc_cof]).
  assert (Hs1 : has_ty (c1 :: cor c0 c1 :: psi) G (tsplit c0 x c1 (app (equiv_fun e) x)) (TEl sb))
    by (eapply has_ty_incl; [exact Hs | inc_cof]).
  assert (Hex1' : has_ty (c1 :: cor c0 c1 :: psi) G (app (equiv_fun e) x) (TEl X))
    by (eapply has_ty_incl; [exact Hex | inc_cof]).
  apply Typing.T_glue; [exact (ua_glue_ty_wf _ _ _ _ _ _ Hb HX He) | exact Hex | exact Hs |].
  apply (CofStability.tm_eq_or _ _ c0 c1); [apply E_hyp; now left | apply HEX; inc_cof |
    exact (GlueTyping.has_ty_equiv_app _ _ _ _ _ _ Hf Hs) | eapply has_ty_incl; [exact Hex | inc_cof] | |].
  - apply tm_eq_equiv_app2 with (T := TEl b).
    + apply (Typing.E_conv _ _ _ _ _ _ (E_split_l _ _ _ _ _ _ _ Hf0 (E_hyp _ _ (List.in_eq _ _)))).
      apply equiv_eq; [apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Ht | inc_cof] | apply HEX; inc_cof | exact Esb0 |
        apply Typing.TE_refl, HEX; inc_cof].
    + apply (Typing.E_conv _ _ _ _ _ _ (E_split_l _ _ _ _ _ _ _ Hs0 (E_hyp _ _ (List.in_eq _ _))) Esb0).
  - apply (E_trans _ _ _ (app (equiv_fun (id_equiv (TEl X))) (app (equiv_fun e) x))).
    + apply tm_eq_equiv_app2 with (T := TEl X).
      * apply (Typing.E_conv _ _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ Hf1 (E_hyp _ _ (List.in_eq _ _)))).
        apply equiv_eq; [apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Ht | inc_cof] | apply HEX; inc_cof | exact Esb1 |
          apply Typing.TE_refl, HEX; inc_cof].
      * apply (Typing.E_conv _ _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ Hs1 (E_hyp _ _ (List.in_eq _ _))) Esb1).
    + assert (HX1 : wf_ty (c1 :: cor c0 c1 :: psi) G (TEl X)) by (apply HEX; inc_cof).
      pose proof (Typing.E_app _ _ _ _ _ _ _ _ (id_equiv_fun_eq _ _ _ HX1) (E_refl _ _ _ _ Hex1')) as H.
      rewrite ty_subst1_shift in H.
      apply (E_trans _ _ _ _ _ _ H), id_fun_beta; [apply HEX; inc_cof | eapply has_ty_incl; [exact Hex | inc_cof]].
Qed.

(** Where [i = 0], the line is [El b]; where [i = 1], it is [El X]. *)
Lemma ua_glue_ty_end0 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  ty_eq (c0 :: psi) G (ua_glue_ty b X e) (TEl b).
Proof.
  intros Hb HX He; destruct (UaTyping.ua_parts_at _ _ _ _ _ _ Hb HX He) as (Ht & _).
  pose proof (ua_glue_ty_wf _ _ _ _ _ _ Hb HX He) as Hw.
  assert (Ha : entails (c0 :: psi) (cor c0 c1))
    by (apply CartesianInterval_Conj.Entailment.E_or_l, E_hyp, List.in_eq).
  assert (Hle : CartesianInterval_Conj.Stability.cof_le (c0 :: psi) (cor c0 c1 :: psi))
    by (apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof | exact Ha]).
  apply (TE_trans _ _ _ (TEl (tsplit c0 b c1 X))).
  - apply Typing.TE_glue_face; [eapply wf_ty_incl; [exact Hw | inc_cof] | exact Ha].
  - apply (Typing.TE_El _ _ l), E_split_l; [exact (has_ty_cof_le _ _ _ _ Ht _ Hle) | apply E_hyp, List.in_eq].
Qed.

Lemma ua_glue_ty_end1 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  ty_eq (c1 :: psi) G (ua_glue_ty b X e) (TEl X).
Proof.
  intros Hb HX He; destruct (UaTyping.ua_parts_at _ _ _ _ _ _ Hb HX He) as (Ht & _).
  pose proof (ua_glue_ty_wf _ _ _ _ _ _ Hb HX He) as Hw.
  assert (Ha : entails (c1 :: psi) (cor c0 c1))
    by (apply CartesianInterval_Conj.Entailment.E_or_r, E_hyp, List.in_eq).
  assert (Hle : CartesianInterval_Conj.Stability.cof_le (c1 :: psi) (cor c0 c1 :: psi))
    by (apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof | exact Ha]).
  apply (TE_trans _ _ _ (TEl (tsplit c0 b c1 X))).
  - apply Typing.TE_glue_face; [eapply wf_ty_incl; [exact Hw | inc_cof] | exact Ha].
  - apply (Typing.TE_El _ _ l), E_split_r; [exact (has_ty_cof_le _ _ _ _ Ht _ Hle) | apply E_hyp, List.in_eq].
Qed.

(** Where [i = 0], the glued element is [x]; where [i = 1], it is [e x]. *)
Lemma ua_glue_end0 psi G l b X e x :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G x (TEl b) -> tm_eq (c0 :: psi) G (ua_glue e x) x (TEl b).
Proof.
  intros Hb HX He Hx; destruct (UaTyping.ua_parts_at _ _ _ _ _ _ Hb HX He) as (Ht & _).
  pose proof (ua_glue_typed _ _ _ _ _ _ _ Hb HX He Hx) as Hg.
  assert (Ha : entails (c0 :: psi) (cor c0 c1))
    by (apply CartesianInterval_Conj.Entailment.E_or_l, E_hyp, List.in_eq).
  assert (Hle : CartesianInterval_Conj.Stability.cof_le (c0 :: psi) (cor c0 c1 :: psi))
    by (apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof | exact Ha]).
  assert (Hg0 : has_ty (c0 :: psi) G (ua_glue e x) (ua_glue_ty b X e)) by (eapply has_ty_incl; [exact Hg | inc_cof]).
  assert (Esb : ty_eq (c0 :: psi) G (TEl (tsplit c0 b c1 X)) (TEl b)).
  { apply (Typing.TE_El _ _ l), E_split_l; [exact (has_ty_cof_le _ _ _ _ Ht _ Hle) | apply E_hyp, List.in_eq]. }
  pose proof (ua_glue_ty_end0 _ _ _ _ _ _ Hb HX He) as Ew.
  apply (E_trans _ _ _ (tsplit c0 x c1 (app (equiv_fun e) x))).
  - exact (Typing.E_conv _ _ _ _ _ _ (Typing.E_glue_face _ _ _ _ _ _ _ _ Hg0 Ha) Ew).
  - apply (fun H => Typing.E_conv _ _ _ _ _ _ H Esb), E_split_l; [| apply E_hyp, List.in_eq].
    exact (has_ty_cof_le _ _ _ _ (ua_glue_split_typed _ _ _ _ _ _ _ Hb HX He Hx) _ Hle).
Qed.

Lemma ua_glue_end1 psi G l b X e x :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G x (TEl b) -> tm_eq (c1 :: psi) G (ua_glue e x) (app (equiv_fun e) x) (TEl X).
Proof.
  intros Hb HX He Hx; destruct (UaTyping.ua_parts_at _ _ _ _ _ _ Hb HX He) as (Ht & _).
  pose proof (ua_glue_typed _ _ _ _ _ _ _ Hb HX He Hx) as Hg.
  assert (Ha : entails (c1 :: psi) (cor c0 c1))
    by (apply CartesianInterval_Conj.Entailment.E_or_r, E_hyp, List.in_eq).
  assert (Hle : CartesianInterval_Conj.Stability.cof_le (c1 :: psi) (cor c0 c1 :: psi))
    by (apply CartesianInterval_Conj.Stability.cof_le_cons_r; [apply cof_le_incl; inc_cof | exact Ha]).
  assert (Hg0 : has_ty (c1 :: psi) G (ua_glue e x) (ua_glue_ty b X e)) by (eapply has_ty_incl; [exact Hg | inc_cof]).
  assert (Esb : ty_eq (c1 :: psi) G (TEl (tsplit c0 b c1 X)) (TEl X)).
  { apply (Typing.TE_El _ _ l), E_split_r; [exact (has_ty_cof_le _ _ _ _ Ht _ Hle) | apply E_hyp, List.in_eq]. }
  pose proof (ua_glue_ty_end1 _ _ _ _ _ _ Hb HX He) as Ew.
  apply (E_trans _ _ _ (tsplit c0 x c1 (app (equiv_fun e) x))).
  - exact (Typing.E_conv _ _ _ _ _ _ (Typing.E_glue_face _ _ _ _ _ _ _ _ Hg0 Ha) Ew).
  - apply (fun H => Typing.E_conv _ _ _ _ _ _ H Esb), E_split_r; [| apply E_hyp, List.in_eq].
    exact (has_ty_cof_le _ _ _ _ (ua_glue_split_typed _ _ _ _ _ _ _ Hb HX He Hx) _ Hle).
Qed.

(** * The line of functions *)

(** At [ua]'s dimension, [x ↦ glue [(i = 0) ↦ x, (i = 1) ↦ e x] (e x)]. *)
Definition ua_fun (e : tm) : tm := lam (ua_glue (tm_ren S e) (var 0)).

Lemma ua_glue_ty_ren b X e :
  ty_ren S (ua_glue_ty b X e) = ua_glue_ty (tm_ren S b) (tm_ren S X) (tm_ren S e).
Proof.
  unfold ua_glue_ty; change (TEl (tm_ren S X)) with (ty_ren S (TEl X)).
  rewrite <- tm_ren_id_equiv; reflexivity.
Qed.

(** The parts, weakened past the function's argument [x : El b]. *)
Local Lemma ua_fun_parts psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi (TEl b :: G) (tm_ren S b) (TU l) /\ has_ty psi (TEl b :: G) (tm_ren S X) (TU l) /\
  has_ty psi (TEl b :: G) (tm_ren S e) (equiv (TEl (tm_ren S b)) (TEl (tm_ren S X))) /\
  has_ty psi (TEl b :: G) (var 0) (TEl (tm_ren S b)).
Proof.
  intros Hb HX He; pose proof (Typing.W_El _ _ _ _ Hb) as HB.
  assert (HC : wf_ctx psi (TEl b :: G)) by (apply Typing.C_cons; [exact (Presupposition.has_ty_wf_ctx _ _ _ _ Hb) | exact HB]).
  pose proof (Renaming.has_ty_weaken _ _ _ _ _ He HC) as He'; rewrite ComGlueLaws.ty_ren_equiv in He'.
  split; [exact (Renaming.has_ty_weaken _ _ _ _ _ Hb HC) |]; split; [exact (Renaming.has_ty_weaken _ _ _ _ _ HX HC) |].
  split; [exact He' |]; apply Typing.T_var; [exact HC | apply in_here].
Qed.

Theorem ua_fun_typed psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  has_ty psi G (ua_fun e) (TPi (TEl b) (ty_ren S (ua_glue_ty b X e))).
Proof.
  intros Hb HX He; destruct (ua_fun_parts _ _ _ _ _ _ Hb HX He) as (Hb' & HX' & He' & Hv).
  apply Typing.T_lam; [exact (Typing.W_El _ _ _ _ Hb) | rewrite ua_glue_ty_ren .. ].
  - exact (ua_glue_ty_wf _ _ _ _ _ _ Hb' HX' He').
  - exact (ua_glue_typed _ _ _ _ _ _ _ Hb' HX' He' Hv).
Qed.

(** Where [i = 0], the function is the identity. *)
Theorem ua_fun_end0 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  tm_eq (c0 :: psi) G (ua_fun e) id_fun (TPi (TEl b) (ty_ren S (TEl b))).
Proof.
  intros Hb HX He; destruct (ua_fun_parts _ _ _ _ _ _ Hb HX He) as (Hb' & HX' & He' & Hv).
  apply Typing.E_lam; [apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof] |].
  exact (ua_glue_end0 _ _ _ _ _ _ _ Hb' HX' He' Hv).
Qed.

(** Where [i = 1], it is [e]'s function. *)
Theorem ua_fun_end1 psi G l b X e :
  has_ty psi G b (TU l) -> has_ty psi G X (TU l) -> has_ty psi G e (equiv (TEl b) (TEl X)) ->
  tm_eq (c1 :: psi) G (ua_fun e) (equiv_fun e) (TPi (TEl b) (ty_ren S (TEl X))).
Proof.
  intros Hb HX He; destruct (ua_fun_parts _ _ _ _ _ _ Hb HX He) as (Hb' & HX' & He' & Hv).
  apply (E_trans _ _ _ (lam (app (equiv_fun (tm_ren S e)) (var 0)))).
  - apply Typing.E_lam; [apply (Typing.W_El _ _ l); eapply has_ty_incl; [exact Hb | inc_cof] |].
    exact (ua_glue_end1 _ _ _ _ _ _ _ Hb' HX' He' Hv).
  - apply E_sym, (Typing.E_lam_eta _ _ _ _ (equiv_fun e)).
    apply FiberTyping.has_ty_equiv_fun; eapply has_ty_incl; [exact He | inc_cof].
Qed.
