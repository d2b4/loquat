(** What C4's rule of [if] (GluingIf.v) reads at [bool]: a normal form at [bool]
    equals a constant it names and is otherwise neutral, where C3 reads the
    type's head and C4 the completeness model, a decoding [TEl a] having no head;
    a closed normal form is glued to itself; and a glued substitution extends
    under the binder of the motive, by the variable read as itself. Part (n4d7a)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingIf.v and GluingComBool.v
    (CartesianCircle), whose [nf_of_bool_ne], [glued_nf_closed],
    [glued_env_motive] and [nf_of_canon] it restates. Departures: a type of another
    head is refuted by the model ([ty_eq_former]), and a glued substitution under
    the binder stands at the identity stage's shift, which is the closure the
    evaluation of [if] reads.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingSemantic, CartesianUniverses.NbeCanon,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeDistinct,
    CartesianUniverses.NbeFundamentalEnv, CartesianUniverses.NfOfInv,
    CartesianUniverses.NfOfUnique, CartesianUniverses.Presupposition,
    CartesianUniverses.ContextLaws, CartesianInterval.Decision,
    CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingSemantic.
From Loquat.CartesianUniverses Require Import ContextLaws NbeCanon NbeCperStat NbeDistinct
  NbeFundamentalEnv NfOfInv NfOfUnique Presupposition.
Import ListNotations.

(** * Normal forms at [bool] *)

Lemma nf_of_canon Gamma u c : c = ttrue \/ c = tfalse ->
  nf_of Gamma TBool u c -> tm_eq [] Gamma u c TBool.
Proof.
  intros Hc H; pose proof (nf_of_typed _ _ _ _ H) as Hu.
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  apply (nf_of_unique _ _ _ _ c H).
  destruct Hc as [-> | ->]; [apply nf_true | apply nf_false]; apply E_refl; constructor; exact HG.
Qed.

(** A Glue type off its cofibration is neither [bool] nor the circle. *)
Lemma ty_eq_glue_base Gamma c T f B X : X = TBool \/ X = TS1 -> ~ entails [] c ->
  ~ ty_eq [] Gamma (TGlue c T f B) X.
Proof.
  intros HX Hc H; destruct (cteq_at_env _ _ _ H) as (l & R & D).
  assert (Hd : decide [] (csubst dvar c) = false).
  { rewrite csubst_id. destruct (decide [] c) eqn:E; [| reflexivity].
    exfalso; exact (Hc (decide_sound _ _ E)). }
  assert (Hh : chead X dvar) by (destruct HX as [-> | ->]; exact I).
  destruct (teq_glue_off_chead _ _ _ _ _ _ _ _ _ _ _ _ Hd Hh D) as (a1 & T1 & f1 & B1 & E & _).
  destruct HX as [-> | ->]; discriminate E.
Qed.

(** A normal form at [bool] other than a constant is neutral. *)
Lemma nf_of_bool_ne Gamma u e : nf_of Gamma TBool u e -> e <> ttrue -> e <> tfalse -> ne_of Gamma u e TBool.
Proof.
  intros H Ht Hf; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct e; cbn in Hr; try contradiction;
    try match goal with Hr : match ?T with _ => _ end |- _ => destruct T; cbn in Hr end;
    try (destruct Hr as [_ Hr]; exact (no_conv _ _ _ _ _ _ Hr E EA));
    repeat match goal with Hr : exists _, _ |- _ => destruct Hr as [? Hr] end;
    repeat match goal with Hr : _ /\ _ |- _ => destruct Hr as [? Hr] end; subst;
    try congruence;
    try (exfalso; discriminate (ty_eq_former _ _ _ _ _ EA eq_refl eq_refl)).
  all: try (exact (no_conv _ _ _ _ _ _ Hr E EA)).
  all: try match goal with He : nfglue_of _ _ _ _ _ _ _ _ _ |- _ =>
    inversion He; subst; exfalso; eapply (ty_eq_glue_base _ _ _ _ _ TBool (or_introl eq_refl)); eauto end.
Qed.

(** A closed normal form, glued at [bool]. *)
Lemma gl_nf_closed l rho delta Delta c : cereg rho -> wf_ctx [] Delta ->
  (forall s, tm_dsubst s c = c) -> (forall s, nf_of (dctx s Delta) TBool c c) ->
  gl l TBool rho delta Delta TBool c (fun _ _ => RNf c).
Proof.
  intros Gr HD Hc Hn s.
  eexists; eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |].
  cbn; rewrite Hc; split.
  - refine (conj (proj1 (cper_reg _ _ _ _ _ (cper_rnf c _ delta Gr))) (conj (nf_of_typed _ _ _ _ (Hn s)) _)).
    exact (tyof_bool_self _ _ _ (wf_ctx_dsubst s _ HD)).
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-; exact (Hn s).
Qed.

(** * Under the motive's binder *)

(** Under the binder of [if]'s motive. *)
Lemma genv_motive phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  genv phi (TBool :: Gamma) (TBool :: Delta) (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
    (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta).
Proof.
  intros Hg; pose proof Hg as (_ & HG & HD & Gr & _).
  assert (Wc : wf_ctx [] (TBool :: Delta)) by exact (C_cons _ _ _ HD (W_bool _ _ HD)).
  assert (Hxi : ren_ok S (dctx dvar Delta) (TBool :: Delta)) by (rewrite dctx_id; exact (ren_ok_shift _ _)).
  pose proof (genv_later dvar S _ _ _ _ _ _ _ Hg Hxi Wc) as Hg1.
  pose proof (cereg_ren S _ (cereg_shift dvar _ Gr)) as G1.
  assert (Hv : in_ctx (TBool :: Delta) 0 TBool) by exact (in_here _ _).
  apply (genv_cons _ _ _ _ _ _ _ _ _ 0 Hg1 (W_bool _ _ HG) (cper_rnf (var 0) _ _ G1)).
  - refine (gtie_ccof _ _ _ _ _ (proj1 (cper_reg _ _ _ _ _ (cper_rnf (var 0) _ delta G1))) _
      (gtie_var _ _ _ TBool _ (dcomp dvar delta) G1 Hv _)).
    + split; intros m; exists 1; intros s; [destruct m; cbn; reflexivity || exact I | cbn; reflexivity].
    + intros tau' xi D _ _; exists 0, bool_rel; apply teq_bool_any.
  - apply (gl_nf_closed _ _ _ _ _ G1 Wc (fun _ => eq_refl)); intros s; apply nf_ne, no_var.
    exact (T_var _ _ _ _ (wf_ctx_dsubst s _ Wc) (in_ctx_dsubst s _ _ _ Hv)).
Qed.

(** * Examples *)

(** [true] names itself. *)
Example nf_of_canon_true Gamma : wf_ctx [] Gamma -> tm_eq [] Gamma ttrue ttrue TBool.
Proof.
  intros HG; exact (nf_of_canon _ _ _ (or_introl eq_refl) (nf_true _ _ (Typing.E_refl _ _ _ _ (T_true _ _ HG)))).
Qed.
