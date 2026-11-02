(** The rule of [if] in the semantic judgments of C2-Plain's gluing
    relation (GluingSemantic.v), at every motive, Glue types included.
    The scrutinee's value read at the identity stage is out of fuel or
    a normal form the scrutinee is related to (Gluing.v); at [true] or
    [false] the [if] is glued to the branch's value, by its computation
    rule, and at any other normal form, which is then neutral, to the
    reflection of the [if] of its readbacks, which the [if] is related
    to by the reification of the motive (GluingReifyTy.v), Glue parts
    included, and of the branches (GluingReflection.v). Part (q5) of the
    experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingIf.v (CartesianGlue)
    for the fragment, after Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.4 (Definition 7.5, the semantic judgments, p. 36).
    Departures from C2: the motive need not be free of Glue types,
    since (a′)'s readback keeps a Glue type's parts; and a normal form
    at [bool] is inverted by induction on [nf_of], with the injectivity
    of Injectivity.v ruling out a [glue], instead of by C2's NfOfInv.v.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingSemantic,
    CartesianGlue_Plain.GluingReflection,
    CartesianGlue_Plain.GluingReifyTy, CartesianGlue_Plain.EvalStage,
    CartesianGlue_Plain.Functionality, CartesianGlue_Plain.Stability,
    CartesianGlue_Plain.NbeNeIf,
    CartesianGlue.ContextLaws, CartesianGlue.SyntaxLaws,
    CartesianGlue.SubstLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export GluingSemantic GluingReflection GluingReifyTy.
From Loquat.CartesianGlue_Plain Require Import EvalStage Functionality Stability NbeNeIf.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * Normal forms at [bool] *)

(** The head of a neutral normal form. *)
Definition ne_head (e : tm) : Prop :=
  match e with var _ | tif _ _ _ _ | unglue _ _ _ => True | _ => False end.

Lemma ne_of_head Gamma u e A : ne_of Gamma u e A -> ne_head e.
Proof. induction 1; cbn; easy. Qed.

(** A normal form that is a constant equals the term. *)
Lemma nf_of_const Gamma A u c :
  nf_of Gamma A u c -> c = ttrue \/ c = tfalse -> tm_eq [] Gamma u c A.
Proof.
  induction 1 as [Gamma u e He | | | | Gamma A A' u u' t _ IH Eu EA]; intros Hc.
  - destruct Hc as [-> | ->]; destruct (ne_of_head _ _ _ _ He).
  - assumption.
  - assumption.
  - destruct Hc; discriminate.
  - exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Eu) (IH Hc)) EA).
Qed.

(** A [glue] is a normal form only at a type that equals a Glue type
    whose cofibration does not hold. *)
Lemma nf_of_glue Gamma A u c :
  nf_of Gamma A u c -> forall a s b, c = glue a s b ->
  exists c0 T e B, ty_eq [] Gamma (TGlue c0 T e B) A /\ ~ entails [] c0.
Proof.
  induction 1 as [Gamma u e He | | | Gamma c0 T f g B u es s b Hu Hc0 | Gamma A A' u u' t _ IH Eu EA];
    intros a' s' b' Ec; try discriminate.
  - subst e; destruct (ne_of_head _ _ _ _ He).
  - exists c0, T, (qeqv f g), B; split; [| exact Hc0].
    exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hu)).
  - destruct (IH _ _ _ Ec) as (c0 & T & e & B & E & Hc0).
    exists c0, T, e, B; exact (conj (TE_trans _ _ _ _ _ E EA) Hc0).
Qed.

(** A normal form other than a constant or a [glue] is neutral. *)
Lemma nf_of_ne Gamma A u c :
  nf_of Gamma A u c -> c <> ttrue -> c <> tfalse -> (forall a s b, c <> glue a s b) ->
  ne_of Gamma u c A.
Proof.
  induction 1 as [| | | Gamma c0 T f g B u es s b | Gamma A A' u u' t _ IH Eu EA];
    intros Ht Hf Hg.
  - assumption.
  - contradiction.
  - contradiction.
  - exfalso; exact (Hg _ _ _ eq_refl).
  - exact (no_conv _ _ _ _ _ _ (IH Ht Hf Hg) Eu EA).
Qed.

(** A normal form at [bool] other than a constant is neutral. *)
Lemma nf_of_bool_ne Gamma u c :
  nf_of Gamma TBool u c -> c <> ttrue -> c <> tfalse -> ne_of Gamma u c TBool.
Proof.
  intros H Ht Hf; apply (nf_of_ne _ _ _ _ H Ht Hf); intros a s b ->.
  destruct (nf_of_glue _ _ _ _ H _ _ _ eq_refl) as (c0 & T & e & B & E & Hc0).
  pose proof (ty_eq_head _ _ _ E) as Hh; unfold head_eq in Hh; cbn [whd] in Hh.
  destruct (Decision.entails_dec [] c0); [contradiction | exact Hh].
Qed.

(** * Glued constants and the motive's variable *)

(** A normal form fixed by substitutions of dimensions, related to
    itself at every stage, is glued to itself at [bool]. *)
Lemma glued_nf_closed Delta c :
  (forall sigma, tm_dsubst sigma c = c) ->
  (forall sigma, nf_of (dctx sigma Delta) TBool c c) ->
  glued Delta TBool c (fun _ => RNf c).
Proof.
  intros Hc Hn sigma; rewrite Hc; split; [exact (nf_of_typed _ _ _ _ (Hn sigma)) |].
  split; [exact I |]; intros t E; injection E as <-; exact (Hn sigma).
Qed.

Lemma glued_const Delta c : wf_ctx [] Delta -> c = ttrue \/ c = tfalse ->
  glued Delta TBool c (fun _ => RNf c).
Proof.
  intros HD Hc; apply glued_nf_closed; [destruct Hc as [-> | ->]; reflexivity |].
  intros sigma; pose proof (wf_ctx_dsubst0 sigma _ HD) as HD'.
  destruct Hc as [-> | ->]; [apply nf_true | apply nf_false]; apply E_refl;
    [apply T_true | apply T_false]; exact HD'.
Qed.

(** Under the binder of [if]'s motive, whose variable evaluates to the
    normal form [var 0], with every value renamed past it. *)
Lemma glued_env_motive phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta ->
  glued_env phi (TBool :: Gamma) (TBool :: Delta) (up tau) (econs vvar0 (renv S rho)) delta.
Proof.
  intros Hg; pose proof (wf_ctx_cons_bool _ _ (proj1 (proj2 Hg))) as HD'.
  pose proof (glued_env_ren S (TBool :: Delta) _ _ _ _ _ _ Hg (ren_ok_shift _ _) HD') as Hg'.
  refine (glued_env_cons _ _ _ _ _ _ TBool (var 0) vvar0 Hg' (vrel_nf _) _).
  apply (glued_nf_closed _ _ (fun _ => eq_refl)); intros sigma; apply nf_ne, no_var.
  exact (has_ty_dsubst sigma _ _ _ _ (T_var _ _ _ _ HD' (in_here _ _))).
Qed.

(** * The rule of [if] *)

Lemma vrel_shift_id v : vrel v v -> vrel (vshift dvar v) v.
Proof. intros H s s' Hs; apply H, Hs. Qed.

Lemma glued_T_if phi Gamma C u v1 v2 :
  wf_ty phi (TBool :: Gamma) C -> has_ty phi Gamma u TBool ->
  has_ty phi Gamma v1 (ty_subst1 ttrue C) -> has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_wf_ty phi (TBool :: Gamma) C -> glued_has_ty phi Gamma u TBool ->
  glued_has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
  glued_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  glued_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  intros HC Hu Hv1 Hv2 GC Gu G1 G2.
  pose proof (T_if _ _ _ _ _ _ HC Hu Hv1 Hv2) as Hif0.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hif0) |].
  pose proof Hg as (_ & HD & Hr & _).
  destruct (eval_vrel n) as (Hev & _ & Hvif & _).
  pose proof (Hev u rho rho delta delta Hr (seq_refl _)) as Hbr.
  pose proof (Hev v1 rho rho delta delta Hr (seq_refl _)) as Hw1r.
  pose proof (Hev v2 rho rho delta delta Hr (seq_refl _)) as Hw2r.
  (* The value at the identity stage. *)
  eapply rglued_req.
  { apply rrel_req; cbn [eval].
    exact (Hvif C _ rho _ delta _ _ _ _ _ _ (erel_venv_id _ Hr) (fun i => dsubst_id _)
      (vrel_shift_id _ Hbr) (vrel_shift_id _ Hw1r) (vrel_shift_id _ Hw2r)). }
  (* The judgments at the glued substitution. *)
  pose proof (glued_env_motive _ _ _ _ _ _ Hg) as HgM.
  pose proof (glued_env_wf_ty _ _ _ _ _ _ HgM _ HC) as HC'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hu) as Hu'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hv1) as Hv1'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hv2) as Hv2'.
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hif0) as Hif.
  pose proof (G1 _ _ _ _ Hg n) as G1'; pose proof (G2 _ _ _ _ Hg n) as G2'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv1', Hv2', Hif, G1', G2' |- *.
  cbn [tm_dsubst tm_subst] in Hv1', Hv2', Hif, G1', G2' |- *.
  set (C0 := ty_subst (up tau) (ty_dsubst delta C)) in *.
  (* The motive's closures. *)
  pose proof (Gu _ _ _ _ Hg n) as Gub.
  pose proof (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TBool _ _ Hg Hbr Gub)) as GT.
  pose proof (GC _ _ _ _ HgM) as GM.
  pose proof (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TBool _ _ Hg (vrel_nf ttrue)
    (glued_const _ _ HD (or_introl eq_refl)))) as GT1.
  pose proof (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TBool _ _ Hg (vrel_nf tfalse)
    (glued_const _ _ HD (or_intror eq_refl)))) as GT2.
  rewrite <- ty_subst1_up in GT, GT1, GT2.
  (* A branch, where the scrutinee equals a constant [c]. *)
  assert (Hbranch : forall c v w,
    tm_eq [] Delta (tm_subst tau (tm_dsubst delta u)) c TBool ->
    rglued Delta (ty_subst1 c C0) v w ->
    tm_eq [] Delta
      (tif C0 c (tm_subst tau (tm_dsubst delta v1)) (tm_subst tau (tm_dsubst delta v2)))
      v (ty_subst1 c C0) ->
    rglued Delta (ty_subst1 (tm_subst tau (tm_dsubst delta u)) C0)
      (tif C0 (tm_subst tau (tm_dsubst delta u))
         (tm_subst tau (tm_dsubst delta v1)) (tm_subst tau (tm_dsubst delta v2))) w).
  { intros c v w Huc Hv Hred.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HC' (proj2 (tm_eq_has_ty _ _ _ _ _ Huc))
      (E_sym _ _ _ _ _ Huc)) as Hty.
    refine (rglued_tm_eq _ _ _ _ _ _ (rglued_conv _ _ _ _ _ Hty Hv)).
    apply E_sym; eapply E_trans;
      [apply E_if; [exact (TE_refl _ _ _ HC') | exact Huc | exact (E_refl _ _ _ _ Hv1')
         | exact (E_refl _ _ _ _ Hv2')] |].
    exact (E_conv _ _ _ _ _ _ Hred Hty). }
  destruct n as [| m]; [exact (rglued_bot _ _ _ Hif) |].
  pose proof (Gub dvar) as Gu0; rewrite dctx_id, tm_dsubst_id in Gu0.
  destruct Gu0 as (_ & Hn & Hc).
  destruct (eval (S m) u rho delta dvar) as [c | | |] eqn:Eb; try contradiction.
  2: { replace (vif (S m) C rho delta _ _ _) with RBot by (cbn [vif]; now rewrite Eb).
       exact (rglued_bot _ _ _ Hif). }
  pose proof (Hc c eq_refl) as Hnc.
  assert (Hk : c = ttrue \/ c = tfalse \/ (c <> ttrue /\ c <> tfalse))
    by (destruct c; try (left; reflexivity); try (right; left; reflexivity);
        right; right; split; discriminate).
  destruct Hk as [-> | [-> | Hk]].
  - rewrite (vif_true _ _ _ _ _ _ _ Eb).
    apply (Hbranch ttrue (tm_subst tau (tm_dsubst delta v1)));
      [exact (nf_of_const _ _ _ _ Hnc (or_introl eq_refl)) | |].
    + pose proof (G1' dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R; exact R.
    + apply E_if_true, T_if; [exact HC' | apply T_true, HD | exact Hv1' | exact Hv2'].
  - rewrite (vif_false _ _ _ _ _ _ _ Eb).
    apply (Hbranch tfalse (tm_subst tau (tm_dsubst delta v2)));
      [exact (nf_of_const _ _ _ _ Hnc (or_intror eq_refl)) | |].
    + pose proof (G2' dvar) as R; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R; exact R.
    + apply E_if_false, T_if; [exact HC' | apply T_false, HD | exact Hv1' | exact Hv2'].
  - (* A neutral scrutinee: the [if] of the readbacks. *)
    destruct (vif_nf m C rho delta _ (eval (S m) v1 rho delta) (eval (S m) v2 rho delta) c Eb)
      as [[E _] | [[E _] | ->]]; [now destruct Hk | now destruct Hk |].
    destruct (readback_ty m C _ delta) as [Cn |] eqn:EC; [| exact (rglued_bot _ _ _ Hif)].
    destruct (readback m C (econs vtrue rho) delta _) as [n1 |] eqn:E1;
      [| exact (rglued_bot _ _ _ Hif)].
    destruct (readback m C (econs vfalse rho) delta _) as [n2 |] eqn:E2;
      [| exact (rglued_bot _ _ _ Hif)].
    pose proof (glued_reify_ty_of _ _ _ _ _ _ _ GM EC) as HCn.
    pose proof (glued_reify _ _ _ _ _ _ _ _ _ GT1 G1' Hw1r E1) as N1.
    pose proof (glued_reify _ _ _ _ _ _ _ _ _ GT2 G2' Hw2r E2) as N2.
    pose proof (nf_of_bool_ne _ _ _ Hnc (proj1 Hk) (proj2 Hk)) as Hne.
    exact (rglued_reflect _ _ _ _ _ _ _ GT (no_if _ _ _ _ _ _ _ _ _ HCn Hne N1 N2)).
Qed.

(** * Examples *)

(** [if true then false else true] is glued to its value in the empty
    context. *)
Example glued_if_true n :
  glued [] TBool (tif TBool ttrue tfalse ttrue)
    (eval n (tif TBool ttrue tfalse ttrue) (fun _ => vtrue) dvar).
Proof.
  refine (glued_T_if [] [] TBool ttrue tfalse ttrue _ _ _ _ (glued_W_bool _ _)
    (glued_T_true _ _) (glued_T_false _ _) (glued_T_true _ _) [] var _ _ glued_env_nil n);
    repeat constructor.
Qed.
