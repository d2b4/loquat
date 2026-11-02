(** Decision of the judgmental equality of plain terms in C3, under no
    cofibration hypotheses: a well-typed plain term of a plain type in
    a plain context (Plain.v) is related, by the normal-form relation
    of NfOf.v, to its normal form at every fuel at which normalization
    by evaluation (Evaluation.v) returns one, and a well-formed plain
    type to its normal type; since that relation determines a term up
    to judgmental equality (NfOfUnique.v), two such terms are equal
    exactly when they normalize to the same term, and since a
    well-typed term normalizes at some fuel (NbeCompleteness.v),
    searching the fuels decides equality. Plainness is what the glued
    fundamental lemma asks (GluingFundamental.v). The decider gives
    TypeDecision.v's decision of the equality of plain types, and
    FaceDecision.v's and TypeDecision.v's under cofibration
    hypotheses. Parts (d7a) and (d7b) of C3's Dec
    (docs/plans/c3-dec.md); the soundness of type readback since part
    (l4b) of docs/plans/c3-plainness.md.

    Source: Written here, following C2's Decision.v (CartesianGlue)
    as of its part (d7b), unchanged but for its imports, with C2's
    [normty_sound] of its part (l4b) at plain types; after Hu, Jang
    and Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §7.5 (Theorem 7.5, soundness, p. 36), and
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Corollary 47 (decidability of equality),
    p. 12. As in C2, soundness gives the normal-form relation, not an
    equation, since readback writes the parts of Glue types and of
    [glue] by the faces of their cofibration.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingFundamental,
    CartesianCircle.GluingReflection, CartesianCircle.GluingReifyTy,
    CartesianCircle.NbeCompleteness,
    CartesianCircle.NfOfUnique, CartesianCircle.SyntaxDec,
    CartesianCircle.FaceDecision, CartesianCircle.TypeDecision,
    CartesianCircle.Plain, CartesianCircle.Fuel,
    CartesianCircle.EvalStageExt,
    CartesianCircle.Presupposition, CartesianCircle.ContextLaws,
    CartesianCircle.SyntaxLaws, CartesianCircle.SubstLaws,
    CartesianCircle.NormalForms, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export GluingFundamental NbeCompleteness NfOfUnique SyntaxDec.
From Loquat.CartesianCircle Require Import FaceDecision TypeDecision Plain GluingReflection GluingReifyTy Fuel
  EvalStageExt Presupposition ContextLaws SyntaxLaws SubstLaws NormalForms.
Import ListNotations.

(** * The environment of a context *)

(** A renaming of a plain context's variables is glued to the
    context's environment of reflected variables (Evaluation.v's
    [env]). *)
Lemma glued_env_env Gamma : wf_ctx [] Gamma -> plain_ctx Gamma ->
  forall Delta xi, wf_ctx [] Delta -> ren_ok xi Gamma Delta ->
  glued_env [] Gamma Delta (fun n => var (xi n)) (env Gamma xi) dvar.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG PG Delta xi HD Hxi.
  - split; [apply Instances.sat_nil | split; [exact HD | split; [apply env_erel |]]].
    intros n A Hn; inversion Hn.
  - inversion HG as [| ? ? ? HG' HA]; subst; inversion PG as [| ? ? PA PG']; subst.
    assert (Hxi' : ren_ok (fun n => xi (S n)) Gamma Delta).
    { intros n B Hn; rewrite <- ty_ren_comp; exact (Hxi _ _ (in_there _ _ _ _ Hn)). }
    pose proof (IH HG' PG' Delta _ HD Hxi') as Hg.
    pose proof (glued_wf_ty_of _ _ _ HA PA _ _ _ _ Hg) as GT.
    split; [apply Instances.sat_nil | split; [exact HD | split; [apply env_erel |]]].
    intros n B Hn; inversion Hn as [? ? | ? ? B' ? Hn']; subst;
      rewrite shape_of_ren, ty_dsubst_id, ty_subst_ren; rewrite ty_dsubst_id in GT.
    + cbn [env]; apply glued_reflect_var; [now rewrite shape_of_subst | exact GT |].
      apply T_var; [exact HD |]; pose proof (Hxi _ _ (in_here _ _)) as H0.
      rewrite ty_ren_comp, <- (ty_subst_id (ty_ren _ A)), ty_subst_ren in H0; exact H0.
    + pose proof (proj2 (proj2 (proj2 Hg)) _ _ Hn') as G; rewrite ty_dsubst_id in G; exact G.
Qed.

Lemma glued_env_id Gamma : wf_ctx [] Gamma -> plain_ctx Gamma ->
  glued_env [] Gamma Gamma var (env Gamma (fun n => n)) dvar.
Proof. intros HG PG; exact (glued_env_env _ HG PG _ _ HG (ren_ok_id _)). Qed.

(** * Soundness *)

(** A plain term is related to its normal form. *)
Theorem norm_sound Gamma t A n v :
  plain_ctx Gamma -> plain_ty A -> plain_tm t -> has_ty [] Gamma t A ->
  norm n Gamma A t = Some v -> nf_of Gamma A t v.
Proof.
  intros PG PA Pt H E; pose proof (glued_env_id _ (has_ty_wf_ctx _ _ _ _ H) PG) as Hg.
  pose proof (glued_has_ty_of _ _ _ _ H Pt _ _ _ _ Hg n) as G.
  pose proof (glued_wf_ty_of _ _ _ (has_ty_wf_ty _ _ _ _ H) PA _ _ _ _ Hg) as GT.
  rewrite ty_dsubst_id, ty_subst_id in G, GT; rewrite tm_dsubst_id, tm_subst_id in G.
  refine (glued_reify _ _ _ _ _ _ _ _ n v eq_refl GT G _ E).
  exact (proj1 (eval_vrel n) t _ _ dvar dvar (env_erel _ _) (seq_refl _)).
Qed.

(** A plain type is related to its normal type. *)
Theorem normty_sound Gamma A n A' :
  plain_ctx Gamma -> plain_ty A -> wf_ty [] Gamma A -> normty n Gamma A = Some A' ->
  nfty_of Gamma A A'.
Proof.
  intros PG PA H E; pose proof (glued_env_id _ (wf_ty_wf_ctx _ _ _ H) PG) as Hg.
  pose proof (glued_wf_ty_of _ _ _ H PA _ _ _ _ Hg) as GT.
  rewrite ty_dsubst_id, ty_subst_id in GT.
  exact (glued_reify_ty _ _ _ _ _ _ _ _ eq_refl GT E).
Qed.

(** * Equality by normal forms *)

Theorem tm_eq_norm Gamma t u A :
  plain_ctx Gamma -> plain_ty A -> plain_tm t -> plain_tm u ->
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  tm_eq [] Gamma t u A <->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros PG PA Pt Pu Ht Hu; split; [apply nbe_complete |]; intros (v & (n & En) & (m & Em)).
  exact (nf_of_unique _ _ _ _ _ (norm_sound _ _ _ _ _ PG PA Pt Ht En)
           (norm_sound _ _ _ _ _ PG PA Pu Hu Em)).
Qed.

(** * Normal forms found by search *)

Definition norm_found Gamma A t : has_ty [] Gamma t A ->
  {v | exists n, norm n Gamma A t = Some v}.
Proof.
  intros H; apply fuel_search; destruct (nbe_norm _ _ _ H) as (v & n & E); now exists n, v.
Defined. (* computes: a search, run by reduction *)

(** * Decision of equality *)

Theorem tm_eq_dec Gamma t u A :
  plain_ctx Gamma -> plain_ty A -> plain_tm t -> plain_tm u ->
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  {tm_eq [] Gamma t u A} + {~ tm_eq [] Gamma t u A}.
Proof.
  intros PG PA Pt Pu Ht Hu.
  destruct (norm_found _ _ _ Ht) as [v Ev], (norm_found _ _ _ Hu) as [w Ew].
  destruct (tm_dec v w) as [<- | Hne]; [left | right].
  - apply (tm_eq_norm _ _ _ _ PG PA Pt Pu Ht Hu); exists v; exact (conj Ev Ew).
  - intros H; apply (tm_eq_norm _ _ _ _ PG PA Pt Pu Ht Hu) in H.
    destruct H as (x & (n & En) & (m & Em)), Ev as (n' & Ev), Ew as (m' & Ew); apply Hne.
    rewrite (norm_fuel_irrel _ _ _ _ _ _ _ Ev En), (norm_fuel_irrel _ _ _ _ _ _ _ Ew Em).
    reflexivity.
Defined. (* computes: a decider, run by reduction *)

(** Equality of plain types, by inversion with [tm_eq_dec] for the
    terms they mention. *)
Definition ty_eq_dec : ty_eq_decider := ty_eq_dec_of tm_eq_dec.

(** * Under cofibration hypotheses *)

(** Face by face, at the instances of plain terms and types, which
    are plain. *)
Definition tm_eq_dec_cof phi Gamma t u A :
  plain_ctx Gamma -> plain_ty A -> plain_tm t -> plain_tm u ->
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  {tm_eq phi Gamma t u A} + {~ tm_eq phi Gamma t u A} :=
  tm_eq_hyp_dec tm_eq_dec phi Gamma t u A.

Definition ty_eq_dec_cof phi Gamma A B :
  plain_ctx Gamma -> plain_ty A -> plain_ty B -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  {ty_eq phi Gamma A B} + {~ ty_eq phi Gamma A B} :=
  ty_eq_hyp_dec_of tm_eq_dec phi Gamma A B.

(** * Examples *)

(** A β-redex is equal to its contractum, as their normal forms show. *)
Example beta_true_norm : tm_eq [] [] (app (lam (var 0)) ttrue) ttrue TBool.
Proof.
  assert (HG : wf_ctx [] [TBool]) by exact (C_cons _ _ _ (C_nil _) (W_bool _ _ (C_nil _))).
  assert (H : has_ty [] [] (app (lam (var 0)) ttrue) TBool).
  { refine (T_app _ _ TBool TBool _ _ _ (T_true _ _ (C_nil _))).
    exact (T_lam _ _ _ _ _ (W_bool _ _ (C_nil _)) (T_var _ _ _ _ HG (in_here [] TBool))). }
  apply tm_eq_norm; [constructor | exact I | cbn; auto | exact I | exact H
    | exact (T_true _ _ (C_nil _)) |].
  exists ttrue; split; exists 10; reflexivity.
Qed.

(** [s1ind] at [base] is equal to its branch there, as their normal
    forms show. *)
Example s1ind_base_norm : tm_eq [] [] (s1ind TBool ttrue ttrue tbase) ttrue TBool.
Proof.
  assert (H : has_ty [] [] (s1ind TBool ttrue ttrue tbase) TBool).
  { refine (T_s1ind [] [] TBool ttrue ttrue tbase _ (T_true _ _ (C_nil _)) _ _ _ (T_base _ _ (C_nil _)));
      repeat constructor. }
  apply tm_eq_norm; [constructor | exact I | cbn; auto | exact I | exact H
    | exact (T_true _ _ (C_nil _)) |].
  exists ttrue; split; exists 10; reflexivity.
Qed.
