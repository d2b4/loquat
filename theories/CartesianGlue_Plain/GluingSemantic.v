(** The semantic judgments of C2-Plain's gluing relation (Gluing.v),
    and the rules that need no type former: variables, booleans,
    conversion, [abort] and systems. At every glued substitution
    (GluingEnv.v), a type is glued to its closure under the environment
    and the stage (GluingTypes.v), and a term to its value at every
    fuel. Each judgment need only be shown at the identity stage. Part
    (q5) of the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingSemantic.v and
    GluingCof.v (CartesianGlue) for the fragment, after Hu, Jang and
    Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §7.4 (Definition 7.5, the semantic judgments,
    p. 36). Departure from C2: without shapes, conversion is the
    relation's closure under equality of types (GluingConv.v) with no
    condition on skeletons.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingEnv,
    CartesianGlue_Plain.GluingConv, CartesianGlue_Plain.EvalStage,
    CartesianGlue_Plain.Stability, CartesianGlue.ContextLaws,
    CartesianGlue.SyntaxLaws, CartesianGlue.SubstLaws,
    CartesianInterval.InstanceLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianGlue_Plain Require Export GluingEnv GluingConv.
From Loquat.CartesianGlue_Plain Require Import EvalStage Stability.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * Semantic judgments *)

Definition glued_wf_ty phi Gamma A : Prop :=
  forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta ->
  glued_ty Delta (ty_subst tau (ty_dsubst delta A)) A rho delta.

Definition glued_has_ty phi Gamma t A : Prop :=
  forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta -> forall n,
  glued Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta t))
    (eval n t rho delta).

(** Each judgment need only be shown at the identity stage, since
    glued substitutions are closed under substitution of dimensions. *)
Lemma glued_wf_ty_intro phi Gamma A :
  (forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta ->
     rglued_ty Delta (ty_subst tau (ty_dsubst delta A)) A rho delta) ->
  glued_wf_ty phi Gamma A.
Proof.
  intros H Delta tau rho delta Hg; split; [apply Hg |]; intros sigma.
  rewrite ty_dsubst_subst, ty_dsubst_comp; exact (H _ _ _ _ (glued_env_dsubst sigma _ _ _ _ _ _ Hg)).
Qed.

Lemma glued_has_ty_intro phi Gamma t A :
  (forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta -> forall n,
     rglued Delta (ty_subst tau (ty_dsubst delta A))
       (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta dvar)) ->
  glued_has_ty phi Gamma t A.
Proof.
  intros H Delta tau rho delta Hg n sigma.
  eapply rglued_req; [exact (rrel_req _ _ (eval_stage n t rho delta sigma (proj1 (proj2 (proj2 Hg)))))|].
  rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
  exact (H _ _ _ _ (glued_env_dsubst sigma _ _ _ _ _ _ Hg) n).
Qed.

(** The glued type and the glued value, at the identity stage. *)
Lemma glued_ty_at phi Gamma Delta tau rho delta A :
  glued_wf_ty phi Gamma A -> glued_env phi Gamma Delta tau rho delta ->
  rglued_ty Delta (ty_subst tau (ty_dsubst delta A)) A rho delta.
Proof. intros HA Hg; exact (glued_ty_base _ _ _ _ _ (HA _ _ _ _ Hg)). Qed.

Lemma glued_at phi Gamma Delta tau rho delta t A n :
  glued_has_ty phi Gamma t A -> glued_env phi Gamma Delta tau rho delta ->
  rglued Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta dvar).
Proof.
  intros Ht Hg; pose proof (Ht _ _ _ _ Hg n dvar) as G.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in G; exact G.
Qed.

(** The value out of fuel. *)
Lemma glued_at_bot phi Gamma Delta tau rho delta t A n :
  glued_env phi Gamma Delta tau rho delta -> has_ty phi Gamma t A ->
  rglued Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval 0 t rho delta n).
Proof. intros Hg Ht; apply rglued_bot; exact (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Ht). Qed.

(** * Variables, booleans and conversion *)

Lemma glued_T_var phi Gamma n A : in_ctx Gamma n A -> glued_has_ty phi Gamma (var n) A.
Proof.
  intros Hn Delta tau rho delta Hg [| m]; pose proof (proj2 (proj2 (proj2 Hg)) n A Hn) as G;
    [| exact G].
  exact (glued_bot _ _ _ (glued_typed _ _ _ _ G)).
Qed.

Lemma glued_W_bool phi Gamma : glued_wf_ty phi Gamma TBool.
Proof.
  apply glued_wf_ty_intro; intros Delta tau rho delta (_ & HD & _).
  split; [apply W_bool, HD | exact I].
Qed.

Lemma glued_T_true phi Gamma : glued_has_ty phi Gamma ttrue TBool.
Proof.
  apply glued_has_ty_intro; intros Delta tau rho delta (_ & HD & _) n.
  split; [apply T_true, HD | split; [destruct n; exact I |]]; intros t Ht; destruct n;
    [discriminate |].
  injection Ht as <-; apply nf_true, E_refl, T_true, HD.
Qed.

Lemma glued_T_false phi Gamma : glued_has_ty phi Gamma tfalse TBool.
Proof.
  apply glued_has_ty_intro; intros Delta tau rho delta (_ & HD & _) n.
  split; [apply T_false, HD | split; [destruct n; exact I |]]; intros t Ht; destruct n;
    [discriminate |].
  injection Ht as <-; apply nf_false, E_refl, T_false, HD.
Qed.

Lemma glued_T_conv phi Gamma t A B :
  glued_has_ty phi Gamma t A -> ty_eq phi Gamma A B -> glued_has_ty phi Gamma t B.
Proof.
  intros Ht HAB Delta tau rho delta Hg n.
  exact (glued_conv _ _ _ _ _ (glued_env_ty_eq _ _ _ _ _ _ Hg _ _ HAB) (Ht _ _ _ _ Hg n)).
Qed.

(** * Cofibrations *)

Lemma glued_T_abort phi Gamma A : entails phi cbot -> glued_has_ty phi Gamma abort A.
Proof. intros H Delta tau rho delta (Hs & _); destruct (sat_absurd _ _ Hs H). Qed.

Lemma glued_T_split phi Gamma A a t b u :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
  tm_eq (b :: a :: phi) Gamma t u A ->
  glued_has_ty (a :: phi) Gamma t A -> glued_has_ty (b :: phi) Gamma u A ->
  glued_has_ty phi Gamma (tsplit a t b u) A.
Proof.
  intros Hab HA Ht Hu Htu Gt Gu.
  pose proof (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) as Hsp.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hsp) |].
  pose proof Hg as (Hs & HD & Hr & H); cbn [eval].
  rewrite (csubst_ext (dcomp dvar delta) delta a) by (intros i; apply dsubst_id).
  destruct (split_stage _ _ _ _ Hs Hab) as [[E Hc] | [E Hc]]; rewrite E.
  - (* [a] holds at the stage: the first branch. *)
    assert (Hg' : glued_env (a :: phi) Gamma Delta tau rho delta)
      by exact (conj Hc (conj HD (conj Hr H))).
    pose proof (has_ty_cof_weaken _ a _ _ _ Hsp) as Hsp'.
    pose proof (glued_env_tm_eq _ _ _ _ _ _ Hg' _ _ _
      (E_split_l _ _ _ _ _ _ _ Hsp' ltac:(apply E_hyp; now left))) as Esp.
    exact (rglued_tm_eq _ _ _ _ _ (E_sym _ _ _ _ _ Esp) (glued_at _ _ _ _ _ _ _ _ n Gt Hg')).
  - (* Otherwise [b] holds there: the second branch. *)
    assert (Hg' : glued_env (b :: phi) Gamma Delta tau rho delta)
      by exact (conj Hc (conj HD (conj Hr H))).
    pose proof (has_ty_cof_weaken _ b _ _ _ Hsp) as Hsp'.
    pose proof (glued_env_tm_eq _ _ _ _ _ _ Hg' _ _ _
      (E_split_r _ _ _ _ _ _ _ Hsp' ltac:(apply E_hyp; now left))) as Esp.
    exact (rglued_tm_eq _ _ _ _ _ (E_sym _ _ _ _ _ Esp) (glued_at _ _ _ _ _ _ _ _ n Gu Hg')).
Qed.

(** * Examples *)

(** [true] is glued to its value in the empty context. *)
Example glued_true_nil n : glued [] TBool ttrue (eval n ttrue (fun _ => vtrue) dvar).
Proof. exact (glued_T_true [] [] _ _ _ _ glued_env_nil n). Qed.
