(** The semantic judgments of C3's gluing relation (Gluing.v), toward
    the soundness of normalization by evaluation, and the rules of
    C3's judgments that need no type former: variables, booleans and
    conversion, as in C2. At every glued substitution (GluingEnv.v),
    a type is glued to its closure under the environment and the
    stage, and a term to its value at every fuel, each at the shape of
    its type. A term's gluing need only be shown at the identity stage.
    Equal types of C3 may differ in shape, since a Glue type whose
    cofibration holds equals its part, so conversion goes through the
    relation's closure under equality of types at any two shapes with
    the types' skeletons ([glued_conv], GluingConv.v). Part (d6d1) of
    C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingSemantic.v
    (CartesianGlue), unchanged but for its imports, and through it
    C1c's GluingSemantic.v (CartesianPiSigma), after Hu, Jang and
    Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §7.4
    (Definition 7.5, the semantic judgments, p. 36), with C1c's
    departures: only types and terms have semantic judgments, and a
    term is glued to its value at each fuel. Departure from C1c:
    conversion by [glued_conv], where C1c's equal types have one shape.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingEnv, CartesianCircle.EvalStage,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingEnv.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianCircle Require Import EvalStage.
Import ListNotations.

(** * Semantic judgments *)

Definition glued_wf_ty phi Gamma A : Prop :=
  forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta ->
  glued_ty (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) A rho delta.

Definition glued_has_ty phi Gamma t A : Prop :=
  forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta -> forall n,
  glued (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta).

(** An instance of a type has the type's skeleton. *)
Lemma shape_skel_os sigma tau delta A :
  shape_skel (shape_of A) =
  shape_skel (shape_of (ty_dsubst sigma (ty_subst tau (ty_dsubst delta A)))).
Proof. now rewrite shape_skel_of_dsubst, shape_of_subst, shape_skel_of_dsubst. Qed.

(** Each judgment need only be shown at the identity stage, since
    glued substitutions are closed under substitution of dimensions. *)
Lemma glued_wf_ty_intro phi Gamma A :
  (forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta ->
     rglued_ty (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) A rho delta) ->
  glued_wf_ty phi Gamma A.
Proof.
  intros H Delta tau rho delta Hg; split; [apply Hg |]; intros sigma.
  rewrite ty_dsubst_subst, ty_dsubst_comp; exact (H _ _ _ _ (glued_env_dsubst sigma _ _ _ _ _ _ Hg)).
Qed.

Lemma glued_has_ty_intro phi Gamma t A :
  (forall Delta tau rho delta, glued_env phi Gamma Delta tau rho delta -> forall n,
     rglued (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
       (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta dvar)) ->
  glued_has_ty phi Gamma t A.
Proof.
  intros H Delta tau rho delta Hg n sigma.
  eapply rglued_req; [exact (rrel_req _ _ (eval_stage n t rho delta sigma (proj1 (proj2 (proj2 Hg)))))|].
  rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
  exact (H _ _ _ _ (glued_env_dsubst sigma _ _ _ _ _ _ Hg) n).
Qed.

(** The glued value of a term, at the identity stage. *)
Lemma glued_at phi Gamma Delta tau rho delta t A n :
  glued_has_ty phi Gamma t A -> glued_env phi Gamma Delta tau rho delta ->
  rglued (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta dvar).
Proof.
  intros Ht Hg; pose proof (Ht _ _ _ _ Hg n dvar) as G.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in G; exact G.
Qed.

(** The value out of fuel. *)
Lemma glued_at_bot phi Gamma Delta tau rho delta t A n :
  glued_env phi Gamma Delta tau rho delta -> has_ty phi Gamma t A ->
  rglued (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval 0 t rho delta n).
Proof.
  intros Hg Ht; apply rglued_bot; [now rewrite shape_of_subst, shape_skel_of_dsubst |].
  exact (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Ht).
Qed.

(** A judgment holds under hypotheses that entail its own. *)
Lemma glued_has_ty_cof_le phi psi Gamma t A :
  glued_has_ty phi Gamma t A -> cof_le psi phi -> glued_has_ty psi Gamma t A.
Proof.
  intros H Hle Delta tau rho delta (Hs & Hg); apply H.
  exact (conj (InstanceLaws.sat_cof_le _ _ _ Hle Hs) Hg).
Qed.

(** A term whose evaluation with one more step of fuel is that of a
    term it equals is glued when that term is. *)
Lemma glued_has_ty_unfold phi Gamma t u A :
  has_ty phi Gamma t A -> tm_eq phi Gamma t u A ->
  (forall n rho delta, eval (S n) t rho delta = eval n u rho delta) ->
  glued_has_ty phi Gamma u A -> glued_has_ty phi Gamma t A.
Proof.
  intros Ht E Hev Gu; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Ht) |].
  rewrite Hev; refine (rglued_tm_eq _ _ _ _ _ _ _ (glued_at _ _ _ _ _ _ _ _ n Gu Hg)
    (E_sym _ _ _ _ _ (glued_env_tm_eq _ _ _ _ _ _ Hg _ _ _ E))
    (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Ht)).
  now rewrite shape_of_subst, shape_skel_of_dsubst.
Qed.

(** * Variables, booleans and conversion *)

Lemma glued_T_var phi Gamma n A : in_ctx Gamma n A -> glued_has_ty phi Gamma (var n) A.
Proof.
  intros Hn Delta tau rho delta Hg [| m]; pose proof (proj2 (proj2 (proj2 Hg)) n A Hn) as G;
    [| exact G].
  intros sigma; apply rglued_bot; [symmetry; apply shape_skel_os |].
  exact (has_ty_dsubst sigma _ _ _ (glued_typed _ _ _ _ _ G)).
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

(** Equal types may differ in shape; the relation changes shape along
    their equality. *)
Lemma glued_T_conv phi Gamma t A B :
  glued_has_ty phi Gamma t A -> ty_eq phi Gamma A B -> glued_has_ty phi Gamma t B.
Proof.
  intros Ht HAB Delta tau rho delta Hg n.
  refine (glued_conv _ _ _ _ _ _ _ _ _ (Ht _ _ _ _ Hg n) (glued_env_ty_eq _ _ _ _ _ _ Hg _ _ HAB));
    now rewrite shape_of_subst, shape_skel_of_dsubst.
Qed.

(** * Examples *)

(** [true] is glued to its value in the empty context. *)
Example glued_true_nil n :
  glued SBool [] TBool ttrue (eval n ttrue (fun _ => vtrue) dvar).
Proof. exact (glued_T_true [] [] _ _ _ _ glued_env_nil n). Qed.
