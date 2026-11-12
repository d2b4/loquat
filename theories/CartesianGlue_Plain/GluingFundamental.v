(** The fundamental lemma of C2-Plain's gluing relation: every
    well-formed type, under any cofibrations, is glued to its closure
    at every glued substitution, and every typed term to its value
    (GluingSemantic.v), by induction on derivations with the rules of
    GluingSemantic.v, GluingIf.v and GluingGlue.v. Judgmental
    equalities need no case of their own. Without Π, a glued
    substitution can be renamed and extended (GluingEnv.v), so the
    motives are the glued judgments themselves and need no closure
    under further substitutions; and every [if] motive is covered,
    Glue types included, so the lemma asks no plainness. Part (q5) of
    the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingFundamental.v
    (CartesianGlue) for the fragment, after Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36, whose
    proof the paper leaves to its Agda development). Departures from
    C2: no plainness, and motives without C2's glued substitutions of
    GluingSubst.v or its validity of GluingValid.v, which serve Π, Σ
    and Kan composition.

    Departure from the paper: Theorem 7.4 states [⊩ Γ], [Γ ⊩ t : T] and
    [Γ ⊩ σ : Δ]; here the clauses for contexts and for the two
    equalities are trivial, types have a clause of their own, and the
    syntax has no judgment of substitutions.

    System: CartesianGlue_Plain. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export GluingIf GluingGlue.
From Loquat.CartesianGlue Require Import SyntaxLaws SubstLaws.
Import ListNotations.

(** * The fundamental lemma *)

Theorem glue_fundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> glued_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> glued_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *) intros phi Gamma _ _; exact (glued_W_bool _ _).
  - (* W_glue *)
    intros phi Gamma a T f g B HB GB HT GT Hf Gf Hg Gg.
    exact (glued_W_glue _ _ _ _ _ _ _ (W_glue _ _ _ _ _ _ _ HB HT Hf Hg) GB GT Gf Gg).
  - (* T_var *) intros phi Gamma n A _ _ Hn; exact (glued_T_var _ _ _ _ Hn).
  - (* T_true *) intros phi Gamma _ _; exact (glued_T_true _ _).
  - (* T_false *) intros phi Gamma _ _; exact (glued_T_false _ _).
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC GC Hu Gu Hv1 G1 Hv2 G2.
    exact (glued_T_if _ _ _ _ _ _ HC Hu Hv1 Hv2 GC Gu G1 G2).
  - (* T_glue *)
    intros phi Gamma a T f g B t u HW _ Hu Gu Ht Gt Htu _.
    exact (glued_T_glue _ _ _ _ _ _ _ _ _ HW Hu Ht Htu Gt Gu).
  - (* T_unglue *)
    intros phi Gamma a T f g B h HW GW Hh Gh.
    exact (glued_T_unglue _ _ _ _ _ _ _ _ HW Hh GW Gh).
  - (* T_abort *) intros phi Gamma A Hb _ _; exact (glued_T_abort _ _ _ Hb).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht Gt Hu Gu Htu _.
    exact (glued_T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu Gt Gu).
  - (* T_conv *) intros phi Gamma t A B _ Gt HAB _; exact (glued_T_conv _ _ _ _ _ Gt HAB).
Qed.

Corollary glued_wf_ty_of phi Gamma A : wf_ty phi Gamma A -> glued_wf_ty phi Gamma A.
Proof. exact (proj1 (proj2 glue_fundamental) phi Gamma A). Qed.

Corollary glued_has_ty_of phi Gamma t A : has_ty phi Gamma t A -> glued_has_ty phi Gamma t A.
Proof. exact (proj1 (proj2 (proj2 glue_fundamental)) phi Gamma t A). Qed.

(** * Examples *)

(** The Glue type over [bool] along [0 = 1], with the identity for both
    open terms of its equivalence, is glued to its closure in the
    empty context. *)
Example glued_ty_glue_bot :
  glued_ty [] (TGlue cbot TBool (qeqv (var 0) (var 0)) TBool)
    (TGlue cbot TBool (qeqv (var 0) (var 0)) TBool) (fun _ => vtrue) dvar.
Proof.
  assert (HG : wf_ctx [cbot] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  assert (Hv : has_ty [cbot] [TBool] (var 0) TBool)
    by (apply T_var; [exact HG | apply (in_here _ TBool)]).
  assert (HW : wf_ty [] [] (TGlue cbot TBool (qeqv (var 0) (var 0)) TBool))
    by (apply W_glue; [apply W_bool, C_nil | apply W_bool, C_nil | exact Hv | exact Hv]).
  pose proof (glued_wf_ty_of _ _ _ HW [] var _ _ glued_env_nil) as G.
  rewrite ty_dsubst_id, ty_subst_id in G; exact G.
Qed.
