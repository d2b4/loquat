(** The rule of [s1ind] in the semantic judgments of C3's gluing
    relation (GluingSemantic.v), for a motive free of Glue types
    (Plain.v): part (d6d4b4) of C3's Dec (docs/plans/c3-dec.md). Under
    a glued environment the branches are glued by their own glued
    judgments, the loop branch as a path by GluingPaths.v's
    [glued_T_plam], and the scrutinee is glued at the circle, so
    GluingS1indHcom.v's [rglued_s1ind_env] glues the [s1ind] to its
    value.

    Source: Written here, following C3's GluingIf.v for the rule of
    [if], for the elimination of the circle of Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2 (p. 4) and Fig. 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingS1indHcom, CartesianCircle.Plain,
    CartesianCircle.GluingPaths, CartesianCircle.GluingS1Rules,
    CartesianCircle.CircleTyping, CartesianCircle.EvalStageExt,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingS1indHcom.
From Loquat.CartesianCircle Require Import Plain GluingPaths GluingS1Rules CircleTyping EvalStageExt.
Import ListNotations.

(** * The rule of [s1ind] *)

Lemma glued_T_s1ind phi Gamma C b l x :
  gfree C ->
  wf_ty phi (TS1 :: Gamma) C -> has_ty phi Gamma b (ty_subst1 tbase C) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  has_ty phi Gamma x TS1 ->
  glued_wf_ty phi (TS1 :: Gamma) C -> glued_has_ty phi Gamma b (ty_subst1 tbase C) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  glued_has_ty phi Gamma x TS1 ->
  glued_has_ty phi Gamma (s1ind C b l x) (ty_subst1 x C).
Proof.
  intros Hfree HC Hb Hl Hl0 Hl1 Hx GC Gb Gl Gx.
  pose proof (T_s1ind _ _ _ _ _ _ HC Hb Hl Hl0 Hl1 Hx) as Hs0.
  pose proof (glued_T_plam _ _ _ _ _ _ (has_ty_loop_branch _ _ _ _ _ HC Hb Hl Hl0 Hl1) Gl) as Gp.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hs0) |].
  pose proof Hg as (_ & _ & Hr & _).
  destruct (eval_vrel n) as (Hev & _ & _ & _ & _ & Hvs & _).
  pose proof (Hev b rho rho delta delta Hr (seq_refl _)) as Rb.
  pose proof (Hev (plam l) rho rho delta delta Hr (seq_refl _)) as Rl.
  pose proof (Hev x rho rho delta delta Hr (seq_refl _)) as Rx.
  (* The value at the identity stage. *)
  eapply rglued_req.
  { apply rrel_req; cbn [eval].
    exact (Hvs C _ rho _ delta _ _ _ _ _ _ Hr (fun i => dsubst_id _) Rb Rl Rx). }
  (* The premises at the glued substitution. *)
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hs0) as Hs.
  pose proof (Gb _ _ _ _ Hg n) as Gb'; pose proof (Gp _ _ _ _ Hg n) as Gp'.
  pose proof (Gx _ _ _ _ Hg n) as Gx'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hs, Gb' |- *.
  cbn [tm_dsubst tm_subst ty_dsubst ty_subst shape_of] in Hs, Gb', Gp', Gx' |- *.
  rewrite ty_dsubst_subst1, ty_dsubst_up_shift, ty_subst_subst1 in Gp'.
  cbn [tm_subst tm_dsubst dsubst dup dscons] in Gp'.
  rewrite ty_subst_up_dlift, ty_subst_dshift in Gp'.
  destruct (s1ind_inv _ _ _ _ _ _ _ Hs) as (_ & Hb' & Hl' & Hl0' & Hl1' & _).
  rewrite !shape_of_subst1 in *.
  refine (rglued_s1ind_env phi Gamma C Delta tau rho delta _ _ _ _ n _ _ GC Hfree Hg _ Gx' Rx).
  refine (conj Hb' (conj Hl' (conj Hl0' (conj Hl1' (conj Gb' (conj Rb (conj _ Rl))))))).
  refine (glued_skel _ _ _ _ _ _ _ Gp'); cbn [shape_skel]; unfold ty_dshift.
  now rewrite shape_skel_of_dsubst.
Qed.

(** * Examples *)

(** [s1ind] at [base] with constant branches is glued to its value in
    the empty context. *)
Example glued_s1ind_base n :
  glued SBool [] TBool (s1ind TBool ttrue ttrue tbase)
    (eval n (s1ind TBool ttrue ttrue tbase) (fun _ => vtrue) dvar).
Proof.
  refine (glued_T_s1ind [] [] TBool ttrue ttrue tbase I _ _ _ _ _ _ (glued_W_bool _ _)
    (glued_T_true _ _) (glued_T_true _ _) (glued_T_base _ _) [] var _ _ glued_env_nil n);
    repeat constructor.
Qed.
