(** C3's [s1ind] of a variable (NbeS1indVar.v's [s1var]) under a
    substitution [τ], read in the larger context of [s1ind_comt]'s
    environment (NbeHcomS1ind.v's [cs1envp]) as an instance of
    [s1var] at a stage [ζ]: under [s1self ζ τ], which sends the
    variable and both branches to their own entries of [τ] at [ζ],
    past the four entries of the environment, as [s1line_rest] sends
    the rest ([s1self_var]), the instance is the [s1ind] itself,
    renamed and read at [ζ]. Its evaluation is similar to the
    [s1ind]'s ([s1rest_eval_sim]), so a relation of the instance
    is one of the [s1ind] ([cper_s1self], by NbeSubst.v's
    [cper_csim_iff]), and its scrutinee is cofinal up to similarity to
    any computation the [s1ind]'s is cofinal to ([c1sim_s1rest]). So
    the trivial stages of a stuck composition relate the [s1ind] to
    the instances at the tube and at the base in that context.

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indVar.v and NbeSimClo.v's [csim_eval].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indRule, CartesianCircle.NbeSimClo,
    CartesianCircle.NbeSubst, CartesianCircle.NbePerShiftGlue,
    CartesianCircle.NbeKanS1Read, CartesianCircle.Similarity,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NbeS1indRule.
From Loquat.CartesianCircle Require Import NbeSimClo NbeSubst NbePerShiftGlue NbeKanS1Read Similarity
  SubstLaws SyntaxLaws.

(** * The instance *)

(** The substitution that reads all of [τ] at the stage [ζ] past the
    four entries of [cs1envp], the variable and the branches
    included. *)
Definition s1self (zeta : stage) (tau : nat -> tm) : nat -> tm :=
  scons (s1line_rest zeta tau 0) (scons (s1line_rest zeta tau 1) (scons (s1line_rest zeta tau 2)
    (s1line_rest zeta tau))).

(** Under it, [s1var] is the [s1ind] of [τ], renamed past the four
    entries and read at [ζ]. *)
Lemma s1self_var zeta tau C :
  tm_subst (s1self zeta tau) (s1var (ty_dsubst zeta (ty_ren (up_ren (fun k => 3 + k)) C))) =
  tm_ren (fun j => 4 + j) (tm_dsubst zeta (tm_subst tau (s1var C))).
Proof.
  unfold s1var; cbn [tm_subst tm_dsubst tm_ren]; f_equal.
  - rewrite !ty_subst_ren, !ty_dsubst_ren, ty_subst_ren, ty_dsubst_subst, ty_ren_subst.
    apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
    unfold s1line_rest; rewrite !tm_dsubst_ren, !tm_ren_comp; reflexivity.
  - unfold dlift, s1self, s1line_rest; cbn [scons]; rewrite tm_dsubst_up_shift, tm_ren_dshift; reflexivity.
Qed.

(** * Its evaluation *)

(** A term renamed past the four entries of [cs1envp] and read at [ζ]
    evaluates similarly to the term itself at the stage that [ζ]
    reads. *)
Lemma s1rest_eval_sim u zeta T B wb wl R t e d0 : seq (dcomp e zeta) d0 ->
  csim (ceval (tm_ren (fun j => 4 + j) (tm_dsubst zeta u)) (cenv_shift t (cs1envp T B wb wl R)) e)
    (ceval u (cenv_shift t R) d0).
Proof.
  intros Q; apply csim_eval; intros m; exists (fun j => 4 + j), zeta.
  split; [reflexivity | split; [exact Q | intros k; apply vsim_refl]].
Qed.

(** A relation of the instance under the environment shifted to [t] is
    one of the [s1ind] at the stage [δ0] shifted to [t]. *)
Lemma cper_s1self Y rho0 delta0 zeta tau C T B wb wl R t e d0 c' :
  cereg rho0 -> cereg (cs1envp T B wb wl R) -> cereg R -> creg c' -> seq (dcomp e zeta) (dcomp t d0) ->
  cper Y rho0 delta0 (ceval (tm_subst (s1self zeta tau) (s1var (ty_dsubst zeta (ty_ren (up_ren (fun k => 3 + k)) C))))
    (cenv_shift t (cs1envp T B wb wl R)) e) c' ->
  cper Y rho0 delta0 (comp_shift t (ceval (tm_subst tau (s1var C)) R d0)) c'.
Proof.
  intros G0 E1 G Rc Q P.
  apply (cper_l_eq _ _ _ (ceval (tm_subst tau (s1var C)) (cenv_shift t R) (dcomp t d0)));
    [exact G0 | apply creg_shift, creg_eval, G | apply comp_eq_sym, comp_eq_eval_shift, G |].
  refine (proj1 (cper_csim_iff _ _ _ _ _ _ _ G0 (creg_eval _ _ _ (cereg_shift _ _ E1)) Rc
    (creg_eval _ _ _ (cereg_shift _ _ G)) Rc _ (csim_refl _)) P).
  rewrite s1self_var; apply s1rest_eval_sim, Q.
Qed.

(** The scrutinee of the instance, the variable's entry of [τ] read at
    [ζ], is cofinal up to similarity to any computation the
    scrutinee of the [s1ind] is cofinal to, at every later stage
    [s]. *)
Lemma c1sim_s1rest c u zeta T B wb wl R t e d0 s : cereg R -> seq (dcomp e zeta) (dcomp t d0) ->
  c1cof c (comp_shift s (comp_shift t (ceval u R d0))) ->
  c1sim c (comp_shift s (ceval (tm_ren (fun j => 4 + j) (tm_dsubst zeta u)) (cenv_shift t (cs1envp T B wb wl R)) e)).
Proof.
  intros G Q H; exists (comp_shift s (ceval u (cenv_shift t R) (dcomp t d0))).
  split; [apply creg_shift, creg_eval, cereg_shift, G |].
  split; [| apply csim_shift, s1rest_eval_sim, Q].
  apply (c1cof_trans _ _ _ H), c1cof_comp_eq, comp_eq_shift, comp_eq_eval_shift, G.
Qed.
