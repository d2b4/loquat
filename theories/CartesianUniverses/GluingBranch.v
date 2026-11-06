(** A branch of an eliminator at a scrutinee that reads a closed normal form, in
    C4's semantic judgments (GluingSemantic.v): at the closure a neutral eliminator
    reads it in, the motive under the constant, its readback, and the normal form
    it is related to, which the neutral [if] and [s1ind] read; a glued substitution
    under the motive's binder; and a branch glued at the scrutinee's motive. Moved
    here from GluingIf.v in part (n4d7b2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingIf.v (CartesianCircle), for what its
    rule of [if] and its GluingS1indNf.v's [s1ind] share.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingSemantic, CartesianUniverses.GluingReflect,
    CartesianUniverses.GluingParts, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.ContextLaws,
    CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingSemantic.
From Loquat.CartesianUniverses Require Import ContextLaws GluingParts GluingReflect NbeShiftLaws NbeSubst SyntaxLaws.
Import ListNotations.

(** * The motive's instance under its binder *)

Lemma ty_motive_eq C tau delta : ty_subst (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
  (ty_dsubst (dcomp dvar delta) C) = ty_subst (up tau) (ty_dsubst delta C).
Proof.
  assert (E : ty_dsubst (dcomp dvar delta) C = ty_dsubst delta C).
  { transitivity (ty_dsubst dvar (ty_dsubst delta C)); [rewrite ty_dsubst_comp; reflexivity | apply ty_dsubst_id]. }
  rewrite E; apply ty_subst_ext; intros [| n]; [reflexivity |]; cbn; rewrite tm_dsubst_id; reflexivity.
Qed.

(** Under the binder of a motive over a base type [A], which substitution leaves
    alone: given its formation, the model's relation at the variable, the variable's
    reflection and its gluing. *)
Lemma genv_motive_at phi Gamma Delta tau rho delta A :
  ty_ren S A = A -> (forall tau' delta', ty_subst tau' (ty_dsubst delta' A) = A) ->
  (forall phi' G, wf_ctx phi' G -> wf_ty phi' G A) ->
  (forall rho' delta', cereg rho' -> cper A rho' delta' (fun _ => vvar0) (fun _ => vvar0)) ->
  (forall rho' delta', ccof (creflect A rho' delta' (var 0)) (fun _ => vvar0)) ->
  (forall G rho' delta', gty_rel (A :: G) A A rho' delta') ->
  (forall l rho' delta' D, cereg rho' -> wf_ctx [] (A :: D) ->
    gl l A rho' delta' (A :: D) A (var 0) (fun _ => vvar0)) ->
  genv phi Gamma Delta tau rho delta ->
  genv phi (A :: Gamma) (A :: Delta) (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
    (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta).
Proof.
  intros ER EA WA RA CA TA GA Hg; pose proof Hg as (_ & HG & HD & Gr & _).
  assert (Wc : wf_ctx [] (A :: Delta)) by exact (C_cons _ _ _ HD (WA _ _ HD)).
  assert (Hxi : ren_ok S (dctx dvar Delta) (A :: Delta)) by (rewrite dctx_id; exact (ren_ok_shift _ _)).
  pose proof (genv_later dvar S _ _ _ _ _ _ _ Hg Hxi Wc) as Hg1.
  pose proof (cereg_ren S _ (cereg_shift dvar _ Gr)) as G1.
  pose proof (in_here Delta A) as Hv; rewrite ER in Hv.
  apply (genv_cons _ _ _ _ _ _ _ _ _ 0 Hg1 (WA _ _ HG) (RA _ _ G1)); rewrite EA.
  - exact (gtie_ccof _ _ _ _ _ (proj1 (cper_reg _ _ _ _ _ (RA _ (dcomp dvar delta) G1))) (CA _ _)
      (gtie_var _ _ _ A _ (dcomp dvar delta) G1 Hv (TA _ _ _))).
  - exact (GA _ _ _ _ G1 Wc).
Qed.

(** * A branch at a closed normal form *)

Lemma gl_branch_const phi Gamma Delta tau rho delta A C t v :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) C -> has_ty phi Gamma t A -> has_ty phi Gamma v (ty_subst1 t C) ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) C -> gsem_tm phi Gamma t A ->
  gsem_tm phi Gamma v (ty_subst1 t C) -> genv phi Gamma Delta tau rho delta ->
  tm_subst tau (tm_dsubst delta t) = t -> cper A rho delta (fun _ _ => RNf t) (ceval t rho delta) ->
  exists n, crb C (ccons (fun _ _ => RNf t) (cenv_shift dvar rho)) (dcomp dvar delta)
      (comp_shift dvar (ceval v rho delta)) n /\
    nf_of Delta (ty_subst1 t (ty_subst (up tau) (ty_dsubst delta C))) (tm_subst tau (tm_dsubst delta v)) n.
Proof.
  intros WA HC Tt Tv IA IC It Iv Hg Et Hx.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (gsem_ty_subst1 _ _ _ _ _ WA HC Tt IA IC It) as IT.
  destruct (gsem_tm_inst _ _ _ _ IT Iv _ _ _ _ Hg) as (l & Gv).
  destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
  pose proof (cereg_ccons _ _ Rx Gr) as Gx.
  destruct (genv_family_cper _ _ _ _ _ _ _ _ _ _ HC Hg Hx) as (k & C1).
  pose proof (cteq_sym _ _ _ _ _ _ _ Gx Gr C1) as C2.
  pose proof (creg_eval v _ delta Gr) as Rv.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gx C2) (genv_tm_cper _ _ _ _ _ _ _ _ Tv Hg)) as Pv.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gx C2 Pv Gv) as G.
  (* At the closure shifted to the identity stage. *)
  pose proof (cereg_shift dvar _ Gr) as Gs.
  pose proof (cereg_ccons _ _ Rx Gs) as Gx'.
  pose proof (ceenv_ccons _ _ _ _ (comp_eq_refl (fun _ _ => RNf t)) (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Ee.
  pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
  pose proof (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rv)) as Ev.
  pose proof (creg_shift dvar _ Rv) as Rv'.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gx Gx' Ee Sd Rv' Ev G) as G'.
  pose proof (cper_ext _ _ _ _ _ _ _ Gx' Ev Ev Rv' Rv' (cper_eenv _ _ _ _ _ _ _ Gx Gx' Ee Sd Pv)) as Pv'.
  destruct (cper_crb_self _ _ _ _ Gx' Pv') as (n & Hn).
  exists n; split; [exact Hn |].
  pose proof (gtie_ext _ _ _ _ _ Rv' Ev (genv_tm_tie _ _ _ _ _ _ _ _ Tv Hg)) as Hy.
  pose proof (gl_reify _ _ _ _ _ _ _ _ _ Gx' G' Hy Pv' Hn) as Nn.
  rewrite ty_inst_subst1, Et in Nn; exact Nn.
Qed.

(** * A branch at the scrutinee's motive *)

(** A scrutinee [x] the model relates to [t]: the branch [v] at [t], glued at the
    motive under [x], as the eliminator [c] the model relates to the branch. *)
Lemma gl_branch_scrut phi Gamma Delta tau rho delta A C x t v c :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) C -> has_ty phi Gamma x A -> has_ty phi Gamma t A ->
  has_ty phi Gamma v (ty_subst1 t C) -> gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) C ->
  gsem_tm phi Gamma t A -> gsem_tm phi Gamma v (ty_subst1 t C) -> genv phi Gamma Delta tau rho delta ->
  cper A rho delta (ceval x rho delta) (ceval t rho delta) ->
  (cper (ty_subst1 x C) rho delta (ceval v rho delta) (ceval v rho delta) ->
   cper (ty_subst1 x C) rho delta c (ceval v rho delta)) ->
  exists l, gl l (ty_subst1 x C) rho delta Delta
    (ty_subst1 (tm_subst tau (tm_dsubst delta t)) (ty_subst (up tau) (ty_dsubst delta C)))
    (tm_subst tau (tm_dsubst delta v)) c.
Proof.
  intros WA HC Tx Tt Tv IA IC It Iv Hg Hx Hc.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (cereg_ccons _ _ (creg_eval x _ delta Gr) Gr) as Gc.
  destruct (genv_family_lvl _ _ _ _ HC) as (k & Hk).
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gr Gc Gr (cteq_sym _ _ _ _ _ _ _ Gc Gr (Hk _ _ _ _ t _ Hg Hx))
    (Hk _ _ _ _ x _ Hg (genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg))) as CT.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gr CT) (genv_tm_cper _ _ _ _ _ _ _ _ Tv Hg)) as Pv.
  pose proof (gsem_ty_subst1 _ _ _ _ _ WA HC Tt IA IC It) as IT.
  destruct (gsem_tm_inst _ _ _ _ IT Iv _ _ _ _ Hg) as (l & Gv).
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr CT (cper_sym _ _ _ _ _ Gr (Hc Pv)) Gv) as G.
  rewrite ty_inst_subst1 in G; eexists; exact G.
Qed.

(** * Examples *)

(** The branch [true] at the constant [true], at the motive [bool], reads back to a
    normal form it is related to. *)
Example gl_branch_true (rho : cenv) : cereg rho -> exists n, nf_of [] TBool ttrue n.
Proof.
  intros Gr; pose proof (C_nil []) as Hc.
  assert (HB : wf_ty [] [TBool] TBool) by (apply W_bool; constructor; [exact Hc | apply W_bool, Hc]).
  assert (Tt : has_ty [] [] ttrue TBool) by (apply T_true, Hc).
  assert (Hx : cper TBool rho dvar (fun _ _ => RNf ttrue) (ceval ttrue rho dvar)).
  { apply cper_bool_const; [now left | exact Gr | exact (proj1 (cper_reg _ _ _ _ _ (cper_rnf ttrue rho dvar Gr))) |
      intros m s; right; exists ttrue; reflexivity | intros s; exists 0; intros m _; reflexivity]. }
  destruct (gl_branch_const [] [] [] var rho dvar TBool TBool ttrue ttrue (W_bool _ _ Hc) HB Tt Tt
    (gsem_W_bool _ _) (gsem_W_bool _ _) (gsem_T_true _ _) (gsem_T_true _ _) (genv_nil _ Gr) eq_refl Hx) as (n & _ & Hn).
  exists n; exact Hn.
Qed.
