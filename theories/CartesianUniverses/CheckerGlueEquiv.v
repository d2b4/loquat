(** The equivalence of a Glue closure related to a Glue type, for C4's
    checker, which checks [glue a t u] by comparing [u] with the type's
    equivalence applied to [t], under [a]. The type's equivalence is
    syntax, while the checker holds only the closure's, a value: at a
    stage where the type's cofibration holds, the model's Glue clause
    relates the type's equivalence, at its context's environment moved
    to the stage, to the closure's ([crel_glue_equiv], by
    NbeKanGlueClauses.v's [teq_glue_glue_inv]), and so the equivalence's
    instance, at the instance's own environment, by the fundamental
    lemma there (GluingEnvStage.v's [cenv_per_stage],
    [crel_glue_equiv_at]). So the type's function applied to a term
    typed at the fiber is related at the closure's base to the
    closure's function applied to the term's value ([glue_fun_val],
    [glue_fun_cper_at]), and a term typed at the base is equal to it
    exactly when it reads back alike ([glue_fun_read_at]), as
    CheckerPlam.v's [path_end_read] compares a path's ends. Under
    hypotheses that entail the type's cofibration that holds on every
    solved face ([glue_fun_eq]), both sides read back there
    ([glue_fun_reads]), and the comparison is decided by the readings
    ([glue_fun_face_dec], [glue_fun_dec]). Part (e3d3d3d2) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerPlam.v's
    [path_end_read] and [end_read_dec], and GluingTieEval.v's
    [gtie_eval] for the environment of a context at a stage.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws FacesCanon.
From Loquat.CartesianUniverses Require Import GluingEnvStage NbeSemComplete NbeElPrem NbeKanGlueClauses Presupposition
  CheckerCtx CheckerHead CheckerConvFaces CheckerPointed CheckerTmConv CheckerPlam CheckerGlueParts GluingEnvModel
  CheckerCases CheckerShift FaceDecision.
Import ListNotations.

(** The equivalence of a Glue closure, at a stage where the type's
    cofibration holds, related to the type's equivalence there, at the
    environment of the type's context moved to the stage. *)
Theorem crel_glue_equiv Gamma T c X f B A rho delta m a' T' f' B' rho' delta' s : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  cper (equiv X B) (cenv_shift s (cenv_id Gamma)) (dcomp s dvar)
    (ceval f (cenv_shift s (cenv_id Gamma)) (dcomp s dvar)) (ceval f' (cenv_shift s rho') (dcomp s delta')).
Proof.
  intros HC E Nc Ew Hd Hs; destruct (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew) as (Gr & l & H).
  destruct (H (fun k => k)) as (R & D0).
  pose proof (decide_not_entails _ _ Nc) as Hc; rewrite <- (csubst_id c) in Hc.
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hd D0) as (_ & _ & HF).
  assert (Hcs : decide [] (csubst (dcomp s dvar) c) = true)
    by (apply (proj2 (decide_stage_sat _ _ _)); rewrite csubst_id; exact Hs).
  destruct (HF s Hcs) as (RE & DE & Rf).
  pose proof (cereg_shift s _ (cereg_cenv_ctx Gamma (fun k => k))) as G1.
  pose proof (cereg_shift s _ (cereg_ren (fun k => k) _ Gr)) as G2.
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G1 G2 DE)) in Rf.
  refine (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ (cereg_shift _ _ Gr)) _ Rf).
  exact (comp_eq_eval _ _ _ _ _ (ceenv_shift _ _ _ (ceenv_ren_id _)) (seq_refl _)).
Qed.

(** So the instance of the type's equivalence at the stage, at the
    environment of the type's context's instance, is related to the
    closure's equivalence there, by the fundamental lemma at the
    instance, whose environment is related to the one moved to the
    stage (GluingEnvStage.v's [cenv_per_stage]). *)
Theorem crel_glue_equiv_at Gamma T c X f B A rho delta m a' T' f' B' rho' delta' s : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  cper (equiv (ty_dsubst s X) (ty_dsubst s B)) (cenv_id (dctx s Gamma)) dvar
    (ceval (tm_dsubst s f) (cenv_id (dctx s Gamma)) dvar) (ceval f' (cenv_shift s rho') (dcomp s delta')).
Proof.
  intros HC E Nc Ew Hd Hs; pose proof (crel_glue_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew Hd Hs) as Rf.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; pose proof (wf_ty_wf_ctx _ _ _ W) as HG.
  destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  pose proof (has_ty_inst _ _ _ _ _ Hf (Instances.sat_cons _ _ _ (Instances.sat_nil s) (sat_entails_nil _ _ Hs))) as Hf0.
  rewrite ty_dsubst_equiv in Hf0.
  pose proof (cereg_cenv_ctx (dctx s Gamma) (fun k => k)) as Ga.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Gamma (fun k => k))) as Gc.
  pose proof (csub_per_cenv _ _ _ _ Ga Gc (fun k => k) (cenv_per_stage s Gamma HG (fun k => k))) as P.
  pose proof (proj2 (csem_of_has _ _ _ Hf0) _ _ _ _ _ (Instances.sat_nil dvar) Ga Gc P) as Q.
  change (fun k : nat => var ((fun k0 : nat => k0) k)) with var in Q; rewrite ty_subst_id, tm_subst_id in Q.
  destruct (csem_of_wf _ _ (has_ty_wf_ty _ _ _ _ Hf0)) as (_ & lW & Hl).
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) Ga Gc P) as DT.
  change (fun k : nat => var ((fun k0 : nat => k0) k)) with var in DT; rewrite !ty_subst_id in DT.
  pose proof (cper_eenv _ _ _ _ _ _ _ Gc Gc (ceenv_refl _) (dcomp_id_r s) Rf) as Rf1.
  apply (cper_l_eq _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (dcomp_id_r s))) in Rf1.
  apply (cper_l_sim _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) (csim_dsubst _ _ _)) in Rf1.
  apply (proj2 (cper_ty_dsubst_seq (equiv X B) s _ dvar s _ _ Gc (dcomp_id_l s))) in Rf1; rewrite ty_dsubst_equiv in Rf1.
  exact (cper_trans _ _ _ _ _ _ Ga Q (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Ga Gc DT) Rf1)).
Qed.

(** * The equivalence's function applied, read back *)

(** The closure's function, at the environment [ρ'] and stage [δ'],
    applied to the value of [t] at the closures [D]. *)
Definition glue_fun_val D f' rho' delta' t : comp :=
  capp (cfst (ceval f' rho' delta')) (ceval t (senv D (fun k => k)) dvar).

(** At a stage where the type's cofibration holds, the type's
    equivalence's function applied to a term typed at the fiber, at the
    closures moved to the stage, is related at the closure's base there
    to the closure's function applied to the term's value. *)
Theorem glue_fun_cper_at Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' s t :
  crel_ctx (dctx s Gamma) (map (clo_at s) D) -> crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c -> has_ty [] (dctx s Gamma) t (ty_dsubst s X) ->
  crel_ty (dctx s Gamma) (ty_dsubst s B) (B', cenv_shift s rho', dcomp s delta') /\
  cper B' (cenv_shift s rho') (dcomp s delta')
    (ceval (app (equiv_fun (tm_dsubst s f)) t) (senv (map (clo_at s) D) (fun k => k)) dvar)
    (glue_fun_val (map (clo_at s) D) f' (cenv_shift s rho') (dcomp s delta') t).
Proof.
  intros HD HC E Nc Ew Hd Hs Ht.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (HB & _ & Hf).
  pose proof (crel_ty_at s _ _ _ _ _ HB (proj1 (crel_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew Hd))) as CB.
  split; [exact CB |].
  pose proof (has_ty_inst _ _ _ _ _ Hf (Instances.sat_cons _ _ _ (Instances.sat_nil s) (sat_entails_nil _ _ Hs))) as Hf0.
  rewrite ty_dsubst_equiv in Hf0.
  destruct (crel_ty_id _ _ _ _ _ CB) as (Gr & l & E1).
  pose proof (cereg_cenv_ctx (dctx s Gamma) (fun k => k)) as GL.
  pose proof (cereg_senv_reg _ (crel_ctx_reg _ _ HD) (fun k => k)) as GD.
  pose proof (crel_has _ _ _ _ Hf0 HD (fun k => k)) as Hfv.
  pose proof (crel_has _ _ _ _ Ht HD (fun k => k)) as Htv.
  pose proof (crel_glue_equiv_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew Hd Hs) as Heq.
  pose proof (cper_trans _ _ _ _ _ _ GL (cper_sym _ _ _ _ _ GL Hfv) Heq) as F1.
  pose proof (cper_trans _ _ _ _ _ _ GL (cper_sym _ _ _ _ _ GL Htv) Htv) as T1.
  pose proof (cper_equiv_app _ _ _ _ _ _ _ _ GL F1 T1) as A1.
  assert (Cx : ccof (capp (cfst (ceval (tm_dsubst s f) (senv (map (clo_at s) D) (fun k => k)) dvar))
      (ceval t (senv (map (clo_at s) D) (fun k => k)) dvar))
    (ceval (app (equiv_fun (tm_dsubst s f)) t) (senv (map (clo_at s) D) (fun k => k)) dvar)).
  { refine (ccof_sym _ _ (ccof_trans _ _ _ (ccof_eval_app _ _ _ _ GD) _)).
    apply ccof_app; [apply creg_eval, GD | apply creg_fst, creg_eval, GD | apply creg_eval, GD | apply creg_eval, GD
      | apply ccof_eval_fst, GD | apply ccof_refl]. }
  apply (cper_l_ccof _ _ _ _ _ _ GL (creg_eval _ _ _ GD) Cx) in A1.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GL Gr E1) A1).
Qed.

(** So a term typed at the base is equal there to the equivalence's
    function applied to the term exactly when it reads back as the
    closure's function applied to the term's value does. *)
Theorem glue_fun_read_at Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' s t u :
  crel_ctx (dctx s Gamma) (map (clo_at s) D) -> crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  has_ty [] (dctx s Gamma) t (ty_dsubst s X) -> has_ty [] (dctx s Gamma) u (ty_dsubst s B) ->
  tm_eq [] (dctx s Gamma) (app (equiv_fun (tm_dsubst s f)) t) u (ty_dsubst s B) <->
  end_read (map (clo_at s) D) B' (cenv_shift s rho') (dcomp s delta') u
    (glue_fun_val (map (clo_at s) D) f' (cenv_shift s rho') (dcomp s delta') t).
Proof.
  intros HD HC E Nc Ew Hd Hs Ht Hu.
  destruct (glue_fun_cper_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd Hs Ht) as (CB & Hc).
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  pose proof (has_ty_inst _ _ _ _ _ Hf (Instances.sat_cons _ _ _ (Instances.sat_nil s) (sat_entails_nil _ _ Hs))) as Hf0.
  rewrite ty_dsubst_equiv in Hf0.
  unfold end_read; rewrite (crel_tm_eq_read _ _ _ _ _ _ (has_ty_equiv_app _ _ _ _ _ _ Hf0 Ht) Hu HD CB).
  destruct (crel_ty_id _ _ _ _ _ CB) as (Gr & l & E1).
  pose proof (cereg_cenv_ctx (dctx s Gamma) (fun k => k)) as GL.
  pose proof (cereg_senv_reg _ (crel_ctx_reg _ _ HD) (fun k => k)) as GD.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gr GL Gr (cteq_sym _ _ _ _ _ _ _ GL Gr E1) E1) as E2.
  destruct (cper_crb _ _ _ _ _ _ _ _ _ Gr Gr E2 Hc) as (w & Rx & Re).
  assert (Hm : forall c v, creg c -> crb B' (cenv_shift s rho') (dcomp s delta') c w ->
    crb B' (cenv_shift s rho') (dcomp s delta') c v -> v = w).
  { intros c0 v Gc R1 R2; exact (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Gc) R2 R1). }
  split; intros (v & Ru & Rv); exists v; split.
  - exact Rv.
  - rewrite (Hm _ _ (creg_eval _ _ _ GD) Rx Ru); exact Re.
  - rewrite (Hm _ v (creg_app _ _ (creg_fst _ (creg_eval _ _ _ Gr)) (creg_eval _ _ _ GD)) Re Rv); exact Rx.
  - exact Ru.
Qed.

(** And both read back at some fuel. *)
Theorem glue_fun_reads_at Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' s t u :
  crel_ctx (dctx s Gamma) (map (clo_at s) D) -> crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  has_ty [] (dctx s Gamma) t (ty_dsubst s X) -> has_ty [] (dctx s Gamma) u (ty_dsubst s B) ->
  cereg (cenv_shift s rho') /\ Forall clo_reg (map (clo_at s) D) /\
  (exists k v, tm_read k (map (clo_at s) D) (B', cenv_shift s rho', dcomp s delta') u = Some v) /\
  exists v, crb B' (cenv_shift s rho') (dcomp s delta') (glue_fun_val (map (clo_at s) D) f' (cenv_shift s rho') (dcomp s delta') t) v.
Proof.
  intros HD HC E Nc Ew Hd Hs Ht Hu.
  destruct (glue_fun_cper_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd Hs Ht) as (CB & Hc).
  destruct (crel_ty_id _ _ _ _ _ CB) as (Gr & l & E1).
  pose proof (cereg_cenv_ctx (dctx s Gamma) (fun k => k)) as GL.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gr GL Gr (cteq_sym _ _ _ _ _ _ _ GL Gr E1) E1) as E2.
  split; [exact Gr | split; [exact (crel_ctx_reg _ _ HD) | split]].
  - destruct (crel_tm_read _ _ _ _ _ Hu HD CB) as (v & (k & Ek) & _); exists k, v; exact Ek.
  - destruct (cper_crb _ _ _ _ _ _ _ _ _ Gr Gr E2 Hc) as (w & _ & Re); exists w; exact Re.
Qed.

(** * Face by face *)

(** On the face [F], if unification solves it, the term [u]'s instance
    at its unifier reads back, at the closures moved there, as the
    closure's function applied to the value of [t]'s instance. *)
Definition glue_fun_face D B' rho' delta' f' t u (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => end_read (map (clo_at theta) D) B' (cenv_shift theta rho') (dcomp theta delta') (tm_dsubst theta u)
      (glue_fun_val (map (clo_at theta) D) f' (cenv_shift theta rho') (dcomp theta delta') (tm_dsubst theta t))
  | None => True
  end.

(** Under hypotheses that entail the type's cofibration, a term typed
    at the base is equal to the equivalence's function applied to a
    term typed at the fiber exactly when, on every solved face, it
    reads back as the closure's function applied to the term's value. *)
Theorem glue_fun_eq psi Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' t u : ctx_of psi D Gamma ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma t X -> has_ty psi Gamma u B ->
  tm_eq psi Gamma (app (equiv_fun f) t) u B <-> Forall (glue_fun_face D B' rho' delta' f' t u) (choices (map nf psi)).
Proof.
  intros HG HC E Nc Ew Hd Hpc Ht Hu.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  assert (Le : cof_le psi [c]) by (intros x [<- | []]; exact Hpc).
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Le) as Hfp.
  rewrite (tm_eq_on_faces _ _ _ _ _ (has_ty_equiv_app _ _ _ _ _ _ Hfp Ht) Hu), !Forall_forall.
  assert (Hface : forall F, In F (choices (map nf psi)) ->
    face_tm Gamma B (app (equiv_fun f) t) u F <-> glue_fun_face D B' rho' delta' f' t u F).
  { intros F HF; pose proof (face_solve psi F HF) as Hfs; unfold face_tm, glue_fun_face.
    destruct (solve dvar F) as [theta |]; [| reflexivity].
    pose proof (proj1 Hfs) as Hsat.
    pose proof (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)) as Hsc.
    exact (glue_fun_read_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_cof_sat _ _ _ _ (proj1 HG) (proj2 HG) Hsat)
      HC E Nc Ew Hd Hsc (has_ty_inst _ _ _ _ _ Ht Hsat) (has_ty_inst _ _ _ _ _ Hu Hsat)). }
  split; intros H F HF; [apply (proj1 (Hface F HF)) | apply (proj2 (Hface F HF))]; exact (H F HF).
Qed.

(** On the face [F], if unification solves it, the closures and
    environments are regular and both sides read back at some fuel. *)
Definition glue_fun_face_reads D B' rho' delta' f' t u (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => cereg (cenv_shift theta rho') /\ Forall clo_reg (map (clo_at theta) D) /\
      (exists k v, tm_read k (map (clo_at theta) D) (B', cenv_shift theta rho', dcomp theta delta') (tm_dsubst theta u)
        = Some v) /\
      exists v, crb B' (cenv_shift theta rho') (dcomp theta delta')
        (glue_fun_val (map (clo_at theta) D) f' (cenv_shift theta rho') (dcomp theta delta') (tm_dsubst theta t)) v
  | None => True
  end.

(** Under the premises of [glue_fun_eq], both sides read back on every
    solved face. *)
Theorem glue_fun_reads psi Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' t u : ctx_of psi D Gamma ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma t X -> has_ty psi Gamma u B ->
  forall F, In F (choices (map nf psi)) -> glue_fun_face_reads D B' rho' delta' f' t u F.
Proof.
  intros HG HC E Nc Ew Hd Hpc Ht Hu F HF; pose proof (face_solve psi F HF) as Hfs; unfold glue_fun_face_reads.
  destruct (solve dvar F) as [theta |]; [| exact I].
  pose proof (proj1 Hfs) as Hsat.
  pose proof (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)) as Hsc.
  exact (glue_fun_reads_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_cof_sat _ _ _ _ (proj1 HG) (proj2 HG) Hsat)
    HC E Nc Ew Hd Hsc (has_ty_inst _ _ _ _ _ Ht Hsat) (has_ty_inst _ _ _ _ _ Hu Hsat)).
Qed.

(** Whether both sides read alike on the face [F], decided when both
    read back, by comparing the readings the searches find
    (CheckerPlam.v's [end_read_dec]). *)
Definition glue_fun_face_dec D B' rho' delta' f' t u F : glue_fun_face_reads D B' rho' delta' f' t u F ->
  {glue_fun_face D B' rho' delta' f' t u F} + {~ glue_fun_face D B' rho' delta' f' t u F}.
Proof.
  unfold glue_fun_face_reads, glue_fun_face; destruct (solve dvar F) as [theta |]; [| now left]; intros H.
  apply (end_read_dec _ _ _ _ _ _ (proj1 H) (proj1 (proj2 H))).
  - exact (creg_app _ _ (creg_fst _ (creg_eval _ _ _ (proj1 H))) (creg_eval _ _ _ (cereg_senv_reg _ (proj1 (proj2 H)) _))).
  - exact (proj1 (proj2 (proj2 H))).
  - exact (proj2 (proj2 (proj2 H))).
Defined. (* computes: a decider, run by reduction *)

(** Whether they read alike on every solved face, decided when both read
    back on each. *)
Definition glue_fun_dec psi D B' rho' delta' f' t u :
  (forall F, In F (choices (map nf psi)) -> glue_fun_face_reads D B' rho' delta' f' t u F) ->
  {Forall (glue_fun_face D B' rho' delta' f' t u) (choices (map nf psi))}
  + {~ Forall (glue_fun_face D B' rho' delta' f' t u) (choices (map nf psi))}.
Proof.
  intros H; apply Forall_in_dec; intros F HF; exact (glue_fun_face_dec _ _ _ _ _ _ _ _ (H F HF)).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** On a face that unification does not solve, [0 = 1], the two sides
    are taken to read alike, and that is decided without a reading. *)
Example glue_fun_face_unsolved D B' rho' delta' f' t u : glue_fun_face D B' rho' delta' f' t u [(d0, d1)].
Proof. exact I. Qed.

Example glue_fun_face_dec_unsolved D B' rho' delta' f' t u :
  if glue_fun_face_dec D B' rho' delta' f' t u [(d0, d1)] I then True else False.
Proof. exact I. Qed.
