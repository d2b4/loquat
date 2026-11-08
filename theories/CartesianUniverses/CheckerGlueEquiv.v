(** The equivalence of a Glue closure applied, for C4's checker, which
    checks [glue a t u] by comparing [u] with the type's equivalence
    applied to [t], under [a]. The type's equivalence is syntax, while
    the checker holds only the closure's, a value: at a stage where the
    type's cofibration holds, the two are related (CheckerGlueParts.v's
    [crel_glue_equiv_at]). So the type's function applied to a term
    typed at the fiber is related at the closure's base to the
    closure's function applied to the term's value ([glue_fun_val],
    [glue_fun_cper_at]), and a term typed at the base is equal to it
    exactly when it reads back alike ([glue_fun_read_at]), by
    CheckerPlam.v's [end_read_cper], as [path_end_read] compares a
    path's ends. Under hypotheses that entail the type's cofibration,
    that holds on every solved face ([glue_fun_eq]), both sides read
    back there ([glue_fun_reads]), and the comparison is decided by the
    readings. A term compared with a value given at each face's unifier
    by their readings there is stated once, for any value: the
    comparison ([read_face], [read_faces_eq]), that both sides read
    back ([read_face_reads], [read_faces_reads]) and the decision
    ([read_faces_dec]). Part (e3d3d3d2) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerPlam.v's
    [path_end_read] and [end_read_dec].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws FacesCanon.
From Loquat.CartesianUniverses Require Import NbeSemComplete Presupposition
  CheckerCtx CheckerHead CheckerConvFaces CheckerPointed CheckerTmConv CheckerPlam CheckerGlueParts GluingEnvModel
  CheckerCases CheckerShift FaceDecision.
Import ListNotations.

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
  rewrite <- (end_read_cper _ _ _ _ _ _ _ _ _ HD CB Hu (has_ty_equiv_app _ _ _ _ _ _ Hf0 Ht) Hc).
  split; apply E_sym.
Qed.

(** * Face by face *)

(** On the face [F], if unification solves it, the term [u]'s instance
    at its unifier reads back, at the closures moved there, as the value
    [c] gives at the unifier does. *)
Definition read_face D A rho delta u (c : (nat -> dim) -> comp) (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => end_read (map (clo_at theta) D) A (cenv_shift theta rho) (dcomp theta delta) (tm_dsubst theta u) (c theta)
  | None => True
  end.

(** On the face [F], if unification solves it, the closures, the
    environment and the value are regular, and both sides read back at
    some fuel. *)
Definition read_face_reads D A rho delta u (c : (nat -> dim) -> comp) (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => end_reads (map (clo_at theta) D) A (cenv_shift theta rho) (dcomp theta delta) (tm_dsubst theta u) (c theta)
  | None => True
  end.

(** Whether both sides read alike on the face [F], decided when both
    read back, by comparing the readings the searches find
    (CheckerPlam.v's [end_read_dec]). *)
Definition read_face_dec D A rho delta u c F : read_face_reads D A rho delta u c F ->
  {read_face D A rho delta u c F} + {~ read_face D A rho delta u c F}.
Proof.
  unfold read_face_reads, read_face; destruct (solve dvar F) as [theta |]; [| now left].
  intros (Gr & GD & Gc & X1 & X2); exact (end_read_dec _ _ _ _ _ _ Gr GD Gc X1 X2).
Defined. (* computes: a decider, run by reduction *)

(** Whether they read alike on every solved face, decided when both read
    back on each. *)
Definition read_faces_dec psi D A rho delta u c :
  (forall F, In F (choices (map nf psi)) -> read_face_reads D A rho delta u c F) ->
  {Forall (read_face D A rho delta u c) (choices (map nf psi))}
  + {~ Forall (read_face D A rho delta u c) (choices (map nf psi))}.
Proof.
  intros H; apply Forall_in_dec; intros F HF; exact (read_face_dec _ _ _ _ _ _ _ (H F HF)).
Defined. (* computes: a decider, run by reduction *)

(** Two terms typed under [ψ] are equal there exactly when they read
    alike on every solved face, if at each unifier satisfying [ψ] their
    instances are equal exactly when they read alike there. *)
Theorem read_faces_eq psi Gamma D T A rho delta x u c : ctx_of psi D Gamma ->
  has_ty psi Gamma x T -> has_ty psi Gamma u T ->
  (forall theta, Instances.sat theta psi -> crel_ctx (dctx theta Gamma) (map (clo_at theta) D) ->
    tm_eq [] (dctx theta Gamma) (tm_dsubst theta x) (tm_dsubst theta u) (ty_dsubst theta T) <->
    end_read (map (clo_at theta) D) A (cenv_shift theta rho) (dcomp theta delta) (tm_dsubst theta u) (c theta)) ->
  tm_eq psi Gamma x u T <-> Forall (read_face D A rho delta u c) (choices (map nf psi)).
Proof.
  intros HG Hx Hu H; rewrite (tm_eq_on_faces _ _ _ _ _ Hx Hu), !Forall_forall.
  assert (Hface : forall F, In F (choices (map nf psi)) -> face_tm Gamma T x u F <-> read_face D A rho delta u c F).
  { intros F HF; pose proof (face_solve psi F HF) as Hfs; unfold face_tm, read_face.
    destruct (solve dvar F) as [theta |]; [| reflexivity].
    exact (H theta (proj1 Hfs) (crel_ctx_cof_sat _ _ _ _ (proj1 HG) (proj2 HG) (proj1 Hfs))). }
  split; intros H' F HF; [apply (proj1 (Hface F HF)) | apply (proj2 (Hface F HF))]; exact (H' F HF).
Qed.

(** Both sides read back on every solved face, if they do at each
    unifier satisfying [ψ]. *)
Theorem read_faces_reads psi Gamma D A rho delta u c : ctx_of psi D Gamma ->
  (forall theta, Instances.sat theta psi -> crel_ctx (dctx theta Gamma) (map (clo_at theta) D) ->
    end_reads (map (clo_at theta) D) A (cenv_shift theta rho) (dcomp theta delta) (tm_dsubst theta u) (c theta)) ->
  forall F, In F (choices (map nf psi)) -> read_face_reads D A rho delta u c F.
Proof.
  intros HG H F HF; pose proof (face_solve psi F HF) as Hfs; unfold read_face_reads.
  destruct (solve dvar F) as [theta |]; [| exact I].
  exact (H theta (proj1 Hfs) (crel_ctx_cof_sat _ _ _ _ (proj1 HG) (proj2 HG) (proj1 Hfs))).
Qed.

(** The closure's function applied to [t], at a unifier. *)
Definition glue_fun_at D f' rho' delta' t theta : comp :=
  glue_fun_val (map (clo_at theta) D) f' (cenv_shift theta rho') (dcomp theta delta') (tm_dsubst theta t).

(** Under hypotheses that entail the type's cofibration, a term typed
    at the base is equal to the equivalence's function applied to a
    term typed at the fiber exactly when, on every solved face, it
    reads back as the closure's function applied to the term's value. *)
Theorem glue_fun_eq psi Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' t u : ctx_of psi D Gamma ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma t X -> has_ty psi Gamma u B ->
  tm_eq psi Gamma (app (equiv_fun f) t) u B <->
  Forall (read_face D B' rho' delta' u (glue_fun_at D f' rho' delta' t)) (choices (map nf psi)).
Proof.
  intros HG HC E Nc Ew Hd Hpc Ht Hu.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  assert (Le : cof_le psi [c]) by (intros x [<- | []]; exact Hpc).
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Le) as Hfp.
  apply (read_faces_eq _ _ _ _ _ _ _ _ _ _ HG (has_ty_equiv_app _ _ _ _ _ _ Hfp Ht) Hu); intros theta Hsat HD.
  exact (glue_fun_read_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd
    (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)) (has_ty_inst _ _ _ _ _ Ht Hsat)
    (has_ty_inst _ _ _ _ _ Hu Hsat)).
Qed.

(** Under the premises of [glue_fun_eq], both sides read back on every
    solved face. *)
Theorem glue_fun_reads psi Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' t u : ctx_of psi D Gamma ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma t X -> has_ty psi Gamma u B ->
  forall F, In F (choices (map nf psi)) -> read_face_reads D B' rho' delta' u (glue_fun_at D f' rho' delta' t) F.
Proof.
  intros HG HC E Nc Ew Hd Hpc Ht Hu; apply (read_faces_reads _ _ _ _ _ _ _ _ HG); intros theta Hsat HD.
  destruct (glue_fun_cper_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd
    (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)) (has_ty_inst _ _ _ _ _ Ht Hsat)) as (CB & Hc).
  exact (end_reads_cper _ _ _ _ _ _ _ _ _ HD CB (has_ty_inst _ _ _ _ _ Hu Hsat) Hc).
Qed.

(** * Examples *)

(** On a face that unification does not solve, [0 = 1], the two sides
    are taken to read alike, and that is decided without a reading. *)
Example read_face_unsolved D A rho delta u c : read_face D A rho delta u c [(d0, d1)].
Proof. exact I. Qed.

Example read_face_dec_unsolved D A rho delta u c :
  if read_face_dec D A rho delta u c [(d0, d1)] I then True else False.
Proof. exact I. Qed.
