(** The equivalence of a Glue closure compared with a term, for C4's
    checker, which infers [unglue a f g] by comparing [f] with the
    equivalence of [g]'s type, under [a]. The checker holds only the
    closure's equivalence, a value: at a stage where the type's
    cofibration holds, the closure's equivalence type is related to the
    type's (CheckerGlueParts.v's [crel_glue_equiv_ty]), and the type's
    equivalence to the closure's ([crel_glue_equiv_at]), so a term
    typed at the equivalence type is equal to the type's equivalence
    exactly when it reads back as the closure's does
    ([glue_equiv_read_at], by CheckerPlam.v's [end_read_cper]). Under
    hypotheses that entail the type's cofibration that holds on every
    solved face ([glue_equiv_eq]), both sides read back there
    ([glue_equiv_reads]), and CheckerGlueEquiv.v's [read_faces_dec]
    decides the comparison. Part (e3d3d3d2b) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerGlueEquiv.v's
    [glue_fun_read_at] and [glue_fun_eq].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws FacesCanon.
From Loquat.CartesianUniverses Require Import NbeSemComplete Presupposition
  CheckerCtx CheckerHead CheckerConvFaces CheckerTmConv CheckerPlam CheckerGlueParts GluingEnvModel
  CheckerCases CheckerShift FaceDecision CheckerGlueEquiv.
Import ListNotations.

(** * At a stage where the cofibration holds *)

(** The type's equivalence, at the closures moved to the stage, is
    related at the closure's equivalence type there to the closure's
    equivalence, and the two equivalence types are related. *)
Theorem glue_equiv_cper_at Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' s :
  crel_ctx (dctx s Gamma) (map (clo_at s) D) -> crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  crel_ty (dctx s Gamma) (equiv (ty_dsubst s X) (ty_dsubst s B)) (equiv T' B', cenv_shift s rho', dcomp s delta') /\
  cper (equiv T' B') (cenv_shift s rho') (dcomp s delta')
    (ceval (tm_dsubst s f) (senv (map (clo_at s) D) (fun k => k)) dvar) (ceval f' (cenv_shift s rho') (dcomp s delta')).
Proof.
  intros HD HC E Nc Ew Hd Hs.
  pose proof (crel_glue_equiv_ty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew Hd Hs) as CE.
  split; [exact CE |].
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  pose proof (has_ty_inst _ _ _ _ _ Hf (Instances.sat_cons _ _ _ (Instances.sat_nil s) (sat_entails_nil _ _ Hs))) as Hf0.
  rewrite ty_dsubst_equiv in Hf0.
  destruct (crel_ty_id _ _ _ _ _ CE) as (Gr & l & E1).
  pose proof (cereg_cenv_ctx (dctx s Gamma) (fun k => k)) as GL.
  pose proof (crel_has _ _ _ _ Hf0 HD (fun k => k)) as Hfv.
  pose proof (crel_glue_equiv_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew Hd Hs) as Heq.
  pose proof (cper_trans _ _ _ _ _ _ GL (cper_sym _ _ _ _ _ GL Hfv) Heq) as F1.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GL Gr E1) F1).
Qed.

(** So a term typed at the equivalence type is equal there to the
    type's equivalence exactly when it reads back as the closure's
    equivalence does. *)
Theorem glue_equiv_read_at Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' s g :
  crel_ctx (dctx s Gamma) (map (clo_at s) D) -> crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  has_ty [] (dctx s Gamma) g (equiv (ty_dsubst s X) (ty_dsubst s B)) ->
  tm_eq [] (dctx s Gamma) (tm_dsubst s f) g (equiv (ty_dsubst s X) (ty_dsubst s B)) <->
  end_read (map (clo_at s) D) (equiv T' B') (cenv_shift s rho') (dcomp s delta') g
    (ceval f' (cenv_shift s rho') (dcomp s delta')).
Proof.
  intros HD HC E Nc Ew Hd Hs Hg.
  destruct (glue_equiv_cper_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd Hs) as (CE & Hc).
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  pose proof (has_ty_inst _ _ _ _ _ Hf (Instances.sat_cons _ _ _ (Instances.sat_nil s) (sat_entails_nil _ _ Hs))) as Hf0.
  rewrite ty_dsubst_equiv in Hf0.
  rewrite <- (end_read_cper _ _ _ _ _ _ _ _ _ HD CE Hg Hf0 Hc).
  split; apply E_sym.
Qed.

(** And both read back at some fuel. *)
Theorem glue_equiv_reads_at Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' s g :
  crel_ctx (dctx s Gamma) (map (clo_at s) D) -> crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  has_ty [] (dctx s Gamma) g (equiv (ty_dsubst s X) (ty_dsubst s B)) ->
  cereg (cenv_shift s rho') /\ Forall clo_reg (map (clo_at s) D) /\ creg (ceval f' (cenv_shift s rho') (dcomp s delta')) /\
  (exists k v, tm_read k (map (clo_at s) D) (equiv T' B', cenv_shift s rho', dcomp s delta') g = Some v) /\
  exists v, crb (equiv T' B') (cenv_shift s rho') (dcomp s delta') (ceval f' (cenv_shift s rho') (dcomp s delta')) v.
Proof.
  intros HD HC E Nc Ew Hd Hs Hg.
  destruct (glue_equiv_cper_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd Hs) as (CE & Hc).
  pose proof (proj1 (crel_ty_id _ _ _ _ _ CE)) as Gr.
  split; [exact Gr | split; [exact (crel_ctx_reg _ _ HD) | split; [exact (creg_eval _ _ _ Gr) | split]]].
  - destruct (crel_tm_read _ _ _ _ _ Hg HD CE) as (v & (k & Ek) & _); exists k, v; exact Ek.
  - destruct (crel_cper_crb _ _ _ _ _ _ _ CE Hc) as (w & _ & Re); exists w; exact Re.
Qed.

(** * Face by face *)

(** The closure's equivalence, at a unifier. *)
Definition glue_equiv_at f' rho' delta' theta : comp := ceval f' (cenv_shift theta rho') (dcomp theta delta').

(** Under hypotheses that entail the type's cofibration, a term typed
    at the equivalence type is equal to the type's equivalence exactly
    when, on every solved face, it reads back as the closure's
    equivalence does. *)
Theorem glue_equiv_eq psi Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' g : ctx_of psi D Gamma ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma g (equiv X B) ->
  tm_eq psi Gamma f g (equiv X B) <-> Forall (read_face D (equiv T' B') rho' delta' g (glue_equiv_at f' rho' delta'))
    (choices (map nf psi)).
Proof.
  intros HG HC E Nc Ew Hd Hpc Hg.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  assert (Le : cof_le psi [c]) by (intros x [<- | []]; exact Hpc).
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Le) as Hfp.
  rewrite (tm_eq_on_faces _ _ _ _ _ Hfp Hg), !Forall_forall.
  assert (Hface : forall F, In F (choices (map nf psi)) ->
    face_tm Gamma (equiv X B) f g F <-> read_face D (equiv T' B') rho' delta' g (glue_equiv_at f' rho' delta') F).
  { intros F HF; pose proof (face_solve psi F HF) as Hfs; unfold face_tm, read_face.
    destruct (solve dvar F) as [theta |]; [| reflexivity].
    pose proof (proj1 Hfs) as Hsat.
    pose proof (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)) as Hsc.
    pose proof (has_ty_inst _ _ _ _ _ Hg Hsat) as Hgi; rewrite ty_dsubst_equiv in Hgi |- *.
    exact (glue_equiv_read_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_cof_sat _ _ _ _ (proj1 HG) (proj2 HG) Hsat)
      HC E Nc Ew Hd Hsc Hgi). }
  split; intros H F HF; [apply (proj1 (Hface F HF)) | apply (proj2 (Hface F HF))]; exact (H F HF).
Qed.

(** Under the premises of [glue_equiv_eq], both sides read back on every
    solved face, so [read_faces_dec] decides the comparison. *)
Theorem glue_equiv_reads psi Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' g : ctx_of psi D Gamma ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma g (equiv X B) ->
  forall F, In F (choices (map nf psi)) -> read_face_reads D (equiv T' B') rho' delta' g (glue_equiv_at f' rho' delta') F.
Proof.
  intros HG HC E Nc Ew Hd Hpc Hg F HF; pose proof (face_solve psi F HF) as Hfs; unfold read_face_reads.
  destruct (solve dvar F) as [theta |]; [| exact I].
  pose proof (proj1 Hfs) as Hsat.
  pose proof (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)) as Hsc.
  pose proof (has_ty_inst _ _ _ _ _ Hg Hsat) as Hgi; rewrite ty_dsubst_equiv in Hgi.
  exact (glue_equiv_reads_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_cof_sat _ _ _ _ (proj1 HG) (proj2 HG) Hsat)
    HC E Nc Ew Hd Hsc Hgi).
Qed.
