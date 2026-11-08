(** The parts of a Glue closure read at a face's unifier, for C4's
    checker under hypotheses that entail the equations of a face that
    unification solves. The closure's instance at the unifier is read
    as under none (CheckerGlueHead.v's [read_glue_pointed]); the type is
    equal under the hypotheses to the Glue type its instance is equal
    to, whose base is related under the hypotheses to the closure's
    (CheckerPointed.v's [crel_ty_cof_unifier]), and whose fiber is
    related, under hypotheses that entail its cofibration, to the
    closure's ([glue_parts_pointed]). A context's closures moved to the
    unifier are related to it under hypotheses that entail the face's
    equations ([ctx_of_later]), since every stage that makes them hold
    factors through the unifier ([dctx_later]); so the comparisons of
    CheckerGlueEquiv.v and CheckerGlueEquivEq.v, made at the instance's
    context, hold under such hypotheses at the context itself, face by
    face at the moved closures ([glue_fun_eq_pointed],
    [glue_equiv_eq_pointed]), and both sides read back there
    ([glue_fun_reads_pointed], [glue_equiv_reads_pointed]). Part
    (e3d3d3d4a) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerPlamPointed.v's
    [plam_parts_pointed], CheckerGlueEquiv.v's [glue_fun_eq] and
    CheckerGlueEquivEq.v's [glue_equiv_eq].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel Presupposition CheckerCtx CheckerHead CheckerConvFaces CheckerCtxCof
  CheckerCases CheckerShift CheckerPointed CheckerPlam CheckerGlueParts CheckerGlueEquiv CheckerGlueEquivEq.
Import ListNotations.

Section Unifier.

(** Hypotheses that entail the equations of a face that unification
    solves. *)
Variables (phi : list cof) (F : list eqn) (theta : nat -> dim).
Hypothesis HF : In F (choices (map nf phi)).
Hypothesis Hs : solve dvar F = Some theta.
Hypothesis He : forall e, In e F -> entails phi (eqc e).

(** * Closures moved to the unifier *)

(** At a stage that makes the hypotheses hold, a context's instance at
    the unifier is the context's own instance. *)
Lemma dctx_later s Gamma : Instances.sat s phi -> dctx s (dctx theta Gamma) = dctx s Gamma.
Proof.
  intros Hsat; rewrite dctx_comp; apply map_ext; intros X; apply ty_dsubst_ext.
  exact (pointed_later _ _ _ _ HF Hs He Hsat).
Qed.

(** So a closure related face by face to a type at the context's
    instance, under hypotheses that entail these, is related to it at
    the context itself. *)
Theorem crel_ty_cof_later psi Gamma X C : cof_le psi phi -> crel_ty_cof psi (dctx theta Gamma) X C ->
  crel_ty_cof psi Gamma X C.
Proof.
  intros Le (Gr & H); split; [exact Gr |]; rewrite Forall_forall in H |- *; intros F' HF'.
  specialize (H F' HF'); pose proof (face_solve psi F' HF') as Hf; unfold crel_face in H |- *.
  destruct (solve dvar F') as [s |]; [| exact I].
  rewrite (dctx_later s Gamma (sat_cof_le _ _ _ Le (proj1 Hf))) in H; exact H.
Qed.

(** And a context's closures moved to the unifier are related to it
    under such hypotheses. *)
Theorem ctx_of_later psi D Gamma : cof_le psi phi -> ctx_of phi D Gamma -> ctx_of psi (map (clo_at theta) D) Gamma.
Proof.
  intros Le HG; pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as (HG0 & HD0).
  split; [exact (proj1 judg_cof_le _ _ (proj1 HG) _ Le) |].
  split; [rewrite (proj1 HD0); apply length_map | split; [exact (proj1 (proj2 HD0)) |]].
  apply Forall_forall; intros F' HF'; pose proof (face_solve psi F' HF') as Hf; unfold crel_ctx_face.
  destruct (solve dvar F') as [s |]; [| exact I].
  rewrite <- (dctx_later s Gamma (sat_cof_le _ _ _ Le (proj1 Hf))).
  exact (crel_ctx_cof_sat [] _ _ s HG0 HD0 (Instances.sat_nil s)).
Qed.

(** * The parts of a Glue closure at the unifier *)

(** A closure related under the hypotheses to a type, whose instance at
    the unifier unfolds at a fuel to a Glue closure whose cofibration
    does not hold at its stage, every type related to the instance being
    equal to a Glue type whose cofibration does not hold: the type is
    equal under the hypotheses to such a Glue type that its instance is
    equal to, whose base is related to the closure's and whose
    cofibration is equivalent to the closure's, and whose fiber is
    related to the closure's under hypotheses that entail its
    cofibration. *)
Theorem glue_parts_pointed D A rho delta Gamma T m a' T' f' B' rho' delta' :
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 ->
    exists c X f B, ~ entails [] c /\ ty_eq [] Gamma0 T0 (TGlue c X f B)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false ->
  exists c X f B, ~ entails [] c /\
    crel_ty (dctx theta Gamma) (ty_dsubst theta T) (A, cenv_shift theta rho, dcomp theta delta) /\
    ty_eq [] (dctx theta Gamma) (TGlue c X f B) (ty_dsubst theta T) /\ ty_eq phi Gamma (TGlue c X f B) T /\
    ty_of phi Gamma (B', rho', delta') B /\ entails [c] (csubst delta' a') /\ entails [csubst delta' a'] c /\
    forall psi, cof_le psi phi -> entails psi c -> ty_of psi Gamma (T', rho', delta') X.
Proof.
  intros HG HT Hh Ew Hd; pose proof (pointed_unifier _ _ _ HF Hs He) as Hun.
  pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
  destruct (Hh _ _ HG0 HT0) as (c & X & f & B & Nc & E0); pose proof (TE_sym _ _ _ _ E0) as E0'.
  pose proof (crel_ty_of_cof_nil _ _ _ (proj2 HT0)) as HC0.
  destruct (crel_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC0 E0' Nc Ew Hd) as (CB & H1 & H2).
  pose proof (TE_sym _ _ _ _ (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (proj1 HT) Hun)
    (ty_eq_unifier _ _ _ _ _ Hun (proj1 HG) E0))) as E.
  destruct (wf_glue_inv _ _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as (HB & HX & _).
  destruct (wf_glue_inv _ _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E0))) as (HB0 & _ & _).
  exists c, X, f, B; split; [exact Nc | split; [exact HC0 | split; [exact E0' | split; [exact E | split]]]].
  - exact (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (B', rho', delta') (proj1 CB) (proj1 HG) HB0 CB).
  - split; [exact H1 | split; [exact H2 |]]; intros psi Le Hpc; split.
    + assert (Le' : cof_le psi (c :: phi)) by (intros x [<- | Hx]; [exact Hpc | exact (Le x Hx)]).
      exact (proj1 (proj2 judg_cof_le) _ _ _ HX _ Le').
    + exact (crel_ty_cof_later _ _ _ _ Le (crel_glue_fiber psi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC0 E0' Nc Ew Hd Hpc)).
Qed.

(** * The comparisons at the moved closures *)

(** Under hypotheses that entail the face's equations and the Glue
    type's cofibration, a term typed at the base is equal to the
    equivalence's function applied to a term typed at the fiber exactly
    when, on every solved face, it reads back at the moved closures as
    the closure's function applied to the term's value, as
    CheckerGlueEquiv.v's [glue_fun_eq] says at the instance's
    context. *)
Theorem glue_fun_eq_pointed psi Gamma D T0 c X f B A rho delta m a' T' f' B' rho' delta' t u :
  cof_le psi phi -> ctx_of phi D Gamma -> wf_ty phi Gamma (TGlue c X f B) ->
  crel_ty (dctx theta Gamma) T0 (A, rho, delta) -> ty_eq [] (dctx theta Gamma) (TGlue c X f B) T0 -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma t X -> has_ty psi Gamma u B ->
  tm_eq psi Gamma (app (equiv_fun f) t) u B <->
  Forall (read_face (map (clo_at theta) D) B' rho' delta' u (glue_fun_at (map (clo_at theta) D) f' rho' delta' t))
    (choices (map nf psi)).
Proof.
  intros Le HG W HC E Nc Ew Hd Hpc Ht Hu; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  assert (Le' : cof_le psi (c :: phi)) by (intros x [<- | Hx]; [exact Hpc | exact (Le x Hx)]).
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Le') as Hfp.
  apply (read_faces_eq _ _ _ _ _ _ _ _ _ _ (ctx_of_later _ _ _ Le HG) (has_ty_equiv_app _ _ _ _ _ _ Hfp Ht) Hu).
  intros s Hsat HD; pose proof (dctx_later s Gamma (sat_cof_le _ _ _ Le Hsat)) as EG.
  pose proof (has_ty_inst _ _ _ _ _ Ht Hsat) as Hts; pose proof (has_ty_inst _ _ _ _ _ Hu Hsat) as Hus.
  rewrite <- EG in HD, Hts, Hus |- *.
  exact (glue_fun_read_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd
    (entails_sound _ _ Hpc s (proj1 (instances_sat_iff s psi) Hsat)) Hts Hus).
Qed.

(** Under the same premises, both sides read back on every solved
    face. *)
Theorem glue_fun_reads_pointed psi Gamma D T0 c X f B A rho delta m a' T' f' B' rho' delta' t u :
  cof_le psi phi -> ctx_of phi D Gamma ->
  crel_ty (dctx theta Gamma) T0 (A, rho, delta) -> ty_eq [] (dctx theta Gamma) (TGlue c X f B) T0 -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma t X -> has_ty psi Gamma u B ->
  forall F', In F' (choices (map nf psi)) ->
    read_face_reads (map (clo_at theta) D) B' rho' delta' u (glue_fun_at (map (clo_at theta) D) f' rho' delta' t) F'.
Proof.
  intros Le HG HC E Nc Ew Hd Hpc Ht Hu; apply (read_faces_reads _ _ _ _ _ _ _ _ (ctx_of_later _ _ _ Le HG)).
  intros s Hsat HD; pose proof (dctx_later s Gamma (sat_cof_le _ _ _ Le Hsat)) as EG.
  pose proof (has_ty_inst _ _ _ _ _ Ht Hsat) as Hts; pose proof (has_ty_inst _ _ _ _ _ Hu Hsat) as Hus.
  rewrite <- EG in HD, Hts, Hus.
  destruct (glue_fun_cper_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd
    (entails_sound _ _ Hpc s (proj1 (instances_sat_iff s psi) Hsat)) Hts) as (CB & Hc).
  exact (end_reads_cper _ _ _ _ _ _ _ _ _ HD CB Hus Hc).
Qed.

(** A term typed at the equivalence type is equal to the type's
    equivalence exactly when, on every solved face, it reads back at the
    moved closures as the closure's equivalence does, as
    CheckerGlueEquivEq.v's [glue_equiv_eq] says at the instance's
    context. *)
Theorem glue_equiv_eq_pointed psi Gamma D T0 c X f B A rho delta m a' T' f' B' rho' delta' g :
  cof_le psi phi -> ctx_of phi D Gamma -> wf_ty phi Gamma (TGlue c X f B) ->
  crel_ty (dctx theta Gamma) T0 (A, rho, delta) -> ty_eq [] (dctx theta Gamma) (TGlue c X f B) T0 -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma g (equiv X B) ->
  tm_eq psi Gamma f g (equiv X B) <->
  Forall (read_face (map (clo_at theta) D) (equiv T' B') rho' delta' g (glue_equiv_at f' rho' delta'))
    (choices (map nf psi)).
Proof.
  intros Le HG W HC E Nc Ew Hd Hpc Hg; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  assert (Le' : cof_le psi (c :: phi)) by (intros x [<- | Hx]; [exact Hpc | exact (Le x Hx)]).
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Le') as Hfp.
  apply (read_faces_eq _ _ _ _ _ _ _ _ _ _ (ctx_of_later _ _ _ Le HG) Hfp Hg); intros s Hsat HD.
  pose proof (dctx_later s Gamma (sat_cof_le _ _ _ Le Hsat)) as EG.
  pose proof (has_ty_inst _ _ _ _ _ Hg Hsat) as Hgi; rewrite <- EG in HD, Hgi |- *.
  rewrite ty_dsubst_equiv in Hgi |- *.
  exact (glue_equiv_read_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd
    (entails_sound _ _ Hpc s (proj1 (instances_sat_iff s psi) Hsat)) Hgi).
Qed.

(** Under the same premises, both sides read back on every solved
    face. *)
Theorem glue_equiv_reads_pointed psi Gamma D T0 c X f B A rho delta m a' T' f' B' rho' delta' g :
  cof_le psi phi -> ctx_of phi D Gamma ->
  crel_ty (dctx theta Gamma) T0 (A, rho, delta) -> ty_eq [] (dctx theta Gamma) (TGlue c X f B) T0 -> ~ entails [] c ->
  cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') -> decide [] (csubst delta' a') = false -> entails psi c ->
  has_ty psi Gamma g (equiv X B) ->
  forall F', In F' (choices (map nf psi)) ->
    read_face_reads (map (clo_at theta) D) (equiv T' B') rho' delta' g (glue_equiv_at f' rho' delta') F'.
Proof.
  intros Le HG HC E Nc Ew Hd Hpc Hg; apply (read_faces_reads _ _ _ _ _ _ _ _ (ctx_of_later _ _ _ Le HG)).
  intros s Hsat HD; pose proof (dctx_later s Gamma (sat_cof_le _ _ _ Le Hsat)) as EG.
  pose proof (has_ty_inst _ _ _ _ _ Hg Hsat) as Hgi; rewrite <- EG in HD, Hgi; rewrite ty_dsubst_equiv in Hgi.
  destruct (glue_equiv_cper_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HC E Nc Ew Hd
    (entails_sound _ _ Hpc s (proj1 (instances_sat_iff s psi) Hsat))) as (CE & Hc).
  exact (end_reads_cper _ _ _ _ _ _ _ _ _ HD CE Hgi Hc).
Qed.

End Unifier.
