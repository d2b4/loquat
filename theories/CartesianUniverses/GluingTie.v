(** The relation in C4's completeness model between a term under the
    environment of its context and a computation, at every later stage and
    renaming: [gtie Γ T u c] says that [u], read in the environment of [Γ], is
    related at [T] to [c]. Gluing relates a term to a computation only through
    their normal forms, which do not say that a family reads alike at the two,
    so a glued substitution extended by [u] and [c] needs this relation for
    each substituted type to read as its closure does ([nbety], GluingClauses.v).
    Here: the relation, its closure under later stages and renamings and under
    judgmental equality, and its laws at the eliminations; and the relation
    of a type to a closure ([gty_rel]), which decides the relation a clause
    reads. Parts (n4d1) and (n4d2c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, by the decision of 2026-11-05 in
    docs/process/decisions.md on how gluing supplies a type's reading. C1b's
    glue_env (CartesianPaths) holds its model's relation alike, within one
    environment; here it crosses from the environment of the context to the
    closure's.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundamentalEnv,
    CartesianUniverses.NbeSemComplete, CartesianUniverses.NbeGlueCodes,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.Renaming, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeFundamentalEnv.
From Loquat.CartesianUniverses Require Import NbeSemComplete NbeGlueCodes NbeRenLaws NbeSemPath NbeNeApp NbeSemDsubst Renaming.
Import ListNotations.

(** * The model at a context's environment *)

(** The relation at a context's environment moves along an equality of types. *)
Lemma cper_at_env_conv Gamma A B c c' : ty_eq [] Gamma A B ->
  cper A (cenv_id Gamma) dvar c c' -> cper B (cenv_id Gamma) dvar c c'.
Proof.
  intros H; destruct (cteq_at_env _ _ _ H) as (l & D).
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gr D)).
Qed.

(** * The relation *)

Definition gtie (Gamma : list ty) (T : ty) (u : tm) (c : comp) : Prop :=
  forall tau xi Delta, ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta ->
    cper (ty_ren xi (ty_dsubst tau T)) (cenv_id Delta) dvar
      (ceval (tm_ren xi (tm_dsubst tau u)) (cenv_id Delta) dvar) (cren xi (comp_shift tau c)).

(** At the identity. *)
Lemma gtie_id Gamma T u c : wf_ctx [] Gamma -> creg c -> gtie Gamma T u c ->
  cper T (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c.
Proof.
  intros HG Rc H.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  assert (Hi : ren_ok (fun k => k) (dctx dvar Gamma) Gamma).
  { rewrite dctx_id; intros n A Hn; rewrite ty_ren_id; exact Hn. }
  pose proof (H dvar _ Gamma Hi HG) as P.
  rewrite ty_ren_id, ty_dsubst_id, tm_ren_id, tm_dsubst_id in P.
  exact (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) (comp_eq_trans _ _ _ (comp_eq_ren_id _) (comp_eq_shift_dvar _ Rc))
    (creg_eval _ _ _ Gr) Rc P).
Qed.

(** At a later stage and renaming. *)
Lemma gtie_later tau0 xi0 Gamma Delta0 T u c : ren_ok xi0 (dctx tau0 Gamma) Delta0 -> creg c -> gtie Gamma T u c ->
  gtie Delta0 (ty_ren xi0 (ty_dsubst tau0 T)) (tm_ren xi0 (tm_dsubst tau0 u)) (cren xi0 (comp_shift tau0 c)).
Proof.
  intros H0 Rc H tau xi Delta Hxi HD.
  pose proof (ren_ok_dsubst tau _ _ _ H0) as H1; rewrite dctx_comp in H1.
  pose proof (H (dcomp tau tau0) (fun k => xi (xi0 k)) Delta (ren_ok_comp _ _ _ _ _ H1 Hxi) HD) as P.
  rewrite ty_dsubst_ren, tm_dsubst_ren, ty_ren_comp, tm_ren_comp, ty_dsubst_comp, tm_dsubst_comp.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) _ (creg_eval _ _ _ Gr)
    (creg_ren _ _ (creg_shift _ _ (creg_ren _ _ (creg_shift _ _ Rc)))) P).
  refine (comp_eq_trans _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_comp _ _ _))).
  apply comp_eq_ren, comp_eq_sym.
  exact (comp_eq_shift_comp _ _ _ Rc).
Qed.

(** A judgment at a later stage and renaming. *)
Lemma has_ty_later tau xi Gamma Delta t A : ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta -> has_ty [] Gamma t A ->
  has_ty [] Delta (tm_ren xi (tm_dsubst tau t)) (ty_ren xi (ty_dsubst tau A)).
Proof. intros Hxi HD H; exact (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst tau _ _ _ H)). Qed.

Lemma ty_eq_later tau xi Gamma Delta A B : ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta -> ty_eq [] Gamma A B ->
  ty_eq [] Delta (ty_ren xi (ty_dsubst tau A)) (ty_ren xi (ty_dsubst tau B)).
Proof. intros Hxi HD H; exact (ty_eq_ren _ _ _ _ _ _ Hxi HD (ty_eq_dsubst tau _ _ _ H)). Qed.

Lemma tm_eq_later tau xi Gamma Delta t u A : ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta -> tm_eq [] Gamma t u A ->
  tm_eq [] Delta (tm_ren xi (tm_dsubst tau t)) (tm_ren xi (tm_dsubst tau u)) (ty_ren xi (ty_dsubst tau A)).
Proof. intros Hxi HD H; exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD (tm_eq_dsubst tau _ _ _ _ H)). Qed.

(** Along judgmental equality. *)
Lemma gtie_conv Gamma T T' u u' c : ty_eq [] Gamma T T' -> tm_eq [] Gamma u u' T -> gtie Gamma T u c -> gtie Gamma T' u' c.
Proof.
  intros EX Eu H tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  refine (cper_at_env_conv _ _ _ _ _ (ty_eq_later _ _ _ _ _ _ Hxi HD EX) _).
  exact (cper_trans _ _ _ _ _ _ Gr (cper_sym _ _ _ _ _ Gr (csem_at_env _ _ _ _ (tm_eq_later _ _ _ _ _ _ _ Hxi HD Eu)))
    (H tau xi Delta Hxi HD)).
Qed.

(** * A type related to a closure *)

(** [T], read in the environment of each later context, is equal to the closure
    at that stage and renaming. *)
Definition gty_rel (Gamma : list ty) (T : ty) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall tau xi Delta, ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta ->
    exists l, cteq l (ty_ren xi (ty_dsubst tau T)) (cenv_id Delta) dvar
      A (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta).

(** A later stage and renaming of a later stage and renaming. *)
Lemma ceenv_ren_later xi tau xi0 tau0 rho : cereg rho ->
  ceenv (cenv_ren (fun n => xi (xi0 n)) (cenv_shift (dcomp tau tau0) rho))
    (cenv_ren xi (cenv_shift tau (cenv_ren xi0 (cenv_shift tau0 rho)))).
Proof.
  intros Gr k.
  refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (ceenv_ren_comp xi xi0 _ k)) _).
  exact (ceenv_ren _ _ _ (ceenv_ren_shift xi0 tau tau0 rho Gr) k).
Qed.

(** Along equal environments and stages. *)
Lemma gty_rel_eenv Gamma T A rho rho' delta delta' : cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  gty_rel Gamma T A rho delta -> gty_rel Gamma T A rho' delta'.
Proof.
  intros Gr Gr' Er Ed H tau xi Delta Hxi HD.
  destruct (H tau xi Delta Hxi HD) as (l & C); exists l.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE (cereg_ren _ _ (cereg_shift _ _ Gr)) GE (cereg_ren _ _ (cereg_shift _ _ Gr'))
    (ceenv_refl _) (seq_refl _) (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er)) (dcomp_seq _ _ _ _ (seq_refl _) Ed) C).
Qed.

(** At a later stage and renaming. *)
Lemma gty_rel_later tau0 xi0 Gamma Delta0 T A rho delta : cereg rho -> ren_ok xi0 (dctx tau0 Gamma) Delta0 ->
  gty_rel Gamma T A rho delta ->
  gty_rel Delta0 (ty_ren xi0 (ty_dsubst tau0 T)) A (cenv_ren xi0 (cenv_shift tau0 rho)) (dcomp tau0 delta).
Proof.
  intros Gr H0 H tau xi Delta Hxi HD.
  pose proof (ren_ok_dsubst tau _ _ _ H0) as H1; rewrite dctx_comp in H1.
  destruct (H (dcomp tau tau0) (fun k => xi (xi0 k)) Delta (ren_ok_comp _ _ _ _ _ H1 Hxi) HD) as (l & C).
  exists l.
  rewrite ty_dsubst_ren, ty_ren_comp, ty_dsubst_comp.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE _ GE _ (ceenv_refl _) (seq_refl _) (ceenv_ren_later xi tau xi0 tau0 rho Gr)
    (dcomp_assoc _ _ _) C).
  - exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
  - exact (cereg_ren _ _ (cereg_shift _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)))).
Qed.

Lemma gty_rel_ren xi Gamma Delta T A rho delta : cereg rho -> ren_ok xi Gamma Delta ->
  gty_rel Gamma T A rho delta -> gty_rel Delta (ty_ren xi T) A (cenv_ren xi rho) delta.
Proof.
  intros Gr Hxi H.
  assert (H0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
  pose proof (gty_rel_later _ _ _ _ _ _ _ _ Gr H0 H) as P; rewrite ty_dsubst_id in P.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_ren _ _ Gr)
    (ceenv_ren _ _ _ (ceenv_shift_dvar _ Gr)) (dcomp_id_l _) P).
Qed.

Lemma gty_rel_dsubst tau Gamma T A rho delta : cereg rho ->
  gty_rel Gamma T A rho delta -> gty_rel (dctx tau Gamma) (ty_dsubst tau T) A (cenv_shift tau rho) (dcomp tau delta).
Proof.
  intros Gr H.
  pose proof (gty_rel_later tau (fun n => n) _ _ _ _ _ _ Gr (ren_ok_id _) H) as P; rewrite ty_ren_id in P.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_shift _ _ Gr)
    (ceenv_ren_id _) (seq_refl _) P).
Qed.

(** * A Glue type's function *)

(** The function type of an equivalence, at a later stage and renaming. *)
Lemma ty_dsubst_fun sigma T B :
  ty_dsubst sigma (TPi T (ty_ren S B)) = TPi (ty_dsubst sigma T) (ty_ren S (ty_dsubst sigma B)).
Proof. cbn [ty_dsubst]; rewrite ty_dsubst_ren; reflexivity. Qed.

Lemma ty_ren_fun xi T B :
  ty_ren xi (TPi T (ty_ren S B)) = TPi (ty_ren xi T) (ty_ren S (ty_ren xi B)).
Proof.
  cbn [ty_ren]; f_equal; rewrite !ty_ren_comp; apply ty_ren_ext; reflexivity.
Qed.

(** Along pointwise equal computations. *)
Lemma gtie_ext Gamma T u c c' : creg c' -> comp_eq c c' -> gtie Gamma T u c -> gtie Gamma T u c'.
Proof.
  intros Rc E H tau xi Delta Hxi HD.
  exact (cper_r_eq _ _ _ _ _ _ (cereg_cenv_ctx Delta (fun k => k)) (creg_ren _ _ (creg_shift _ _ Rc))
    (comp_eq_ren _ _ _ (comp_eq_shift _ _ _ E)) (H tau xi Delta Hxi HD)).
Qed.

Lemma gtie_ren xi Gamma Delta T u c : creg c -> ren_ok xi Gamma Delta -> gtie Gamma T u c ->
  gtie Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
Proof.
  intros Rc Hxi H.
  assert (H0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
  pose proof (gtie_later _ _ _ _ _ _ _ H0 Rc H) as P; rewrite ty_dsubst_id, tm_dsubst_id in P.
  exact (gtie_ext _ _ _ _ _ (creg_ren _ _ Rc) (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ Rc)) P).
Qed.

(** What a Glue type's clause holds of its function where its cofibration holds:
    [X], the type of the term [u], is related to the function type of the
    closure, and [u] to the closure's function. *)
Definition gfun_tie (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (X : ty) (u : tm) : Prop :=
  gty_rel Gamma X (TPi T (ty_ren S B)) rho delta /\ gtie Gamma X u (cfst (ceval f rho delta)).

Lemma gfun_tie_eenv T f B rho rho' delta delta' Gamma X u : cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  gfun_tie T f B rho delta Gamma X u -> gfun_tie T f B rho' delta' Gamma X u.
Proof.
  intros Gr Gr' Er Ed [Ht Hf]; split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr Gr' Er Ed Ht) |].
  exact (gtie_ext _ _ _ _ _ (creg_fst _ (creg_eval _ _ _ Gr')) (comp_eq_fst _ _ (comp_eq_eval _ _ _ _ _ Er Ed)) Hf).
Qed.

Lemma gfun_tie_ren xi T f B rho delta Gamma Delta X u : cereg rho -> ren_ok xi Gamma Delta ->
  gfun_tie T f B rho delta Gamma X u -> gfun_tie T f B (cenv_ren xi rho) delta Delta (ty_ren xi X) (tm_ren xi u).
Proof.
  intros Gr Hxi [Ht Hf]; split; [exact (gty_rel_ren _ _ _ _ _ _ _ Gr Hxi Ht) |].
  refine (gtie_ext _ _ _ _ _ (creg_fst _ (creg_eval _ _ _ (cereg_ren _ _ Gr))) _
    (gtie_ren _ _ _ _ _ _ (creg_fst _ (creg_eval _ _ _ Gr)) Hxi Hf)).
  exact (comp_eq_trans _ _ _ (comp_eq_ren_fst _ _) (comp_eq_fst _ _ (comp_eq_ren_eval _ _ _ _))).
Qed.

(** * The eliminations at a context's environment *)

(** A family under the argument's reading is its instance at the argument. *)
Lemma cper_env_family Gamma T1 T2 b c c' : wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma b T1 ->
  cper T2 (ccons (ceval b (cenv_id Gamma) dvar) (cenv_id Gamma)) dvar c c' ->
  cper (ty_subst1 b T2) (cenv_id Gamma) dvar c c'.
Proof.
  intros HB Hb P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  pose proof (csem_of_has _ _ _ Hb) as Sb.
  pose proof (csub_per_env _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Sb)) (Instances.sat_nil dvar))) as E.
  destruct (csem_family_at _ _ _ _ _ _ _ _ _ _ (csem_of_wf _ _ HB) Sb (Instances.sat_nil dvar) Gr Gr E) as (l & D).
  assert (Eu : ty_subst (up var) T2 = T2).
  { transitivity (ty_subst var T2); [apply ty_subst_ext; intros [| k]; reflexivity | apply ty_subst_id]. }
  rewrite tm_subst_id, ty_subst_id, Eu in D.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ Gr) Gr) Gr D) P).
Qed.

Lemma cper_env_app Gamma T1 T2 u b c x : wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma b T1 ->
  cper (TPi T1 T2) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper T1 (cenv_id Gamma) dvar (ceval b (cenv_id Gamma) dvar) x ->
  cper (ty_subst1 b T2) (cenv_id Gamma) dvar (ceval (app u b) (cenv_id Gamma) dvar) (capp c x).
Proof.
  intros HB Hb Pf Pa.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  apply (cper_env_family _ _ _ _ _ _ HB Hb).
  exact (cper_l_ccof _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ Gr) Gr) (creg_eval _ _ _ Gr)
    (ccof_sym _ _ (ccof_eval_app _ _ _ _ Gr)) (cper_pi_app _ _ _ _ _ _ _ _ Gr Pf Pa)).
Qed.

Lemma cper_env_fst Gamma T1 T2 u c : creg c ->
  cper (TSigma T1 T2) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper T1 (cenv_id Gamma) dvar (ceval (fst u) (cenv_id Gamma) dvar) (cfst c).
Proof.
  intros Rc P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  exact (cper_sigma_fst _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_fst _ Rc)
    (ccof_sym _ _ (ccof_eval_fst _ _ _ Gr)) (ccof_refl _) P).
Qed.

Lemma cper_env_snd Gamma T1 T2 u c : creg c -> wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma (fst u) T1 ->
  cper (TSigma T1 T2) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper (ty_subst1 (fst u) T2) (cenv_id Gamma) dvar (ceval (snd u) (cenv_id Gamma) dvar) (csnd c).
Proof.
  intros Rc HB Hf P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  apply (cper_env_family _ _ _ _ _ _ HB Hf).
  exact (cper_sigma_snd _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_snd _ Rc) (creg_eval _ _ _ Gr)
    (ccof_sym _ _ (ccof_eval_fst _ _ _ Gr)) (ccof_sym _ _ (ccof_eval_snd _ _ _ Gr)) (ccof_refl _) P).
Qed.

Lemma cper_env_papp Gamma T1 t0 t1 u c r :
  cper (TPath T1 t0 t1) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper (ty_dsubst1 r T1) (cenv_id Gamma) dvar (ceval (papp u r) (cenv_id Gamma) dvar) (cpapp c r).
Proof.
  intros P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  apply (proj2 (cper_ty_dsubst_seq _ _ _ _ _ _ _ Gr (dcomp_id_l _))).
  pose proof (cper_path_at _ _ _ _ _ _ _ r Gr P) as Q.
  refine (cper_l_ccof _ _ _ _ _ _ (cereg_cenv_ctx Gamma (fun k => k)) (creg_eval _ _ _ Gr) _ Q).
  pose proof (ccof_eval_papp u r (cenv_id Gamma) dvar Gr) as Ce; rewrite dsubst_id in Ce; exact (ccof_sym _ _ Ce).
Qed.
