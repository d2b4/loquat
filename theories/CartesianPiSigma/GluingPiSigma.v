(** The rules of Π and Σ types in the semantic judgments of C1c's
    gluing relation (GluingSemantic.v): formation, abstraction and
    application, pairing and the projections. An abstraction is glued
    to its closure, since applying the closure to a glued value
    evaluates the body under the glued substitution extended by it,
    and the application of the abstraction equals the body there by β;
    a pair is glued to the pair of its components' values, by the β
    rules of the projections.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.4
    (Definition 7.5, the semantic judgments, p. 36, which the rules of
    the paper's fundamental theorem satisfy), with the clauses at Π and
    Σ of Gluing.v, Kripke over renamings. Departure: a closure renamed
    holds the renamed values, so the clause at Π after a renaming is
    the abstraction's clause at the renamed substitution; a pair's
    components are values already, so its clause after a renaming is
    the renamed clause at the identity.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSemantic, CartesianPiSigma.EvalStage,
    CartesianPiSigma.ReadingLaws, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.DimStability, CartesianPiSigma.SubstLaws,
    CartesianPiSigma.Functionality, CartesianPiSigma.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export GluingSemantic.
From Loquat.CartesianPiSigma Require Import EvalStage ReadingLaws ContextLaws DimStability
  SubstLaws Functionality Presupposition.
Import ListNotations.

(** * The clauses at Π and Σ *)

Lemma rglue_pi_intro s1 s2 Delta T1 T2 u a :
  has_ty [] Delta u (TPi T1 T2) ->
  (forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
   forall b x, vrel x x ->
   (forall sigma, rglue s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                    (tm_dsubst sigma b) (x sigma)) ->
   forall n, rglue s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2))
               (app (tm_ren xi u) b) (vapp n (rd_ren xi a) x)) ->
  rglue (SPi s1 s2) Delta (TPi T1 T2) u a.
Proof. intros Hu H; split; [exact Hu | exact H]. Qed.

Lemma rglue_sigma_intro s1 s2 Delta T1 T2 u a :
  has_ty [] Delta u (TSigma T1 T2) ->
  rglue s1 Delta T1 (fst u) (vfst a) ->
  (forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
   forall x, vrel x x ->
   (forall sigma, rglue s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                    (tm_dsubst sigma (fst (tm_ren xi u))) (x sigma)) ->
   rglue s2 Delta' (ty_subst1 (fst (tm_ren xi u)) (ty_ren (up_ren xi) T2))
     (snd (tm_ren xi u)) (vsnd (rd_ren xi a) x)) ->
  rglue (SSigma s1 s2) Delta (TSigma T1 T2) u a.
Proof. intros Hu H1 H2; split; [exact Hu | exact (conj H1 H2)]. Qed.

Lemma shape_of_subst1 u B : shape_of (ty_subst1 u B) = shape_of B.
Proof. apply shape_of_subst. Qed.

(** The glued value of a term, at the identity stage. *)
Lemma glued_at phi Gamma Delta tau rho delta t A n :
  glued_has_ty phi Gamma t A -> glue_env phi Gamma Delta tau rho delta ->
  rglue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval n t rho delta dvar).
Proof.
  intros Ht Hg; pose proof (Ht _ _ _ _ Hg n dvar) as G.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in G; exact G.
Qed.

(** * Formation *)

Lemma glued_W_bind k phi Gamma A B :
  wf_ty phi Gamma (tbind k A B) -> glued_wf_ty phi Gamma A -> glued_wf_ty phi (A :: Gamma) B ->
  glued_wf_ty phi Gamma (tbind k A B).
Proof.
  intros HT HA HB; apply glued_wf_ty_intro; intros Delta tau rho delta Hg.
  pose proof (glue_env_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'.
  assert (H : forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
    rglue_ty (shape_of A) Delta' (ty_ren xi (ty_subst tau (ty_dsubst delta A))) A
      (renv xi rho) delta /\
    forall b x, vrel x x ->
    glue (shape_of A) Delta' (ty_ren xi (ty_subst tau (ty_dsubst delta A))) b x ->
    rglue_ty (shape_of B) Delta'
      (ty_subst1 b (ty_ren (up_ren xi) (ty_subst (up tau) (ty_dsubst delta B)))) B
      (econs x (renv xi rho)) delta).
  { intros xi Delta' Hxi HD; pose proof (glue_env_ren xi Delta' _ _ _ _ _ _ Hg Hxi HD) as Hg'.
    rewrite ty_ren_subst; split; [exact (glue_ty_base _ _ _ _ _ _ (HA _ _ _ _ Hg')) |].
    intros b x Hx Hb; rewrite ty_ren_up_subst, ty_subst1_up.
    exact (glue_ty_base _ _ _ _ _ _ (HB _ _ _ _ (glue_env_cons _ _ _ _ _ _ _ _ _ Hg' Hx Hb))). }
  destruct k; split; [exact HT' | exact H | exact HT' | exact H].
Qed.

Corollary glued_W_pi phi Gamma A B :
  wf_ty phi Gamma (TPi A B) -> glued_wf_ty phi Gamma A -> glued_wf_ty phi (A :: Gamma) B ->
  glued_wf_ty phi Gamma (TPi A B).
Proof. exact (glued_W_bind true phi Gamma A B). Qed.

Corollary glued_W_sigma phi Gamma A B :
  wf_ty phi Gamma (TSigma A B) -> glued_wf_ty phi Gamma A -> glued_wf_ty phi (A :: Gamma) B ->
  glued_wf_ty phi Gamma (TSigma A B).
Proof. exact (glued_W_bind false phi Gamma A B). Qed.

(** * Abstraction and application *)

(** A closure applied to a glued value, at the identity renaming. *)
Lemma glued_app_lam phi Gamma Delta tau rho delta A B t b x n :
  glue_env phi Gamma Delta tau rho delta -> wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  glued_has_ty phi (A :: Gamma) t B -> vrel x x ->
  glue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) b x ->
  rglue (shape_of B) Delta (ty_subst1 b (ty_subst (up tau) (ty_dsubst delta B)))
    (app (lam (tm_subst (up tau) (tm_dsubst delta t))) b) (vapp n (RLam t rho delta) x).
Proof.
  intros Hg HA Ht HtG Hx Hb.
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ (T_lam _ _ _ _ _ HA Ht)) as Hl.
  cbn [tm_dsubst tm_subst ty_dsubst ty_subst] in Hl.
  pose proof (glue_typed _ _ _ _ _ Hb) as Hb'.
  pose proof (T_app _ _ _ _ _ _ Hl Hb') as Happ.
  destruct n as [| n]; [apply rglue_bot; [now rewrite shape_of_subst1, shape_of_subst, shape_of_dsubst | exact Happ] |].
  pose proof (glued_at _ _ _ _ _ _ _ _ n HtG (glue_env_cons _ _ _ _ _ _ _ _ _ Hg Hx Hb)) as G.
  rewrite ty_subst1_up in Happ |- *; refine (rglue_tm_eq _ _ _ _ _ _ G _ Happ).
  rewrite <- ty_subst1_up, <- tm_subst1_up; apply E_sym, (E_app_beta _ _ (ty_subst tau (ty_dsubst delta A)));
    [exact (glue_env_wf_ty _ _ _ _ _ _ Hg _ HA) | exact (glue_env_has_ty_up _ _ _ _ _ _ Hg _ _ _ HA Ht)
    | exact Hb'].
Qed.

Lemma glued_T_lam phi Gamma A B t :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> glued_has_ty phi (A :: Gamma) t B ->
  glued_has_ty phi Gamma (lam t) (TPi A B).
Proof.
  intros HA Ht HtG; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg (T_lam _ _ _ _ _ HA Ht)) |].
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ (T_lam _ _ _ _ _ HA Ht)) as Hl.
  eapply rglue_req.
  { apply req_lam; [intros k z; apply rrel_req, (proj1 (proj2 (proj2 Hg))); intros i; reflexivity |].
    intros i; apply dsubst_id. }
  apply rglue_pi_intro; [exact Hl |]; intros xi Delta' Hxi HD b x Hx Hb m.
  pose proof (glue_env_ren xi Delta' _ _ _ _ _ _ Hg Hxi HD) as Hg'.
  change (glue (shape_of A) Delta' (ty_ren xi (ty_subst tau (ty_dsubst delta A))) b x) in Hb.
  rewrite ty_ren_subst in Hb.
  rewrite ty_ren_up_subst; cbn [tm_ren tm_subst tm_dsubst]; rewrite tm_ren_up_subst.
  exact (glued_app_lam _ _ _ _ _ _ _ _ _ _ _ m Hg' HA Ht HtG Hx Hb).
Qed.

Lemma glued_T_app phi Gamma A B t u :
  glued_has_ty phi Gamma t (TPi A B) -> glued_has_ty phi Gamma u A ->
  has_ty phi Gamma (app t u) (ty_subst1 u B) ->
  glued_has_ty phi Gamma (app t u) (ty_subst1 u B).
Proof.
  intros HtG HuG Htu; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg Htu) |].
  pose proof (glued_at _ _ _ _ _ _ _ _ n HtG Hg) as Gt.
  cbn [shape_of ty_dsubst ty_subst] in Gt.
  pose proof (proj1 (eval_vrel n) u rho rho delta delta (proj1 (proj2 (proj2 Hg))) (seq_refl _))
    as Hx.
  pose proof (rglue_app _ _ _ _ _ _ _ _ (vshift dvar (eval n u rho delta)) n Gt Hx (HuG _ _ _ _ Hg n))
    as G.
  rewrite shape_of_subst1, ty_dsubst_subst1, ty_subst_subst1; exact G.
Qed.

(** * Pairs and projections *)

Lemma glued_T_pair phi Gamma A B u v :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
  has_ty phi Gamma v (ty_subst1 u B) ->
  glued_has_ty phi Gamma u A -> glued_has_ty phi Gamma v (ty_subst1 u B) ->
  glued_has_ty phi Gamma (pair u v) (TSigma A B).
Proof.
  intros HA HB Hu Hv HuG HvG; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg (T_pair _ _ _ _ _ _ HA HB Hu Hv)) |].
  pose proof (glue_env_wf_ty _ _ _ _ _ _ Hg _ HA) as HA'.
  pose proof (glue_env_wf_ty_up _ _ _ _ _ _ Hg _ _ HA HB) as HB'.
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ Hu) as Hu'.
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ Hv) as Hv'.
  pose proof (glued_at _ _ _ _ _ _ _ _ n HuG Hg) as Gu.
  pose proof (glued_at _ _ _ _ _ _ _ _ n HvG Hg) as Gv.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv', Gv; rewrite shape_of_subst1 in Gv.
  pose proof (T_pair _ _ _ _ _ _ HA' HB' Hu' Hv') as Hp.
  pose proof (E_fst_beta _ _ _ _ _ _ HA' HB' Hu' Hv') as Hfst.
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HA') HB' Hu' (E_sym _ _ _ _ _ Hfst))
    as Hty.
  pose proof (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_snd_beta _ _ _ _ _ _ HA' HB' Hu' Hv')) Hty)
    as Hsnd.
  pose proof (rglue_tm_eq _ _ _ _ _ _ (rglue_conv _ _ _ _ _ _ Gv Hty) Hsnd
    (T_snd _ _ _ _ _ Hp)) as G2.
  apply rglue_sigma_intro; [exact Hp | |].
  - exact (rglue_tm_eq _ _ _ _ _ _ Gu (E_sym _ _ _ _ _ Hfst) (T_fst _ _ _ _ _ Hp)).
  - intros xi Delta' Hxi HD x _ _.
    pose proof (rglue_ren _ _ _ _ _ _ _ Hxi HD G2) as G; rewrite ty_ren_subst1 in G; exact G.
Qed.

Lemma glued_T_fst phi Gamma A B t :
  glued_has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A ->
  glued_has_ty phi Gamma (fst t) A.
Proof.
  intros HtG Ht; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg Ht) |].
  pose proof (glued_at _ _ _ _ _ _ _ _ n HtG Hg) as Gt.
  cbn [shape_of ty_dsubst ty_subst] in Gt; exact (proj1 (proj2 Gt)).
Qed.

Lemma glued_T_snd phi Gamma A B t :
  glued_has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (snd t) (ty_subst1 (fst t) B) ->
  glued_has_ty phi Gamma (snd t) (ty_subst1 (fst t) B).
Proof.
  intros HtG Ht; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg Ht) |].
  pose proof (HtG _ _ _ _ Hg n) as Gt.
  pose proof (glued_at _ _ _ _ _ _ _ _ n HtG Hg) as G0.
  cbn [shape_of ty_dsubst ty_subst] in Gt, G0.
  pose proof (proj1 (eval_vrel n) t rho rho delta delta (proj1 (proj2 (proj2 Hg))) (seq_refl _))
    as Ha.
  set (a := eval n t rho delta) in *.
  set (x := vshift dvar (fun s => vfst (a s))).
  assert (Hx : vrel x x) by (intros s s' Hs; apply rrel_fst, Ha; exact Hs).
  assert (Hxg : forall sigma, rglue (shape_of A) (dctx sigma Delta)
     (ty_dsubst sigma (ty_ren (fun k => k) (ty_subst tau (ty_dsubst delta A))))
     (tm_dsubst sigma (fst (tm_ren (fun k => k) (tm_subst tau (tm_dsubst delta t))))) (x sigma)).
  { intros sigma; rewrite ty_ren_id, tm_ren_id; exact (proj1 (proj2 (Gt sigma))). }
  pose proof (proj2 (proj2 G0) _ _ (ren_ok_id _) (proj1 (proj2 Hg)) x Hx Hxg) as G.
  rewrite ty_ren_up_id, tm_ren_id in G.
  rewrite shape_of_subst1, ty_dsubst_subst1, ty_subst_subst1.
  eapply rglue_req; [| exact G].
  apply req_snd; [apply req_sym, rd_ren_id | intros s; apply req_refl].
Qed.
