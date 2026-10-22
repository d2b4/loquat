(** Computability of the parts of C3's Kan equation of Glue types that
    do not compose in a Glue type: a system [tsplit] of terms computable
    on its faces is computable on their union; the homotopy fiber of a
    computable function over a computable element is a computable type,
    in which [com] is computable when it is in the fiber's components;
    [contr_extend] by a computable contraction of a partial element
    computable where it is defined is computable; where the cofibration
    holds, [glue_to_fiber] of a computable element of a Glue type is;
    and the second component of a computable equivalence at a
    computable element is a computable contraction of its fiber.

    Source: Written here, following C2's OpenFiber.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments,
    for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([HFiber] and
    [contr_extend_partial], pp. 442–443) and §2.11 ([glue_to_fiber],
    p. 448), with the computability predicates of Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (Cases Si-C and Pa-C,
    pp. 7–8). The paper's [HFiber(f, b)] is a Σ type whose second
    component, a path type in [B], is no smaller than the Glue type
    over [B], so [com] in it is taken from [com] at its components
    (OpenKanSigma.v's [kan_comp_sigma_parts]) rather than from [com] at
    smaller types.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenIntro, CartesianCircle.OpenKanPi,
    CartesianCircle.OpenGlueRules, CartesianCircle.FiberTyping,
    CartesianCircle.ComGlueLaws, CartesianCircle.Injectivity,
    CartesianCircle.Functionality,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export OpenIntro OpenKanPi OpenGlueRules FiberTyping.
From Loquat.CartesianCircle Require Import ComGlueLaws Injectivity Functionality.
Import ListNotations.

(** * Systems *)

(** At a stage where [a ∨ b] holds, one of [a] and [b] holds, by the
    disjunction property, and [tsplit] is the term of that face. *)
Lemma ocomp_on_split Gamma A a t b u :
  ocompty Gamma A -> has_ty [cor a b] Gamma (tsplit a t b u) A ->
  ocomp_on a Gamma A t -> ocomp_on b Gamma A u ->
  ocomp_on (cor a b) Gamma A (tsplit a t b u).
Proof.
  intros HA Hs Ht Hu theta Hth.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hs theta) as Hs'.
  cbn [map] in Hs'; apply (has_ty_cof_cut _ _ _ _ _ Hth) in Hs'.
  pose proof (ocompty_dsubst theta _ _ HA) as HAt.
  cbn [csubst tm_dsubst] in Hth, Hs' |- *.
  destruct (entails_nil_or _ _ Hth) as [Ha | Hb].
  - eapply ocomp_tm_eq; [exact HAt | exact (Ht theta Ha) | | exact Hs'].
    apply E_sym, E_split_l; [exact Hs' | exact Ha].
  - eapply ocomp_tm_eq; [exact HAt | exact (Hu theta Hb) | | exact Hs'].
    apply E_sym, E_split_r; [exact Hs' | exact Hb].
Qed.

(** * The fiber type *)

(** The path component of the fiber at a computable element. *)
Lemma ocompty_fiber_path Delta T B F a v :
  ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F -> ocomp Delta T a ->
  ocomp Delta B v -> ocompty Delta (TPath (ty_dshift B) (app F a) v).
Proof.
  intros HB HF Ha Hv; destruct (ocompty_wf _ _ HB) as [HD HwB].
  pose proof (ocomp_app_here _ _ _ _ _ HD HF Ha) as HFa; rewrite ty_subst1_shift in HFa.
  apply ocompty_path; split; [exact HD | split; [| split]].
  - apply W_path; [exact (proj1 (proj2 judg_dsubst) _ _ _ HwB dshift) | |];
      rewrite ty_dsubst1_shift; [exact (ocomp_typed _ _ _ HFa) | exact (ocomp_typed _ _ _ Hv)].
  - intros rho r; rewrite ty_dsubst_dscons_dshift; exact (ocompty_dsubst rho _ _ HB).
  - rewrite !ty_dsubst1_shift; split; assumption.
Qed.

(** The family of the fiber at the stage itself. *)
Lemma hfiber_fam_here Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v ->
  ocompty Delta T /\
  (forall a, ocomp Delta T a ->
     ocompty Delta (ty_subst1 a
       (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)))) /\
  (forall a a', ocomp Delta T a -> ocomp Delta T a' -> tm_eq [] Delta a a' T ->
     ty_eq [] Delta
       (ty_subst1 a (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)))
       (ty_subst1 a' (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)))).
Proof.
  intros HT HB HF Hv; destruct (ocompty_wf _ _ HT) as [HD HwT].
  pose proof (hfiber_wf [] Delta T B F v HwT (proj2 (ocompty_wf _ _ HB))
    (ocomp_typed _ _ _ HF) (ocomp_typed _ _ _ Hv)) as Hw.
  apply wf_sigma_inv in Hw as [_ HP].
  split; [exact HT | split].
  - intros a Ha; rewrite hfiber_path_ty; exact (ocompty_fiber_path _ _ _ _ _ _ HB HF Ha Hv).
  - intros a a' Ha _ Haa; exact (ty_eq_subst1_arg _ _ _ _ _ _ HD HP (ocomp_typed _ _ _ Ha) Haa).
Qed.

(** The fiber of a computable function over a computable element is a
    computable type. *)
Theorem ocompty_hfiber Delta T B F v :
  ocompty Delta T -> ocompty Delta B -> ocomp Delta (TPi T (ty_ren S B)) F ->
  ocomp Delta B v -> ocompty Delta (hfiber T B F v).
Proof.
  intros HT HB HF Hv; destruct (ocompty_wf _ _ HT) as [HD HwT].
  pose proof (hfiber_wf [] Delta T B F v HwT (proj2 (ocompty_wf _ _ HB))
    (ocomp_typed _ _ _ HF) (ocomp_typed _ _ _ Hv)) as Hw.
  apply ocompty_sigma; split; [exact HD | split; [exact Hw |]].
  intros rho xi Delta' Hxi HD'.
  pose proof (f_equal (ty_ren xi) (ty_dsubst_hfiber rho T B F v)) as E.
  rewrite ty_ren_hfiber in E; unfold hfiber in E; injection E as E E1 E2.
  set (B' := ty_ren xi (ty_dsubst rho B)) in *; set (F' := tm_ren xi (tm_dsubst rho F)) in *;
    set (v' := tm_ren xi (tm_dsubst rho v)) in *.
  assert (EP : ty_ren (up_ren xi) (ty_dsubst rho
      (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)))
    = TPath (ty_dshift (ty_ren S B')) (app (tm_ren S F') (var 0)) (tm_ren S v'))
    by (cbn [ty_ren ty_dsubst tm_ren tm_dsubst]; now rewrite E, E1, E2).
  rewrite EP.
  pose proof (ocomp_ren _ _ _ _ _ Hxi HD' (ocomp_dsubst rho _ _ _ HF)) as HF'.
  cbn [ty_dsubst ty_ren] in HF'; rewrite ty_dsubst_ren, ty_ren_up_shift in HF'.
  exact (hfiber_fam_here _ _ _ _ _ (ocompty_ren _ _ _ _ Hxi HD' (ocompty_dsubst rho _ _ HT))
    (ocompty_ren _ _ _ _ Hxi HD' (ocompty_dsubst rho _ _ HB)) HF'
    (ocomp_ren _ _ _ _ _ Hxi HD' (ocomp_dsubst rho _ _ _ Hv))).
Qed.

(** [com] in the fiber, constant along the line, from [com] at the
    types no larger than its components. *)
Theorem kan_comp_hfiber T B F v :
  (forall C, ty_size C <= ty_size T + ty_size B -> kan_comp C) ->
  kan_comp (ty_dshift (hfiber T B F v)).
Proof.
  intros IH; unfold ty_dshift; rewrite ty_dsubst_hfiber; unfold hfiber.
  pose proof (ty_size_pos T).
  apply kan_comp_sigma_parts; intros C HC; apply IH; unfold ty_dshift in HC;
    cbn [ty_size] in HC; rewrite ?ty_size_dsubst, ?ty_size_ren, ?ty_size_dsubst in HC; lia.
Qed.

(** * Contractions *)

(** A computable contraction joins its centre to any computable
    element by a computable path. *)
Lemma ocomp_contr_path Delta A c x :
  wf_ctx [] Delta -> ocomp Delta (contractible A) c -> ocomp Delta A x ->
  ocomp Delta (TPath (ty_dshift A) (fst c) x) (app (snd c) x).
Proof.
  intros HD Hc Hx; unfold contractible in Hc; destruct (ocomp_proj _ _ _ _ Hc) as [_ Hs].
  unfold ty_subst1 at 1 in Hs; cbn [ty_subst] in Hs; rewrite ty_subst_ren, ty_subst_id in Hs.
  rewrite <- contr_path_ty; exact (ocomp_app_here _ _ _ _ _ HD Hs Hx).
Qed.

(** The second component of a computable equivalence at a computable
    element contracts the fiber over it. *)
Lemma ocomp_equiv_contr Delta T B f v :
  wf_ctx [] Delta -> ocomp Delta (equiv T B) f -> ocomp Delta B v ->
  ocomp Delta (contractible (hfiber T B (equiv_fun f) v)) (app (snd f) v).
Proof.
  intros HD Hf Hv; unfold equiv in Hf; destruct (ocomp_proj _ _ _ _ Hf) as [_ Hs].
  unfold ty_subst1 at 1 in Hs; cbn [ty_subst] in Hs.
  rewrite ty_subst_ren, ty_subst_id, ty_subst_contractible, ty_subst_hfiber in Hs.
  pose proof (ocomp_app_here _ _ _ _ _ HD Hs Hv) as H.
  unfold ty_subst1 in H; rewrite ty_subst_contractible, ty_subst_hfiber in H.
  cbn [tm_subst] in H.
  rewrite !ty_subst_comp, !ty_subst_ren in H; cbn in H.
  rewrite tm_subst_ren, tm_subst_id in H; rewrite !ty_subst_id in H; exact H.
Qed.

(** [contr_extend] is a [com] in the constant line of [A], whose tube
    is computable where [b] holds, by the contraction's paths, and
    whose base is the contraction's centre. *)
Theorem ocomp_contr_extend Gamma A c b x :
  kan_comp (ty_dshift A) -> ocompty Gamma A -> ocomp Gamma (contractible A) c ->
  has_ty [b] Gamma x A -> ocomp_on b Gamma A x -> ocomp Gamma A (contr_extend A c b x).
Proof.
  intros HK HA Hc Hx Hon; destruct (ocompty_wf _ _ HA) as [HG Hw].
  pose proof (kan_ok_contr_extend _ _ _ _ _ _ Hw (ocomp_typed _ _ _ Hc) Hx) as Hk.
  unfold contr_extend, hcom.
  pose proof (HK Gamma d0 d1 b _ _ HG Hk) as H; rewrite !ty_dsubst1_shift in H; apply H; clear H.
  - exact (ocompty_dsubst dshift _ _ HA).
  - intros theta Hth; set (nu := fun n => dsubst theta (dshift n)).
    unfold cshift in Hth; rewrite csubst_comp in Hth; fold nu in Hth.
    rewrite <- dctx_dshift, dctx_comp; unfold ty_dshift; rewrite ty_dsubst_comp; fold nu.
    cbn [tm_dsubst]; unfold tm_dshift; rewrite tm_dsubst_comp; fold nu.
    pose proof (wf_ctx_dsubst nu _ HG) as HGn.
    pose proof (ocomp_dsubst nu _ _ _ Hc) as Hcn; rewrite ty_dsubst_contractible in Hcn.
    pose proof (ocomp_contr_path _ _ _ _ HGn Hcn (Hon nu Hth)) as Hp.
    apply ocomp_path in Hp as [_ Hp]; specialize (Hp dvar (dsubst theta (dvar 0))).
    rewrite dctx_id, tm_dsubst_id, ty_dsubst_dscons_dshift, ty_dsubst_id in Hp; exact Hp.
  - unfold contractible in Hc; exact (proj1 (ocomp_proj _ _ _ _ Hc)).
Qed.

(** * The fiber of an element of a Glue type *)

(** Where the cofibration holds, [glue_to_fiber a f g] of a computable
    [g] whose [unglue] is [v] is computable in the fiber over [v]. *)
Theorem ocomp_glue_to_fiber Gamma a T f B g v :
  ocompty Gamma (TGlue a T f B) -> entails [] a -> ocomp Gamma (TGlue a T f B) g ->
  ocomp Gamma B v -> tm_eq [] Gamma (unglue a f g) v B ->
  ocomp Gamma (hfiber T B (equiv_fun f) v) (glue_to_fiber a f g).
Proof.
  intros HA Ha Hg Hv Ev.
  destruct (proj1 (ocompty_glue _ _ _ _ _) HA) as (HG & Hw & HB & HT).
  pose proof (HB dvar) as HB0; specialize (HT dvar).
  rewrite dctx_id, ty_dsubst_id in HB0; rewrite dctx_id, csubst_id, !ty_dsubst_id, tm_dsubst_id in HT.
  destruct (HT Ha) as [HTc Hfc].
  assert (Hfun : ocomp Gamma (TPi T (ty_ren S B)) (equiv_fun f))
    by (unfold equiv in Hfc; exact (proj1 (ocomp_proj _ _ _ _ Hfc))).
  destruct (glue_to_fiber_parts [] Gamma a T f B g v Hw Ha (ocomp_typed _ _ _ Hg)
    (ocomp_typed _ _ _ Hv) Ev) as (_ & _ & _ & Hp).
  destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & _ & Hf).
  unfold glue_to_fiber; apply ocomp_pair;
    [exact (ocompty_hfiber _ _ _ _ _ HTc HB0 Hfun Hv) | exact (ocomp_glue_face _ _ _ _ _ _ Hg Ha) |].
  rewrite hfiber_path_ty.
  apply (ocomp_plam _ _ _ _ _ HG Hp); intros rho r.
  rewrite ty_dsubst_dscons_dshift; unfold tm_dshift; rewrite tm_dsubst_dscons_dshift.
  split; [exact (HB rho) |].
  exact (ocomp_dsubst rho _ _ _ (ocomp_unglue_any _ _ _ _ _ _ HA Hg Hf)).
Qed.
