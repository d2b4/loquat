(** The semantic rules of C4's codes of [Π] and [Σ]: a code's decoding is the
    type former at its parts' decodings, and its readback is the code of its
    parts' readbacks, the family's at the fresh variable reflected at the
    domain's decoding. Part (n4d8b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSemCodesPi.v, the same rules in the
    completeness model, and C4-SNe's CompCodes.v (CartesianUniverses_SNe), whose
    [stm_cpath] is such a rule for a code with parts.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingUniv, CartesianUniverses.GluingPiSigma,
    CartesianUniverses.GluingReflect, CartesianUniverses.GluingReflectVar,
    CartesianUniverses.GluingPartsStage, CartesianUniverses.GluingTieLaws,
    CartesianUniverses.NbeSemCodesPi, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeUrbCodes, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingUniv GluingPiSigma.
From Loquat.CartesianUniverses Require Import GluingReflect GluingReflectVar GluingPartsStage GluingTieLaws
  NbeSemCodesPi NbePerLaws NbeUrbCodes.
Import ListNotations.

(** The instance of a family at the fresh variable, at the identity stage. *)
Lemma tm_inst_var0 tau delta t :
  tm_subst (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n)))) (tm_dsubst (dcomp dvar delta) t) =
  tm_subst (up tau) (tm_dsubst delta t).
Proof.
  assert (E : tm_dsubst (dcomp dvar delta) t = tm_dsubst delta t)
    by exact (eq_trans (eq_sym (tm_dsubst_comp _ _ _)) (tm_dsubst_id _)).
  rewrite E; apply tm_subst_ext.
  intros [| n]; [reflexivity | unfold up; cbn; rewrite tm_dsubst_id; reflexivity].
Qed.

(** The parts of a code with a binder read back, as normal forms of their
    instances, the family at the fresh variable. *)
Lemma gcode_bind_parts phi Gamma l a b Delta tau rho delta :
  has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
  gsem_tm phi Gamma a (TU l) -> gsem_tm phi (TEl a :: Gamma) b (TU l) ->
  genv phi Gamma Delta tau rho delta ->
  exists ta tb, urb l (ceval a (cenv_shift dvar rho) (dcomp dvar delta)) ta /\
    urb l (ceval b (cfresh (TEl a) (cenv_shift dvar rho) (dcomp dvar delta)) (dcomp dvar delta)) tb /\
    nf_of Delta (TU l) (tm_subst tau (tm_dsubst delta a)) ta /\
    nf_of (TEl (tm_subst tau (tm_dsubst delta a)) :: Delta) (TU l) (tm_subst (up tau) (tm_dsubst delta b)) tb.
Proof.
  intros Ha Hb Ga Gb Hg; pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (W_El _ _ _ _ Ha) as WA; pose proof (W_El _ _ _ _ Hb) as WB.
  destruct (gsem_univ_read _ _ _ _ _ _ _ _ Ha Ga Hg) as (ta & Ua & Na).
  destruct (gpi_at _ _ _ _ (W_pi _ _ _ _ WA WB) (gsem_W_El _ _ _ _ Ha Ga) (gsem_W_El _ _ _ _ Hb Gb)) as (k & Hat).
  destruct (Hat _ _ _ _ Hg) as (TA & _ & Hf & _).
  pose proof (C_cons _ _ _ HD (genv_wf_ty _ _ _ _ _ _ Hg _ WA)) as Wc.
  assert (Hxi : ren_ok S (dctx dvar Delta) (ty_subst tau (ty_dsubst delta (TEl a)) :: Delta))
    by (rewrite dctx_id; apply ren_ok_shift).
  pose proof (genv_later dvar S _ _ _ _ _ _ _ Hg Hxi Wc) as Hg'.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) Hg') as (k' & C).
  pose proof (cper_creflect k' _ _ _ _ (cereg_ren S _ (cereg_shift dvar _ Gr)) (nterm_var 0) C) as Px.
  pose proof (fun xi s => proj1 (glu_grr _ _ _ _ _ _ (TA xi s) (cereg_ren xi _ (cereg_shift s _ Gr)))) as RA.
  pose proof (gout_var _ _ _ _ _ _ _ _ _ Gr RA Px Wc Hf) as Hv.
  pose proof (gtie_var0 _ _ _ _ _ (cereg_shift dvar _ Gr) (gty_rel_dsubst dvar _ _ _ _ _ Gr (proj1 Hf))) as Ht.
  rewrite ty_dsubst_id, dctx_id in Ht.
  pose proof (ty_later dvar S tau delta (TEl a)) as E1; rewrite ty_dsubst_id in E1.
  rewrite E1 in Hv, Ht.
  pose proof (genv_cons _ _ _ _ _ _ (TEl a) (var 0) _ k Hg' WA Px Ht (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr TA Hv)) as Hc.
  destruct (gsem_univ_read _ _ _ _ _ _ _ _ Hb Gb Hc) as (tb & Ub & Nb).
  rewrite tm_inst_var0 in Nb.
  exists ta, tb; split; [| split; [exact Ub | split; [exact Na | exact Nb]]].
  refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ Gr))) _ Ua).
  apply comp_eq_eval; [exact (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) | exact (seq_sym _ _ (dcomp_id_l _))].
Qed.

(** A code with a binder reads back as a normal form of its instance. *)
Section Binder.
  Variables (K : ty -> ty -> ty) (code : tm -> tm -> tm).
  Hypothesis eval_code : forall n a b rho delta,
    eval (S n) (code a b) rho delta = vcode (K (TEl a) (TEl b)) rho delta.
  Hypothesis rb_code : forall n l A B rho delta, readback_code (S n) l (K A B) rho delta =
    match readback_code n l A rho delta,
          readback_code n l B (econs (vreflect n A (renv S rho) delta (var 0)) (renv S rho)) delta with
    | Some a, Some b => Some (code a b)
    | _, _ => None
    end.
  Hypothesis code_inst : forall tau delta a b, tm_subst tau (tm_dsubst delta (code a b)) =
    code (tm_subst tau (tm_dsubst delta a)) (tm_subst (up tau) (tm_dsubst delta b)).
  Hypothesis nf_code : forall Gamma l u a b a' b', tm_eq [] Gamma u (code a b) (TU l) ->
    nf_of Gamma (TU l) a a' -> nf_of (TEl a :: Gamma) (TU l) b b' -> nf_of Gamma (TU l) u (code a' b').

  Lemma gcode_bind_read phi Gamma l a b : has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    gsem_tm phi Gamma a (TU l) -> gsem_tm phi (TEl a :: Gamma) b (TU l) -> has_ty phi Gamma (code a b) (TU l) ->
    forall Delta tau rho delta, genv phi Gamma Delta tau rho delta -> forall m n,
      readback m (TU l) (cat rho m) delta (ceval (code a b) rho delta m) = Some n ->
      nf_of Delta (TU l) (tm_subst tau (tm_dsubst delta (code a b))) n.
  Proof.
    intros Ha Hb Ga Gb Ht Delta tau rho delta Hg m n Hn; pose proof Hg as (_ & _ & _ & Gr & _).
    destruct (gcode_bind_parts _ _ _ _ _ _ _ _ _ Ha Hb Ga Gb Hg) as (ta & tb & Ua & Ub & Na & Nb).
    pose proof (urb_bind_of K code code eval_code rb_code l a b rho delta ta tb Gr Ua Ub) as U.
    assert (Hu : urb l (ceval (code a b) rho delta) n).
    { exists m; rewrite (readback_univ_any m l (fun _ => vbot) dvar (cat rho m) delta); exact Hn. }
    rewrite (urb_unique _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) Hu U).
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ht) as Ti; cbn [ty_dsubst ty_subst] in Ti.
    rewrite code_inst in Ti |- *.
    exact (nf_code _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Ti) Na Nb).
  Qed.
End Binder.

(** * The rules *)

Theorem gsem_T_cpi phi Gamma l a b : has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
  gsem_tm phi Gamma a (TU l) -> gsem_tm phi (TEl a :: Gamma) b (TU l) -> gsem_tm phi Gamma (cpi a b) (TU l).
Proof.
  intros Ha Hb Ga Gb; pose proof (T_cpi _ _ _ _ _ Ha Hb) as Ht.
  apply (gsem_code _ _ _ (TPi (TEl a) (TEl b))).
  - intros n rho delta; apply eval_cpi.
  - exact Ht.
  - exact (gsem_W_pi _ _ _ _ (W_pi _ _ _ _ (W_El _ _ _ _ Ha) (W_El _ _ _ _ Hb))
      (gsem_W_El _ _ _ _ Ha Ga) (gsem_W_El _ _ _ _ Hb Gb)).
  - exact (TE_sym _ _ _ _ (TE_El_pi _ _ _ _ _ Ht)).
  - exact (gcode_bind_read TPi cpi eval_cpi rb_cpi (fun _ _ _ _ => eq_refl) nf_cpi _ _ _ _ _ Ha Hb Ga Gb Ht).
Qed.

Theorem gsem_T_csigma phi Gamma l a b : has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
  gsem_tm phi Gamma a (TU l) -> gsem_tm phi (TEl a :: Gamma) b (TU l) -> gsem_tm phi Gamma (csigma a b) (TU l).
Proof.
  intros Ha Hb Ga Gb; pose proof (T_csigma _ _ _ _ _ Ha Hb) as Ht.
  apply (gsem_code _ _ _ (TSigma (TEl a) (TEl b))).
  - intros n rho delta; apply eval_csigma.
  - exact Ht.
  - exact (gsem_W_sigma _ _ _ _ (W_sigma _ _ _ _ (W_El _ _ _ _ Ha) (W_El _ _ _ _ Hb))
      (gsem_W_El _ _ _ _ Ha Ga) (gsem_W_El _ _ _ _ Hb Gb)).
  - exact (TE_sym _ _ _ _ (TE_El_sigma _ _ _ _ _ Ht)).
  - exact (gcode_bind_read TSigma csigma eval_csigma rb_csigma (fun _ _ _ _ => eq_refl) nf_csigma _ _ _ _ _ Ha Hb Ga Gb Ht).
Qed.

(** * Examples *)

(** The code of [bool → bool] is glued at the first universe. *)
Example gsem_T_cpi_bool : gsem_tm [] [] (cpi (cbool 0) (cbool 0)) (TU 0).
Proof.
  pose proof (T_cbool [] [] 0 (C_nil _)) as Ta.
  pose proof (C_cons _ _ _ (C_nil []) (W_El _ _ _ _ Ta)) as Wc.
  exact (gsem_T_cpi _ _ _ _ _ Ta (T_cbool _ _ _ Wc) (gsem_T_cbool _ _ _ (C_nil _)) (gsem_T_cbool _ _ _ Wc)).
Qed.
