(** The normal forms of C4-SNe's normalization function at [bool], the
    universe and path types, in terms of their parts: the normal type
    of a path type is the path type of the normal line, in the context
    weakened by a dimension, and of the normal endpoints at the line's
    instances; a term of a path type normalizes to the path abstraction
    of the normal form of its application to the fresh dimension.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4b) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments").

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Fuel,
    CartesianUniverses_SNe.EvalSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses_SNe Require Export Fuel EvalSubst.
Import ListNotations.

(** * The environment of a context weakened by a dimension *)

Lemma env_dshift Gamma xi :
  erel (venv dshift (env Gamma xi)) (env (dshift_ctx Gamma) xi).
Proof.
  revert xi; induction Gamma as [| A Gamma IH]; intros xi [| n] s s' Hs;
    cbn [env dshift_ctx map venv vshift econs]; [reflexivity | reflexivity | |].
  - apply rreflect_rteq.
    eapply rteq_trans; [apply (evalty_nat A _ dvar dshift (env_ext _ _) s s' Hs) |].
    eapply rteq_trans;
      [apply (evalty_ext A _ (env (dshift_ctx Gamma) (fun n => xi (S n))) _ (dcomp dvar dshift));
         [apply IH | intros n; reflexivity | apply seq_refl] |].
    apply (trel_sym _ _ (evalty_dsubst A _ dvar dshift (env_ext _ _))), seq_refl.
  - apply (IH (fun n => xi (S n)) n s s' Hs).
Qed.

(** * The line and endpoints of a path type *)

(** The line of an evaluated path type reads as the line evaluated in
    the context weakened by a dimension. *)
Lemma tline_path Gamma A a0 a1 sigma :
  rteq (tline (evalty (TPath A a0 a1) (env Gamma (fun n => n)) dvar) sigma)
    (evalty A (env (dshift_ctx Gamma) (fun n => n)) dvar sigma).
Proof.
  set (E := env Gamma (fun n => n)); set (E' := env (dshift_ctx Gamma) (fun n => n)).
  unfold tline, rline; cbn [evalty].
  eapply rteq_trans;
    [apply (evalty_ext A _ (venv sigma (venv dshift E)) _ (dcomp sigma dvar));
       [apply erel_venv_comp; [apply env_ext | apply seq_refl] | intros [| n]; reflexivity
       | apply seq_refl] |].
  eapply rteq_trans;
    [apply (evalty_ext A _ (venv sigma E') _ (dcomp sigma dvar));
       [apply erel_venv; [apply env_dshift | apply seq_refl] | apply seq_refl | apply seq_refl] |].
  eapply rteq_trans; [apply (trel_sym _ _ (evalty_nat A E' dvar sigma (env_ext _ _))); apply seq_refl |].
  apply evalty_ext; [apply env_ext | apply seq_refl | apply dcomp_id_l].
Qed.

(** Its instances at [0] and [1] read as the line's instances. *)
Lemma tend_path r Gamma A a0 a1 sigma : r = d0 \/ r = d1 ->
  rteq (tend r (evalty (TPath A a0 a1) (env Gamma (fun n => n)) dvar) sigma)
    (evalty (ty_dsubst1 r A) (env Gamma (fun n => n)) dvar sigma).
Proof.
  intros Hr; set (E := env Gamma (fun n => n)).
  unfold tend, rline; cbn [evalty].
  apply rteq_sym.
  eapply rteq_trans; [apply (evalty_dsubst A E dvar (dscons r dvar) (env_ext _ _)); apply seq_refl |].
  eapply rteq_trans; [apply (evalty_ext A E E _ _ (env_ext _ _) (seq_refl _) sigma (dcomp dvar sigma));
    apply seq_sym, dcomp_id_l |].
  eapply rteq_trans;
    [apply (evalty_nat A E (dcomp dvar (dscons r dvar)) sigma (env_ext _ _) dvar dvar (seq_refl _)) |].
  apply evalty_ext; [apply erel_venv; [apply env_ext | apply seq_refl] | | apply seq_refl].
  intros [| n]; [destruct Hr as [-> | ->]; reflexivity |].
  unfold dcomp; cbn; reflexivity.
Qed.

(** * Normal types *)

Lemma normty_bool Gamma : normty Gamma TBool = TBool.
Proof. reflexivity. Qed.

Lemma normty_U Gamma l : normty Gamma (TU l) = TU 0.
Proof. reflexivity. Qed.

(** The normal type of a path type is the path type of its normal line,
    in the context weakened by a dimension, and of its normal endpoints
    at the line's instances at [0] and [1]. *)
Theorem normty_path Gamma A a0 a1 :
  normty Gamma (TPath A a0 a1) =
  TPath (normty (dshift_ctx Gamma) A) (norm Gamma (ty_dsubst1 d0 A) a0)
    (norm Gamma (ty_dsubst1 d1 A) a1).
Proof.
  set (E := env Gamma (fun n => n)); set (E' := env (dshift_ctx Gamma) (fun n => n)).
  set (T := evalty (TPath A a0 a1) E dvar).
  assert (HT : tren dvar T T) by (apply evalty_rren, env_rren).
  (* the depths of the parts, for the fuel *)
  assert (D : rdepth (evalty A E' dvar dvar) = rdepth (tline T dvar))
    by (apply rdepth_rteq, rteq_sym, tline_path).
  rewrite rdepth_tline in D by exact HT.
  assert (D0 : rdepth (evalty (ty_dsubst1 d0 A) E dvar dvar) = rdepth (tend d0 T dvar))
    by (apply rdepth_rteq, rteq_sym, tend_path; left; reflexivity).
  assert (D1 : rdepth (evalty (ty_dsubst1 d1 A) E dvar dvar) = rdepth (tend d1 T dvar))
    by (apply rdepth_rteq, rteq_sym, tend_path; right; reflexivity).
  unfold normty at 1; fold E; fold T; unfold tfuel.
  change (T dvar) with (RTPath (fun r => evalty A (venv dvar E) (dscons r (dcomp dvar dvar)) dvar)
    (eval a0 E dvar dvar) (eval a1 E dvar dvar)).
  cbn [readback_ty].
  change (match T dvar with | RTBool => TBool | RTPath _ _ _ => ?X | RTU => TU 0
          | RTNe e => TEl e end) with X.
  set (L := fun r => evalty A (venv dvar E) (dscons r (dcomp dvar dvar)) dvar).
  change (rline (T dvar) (dvar 0)) with (L (dvar 0)) in D.
  change (tend d0 T dvar) with (L d0) in D0; change (tend d1 T dvar) with (L d1) in D1.
  set (k := rdepth (RTPath L (eval a0 E dvar dvar) (eval a1 E dvar dvar))).
  assert (Hk : k = S (rdepth (L (dvar 0)) + rdepth (L d0) + rdepth (L d1)
                      + vdepth (eval a0 E dvar dvar) + vdepth (eval a1 E dvar dvar)))
    by reflexivity.
  clearbody k.
  f_equal.
  - rewrite <- (normty_fuel (dshift_ctx Gamma) A k); [| unfold tfuel; fold E'; lia].
    apply readback_ty_ext; intros sigma; apply tline_path.
  - rewrite <- (norm_fuel Gamma (ty_dsubst1 d0 A) a0 k); [| unfold fuel; fold E; lia].
    apply readback_ext; intros sigma; [apply tend_path; left; reflexivity | apply req_refl].
  - rewrite <- (norm_fuel Gamma (ty_dsubst1 d1 A) a1 k); [| unfold fuel; fold E; lia].
    apply readback_ext; intros sigma; [apply tend_path; right; reflexivity | apply req_refl].
Qed.

(** * Terms of a path type *)

(** The line of the value of a term reads as the value of its
    application to the fresh dimension, in the context weakened by a
    dimension. *)
Lemma vline_path Gamma t sigma :
  req (vline (eval t (env Gamma (fun n => n)) dvar) sigma)
    (eval (papp (tm_dshift t) (dvar 0)) (env (dshift_ctx Gamma) (fun n => n)) dvar sigma).
Proof.
  set (E := env Gamma (fun n => n)); set (E' := env (dshift_ctx Gamma) (fun n => n)).
  unfold vline; cbn [eval]; apply rapp_req, req_sym.
  eapply req_trans; [apply (eval_dsubst t E' dvar dshift (env_ext _ _)); apply seq_refl |].
  eapply req_trans;
    [apply (eval_ext t E' (venv dshift E) _ (dcomp dshift dvar));
       [intros n; apply vrel_sym, env_dshift | intros n; reflexivity | apply seq_refl] |].
  apply (vrel_sym _ _ (eval_nat t E dvar dshift (env_ext _ _))), seq_refl.
Qed.

(** A term of a path type normalizes to the path abstraction of the
    normal form, at the line, of its application to the fresh
    dimension. *)
Theorem norm_path Gamma A a0 a1 t :
  norm Gamma (TPath A a0 a1) t =
  plam (norm (dshift_ctx Gamma) A (papp (tm_dshift t) (dvar 0))).
Proof.
  set (E := env Gamma (fun n => n)); set (E' := env (dshift_ctx Gamma) (fun n => n)).
  set (T := evalty (TPath A a0 a1) E dvar); set (v := eval t E dvar).
  assert (HT : tren dvar T T) by (apply evalty_rren, env_rren).
  assert (Hv : vren dvar v v) by (apply eval_rren, env_rren).
  (* the depths of the parts, for the fuel *)
  assert (D : rdepth (evalty A E' dvar dvar) = rdepth (tline T dvar))
    by (apply rdepth_rteq, rteq_sym, tline_path).
  rewrite rdepth_tline in D by exact HT.
  assert (V : vdepth (eval (papp (tm_dshift t) (dvar 0)) E' dvar dvar) = vdepth (vline v dvar))
    by (apply vdepth_req, req_sym, vline_path).
  rewrite vdepth_vline in V by exact Hv.
  pose proof (vdepth_rapp (v dvar)) as V'.
  unfold norm at 1; fold E; fold T; fold v; unfold fuel.
  change (T dvar) with (RTPath (fun r => evalty A (venv dvar E) (dscons r (dcomp dvar dvar)) dvar)
    (eval a0 E dvar dvar) (eval a1 E dvar dvar)).
  cbn [readback].
  change (match T dvar with | RTPath _ _ _ => ?X | RTU => _ | _ => _ end) with X.
  set (L := fun r => evalty A (venv dvar E) (dscons r (dcomp dvar dvar)) dvar).
  change (rline (T dvar) (dvar 0)) with (L (dvar 0)) in D.
  set (k := rdepth (RTPath L (eval a0 E dvar dvar) (eval a1 E dvar dvar)) + vdepth (v dvar)).
  assert (Hk : k = S (rdepth (L (dvar 0)) + rdepth (L d0) + rdepth (L d1)
                      + vdepth (eval a0 E dvar dvar) + vdepth (eval a1 E dvar dvar))
                   + vdepth (v dvar))
    by reflexivity.
  clearbody k; f_equal.
  rewrite <- (norm_fuel (dshift_ctx Gamma) A (papp (tm_dshift t) (dvar 0)) k);
    [| unfold fuel; fold E'; lia].
  apply readback_ext; intros sigma; [apply tline_path | apply vline_path].
Qed.
