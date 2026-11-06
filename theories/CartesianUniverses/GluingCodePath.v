(** The semantic rule of C4's code of a path type: its decoding is the path type
    at its line's decoding, and its readback is the code of its line's readback,
    under the fresh dimension, and of its endpoints' at the line's decoding. Part
    (n4d8c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSemCodesPath.v, the same rule in the
    completeness model, and C4-SNe's CompCodes.v (CartesianUniverses_SNe), whose
    [stm_cpath] is such a rule.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingUniv, CartesianUniverses.GluingPathRules,
    CartesianUniverses.ContextLaws, CartesianUniverses.NbeAgree,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeSemCodesPath, CartesianUniverses.NbeShiftLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingUniv GluingPathRules.
From Loquat.CartesianUniverses Require Import ContextLaws NbeAgree NbePerLaws NbeRegular NbeSemCodesPath NbeShiftLaws.
Import ListNotations.

(** The parts of a code of paths read back, as normal forms of their instances,
    the line at the fresh dimension. *)
Lemma gcode_path_parts phi Gamma l a a0 a1 Delta tau rho delta :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
  has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) -> has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
  gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
  gsem_tm phi Gamma a0 (TEl (tm_dsubst1 d0 a)) -> gsem_tm phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
  genv phi Gamma Delta tau rho delta ->
  exists ta t0 t1,
    urb l (ceval a (cenv_shift dshift (cenv_shift dvar rho)) (dscons (dvar 0) (dcomp dshift (dcomp dvar delta)))) ta /\
    crb (TEl a) (cenv_shift dvar rho) (dscons d0 (dcomp dvar delta)) (ceval a0 (cenv_shift dvar rho) (dcomp dvar delta)) t0 /\
    crb (TEl a) (cenv_shift dvar rho) (dscons d1 (dcomp dvar delta)) (ceval a1 (cenv_shift dvar rho) (dcomp dvar delta)) t1 /\
    nf_of (dshift_ctx Delta) (TU l) (tm_subst (dlift tau) (tm_dsubst (dup delta) a)) ta /\
    nf_of Delta (TEl (tm_dsubst1 d0 (tm_subst (dlift tau) (tm_dsubst (dup delta) a)))) (tm_subst tau (tm_dsubst delta a0)) t0 /\
    nf_of Delta (TEl (tm_dsubst1 d1 (tm_subst (dlift tau) (tm_dsubst (dup delta) a)))) (tm_subst tau (tm_dsubst delta a1)) t1.
Proof.
  intros Ha T0 T1 Ga G0 G1 Hg; pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (W_El _ _ _ _ Ha) as WA.
  pose proof (W_path _ _ _ _ _ WA T0 T1) as HT.
  pose proof (gsem_W_El _ _ _ _ Ha Ga) as IA.
  destruct (gpath_at_intro _ _ _ _ _ HT IA) as (k & Hat).
  { intros [|] Delta' tau' rho' delta' Hg'.
    - exact (gl_line_of _ _ _ _ _ _ _ _ d1 WA T1 IA G1 Hg').
    - exact (gl_line_of _ _ _ _ _ _ _ _ d0 WA T0 IA G0 Hg'). }
  destruct (Hat _ _ _ _ Hg) as (_ & _ & _ & Hb).
  destruct (Hb false) as (t0 & C0 & N0); destruct (Hb true) as (t1 & C1 & N1).
  pose proof (genv_line (dvar 0) _ _ _ _ _ _ (genv_stage dshift _ _ _ _ _ _ Hg)) as Hl.
  destruct (gsem_univ_read _ _ _ _ _ _ _ _ Ha Ga Hl) as (ta & Ua & Na).
  rewrite <- tm_line_later, tm_ren_id, tm_dsubst_dscons_shift, dctx_dshift in Na.
  pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) as Es.
  pose proof (dcomp_id_l delta) as Qd.
  exists ta, t0, t1; split; [| split; [| split; [| split; [exact Na | split; [exact N0 | exact N1]]]]].
  - refine (urb_eq _ _ _ _ (proj1 (creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ Gr)))) _ Ua).
    apply comp_eq_eval.
    + exact (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift dshift _ _ Es)).
    + apply dscons_seq; intros n; exact (f_equal (dsubst dshift) (eq_sym (Qd n))).
  - exact (crb_move _ _ _ _ _ _ _ _ Es (dscons_seq _ _ _ (seq_sym _ _ Qd)) (comp_eq_eval _ _ _ _ _ Es (seq_sym _ _ Qd)) C0).
  - exact (crb_move _ _ _ _ _ _ _ _ Es (dscons_seq _ _ _ (seq_sym _ _ Qd)) (comp_eq_eval _ _ _ _ _ Es (seq_sym _ _ Qd)) C1).
Qed.

(** * The rule *)

Theorem gsem_T_cpath phi Gamma l a a0 a1 :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
  has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) -> has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
  gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
  gsem_tm phi Gamma a0 (TEl (tm_dsubst1 d0 a)) -> gsem_tm phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
  gsem_tm phi Gamma (cpath a a0 a1) (TU l).
Proof.
  intros Ha T0 T1 Ga G0 G1; pose proof (T_cpath _ _ _ _ _ _ Ha T0 T1) as Ht.
  apply (gsem_code _ _ _ (TPath (TEl a) a0 a1)).
  - intros n rho delta; reflexivity.
  - exact Ht.
  - exact (gsem_W_path _ _ _ _ _ (W_path _ _ _ _ _ (W_El _ _ _ _ Ha) T0 T1) (gsem_W_El _ _ _ _ Ha Ga) G0 G1).
  - exact (TE_sym _ _ _ _ (TE_El_path _ _ _ _ _ _ Ht)).
  - intros Delta tau rho delta Hg m n Hn; pose proof Hg as (_ & _ & _ & Gr & _).
    destruct (gcode_path_parts _ _ _ _ _ _ _ _ _ _ Ha T0 T1 Ga G0 G1 Hg) as (ta & t0 & t1 & Ua & C0 & C1 & Na & N0 & N1).
    pose proof (urb_cpath_of _ _ _ _ _ _ _ _ _ Gr Ua C0 C1) as U.
    assert (Hu : urb l (ceval (cpath a a0 a1) rho delta) n).
    { exists m; rewrite (readback_univ_any m l (fun _ => vbot) dvar (cat rho m) delta); exact Hn. }
    rewrite (urb_unique _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) Hu U).
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ht) as Ti; cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Ti |- *.
    exact (nf_cpath _ _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Ti) Na N0 N1).
Qed.

(** * Examples *)

(** The code of the constant path type at [true] is glued at the first universe. *)
Example gsem_T_cpath_bool : gsem_tm [] [] (cpath (cbool 0) ttrue ttrue) (TU 0).
Proof.
  pose proof (T_true [] [] (C_nil [])) as Tt.
  pose proof (TE_sym _ _ _ _ (TE_El_bool [] [] 0 (C_nil []))) as Eb.
  pose proof (gsem_conv _ _ _ _ _ Eb Tt (gsem_T_true _ _)) as Gt.
  exact (gsem_T_cpath _ _ _ _ _ _ (T_cbool (cshift_ctx []) (dshift_ctx []) 0 (C_nil [])) (T_conv _ _ _ _ _ Tt Eb)
    (T_conv _ _ _ _ _ Tt Eb) (gsem_T_cbool _ _ _ (C_nil [])) Gt Gt).
Qed.
