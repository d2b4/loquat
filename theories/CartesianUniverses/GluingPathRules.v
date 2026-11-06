(** The semantic rules of C4's path types (GluingSemantic.v): formation,
    abstraction over a dimension and application to a dimension, at the parts of
    GluingPathParts.v. An abstraction's endpoints are its body's instances along
    the model and judgmental equality, and its applications its body's, along β;
    an application reads the parts its argument's clause names. Part (n4d5) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPaths.v (CartesianCircle).
    Departures: as in GluingPiRules.v, levels stand where C3 has shapes, and a
    term's judgment names no instance type.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPathParts,
    CartesianUniverses.ContextLaws, CartesianUniverses.GluingInversion,
    CartesianUniverses.GluingPartsElim, CartesianUniverses.GluingReflectPath,
    CartesianUniverses.GluingTeq, CartesianUniverses.Inversion,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeLineInstance,
    CartesianUniverses.NbePlam, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSemPath, CartesianUniverses.Presupposition,
    CartesianUniverses.SubstLaws, CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingPathParts.
From Loquat.CartesianUniverses Require Import ContextLaws GluingInversion GluingPartsElim GluingReflectPath GluingTeq Inversion
  NbeKanFill NbeLineInstance NbePlam NbeSemDsubst NbeSemPath Presupposition SubstLaws SyntaxLaws.
Import ListNotations.

(** * Formation *)

(** A line's closure at a dimension is its instance's. *)
Lemma cteq_line_inst k A rho delta r : cereg rho ->
  cteq k A rho (dscons (dsubst delta r) delta) A rho (dscons (dsubst delta r) delta) ->
  cteq k A rho (dscons (dsubst delta r) delta) (ty_dsubst1 r A) rho delta.
Proof.
  intros Gr C.
  exact (cteq_dsubst_r _ _ _ _ _ (dscons r dvar) rho delta Gr Gr
    (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gr Gr Gr Gr (ceenv_refl _) (seq_refl _) (ceenv_refl _) (seq_dsubst1 delta r) C)).
Qed.

(** An endpoint glued at the line's instance is glued at the line. *)
Lemma gl_line_of phi Gamma Delta tau rho delta A a r : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty phi Gamma a (ty_dsubst1 r A) -> gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  gsem_tm phi Gamma a (ty_dsubst1 r A) -> genv phi Gamma Delta tau rho delta ->
  exists l, gl l A rho (dscons (dsubst delta r) delta) Delta (ty_subst tau (ty_dsubst (dscons (dsubst delta r) delta) A))
    (tm_subst tau (tm_dsubst delta a)) (ceval a rho delta).
Proof.
  intros WA Ta (la & IA) Ia Hg; pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_line (dsubst delta r) _ _ _ _ _ _ Hg) as Hl.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) Hl) as (k & C).
  destruct (Ia _ _ _ _ Hg) as (l & T & G).
  exists (max l k).
  refine (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (IA _ _ _ _ Hl)
    (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_sym _ _ _ _ _ _ _ Gr Gr (cteq_line_inst _ _ _ _ _ Gr C)) _ G)).
  exact (proj1 (cper_ty1 _ _ _ _ _ _ Gr) (genv_tm_cper _ _ _ _ _ _ _ _ Ta Hg)).
Qed.

Theorem gsem_W_path phi Gamma A a0 a1 : wf_ty phi Gamma (TPath A a0 a1) ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  gsem_tm phi Gamma a0 (ty_dsubst1 d0 A) -> gsem_tm phi Gamma a1 (ty_dsubst1 d1 A) ->
  gsem_ty phi Gamma (TPath A a0 a1).
Proof.
  intros HT IA I0 I1.
  destruct (wf_path_inv _ _ _ _ _ HT) as (WA & T0 & T1).
  destruct (gpath_at_intro _ _ _ _ _ HT IA) as (l & H).
  { intros [|] Delta tau rho delta Hg.
    - exact (gl_line_of _ _ _ _ _ _ _ _ d1 WA T1 IA I1 Hg).
    - exact (gl_line_of _ _ _ _ _ _ _ _ d0 WA T0 IA I0 Hg). }
  apply (gsem_ty_intro _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & Hp & Hy & _).
  eexists; eexists; split; [exact (glu_path _ _ _ _ _ _ _ _ _ _ _ TA (gty_same_refl _) (gtm_same_refl _)) |].
  split; [exact Hy |].
  do 3 eexists; split; [exact (TE_refl _ _ _ (genv_wf_ty _ _ _ _ _ _ Hg _ HT)) | exact Hp].
Qed.

(** * Abstraction *)

(** An endpoint equal to the body's instance is glued at the line. *)
Lemma gl_line_eq phi Gamma Delta tau rho delta A t a r : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A -> tm_eq phi Gamma (tm_dsubst1 r t) a (ty_dsubst1 r A) ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  genv phi Gamma Delta tau rho delta ->
  exists l, gl l A rho (dscons (dsubst delta r) delta) Delta (ty_subst tau (ty_dsubst (dscons (dsubst delta r) delta) A))
    (tm_subst tau (tm_dsubst delta a)) (ceval a rho delta).
Proof.
  intros WA Ht Eq IA It Hg; pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_line (dsubst delta r) _ _ _ _ _ _ Hg) as Hl.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) Hl) as (k & C).
  destruct (gsem_tm_inst _ _ _ _ IA It _ _ _ _ Hl) as (l & G).
  pose proof (proj1 (cper_ty1 _ _ _ _ _ _ Gr) (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ Eq Hg)) as P.
  pose proof (proj1 (cper_l_dsubst _ _ _ _ _ _ _ _ _ Gr Gr (creg_eval a _ delta Gr) (seq_sym _ _ (seq_dsubst1 delta r))) P) as P'.
  pose proof (genv_tm_eq _ _ _ _ _ _ Hg _ _ _ Eq) as Es.
  rewrite tm_dsubst_dsubst1, tm_subst_dsubst1, tm_line_inst, ty_dsubst_dsubst1, ty_subst_dsubst1, ty_line_inst in Es.
  exists (max l k).
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C P' G) (tm_eq_ty_refl _ _ _ _ Es) Es).
Qed.

Theorem gsem_T_plam phi Gamma A t a0 a1 : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) -> tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  gsem_tm phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros WA Ht E0 E1 IA It.
  pose proof (T_plam _ _ _ _ _ _ WA Ht E0 E1) as Tp.
  pose proof (has_ty_wf_ty _ _ _ _ Tp) as HT.
  destruct (gpath_at_intro _ _ _ _ _ HT IA) as (l & H).
  { intros [|] Delta tau rho delta Hg.
    - exact (gl_line_eq _ _ _ _ _ _ _ _ _ d1 WA Ht E1 IA It Hg).
    - exact (gl_line_eq _ _ _ _ _ _ _ _ _ d0 WA Ht E0 IA It Hg). }
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & Hp & Hy & _).
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tp) as Tl.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'.
  eexists; eexists; split; [exact (glu_path _ _ _ _ _ _ _ _ _ _ _ TA (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Tl, HT' |- *.
  split; [exact (conj (creg_eval _ _ _ Gr) (conj Tl Hy)) |].
  do 3 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hp |]].
  (* The body, along β, at each dimension. *)
  intros r.
  pose proof (genv_line r _ _ _ _ _ _ Hg) as Hl.
  destruct (gsem_tm_inst _ _ _ _ IA It _ _ _ _ Hl) as (l1 & Gt).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) Hl) as (k & C).
  pose proof (creg_papp _ r (creg_eval (plam t) _ delta Gr)) as Rc.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gr Rc (ccof_sym _ _ (ccof_papp_plam t rho delta r Gr)) (genv_tm_cper _ _ _ _ _ _ _ _ Ht Hl)) as P.
  pose proof (cereg_shift dvar _ Gr) as G1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))
    (dscons_seq r _ _ (seq_sym _ _ (dcomp_id_l delta))) Rc (comp_eq_refl _) (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C P Gt)) as G.
  pose proof (E_path_beta _ _ _ _ _ _ r Tl (genv_line_has_ty _ _ _ _ _ _ _ _ Hg Ht)) as Eb.
  rewrite tm_line_inst, ty_line_inst in Eb.
  rewrite ty_line_inst.
  exact (gl_self _ _ _ _ _ _ _ _ _ _ _ G1 Rc (TA dvar r)
    (gl_conv _ _ _ _ _ _ _ _ _ _ G1 G (tm_eq_ty_refl _ _ _ _ Eb) (E_sym _ _ _ _ _ Eb))).
Qed.

(** * Application *)

Theorem gsem_T_papp phi Gamma A a0 a1 t r : has_ty phi Gamma t (TPath A a0 a1) ->
  gsem_tm phi Gamma t (TPath A a0 a1) -> gsem_tm phi Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  intros Tt It Delta tau rho delta Hg.
  pose proof (has_ty_wf_ty _ _ _ _ Tt) as HT.
  destruct (wf_path_inv _ _ _ _ _ HT) as (WA & _).
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (It _ _ _ _ Hg) as (l1 & X & Gt); cbn [tm_dsubst tm_subst].
  pose proof (creg_eval t _ delta Gr) as Rt.
  (* The parts that the path's clause names. *)
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HT) Hg) as (k & (R & D)).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P0 & E0 & D0).
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D0) as (PA & EA & DA & _ & SE).
  destruct (proj1 (SE _ _ _ _) (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr Rt D0 Gt)) as (_ & T1 & t0 & t1 & _ & Hp & _).
  pose proof (gl_papp (max k l1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar (dsubst delta r) Gr Rt
    (fun s r0 => glu_cumu k _ _ _ _ _ _ (Nat.le_max_l k l1) (DA s r0)) Hp
    (gl_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_r k l1) Gt)) as G0.
  rewrite dctx_id, tm_dsubst_id in G0.
  (* Along the model, to the instance's closure. *)
  pose proof (creg_papp _ (dsubst delta r) Rt) as Rp.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_shift dvar _ Gr) Gr (ceenv_shift_dvar _ Gr)
    (dscons_seq _ _ _ (dcomp_id_l delta)) Rp (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ Rt)) G0) as G1.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) (genv_line (dsubst delta r) _ _ _ _ _ _ Hg)) as (k' & C).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr Rp (ccof_eval_papp t r rho delta Gr)
    (genv_tm_cper _ _ _ _ _ _ _ _ (T_papp _ _ _ _ _ _ r Tt) Hg)) as Pc.
  eexists; eexists; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_line_inst _ _ _ _ _ Gr C) Pc G1).
Qed.

(** * Examples *)

(** The constant path at [true], applied at an end, is glued to its value in the
    empty context. *)
Example gsem_refl_true rho : cereg rho ->
  exists l, gl l TBool rho dvar [] TBool (papp (plam ttrue) d0) (ceval (papp (plam ttrue) d0) rho dvar).
Proof.
  intros Gr.
  pose proof (W_bool (cshift_ctx []) (dshift_ctx []) (C_nil [])) as HB.
  pose proof (T_true (cshift_ctx []) (dshift_ctx []) (C_nil [])) as Tt.
  pose proof (Typing.E_refl [] [] ttrue TBool (T_true [] [] (C_nil []))) as Et.
  assert (Hp : gsem_tm [] [] (plam ttrue) (TPath TBool ttrue ttrue)).
  { exact (gsem_T_plam [] [] TBool ttrue ttrue ttrue HB Tt Et Et (gsem_W_bool _ _) (gsem_T_true _ _)). }
  destruct (gsem_T_papp [] [] TBool ttrue ttrue (plam ttrue) d0 (T_plam _ _ _ _ _ _ HB Tt Et Et) Hp
    _ _ _ _ (genv_nil _ Gr)) as (l & T & H).
  destruct (gsem_W_bool [] []) as (k & HT).
  exists l; exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (HT _ _ _ _ (genv_nil _ Gr)) H).
Qed.
