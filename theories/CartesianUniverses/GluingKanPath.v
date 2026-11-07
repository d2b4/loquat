(** The Kan predicate of C4's gluing family (GluingKan.v) at path lines ([gkan_path]), from
    it at the line with its two dimensions exchanged: a composition at a path type equals
    [com_path]'s [plam] of the composition at that line, whose premises
    GluingKanPathTube.v gives, and which applied at a dimension is that composition
    there. Part (n4e4e) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPath.v (CartesianCircle), whose
    [glued_com_at_path] is this at a line's size. Departure: the clause at the target
    names its own parts, so each is met through the closure ([tyof_unique]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanPathTube.
From Loquat.CartesianUniverses Require Import NbePlam Presupposition GluingKanTieValid.
Import ListNotations.

(** * What the case reads of the line *)

(** The predicates at the line with its two dimensions exchanged, at every stage. *)
Definition gpath_parts_kan (l : nat) (A1 : ty) (rho : cenv) (delta : stage) : Prop :=
  ckan_at l (ty_dsubst dswap A1) (ty_dsubst dswap A1) (cenv_shift dshift rho) (cenv_shift dshift rho) (dup delta) /\
  (forall s, ckan_at l (ty_dsubst dswap A1) (ty_dsubst dswap A1) (cenv_shift s (cenv_shift dshift rho))
     (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta))) /\
  (forall s, gkan l (ty_dsubst dswap A1) (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta))).

(** * The composition, applied *)

Section Case.
Variables (l : nat) (A1 : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TPath A1 a0 a1) rho delta Delta A' r r' a t b T B).

Local Notation q := (dsubst delta r).
Local Notation q' := (dsubst delta r').
Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dup delta).
Local Notation X := (ty_dsubst dswap A1).
Local Notation Kc := (com X (dshift_dim r) (dshift_dim r') (com_path_cof a) (com_path_tube a0 a1 a T) (com_path_base B)).

Let GE : cereg Eg := cereg_shift dshift _ G.

(** At a dimension, a composition's value is the inner composition's there. *)
Lemma gk_value y : cper A1 rho (dscons y (dscons q' delta))
  (cpapp (ceval (com (TPath A1 a0 a1) r r' a T B) rho delta) y) (ceval Kc rho (dscons y delta)).
Proof.
  pose proof (cper_path_at _ _ _ _ _ _ _ y G (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ G H)) as P.
  pose proof (ccof_com_path A1 a0 a1 r r' a T B rho delta G) as C.
  rewrite com_path_parts in C.
  assert (Rv : creg (ceval (com (TPath A1 a0 a1) r r' a T B) rho delta)) by apply creg_eval, G.
  assert (Rp : creg (ceval (plam Kc) rho delta)) by apply creg_eval, G.
  refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_papp_plam _ _ _ _ G) _).
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_papp _ _ Rp) (ccof_papp _ _ _ Rv Rp C) P).
Qed.

Lemma gk_stage y : seq (dcomp (dscons y dvar) Dg) (dscons y delta).
Proof.
  intros [| i]; [reflexivity |].
  exact (eq_trans (dsubst_dscons_shift _ _ _) (dsubst_id _)).
Qed.

Lemma gk_env y : ceenv (cenv_shift (dscons y dvar) Eg) rho.
Proof.
  refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ G _) (ceenv_shift_dvar _ G))).
  intros i; reflexivity.
Qed.

Lemma gk_inner_value y : comp_eq (comp_shift (dscons y dvar) (ceval Kc Eg Dg)) (ceval Kc rho (dscons y delta)).
Proof.
  refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) _).
  apply comp_eq_eval; [exact (gk_env y) | exact (gk_stage y)].
Qed.
End Case.

(** * The case *)

Theorem gkan_path l A1 a0 a1 rho delta : cereg rho -> gpath_parts_kan l A1 rho delta -> gkan l (TPath A1 a0 a1) rho delta.
Proof.
  intros Gr (K0 & KX & GX) Delta A' r r' a t b T B H.
  destruct (gpath_line_parts l A1 a0 a1 rho delta Delta A' r r' a t b T B H) as (L & c0 & c1 & PA & EA & DA & QL & Hl).
  destruct (gty_one_end _ _ _ _ _ _ (dsubst delta r') Gr (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar _)) as (P & E & D & Hp).
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D) as (PA' & EA' & DA' & SP & SE).
  destruct (proj1 (SP _ _) Hp) as (Ty & T1 & t0 & t1 & Q & Parts).
  exists P, E; split; [exact D |].
  apply (proj2 (SE _ _ _ _)).
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Kan.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Kan) as Hu.
  assert (GE : cereg (cenv_shift dshift rho)) by apply cereg_shift, Gr.
  assert (Rc : creg (ceval (com (TPath A1 a0 a1) r r' a T B) rho delta)) by apply creg_eval, Gr.
  split; [exact (conj Rc (conj Hu Ty)) |].
  exists T1, t0, t1; split; [exact Q | split; [exact Parts |]].
  intros y.
  set (q' := dsubst delta r') in *.
  set (s := dscons y dvar).
  (* The inner composition, at the dimension. *)
  pose proof (gcom_gl _ _ _ _ _ _ _ _ _ _ _ _ _ GE GX KX
    (gpath_inner_prem l A1 a0 a1 rho delta Delta A' r r' a t b T B Gr H L c0 c1 PA EA DA QL Hl K0)) as Gl.
  rewrite (gx_dim delta r), (gx_dim delta r'), (gx_cof delta a) in Gl.
  destruct (Gl s) as (P2 & E2 & D2 & He2).
  assert (Ec : dctx s (dshift_ctx Delta) = Delta) by (unfold s; rewrite dctx_dscons_dshift, dctx_id; reflexivity).
  rewrite Ec in He2.
  assert (Gd : cereg (cenv_shift dvar rho)) by apply cereg_shift, Gr.
  assert (Gx : cereg (cenv_shift s (cenv_shift dshift rho))) by apply cereg_shift, GE.
  (* Along the model, to the line at the dimension. *)
  assert (Sl : seq (dscons q' (dcomp s (dup delta))) (dcomp s (dscons (dshift_dim q') (dup delta)))).
  { intros [| i]; [exact (eq_sym (eq_trans (dsubst_dscons_shift _ _ _) (dsubst_id _))) | reflexivity]. }
  assert (Sr : seq (dscons (s 0) (dscons q' (dcomp (dcomp s dshift) delta))) (dscons y (dcomp dvar (dscons q' delta)))).
  { intros [| [| i]]; [reflexivity | exact (eq_sym (dsubst_id _)) | apply dsubst_ext; intros; reflexivity]. }
  assert (Er : ceenv (cenv_shift (dcomp s dshift) rho) (cenv_shift dvar rho)) by (apply ceenv_shift_seq; [exact Gr | intros i; reflexivity]).
  pose proof (gx_cteq l A1 a0 a1 rho delta Delta A' r r' a t b T B Gr H s q') as C.
  pose proof (cteq_sym _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Gx C) as C1.
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gx (cereg_shift _ _ Gr) Gx Gd (ceenv_refl _) Sl Er Sr C1) as C2.
  assert (Sv : seq (dscons y (dscons q' delta)) (dscons y (dcomp dvar (dscons q' delta)))).
  { intros [| i]; [reflexivity | exact (eq_sym (dcomp_id_l _ i))]. }
  pose proof (cper_eenv _ _ _ _ _ _ _ Gr Gd (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) Sv (gk_value l A1 a0 a1 rho delta Delta A' r r' a t b T B Gr H y)) as Pv.
  pose proof (cper_sym _ _ _ _ _ Gd Pv) as Pw.
  apply (cper_l_eq _ _ _ _ _ _ Gd (creg_shift _ _ (creg_eval _ _ _ GE)) (comp_eq_sym _ _ (gk_inner_value A1 a0 a1 rho delta r r' a T B Gr y))) in Pw.
  pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gx Gd C2 Pw (ex_intro _ _ (ex_intro _ _ (conj D2 He2)))) as G3.
  pose proof (cper_refl _ _ _ _ _ Gd (cper_refl _ _ _ _ _ Gd Pv)) as Pr.
  pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ Gd Pr (DA' dvar y) G3) as He3.
  (* The type and the term. *)
  pose proof (proj1 Parts dvar y) as Pt; rewrite dctx_id in Pt.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gd (ceenv_refl _) (seq_refl _)
    (glu_tm_tyof _ _ _ _ _ _ _ (DA' dvar y) Gd _ _ _ _ He3) (glu_tyof _ _ _ _ _ _ _ (DA' dvar y) Gd _ _ Pt)) as EZ.
  refine (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (DA' dvar y) Gd He3 EZ _).
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ Kan QL) as K1.
  pose proof (E_conv _ _ _ _ _ _ (kan_ok_com_eq _ _ _ _ _ _ _ _ Kan QL) (ty_eq_dsubst1 [] _ _ _ q' QL)) as e1.
  pose proof (E_trans _ _ _ _ _ _ e1 (E_com_path _ _ _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ K1))) as e3.
  rewrite com_path_parts in e3.
  assert (Elx : ty_dsubst1 (dshift_dim q') (ty_dsubst dswap L) = ty_dsubst (dup (dscons q' dvar)) L).
  { unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| [| i]]; reflexivity. }
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ K1)) as Hb; rewrite Elx in Hb.
  pose proof (E_papp _ _ _ _ _ _ _ _ _ e3 (Entailment.E_refl _ y)) as e4.
  pose proof (E_path_beta _ _ _ _ _ _ y (proj2 (tm_eq_has_ty _ _ _ _ _ e3)) Hb) as e5.
  assert (ET : ty_dsubst s (ty_dsubst1 (dshift_dim q') (ty_dsubst dswap L)) = ty_dsubst1 y (ty_dsubst (dup (dscons q' dvar)) L)).
  { rewrite Elx; reflexivity. }
  fold q'; rewrite ET.
  exact (E_sym _ _ _ _ _ (E_trans _ _ _ _ _ _ e4 e5)).
Qed.

(** * Examples *)

(** The case at paths in [bool] needs only the predicates at [bool]. *)
Example gkan_path_bool l a0 a1 rho delta : cereg rho -> gkan l (TPath TBool a0 a1) rho delta.
Proof.
  intros G; assert (GE : cereg (cenv_shift dshift rho)) by apply cereg_shift, G.
  apply gkan_path; [exact G |].
  refine (conj (ckan_at_bool _ _ _ _ GE GE) (conj (fun s => ckan_at_bool _ _ _ _ (cereg_shift _ _ GE) (cereg_shift _ _ GE))
    (fun s => gkan_bool _ _ _ (cereg_shift _ _ GE)))).
Qed.
