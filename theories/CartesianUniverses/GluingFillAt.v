(** Premises and fillers in C4's gluing family (Gluing.v), for the aligned composition at a Glue line:
    the composition's premises along equal lines ([gcom_prem_conv]), and the filler at a point, glued
    and tied to its value there ([gl_fill_at], [gtie_fill_at]). Part (n4e5f1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtFill.v (CartesianCircle), [glued_fill_at], whose
    filler is read at every substitution; here [gfill_gl] and [gfill_tie] (GluingKanStage.v) are read
    at the point's stage and moved along the model by [fill_cteq].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanStage.
From Loquat.CartesianUniverses Require Import NbeKanPiAny GluingKanAt.
Import ListNotations.

(** * Premises along equal lines *)

Lemma gty_one_conv l A rho delta Gamma T T' : cereg rho ->
  gty_one l A rho delta Gamma T -> ty_eq [] Gamma T T' -> gty_one l A rho delta Gamma T'.
Proof.
  intros Gr (P & E & D & Hp) Q; exists P, E; split; [exact D |].
  exact (proj1 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D Gr) _ _ _ Hp Q).
Qed.

Lemma gl_one_ty l A rho delta Gamma T T' u c : cereg rho ->
  gl_one l A rho delta Gamma T u c -> ty_eq [] Gamma T T' -> gl_one l A rho delta Gamma T' u c.
Proof.
  intros Gr (P & E & D & He) Q; exists P, E; split; [exact D |].
  exact (glu_tm_ty _ _ _ _ _ _ _ _ _ _ _ D Gr He Q).
Qed.

Theorem gcom_prem_conv l A rho delta Delta A1 A2 r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A1 r r' a t b T B -> ty_eq [] (dshift_ctx Delta) A1 A2 ->
  gcom_prem l A rho delta Delta A2 r r' a t b T B.
Proof.
  intros G H Q.
  assert (Qs : forall s x, ty_eq [] (dctx s Delta) (ty_dsubst (dscons x s) A1) (ty_dsubst (dscons x s) A2)).
  { intros s x; pose proof (ty_eq_dsubst (dscons x s) _ _ _ Q) as Q1; rewrite dctx_dscons_dshift in Q1; exact Q1. }
  assert (Q0 := ty_eq_dsubst1 [] _ _ _ (dsubst delta r) Q).
  pose proof (gl_typed _ _ _ _ _ _ _ _ (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Tb.
  constructor.
  - intros s x; exact (gty_one_conv _ _ _ _ _ _ _ (cereg_shift _ _ G) (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H s x) (Qs s x)).
  - exact (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) Q).
  - intros s x Hs; exact (gl_one_ty _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Hs) (Qs s x)).
  - intros s x Hs; exact (gtie_ty _ _ _ _ _ (Qs s x) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Hs)).
  - exact (gl_conv _ _ _ _ _ _ _ _ _ _ G (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H) Q0 (Typing.E_refl _ _ _ _ Tb)).
  - exact (gtie_ty _ _ _ _ _ Q0 (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  - exact (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - exact (gp_com _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - exact (gp_com_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - exact (gp_com_base _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - exact (gty_rel_conv _ _ _ _ _ _ (cereg_shift _ _ G) Q (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.

(** * The filler at a point *)

Section FillAt.
Variables (l : nat) (A : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm) (x : dim).
Hypotheses (G : cereg rho) (H : gcom_prem l A rho delta Delta A' r r' a t b T B)
  (K0 : ckan_at l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A) (cenv_shift dshift rho) (cenv_shift dshift rho) (dup delta)).

Local Notation E0 := (cenv_shift dshift rho).
Local Notation D0 := (dup delta).
Local Notation th := (dscons x dvar).
Local Notation F := (fill A r a T B).
Local Notation Fi := (fill A' (dsubst delta r) (csubst delta a) t b).

Let GE : cereg E0 := cereg_shift _ _ G.
Let Gt : cereg (cenv_shift th E0) := cereg_shift _ _ GE.
Let Er1 : ceenv (cenv_shift (dcomp th dshift) rho) rho := ceenv_trans _ _ _ (fun k => comp_eq_refl _) (ceenv_shift_dvar _ G).
Let Er : ceenv (cenv_shift th E0) rho := ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) Er1.
Let Ed : seq (dcomp th D0) (dscons x delta) := seq_point_dup_comp _ _ _ _ (seq_sym _ _ (dcomp_id_l _)).
Let RF : creg (ceval F E0 D0) := creg_eval _ _ _ GE.
Let Ec : comp_eq (comp_shift th (ceval F E0 D0)) (ceval F rho (dscons x delta)) :=
  comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) (comp_eq_eval _ _ _ _ _ Er Ed).

Let Sd : seq (dscons x (dcomp (dcomp th dshift) delta)) (dscons x delta).
Proof.
  intros [| i]; [reflexivity |]; cbn [dscons]; unfold dcomp.
  transitivity (dsubst dvar (delta i)); [apply dsubst_ext; intros j; reflexivity | apply dsubst_id].
Qed.

(** The filler at a point, glued to its value there, given that value related to itself. *)
Theorem gl_fill_at : (forall s, gkan l (ty_dsubst (dup dshift) A) (cenv_shift s E0) (dcomp s D0)) ->
  (forall s, ckan_at l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A) (cenv_shift s E0) (cenv_shift s E0) (dcomp s D0)) ->
  cper A rho (dscons x delta) (ceval F rho (dscons x delta)) (ceval F rho (dscons x delta)) ->
  gl_one l A rho (dscons x delta) Delta (ty_dsubst1 x A') (tm_dsubst1 x Fi) (ceval F rho (dscons x delta)).
Proof.
  intros K KM P.
  pose proof (gl_dsubst l th _ _ _ _ _ _ _ GE RF (gfill_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H K0 K KM)) as G1.
  pose proof (gl_one_of_gl _ _ _ _ _ _ _ _ Gt (creg_shift _ _ RF) G1) as O.
  rewrite dctx_dscons_dshift, dctx_id in O.
  pose proof (fill_cteq _ _ _ _ _ _ _ _ _ _ _ _ _ G H th x) as C.
  assert (GL : cereg (cenv_shift (dcomp th dshift) rho)) by (apply cereg_shift, G).
  refine (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gt G _ (cper_l_eq _ _ _ _ _ _ G (creg_shift _ _ RF) (comp_eq_sym _ _ Ec) P) O).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gt GL Gt G (ceenv_refl _) _ Er1 Sd (cteq_sym _ _ _ _ _ _ _ GL Gt C)).
  intros [| i]; reflexivity.
Qed.

Theorem gtie_fill_at : gkan_tie (ty_dsubst (dup dshift) A) E0 D0 ->
  gtie Delta (ty_dsubst1 x A') (tm_dsubst1 x Fi) (ceval F rho (dscons x delta)).
Proof.
  intros K.
  pose proof (gtie_dsubst th _ _ _ _ RF (gfill_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G H K0 K)) as Y.
  rewrite dctx_dscons_dshift, dctx_id in Y.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ G) Ec Y).
Qed.

End FillAt.

(** * Examples *)

(** A composition's premises along the same line of booleans. *)
Example gcom_prem_conv_bool l rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l TBool rho delta Delta A' r r' a t b T B -> wf_ty [] (dshift_ctx Delta) A' ->
  gcom_prem l TBool rho delta Delta A' r r' a t b T B.
Proof. intros G H W; exact (gcom_prem_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H (TE_refl _ _ _ W)). Qed.
