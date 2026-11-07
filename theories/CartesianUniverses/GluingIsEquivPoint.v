(** The type of proofs that the coercion between two points of a line of codes (GluingCodeLine.v) is an
    equivalence, in C4's gluing family: given the Kan predicate at the level below, it is glued at level [j]
    ([gty_one_is_equiv], from GluingEquivPair.v's [gty_one_is_equiv_given] at the points and GluingCoeFun.v's
    [gl_coe_fun]), and related to the closure's from the ties of its parts ([gty_rel_is_equiv]). Part (n4e6c2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's GluingEquivTy.v's [gsem_equiv_fam], and NbeKanIsEquivFun.v's
    [ckan_at_line_coe_is_equiv], the same line in the completeness model. C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingCoeFun.
From Loquat.CartesianUniverses Require Import GluingEquivPair NbeKanIsEquivFun NbeIsEquivEq NbeSemComplete GluingPathConst EvalSimilar.
Import ListNotations.

(** The type of proofs that a function between decodings is an
    equivalence, against the closure's, from the ties of its parts. *)
Lemma gty_rel_is_equiv j X Y F E D Gamma a b f : cereg E ->
  gtie Gamma (TU j) a (ceval X E D) -> gtie Gamma (TU j) b (ceval Y E D) ->
  gtie Gamma (TPi (TEl a) (ty_ren S (TEl b))) f (ceval F E D) ->
  gty_rel Gamma (is_equiv (TEl a) (TEl b) f) (is_equiv (TEl X) (TEl Y) F) E D.
Proof.
  intros G Ha Hb Hf tau xi Theta Hxi HT; exists j; rewrite ty_dsubst_is_equiv, ty_ren_is_equiv; cbn [ty_dsubst ty_ren].
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  apply cteq_stage; [exact Gx |]; rewrite ty_dsubst_is_equiv; cbn [ty_dsubst].
  pose proof (gtie_stage _ _ _ _ _ _ _ _ _ G Hxi HT Ha) as Pa; pose proof (gtie_stage _ _ _ _ _ _ _ _ _ G Hxi HT Hb) as Pb.
  pose proof (gtie_stage _ _ _ _ _ _ _ _ _ G Hxi HT Hf) as Pf; rewrite ty_fun_later in Pf.
  apply cteq_is_equiv; [exact GT | exact Gx | apply kreach_cteq_el; first [exact GT | exact Gx | exact Pa] | apply kreach_cteq_el; first [exact GT | exact Gx | exact Pb] | exact Pf].
Qed.

Section Point.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) (q p : dim).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u)
  (GK : forall X rho delta, cereg rho -> gkanv j X rho delta).

Local Notation X := (tm_dsubst1 q U).
Local Notation Y := (tm_dsubst1 p U).
Local Notation F := (coe_fun U q p).
Local Notation x0 := (tm_dsubst1 (dsubst D q) u).
Local Notation y0 := (tm_dsubst1 (dsubst D p) u).
Local Notation f0 := (coe_fun u (dsubst D q) (dsubst D p)).
Local Notation cX := (ceval X E D).
Local Notation cY := (ceval Y E D).
Local Notation cF := (ceval F E D).

Let HD : wf_ctx [] Delta := gcl_ctx _ _ _ _ _ _ _ H.

(** A point of the line, at every later stage of any closure. *)
Lemma gcl_point_any r rho delta : cereg rho ->
  gl l (TU j) rho delta Delta (TU j) (tm_dsubst1 (dsubst D r) u) (ceval (tm_dsubst1 r U) E D).
Proof.
  intros Gr sigma.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (gcl_gl _ _ _ _ _ _ _ H sigma (dsubst (dcomp sigma D) r)) as Y0.
  assert (Eq : tm_dsubst sigma (tm_dsubst1 (dsubst D r) u) = tm_dsubst (dscons (dsubst (dcomp sigma D) r) sigma) u).
  { unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| n]; [| reflexivity].
    cbn; unfold dcomp; rewrite dsubst_comp; reflexivity. }
  rewrite <- Eq in Y0.
  refine (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ Gs (cereg_shift sigma _ Gr) _ Y0).
  refine (cper_r_eq _ _ _ _ _ _ (cereg_shift sigma _ Gr) (creg_shift _ _ (creg_eval _ _ _ G)) (comp_eq_sym _ _ (comp_eq_shift_eval sigma _ _ _ G)) _).
  refine (cper_r_sim _ _ _ _ _ _ (cereg_shift sigma _ Gr) (creg_eval _ _ _ Gs) (fun m => eval_dsubst_sim m U _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ (cereg_shift sigma _ Gr) (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) _) (gcl_per _ _ _ _ _ _ _ G H sigma _ _ _)).
  intros [| n]; [reflexivity | reflexivity].
Qed.

Let Ctie_X : gtie Delta (TU j) x0 cX := gcl_point_tie _ _ _ _ _ _ _ G H q.
Let Ctie_Y : gtie Delta (TU j) y0 cY := gcl_point_tie _ _ _ _ _ _ _ G H p.

Let Pfun : cper (TPi (TEl X) (ty_ren S (TEl Y))) E D cF cF :=
  cper_coe_fun j U U E E D q q p p G G (fun s z => gcl_per _ _ _ _ _ _ _ G H s z _ _) eq_refl eq_refl.

(** The type of proofs that the coercion between the line's points is
    an equivalence is glued. *)
Theorem gty_one_is_equiv : gty_one j (is_equiv (TEl X) (TEl Y) F) E D Delta (is_equiv (TEl x0) (TEl y0) f0).
Proof.
  exact (gty_one_is_equiv_given l j j X Y F E D Delta x0 y0 f0 G HD Ctie_X Ctie_Y (fun rho Gr => gcl_point_any q rho D Gr) (fun rho Gr => gcl_point_any p rho D Gr)
    Pfun (gtie_coe_fun _ _ _ _ _ _ _ _ _ G H) (gl_coe_fun _ _ _ _ _ _ _ q p G H GK)).
Qed.

(** And related to the closure's. *)
Theorem gty_rel_is_equiv_point : gty_rel Delta (is_equiv (TEl x0) (TEl y0) f0) (is_equiv (TEl X) (TEl Y) F) E D.
Proof. exact (gty_rel_is_equiv _ _ _ _ _ _ _ _ _ _ G Ctie_X Ctie_Y (gtie_coe_fun _ _ _ _ _ _ _ _ _ G H)). Qed.

End Point.

(** * Examples *)

(** The coercion from a point of the line to itself. *)
Example gty_one_is_equiv_here l j U E D Delta u q : cereg E -> gcode_line l j U E D Delta u ->
  (forall X rho delta, cereg rho -> gkanv j X rho delta) ->
  gty_one j (is_equiv (TEl (tm_dsubst1 q U)) (TEl (tm_dsubst1 q U)) (coe_fun U q q)) E D Delta
    (is_equiv (TEl (tm_dsubst1 (dsubst D q) u)) (TEl (tm_dsubst1 (dsubst D q) u)) (coe_fun u (dsubst D q) (dsubst D q))).
Proof. intros G H GK; exact (gty_one_is_equiv _ _ _ _ _ _ _ q q G H GK). Qed.
