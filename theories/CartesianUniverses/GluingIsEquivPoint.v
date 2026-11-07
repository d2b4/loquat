(** The type of proofs that the coercion between two points of a line of codes (GluingCodeLine.v) is an
    equivalence, in C4's gluing family: given the Kan predicate at the level below, it is glued at level [j]
    ([gty_one_is_equiv], from GluingEquivTy.v's [gsem_equiv_fam] at the glued substitution of the points and
    of GluingCoeFun.v's [gl_coe_fun], lowered by [gty_one_lower]), and related to the closure's from the ties
    of its parts ([gty_rel_is_equiv]). Part (n4e6c2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's GluingEquivTy.v's [gsem_equiv_fam], and NbeKanIsEquivFun.v's
    [ckan_at_line_coe_is_equiv], the same line in the completeness model. C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingCoeFun.
From Loquat.CartesianUniverses Require Import GluingEquivTy NbeKanIsEquivFun NbeIsEquivEq GluingUniv GluingTeq NbeSemComplete Presupposition GluingPathConst EvalSimilar.
Import ListNotations.

(** A universe's level is a bound on a type related to itself at it. *)
Lemma gty_one_lower j l A E D Gamma T : cereg E -> cteq j A E D A E D ->
  gty_one l A E D Gamma T -> gty_one j A E D Gamma T.
Proof.
  intros G (R & T0) (P & Q & Dg & He).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ T0 G G) as (P1 & Q1 & D1).
  exists P1, Q1; split; [exact D1 |].
  pose proof (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l j l) D1) as D2.
  pose proof (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_r j l) Dg) as D3.
  exact (proj1 (proj1 (glu_irrel _ _ _ _ _ _ _ _ D3 D2 G) _ _) He).
Qed.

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

(** The empty substitution, at any closure. *)
Lemma genv_nil_at Delta E D : wf_ctx [] Delta -> cereg E -> genv [] [] Delta var E D.
Proof.
  intros HD G; split; [apply Instances.sat_nil | split; [apply C_nil | split; [exact HD | split; [exact G | split; [exact I |]]]]].
  intros n A Hn; inversion Hn.
Qed.

Section Point.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) (q p : dim).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u)
  (GK : forall X rho delta, cereg rho -> gkan j X rho delta).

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
Let RX : creg cX := creg_eval _ _ _ G.
Let RY : creg cY := creg_eval _ _ _ G.
Let RF : creg cF := creg_eval _ _ _ G.
Let G1 : cereg (ccons cX E) := cereg_ccons _ _ RX G.
Let G2 : cereg (ccons cY (ccons cX E)) := cereg_ccons _ _ RY G1.
Let G3 : cereg (ccons cF (ccons cY (ccons cX E))) := cereg_ccons _ _ RF G2.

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

(** The function type, at any closure reading the line's ends. *)
Let cteq_fun_ends E' v w : cereg E' ->
  cper (TU j) E D cX (ceval v E' D) -> cper (TU j) E D cY (ceval w E' D) ->
  cteq j (TPi (TEl X) (ty_ren S (TEl Y))) E D (TPi (TEl v) (ty_ren S (TEl w))) E' D.
Proof.
  intros G' Hv Hw; apply cteq_fun_reached; [exact G | exact G' | |]; apply kreach_cteq_el; assumption.
Qed.

Let Ctie_X : gtie Delta (TU j) x0 cX := gcl_point_tie _ _ _ _ _ _ _ G H q.
Let Ctie_Y : gtie Delta (TU j) y0 cY := gcl_point_tie _ _ _ _ _ _ _ G H p.
Let Pself r rho delta := gcl_point_per _ _ _ _ _ _ _ G H r rho delta.

Let Pfun : cper (TPi (TEl X) (ty_ren S (TEl Y))) E D cF cF :=
  cper_coe_fun j U U E E D q q p p G G (fun s z => gcl_per _ _ _ _ _ _ _ G H s z _ _) eq_refl eq_refl.

Let Cfun2 : cteq j (TPi (TEl X) (ty_ren S (TEl Y))) E D
    (TPi (TEl (var 1)) (ty_ren S (TEl (var 0)))) (ccons cY (ccons cX E)) D.
Proof.
  apply cteq_fun_ends; [exact G2 | |].
  - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G2) (ccof_sym _ _ (ccof_var 1 _ _ G2)) (Pself q _ _)).
  - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G2) (ccof_sym _ _ (ccof_var 0 _ _ G2)) (Pself p _ _)).
Qed.

(** The closure and the instance of the generic function of the family. *)
Let genv_two : genv [] [TU j; TU j] Delta (scons y0 (scons x0 var)) (ccons cY (ccons cX E)) D.
Proof.
  pose proof (genv_cons _ _ _ _ _ _ (TU j) x0 cX l (genv_nil_at _ _ D HD G) (W_U _ _ _ (C_nil _)) (Pself q _ _) Ctie_X (gcl_point_any q _ _ G)) as H1.
  exact (genv_cons _ _ _ _ _ _ (TU j) y0 cY l H1 (W_U _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)))) (Pself p _ _) Ctie_Y (gcl_point_any p _ _ G1)).
Qed.

Let HG2 : wf_ctx [] [TU j; TU j] := C_cons _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _))) (W_U _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)))).
Let Tv1 : has_ty [] [TU j; TU j] (var 1) (TU j) := T_var _ _ _ _ HG2 (in_there _ _ _ _ (in_here _ _)).
Let Tv0 : has_ty [] [TU j; TU j] (var 0) (TU j) := T_var _ _ _ _ HG2 (in_here _ _).
Let Wv1 : wf_ty [] [TU j; TU j] (TEl (var 1)) := W_El _ _ _ _ Tv1.
Let Wv0 : wf_ty [] [TU j; TU j] (TEl (var 0)) := W_El _ _ _ _ Tv0.

Let genv_three : genv [] [TPi (TEl (var 1)) (ty_ren S (TEl (var 0))); TU j; TU j] Delta
    (scons f0 (scons y0 (scons x0 var))) (ccons cF (ccons cY (ccons cX E))) D.
Proof.
  destruct (wf_sigma_inv _ _ _ _ (equiv_wf _ _ _ _ Wv1 Wv0)) as (WP & _).
  refine (genv_cons _ _ _ _ _ _ _ f0 cF j genv_two WP (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G2 Cfun2) Pfun) (gtie_coe_fun _ _ _ _ _ _ _ _ _ G H) _).
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G2 Cfun2 (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G2 Cfun2) Pfun) (gl_coe_fun _ _ _ _ _ _ _ q p G H GK)) as Gm.
  rewrite Nat.max_id in Gm; exact Gm.
Qed.

(** The family at the generic function, against the closure's. *)
Let cteq_generic : cteq j (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0)) (ccons cF (ccons cY (ccons cX E))) D
    (is_equiv (TEl X) (TEl Y) F) E D.
Proof.
  apply cteq_is_equiv; [exact G3 | exact G | apply kreach_cteq_el; [exact G3 | exact G |] | apply kreach_cteq_el; [exact G3 | exact G |] |].
  - exact (cper_l_ccof _ _ _ _ _ _ G3 (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 2 _ _ G3)) (Pself q _ _)).
  - exact (cper_l_ccof _ _ _ _ _ _ G3 (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 1 _ _ G3)) (Pself p _ _)).
  - assert (C : cteq j (TPi (TEl X) (ty_ren S (TEl Y))) E D (TPi (TEl (var 2)) (ty_ren S (TEl (var 1))))
        (ccons cF (ccons cY (ccons cX E))) D).
    { apply cteq_fun_ends; [exact G3 | |].
      - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 2 _ _ G3)) (Pself q _ _)).
      - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 1 _ _ G3)) (Pself p _ _)). }
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G3 C) Pfun) as P.
    exact (cper_l_ccof _ _ _ _ _ _ G3 (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 0 _ _ G3)) P).
Qed.

(** The type of proofs that the coercion between the line's points is
    an equivalence is glued. *)
Theorem gty_one_is_equiv : gty_one j (is_equiv (TEl X) (TEl Y) F) E D Delta (is_equiv (TEl x0) (TEl y0) f0).
Proof.
  destruct (gsem_equiv_fam [] [TU j; TU j] (TEl (var 1)) (TEl (var 0)) Wv1 Wv0
    (gsem_W_El _ _ _ _ Tv1 (gsem_var _ _ _ _ (in_there _ _ _ _ (in_here _ _))))
    (gsem_W_El _ _ _ _ Tv0 (gsem_var _ _ _ _ (in_here _ _)))) as (k & Ik).
  pose proof (gty_at _ _ _ _ _ _ G3 (Ik _ _ _ _ genv_three)) as Gt.
  rewrite ty_dsubst_is_equiv, ty_subst_is_equiv in Gt; cbn [ty_dsubst tm_dsubst ty_subst tm_subst ty_ren tm_ren] in Gt.
  pose proof (gty_one_lower _ _ _ _ _ _ _ G3 (cteq_refl _ _ _ _ _ _ _ G3 G cteq_generic) Gt) as Gl.
  exact (gty_one_model _ _ _ _ _ _ _ _ _ G3 G cteq_generic Gl).
Qed.

(** And related to the closure's. *)
Theorem gty_rel_is_equiv_point : gty_rel Delta (is_equiv (TEl x0) (TEl y0) f0) (is_equiv (TEl X) (TEl Y) F) E D.
Proof. exact (gty_rel_is_equiv _ _ _ _ _ _ _ _ _ _ G Ctie_X Ctie_Y (gtie_coe_fun _ _ _ _ _ _ _ _ _ G H)). Qed.

End Point.

(** * Examples *)

(** The coercion from a point of the line to itself. *)
Example gty_one_is_equiv_here l j U E D Delta u q : cereg E -> gcode_line l j U E D Delta u ->
  (forall X rho delta, cereg rho -> gkan j X rho delta) ->
  gty_one j (is_equiv (TEl (tm_dsubst1 q U)) (TEl (tm_dsubst1 q U)) (coe_fun U q q)) E D Delta
    (is_equiv (TEl (tm_dsubst1 (dsubst D q) u)) (TEl (tm_dsubst1 (dsubst D q) u)) (coe_fun u (dsubst D q) (dsubst D q))).
Proof. intros G H GK; exact (gty_one_is_equiv _ _ _ _ _ _ _ q q G H GK). Qed.
