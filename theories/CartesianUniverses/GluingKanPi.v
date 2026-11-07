(** A composition at a Π line in C4's gluing family: [gkan] at [TPi] ([gkan_pi]), given
    the predicates at the line of the argument's filler and at the family at the filler
    ([gpi_parts_kan]). The composition at the end is
    [com_pi]'s [λ]: at each renaming and argument, by [com_pi_app], the composition that
    [gpi_fam_prem] gives the premises of, moved along the model from the family at the
    filler to the family at the argument. Part (n4e4c2b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPi.v (CartesianCircle), whose
    [glued_com_at_pi] this is. Departures: the line's parts are its generic instance's
    (GluingKanPiLine.v), and the type at the end is related to the clause's by
    [tyof_unique], where C3 converts along the shape.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanPiFam.
From Loquat.CartesianUniverses Require Import NbeKanPiBody ComPiSigmaSteps Functionality GluingKanTieValid.
Import ListNotations.

(** * The composition at [com_pi]'s body *)

(** The composition at a Π line's end, applied under a renaming to an argument, equals
    the composition in the family at the argument's filler. *)
Lemma gpi_com_app_eq Delta Delta1 xi A' L1 L2 y0 y a t b b0 :
  ren_ok xi Delta Delta1 -> wf_ctx [] Delta1 ->
  kan_ok [] Delta A' y0 y a t b -> ty_eq [] (dshift_ctx Delta) A' (TPi L1 L2) ->
  has_ty [] Delta1 b0 (ty_dsubst1 y (ty_ren xi L1)) ->
  let Fl := fill (ty_ren xi L1) y cbot abort b0 in
  tm_eq [] Delta1 (com (ty_subst1 Fl (ty_ren (up_ren xi) L2)) y0 y a (app (tm_ren xi t) Fl)
      (app (tm_ren xi b) (coe (ty_ren xi L1) y y0 b0)))
    (app (tm_ren xi (com A' y0 y a t b)) b0)
    (ty_dsubst1 y (ty_subst1 Fl (ty_ren (up_ren xi) L2))).
Proof.
  intros Hxi HD HK QL Hb0 Fl.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ HK QL) as K0.
  pose proof (kan_ok_ren xi _ _ _ _ _ _ _ _ _ Hxi HD K0) as K1; cbn [ty_ren] in K1.
  pose proof (E_trans _ _ _ _ _ _ (E_conv _ _ _ _ _ _ (kan_ok_com_eq _ _ _ _ _ _ _ _ HK QL) (ty_eq_dsubst1 [] _ _ _ y QL))
    (E_com_pi _ _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ K0))) as E1.
  pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E1) as E2.
  rewrite tm_ren_com_pi in E2.
  assert (Ty : ty_ren xi (ty_dsubst1 y (TPi L1 L2)) = TPi (ty_dsubst1 y (ty_ren xi L1)) (ty_dsubst1 y (ty_ren (up_ren xi) L2))).
  { rewrite ty_ren_dsubst1; reflexivity. }
  rewrite Ty in E2.
  pose proof (E_trans _ _ _ _ _ _ (E_app _ _ _ _ _ _ _ _ E2 (Typing.E_refl _ _ _ _ Hb0)) (com_pi_app _ _ _ _ _ _ _ _ _ b0 HD K1 Hb0)) as E3.
  pose proof K1 as (HP & _); pose proof (wf_ty_dsubst1 _ _ _ y HP) as HPr.
  unfold ty_dsubst1 in HPr; cbn [ty_dsubst] in HPr; apply wf_pi_inv in HPr as [_ HBr].
  fold (ty_dsubst1 y (ty_ren (up_ren xi) L2)) in HBr.
  apply wf_pi_inv in HP as [HA _].
  pose proof (has_ty_coe _ _ _ _ y _ HA Hb0) as Hc.
  assert (Q : ty_eq [] Delta1 (ty_dsubst1 y (ty_subst1 Fl (ty_ren (up_ren xi) L2)))
    (ty_subst1 b0 (ty_dsubst1 y (ty_ren (up_ren xi) L2)))).
  { unfold Fl; rewrite ty_dsubst1_subst1, fill_dsubst1.
    apply ty_eq_subst1_arg with (B := ty_dsubst1 y (ty_ren xi L1));
      [exact HD | exact HBr | exact Hc | exact (E_com_refl _ _ _ _ _ _ _ _ Hc (Entailment.E_refl _ _))]. }
  exact (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ E3 (TE_sym _ _ _ _ Q))).
Qed.

(** * The family at the target *)

Section Target.
Variables (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TPi A1 B1) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (L1 L2 : ty) (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
  (PB : (nat -> nat) -> stage -> comp -> gtype).
Hypotheses (DA : forall xi s, glu l A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TPi L1 L2))
  (Hf : gfam A1 Eg Dg PA EA PB (dshift_ctx Delta) L1 L2).

Variables (xi : nat -> nat) (Delta' : list ty) (e : comp) (b0 : tm).

Local Notation y := (dsubst delta r').
Local Notation Ex := (cenv_ren xi (cenv_shift dvar rho)).
Local Notation D0 := (dcomp dvar delta).
Local Notation Ee := (ccons e Ex).
Local Notation AS := (ty_ren S A1).
Local Notation E0 := (cenv_shift dshift Ee).
Local Notation FL := (ty_dsubst (dup dshift) AS).
Local Notation Fv := (fill AS r' cbot abort (var 0)).
Local Notation BF := (ty_subst (scons Fv (fun n => var (S n))) B1).

Hypotheses (Hxi : ren_ok xi Delta Delta') (HD : wf_ctx [] Delta')
  (He : cper A1 Ex (dcomp dvar (dscons y delta)) e e)
  (Gb : gl l A1 Ex (dcomp dvar (dscons y delta)) Delta' (ty_ren xi (ty_dsubst1 y L1)) b0 e)
  (Tb : gtie Delta' (ty_ren xi (ty_dsubst1 y L1)) b0 e).

Let Re := pl_Re A1 rho delta r' xi e He.
Let Gx := pl_G0 rho G xi.
Let Ge := pl_Ge A1 rho delta r' G xi e He.

(** At the target the filler is the argument, so the family at the filler is the family
    at the argument. *)
Lemma gpi_fam_target : cteq l BF Ee (dscons y D0) B1 Ee (dcomp dvar (dscons y delta)).
Proof.
  assert (G1 : cereg (cenv_shift dvar Ee)) by (apply cereg_shift, Ge).
  assert (Gd : cereg (cenv_shift dvar Ex)) by (apply cereg_shift, Gx).
  assert (Ey : dsubst (dcomp dvar D0) r' = dsubst D0 r') by (rewrite dsubst_dcomp, dsubst_id; reflexivity).
  pose proof (proj2 (pl_fk l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0 Hxi HD He Gb Tb dvar (dsubst D0 r')) Ey) as F2.
  cbv zeta in F2.
  apply (proj1 (cper_ty_ren _ _ _ _ _ _ G1)) in F2.
  apply (cper_r_eq _ _ _ _ _ (ceval (var 0) Ee D0)) in F2;
    [| exact Gd | apply creg_eval, Ge | apply comp_eq_shift_dvar, creg_eval, Ge].
  apply (cper_r_ccof _ _ _ _ _ e) in F2; [| exact Gd | exact Re | exact (ccof_var 0 _ D0 Ge)].
  pose proof (pf_fam_cteq l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta' e b0 Hxi HD He Gb Tb dvar _ e (cper_sym _ _ _ _ _ Gd F2)) as C.
  rewrite (pl_dim delta) in C.
  assert (Gw : cereg (ccons e (cenv_shift dvar Ex))) by (apply cereg_ccons; [exact Re | exact Gd]).
  apply (cteq_sym _ _ _ _ _ _ _ Gw G1) in C.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 Gw Ge Ge (ceenv_shift_dvar _ Ge) (dscons_seq _ _ _ (dcomp_id_l _)) _ _ C).
  - exact (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_shift_dvar _ Gx)).
  - exact (pl_tseq delta r').
Qed.

End Target.

(** * The predicate at Π *)

(** What the case at Π reads of a line's parts: at each argument at the target, the
    predicates at its filler's line and, the filler related to itself, at the family at its
    filler. *)
Definition gpi_parts_kan (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) : Prop :=
  forall r' xi e, cper A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar (dscons (dsubst delta r') delta)) e e ->
  let Ee := ccons e (cenv_ren xi (cenv_shift dvar rho)) in
  let D0 := dcomp dvar delta in
  let AS := ty_ren S A1 in
  let FL := ty_dsubst (dup dshift) AS in
  let E0 := cenv_shift dshift Ee in
  let Fv := fill AS r' cbot abort (var 0) in
  let BF := ty_subst (scons Fv (fun n => var (S n))) B1 in
  (forall s, gkan l FL (cenv_shift s E0) (dcomp s (dup D0))) /\
  (cper AS E0 (dup D0) (ceval Fv E0 (dup D0)) (ceval Fv E0 (dup D0)) -> gkan l BF Ee D0).

Theorem gkan_pi l A1 B1 rho delta : cereg rho -> gpi_parts_kan l A1 B1 rho delta -> gkan l (TPi A1 B1) rho delta.
Proof.
  intros G HK Delta A' r r' a t b T B H.
  pose proof (gpi_line_parts l A1 B1 rho delta Delta A' r r' a t b T B H) as (L1 & L2 & PA & EA & PB & EB & DA & DB & QL & Hf).
  pose proof (gty_one_end _ _ _ _ _ _ (dsubst delta r') G (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar _)) as (P & E & D & Hp).
  destruct (glu_pi_inv _ _ _ _ _ _ _ _ D) as (PA' & EA' & PB' & EB' & DA' & DB' & SP & SE).
  destruct (proj1 (SP _ _) Hp) as (Ty & T1 & T2 & Q & Hf').
  exists P, E; split; [exact D |].
  apply (proj2 (SE _ _ _ _)).
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Kan.
  split; [exact (conj (creg_eval _ _ _ G) (conj (has_ty_kan _ _ _ _ _ _ _ _ Kan) Ty)) |].
  exists T1, T2; split; [exact Q | split; [exact Hf' |]].
  intros xi Delta1 Hxi HD b0 e He Go Te.
  pose proof (HK r' xi e He) as K; cbv zeta in K; destruct K as (GF & GB).
  pose proof (pl_G0 rho G xi) as Gx.
  pose proof (pl_Ge A1 rho delta r' G xi e He) as Ge.
  assert (H0 : ren_ok xi (dctx dvar Delta) Delta1) by (rewrite dctx_id; exact Hxi).
  pose proof (pl_ren Delta xi Delta1 Hxi dvar (dsubst delta r')) as H1; rewrite dctx_id in H1.
  pose proof (proj2 Hf' dvar xi Delta1 H0 HD) as (PT & PF); rewrite (ty_dsubst_id T1) in PT, PF; rewrite (ty_dsubst_id T2) in PF.
  pose proof (proj1 (proj2 Hf _ xi Delta1 H1 HD)) as PL.
  (* The domain of the clause is the line's at the target. *)
  assert (EY : ty_eq [] Delta1 (ty_ren xi T1) (ty_ren xi (ty_dsubst1 (dsubst delta r') L1))).
  { refine (tyof_unique _ _ _ _ _ _ _ _ Gx _ _ (glu_tyof _ _ _ _ _ _ _ (DA' xi dvar) Gx _ _ PT)
      (glu_tyof _ _ _ _ _ _ _ (DA xi _) (cereg_ren _ _ (cereg_shift _ _ (cereg_shift _ _ G))) _ _ PL)).
    - exact (ceenv_trans _ _ _ (line_env rho G xi dvar _) (ceenv_shift_dvar _ Gx)).
    - exact (fun i => eq_trans (line_seq delta dvar _ i) (pl_tseq delta r' i)). }
  pose proof (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ G DA' Go) as Gl.
  pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gx Gl EY (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Gl))) as Gb.
  pose proof (gtie_ty _ _ _ _ _ EY Te) as Tb.
  pose proof (gpi_fam_prem l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB EB DA DB QL Hf xi Delta1 e b0
    Hxi HD He Gb Tb GF) as Prem.
  pose proof (GB (pl_fill_self l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta1 e b0
    Hxi HD He Gb Tb dshift (dvar 0)) _ _ _ _ _ _ _ _ _ Prem) as Gc.
  pose proof (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ Ge Prem) as Pc.
  rewrite !(pl_dim delta), pf_cof in Gc.
  (* The composition applied, at the family at the argument. *)
  pose proof (pi_to_fam l A1 B1 A1 B1 r' r' rho rho delta G G (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H) xi dvar e e He
    (pl_fk l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta1 e b0 Hxi HD He Gb Tb) (pf_inst l A1 B1 rho delta Delta A' r r' a t b T B G H xi e He) _ _ Pc) as Pb.
  pose proof (cper_r_app_com_pi _ _ _ _ A1 B1 r r' a T B rho delta xi dvar e Ge G (pl_Re A1 rho delta r' xi e He) Pb) as Pa.
  assert (Rc : creg (ceval (com (TPi A1 B1) r r' a T B) rho delta)) by apply creg_eval, G.
  apply (cper_r_eq _ _ _ _ _ (capp (cren xi (ceval (com (TPi A1 B1) r r' a T B) rho delta)) e)) in Pa;
    [| exact Ge | exact (creg_app _ _ (creg_ren _ _ Rc) (pl_Re A1 rho delta r' xi e He))
     | exact (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ Rc)) (comp_eq_refl _))].
  pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Ge Ge
    (gpi_fam_target l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf xi Delta1 e b0 Hxi HD He Gb Tb) Pa Gc) as Gn.
  pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ Ge (cper_refl_r _ _ _ _ _ Ge Pa) (DB' xi dvar e He) Gn) as He3.
  (* The type and the term at the clause's. *)
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Ge (ceenv_refl _) (seq_refl _) (glu_tm_tyof _ _ _ _ _ _ _ (DB' xi dvar e He) Ge _ _ _ _ He3)
    (glu_tyof _ _ _ _ _ _ _ (DB' xi dvar e He) Ge _ _ (PF b0 e He Go Te))) as EZ.
  assert (Hb0 : has_ty [] Delta1 b0 (ty_dsubst1 (dsubst delta r') (ty_ren xi L1)))
    by (rewrite <- ty_ren_dsubst1; exact (gl_typed _ _ _ _ _ _ _ _ Gb)).
  exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (DB' xi dvar e He) Ge He3 EZ (gpi_com_app_eq _ _ _ _ _ _ _ _ _ _ _ _ Hxi HD Kan QL Hb0)).
Qed.

(** * Examples *)

(** The case at the functions on booleans needs only what its parts read. *)
Example gkan_pi_bool l rho delta : cereg rho -> gpi_parts_kan l TBool TBool rho delta -> gkan l (TPi TBool TBool) rho delta.
Proof. apply gkan_pi. Qed.
