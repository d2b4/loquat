(** The parts of the composition in a universe ([com_u], ComU.v) in C4's gluing family, where its
    cofibration holds: given a composition's premises at [TU j] (GluingKan.v's [gcom_prem]), the [tsplit]
    part is glued and tied at the universe at each such stage ([gl_com_u_part]), from the line of codes
    the tube gives where [a] holds and from the base where [r = r'], and its equivalence is glued and tied
    at the type of equivalences ([gl_com_u_equiv]), from GluingCoeEquiv.v's pair and GluingEquivCodes.v's
    [id_equiv] each moved along the model. GluingComUGiven.v gathers them at every stage. Part (n4e6d3c2)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeKanUEquiv.v's [cuhyps_equiv_on], the same equivalences in the
    completeness model, and C4's GluingIcomTubeAt.v for moving a [tsplit]'s value along the model. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import InstanceLaws.
From Loquat.CartesianUniverses Require Import ComUTyping GluingUniv NfOfUnique GluingCoeEquiv GluingEquivCodes GluingIsEquivPoint GluingTieUnglue NbeKanUEquiv NbeSemComplete NbeSplit GluingKanAt.
Import ListNotations.


(** * At a universe *)

(** A term glued at a universe is glued at any closure, against a related value. *)
Lemma gl_univ_any l j E D E' D' Gamma T u c c' : cereg E -> cereg E' -> gl l (TU j) E D Gamma T u c ->
  cper (TU j) E' D' c c' -> gl l (TU j) E' D' Gamma T u c'.
Proof.
  intros G G' Hg P s.
  exact (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ G) (cereg_shift s _ G') (cper_shift _ _ _ _ _ s G' P) (Hg s)).
Qed.

(** Two values tied to one term are related at a universe. *)
Lemma gtie_univ_agree j Gamma u c c' rho delta : wf_ctx [] Gamma -> creg c -> creg c' ->
  gtie Gamma (TU j) u c -> gtie Gamma (TU j) u c' -> cper (TU j) rho delta c c'.
Proof.
  intros HG Rc Rc' H H'.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GE.
  apply (cper_univ_move _ (cenv_id Gamma) dvar).
  exact (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE (gtie_id _ _ _ _ HG Rc H)) (gtie_id _ _ _ _ HG Rc' H')).
Qed.

Lemma gty_rel_univ j Gamma rho delta : gty_rel Gamma (TU j) (TU j) rho delta.
Proof.
  intros tau xi Delta _ _; exists (S j); cbn [ty_ren ty_dsubst].
  eexists; exact (teq_univ _ _ _ _ _ _ _ _ (Nat.lt_succ_diag_r j) (fun _ _ => iff_refl _)).
Qed.

(** * The parts at one stage *)

Section Stage.
Variables (l j : nat) (E : cenv) (D : stage) (Delta : list ty) (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg E) (H : gcom_prem l (TU j) E D Delta (TU j) r r' a t b T B)
  (GK : forall X rho delta, cereg rho -> gkanv j X rho delta)
  (Hs : Semantics.sat D (cor a (ceq r r'))).

Local Notation r1 := (dsubst D r).
Local Notation r2 := (dsubst D r').
Local Notation a1 := (csubst D a).
Local Notation Pi := (tsplit a1 (tm_dsubst1 r2 t) (ceq r1 r2) b).
Local Notation Fi := (tsplit a1 (pair (coe_fun t r2 r1) (coe_is_equiv t r1 r2)) (ceq r1 r2) (id_equiv (TEl b))).
Local Notation Pc := (tsplit a (tm_dsubst1 r' T) (ceq r r') B).
Local Notation Fc := (tsplit a (pair (coe_fun T r' r) (coe_is_equiv T r r')) (ceq r r') (id_equiv (TEl B))).

Let Hc : entails [] (cor a1 (ceq r1 r2)) := sat_entails_nil _ (cor a (ceq r r')) Hs.
Let Hk : kan_ok [] Delta (TU j) r1 r2 a1 t b := gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H.
Let Ti : has_ty [] Delta (com_u r1 r2 a1 t b) (TU j) := has_ty_com_u _ _ _ _ _ _ _ _ Hk.
Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Ti.
Let Tp : has_ty [] Delta Pi (TU j) := has_ty_cof_cut _ _ _ _ _ Hc (proj1 (proj2 (cglue_inv_lvl _ _ _ _ _ _ Ti))).
Let Tf : has_ty [] Delta Fi (equiv (TEl Pi) (TEl b)) := has_ty_cof_cut _ _ _ _ _ Hc (proj2 (proj2 (cglue_inv_lvl _ _ _ _ _ _ Ti))).
Let Tb : has_ty [] Delta b (TU j) := proj1 (cglue_inv_lvl _ _ _ _ _ _ Ti).
Let WU : wf_ty [] Delta (TU j) := W_U _ _ _ HD.

(** The model's bundle. *)
Let Hu : cuhyps j r r r' r' a a T T B B E E D.
Proof.
  pose proof (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Er & Er' & Ea & _ & Pb & Pt & Ptb).
  refine (conj Er (conj Er' (conj Ea (conj Pb (conj Pt (conj Ptb _)))))).
  intros xi s x x' Rx Rx' Ha.
  exact (cuniv_all_el j _ _ _ G G a T T Pt xi s x x' Rx Rx' Ha).
Qed.

Let Yb : gtie Delta (TU j) b (ceval B E D) := gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H.
Let PB rho delta : cper (TU j) rho delta (ceval B E D) (ceval B E D) := gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) Yb.
Let Gb rho (Gr : cereg rho) : gl l (TU j) rho D Delta (TU j) b (ceval B E D) :=
  gl_univ_any _ _ _ _ _ _ _ _ _ _ _ G Gr (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H) (PB _ _).

(** Where [a] holds, the tube is a line of codes. *)
Let line (Ha : Semantics.sat D a) : gcode_line l j T E D Delta t :=
  Build_gcode_line _ _ _ _ _ _ _ HD
    (fun s x => gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H s x (sat_later s D a Ha))
    (fun s x => gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x (sat_later s D a Ha)).

(** The base, where [r = r'], related to the part. *)
Let PBP (Hr : r1 = r2) rho delta : cper (TU j) rho delta (ceval B E D) (ceval Pc E D) :=
  cper_univ_move _ _ _ _ _ _ _ (cper_sym _ _ _ _ _ G (cper_univ_part_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hu Hr)).

(** The part is glued and tied at the universe. *)
Theorem gl_com_u_part : (forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) Pi (ceval Pc E D)) /\
  gtie Delta (TU j) Pi (ceval Pc E D).
Proof.
  pose proof (TE_refl _ _ _ WU) as QU.
  destruct Hs as [Ha | Hr].
  - pose proof (line Ha) as L.
    pose proof (sat_entails_nil _ _ Ha) as Ea.
    pose proof (E_split_l _ _ _ _ _ _ _ Tp Ea) as Et.
    pose proof (ccof_sym _ _ (ccof_split_l _ (tm_dsubst1 r' T) (ceq r r') B _ _ G Ea)) as Cc.
    split.
    + intros rho Gr.
      refine (gl_conv _ _ _ _ _ _ _ _ _ _ Gr (gl_univ_any _ _ _ _ _ _ _ _ _ _ _ Gr Gr (gcl_point_any _ _ _ _ _ _ _ G L r' rho D Gr) _) QU (E_sym _ _ _ _ _ Et)).
      exact (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ G) Cc (gcl_point_per _ _ _ _ _ _ _ G L r' _ _)).
    + exact (gtie_conv _ _ _ _ _ _ QU (E_sym _ _ _ _ _ Et) (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G) Cc (gcl_point_tie _ _ _ _ _ _ _ G L r'))).
  - pose proof (sat_entails_nil D (ceq r r') Hr) as Eb.
    pose proof (E_split_r _ _ _ _ _ _ _ Tp Eb) as Et.
    split.
    + intros rho Gr.
      exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr (gl_univ_any _ _ _ _ _ _ _ _ _ _ _ Gr Gr (Gb rho Gr) (PBP Hr _ _)) QU (E_sym _ _ _ _ _ Et)).
    + exact (gtie_conv _ _ _ _ _ _ QU (E_sym _ _ _ _ _ Et) (gtie_along _ _ _ _ D _ _ _ G (gty_rel_univ _ _ _ _) (PBP Hr _ _) Yb)).
Qed.

Let Gp := proj1 gl_com_u_part.
Let Yp := proj2 gl_com_u_part.

(** The part's decoding is glued. *)
Theorem gty_one_com_u_part : gty_one j (TEl Pc) E D Delta (TEl Pi).
Proof.
  exact (gty_one_el _ _ _ _ _ _ _ G HD (gl_one_of_gl _ _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (Gp E G)) Yp (gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) Yp)).
Qed.

(** So is the type of equivalences to the base, related to its closure. *)
Theorem gty_one_com_u_equiv : gty_one j (equiv (TEl Pc) (TEl B)) E D Delta (equiv (TEl Pi) (TEl b)).
Proof. exact (gty_one_equiv l j Pc B E D Delta Pi b G HD Yp Yb Gp Gb). Qed.

(** The base's decoding is glued, and the base and the part read back as normal forms. *)
Theorem gty_one_com_u_base : gty_one j (TEl B) E D Delta (TEl b).
Proof. exact (gty_one_el _ _ _ _ _ _ _ G HD (gl_one_of_gl _ _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (Gb E G)) Yb (PB _ _)). Qed.

Theorem gcode_nf_com_u_base : gcode_nf j B E D Delta b.
Proof. exact (gl_gcode_nf _ _ _ _ _ _ _ _ _ _ G G (Gb E G) (PB _ _)). Qed.

Theorem gcode_nf_com_u_part : gcode_nf j Pc E D Delta Pi.
Proof. exact (gl_gcode_nf _ _ _ _ _ _ _ _ _ _ G G (Gp E G) (gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) Yp)). Qed.

Theorem gty_rel_com_u_equiv : gty_rel Delta (equiv (TEl Pi) (TEl b)) (equiv (TEl Pc) (TEl B)) E D.
Proof. exact (gty_rel_equiv _ _ _ _ _ _ _ _ G Yp Yb). Qed.

(** The closure's equivalence is related to itself. *)
Theorem cper_com_u_equiv : cper (equiv (TEl Pc) (TEl B)) E D (ceval Fc E D) (ceval Fc E D).
Proof. exact (proj2 (cuhyps_equiv_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hu Hs)). Qed.

Let finish k X Y x0 y0 w c :
  gl k (equiv (TEl X) (TEl Y)) E D Delta (equiv (TEl x0) (TEl y0)) w c ->
  gtie Delta (equiv (TEl x0) (TEl y0)) w c ->
  tm_eq [] Delta Pi x0 (TU j) -> tm_eq [] Delta b y0 (TU j) ->
  tm_eq [] Delta Fi w (equiv (TEl Pi) (TEl b)) ->
  cper (TU j) E D (ceval X E D) (ceval Pc E D) -> cper (TU j) E D (ceval Y E D) (ceval B E D) ->
  cper (equiv (TEl Pc) (TEl B)) E D c (ceval Fc E D) ->
  (exists k', gl k' (equiv (TEl Pc) (TEl B)) E D Delta (equiv (TEl Pi) (TEl b)) Fi (ceval Fc E D)) /\
  gtie Delta (equiv (TEl Pi) (TEl b)) Fi (ceval Fc E D).
Proof.
  intros Gm Ym Ex Ey Ew Cx Cy Pc0.
  pose proof (equiv_eq _ _ _ _ _ _ (W_El _ _ _ _ Tp) (W_El _ _ _ _ Tb) (TE_El _ _ _ _ _ Ex) (TE_El _ _ _ _ _ Ey)) as Q.
  pose proof (TE_sym _ _ _ _ Q) as Qs.
  pose proof (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) Q) as Eu.
  split.
  - eexists; exact (gl_conv _ _ _ _ _ _ _ _ _ _ G (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_equiv_el _ _ _ _ _ _ _ _ G G Cx Cy) Pc0 Gm) Qs Eu).
  - exact (gtie_along _ _ _ _ _ _ _ _ G gty_rel_com_u_equiv Pc0 (gtie_conv _ _ _ _ _ _ Qs Eu Ym)).
Qed.

(** The equivalence is glued and tied. *)
Theorem gl_com_u_equiv : (exists k, gl k (equiv (TEl Pc) (TEl B)) E D Delta (equiv (TEl Pi) (TEl b)) Fi (ceval Fc E D)) /\
  gtie Delta (equiv (TEl Pi) (TEl b)) Fi (ceval Fc E D).
Proof.
  destruct Hs as [Ha | Hr].
  - pose proof (line Ha) as L.
    pose proof (sat_entails_nil _ _ Ha) as Ea.
    pose proof (ccof_split_l _ (tm_dsubst1 r' T) (ceq r r') B _ _ G Ea) as Cc.
    assert (Ey : tm_eq [] Delta b (tm_dsubst1 r1 t) (TU j)).
    { pose proof Hk as (_ & _ & _ & Etb).
      exact (E_sym _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Etb _ (Stability.cof_le_cut _ _ Ea))). }
    destruct (gl_coe_equiv _ _ _ _ _ _ _ r' r G L GK) as (k & Gm).
    apply (finish k _ _ _ _ _ _ Gm (gtie_coe_equiv _ _ _ _ _ _ _ r' r G L GK)).
    + exact (E_split_l _ _ _ _ _ _ _ Tp Ea).
    + exact Ey.
    + exact (E_split_l _ _ _ _ _ _ _ Tf Ea).
    + exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ Cc) (gcl_point_per _ _ _ _ _ _ _ G L r' _ _)).
    + exact (gtie_univ_agree _ _ _ _ _ _ _ HD (creg_eval _ _ _ G) (creg_eval _ _ _ G)
        (gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ WU) (E_sym _ _ _ _ _ Ey) (gcl_point_tie _ _ _ _ _ _ _ G L r)) Yb).
    + refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_split_l _ _ (ceq r r') _ _ _ G Ea)) _).
      exact (cper_coe_equiv_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hu Ha).
  - pose proof (sat_entails_nil D (ceq r r') Hr) as Eb.
    destruct (gl_id_equiv _ _ _ _ _ _ _ G HD Yb Gb GK) as (k & Gm).
    apply (finish k _ _ _ _ _ _ Gm (gtie_id_equiv _ _ _ _ _ _ _ G HD Yb Gb)).
    + exact (E_split_r _ _ _ _ _ _ _ Tp Eb).
    + exact (Typing.E_refl _ _ _ _ Tb).
    + exact (E_split_r _ _ _ _ _ _ _ Tf Eb).
    + exact (PBP Hr _ _).
    + exact (PB _ _).
    + exact (cper_sym _ _ _ _ _ G (cper_split_id_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hu Hr)).
Qed.

End Stage.

(** * Examples *)

(** Along a trivial direction, the part is tied to its value, whatever the tube's cofibration. *)
Example gtie_com_u_part_refl l j E D Delta r a t b T B : cereg E ->
  gcom_prem l (TU j) E D Delta (TU j) r r a t b T B ->
  gtie Delta (TU j) (tsplit (csubst D a) (tm_dsubst1 (dsubst D r) t) (ceq (dsubst D r) (dsubst D r)) b)
    (ceval (tsplit a (tm_dsubst1 r T) (ceq r r) B) E D).
Proof. intros G H; exact (proj2 (gl_com_u_part _ _ _ _ _ _ _ _ _ _ _ _ G H (or_intror eq_refl))). Qed.
