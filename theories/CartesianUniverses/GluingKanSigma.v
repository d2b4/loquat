(** A composition at a Σ line in C4's gluing family: [gkan] at [TSigma] ([gkan_sigma]),
    given the predicates at the first components' line, at the filler's line and at the
    second components' line over each term related along the line ([gsig_parts_kan]).
    The composition at the end is [com_sigma]'s pair: its first projection is the
    composition that [gsig_fst_prem] gives the premises of, and its second, at each
    renaming, the composition that [gsig_snd_prem] does, moved along the model from the
    family at the filler to the family at the renamed first projection. Part (n4e4d3) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtSigma.v (CartesianCircle), whose
    [glued_com_at_sigma] this is. Departures: the line's parts are its generic instance's
    (GluingKanSigmaFst.v), and the types at the end are related to the clause's by
    [tyof_unique], where C3 converts along the shape.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanSigmaSnd.
From Loquat.CartesianUniverses Require Import ComPiSigmaSteps GluingReflectSigma NbeGlueCodes NbeKanInst NbeRbSigma Presupposition.
Import ListNotations.

(** * The projections of the composition *)

(** The projections of a composition at a Σ line are the compositions of its parts. *)
Lemma gsig_com_eq Delta A' L1 L2 y0 y a t b :
  kan_ok [] Delta A' y0 y a t b -> ty_eq [] (dshift_ctx Delta) A' (TSigma L1 L2) ->
  tm_eq [] Delta (com L1 y0 y a (fst t) (fst b)) (fst (com A' y0 y a t b)) (ty_dsubst1 y L1) /\
  tm_eq [] Delta (com (ty_subst1 (fill L1 y0 a (fst t) (fst b)) L2) y0 y a (snd t) (snd b)) (snd (com A' y0 y a t b))
    (ty_dsubst1 y (ty_subst1 (fill L1 y0 a (fst t) (fst b)) L2)).
Proof.
  intros HK QL.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ HK QL) as K0.
  pose proof (has_ty_wf_ctx _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ K0)) as HD.
  pose proof (E_trans _ _ _ _ _ _ (E_conv _ _ _ _ _ _ (kan_ok_com_eq _ _ _ _ _ _ _ _ HK QL) (ty_eq_dsubst1 [] _ _ _ y QL))
    (E_com_sigma _ _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ K0))) as E1.
  pose proof (com_sigma_fst _ _ _ _ _ _ _ _ _ HD K0) as F1.
  pose proof (com_sigma_snd _ _ _ _ _ _ _ _ _ HD K0) as F2.
  rewrite ty_dsubst1_subst1, fill_dsubst1.
  pose proof (E_fst _ _ _ _ _ _ E1) as E2.
  pose proof (E_trans _ _ _ _ _ _ E2 F1) as E3.
  pose proof (E_snd _ _ _ _ _ _ E1) as E4.
  pose proof (has_ty_wf_ty _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ E1))) as HS.
  split; [exact (E_sym _ _ _ _ _ E3) |].
  apply wf_sigma_inv in HS as [_ HB].
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HB (proj1 (tm_eq_has_ty _ _ _ _ _ E2)) E3) as Q.
  exact (E_sym _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_conv _ _ _ _ _ _ E4 Q) F2)).
Qed.

(** [gl_one] under a renaming. *)
Lemma gl_one_ren l xi A rho delta Gamma Delta T u c : cereg rho -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gl_one l A rho delta Gamma T u c -> gl_one l A (cenv_ren xi rho) delta Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
Proof.
  intros Gr Hxi HD (P & E & D & He).
  destruct (glu_ren_lvl l xi _ _ _ _ _ D Gr) as (P' & E' & D' & L).
  exists P', E'; exact (conj D' (proj2 (L _ _ Hxi HD) _ _ _ He)).
Qed.

(** * The model at the target *)

Section Target.
Variables (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) (r r' : dim) (a : cof) (T B : tm).
Hypotheses (G : cereg rho)
  (HL : forall s x, cteq l (TSigma A1 B1) (cenv_shift s rho) (dscons x (dcomp s delta))
     (TSigma A1 B1) (cenv_shift s rho) (dscons x (dcomp s delta)))
  (Mb : cper (TSigma A1 B1) rho (dscons (dsubst delta r) delta) (ceval B rho delta) (ceval B rho delta))
  (Mt : forall s x, Semantics.sat (dcomp s delta) a -> cper (TSigma A1 B1) (cenv_shift s rho) (dscons x (dcomp s delta))
     (ctube T rho delta s x) (ctube T rho delta s x))
  (Mtb : forall s, Semantics.sat (dcomp s delta) a -> cper (TSigma A1 B1) (cenv_shift s rho)
     (dscons (dsubst (dcomp s delta) r) (dcomp s delta))
     (ctube T rho delta s (dsubst (dcomp s delta) r)) (comp_shift s (ceval B rho delta)))
  (K1 : ckan_at l A1 A1 rho rho delta).

Local Notation D' := (dscons (dsubst delta r') delta).
Local Notation F := (fill A1 r a (fst T) (fst B)).
Local Notation BF := (ty_subst1 F B1).
Local Notation c := (ceval (com (TSigma A1 B1) r r' a T B) rho delta).
Local Notation K1v := (ceval (com A1 r r' a (fst T) (fst B)) rho delta).
Local Notation K2v := (ceval (com BF r r' a (snd T) (snd B)) rho delta).
Local Notation Ex xi := (cenv_ren xi (cenv_shift dvar rho)).
Local Notation Dx := (dcomp dvar D').

Lemma gk_creg : creg c.
Proof. apply creg_eval, G. Qed.

Lemma gk_cof_fst : ccof (cfst c) K1v.
Proof.
  exact (ccof_trans _ _ _ (ccof_fst _ _ gk_creg (creg_eval (com_sigma A1 B1 r r' a T B) _ _ G) (ccof_com_sigma _ _ _ _ _ _ _ _ _ G))
    (ccof_fst_pair _ _ _ _ G)).
Qed.

Lemma gk_cof_snd : ccof (csnd c) K2v.
Proof.
  exact (ccof_trans _ _ _ (ccof_snd _ _ gk_creg (creg_eval (com_sigma A1 B1 r r' a T B) _ _ G) (ccof_com_sigma _ _ _ _ _ _ _ _ _ G))
    (ccof_snd_pair _ _ _ _ G)).
Qed.

Let self := sigma_self l A1 B1 A1 B1 r' rho rho delta G G HL.

(** The filler at the target, renamed, is the renamed first projection. *)
Lemma gk_fill_target xi : cper A1 (Ex xi) Dx (ceval F (Ex xi) Dx) (cren xi (cfst c)).
Proof.
  assert (Gx : cereg (Ex xi)) by (apply cereg_ren, cereg_shift, G).
  pose proof (proj1 (cteq_sigma_fam _ _ _ _ _ xi dvar c c G self)) as SA.
  pose proof (cper_kripke _ _ _ _ xi dvar _ _ _ _ _ G Gx SA
    (sigma_fill_target_id l A1 B1 A1 B1 r r r' r' a a T T B B rho rho delta G G eq_refl eq_refl (fun _ => iff_refl _) HL Mb Mt Mtb K1)) as P.
  apply (cper_l_eq _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) (comp_eq_eval_kripke _ _ _ _ _ G)) in P.
  refine (cper_r_ccof _ _ _ _ _ _ Gx (creg_ren _ _ (creg_fst _ gk_creg)) _ P).
  apply ccof_ren, (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ G)))), ccof_sym, gk_cof_fst.
Qed.

(** The family at the filler at the target is the family at a term related to the renamed
    first projection. *)
Lemma gk_fam xi x : cper A1 (Ex xi) Dx x (cren xi (cfst c)) -> cteq l BF (Ex xi) Dx B1 (ccons x (Ex xi)) Dx.
Proof.
  intros Hx.
  assert (Gx : cereg (Ex xi)) by (apply cereg_ren, cereg_shift, G).
  pose proof (gk_fill_target xi) as Tg.
  pose proof (cper_trans _ _ _ _ _ _ Gx Hx (cper_sym _ _ _ _ _ Gx Tg)) as HaF.
  destruct (cper_reg _ _ _ _ _ HaF) as (Rx & RF).
  assert (GF : cereg (ccons (ceval F (Ex xi) Dx) (Ex xi))) by (apply cereg_ccons; assumption).
  assert (Ga : cereg (ccons x (Ex xi))) by (apply cereg_ccons; assumption).
  pose proof (proj2 (cteq_sigma_fam _ _ _ _ _ xi dvar x _ G self) HaF) as SB.
  pose proof (cteq_subst1_inst l F B1 (Ex xi) Dx Gx
    (proj2 (cteq_sigma_fam _ _ _ _ _ xi dvar _ _ G self) (cper_refl_r _ _ _ _ _ Gx HaF))) as C.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ Gx GF Ga C (cteq_sym _ _ _ _ _ _ _ Ga GF SB)).
Qed.

End Target.

(** * The predicate at Σ *)

(** What the case at Σ reads of a line's parts: the predicates at the first components'
    line and at the filler's, and at the second components' line over each term related
    along the line. *)
Definition gsig_parts_kan (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) : Prop :=
  let FL := ty_dsubst (dup dshift) A1 in
  let Eg := cenv_shift dshift rho in
  ckan_at l A1 A1 rho rho delta /\ gkan l A1 rho delta /\
  (forall s, ckan_at l FL FL (cenv_shift s Eg) (cenv_shift s Eg) (dcomp s (dup delta))) /\
  (forall s, gkan l FL (cenv_shift s Eg) (dcomp s (dup delta))) /\ gkan_tie FL Eg (dup delta) /\
  forall u, (forall s x, let E := cenv_shift s rho in let D := dscons x (dcomp s delta) in
      cper A1 E D (ceval u E D) (ceval u E D)) ->
    ckan_at l (ty_subst1 u B1) (ty_subst1 u B1) rho rho delta /\ gkan l (ty_subst1 u B1) rho delta.

Theorem gkan_sigma l A1 B1 rho delta : cereg rho -> gsig_parts_kan l A1 B1 rho delta -> gkan l (TSigma A1 B1) rho delta.
Proof.
  intros Gr HK Delta A' r r' a t b T B H.
  cbv zeta in HK; destruct HK as (K1 & GK1 & KF & GF & TF & KB).
  destruct (gsig_line_parts l A1 B1 rho delta Delta A' r r' a t b T B H) as (L1 & L2 & PA & EA & PB & EB & DA & DB & QL & Hf).
  destruct (gty_one_end _ _ _ _ _ _ (dsubst delta r') Gr (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar _)) as (P & E & D & Hp).
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA' & EA' & PB' & EB' & DA' & DB' & SP & SE).
  destruct (proj1 (SP _ _) Hp) as (Ty & T1 & T2 & Q & Hf').
  exists P, E; split; [exact D |].
  apply (proj2 (SE _ _ _ _)).
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Kan.
  pose proof (gp_com _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Pc.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Kan) as Hu.
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HW.
  destruct (gsig_com_eq _ _ _ _ _ _ _ _ _ Kan QL) as (Ef & Es).
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & HL & Mb & Mt & Mtb).
  pose proof (gk_cof_fst A1 B1 rho delta r r' a T B Gr) as Cf.
  pose proof (gk_cof_snd A1 B1 rho delta r r' a T B Gr) as Cs.
  pose proof (gk_creg A1 B1 rho delta r r' a T B Gr) as Rc.
  (* The compositions of the components. *)
  pose proof (GK1 _ _ _ _ _ _ _ _ _ (gsig_fst_prem l A1 B1 rho delta Delta A' r r' a t b T B Gr H L1 L2 PA EA PB DA QL Hf K1)) as G1.
  destruct (KB (fill A1 r a (fst T) (fst B)) (fun s x => proj1 (ss_fk l A1 B1 rho delta Delta A' r r' a t b T B Gr H KF s x))) as (Kb & Gb).
  pose proof (Gb _ _ _ _ _ _ _ _ _ (gsig_snd_prem l A1 B1 rho delta Delta A' r r' a t b T B Gr H L1 L2 PA EA PB EB DA DB QL Hf K1 KF GF TF Kb)) as G2.
  split; [exact (conj Rc (conj Hu Ty)) |].
  exists T1, T2; split; [exact Q | split; [exact Hf' |]].
  split; [intros xi; exact (proj1 (cper_sigma_ren _ _ _ _ _ xi Gr Pc)) |].
  split.
  - (* The first projection, at the identity. *)
    assert (G0 : cereg (cenv_ren (fun n => n) (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
    pose proof (proj1 (cper_sigma_ren _ _ _ _ _ (fun n => n) Gr Pc)) as P0.
    apply (cper_l_eq _ _ _ _ _ _ G0 (creg_fst _ Rc) (comp_eq_ren_id _)) in P0.
    apply (cper_r_eq _ _ _ _ _ _ G0 (creg_fst _ Rc) (comp_eq_ren_id _)) in P0.
    pose proof (cper_l_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ Gr) Cf P0) as P1.
    pose proof (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) (seq_sym _ _ (dcomp_id_l _))
      (creg_eval _ _ _ Gr) (comp_eq_refl _) G1) as G3.
    pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ G0 P1 (DA' (fun n => n) dvar) G3) as He1.
    assert (H0 : ren_ok (fun n => n) (dctx dvar Delta) Delta) by (rewrite dctx_id; apply ren_ok_id).
    pose proof (proj1 (proj2 Hf' dvar _ Delta H0 HW)) as PT.
    rewrite ty_dsubst_id, ty_ren_id in PT.
    pose proof (tyof_unique _ _ _ _ _ _ _ _ G0 (ceenv_refl _) (seq_refl _)
      (glu_tm_tyof _ _ _ _ _ _ _ (DA' (fun n => n) dvar) G0 _ _ _ _ He1) (glu_tyof _ _ _ _ _ _ _ (DA' (fun n => n) dvar) G0 _ _ PT)) as EZ.
    exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (DA' (fun n => n) dvar) G0 He1 EZ Ef).
  - (* The second projection, at a renaming. *)
    intros xi Theta Hxi HD x Hx Ex Go Te.
    assert (Gx : cereg (cenv_ren xi (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
    assert (Gc : cereg (ccons x (cenv_ren xi (cenv_shift dvar rho)))) by (apply cereg_ccons; [exact (proj1 (cper_reg _ _ _ _ _ Hx)) | exact Gx]).
    assert (H0 : ren_ok xi (dctx dvar Delta) Theta) by (rewrite dctx_id; exact Hxi).
    pose proof (proj2 (proj2 Hf' dvar xi Theta H0 HD)) as PF.
    rewrite (ty_dsubst_id T1), (ty_dsubst_id T2) in PF.
    pose proof (proj2 (cper_sigma_ren _ _ _ _ _ xi Gr Pc) x Hx Ex) as Ps.
    assert (Rv : creg (cren xi (ceval (com (ty_subst1 (fill A1 r a (fst T) (fst B)) B1) r r' a (snd T) (snd B)) rho delta)))
      by (apply creg_ren, creg_eval, Gr).
    pose proof (cper_l_ccof _ _ _ _ _ _ Gc Rv (ccof_ren _ _ _ Cs) Ps) as Pr.
    pose proof (gl_one_ren _ xi _ _ _ _ _ _ _ _ Gr Hxi HD G2) as G3.
    pose proof (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gr) Gx (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)))
      (seq_sym _ _ (dcomp_id_l _)) Rv (comp_eq_refl _) G3) as G4.
    assert (Px : cper A1 (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar (dscons (dsubst delta r') delta)) x (cren xi (cfst (ceval (com (TSigma A1 B1) r r' a T B) rho delta))))
      by exact (cper_r_eq _ _ _ _ _ _ Gx (proj2 (cper_reg _ _ _ _ _ (proj1 (cper_sigma_ren _ _ _ _ _ xi Gr Pc)))) Ex Hx).
    pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gx Gc
      (gk_fam l A1 B1 rho delta r r' a T B Gr HL Mb Mt Mtb K1 xi x Px) Pr G4) as G5.
    pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ Gc Ps (DB' xi dvar x Hx) G5) as He3.
    pose proof (tyof_unique _ _ _ _ _ _ _ _ Gc (ceenv_refl _) (seq_refl _)
      (glu_tm_tyof _ _ _ _ _ _ _ (DB' xi dvar x Hx) Gc _ _ _ _ He3) (glu_tyof _ _ _ _ _ _ _ (DB' xi dvar x Hx) Gc _ _ (PF _ x Hx Go Te))) as EZ.
    exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (DB' xi dvar x Hx) Gc He3 EZ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Es)).
Qed.

(** * Examples *)

(** The case at the pairs of booleans needs only what its parts read. *)
Example gkan_sigma_bool l rho delta : cereg rho -> gsig_parts_kan l TBool TBool rho delta -> gkan l (TSigma TBool TBool) rho delta.
Proof. apply gkan_sigma. Qed.
