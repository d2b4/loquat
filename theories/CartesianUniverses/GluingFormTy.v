(** A type former's instance read by C4's gluing family (Gluing.v), when the instance is only
    related to the closure: C4 has no inversion of type equality, so a family [glu] at
    [TPath L a0 a1], or at a Π or Σ closure, says nothing of a type equal to it except through
    the closure, and a type built by hand, such as a fiber's, must be read clause by clause. A
    path type's instance holds at the clause from its line and its ends ([gpath_of]), a Π's or
    Σ's from its domain and family ([gpi_of], [gsigma_of], by [gpair_of]), with the relation of
    the instantiated family ([gty_rel_family]). Part (n4e5c1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle), whose [glued_ty_hfiber]
    reads these formers from the types' shapes. Departure: every reading goes through the
    relation to the closure.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses Require Export GluingKanBound.
From Loquat.CartesianUniverses Require Import GluingPiParts NbeKanInst NbeRbSigma NbeRbPath NbeSemPath NbeSemComplete GluingReflect.
Import ListNotations.

(** * Reading at a derivation *)

Lemma gty_one_read l A rho delta P E Gamma T : cereg rho -> glu l A rho delta P E ->
  gty_one l A rho delta Gamma T -> P Gamma T.
Proof.
  intros Gr D (P' & E' & D' & Hp).
  exact (proj2 (proj1 (glu_irrel _ _ _ _ _ _ _ _ D D' Gr) _ _) Hp).
Qed.

(** * A path type *)

Section Path.
Variables (l k : nat) (L : ty) (a0 a1 : tm) (E0 : cenv) (D0 : stage) (Gamma : list ty) (T1 : ty) (t0 t1 : tm).
Hypotheses (Gr : cereg E0) (Wc : wf_ctx [] Gamma)
  (HL : forall s r, gty_one l L (cenv_shift s E0) (dscons r (dcomp s D0)) (dctx s Gamma) (ty_dsubst (dscons r s) T1))
  (C : cteq k (TPath T1 t0 t1) (cenv_id Gamma) dvar (TPath L a0 a1) E0 D0)
  (G0 : gl l L E0 (dscons d0 D0) Gamma (ty_dsubst1 d0 T1) t0 (ceval a0 E0 D0))
  (Y0 : gtie Gamma (ty_dsubst1 d0 T1) t0 (ceval a0 E0 D0))
  (G1 : gl l L E0 (dscons d1 D0) Gamma (ty_dsubst1 d1 T1) t1 (ceval a1 E0 D0))
  (Y1 : gtie Gamma (ty_dsubst1 d1 T1) t1 (ceval a1 E0 D0)).

Let GE := cereg_cenv_ctx Gamma (fun k => k).

Lemma gpath_of_tyof : tyof (TPath L a0 a1) E0 D0 Gamma (TPath T1 t0 t1).
Proof.
  pose proof (cteq_refl _ _ _ _ _ _ _ Gr GE (cteq_sym _ _ _ _ _ _ _ GE Gr C)) as Cs.
  assert (P0 : cper L E0 (dscons d0 D0) (ceval a0 E0 D0) (ceval a0 E0 D0))
    by exact (cteq_path_end false _ _ _ _ _ _ _ _ _ _ _ Gr Gr Cs).
  assert (P1 : cper L E0 (dscons d1 D0) (ceval a1 E0 D0) (ceval a1 E0 D0))
    by exact (cteq_path_end true _ _ _ _ _ _ _ _ _ _ _ Gr Gr Cs).
  destruct (cper_crb_self _ _ _ _ Gr P0) as (n0 & C0).
  destruct (cper_crb_self _ _ _ _ Gr P1) as (n1 & C1).
  pose proof (gl_reify _ _ _ _ _ _ _ _ _ Gr G0 Y0 P0 C0) as N0.
  pose proof (gl_reify _ _ _ _ _ _ _ _ _ Gr G1 Y1 P1 C1) as N1.
  destruct (HL dshift (dvar 0)) as (P & E & D & Hp); rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
  destruct (glu_tyof _ _ _ _ _ _ _ D (cereg_shift _ _ Gr) _ _ Hp) as (NA & RA & Na & _).
  pose proof (crbty_path_of _ _ _ _ _ _ _ _ Gr RA C0 C1) as Rp.
  exists (TPath NA n0 n1); split; [exact Rp | split; [exact (nt_path _ _ _ _ _ _ _ Na N0 N1) | exact (nbety_of_cteq _ _ _ _ _ _ _ Gr C Rp)]].
Qed.

Theorem gpath_of P E : wf_ty [] Gamma (TPath T1 t0 t1) -> glu l (TPath L a0 a1) E0 D0 P E -> P Gamma (TPath T1 t0 t1).
Proof.
  intros WF D.
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D) as (PA & EA & DA & SP & _).
  apply (proj2 (SP _ _)); split; [exact gpath_of_tyof |].
  exists T1, t0, t1; split; [exact (TE_refl _ _ _ WF) |].
  pose proof (cereg_shift dvar _ Gr) as Gd.
  split; [| split].
  - intros s r; exact (gty_one_read _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (DA s r) (HL s r)).
  - pose proof (creg_eval a0 _ D0 Gr) as Rc.
    exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gd Rc (DA dvar d0)
      (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr Gd (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))
        (dscons_seq _ _ _ (seq_sym _ _ (dcomp_id_l D0))) Rc (comp_eq_refl _) G0)).
  - pose proof (creg_eval a1 _ D0 Gr) as Rc.
    exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gd Rc (DA dvar d1)
      (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr Gd (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))
        (dscons_seq _ _ _ (seq_sym _ _ (dcomp_id_l D0))) Rc (comp_eq_refl _) G1)).
Qed.
End Path.

(** * A family's instance, related to its closure *)

Section Family.
Variables (K : ty -> ty -> ty) (A B : ty).
Hypothesis K_parts : forall k X Y E D E' D', cereg E -> cereg E' -> cteq k (K X Y) E D (K A B) E' D' ->
  forall a a', cper X E D a a' -> cteq k Y (ccons a E) D B (ccons a' E') D'.
Hypothesis K_ren : forall xi X Y, ty_ren xi (K X Y) = K (ty_ren xi X) (ty_ren (up_ren xi) Y).
Hypothesis K_ds : forall t X Y, ty_dsubst t (K X Y) = K (ty_dsubst t X) (ty_dsubst t Y).

Theorem gty_rel_family Delta U1 U2 E0 D0 b x : cereg E0 -> creg x ->
  gty_rel Delta (K U1 U2) (K A B) E0 D0 -> gtie Delta U1 b x ->
  gty_rel Delta (ty_subst1 b U2) B (ccons x E0) D0.
Proof.
  intros Gr Rx Rel Hy tau xi' Delta' Hxi HD.
  destruct (Rel tau xi' Delta' Hxi HD) as (k & C); exists k.
  rewrite K_ds, K_ren in C.
  pose proof (Hy tau xi' Delta' Hxi HD) as Pb.
  pose proof (cereg_cenv_ctx Delta' (fun k => k)) as GE.
  pose proof (cereg_ren xi' _ (cereg_shift tau _ Gr)) as Gx.
  pose proof (K_parts _ _ _ _ _ _ _ GE Gx C _ _ Pb) as Cs.
  destruct (cper_reg _ _ _ _ _ Pb) as (Ra & Rb).
  pose proof (cereg_ccons _ _ Ra GE) as GA.
  pose proof (cereg_ccons _ _ Rb Gx) as GB.
  pose proof (cteq_subst1_inst _ (tm_ren xi' (tm_dsubst tau b)) _ _ _ GE (cteq_refl _ _ _ _ _ _ _ GA GB Cs)) as C1.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ GE GA GB C1 Cs) as C2.
  rewrite ty_dsubst_subst1, ty_ren_subst1.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE GB GE _ (ceenv_refl _) (seq_refl _) _ (seq_refl _) C2).
  - apply cereg_ren, cereg_shift, cereg_ccons; assumption.
  - intros [| n]; apply comp_eq_refl.
Qed.
End Family.

(** * A Π or Σ type *)

(** The parts of a Π or Σ type, from each part glued at its later stages. *)
Lemma gfam_of l A B rho delta PA EA PB EB Gamma T1 T2 : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  gty_rel Gamma T1 A rho delta ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta ->
     gty_one l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1))) ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta -> forall b x,
     cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
     gl l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gtie Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gty_one l B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) Delta
       (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma T2)))) ->
  gfam A rho delta PA EA PB Gamma T1 T2.
Proof.
  intros Gr DA DB Rd PT PF.
  assert (GX : forall xi s, cereg (cenv_ren xi (cenv_shift s rho))) by (intros; apply cereg_ren, cereg_shift, Gr).
  split; [exact Rd |]; intros sigma xi Delta Hxi HD; split.
  - exact (gty_one_read _ _ _ _ _ _ _ _ (GX _ _) (DA xi sigma) (PT sigma xi Delta Hxi HD)).
  - intros b x Hx Hb Hy.
    pose proof (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr DA Hb) as Gb.
    exact (gty_one_read _ _ _ _ _ _ _ _ (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (GX _ _)) (DB xi sigma x Hx)
      (PF sigma xi Delta Hxi HD b x Hx Gb Hy)).
Qed.


Section Bind.
Variables (K : ty -> ty -> ty) (A B : ty).
Hypothesis K_inv : forall l rho delta P E, glu l (K A B) rho delta P E ->
  exists PA EA PB EB,
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) /\
  gty_same P (gpair_ty K A rho delta PA EA PB (K A B)).
Hypothesis K_var : forall rho delta c, cereg rho -> cper (K A B) rho delta c c ->
  cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
    (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)).
Hypothesis K_rb : forall rho delta NA NB, cereg rho -> crbty A rho delta NA ->
  crbty B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) NB ->
  crbty (K A B) rho delta (K NA NB).
Hypothesis K_nt : forall Delta T1 T2 NA NB, nfty_of Delta T1 NA -> nfty_of (T1 :: Delta) T2 NB ->
  nfty_of Delta (K T1 T2) (K NA NB).

Theorem gpair_of l rho delta P E Gamma T1 T2 : cereg rho -> wf_ty [] Gamma (K T1 T2) -> wf_ctx [] (T1 :: Gamma) ->
  gty_rel Gamma (K T1 T2) (K A B) rho delta -> gty_rel Gamma T1 A rho delta ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta ->
     gty_one l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1))) ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta -> forall b x,
     cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
     gl l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gtie Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gty_one l B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) Delta
       (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma T2)))) ->
  glu l (K A B) rho delta P E -> P Gamma (K T1 T2).
Proof.
  intros Gr WF Wc Rel Rd PT PF D.
  destruct (K_inv _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & SP).
  assert (GX : forall xi s, cereg (cenv_ren xi (cenv_shift s rho))) by (intros; apply cereg_ren, cereg_shift, Gr).
  pose proof (gfam_of _ _ _ _ _ _ _ _ _ _ _ _ Gr DA DB Rd PT PF) as Hf.
  apply (proj2 (SP _ _)); split; [| do 2 eexists; exact (conj (TE_refl _ _ _ WF) Hf)].
  pose proof (wf_ty_wf_ctx _ _ _ WF) as Wd.
  destruct (gty_rel_id _ _ _ _ _ Gr Wd Rel) as (k & C0).
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GE.
  pose proof (cteq_refl _ _ _ _ _ _ _ Gr GE (cteq_sym _ _ _ _ _ _ _ GE Gr C0)) as Cs.
  pose proof (K_var _ _ _ Gr (cper_creflect _ _ _ _ _ Gr (nterm_var 0) Cs)) as Px.
  pose proof (fun xi s => proj1 (glu_grr _ _ _ _ _ _ (DA xi s) (GX xi s))) as RA.
  pose proof (gout_var _ _ _ _ _ _ _ _ _ Gr RA Px Wc Hf) as Hv.
  destruct (gfam_parts_id _ _ A B rho delta _ _ _ _ Gamma _ _ Gr Wd DA DB Px Hv Hf) as (NA & NB & RA' & RB & Na & Nb).
  pose proof (K_rb _ _ _ _ Gr RA' RB) as Rp.
  exists (K NA NB); exact (conj Rp (conj (K_nt _ _ _ _ _ Na Nb) (nbety_of_cteq _ _ _ _ _ _ _ Gr C0 Rp))).
Qed.
End Bind.

Corollary gpi_of l A B rho delta P E Gamma T1 T2 : cereg rho -> wf_ty [] Gamma (TPi T1 T2) -> wf_ctx [] (T1 :: Gamma) ->
  gty_rel Gamma (TPi T1 T2) (TPi A B) rho delta -> gty_rel Gamma T1 A rho delta ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta ->
     gty_one l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1))) ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta -> forall b x,
     cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
     gl l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gtie Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gty_one l B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) Delta
       (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma T2)))) ->
  glu l (TPi A B) rho delta P E -> P Gamma (TPi T1 T2).
Proof.
  refine (gpair_of TPi A B _ (cvar0_pi A B) (crbty_pi_of A B) _ l rho delta P E Gamma T1 T2).
  - intros l0 r0 d0' P0 E0 D; destruct (glu_pi_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & SP & _).
    exists PA, EA, PB, EB; exact (conj DA (conj DB SP)).
  - intros Delta X Y NA NB Na Nb; exact (nt_pi _ _ _ _ _ Na Nb).
Qed.

Corollary gsigma_of l A B rho delta P E Gamma T1 T2 : cereg rho -> wf_ty [] Gamma (TSigma T1 T2) -> wf_ctx [] (T1 :: Gamma) ->
  gty_rel Gamma (TSigma T1 T2) (TSigma A B) rho delta -> gty_rel Gamma T1 A rho delta ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta ->
     gty_one l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1))) ->
  (forall sigma xi Delta, ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta -> forall b x,
     cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
     gl l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gtie Delta (ty_ren xi (ty_dsubst sigma T1)) b x ->
     gty_one l B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) Delta
       (ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma T2)))) ->
  glu l (TSigma A B) rho delta P E -> P Gamma (TSigma T1 T2).
Proof.
  refine (gpair_of TSigma A B _ (cvar0_sigma A B) (crbty_sigma_of A B) _ l rho delta P E Gamma T1 T2).
  - intros l0 r0 d0' P0 E0 D; destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & SP & _).
    exists PA, EA, PB, EB; exact (conj DA (conj DB SP)).
  - intros Delta X Y NA NB Na Nb; exact (nt_sigma _ _ _ _ _ Na Nb).
Qed.

(** * Examples *)

(** The relation of the booleans to their closure at the context's own environment. *)
Example gty_rel_id_bool Gamma rho delta : cereg rho -> wf_ctx [] Gamma ->
  gty_rel Gamma TBool TBool rho delta -> exists k, cteq k TBool (cenv_id Gamma) dvar TBool rho delta.
Proof. intros G W R; exact (gty_rel_id _ _ _ _ _ G W R). Qed.
