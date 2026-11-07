(** Tools for reading a fiber in C4's gluing family (Gluing.v): the application of a glued function
    at its own stage ([gl_app_id]) and into a constant family ([gl_app_const]), the path type at a constant line ([gpath_const]), and
    what a glued type, term and function become at a later stage ([gl_eval_stage],
    [gtie_eval_stage], [gl_later], [gty_later], [ty_fun_later]), and a tie read in the environment of a later context and back
    ([gtie_stage], [gtie_of_stage]). Part (n4e5c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle). Departure: the path type
    is read through its relation to the closure, by GluingFormTy.v.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingFormTy.
From Loquat.CartesianUniverses Require Import GluingKanPiApp GluingPathParts GluingTeq NbeGlueCodes NbeKanLeftSubst NbeNeApp NbeRenLaws NbeSemComplete NbeSimClo.
Import ListNotations.

(** * An application at its own stage, and at a function into a constant family *)

Lemma gl_app_id l A1 B1 E D Delta T f F Y u c : cereg E -> creg F -> wf_ctx [] Delta -> cper A1 E D c c ->
  gl l (TPi A1 B1) E D Delta T f F -> gl l A1 E D Delta Y u c -> gtie Delta Y u c ->
  exists T2, gl l B1 (ccons c E) D Delta T2 (app f u) (capp F c).
Proof.
  intros Gr RF Wd Pc Hf Hu Yu.
  pose proof (cereg_shift dvar _ Gr) as Gs.
  pose proof (cereg_ren (fun n => n) _ Gs) as G0.
  pose proof (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) as E0.
  pose proof (seq_sym _ _ (dcomp_id_l D)) as Q0.
  pose proof (proj1 (cper_reg _ _ _ _ _ Pc)) as Rc.
  destruct (gl_fun_app _ _ _ _ _ _ _ _ _ (fun n => n) Delta Y u c Gr RF Hf (ren_ok_id _) Wd
    (cper_eenv _ _ _ _ _ _ _ Gr G0 E0 Q0 Pc)
    (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G0 E0 Q0 Rc (comp_eq_refl _) Hu) Yu) as (T2 & H).
  rewrite tm_ren_id in H.
  eexists.
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rc G0) (cereg_ccons _ _ Rc Gr) _ (dcomp_id_l _) (creg_app _ _ RF Rc) _ H).
  - intros [| k]; [apply comp_eq_refl |]; exact (ceenv_ren_id_shift _ Gr k).
  - exact (comp_eq_app _ _ _ _ (comp_eq_ren_id _) (comp_eq_refl _)).
Qed.

Lemma gl_app_const l Tc Bc E D Delta Tf f Fv b x T1 B1 : cereg E -> creg Fv -> wf_ctx [] Delta ->
  (forall s, cteq l Bc (cenv_shift s E) (dcomp s D) Bc (cenv_shift s E) (dcomp s D)) ->
  cper (TPi Tc (ty_ren S Bc)) E D Fv Fv -> cper Tc E D x x ->
  gl l (TPi Tc (ty_ren S Bc)) E D Delta Tf f Fv -> gl l Tc E D Delta T1 b x -> gtie Delta T1 b x ->
  gty l Bc E D Delta B1 -> gl l Bc E D Delta B1 (app f b) (capp Fv x).
Proof.
  intros Gr RF Wd HC PF Px Gf Gb Yb GB.
  destruct (gl_app_id _ _ _ _ _ _ _ _ _ _ _ _ Gr RF Wd Px Gf Gb Yb) as (T2 & H).
  pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Px)) Gr) as Gc.
  assert (Hm : cteq l (ty_ren S Bc) (ccons x E) D Bc E D).
  { apply (proj2 (cteq_ty_ren_l _ _ _ _ _ _ _ _ Gc Gr)).
    pose proof (cereg_shift dvar _ Gr) as Gs.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs Gr Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) (ceenv_shift_dvar _ Gr) (dcomp_id_l _) (HC dvar)). }
  assert (HdB : forall s, exists P E0, glu l Bc (cenv_shift s E) (dcomp s D) P E0).
  { intros s; destruct (HC s) as (R & Dt); exact (glu_of_teq _ _ _ _ _ _ _ _ Dt (cereg_shift _ _ Gr) (cereg_shift _ _ Gr)). }
  pose proof (gl_along _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr Hm (cper_fun_app _ _ _ _ _ _ _ _ Gr PF Px) HdB H) as H4.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) (gl_tyof _ _ _ _ _ _ _ _ Gr H4)
    (gty_tyof _ _ _ _ _ _ Gr GB)) as Eq2.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr H4 Eq2 (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ H4))).
Qed.

(** * A path type at a constant line *)

Lemma cteq_const_line l Bc E D L E2 r : cereg E -> cereg E2 ->
  cteq l Bc E D L E2 D -> cteq l Bc E D (ty_dshift L) E2 (dscons r D).
Proof.
  intros G G2 C; apply (cteq_dsubst_r _ _ _ _ _ _ _ _ G G2).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G2 G G2 (ceenv_refl _) (seq_refl _) (ceenv_refl _) (seq_sym _ _ (dshift_seq _ _)) C).
Qed.

Section Const.
Variables (l : nat) (L : ty) (a0 a1 : tm) (E2 : cenv) (D : stage) (Bc : ty) (E : cenv) (Delta : list ty) (B1 : ty) (t0 t1 : tm) (c0 c1 : comp).
Hypotheses (G2 : cereg E2) (G : cereg E)
  (HC : forall s, cteq l Bc (cenv_shift s E) (dcomp s D) L (cenv_shift s E2) (dcomp s D))
  (GB : gty l Bc E D Delta B1)
  (G0 : gl l Bc E D Delta B1 t0 c0) (Y0 : gtie Delta B1 t0 (ceval a0 E2 D)) (P0 : cper L E2 D c0 (ceval a0 E2 D))
  (G1 : gl l Bc E D Delta B1 t1 c1) (Y1 : gtie Delta B1 t1 (ceval a1 E2 D)) (P1 : cper L E2 D c1 (ceval a1 E2 D)).

Let GS s : cereg (cenv_shift s E) := cereg_shift s _ G.
Let GS2 s : cereg (cenv_shift s E2) := cereg_shift s _ G2.

Lemma const_line s r : cteq l Bc (cenv_shift s E) (dcomp s D) (ty_dshift L) (cenv_shift s E2) (dscons r (dcomp s D)).
Proof. exact (cteq_const_line _ _ _ _ _ _ _ (GS s) (GS2 s) (HC s)). Qed.

Lemma const_at_end r t c a : gl l Bc E D Delta B1 t c -> cper L E2 D c (ceval a E2 D) ->
  gl l (ty_dshift L) E2 (dscons r D) Delta (ty_dsubst1 r (ty_dshift B1)) t (ceval a E2 D).
Proof.
  intros H P; rewrite ty_dsubst1_shift.
  pose proof (const_line dvar r) as C0.
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS dvar) (GS2 dvar) G G2 (ceenv_shift_dvar _ G) (dcomp_id_l _) (ceenv_shift_dvar _ G2)
    (dscons_seq _ _ _ (dcomp_id_l _)) C0) as C1.
  refine (gl_along _ _ _ _ _ _ _ _ _ _ _ _ _ G G2 C1 (proj2 (cper_dshift _ _ _ _ _ _ G2) P) _ H).
  intros s; destruct (const_line s (dsubst s r)) as (R & Dt).
  destruct (glu_of_teq_r _ _ _ _ _ _ _ _ Dt (GS s) (GS2 s)) as (P' & E' & D').
  exists P', E'; refine (glu_ext _ _ _ _ _ _ _ _ (GS2 s) (GS2 s) (ceenv_refl _) _ D').
  intros [| n]; reflexivity.
Qed.

Theorem gpath_const P Q :
  wf_ty [] Delta (TPath (ty_dshift B1) t0 t1) ->
  gty_rel Delta (TPath (ty_dshift B1) t0 t1) (TPath (ty_dshift L) a0 a1) E2 D ->
  glu l (TPath (ty_dshift L) a0 a1) E2 D P Q -> P Delta (TPath (ty_dshift B1) t0 t1).
Proof.
  intros WF Rel Dg.
  pose proof (wf_ty_wf_ctx _ _ _ WF) as Wd.
  destruct (gty_rel_id _ _ _ _ _ G2 Wd Rel) as (k & C).
  refine (gpath_of _ k _ _ _ _ _ _ _ _ _ G2 _ C (const_at_end _ _ _ _ G0 P0) _ (const_at_end _ _ _ _ G1 P1) _ _ _ WF Dg).
  - intros s r.
    rewrite ty_dsubst_dscons_dshift.
    refine (gty_one_model _ _ _ _ _ _ _ _ _ (GS s) (GS2 s) (const_line s r) _).
    exact (gty_at _ _ _ _ _ _ (GS s) (gty_dsubst _ s _ _ _ _ _ G GB)).
  - rewrite ty_dsubst1_shift; exact Y0.
  - rewrite ty_dsubst1_shift; exact Y1.
Qed.
End Const.

(** * What moves to later stages *)

Lemma comp_eq_later t xi sigma E0 D0 : cereg E0 ->
  comp_eq (cren xi (comp_shift sigma (ceval t E0 D0))) (ceval t (cenv_ren xi (cenv_shift sigma E0)) (dcomp sigma D0)).
Proof. intros Gr; exact (comp_eq_trans _ _ _ (comp_eq_ren xi _ _ (comp_eq_shift_eval _ _ _ _ Gr)) (comp_eq_ren_eval _ _ _ _)). Qed.

(** A tie read in the environment of a later context, against the closure moved to that stage. *)
Lemma gtie_stage Gamma A c (Z : tm) E D tau xi Theta : cereg E -> ren_ok xi (dctx tau Gamma) Theta -> wf_ctx [] Theta ->
  gtie Gamma A c (ceval Z E D) ->
  cper (ty_ren xi (ty_dsubst tau A)) (cenv_id Theta) dvar (ceval (tm_ren xi (tm_dsubst tau c)) (cenv_id Theta) dvar)
    (ceval (tm_dsubst (dcomp tau D) Z) (cenv_ren xi (cenv_shift tau E)) dvar).
Proof.
  intros G Hxi HT Hc.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  pose proof (cper_r_eq _ _ _ _ _ _ GT (creg_eval Z _ _ Gx) (comp_eq_later Z xi tau E D G) (Hc tau xi Theta Hxi HT)) as P.
  refine (cper_r_sim _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (fun m => eval_dsubst_sim m Z _ _ _) _).
  exact (cper_r_eq _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (dcomp_id_l _))) P).
Qed.

(** Conversely, a tie from its reading in the environment of each later context. *)
Lemma gtie_of_stage Gamma A c (Z : tm) E D : cereg E ->
  (forall tau xi Theta, ren_ok xi (dctx tau Gamma) Theta -> wf_ctx [] Theta ->
    cper (ty_ren xi (ty_dsubst tau A)) (cenv_id Theta) dvar (ceval (tm_ren xi (tm_dsubst tau c)) (cenv_id Theta) dvar)
      (ceval (tm_dsubst (dcomp tau D) Z) (cenv_ren xi (cenv_shift tau E)) dvar)) ->
  gtie Gamma A c (ceval Z E D).
Proof.
  intros G K tau xi Theta Hxi HT.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  refine (cper_r_eq _ _ _ _ _ _ GT (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))) (comp_eq_sym _ _ (comp_eq_later _ _ _ _ _ G)) _).
  pose proof (cper_csim_r _ _ _ _ _ _ _ GT (creg_eval _ _ _ GT) (creg_eval _ _ _ Gx) (csim_refl _) (csim_dsubst_at (dcomp tau D) Z (cenv_ren xi (cenv_shift tau E)) dvar) (K tau xi Theta Hxi HT)) as P1.
  exact (cper_r_eq _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (dcomp_id_l _)) P1).
Qed.

(** An instance's term and its tube at a later stage and renaming. *)
Lemma tm_inst_later (x : dim) s s0 xi u :
  tm_dsubst (dscons x s) (tm_ren xi (tm_dsubst (dup s0) u)) = tm_ren xi (tm_dsubst (dscons x (dcomp s s0)) u).
Proof.
  rewrite tm_dsubst_ren, tm_dsubst_comp; f_equal; apply tm_dsubst_ext.
  intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_ext; intros i; reflexivity.
Qed.

Lemma comp_eq_tube_later U E D xi s s0 x : cereg E ->
  comp_eq (cren xi (ctube U E D (dcomp s s0) x)) (ctube U (cenv_ren xi (cenv_shift s0 E)) (dcomp s0 D) s x).
Proof.
  intros G; unfold ctube; refine (comp_eq_trans _ _ _ (comp_eq_ren_eval _ _ _ _) _).
  apply comp_eq_eval; [exact (ceenv_ren_shift xi s s0 E G) |].
  intros [| i]; [reflexivity | exact (dcomp_assoc _ _ _ i)].
Qed.

Lemma gl_eval_stage l A E0 D0 Gamma T u t s : cereg E0 ->
  gl l A E0 D0 Gamma T u (ceval t E0 D0) ->
  gl l A (cenv_shift s E0) (dcomp s D0) (dctx s Gamma) (ty_dsubst s T) (tm_dsubst s u) (ceval t (cenv_shift s E0) (dcomp s D0)).
Proof.
  intros Gr H.
  pose proof (cereg_shift s _ Gr) as Gs.
  exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_refl _) (creg_eval _ _ _ Gs) (comp_eq_shift_eval _ _ _ _ Gr)
    (gl_dsubst _ s _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) H)).
Qed.

Lemma gtie_eval_stage Gamma T u t E0 D0 s : cereg E0 ->
  gtie Gamma T u (ceval t E0 D0) ->
  gtie (dctx s Gamma) (ty_dsubst s T) (tm_dsubst s u) (ceval t (cenv_shift s E0) (dcomp s D0)).
Proof.
  intros Gr H.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (cereg_shift s _ Gr)) (comp_eq_shift_eval _ _ _ _ Gr) (gtie_dsubst s _ _ _ _ (creg_eval _ _ _ Gr) H)).
Qed.

Lemma gl_later l A E0 D0 Gamma T u t sigma xi Delta : cereg E0 -> ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta ->
  gl l A E0 D0 Gamma T u (ceval t E0 D0) ->
  gl l A (cenv_ren xi (cenv_shift sigma E0)) (dcomp sigma D0) Delta (ty_ren xi (ty_dsubst sigma T)) (tm_ren xi (tm_dsubst sigma u))
    (ceval t (cenv_ren xi (cenv_shift sigma E0)) (dcomp sigma D0)).
Proof.
  intros Gr Hxi HD H.
  pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
  pose proof (gl_ren _ xi _ _ _ _ _ _ _ _ (cereg_shift sigma _ Gr) Hxi HD (gl_dsubst _ sigma _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) H)) as H1.
  exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gx Gx (ceenv_refl _) (seq_refl _) (creg_eval _ _ _ Gx) (comp_eq_later _ _ _ _ _ Gr) H1).
Qed.

Lemma gtie_later_eval Gamma T u t E0 D0 sigma xi Delta : cereg E0 -> ren_ok xi (dctx sigma Gamma) Delta ->
  gtie Gamma T u (ceval t E0 D0) ->
  gtie Delta (ty_ren xi (ty_dsubst sigma T)) (tm_ren xi (tm_dsubst sigma u))
    (ceval t (cenv_ren xi (cenv_shift sigma E0)) (dcomp sigma D0)).
Proof.
  intros Gr Hxi H.
  pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ Gx) (comp_eq_later _ _ _ _ _ Gr) (gtie_later _ _ _ _ _ _ _ Hxi (creg_eval _ _ _ Gr) H)).
Qed.

Lemma gty_later l A E0 D0 Gamma T sigma xi Delta : cereg E0 -> ren_ok xi (dctx sigma Gamma) Delta -> wf_ctx [] Delta ->
  gty l A E0 D0 Gamma T ->
  gty l A (cenv_ren xi (cenv_shift sigma E0)) (dcomp sigma D0) Delta (ty_ren xi (ty_dsubst sigma T)).
Proof.
  intros Gr Hxi HD H.
  exact (gty_ren _ xi _ _ _ _ _ _ (cereg_shift sigma _ Gr) Hxi HD (gty_dsubst _ sigma _ _ _ _ _ Gr H)).
Qed.

Lemma ty_fun_later xi sigma T B :
  ty_ren xi (ty_dsubst sigma (TPi T (ty_ren S B))) = TPi (ty_ren xi (ty_dsubst sigma T)) (ty_ren S (ty_ren xi (ty_dsubst sigma B))).
Proof. cbn [ty_dsubst ty_ren]; rewrite ty_dsubst_ren, ty_ren_up_shift; reflexivity. Qed.

(** * Examples *)

(** The path type at the constant line of the booleans. *)
Example gpath_const_bool l a0 a1 E2 D E Delta B1 t0 t1 c0 c1 P Q : cereg E2 -> cereg E ->
  (forall s, cteq l TBool (cenv_shift s E) (dcomp s D) TBool (cenv_shift s E2) (dcomp s D)) ->
  gty l TBool E D Delta B1 ->
  gl l TBool E D Delta B1 t0 c0 -> gtie Delta B1 t0 (ceval a0 E2 D) -> cper TBool E2 D c0 (ceval a0 E2 D) ->
  gl l TBool E D Delta B1 t1 c1 -> gtie Delta B1 t1 (ceval a1 E2 D) -> cper TBool E2 D c1 (ceval a1 E2 D) ->
  wf_ty [] Delta (TPath (ty_dshift B1) t0 t1) ->
  gty_rel Delta (TPath (ty_dshift B1) t0 t1) (TPath (ty_dshift TBool) a0 a1) E2 D ->
  glu l (TPath (ty_dshift TBool) a0 a1) E2 D P Q -> P Delta (TPath (ty_dshift B1) t0 t1).
Proof. intros G2 G HC GB G0 Y0 P0 G1 Y1 P1 WF Rel Dg; exact (gpath_const l TBool a0 a1 E2 D TBool E Delta B1 t0 t1 c0 c1 G2 G HC GB G0 Y0 P0 G1 Y1 P1 P Q WF Rel Dg). Qed.
