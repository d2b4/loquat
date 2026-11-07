(** A line of codes in C4's gluing family (Gluing.v), for the composition in a universe: [gcode_line l
    j U E D Δ u] says that the instance's line [u] is glued and tied to the closure's line [U] at the
    universe [TU j] at every later stage and point, as a tube is where its cofibration holds. Such a
    line's decodings are glued ([gty_one_el], [gcl_el]), it moves along later stages and renamings
    ([gcode_line_later]), its decodings are a valid line, from its codes at every later renaming
    ([gcl_valid]), and a coercion along it is glued given the Kan predicate at the level below at
    valid lines ([gcoe_line]). Part (n4e6c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following GluingUniv.v's [gsem_el_at], at one closure instead of a rule's
    instance, and C4's NbeKanIsEquivFun.v, the same line in the completeness model. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanFill.
From Loquat.CartesianUniverses Require Import GluingUniv GluingPathConst GluingEquivTy GluingKanSigma NbeSemComplete NbeRbEl NbeSimClo.
Import ListNotations.

(** * A decoding at a closure *)

Lemma gty_rel_el j X E D Gamma u : cereg E -> gtie Gamma (TU j) u (ceval X E D) ->
  gty_rel Gamma (TEl u) (TEl X) E D.
Proof.
  intros G H tau xi Theta Hxi HT; exists j.
  pose proof (H tau xi Theta Hxi HT) as P; cbn [ty_ren ty_dsubst] in P |- *.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  apply teq_decode_urel; [exact GT | exact Gx |].
  apply (proj1 (cper_univ_iff _ (cenv_id Theta) dvar _ _)).
  exact (cper_r_eq _ _ _ _ _ _ GT (creg_eval _ _ _ Gx) (comp_eq_later _ _ _ _ _ G) P).
Qed.

Lemma gty_one_el l j X E D Gamma u : cereg E -> wf_ctx [] Gamma ->
  gl_one l (TU j) E D Gamma (TU j) u (ceval X E D) -> gtie Gamma (TU j) u (ceval X E D) ->
  cper (TU j) E D (ceval X E D) (ceval X E D) -> gty_one j (TEl X) E D Gamma (TEl u).
Proof.
  intros G HG (P & Q & Dg & He) Y Pc.
  pose proof (glu_univ_inv _ _ _ _ _ _ _ Dg) as (_ & SE).
  assert (Hj : j < l) by (inversion Dg; subst; assumption).
  destruct (proj1 (SE _ _ _ _) He) as (Hb & _ & Hk & Hn).
  destruct (cread_cper_univ _ _ _ _ _ Pc) as [(A1 & d1 & Hd) | (e & Hne)].
  - destruct (proj1 (gels_lt _ _ Hj _ _ _ _ _) (Hk _ _ Hd)) as (P1 & E1 & D1 & Hp).
    exists P1, E1; split; [eapply glu_el; [exact Hd | exact D1] | exact Hp].
  - pose proof (crbty_ne_of _ _ _ _ G Hne) as Rd.
    do 2 eexists; split; [eapply glu_ne; [exact Hne | apply gty_same_refl | apply gtm_same_refl] |].
    exists (TEl (unlift e)); split; [exact Rd | split; [exact (Hn _ Hne) |]].
    exact (gty_rel_nbety _ _ _ _ _ _ G HG (gty_rel_el _ _ _ _ _ _ G Y) Rd).
Qed.

(** * A line of codes *)

(** A line of codes [u] in [Delta], glued and tied to the closure's [U] at every later stage and
    point. *)
Record gcode_line (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) : Prop := {
  gcl_ctx : wf_ctx [] Delta;
  gcl_gl : forall s x, gl_one l (TU j) (cenv_shift s E) (dscons x (dcomp s D)) (dctx s Delta) (TU j)
    (tm_dsubst (dscons x s) u) (ctube U E D s x);
  gcl_tie : forall s x, gtie (dctx s Delta) (TU j) (tm_dsubst (dscons x s) u) (ctube U E D s x)
}.

Lemma gtie_self_univ j Gamma u c rho delta : wf_ctx [] Gamma -> creg c -> gtie Gamma (TU j) u c ->
  cper (TU j) rho delta c c.
Proof.
  intros HG Rc H.
  pose proof (gtie_id _ _ _ _ HG Rc H) as P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GE.
  apply (cper_univ_move _ (cenv_id Gamma) dvar).
  exact (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE P) P).
Qed.

(** A term glued at a universe stays glued at any closure of it. *)
Lemma gl_one_univ_any l j E D E' D' Gamma T u c c' : cereg E -> cereg E' -> cper (TU j) E' D' c c' ->
  gl_one l (TU j) E D Gamma T u c -> gl_one l (TU j) E' D' Gamma T u c'.
Proof.
  intros G G' Pc Hg; pose proof Hg as (P & Q & Dg & _).
  assert (Hj : j < l) by (inversion Dg; subst; assumption).
  refine (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ G G' _ Pc Hg).
  eexists; refine (teq_univ _ _ _ _ _ _ _ _ Hj (fun _ _ => iff_refl _)).
Qed.

Section Line.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u).

Let GS s : cereg (cenv_shift s E) := cereg_shift s _ G.

Lemma gcl_wf s : wf_ctx [] (dctx s Delta).
Proof. exact (proj1 judg_dsubst _ _ (gcl_ctx _ _ _ _ _ _ _ H) s). Qed.

Lemma gcl_per s x rho delta : cper (TU j) rho delta (ctube U E D s x) (ctube U E D s x).
Proof. exact (gtie_self_univ _ _ _ _ _ _ (gcl_wf s) (creg_eval _ _ _ (GS s)) (gcl_tie _ _ _ _ _ _ _ H s x)). Qed.

Lemma gcl_cteq s x : cteq j (TEl U) (cenv_shift s E) (dscons x (dcomp s D)) (TEl U) (cenv_shift s E) (dscons x (dcomp s D)).
Proof. apply teq_decode_urel; [exact (GS s) | exact (GS s) |]; exact (proj1 (cper_univ_iff _ _ _ _ _) (gcl_per s x E D)). Qed.

(** The line's codes at each later renaming and stage. *)
Lemma gcl_per_ren xi s sigma x rho delta :
  cper (TU j) rho delta (ctube U (cenv_ren xi (cenv_shift s E)) (dcomp s D) sigma x)
    (ctube U (cenv_ren xi (cenv_shift s E)) (dcomp s D) sigma x).
Proof.
  assert (Gx : cereg (cenv_shift sigma (cenv_ren xi (cenv_shift s E)))) by reg.
  pose proof (comp_eq_tube_later U E D xi sigma s x G) as Q.
  apply (cper_univ_move _ E D).
  refine (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ Gx) Q _).
  exact (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ Gx) Q (cper_univ_ren j E D E D _ _ xi G G (gcl_per (dcomp sigma s) x E D))).
Qed.

(** The line of decodings is valid. *)
Lemma gcl_valid : kvalid j (TEl U) (cenv_shift dshift E) (dup D).
Proof.
  apply (kvalid_of_lines _ _ _ _ G); intros xi s sigma x.
  assert (Gx : cereg (cenv_shift sigma (cenv_ren xi (cenv_shift s E)))) by reg.
  apply teq_decode_urel; [exact Gx | exact Gx |].
  exact (proj1 (cper_univ_iff _ _ _ _ _) (gcl_per_ren xi s sigma x E D)).
Qed.

Lemma gcl_el s x : gty_one j (TEl U) (cenv_shift s E) (dscons x (dcomp s D)) (dctx s Delta) (TEl (tm_dsubst (dscons x s) u)).
Proof. exact (gty_one_el _ _ _ _ _ _ _ (GS s) (gcl_wf s) (gcl_gl _ _ _ _ _ _ _ H s x) (gcl_tie _ _ _ _ _ _ _ H s x) (gcl_per s x _ _)). Qed.

Lemma gcl_typed s x : has_ty [] (dctx s Delta) (tm_dsubst (dscons x s) u) (TU j).
Proof. destruct (gcl_gl _ _ _ _ _ _ _ H s x) as (P & Q & Dg & He); exact (glu_tm_typed _ _ _ _ _ _ _ Dg _ _ _ _ He). Qed.

Lemma gcl_wf_line : wf_ty [] (dshift_ctx Delta) (TEl u).
Proof.
  pose proof (gcl_typed dshift (dvar 0)) as T; rewrite tm_dsubst_dscons_shift, dctx_dshift in T.
  exact (W_El _ _ _ _ T).
Qed.

Lemma gcl_rel : gty_rel (dshift_ctx Delta) (TEl u) (TEl U) (cenv_shift dshift E) (dup D).
Proof.
  pose proof (gcl_tie _ _ _ _ _ _ _ H dshift (dvar 0)) as T; rewrite tm_dsubst_dscons_shift, dctx_dshift in T.
  exact (gty_rel_el _ _ _ _ _ _ (GS dshift) T).
Qed.

End Line.

(** * The line at a later stage and renaming *)

Theorem gcode_line_later l j U E D Delta u xi s0 Theta : cereg E -> gcode_line l j U E D Delta u ->
  ren_ok xi (dctx s0 Delta) Theta -> wf_ctx [] Theta ->
  gcode_line l j U (cenv_ren xi (cenv_shift s0 E)) (dcomp s0 D) Theta (tm_ren xi (tm_dsubst (dup s0) u)).
Proof.
  intros G H Hxi HT.
  pose proof (cereg_ren xi _ (cereg_shift s0 _ G)) as Gx.
  assert (Hs : forall s, ren_ok xi (dctx (dcomp s s0) Delta) (dctx s Theta)).
  { intros s; pose proof (ren_ok_dsubst s _ _ _ Hxi) as Hk; rewrite dctx_comp in Hk; exact Hk. }
  assert (Yt : forall s x, gtie (dctx s Theta) (TU j) (tm_dsubst (dscons x s) (tm_ren xi (tm_dsubst (dup s0) u)))
      (ctube U (cenv_ren xi (cenv_shift s0 E)) (dcomp s0 D) s x)).
  { intros s x; rewrite tm_inst_later.
    refine (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (cereg_shift s _ Gx)) (comp_eq_tube_later _ _ _ _ _ _ _ G) _).
    exact (gtie_ren xi _ _ _ _ _ (creg_eval _ _ _ (cereg_shift _ _ G)) (Hs s) (gcl_tie _ _ _ _ _ _ _ H (dcomp s s0) x)). }
  constructor; [exact HT | | exact Yt].
  intros s x; rewrite tm_inst_later.
  pose proof (gl_one_ren _ xi _ _ _ _ _ _ _ _ (cereg_shift (dcomp s s0) _ G) (Hs s) (proj1 judg_dsubst _ _ HT s) (gcl_gl _ _ _ _ _ _ _ H (dcomp s s0) x)) as Hg.
  pose proof (Yt s x) as Yx; rewrite tm_inst_later in Yx.
  pose proof (gtie_self_univ _ _ _ _ (cenv_shift s (cenv_ren xi (cenv_shift s0 E))) (dscons x (dcomp s (dcomp s0 D)))
    (proj1 judg_dsubst _ _ HT s) (creg_eval _ _ _ (cereg_shift s _ Gx)) Yx) as Px.
  refine (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ (cereg_ren xi _ (cereg_shift _ _ G)) (cereg_shift s _ Gx) _ Hg).
  refine (cper_l_eq _ _ _ _ _ _ (cereg_shift s _ Gx) (creg_ren _ _ (creg_eval _ _ _ (cereg_shift _ _ G))) (comp_eq_sym _ _ (comp_eq_tube_later _ _ _ _ _ _ _ G)) Px).
Qed.

(** The line under a further variable that it does not read. *)
Theorem gcode_line_wk l j U E D Delta u x : cereg E -> creg x -> gcode_line l j U E D Delta u ->
  gcode_line l j (tm_ren S U) (ccons x E) D Delta u.
Proof.
  intros G Rx H.
  pose proof (cereg_ccons _ _ Rx G) as Gc.
  constructor; [exact (gcl_ctx _ _ _ _ _ _ _ H) | |].
  - intros s y.
    refine (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ G) (cereg_shift s _ Gc) _ (gcl_gl _ _ _ _ _ _ _ H s y)).
    exact (cper_r_sim _ _ _ _ _ _ (cereg_shift s _ Gc) (creg_eval _ _ _ (cereg_shift s _ Gc)) (csim_ren_eval U S _ _) (gcl_per _ _ _ _ _ _ _ G H s y _ _)).
  - intros s y.
    exact (gtie_csim _ _ _ _ _ (creg_eval _ _ _ (cereg_shift s _ Gc)) (csim_ren_eval U S _ _) (gcl_tie _ _ _ _ _ _ _ H s y)).
Qed.

(** A coercion along the line of decodings, given its base at the source. *)
Theorem gcoe_line l j U E D Delta u q p b B : cereg E -> gcode_line l j U E D Delta u ->
  (forall X rho delta, cereg rho -> gkanv j X rho delta) ->
  gl j (TEl U) E (dscons (dsubst D q) D) Delta (TEl (tm_dsubst1 (dsubst D q) u)) b (ceval B E D) ->
  gtie Delta (TEl (tm_dsubst1 (dsubst D q) u)) b (ceval B E D) ->
  cper (TEl U) E (dscons (dsubst D q) D) (ceval B E D) (ceval B E D) ->
  gl_one j (TEl U) E (dscons (dsubst D p) D) Delta (TEl (tm_dsubst1 (dsubst D p) u))
    (coe (TEl u) (dsubst D q) (dsubst D p) b) (ceval (coe (TEl U) q p B) E D).
Proof.
  intros G H GK Hb Hy Pb.
  exact (GK _ _ _ G (gcl_valid _ _ _ _ _ _ _ G H) _ _ _ _ _ _ _ _ _ (gcom_prem_coe j (TEl U) E D Delta (TEl u) q p b B (gcl_rel _ _ _ _ _ _ _ G H)
    (gcl_el _ _ _ _ _ _ _ G H) (gcl_cteq _ _ _ _ _ _ _ G H) (gcl_wf_line _ _ _ _ _ _ _ H)
    (gl_typed _ _ _ _ _ _ _ _ Hb) Hb Hy Pb)).
Qed.
Section Point.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u).

Let HD : wf_ctx [] Delta := gcl_ctx _ _ _ _ _ _ _ H.

(** The relation to the point of the line, at [U]'s evaluation. *)
Let Qd q : seq (dscons (dsubst D q) (dcomp dvar D)) (dcomp D (dscons q dvar)).
Proof. intros [| n]; [reflexivity | exact (dcomp_id_l D n)]. Qed.

Lemma gcl_point_tie q : gtie Delta (TU j) (tm_dsubst1 (dsubst D q) u) (ceval (tm_dsubst1 q U) E D).
Proof.
  pose proof (gcl_tie _ _ _ _ _ _ _ H dvar (dsubst D q)) as Y; rewrite dctx_id in Y.
  refine (gtie_csim _ _ _ _ _ (creg_eval _ _ _ G) (fun m => eval_dsubst_sim m U _ _ _) _).
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ G) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) (Qd q)) Y).
Qed.

Lemma gcl_point_per q rho delta : cper (TU j) rho delta (ceval (tm_dsubst1 q U) E D) (ceval (tm_dsubst1 q U) E D).
Proof. exact (gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) (gcl_point_tie q)). Qed.

Lemma gcl_point_gl q : gl_one l (TU j) E D Delta (TU j) (tm_dsubst1 (dsubst D q) u) (ceval (tm_dsubst1 q U) E D).
Proof.
  pose proof (gcl_gl _ _ _ _ _ _ _ H dvar (dsubst D q)) as Y; rewrite dctx_id in Y.
  pose proof (cereg_shift dvar _ G) as G1.
  refine (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ G1 G _ Y).
  refine (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ G) (fun m => eval_dsubst_sim m U _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) (Qd q)) _).
  exact (gcl_per _ _ _ _ _ _ _ G H dvar (dsubst D q) _ _).
Qed.

Lemma gcl_point_el q : gty_one j (TEl (tm_dsubst1 q U)) E D Delta (TEl (tm_dsubst1 (dsubst D q) u)).
Proof. exact (gty_one_el _ _ _ _ _ _ _ G HD (gcl_point_gl q) (gcl_point_tie q) (gcl_point_per q _ _)). Qed.

End Point.

(** A point of the line, against the line under a further variable. *)
Lemma gcl_point_wk l j U E D Delta u r x : cereg E -> gcode_line l j U E D Delta u -> creg x ->
  cteq j (TEl (tm_dsubst1 r U)) E D (TEl (tm_ren S U)) (ccons x E) (dscons (dsubst D r) D).
Proof.
  intros G H Rx; pose proof (cereg_ccons _ _ Rx G) as Gc.
  pose proof (cereg_shift dvar _ G) as G1.
  apply teq_decode_urel; [exact G | exact Gc |]; apply (proj1 (cper_univ_iff _ (cenv_shift dvar E) (dscons (dsubst D r) (dcomp dvar D)) _ _)).
  refine (cper_r_sim _ _ _ _ _ _ G1 (creg_eval _ _ _ Gc) (csim_ren_eval U S _ _) _).
  refine (cper_l_sim _ _ _ _ _ _ G1 (creg_eval _ _ _ G) (fun m => eval_dsubst_sim m U _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) _) _).
  2: refine (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) _) (gcl_per _ _ _ _ _ _ _ G H dvar (dsubst D r) _ _)).
  - intros [| n]; [reflexivity | exact (dcomp_id_l D n)].
  - intros [| n]; [reflexivity | exact (dcomp_id_l D n)].
Qed.

Lemma tm_point_later xi s u r :
  tm_ren xi (tm_dsubst s (tm_dsubst1 r u)) = tm_dsubst1 (dsubst s r) (tm_ren xi (tm_dsubst (dup s) u)).
Proof. rewrite tm_dsubst_dsubst1; unfold tm_dsubst1; rewrite tm_dsubst_ren; reflexivity. Qed.

(** * Examples *)

(** The decoding of a line of codes at its generic point. *)
Example gcl_el_generic l j U E D Delta u : cereg E -> gcode_line l j U E D Delta u ->
  gty_one j (TEl U) (cenv_shift dshift E) (dscons (dvar 0) (dcomp dshift D)) (dctx dshift Delta)
    (TEl (tm_dsubst (dscons (dvar 0) dshift) u)).
Proof. intros G H; exact (gcl_el _ _ _ _ _ _ _ G H dshift (dvar 0)). Qed.
