(** The composition in the base of a Glue type that adjusts a base by the fibers' paths, in [wglue]
    (ComGlue.v), in C4's gluing family (Gluing.v): given the fiber and the [unglue] glued and tied where
    their cofibrations hold, the composition's premises at the base's constant line hold
    ([gwglue_prem]), and it is glued and tied to its value where the Kan predicate of gluing holds
    there ([gl_wglue_hcom]). Part (n4e5d1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingWglueAt.v (CartesianCircle), [glued_wglue_hcom].
    Departure: the premises are a record whose model part is NbeKanWhcom.v's [wglue_tube_prem], and
    the [unglue] is a hypothesis, since a line's parts are the clause's at the generic stage, so its
    reader has them where C3 reads them from the Glue type's shape.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingContrExtend.
From Loquat.CartesianUniverses Require Import GluingKanAt GluingKanTieValid Presupposition GluingTieUnglue.
Import ListNotations.

(** * A fiber's path, at the base *)

Lemma gl_fiber_path l T B F v E D Gamma Y X u c x : cereg E -> creg c -> cteq l B E D B E D ->
  cper (hfiber T B F v) E D c c -> gty l B E D Gamma Y ->
  gl l (hfiber T B F v) E D Gamma X u c -> gtie Gamma X u c ->
  gl l B E D Gamma Y (papp (snd u) x) (cpapp (csnd c) x).
Proof.
  intros Gr Rc HB Pc GY Hf Yf.
  pose proof (cereg_ccons _ _ (creg_fst _ Rc) Gr) as G1.
  destruct (gl_snd_id _ _ _ _ _ _ _ _ _ Gr Rc Hf Yf) as (T2 & H1).
  destruct (gl_papp_id _ _ _ _ _ _ _ _ _ _ x G1 (creg_snd _ Rc) H1) as (T4 & H3).
  pose proof (proj1 (proj2 (cper_hfiber_parts _ _ _ _ _ _ _ _ Gr Pc)) x) as Pp.
  assert (Hm : cteq l (ty_dshift (ty_ren S B)) (ccons (cfst c) E) (dscons x D) B E D).
  { apply (cteq_sym _ _ _ _ _ _ _ Gr G1); apply (cteq_const_line _ _ _ _ _ _ _ Gr G1).
    apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr G1)); exact HB. }
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G1 Gr Hm Pp H3) as H4; rewrite Nat.max_id in H4.
  exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr GY H4).
Qed.

Lemma gtie_fiber_path Gamma T B F v u c x : has_ty [] Gamma u (hfiber T B F v) -> creg c ->
  gtie Gamma (hfiber T B F v) u c -> gtie Gamma B (papp (snd u) x) (cpapp (csnd c) x).
Proof.
  intros Tu Rc Y.
  pose proof (has_ty_wf_ty _ _ _ _ Tu) as WF.
  destruct (wf_sigma_inv _ _ _ _ WF) as (_ & WP).
  pose proof (gtie_snd _ _ _ _ _ _ WP (T_fst _ _ _ _ _ Tu) (TE_refl _ _ _ WF) Rc Y) as Y1.
  rewrite hfiber_path_ty in Y1.
  pose proof (T_snd _ _ _ _ _ Tu) as Ts; rewrite hfiber_path_ty in Ts.
  pose proof (gtie_papp _ _ _ _ _ _ _ x (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Ts)) (creg_snd _ Rc) Y1) as Y2.
  rewrite ty_dsubst1_shift in Y2; exact Y2.
Qed.

(** * The premises *)

(** A composition's premises give what the model's weak glue reads of it. *)
Lemma wg_rel_of_prem l Bc ac cc Fc H G0 Bb rho delta Delta A' t b : cereg rho ->
  gcom_prem l (ty_dshift Bc) rho delta Delta A' d1 d0 (cor ac cc) t b (wglue_tube ac Fc H cc G0) Bb ->
  wg_rel Bc Bc ac ac cc cc Fc Fc H H G0 G0 Bb Bb rho rho delta.
Proof.
  intros GE P; split.
  - exact (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ GE P).
  - intros Hs; exact (gcom_rel_tube _ _ _ _ _ _ _ _ _ _ _ _ _ GE P Hs).
Qed.

Section Hcom.
Variables (l : nat) (ac cc : cof) (Tc : ty) (Fc : tm) (Bc : ty) (H Bb G0 : tm) (rho : cenv) (delta : stage) (Delta : list ty)
  (T B : ty) (f h b g : tm).

Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation a1 := (csubst delta ac).
Local Notation c1 := (csubst delta cc).
Local Notation Fib := (hfiber T B (equiv_fun f) b).
Local Notation Fibc := (hfiber Tc Bc (equiv_fun Fc) Bb).

Hypotheses (G : cereg rho) (WG : wf_ty [] Delta (TGlue a1 T f B))
  (Hh : has_ty [a1] Delta h Fib)
  (Hg : has_ty [c1] Delta g (TGlue a1 T f B))
  (Ev : tm_eq [c1] Delta (unglue a1 f g) b B)
  (Eh : tm_eq [c1; a1] Delta h (glue_to_fiber a1 f g) Fib)
  (GB : gty l Bc rho delta Delta B) (RB : gty_rel Delta B Bc rho delta)
  (Gh : forall s, Semantics.sat (Ds s) ac ->
     gl l Fibc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Fib) (tm_dsubst s h) (ceval H (Es s) (Ds s)))
  (Yh : forall s, Semantics.sat (Ds s) ac ->
     gtie (dctx s Delta) (ty_dsubst s Fib) (tm_dsubst s h) (ceval H (Es s) (Ds s)))
  (Gb : gl l Bc rho delta Delta B b (ceval Bb rho delta)) (Yb : gtie Delta B b (ceval Bb rho delta))
  (Pb : cper Bc rho delta (ceval Bb rho delta) (ceval Bb rho delta))
  (Gu : forall s, Semantics.sat (Ds s) cc ->
     gl l Bc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s B) (tm_dsubst s (unglue a1 f g)) (ceval (unglue ac Fc G0) (Es s) (Ds s)))
  (Yu : forall s, Semantics.sat (Ds s) cc ->
     gtie (dctx s Delta) (ty_dsubst s B) (tm_dsubst s (unglue a1 f g)) (ceval (unglue ac Fc G0) (Es s) (Ds s)))
  (W : wt_hyps l Bc Bc Tc ac ac cc Fc Fc H H G0 G0 Bb rho rho delta).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let Hk := kan_ok_wglue _ _ _ _ _ _ _ _ _ _ WG Hh (gl_typed _ _ _ _ _ _ _ _ Gb) Hg Ev Eh.
Let HB s : cteq l Bc (Es s) (Ds s) Bc (Es s) (Ds s) := proj1 W s.

Let cof_line s x e : csubst (dscons x s) (cshift (csubst delta e)) = csubst (Ds s) e.
Proof.
  transitivity (csubst s (csubst delta e)); [| apply csubst_comp].
  unfold cshift; rewrite csubst_comp; apply csubst_ext; intros i; exact (dshift_seq x s i).
Qed.

Local Notation ti := (wglue_tube a1 f h c1 g).
Local Notation tc := (wglue_tube ac Fc H cc G0).

Let tube_inst s x : tm_dsubst (dscons x s) ti =
  tsplit (csubst (dscons x s) (cshift a1)) (papp (tm_dsubst s (snd h)) x) (csubst (dscons x s) (cshift c1)) (tm_dsubst s (unglue a1 f g)).
Proof. unfold wglue_tube; cbn [tm_dsubst dsubst dscons]; rewrite !tm_dsubst_dscons_dshift; reflexivity. Qed.

Let tube_ty s x : Semantics.sat (Ds s) (cor ac cc) -> has_ty [] (dctx s Delta) (tm_dsubst (dscons x s) ti) (ty_dsubst s B).
Proof.
  intros Hs; destruct Hk as (_ & Ht & _).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ht (dscons x s)) as H1; cbn [map cshift_ctx] in H1.
  rewrite dctx_dscons_dshift, ty_dsubst_dscons_dshift in H1.
  refine (has_ty_cof_cut _ _ _ _ _ _ H1).
  change (cor a1 c1) with (csubst delta (cor ac cc)); rewrite cof_line; exact (sat_entails_nil _ _ Hs).
Qed.

Let finish s x u v :
  tm_eq [] (dctx s Delta) u (tm_dsubst (dscons x s) ti) (ty_dsubst s B) ->
  gl l Bc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s B) u v -> gtie (dctx s Delta) (ty_dsubst s B) u v -> creg v ->
  cper Bc (Es s) (Ds s) v (ctube tc rho delta s x) ->
  gl_one l (ty_dshift Bc) (Es s) (dscons x (Ds s)) (dctx s Delta) (ty_dsubst s B) (tm_dsubst (dscons x s) ti) (ctube tc rho delta s x) /\
  gtie (dctx s Delta) (ty_dsubst s B) (tm_dsubst (dscons x s) ti) (ctube tc rho delta s x).
Proof.
  intros Eq Gv Yv Rv Pv.
  pose proof (GS s) as GE.
  pose proof (TE_refl _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ (tm_eq_ty_refl _ _ _ _ Eq)))) as Q.
  split.
  - pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ GE GE (cteq_const_line _ _ _ _ _ _ x GE GE (HB s))
      (proj2 (cper_dshift _ _ _ _ _ _ GE) Pv) (gl_one_of_gl _ _ _ _ _ _ _ _ GE Rv Gv)) as M.
    exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ GE M Q Eq).
  - pose proof (gty_rel_dsubst s _ _ _ _ _ G RB) as Rl.
    exact (gtie_conv _ _ _ _ _ _ Q Eq (gtie_along _ _ _ _ _ _ _ _ GE Rl Pv Yv)).
Qed.

Let tube s x : Semantics.sat (Ds s) (cor ac cc) ->
  gl_one l (ty_dshift Bc) (Es s) (dscons x (Ds s)) (dctx s Delta) (ty_dsubst s B) (tm_dsubst (dscons x s) ti) (ctube tc rho delta s x) /\
  gtie (dctx s Delta) (ty_dsubst s B) (tm_dsubst (dscons x s) ti) (ctube tc rho delta s x).
Proof.
  intros Hs.
  pose proof (GS s) as GE.
  pose proof (tube_ty s x Hs) as T1.
  pose proof (wt_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G W) as (_ & _ & Hh0 & Hu0 & Hpu & _).
  pose proof (fun s' y Ha => proj1 (proj2 (cper_hfiber_parts _ _ _ _ _ _ _ _ (cereg_shift s' _ GE) (Hh0 s' Ha))) y) as Hp.
  rewrite tube_inst in T1.
  destruct Hs as [Ha | Hc].
  - (* the fiber's path *)
    assert (Ea : entails [] (csubst (dscons x s) (cshift a1))) by (rewrite cof_line; exact (sat_entails_nil _ _ Ha)).
    pose proof (E_split_l _ _ _ _ _ _ _ T1 Ea) as Eq.
    pose proof (cper_eval_dvar _ _ _ _ _ _ GE GE (Hh0 dvar (sat_later dvar _ _ Ha))) as P0.
    pose proof (Gh s Ha) as G1; pose proof (Yh s Ha) as Y1.
    rewrite ty_dsubst_hfiber in G1, Y1.
    assert (Rc : creg (ceval H (Es s) (Ds s))) by exact (creg_eval _ _ _ GE).
    pose proof (gl_fiber_path _ _ _ _ _ _ _ _ _ _ _ _ x GE Rc (HB s) P0 (gty_dsubst _ s _ _ _ _ _ G GB) G1 Y1) as Gp.
    pose proof (gtie_fiber_path _ _ _ _ _ _ _ x (gl_typed _ _ _ _ _ _ _ _ G1) Rc Y1) as Yp.
    pose proof (proj1 (proj2 (cper_hfiber_parts _ _ _ _ _ _ _ _ GE P0)) x) as Pp.
    pose proof (wglue_tube_path_l Bc ac cc Fc H H G0 _ _ _ GE Hp x Ha) as L.
    apply (proj1 (cper_dshift _ _ _ _ _ _ GE)) in L.
    refine (finish s x _ _ _ Gp Yp (creg_papp _ _ (creg_snd _ Rc)) _).
    + rewrite tube_inst; exact (E_sym _ _ _ _ _ Eq).
    + exact (cper_trans _ _ _ _ _ _ GE (cper_r_wpath0 _ _ _ _ _ _ _ _ GE GE Pp) (cper_sym _ _ _ _ _ GE L)).
  - (* the [unglue] *)
    assert (Ec : entails [] (csubst (dscons x s) (cshift c1))) by (rewrite cof_line; exact (sat_entails_nil _ _ Hc)).
    pose proof (E_split_r _ _ _ _ _ _ _ T1 Ec) as Eq.
    pose proof (cper_eval_dvar _ _ _ _ _ _ GE GE (Hu0 dvar (sat_later dvar _ _ Hc))) as P0.
    assert (Rc : creg (ceval (unglue ac Fc G0) (Es s) (Ds s))) by exact (creg_eval _ _ _ GE).
    pose proof (wglue_tube_ung_l Bc ac ac cc Fc Fc H G0 G0 _ _ _ GE Hu0 Hpu x Hc) as L.
    apply (proj1 (cper_dshift _ _ _ _ _ _ GE)) in L.
    pose proof (proj2 (cper_r_dsubst _ _ _ _ _ dshift _ _ _ GE GE Rc (fun i => dshift_seq x _ i)) P0) as Pu.
    refine (finish s x _ _ _ (Gu s Hc) (Yu s Hc) Rc _).
    + rewrite tube_inst; exact (E_sym _ _ _ _ _ Eq).
    + exact (cper_trans _ _ _ _ _ _ GE Pu (cper_sym _ _ _ _ _ GE L)).
Qed.

Let tube_prem := wglue_tube_prem l Bc Bc Tc ac ac cc cc Fc Fc H H G0 G0 Bb rho rho delta G G W.

(** The premises of the composition at the constant line of the base. *)
Theorem gwglue_prem : gcom_prem l (ty_dshift Bc) rho delta Delta (ty_dshift B) d1 d0 (cor ac cc) ti b tc Bb.
Proof.
  refine (gcom_prem_of l (ty_dshift Bc) rho delta Delta (ty_dshift B) d1 d0 (cor ac cc) ti b tc Bb (gty_rel_dshift _ _ _ _ _ G RB) _ Hk _ _ _ _ _).
  - intros s y; rewrite ty_dsubst_dscons_dshift.
    exact (gty_one_model _ _ _ _ _ _ _ _ _ (GS s) (GS s) (cteq_const_line _ _ _ _ _ _ _ (GS s) (GS s) (HB s))
      (gty_at _ _ _ _ _ _ (GS s) (gty_dsubst _ s _ _ _ _ _ G GB))).
  - intros s y Hs; rewrite ty_dsubst_dscons_dshift; exact (proj1 (tube s y Hs)).
  - intros s y Hs; rewrite ty_dsubst_dscons_dshift; exact (proj2 (tube s y Hs)).
  - exact (const_at_end _ _ _ _ _ _ _ _ G G HB d1 b _ Bb Gb Pb).
  - cbn [dsubst]; rewrite ty_dsubst1_shift; exact Yb.
  - refine (conj eq_refl (conj eq_refl (conj (fun _ => iff_refl _) (conj _ (conj _ tube_prem))))).
    + intros s x; exact (cteq_dshift _ _ _ _ _ _ _ (GS s) (GS s) (HB s)).
    + exact (proj2 (cper_dshift _ _ _ _ _ _ G) Pb).
Qed.

(** Where the Kan predicate of gluing holds at the constant line of the base, the composition that
    adjusts the base by the fibers' paths is glued and tied to its value. *)
Theorem gl_wglue_hcom : gkan l (ty_dshift Bc) rho delta ->
  gl_one l Bc rho delta Delta B (hcom B d1 d0 (cor a1 c1) ti b) (ceval (hcom Bc d1 d0 (cor ac cc) tc Bb) rho delta) /\
  gtie Delta B (hcom B d1 d0 (cor a1 c1) ti b) (ceval (hcom Bc d1 d0 (cor ac cc) tc Bb) rho delta).
Proof.
  intros KG.
  exact (gl_const_end _ _ _ _ _ _ _ _ _ _ _ _ _ G HB KG gwglue_prem).
Qed.

(** What the model's weak glue reads of the composition, at the stage itself and at each later one. *)
Theorem gwg_rel : wg_rel Bc Bc ac ac cc cc Fc Fc H H G0 G0 Bb Bb rho rho delta.
Proof. exact (wg_rel_of_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ G gwglue_prem). Qed.

Theorem gwg_rel_later s : wg_rel Bc Bc ac ac cc cc Fc Fc H H G0 G0 Bb Bb (Es s) (Es s) (Ds s).
Proof.
  exact (wg_rel_of_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (gcom_prem_later _ _ _ _ s _ _ _ _ _ _ _ _ _ G gwglue_prem)).
Qed.

End Hcom.

(** * Examples *)

(** At the booleans, a tie of a fiber's element ties its path at any dimension. *)
Example gtie_fiber_path_bool Gamma F v u c x : has_ty [] Gamma u (hfiber TBool TBool F v) -> creg c ->
  gtie Gamma (hfiber TBool TBool F v) u c -> gtie Gamma TBool (papp (snd u) x) (cpapp (csnd c) x).
Proof. apply gtie_fiber_path. Qed.
