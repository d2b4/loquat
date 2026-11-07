(** The [unglue]s of a composition at a Glue line off its cofibration in C4's gluing family
    (Gluing.v): a term glued at the line at one of its stages has its [unglue], at the generic
    instance's parts, glued at the base ([gu_unglue]), which gives the premises of the
    composition in the base of the [unglue]s of the tube and the base ([gglue_unglue_prem]), which
    [icom_glue] composes first. The rest of (n4e5b) of C4's Norm (docs/plans/c4-norm.md), with
    GluingKanGlueLine.v.

    Source: Written here, following C3's GluingComAtUnglue.v (CartesianCircle), whose
    [glued_com_unglue_at] reads the line from the type's shape. Departure: a line's instance is
    glued to its closure, so its parts are the clause's at the generic stage, and every other
    stage goes through the closure.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingKanGlueLine.
From Loquat.CartesianUniverses Require Import GluingKanTieValid GluingTieGlue GluingUnglue NbeGlueEval NbeKanIcomX Presupposition.
Import ListNotations.

(** A composition's premises give what the incoherent composition reads of it. *)
Lemma ic_brel_of_prem l B0 rho delta Delta A' r r' a t b c0 f0 T B : cereg rho ->
  gcom_prem l B0 rho delta Delta A' r r' a t b (unglue c0 f0 T) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B) ->
  ic_brel B0 B0 c0 c0 a a f0 f0 T T B B r r r' r' rho rho delta.
Proof.
  intros G P; refine (conj (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ G P) (conj _ _)).
  - intros Hs; exact (gcom_rel_tube _ _ _ _ _ _ _ _ _ _ _ _ _ G P Hs).
  - intros Er; exact (gcom_rel_base _ _ _ _ _ _ _ _ _ _ _ _ _ G P Er).
Qed.

Section Unglue.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (H : gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dup delta).
Local Notation Gg := (dshift_ctx Delta).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).

Let GE : cereg Eg := cereg_shift dshift _ G.

Variables (a' : cof) (T' : ty) (f' : tm) (B' : ty) (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype)
  (ET : stage -> gterm) (PF : stage -> gtype) (EF : stage -> gterm).
Hypotheses (DB : forall s, glu l B0 (cenv_shift s Eg) (dcomp s Dg) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (dcomp s Dg) c0) = true -> glu l T0 (cenv_shift s Eg) (dcomp s Dg) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (dcomp s Dg) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s Eg) (dcomp s Dg) (PF s) (EF s))
  (QL : ty_eq [] Gg A' (TGlue a' T' f' B'))
  (Pa : gglue_parts c0 T0 f0 B0 Eg Dg PB PT EF Gg a' T' f' B').

Let Hh0 := gu_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H.

(** * [unglue] at each stage of the line *)

(** A term glued at the Glue line at one of its stages has its [unglue], at the instance's
    parts, glued at the base, to the computation the model reads. *)
Theorem gu_unglue s x u c :
  gl l (TGlue c0 T0 f0 B0) (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  cper (TGlue c0 T0 f0 B0) (Es s) (Dp s x) c c ->
  gl l B0 (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) B')
    (unglue (csubst (dscons x s) a') (tm_dsubst (dscons x s) f') u) (cunglue c0 (Es s) (Dp s x) (ceval f0 (Es s) (Dp s x)) c) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) B')
    (unglue (csubst (dscons x s) a') (tm_dsubst (dscons x s) f') u) (cunglue c0 (Es s) (Dp s x) (ceval f0 (Es s) (Dp s x)) c).
Proof.
  intros Hu Hy Hc.
  pose proof (gu_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoff H) as Hgen.
  set (tau := dscons x s) in *.
  pose proof (cereg_shift tau _ GE) as GX; pose proof (cereg_shift s _ G) as Gs.
  assert (Ec : dctx tau Gg = dctx s Delta) by apply dctx_dscons_dshift.
  pose proof (gu_env rho G s x) as Er; pose proof (gu_seq delta s x) as Sd; fold tau in Er, Sd.
  pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
  assert (Hgl : gl l (TGlue c0 T0 f0 B0) (cenv_shift tau Eg) (dcomp tau Dg) (dctx tau Gg) (ty_dsubst tau A') u c).
  { rewrite Ec; exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gs GX (ceenv_sym _ _ Er) (seq_sym _ _ Sd) Rc (comp_eq_refl _) Hu). }
  assert (Hcp : cper (TGlue c0 T0 f0 B0) (cenv_shift tau Eg) (dcomp tau Dg) c c)
    by exact (cper_eenv _ _ _ _ _ _ _ Gs GX (ceenv_sym _ _ Er) (seq_sym _ _ Sd) Hc).
  assert (Mv : forall (A : ty) (P : stage -> gtype) (E : stage -> gterm) s',
    glu l A (cenv_shift (dcomp s' tau) Eg) (dcomp (dcomp s' tau) Dg) (P (dcomp s' tau)) (E (dcomp s' tau)) ->
    glu l A (cenv_shift s' (cenv_shift tau Eg)) (dcomp s' (dcomp tau Dg)) (P (dcomp s' tau)) (E (dcomp s' tau))).
  { intros A P E s' D; exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) (cereg_shift _ _ GX)
      (ceenv_sym _ _ (ceenv_shift_comp s' tau Eg GE)) (dcomp_assoc s' tau Dg) D). }
  assert (DB1 : forall s', glu l B0 (cenv_shift s' (cenv_shift tau Eg)) (dcomp s' (dcomp tau Dg)) (PB (dcomp s' tau)) (EB (dcomp s' tau)))
    by (intros s'; exact (Mv _ PB EB s' (DB _))).
  assert (DT1 : forall s', decide [] (csubst (dcomp s' (dcomp tau Dg)) c0) = true ->
    glu l T0 (cenv_shift s' (cenv_shift tau Eg)) (dcomp s' (dcomp tau Dg)) (PT (dcomp s' tau)) (ET (dcomp s' tau)))
    by (intros s' Hs; exact (Mv _ PT ET s' (DT _ (decide_comp_on _ _ _ _ Hs)))).
  assert (DF1 : forall s', decide [] (csubst (dcomp s' (dcomp tau Dg)) c0) = true ->
    glu l (equiv T0 B0) (cenv_shift s' (cenv_shift tau Eg)) (dcomp s' (dcomp tau Dg)) (PF (dcomp s' tau)) (EF (dcomp s' tau)))
    by (intros s' Hs; exact (Mv _ PF EF s' (DF _ (decide_comp_on _ _ _ _ Hs)))).
  assert (Hcf : forall s', decide [] (csubst (dcomp s' (dcomp tau Dg)) c0) = true ->
    cper (equiv T0 B0) (cenv_shift s' (cenv_shift tau Eg)) (dcomp s' (dcomp tau Dg))
      (ceval f0 (cenv_shift s' (cenv_shift tau Eg)) (dcomp s' (dcomp tau Dg)))
      (ceval f0 (cenv_shift s' (cenv_shift tau Eg)) (dcomp s' (dcomp tau Dg))))
    by (intros s' Hs; exact (cper_eval_later _ _ _ _ _ _ _ _ GE GE (proj2 Hgen _ (decide_comp_on _ _ _ _ Hs)))).
  pose proof (gglue_parts_dsubst _ _ _ _ _ _ _ _ _ _ _ _ _ GE DB DT DF tau _ _ _ _ _ _ DB1 DT1 DF1 _ _ _ _ _ Pa) as Ps.
  pose proof (ty_eq_dsubst tau _ _ _ QL) as EX; cbn [ty_dsubst] in EX.
  assert (Hy1 : gtie (dctx tau Gg) (ty_dsubst tau A') u c) by (rewrite Ec; exact Hy).
  pose proof (gl_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GX DB1 DT1 DF1 Hcf Hcp EX Ps Hgl Hy1) as Gu.
  pose proof Ps as (P1 & P2 & _).
  pose proof (gtie_unglue _ _ _ _ _ _ _ _ _ _ _ c GX Rc EX P1 P2
    (fun s' Hs => proj2 (gglue_parts_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' GX (proj2 (ty_eq_wf_ty _ _ _ _ EX)) Ps Hs)) Hy1) as Ty.
  pose proof (creg_unglue c0 (Es s) (Dp s x) _ _ (creg_eval f0 _ (Dp s x) Gs) Rc) as Rf.
  pose proof (comp_eq_unglue c0 (cenv_shift tau Eg) (Es s) (dcomp tau Dg) (Dp s x) _ _ _ _ Sd (comp_eq_eval f0 _ _ _ _ Er Sd) (comp_eq_refl c)) as Ef.
  rewrite Ec in Gu, Ty; split.
  - exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ GX Gs Er Sd Rf Ef Gu).
  - exact (gtie_ext _ _ _ _ _ Rf Ef Ty).
Qed.

(** * The tube and the base *)

Theorem gu_tube s x : Semantics.sat (dcomp s delta) a ->
  gl_one l B0 (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) B') (tm_dsubst (dscons x s) (unglue a' f' t))
    (ctube (unglue c0 f0 T) rho delta s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) B') (tm_dsubst (dscons x s) (unglue a' f' t))
    (ctube (unglue c0 f0 T) rho delta s x).
Proof.
  intros Hs.
  pose proof Hh0 as ((_ & _ & _ & HA & _ & Ht & _) & HB & Da & HE).
  pose proof (cereg_shift s _ G) as Gs.
  pose proof (cper_unglue_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G HA Da HE Ht s x Hs) as Pt.
  pose proof (creg_eval (unglue c0 f0 T) _ (Dp s x) Gs) as Rc.
  pose proof (ccof_eval_unglue c0 f0 T (Es s) (Dp s x) Gs) as CC.
  destruct (gu_unglue s x _ _ (gp_tube_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H s x Hs)
    (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Hs) (Ht s x Hs)) as (Gu & Ty).
  cbn [tm_dsubst]; split.
  - apply gl_one_of_gl; [exact Gs | exact Rc |].
    pose proof (cper_l_ccof _ _ _ _ _ _ Gs (creg_unglue _ _ _ _ _ (creg_eval f0 _ (Dp s x) Gs) (creg_eval T _ (Dp s x) Gs)) CC Pt) as Pc.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs (HB s x) Pc Gu) as M.
    rewrite Nat.max_id in M; exact M.
  - exact (gtie_ccof _ _ _ _ _ Rc (ccof_sym _ _ CC) Ty).
Qed.

Theorem gu_base :
  gl l B0 rho (dscons (dsubst delta r) delta) Delta (ty_dsubst1 (dsubst delta r) B')
    (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b) (ceval (unglue (csubst1 r c0) (tm_dsubst1 r f0) B) rho delta) /\
  gtie Delta (ty_dsubst1 (dsubst delta r) B')
    (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b) (ceval (unglue (csubst1 r c0) (tm_dsubst1 r f0) B) rho delta).
Proof.
  set (q := dsubst delta r).
  pose proof Hh0 as Hh; pose proof Hh as ((Er & _ & _ & _ & Mb & _) & HB & _).
  pose proof (cereg_shift dvar _ G) as Gd.
  assert (Sv : seq (dscons q (dcomp dvar delta)) (dscons q delta)) by (intros [| i]; [reflexivity | exact (dcomp_id_l delta i)]).
  pose proof (ceenv_shift_dvar _ G) as Ed.
  assert (Pb : cper (TGlue c0 T0 f0 B0) (cenv_shift dvar rho) (dscons q (dcomp dvar delta)) (ceval B rho delta) (ceval B rho delta))
    by exact (cper_eenv _ _ _ _ _ _ _ G Gd (ceenv_sym _ _ Ed) (seq_sym _ _ Sv) Mb).
  assert (Hy : gtie (dctx dvar Delta) (ty_dsubst (dscons q dvar) A') b (ceval B rho delta))
    by (rewrite dctx_id; exact (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  destruct (gu_unglue dvar q _ _ (gp_base_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H) Hy Pb) as (Gu & Ty).
  rewrite dctx_id in Gu, Ty.
  pose proof (creg_eval B rho delta G) as RB.
  pose proof (creg_unglue c0 rho (dscons q delta) _ _ (creg_eval f0 _ (dscons q delta) G) RB) as Rf.
  pose proof (comp_eq_unglue c0 (cenv_shift dvar rho) rho (dscons q (dcomp dvar delta)) (dscons q delta) _ _ _ _ Sv (comp_eq_eval f0 _ _ _ _ Ed Sv) (comp_eq_refl (ceval B rho delta))) as Ef.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gd G Ed Sv Rf Ef Gu) as Gu1.
  pose proof (gtie_ext _ _ _ _ _ Rf Ef Ty) as Ty1.
  pose proof (ic_cung _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh q _ _ Mb) as Pc0.
  pose proof (cper_r_unglue1 _ _ _ _ _ _ _ _ _ _ G G Pc0) as Pc.
  split.
  - pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gd Gd G G Ed Sv Ed Sv (HB dvar q)) as C.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G C Pc Gu1) as M.
    rewrite Nat.max_id in M; exact M.
  - pose proof (creg_eval f0 rho (dcomp delta (dscons r dvar)) G) as Rf2.
    pose proof (creg_unglue c0 rho (dcomp delta (dscons r dvar)) _ _ Rf2 RB) as R2.
    pose proof (gtie_ext _ _ _ _ _ R2 (comp_eq_sym _ _ (comp_eq_unglue1 c0 f0 B r rho delta)) Ty1) as T2.
    pose proof (creg_unglue (csubst1 r c0) rho delta _ _ (creg_eval (tm_dsubst1 r f0) rho delta G) RB) as R3.
    pose proof (gtie_csim _ _ _ _ _ R3 (csim_unglue1 c0 f0 B r rho delta) T2) as T3.
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G)) T3).
Qed.

(** * The premises *)

Theorem gglue_unglue_prem :
  gcom_prem l B0 rho delta Delta B' r r' a (unglue a' f' t)
    (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b)
    (unglue c0 f0 T) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B).
Proof.
  pose proof Hh0 as Hh; pose proof Hh as ((Er & Er' & Ea & HA & _ & Ht & _) & HB & Da & HE).
  pose proof (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL)) as (Kan & _).
  assert (Rel : gty_rel Gg B' B0 Eg Dg) by (eapply gu_rel; eassumption).
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _ Rel _ Kan (fun s x Hs => proj1 (gu_tube s x Hs)) (fun s x Hs => proj2 (gu_tube s x Hs))
    (proj1 gu_base) (proj2 gu_base) _).
  - intros s x; exists (PB (dscons x s)), (EB (dscons x s)); split.
    + exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) (cereg_shift s _ G) (gu_env rho G s x) (gu_seq delta s x) (DB _)).
    + pose proof Pa as (_ & _ & P3 & _); pose proof (P3 (dscons x s)) as Pb.
      rewrite dctx_dscons_dshift in Pb; exact Pb.
  - exact (conj Er (conj Er' (conj Ea (conj HB (conj (icb_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh)
      (conj (cper_unglue_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G HA Da HE Ht)
        (icb_tube_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh))))))).
Qed.

(** What the incoherent composition reads of the composition, at each later stage. *)
Theorem gic_brel s : ic_brel B0 B0 c0 c0 a a f0 f0 T T B B r r r' r' (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta).
Proof.
  exact (ic_brel_of_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ G)
    (gcom_prem_later _ _ _ _ s _ _ _ _ _ _ _ _ _ G gglue_unglue_prem)).
Qed.

End Unglue.

(** * Examples *)

(** The premises of the composition of the [unglue]s, at a line whose base is the booleans. *)
Example gglue_unglue_prem_bool l c0 T0 f0 rho delta Delta A' r r' a t b T B a' T' f' B' PB EB PT ET PF EF :
  cereg rho -> decide [] (csubst delta (call c0)) = false ->
  gcom_prem l (TGlue c0 T0 f0 TBool) rho delta Delta A' r r' a t b T B ->
  (forall s, glu l TBool (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l T0 (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PT s) (ET s)) ->
  (forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l (equiv T0 TBool) (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PF s) (EF s)) ->
  ty_eq [] (dshift_ctx Delta) A' (TGlue a' T' f' B') ->
  gglue_parts c0 T0 f0 TBool (cenv_shift dshift rho) (dup delta) PB PT EF (dshift_ctx Delta) a' T' f' B' ->
  gcom_prem l TBool rho delta Delta B' r r' a (unglue a' f' t)
    (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b)
    (unglue c0 f0 T) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B).
Proof. intros G Hoff H DB DT DF QL Pa; exact (gglue_unglue_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H _ _ _ _ _ _ _ _ _ _ DB DT DF QL Pa). Qed.
