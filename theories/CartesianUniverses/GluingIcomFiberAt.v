(** The extension of the fiber in the incoherent composition at a Glue line ([icom_glue], ComGlue.v),
    in C4's gluing family (Gluing.v): at a stage where the line's cofibration holds at the target,
    [contr_extend] of the contraction over the composition of the [unglue]s and of [glue_to_fiber] of
    the tube at the target is glued and tied to its value ([gl_icom_fiber_at]). Part (n4e5c5b) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingIcomFiberAt.v (CartesianCircle),
    [rglued_icom_fiber_at]. Departures: the equivalence and the point are [gequiv_point_target]'s; the
    tube's reading moves from the Glue closure to [T] by [gl_one_glue_on], and from a closure at the
    target to its instance along the model, at each later stage ([gl_one_later]); and the Kan
    predicates of the fiber's constant line are hypotheses, which C3 reads from its predicate at
    every substitution in [T] and in [B].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingIcomFiberPoint.
From Loquat.CartesianUniverses Require Import GluingGlueToFiber GluingEquivContr GluingContrExtend GluingKanFiber GluingGlueStage NbeKanIcomX
  Presupposition GluingKanGlueOn.
Import ListNotations.

(** * A reading at a later stage of a stage *)

Lemma gl_one_later l X t rho delta Gamma Y u s s' : cereg rho ->
  gl_one l X (cenv_shift (dcomp s' s) rho) (dcomp (dcomp s' s) delta) (dctx (dcomp s' s) Gamma)
    (ty_dsubst (dcomp s' s) Y) (tm_dsubst (dcomp s' s) u)
    (ceval t (cenv_shift (dcomp s' s) rho) (dcomp (dcomp s' s) delta)) ->
  gl_one l X (cenv_shift s' (cenv_shift s rho)) (dcomp s' (dcomp s delta)) (dctx s' (dctx s Gamma))
    (ty_dsubst s' (ty_dsubst s Y)) (tm_dsubst s' (tm_dsubst s u))
    (comp_shift s' (ceval t (cenv_shift s rho) (dcomp s delta))).
Proof.
  intros G H.
  pose proof (cereg_shift (dcomp s' s) _ G) as G1.
  pose proof (cereg_shift s' _ (cereg_shift s _ G)) as G2.
  rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  refine (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ G1 G2 (ceenv_later _ _ _ G) (dcomp_assoc _ _ _) (creg_shift _ _ (creg_eval _ _ _ (cereg_shift s _ G))) _ H).
  refine (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_later _ _ _ G) (dcomp_assoc _ _ _)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift s _ G)))).
Qed.

(** * The extension *)

Section Fiber.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (H : gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dup delta).
Local Notation Gg := (dshift_ctx Delta).

Variables (a' : cof) (T' : ty) (f' : tm) (B' : ty) (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype)
  (ET : stage -> gterm) (PF : stage -> gtype) (EF : stage -> gterm).
Hypotheses (DB : forall s, glu l B0 (cenv_shift s Eg) (dcomp s Dg) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (dcomp s Dg) c0) = true -> glu l T0 (cenv_shift s Eg) (dcomp s Dg) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (dcomp s Dg) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s Eg) (dcomp s Dg) (PF s) (EF s))
  (QL : ty_eq [] Gg A' (TGlue a' T' f' B'))
  (Pa : gglue_parts c0 T0 f0 B0 Eg Dg PB PT EF Gg a' T' f' B').
Hypothesis (GK : forall s, gkan l B0 (cenv_shift s rho) (dcomp s delta)).

Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation Dt s := (dscons (dsubst (dcomp s delta) r') (dcomp s delta)).
Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation d := (cor a (ceq r r')).
Local Notation gi := (tsplit (csubst delta a) (tm_dsubst1 r2 t) (ceq r1 r2) b).
Local Notation gc := (tsplit a (tm_dsubst1 r' T) (ceq r r') B).
Local Notation vi := (com B' r1 r2 (csubst delta a) (unglue a' f' t) (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b)).
Local Notation Vc := (com B0 r r' a (unglue c0 f0 T) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B)).
Local Notation Tc := (ty_dsubst1 r' T0).
Local Notation Bc := (ty_dsubst1 r' B0).
Local Notation Fc := (tm_dsubst1 r' f0).
Local Notation Ac := (hfiber Tc Bc (equiv_fun Fc) Vc).
Local Notation Ti := (ty_dsubst1 r2 T').
Local Notation Bi := (ty_dsubst1 r2 B').
Local Notation Fi := (tm_dsubst1 r2 f').
Local Notation ai := (csubst1 r2 a').
Local Notation Ai := (hfiber Ti Bi (equiv_fun Fi) vi).
Local Notation Xi := (glue_to_fiber ai Fi gi).
Local Notation Xc := (glue_to_fiber (csubst1 r' c0) Fc gc).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let KB := gic_brel l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H a' T' f' B' PB EB PT ET PF EF DB DT DF QL Pa.
Let Hh : ic_hyps l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' a a T T B B := gu_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H.
Let Hs s := ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G Hh.
Let Parts := icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL).

Let Point s (Hon : decide [] (csubst (Ds s) (csubst1 r' c0)) = true) :=
  gequiv_point_target l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H a' T' f' B' PB EB PT ET PF EF DB DT DF QL Pa GK s Hon.

Let cut s : Semantics.sat (Ds s) d -> entails [] (csubst s (cor (csubst delta a) (ceq r1 r2))).
Proof.
  intros Hd.
  change (cor (csubst delta a) (ceq r1 r2)) with (csubst delta d).
  rewrite csubst_comp; exact (sat_entails_nil _ _ Hd).
Qed.

Let Ha1 s : decide [] (csubst (Ds s) (csubst1 r' c0)) = true -> entails [] (csubst s ai).
Proof.
  intros Hon; pose proof Pa as (P1 & P2 & _).
  assert (Hg : decide [] (csubst (dcomp (dscons (dsubst (Ds s) r') s) Dg) c0) = true)
    by exact (eq_trans (gu_on _ _ _ _) (eq_trans (eq_sym (decide_csubst1 _ _ _)) Hon)).
  pose proof (entails_at_stage _ _ _ _ P1 P2 Hg) as E.
  rewrite (csubst_at s _ _ a' (dsubst_dcomp s delta r')); exact E.
Qed.

(** The tube, typed at the Glue type at the target where its cofibration holds. *)
Let Tu s : Semantics.sat (Ds s) d ->
  has_ty [] (dctx s Delta) (tm_dsubst s gi) (ty_dsubst s (TGlue ai Ti Fi Bi)).
Proof.
  intros Hd; destruct Parts as (_ & Hg & _).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hg s) as Hg1; cbn [map] in Hg1.
  exact (has_ty_cof_cut _ _ _ _ _ (cut s Hd) Hg1).
Qed.

(** Its [unglue] is the composition of the [unglue]s. *)
Let Ev s : Semantics.sat (Ds s) d ->
  tm_eq [] (dctx s Delta) (unglue (csubst s ai) (tm_dsubst s Fi) (tm_dsubst s gi)) (tm_dsubst s vi) (ty_dsubst s Bi).
Proof.
  intros Hd; destruct Parts as (_ & _ & Eu & _).
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Eu s) as E1; cbn [map] in E1.
  refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E1 _ _).
  intros c [<- | []]; exact (cut s Hd).
Qed.

Let Pg s : decide [] (csubst (Ds s) (csubst1 r' c0)) = true -> Semantics.sat (Ds s) d ->
  cper Tc (Es s) (Ds s) (ceval gc (Es s) (Ds s)) (ceval gc (Es s) (Ds s)).
Proof.
  intros Hon Hd.
  pose proof (ict_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (Hs s) Hd) as P.
  exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ (GS s) Hon) P).
Qed.

(** The tube, in [T], glued and tied where the cofibration holds at the target. *)
Let tube_T s (Hon : decide [] (csubst (Ds s) (csubst1 r' c0)) = true) (Hd : Semantics.sat (Ds s) d) :
  gl_one l Tc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Ti) (tm_dsubst s gi) (ceval gc (Es s) (Ds s)) /\
  gtie (dctx s Delta) (ty_dsubst s Ti) (tm_dsubst s gi) (ceval gc (Es s) (Ds s)).
Proof.
  destruct (gl_icom_tube_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H _ _ _ _ QL s Hd) as (G1 & Y1).
  pose proof (ty_eq_dsubst s _ _ _ (ty_eq_dsubst1 [] _ _ _ r2 QL)) as Q0.
  pose proof (Tu s Hd) as T1.
  pose proof (TE_trans _ _ _ _ _ Q0 (TE_glue_face _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ T1) (Ha1 s Hon))) as Q.
  pose proof (Typing.E_refl _ _ _ _ (T_conv _ _ _ _ _ T1 (TE_sym _ _ _ _ Q0))) as Er.
  assert (HZ : decide [] (csubst (Dt s) c0) = true) by exact (eq_trans (eq_sym (decide_csubst1 _ _ _)) Hon).
  split; [| exact (gtie_conv _ _ _ _ _ _ Q Er Y1)].
  pose proof (gl_one_conv _ _ _ _ _ _ _ _ _ _ (GS s) (gl_one_glue_on _ _ _ _ _ _ _ _ _ _ _ HZ G1) Q Er) as G3.
  pose proof Hh as ((_ & _ & _ & M4 & _) & _).
  pose proof (cteq_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) HZ HZ (M4 s _)) as CT.
  exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (cteq_point_ty1 _ _ _ _ _ (GS s) CT)
    (Pg s Hon Hd) G3).
Qed.

Let Gu s (Hon : decide [] (csubst (Ds s) (csubst1 r' c0)) = true) (Hd : Semantics.sat (Ds s) d) :
  gl l Tc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Ti) (tm_dsubst s gi) (ceval gc (Es s) (Ds s)).
Proof.
  intros sigma.
  exact (gl_one_later _ _ _ _ _ _ _ _ _ _ G (proj1 (tube_T (dcomp sigma s)
    (decide_comp_on _ _ _ _ (decide_later _ _ sigma Hon)) (proj1 (sat_later_iff _ _ _ _) (sat_later _ _ _ Hd))))).
Qed.

(** The tube's fiber: glued, tied and related to itself where the cofibration holds at the target. *)
Let fib s (Hon : decide [] (csubst (Ds s) (csubst1 r' c0)) = true) (Hd : Semantics.sat (Ds s) d) :
  gl l Ac (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Ai) (tm_dsubst s Xi) (ceval Xc (Es s) (Ds s)) /\
  gtie (dctx s Delta) (ty_dsubst s Ai) (tm_dsubst s Xi) (ceval Xc (Es s) (Ds s)) /\
  cper Ac (Es s) (Ds s) (ceval Xc (Es s) (Ds s)) (ceval Xc (Es s) (Ds s)).
Proof.
  pose proof (Point s Hon) as P.
  pose proof (ict_unglue_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (Hs s) (KB s) Hd) as PE.
  pose proof (Pg s Hon Hd) as PU.
  pose proof (proj2 (tube_T s Hon Hd)) as Yu.
  rewrite ty_dsubst_hfiber, tm_dsubst_glue_to_fiber.
  refine (conj (gl_glue_to_fiber _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) P Hon (Ha1 s Hon) (Tu s Hd) (Gu s Hon Hd) Yu PU (Ev s Hd) PE)
    (conj (gtie_glue_to_fiber _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) P Hon (Ha1 s Hon) (Tu s Hd) (Gu s Hon Hd) Yu (Ev s Hd))
      (cper_glue_to_fiber_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) P Hon PU PE))).
Qed.

(** Where the Glue line's cofibration holds at the target, the premises of the composition that
    extends the fiber. *)
Let fiber_prem s (Hon : decide [] (csubst (Ds s) (csubst1 r' c0)) = true) :
  gcom_prem l (ty_dshift Ac) (Es s) (Ds s) (dctx s Delta) (ty_dshift (ty_dsubst s Ai)) d0 d1 d
    (contr_tube (tm_dsubst s (app (snd Fi) vi)) (tm_dsubst s Xi)) (fst (tm_dsubst s (app (snd Fi) vi)))
    (contr_tube (app (snd Fc) Vc) Xc) (fst (app (snd Fc) Vc)).
Proof.
  pose proof (Point s Hon) as P.
  pose proof (GS s) as GE.
  assert (Eb : csubst s (csubst delta d) = csubst (Ds s) d) by apply csubst_comp.
  assert (Gc : gl l (contractible Ac) (Es s) (Ds s) (dctx s Delta) (contractible (ty_dsubst s Ai))
    (tm_dsubst s (app (snd Fi) vi)) (ceval (app (snd Fc) Vc) (Es s) (Ds s))).
  { rewrite ty_dsubst_hfiber; exact (gl_equiv_contr _ _ _ _ _ _ _ _ _ _ _ _ GE P). }
  refine (gcontr_extend_prem l (ty_dsubst s Ai) Ac _ (app (snd Fc) Vc) (tm_dsubst s Xi) Xc d (Es s) (Ds s) (dctx s Delta) GE _ _ _ _ Gc _ _ _ _ _ _).
  - destruct (wf_sigma_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Gc))) as (WX & _); exact WX.
  - rewrite ty_dsubst_hfiber; exact (gty_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ GE P).
  - rewrite ty_dsubst_hfiber; exact (proj1 (gty_rel_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ GE P)).
  - intros s'; exact (cteq_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ GE P _ _ _ (kreach_shift _ _ _ _ _ _ _ (kreach_refl _ _ _))).
  - rewrite ty_dsubst_hfiber; exact (gtie_equiv_contr _ _ _ _ _ _ _ _ _ _ _ _ GE P).
  - intros s'; exact (cper_contr_point _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s' _ GE) (gep_stage _ _ _ _ _ _ _ _ _ _ _ _ s' GE P)).
  - destruct Parts as (_ & _ & _ & Hx).
    pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hx s) as Hx1; cbn [map] in Hx1.
    refine (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hx1 _ _).
    intros c [<- | [<- | []]].
    + change (cor (csubst delta a) (ceq r1 r2)) with (csubst delta d); rewrite Eb; apply E_hyp; left; reflexivity.
    + apply (entails_weaken [] _ (Ha1 s Hon)); intros ? [].
  - intros s' Hs'.
    pose proof (proj1 (fib (dcomp s' s) (decide_comp_on _ _ _ _ (decide_later _ _ s' Hon)) (proj1 (sat_later_iff _ _ _ _) Hs'))) as F.
    rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GS _) (cereg_shift s' _ GE) (ceenv_later _ _ _ G) (dcomp_assoc _ _ _) (creg_eval _ _ _ (cereg_shift s' _ GE))
      (comp_eq_eval _ _ _ _ _ (ceenv_later _ _ _ G) (dcomp_assoc _ _ _)) F).
  - intros s' Hs'.
    pose proof (proj1 (proj2 (fib (dcomp s' s) (decide_comp_on _ _ _ _ (decide_later _ _ s' Hon)) (proj1 (sat_later_iff _ _ _ _) Hs')))) as F.
    rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
    exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (cereg_shift s' _ GE)) (comp_eq_eval _ _ _ _ _ (ceenv_later _ _ _ G) (dcomp_assoc _ _ _)) F).
  - intros s' Hs'.
    pose proof (proj2 (proj2 (fib (dcomp s' s) (decide_comp_on _ _ _ _ (decide_later _ _ s' Hon)) (proj1 (sat_later_iff _ _ _ _) Hs')))) as F.
    exact (cper_eval_later _ _ _ _ _ _ _ _ G G F).
Qed.

(** What the incoherent composition reads of the extension, there. *)
Theorem gic_ce_rel s : decide [] (csubst (Ds s) (csubst1 r' c0)) = true ->
  ce_rel Ac Ac d d (app (snd Fc) Vc) (app (snd Fc) Vc) Xc Xc (Es s) (Es s) (Ds s).
Proof. intros Hon; exact (ce_rel_of_prem _ _ _ _ _ _ _ _ _ _ _ (GS s) (fiber_prem s Hon)). Qed.

(** The extension is glued and tied to its value, given the parts' Kan predicates of gluing at the
    fiber's constant line. *)
Theorem gl_icom_fiber_at s : decide [] (csubst (Ds s) (csubst1 r' c0)) = true ->
  gfiber_parts_kan l (ty_dshift Tc) (ty_dshift Bc) (Es s) (Ds s) ->
  gl_one l Ac (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Ai)
    (tm_dsubst s (contr_extend Ai (app (snd Fi) vi) (csubst delta d) Xi))
    (ceval (contr_extend Ac (app (snd Fc) Vc) d Xc) (Es s) (Ds s)) /\
  gtie (dctx s Delta) (ty_dsubst s Ai)
    (tm_dsubst s (contr_extend Ai (app (snd Fi) vi) (csubst delta d) Xi))
    (ceval (contr_extend Ac (app (snd Fc) Vc) d Xc) (Es s) (Ds s)).
Proof.
  intros Hon HP.
  pose proof (Point s Hon) as P.
  pose proof (GS s) as GE.
  assert (Eb : csubst s (csubst delta d) = csubst (Ds s) d) by apply csubst_comp.
  rewrite tm_dsubst_contr_extend, Eb.
  assert (GK2 : gkan l (ty_dshift Ac) (Es s) (Ds s)).
  { unfold ty_dshift at 1; rewrite ty_dsubst_hfiber; exact (gkan_hfiber _ _ _ _ _ _ _ GE HP). }
  exact (gl_const_end _ _ _ _ _ _ _ _ _ _ _ _ _ GE
    (fun s' => cteq_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ GE P _ _ _ (kreach_shift _ _ _ _ _ _ _ (kreach_refl _ _ _)))
    GK2 (fiber_prem s Hon)).
Qed.

End Fiber.

(** * Examples *)

(** At the booleans, a glued point's contraction of the fiber is related to itself. *)
Example cper_contr_point_bool l T B f v Fc Vc E0 D0 Gamma : cereg E0 ->
  gequiv_point l T B f v TBool TBool Fc Vc E0 D0 Gamma ->
  cper (contractible (hfiber TBool TBool (equiv_fun Fc) Vc)) E0 D0 (ceval (app (snd Fc) Vc) E0 D0)
    (ceval (app (snd Fc) Vc) E0 D0).
Proof. apply cper_contr_point. Qed.
