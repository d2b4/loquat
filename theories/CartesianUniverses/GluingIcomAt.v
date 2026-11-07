(** The incoherent composition at a Glue line ([icom_glue], ComGlue.v) in C4's gluing family
    (Gluing.v): at a Glue line whose cofibration is the code's under the stage, [icom_glue] is glued
    and tied to its value ([gl_icom_at]), the weak glue (GluingWglueAt.v) of the extension of the
    fiber (GluingIcomFiberAt.v), of the composition of the [unglue]s (GluingKanGlueUnglue.v) and of
    the tube at the target (GluingIcomTubeAt.v). Part (n4e5e) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingIcomAt.v (CartesianCircle), [glued_icom_glue_eval].
    Departures: the clause's parts at the closure at the target are the total relations
    (GluingGlueAt.v), read from the point at each stage where the cofibration holds; and the Kan
    predicates of the constant lines of the fiber and of the base are hypotheses, which C3 reads from
    its predicate at every substitution in [T] and in [B].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingIcomFiberAt GluingWglueAt.
From Loquat.CartesianUniverses Require Import GluingGlueAt GluingEquivContr GluingKanFiber GluingTieUnglue GluingGlueStage
  NbeKanIcom NbeKanExt GluingTeq Presupposition.
Import ListNotations.

(** * The incoherent composition *)

Section Icom.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (H : gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dup delta).
Local Notation Gg := (dshift_ctx Delta).
Local Notation a' := (csubst (dup delta) c0).

Variables (T' : ty) (f' : tm) (B' : ty) (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype)
  (ET : stage -> gterm) (PF : stage -> gtype) (EF : stage -> gterm).
Hypotheses (DB : forall s, glu l B0 (cenv_shift s Eg) (dcomp s Dg) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (dcomp s Dg) c0) = true -> glu l T0 (cenv_shift s Eg) (dcomp s Dg) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (dcomp s Dg) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s Eg) (dcomp s Dg) (PF s) (EF s))
  (QL : ty_eq [] Gg A' (TGlue a' T' f' B'))
  (Pa : gglue_parts c0 T0 f0 B0 Eg Dg PB PT EF Gg a' T' f' B').
Hypotheses (KB : forall s, ckan_at l B0 B0 (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta))
  (GK : forall s, gkan l B0 (cenv_shift s rho) (dcomp s delta))
  (TK : gkan_tie B0 rho delta).

Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation Z := (dscons (dsubst delta r') delta).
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
Local Notation ac := (csubst1 r' c0).
Local Notation a1 := (csubst delta (csubst1 r' c0)).
Local Notation Ac := (hfiber Tc Bc (equiv_fun Fc) Vc).
Local Notation Ti := (ty_dsubst1 r2 T').
Local Notation Bi := (ty_dsubst1 r2 B').
Local Notation Fi := (tm_dsubst1 r2 f').
Local Notation Ai := (hfiber Ti Bi (equiv_fun Fi) vi).
Local Notation Xc := (TGlue ac Tc Fc Bc).
Local Notation X := (TGlue a1 Ti Fi Bi).
Local Notation hc := (contr_extend Ac (app (snd Fc) Vc) d (glue_to_fiber ac Fc gc)).
Local Notation hi := (contr_extend Ai (app (snd Fi) vi) (csubst delta d) (glue_to_fiber a1 Fi gi)).

(** The Kan predicates of the constant lines of the fiber and of the base. *)
Hypotheses
  (KF : forall s, decide [] (csubst (Ds s) ac) = true -> ckan_at l (ty_dshift Ac) (ty_dshift Ac) (Es s) (Es s) (Ds s))
  (HP : forall s, decide [] (csubst (Ds s) ac) = true -> gfiber_parts_kan l (ty_dshift Tc) (ty_dshift Bc) (Es s) (Ds s))
  (TF : forall s, decide [] (csubst (Ds s) ac) = true -> gkan_tie (ty_dshift Ac) (Es s) (Ds s))
  (KW : forall s, ckan_at l (ty_dshift Bc) (ty_dshift Bc) (Es s) (Es s) (Ds s))
  (KG : gkan l (ty_dshift Bc) rho delta) (KT : gkan_tie (ty_dshift Bc) rho delta).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let Hh : ic_hyps l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' a a T T B B := gu_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H.
Let Parts := icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL).
Let Wl := icw_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh KB.
Let Prem := gglue_unglue_prem l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H a' T' f' B' PB EB PT ET PF EF DB DT DF QL Pa (ckan_at_dvar _ _ _ _ _ _ G G (KB dvar)).

Let Ea : csubst1 r2 a' = a1.
Proof.
  unfold csubst1; rewrite !csubst_comp; apply csubst_ext; intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; change (dsubst delta (dvar i)) with (delta i).
  transitivity (dsubst dvar (delta i)); [apply dsubst_ext; intros j; reflexivity | apply dsubst_id].
Qed.

Let Point s (Hon : decide [] (csubst (Ds s) ac) = true) :=
  gequiv_point_target l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H a' T' f' B' PB EB PT ET PF EF DB DT DF QL Pa KB GK TK s Hon.

(** The stages of the target. *)
Let SZ s : seq (dscons (dsubst (Ds s) r') (Ds s)) (dcomp s Z).
Proof. intros [| i]; [exact (dsubst_dcomp s delta r') | reflexivity]. Qed.

Let S0 : seq (dscons (dsubst (Ds dvar) r') (Ds dvar)) Z.
Proof. intros [| i]; [exact (dsubst_seq _ _ r' (dcomp_id_l _)) | exact (dcomp_id_l _ _)]. Qed.

Let CBZ : cteq l B0 rho Z B0 rho Z.
Proof.
  pose proof Hh as (_ & M & _).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS dvar) (GS dvar) G G (ceenv_shift_dvar _ G) S0 (ceenv_shift_dvar _ G) S0 (M dvar _)).
Qed.

Let CAZ : cteq l (TGlue c0 T0 f0 B0) rho Z (TGlue c0 T0 f0 B0) rho Z.
Proof.
  pose proof Hh as ((_ & _ & _ & M & _) & _).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS dvar) (GS dvar) G G (ceenv_shift_dvar _ G) S0 (ceenv_shift_dvar _ G) S0 (M dvar _)).
Qed.

(** The types at the target. *)
Let GBc : gty l Bc rho delta Delta Bi.
Proof.
  apply (gty_point_ty1 _ _ _ _ _ _ _ G CBZ).
  intros s; rewrite (ty_dsubst_at s _ r2 _ (dsubst_dcomp s delta r')).
  exact (gty_one_ext _ _ _ _ _ _ _ _ (GS s) (GS s) (ceenv_refl _) (SZ s) (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ Prem s _)).
Qed.

Let QX : ty_eq [] Delta (ty_dsubst1 r2 A') X.
Proof.
  pose proof (ty_eq_dsubst1 [] _ _ _ r2 QL) as Q.
  change (ty_dsubst1 r2 (TGlue a' T' f' B')) with (TGlue (csubst1 r2 a') Ti Fi Bi) in Q.
  rewrite Ea in Q; exact Q.
Qed.

Let WG : wf_ty [] Delta X := proj2 (ty_eq_wf_ty _ _ _ _ QX).

Let GAZ : gty l (TGlue c0 T0 f0 B0) rho Z Delta (ty_dsubst1 r2 A').
Proof.
  intros s; rewrite (ty_dsubst_at s _ r2 _ (dsubst_dcomp s delta r')).
  exact (gty_one_ext _ _ _ _ _ _ _ _ (GS s) (GS s) (ceenv_refl _) (SZ s) (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H s _)).
Qed.

Let Ty : tyof Xc rho delta Delta X :=
  gty_tyof _ _ _ _ _ _ G (gty_point_ty1 _ _ _ _ _ _ _ G CAZ (gty_conv _ _ _ _ _ _ _ G GAZ QX)).

Let RX : gty_rel Delta X Xc rho delta.
Proof.
  pose proof (gty_rel_target l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G H dvar) as R0.
  rewrite dctx_id, ty_dsubst_id in R0.
  exact (gty_rel_point_ty1 _ _ _ _ _ _ G (gty_rel_conv _ _ _ _ _ _ G QX
    (gty_rel_eenv _ _ _ _ _ _ _ (GS dvar) G (ceenv_shift_dvar _ G) S0 R0))).
Qed.

(** The extension of the fiber, typed. *)
Let Typed : has_ty [a1] Delta hi Ai /\ tm_eq [csubst delta d; a1] Delta hi (glue_to_fiber a1 Fi gi) Ai.
Proof.
  destruct Parts as (HkB & _ & _ & Hx); rewrite Ea in Hx.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb.
  destruct (wf_glue_inv _ _ _ _ _ _ WG) as (HBw & HTw & Hfw).
  assert (Hba : has_ty [a1] Delta vi Bi) by (eapply has_ty_incl; [exact Hb | intros ? []]).
  assert (HA : wf_ty [a1] Delta Ai).
  { apply hfiber_wf; [exact HTw | eapply wf_ty_incl; [exact HBw | intros ? []] | exact (T_fst _ _ _ _ _ Hfw) | exact Hba]. }
  exact (has_ty_contr_extend _ _ _ _ _ _ HA (has_ty_equiv_contr _ _ _ _ _ _ Hfw Hba) Hx).
Qed.

Let Hg : has_ty [csubst delta d] Delta gi X.
Proof. destruct Parts as (_ & Hg0 & _); rewrite Ea in Hg0; exact Hg0. Qed.

Let Eu : tm_eq [csubst delta d] Delta (unglue a1 Fi gi) vi Bi.
Proof. destruct Parts as (_ & _ & Eu0 & _); rewrite Ea in Eu0; exact Eu0. Qed.

(** The fiber at each stage where the cofibration holds. *)
Let Fb s (Hon : decide [] (csubst (Ds s) ac) = true) :
  gl_one l Ac (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Ai) (tm_dsubst s hi) (ceval hc (Es s) (Ds s)) /\
  gtie (dctx s Delta) (ty_dsubst s Ai) (tm_dsubst s hi) (ceval hc (Es s) (Ds s)).
Proof.
  pose proof (gl_icom_fiber_at l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H a' T' f' B' PB EB PT ET PF EF
    DB DT DF QL Pa KB GK TK s Hon (KF s Hon) (HP s Hon) (TF s Hon)) as F.
  rewrite Ea in F; exact F.
Qed.

Let Gh s (Hs : Semantics.sat (Ds s) ac) :
  gl l Ac (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Ai) (tm_dsubst s hi) (ceval hc (Es s) (Ds s)).
Proof.
  intros sigma.
  exact (gl_one_later _ _ _ _ _ _ _ _ _ _ G (proj1 (Fb (dcomp sigma s)
    (decide_comp_on _ _ _ _ (decide_later _ _ sigma (proj2 (decide_csubst _ _) Hs)))))).
Qed.

Let Yh s (Hs : Semantics.sat (Ds s) ac) :
  gtie (dctx s Delta) (ty_dsubst s Ai) (tm_dsubst s hi) (ceval hc (Es s) (Ds s)) :=
  proj2 (Fb s (proj2 (decide_csubst _ _) Hs)).

(** The composition of the [unglue]s. *)
Let Gb : gl l Bc rho delta Delta Bi vi (ceval Vc rho delta) :=
  gl_point_ty1 _ _ _ _ _ _ _ _ _ _ G CBZ (gp_com _ _ _ _ _ _ _ _ _ _ _ _ _ Prem)
    (gcom_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G GK KB Prem).
Let Yb : gtie Delta Bi vi (ceval Vc rho delta) := TK _ _ _ _ _ _ _ _ _ _ Prem.
Let Pb : cper Bc rho delta (ceval Vc rho delta) (ceval Vc rho delta) :=
  proj2 (cper_ty1 _ _ _ _ _ _ G) (gp_com _ _ _ _ _ _ _ _ _ _ _ _ _ Prem).

Let Ev s (Hd : Semantics.sat (Ds s) d) :
  tm_eq [] (dctx s Delta) (tm_dsubst s (unglue a1 Fi gi)) (tm_dsubst s vi) (ty_dsubst s Bi).
Proof.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Eu s) as E1; cbn [map] in E1.
  refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E1 _ _).
  intros c [<- | []]; rewrite csubst_comp; exact (sat_entails_nil _ _ Hd).
Qed.

(** The clause's parts at the closure at the target. *)
Let DB1 s : glu l Bc (Es s) (Ds s) (gsta l Bc rho delta s) (gste l Bc rho delta s) :=
  proj1 (gty_stage _ _ _ _ _ _ s G GBc).

Let DT1 s (Hon : decide [] (csubst (Ds s) ac) = true) :
  glu l Tc (Es s) (Ds s) (gsta l Tc rho delta s) (gste l Tc rho delta s) /\
  gsta l Tc rho delta s (dctx s Delta) (ty_dsubst s Ti) :=
  gty_total _ _ _ _ _ _ _ (GS s) (GS s) (ceenv_refl _) (gep_T _ _ _ _ _ _ _ _ _ _ _ _ (Point s Hon)).

Let DF1 s (Hon : decide [] (csubst (Ds s) ac) = true) :
  glu l (equiv Tc Bc) (Es s) (Ds s) (gsta l (equiv Tc Bc) rho delta s) (gste l (equiv Tc Bc) rho delta s).
Proof.
  destruct (gep_eq _ _ _ _ _ _ _ _ _ _ _ _ (Point s Hon)) as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D (GS s) (GS s)) as (P & E & F).
  exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (GS s) (ex_intro _ _ (ex_intro _ _ F))).
Qed.

Let Pa1 : gglue_parts ac Tc Fc Bc rho delta (gsta l Bc rho delta) (gsta l Tc rho delta) (gste l (equiv Tc Bc) rho delta)
  Delta a1 Ti Fi Bi.
Proof.
  split; [apply E_hyp; left; reflexivity |]; split; [apply E_hyp; left; reflexivity |]; split.
  - intros s; exact (proj2 (gty_stage _ _ _ _ _ _ s G GBc)).
  - intros s Hon; pose proof (Point s Hon) as P; split; [exact (proj2 (DT1 s Hon)) |].
    rewrite ty_dsubst_equiv; split; [| split].
    + exact (gl_one_of_gl _ _ _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS s)) (gep_f _ _ _ _ _ _ _ _ _ _ _ _ P)).
    + exact (gep_tie _ _ _ _ _ _ _ _ _ _ _ _ P).
    + exact (gequiv_nf_target l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H a' T' f' B' PB PT EF Pa s Hon).
Qed.

Let RB : gty_rel Delta Bi Bc rho delta :=
  gty_rel_glue_base _ _ _ _ _ _ _ _ _ _ _ G (proj1 Pa1) (proj1 (proj2 Pa1)) RX
    (fun s Hs => proj1 (gglue_parts_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G WG Pa1 Hs)).

(** The tube's [unglue]. *)
Let Wl1 s : cteq l Bc (Es s) (Ds s) Bc (Es s) (Ds s).
Proof. destruct Wl as (W1 & _); exact (W1 s). Qed.

Let Wu s (Hd : Semantics.sat (Ds s) d) :
  cper Bc (Es s) (Ds s) (ceval (unglue ac Fc gc) (Es s) (Ds s)) (ceval Vc (Es s) (Ds s)).
Proof. destruct Wl as (_ & _ & _ & _ & _ & _ & W7); exact (W7 s Hd). Qed.

Let Gu s (Hd : Semantics.sat (Ds s) d) :
  gl l Bc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Bi) (tm_dsubst s (unglue a1 Fi gi)) (ceval (unglue ac Fc gc) (Es s) (Ds s)).
Proof.
  pose proof (Ev s Hd) as E1.
  pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ (GS s) (gl_eval_stage _ _ _ _ _ _ _ _ s G Gb)
    (TE_refl _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ (tm_eq_ty_refl _ _ _ _ E1)))) (E_sym _ _ _ _ _ E1)) as G1.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (Wl1 s) (cper_sym _ _ _ _ _ (GS s) (Wu s Hd)) G1) as M.
  rewrite Nat.max_id in M; exact M.
Qed.

Let Yu s (Hd : Semantics.sat (Ds s) d) :
  gtie (dctx s Delta) (ty_dsubst s Bi) (tm_dsubst s (unglue a1 Fi gi)) (ceval (unglue ac Fc gc) (Es s) (Ds s)).
Proof.
  pose proof (Ev s Hd) as E1.
  pose proof (gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ (tm_eq_ty_refl _ _ _ _ E1)))) (E_sym _ _ _ _ _ E1)
    (gtie_eval_stage _ _ _ _ _ _ s G Yb)) as Y1.
  exact (gtie_along _ _ _ _ _ _ _ _ (GS s) (gty_rel_dsubst s _ _ _ _ _ G RB) (cper_sym _ _ _ _ _ (GS s) (Wu s Hd)) Y1).
Qed.

(** The premises of the model's [icom_glue]. *)
Let KA s (Hs : Semantics.sat (Ds s) ac) := KF s (proj2 (decide_csubst _ _) Hs).

Let HA s (Hs : Semantics.sat (Ds s) ac) sigma :
  cteq l Ac (cenv_shift sigma (Es s)) (dcomp sigma (Ds s)) Ac (cenv_shift sigma (Es s)) (dcomp sigma (Ds s)) :=
  cteq_fiber_point _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (Point s (proj2 (decide_csubst _ _) Hs)) _ _ _
    (kreach_shift _ _ _ _ _ _ _ (kreach_refl _ _ _)).

Let HK s (Hs : Semantics.sat (Ds s) ac) sigma :
  cper (contractible Ac) (cenv_shift sigma (Es s)) (dcomp sigma (Ds s))
    (ceval (app (snd Fc) Vc) (cenv_shift sigma (Es s)) (dcomp sigma (Ds s)))
    (ceval (app (snd Fc) Vc) (cenv_shift sigma (Es s)) (dcomp sigma (Ds s))) :=
  cper_contr_point _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ (GS s))
    (gep_stage _ _ _ _ _ _ _ _ _ _ _ _ sigma (GS s) (Point s (proj2 (decide_csubst _ _) Hs))).

Let W := icom_wt l c0 c0 a a T0 T0 B0 B0 f0 f0 T T B B r r r' r' rho rho delta G G Hh KB KA HA HK.

Let KW0 : ckan_at l (ty_dshift Bc) (ty_dshift Bc) rho rho delta :=
  ckan_at_dvar _ _ _ _ _ _ G G (KW dvar).

Let Pv : cper (TGlue c0 T0 f0 B0) rho Z (ceval (icom_glue c0 T0 f0 B0 r r' a T B) rho delta)
  (ceval (icom_glue c0 T0 f0 B0 r r' a T B) rho delta) :=
  proj1 (cper_ty1 _ _ _ _ _ _ G) (cper_icom l c0 c0 a a T0 T0 B0 B0 f0 f0 T T B B r r r' r' rho rho delta G G Hh KB KW0 KW KA HA HK).

(** The premises of the model's [icom_glue], as NbeKanGlue.v reads them. *)
Theorem ic_kan_at : ic_kan l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' a a T T B B.
Proof. exact (conj KB (conj KW0 (conj KW (conj KA (conj HA HK))))). Qed.

(** [icom_glue] is glued and tied to its value at the target. *)
Theorem gl_icom_at :
  gl_one l (TGlue c0 T0 f0 B0) rho Z Delta (ty_dsubst1 r2 A') (icom_glue a' T' f' B' r1 r2 (csubst delta a) t b)
    (ceval (icom_glue c0 T0 f0 B0 r r' a T B) rho delta) /\
  gtie Delta (ty_dsubst1 r2 A') (icom_glue a' T' f' B' r1 r2 (csubst delta a) t b)
    (ceval (icom_glue c0 T0 f0 B0 r r' a T B) rho delta).
Proof.
  destruct Wl as (_ & _ & _ & W4 & W5 & _).
  destruct Typed as (Hhi & Ehi).
  pose proof (gl_wglue_at l ac (cor a (ceq r r')) Tc Fc Bc hc Vc gc rho delta Delta Ti Bi Fi hi vi gi
    (gsta l Bc rho delta) (gste l Bc rho delta) (gsta l Tc rho delta) (gste l Tc rho delta)
    (gsta l (equiv Tc Bc) rho delta) (gste l (equiv Tc Bc) rho delta)
    G WG Hhi Hg Eu Ehi DB1 (fun s Hs => proj1 (DT1 s Hs)) DF1 Pa1 Ty RX
    (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS dvar) (GS dvar) G G (ceenv_shift_dvar _ G) (dcomp_id_l _) (ceenv_shift_dvar _ G) (dcomp_id_l _) (W4 dvar))
    W5 Gh Yh Gb Yb Pb Gu Yu W KW KG KT) as (O1 & Y1).
  assert (U : icom_glue a' T' f' B' r1 r2 (csubst delta a) t b = wglue a1 Fi Bi hi vi (csubst delta d) gi).
  { unfold icom_glue; cbv zeta; rewrite Ea; reflexivity. }
  rewrite U.
  pose proof (TE_sym _ _ _ _ QX) as QS.
  pose proof (gl_one_conv _ _ _ _ _ _ _ _ _ _ G O1 QS (Typing.E_refl _ _ _ _ (has_ty_wglue _ _ _ _ _ _ _ _ _ _ WG Hhi (gl_typed _ _ _ _ _ _ _ _ Gb) Hg Eu Ehi))) as O2.
  split.
  - exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_sym _ _ _ _ _ _ _ G G (cteq_point_ty1 _ _ _ _ _ G CAZ)) Pv O2).
  - exact (gtie_ty _ _ _ _ _ QS Y1).
Qed.

End Icom.

(** * Examples *)

(** Over the booleans as the base, [icom_glue] is glued to its value at the target. *)
Example gl_icom_at_bool l c0 T0 f0 rho delta Delta A' r r' a t b T B T' f' B' PB EB PT ET PF EF : cereg rho ->
  decide [] (csubst delta (call c0)) = false ->
  gcom_prem l (TGlue c0 T0 f0 TBool) rho delta Delta A' r r' a t b T B ->
  (forall s, glu l TBool (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l T0 (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PT s) (ET s)) ->
  (forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l (equiv T0 TBool) (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PF s) (EF s)) ->
  ty_eq [] (dshift_ctx Delta) A' (TGlue (csubst (dup delta) c0) T' f' B') ->
  gglue_parts c0 T0 f0 TBool (cenv_shift dshift rho) (dup delta) PB PT EF (dshift_ctx Delta)
    (csubst (dup delta) c0) T' f' B' ->
  (forall s, ckan_at l TBool TBool (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta)) ->
  (forall s, gkan l TBool (cenv_shift s rho) (dcomp s delta)) ->
  gkan_tie TBool rho delta ->
  let Ac := hfiber (ty_dsubst1 r' T0) TBool (equiv_fun (tm_dsubst1 r' f0))
    (com TBool r r' a (unglue c0 f0 T) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B)) in
  (forall s, decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true ->
     ckan_at l (ty_dshift Ac) (ty_dshift Ac) (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta)) ->
  (forall s, decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true ->
     gfiber_parts_kan l (ty_dshift (ty_dsubst1 r' T0)) (ty_dshift TBool) (cenv_shift s rho) (dcomp s delta)) ->
  (forall s, decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true ->
     gkan_tie (ty_dshift Ac) (cenv_shift s rho) (dcomp s delta)) ->
  (forall s, ckan_at l (ty_dshift TBool) (ty_dshift TBool) (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta)) ->
  gkan l (ty_dshift TBool) rho delta -> gkan_tie (ty_dshift TBool) rho delta ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A')
    (icom_glue (csubst (dup delta) c0) T' f' B' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (icom_glue c0 T0 f0 TBool r r' a T B) rho delta).
Proof.
  intros G Hoff H DB DT DF QL Pa KB GK TK Ac KF HP TF KW KG KT.
  exact (proj2 (gl_icom_at l c0 T0 f0 TBool rho delta Delta A' r r' a t b T B G Hoff H T' f' B' PB EB PT ET PF EF
    DB DT DF QL Pa KB GK TK KF HP TF KW KG KT)).
Qed.
