(** The aligned composition at a Glue line ([com_glue], ComGlue.v) in C4's gluing family (Gluing.v):
    the widened tube, glued and tied where [β ∨ ∀z.α] holds, by the tube where [β] holds and by [T]'s
    filler (GluingFillAt.v) where [∀z.α] does; so
    the composition's premises hold of the widened tube ([gcom_prem_widen]), and [com_glue] is glued
    and tied to its value by GluingIcomAt.v's [gl_icom_at] ([gl_com_glue_at]). Part (n4e5f1) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComGlueAt.v (CartesianCircle),
    [rglued_com_glue_tube_at] and [glued_com_glue_eval_at]. Departures: the value of the widened
    tube is moved along the model (NbeKanAlignTube.v's [ics_left] and [ics_right]), since a stage
    where only [∀z.α] holds may reach a later stage where [β] does; and the line at [T] is reached by
    [gcom_prem_conv] from the premises restaged where [∀z.α] holds.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export GluingIcomAt.
From Loquat.CartesianUniverses Require Import NbeKanPiAny NbeKanExt GluingKanGlueOn GluingKanFiber GluingFillAt GluingTieUnglue Presupposition.
Import ListNotations.

(** * The widened tube *)

Section ComGlue.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (H : gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B).

Local Notation a' := (csubst (dup delta) c0).
Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation ci := (csubst delta a).
Local Notation Ac := (TGlue c0 T0 f0 B0).
Local Notation L := (ty_dsubst (dup dshift) T0).

Variables (T' : ty) (f' : tm) (B' : ty).
Hypothesis (QL : ty_eq [] (dshift_ctx Delta) A' (TGlue a' T' f' B')).

Local Notation Fi := (fill T' r1 ci t b).
Local Notation Fc := (fill T0 r a T B).
Local Notation Wi := (tsplit (cshift ci) t (cshift (call a')) Fi).
Local Notation Wc := (tsplit (cshift a) T (cshift (call c0)) Fc).

(** The composition's Kan predicate at the Glue line, and [T]'s at the filler's line, where [∀z.α]
    holds. *)
Hypotheses (KA : forall s, ckan_at l Ac Ac (Es s) (Es s) (Ds s))
  (KL : forall s, Semantics.sat (Ds s) (call c0) -> forall s',
     ckan_at l L L (cenv_shift s' (cenv_shift dshift (Es s))) (cenv_shift s' (cenv_shift dshift (Es s))) (dcomp s' (dup (Ds s))))
  (GKL : forall s, Semantics.sat (Ds s) (call c0) -> forall s',
     gkan l L (cenv_shift s' (cenv_shift dshift (Es s))) (dcomp s' (dup (Ds s))))
  (TKL : forall s, Semantics.sat (Ds s) (call c0) -> gkan_tie L (cenv_shift dshift (Es s)) (dup (Ds s))).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let GD s : cereg (cenv_shift dshift (Es s)) := cereg_shift _ _ (GS s).
Let Hh : ic_hyps l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' a a T T B B := gu_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H.

Let KL0 s (Ha : Semantics.sat (Ds s) (call c0)) : ckan_at l L L (cenv_shift dshift (Es s)) (cenv_shift dshift (Es s)) (dup (Ds s)) :=
  ckan_at_dvar _ _ _ _ _ _ (GD s) (GD s) (KL s Ha dvar).

Let KT s (Ha : Semantics.sat (Ds s) (call c0)) sigma y :
  ckan_at l L L (cenv_shift sigma (Es s)) (cenv_shift sigma (Es s)) (dscons y (dcomp sigma (Ds s))) :=
  ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (GD s)) (cereg_shift _ _ (GD s)) (cereg_shift _ _ (GS s)) (cereg_shift _ _ (GS s))
    (gu_env _ (GS s) sigma y) (gu_env _ (GS s) sigma y) (gu_seq _ sigma y) (KL s Ha (dscons y sigma)).

(** The line is [T'] where [∀z.α] holds. *)
Let Qf tau (Ht : decide [] (csubst (dcomp tau (dup delta)) c0) = true) :
  ty_eq [] (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A') (ty_dsubst tau T').
Proof.
  pose proof (ty_eq_dsubst tau _ _ _ QL) as Q0.
  refine (TE_trans _ _ _ _ _ Q0 (TE_glue_face _ _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ Q0)) _)).
  rewrite csubst_comp; exact (decide_sound _ _ Ht).
Qed.

Let Qx s x (Hc : decide [] (csubst (Ds s) (call c0)) = true) :
  ty_eq [] (dctx s Delta) (ty_dsubst (dscons x s) A') (ty_dsubst (dscons x s) T').
Proof.
  pose proof (Qf (dscons x s) (eq_trans (gu_on _ _ _ _) (decide_call_point _ _ x Hc))) as Q.
  rewrite dctx_dscons_dshift in Q; exact Q.
Qed.

Let Qd s (Hc : decide [] (csubst (Ds s) (call c0)) = true) :
  ty_eq [] (dshift_ctx (dctx s Delta)) (ty_dsubst (dup s) A') (ty_dsubst (dup s) T').
Proof.
  assert (Hd : decide [] (csubst (dcomp (dup s) (dup delta)) c0) = true).
  { rewrite (csubst_seq _ _ _ (seq_point_dup_comp (dvar 0) (dcomp dshift s) (dcomp dshift (Ds s)) delta (seq_sym _ _ (dcomp_assoc _ _ _)))).
    exact (decide_call_at _ _ dshift (dvar 0) Hc). }
  pose proof (Qf (dup s) Hd) as Q.
  assert (Ec : dctx (dup s) (dshift_ctx Delta) = dshift_ctx (dctx s Delta)).
  { rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx s Delta)), !dctx_comp; apply map_ext; intros X; apply ty_dsubst_ext; intros i; reflexivity. }
  rewrite Ec in Q; exact Q.
Qed.

(** The widened composition, typed. *)
Let Hk : kan_ok [] Delta A' r1 r2 (csubst delta (cor a (call c0))) Wi b :=
  kan_ok_conv _ _ _ _ _ _ _ _ (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL))
    (TE_sym _ _ _ _ QL).

Let Ecs s x e : csubst (dscons x s) (cshift (csubst delta e)) = csubst (Ds s) e.
Proof.
  unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros i; unfold dcomp.
  apply dsubst_ext; intros j; reflexivity.
Qed.

Let Wt s x (Hs : Semantics.sat (Ds s) (cor a (call c0))) :
  has_ty [] (dctx s Delta) (tm_dsubst (dscons x s) Wi) (ty_dsubst (dscons x s) A').
Proof.
  destruct Hk as (_ & T1 & _).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ T1 (dscons x s)) as T2; cbn [map cshift_ctx] in T2.
  rewrite dctx_dscons_dshift in T2.
  refine (has_ty_cof_cut _ _ _ _ _ _ T2).
  rewrite Ecs; exact (sat_entails_nil _ _ Hs).
Qed.

Let Rl s x : gty_rel (dctx s Delta) (ty_dsubst (dscons x s) A') Ac (Es s) (dscons x (Ds s)).
Proof.
  pose proof (gty_rel_dsubst (dscons x s) _ _ _ _ _ (cereg_shift dshift _ G) (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as H1.
  rewrite dctx_dscons_dshift in H1.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)) (GS s) (gu_env rho G s _) (gu_seq delta s _) H1).
Qed.

Let finish s x u c :
  gl_one l Ac (Es s) (dscons x (Ds s)) (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  cper Ac (Es s) (dscons x (Ds s)) c (ctube Wc rho delta s x) ->
  gl_one l Ac (Es s) (dscons x (Ds s)) (dctx s Delta) (ty_dsubst (dscons x s) A') u (ctube Wc rho delta s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') u (ctube Wc rho delta s x).
Proof.
  intros Gl Y P; split.
  - exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H s x) P Gl).
  - exact (gtie_along _ _ _ _ _ _ _ _ (GS s) (Rl s x) P Y).
Qed.

(** Where [β] holds, the tube. *)
Let tube_on s x (Ha : Semantics.sat (Ds s) a) :
  gl_one l Ac (Es s) (dscons x (Ds s)) (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) Wi) (ctube Wc rho delta s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) Wi) (ctube Wc rho delta s x).
Proof.
  pose proof (Wt s x (or_introl Ha)) as Tw.
  assert (Ent : entails [] (csubst (dscons x s) (cshift ci))) by (rewrite Ecs; exact (sat_entails_nil _ _ Ha)).
  pose proof (E_split_l _ _ _ _ _ _ _ Tw Ent) as E.
  pose proof (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tw)) as Qz.
  apply (finish s x _ (ctube T rho delta s x)).
  - exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ (GS s) (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Ha) Qz (E_sym _ _ _ _ _ E)).
  - exact (gtie_conv _ _ _ _ _ _ Qz (E_sym _ _ _ _ _ E) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Ha)).
  - exact (cper_sym _ _ _ _ _ (GS s) (ics_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh s x Ha)).
Qed.

(** Where [∀z.α] holds, [T]'s filler. *)
Let tube_fill s x (Ha : Semantics.sat (Ds s) (call c0)) :
  gl_one l Ac (Es s) (dscons x (Ds s)) (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) Wi) (ctube Wc rho delta s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) Wi) (ctube Wc rho delta s x).
Proof.
  pose proof (proj2 (decide_csubst _ _) Ha) as Hc.
  pose proof (Wt s x (or_intror Ha)) as Tw.
  pose proof (gcom_prem_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s)
    (gcom_prem_glue_on l c0 T0 f0 B0 (Es s) (Ds s) (GS s) Hc _ _ _ _ _ _ _ _ _
      (gcom_prem_later l Ac rho delta s Delta A' r r' a t b T B G H (KA s))) (Qd s Hc)) as P3.
  pose proof (ics_fill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh KT s x Ha) as (Pf & _).
  assert (Pv : cper T0 (Es s) (dscons x (Ds s)) (ceval Fc (Es s) (dscons x (Ds s))) (ceval Fc (Es s) (dscons x (Ds s))))
    by exact (proj1 (cper_glue_on _ _ _ _ _ _ _ _ (GS s) (decide_call_point _ _ x Hc)) Pf).
  pose proof (gl_fill_at _ _ _ _ _ _ _ _ _ _ _ _ _ x (GS s) P3 (GKL s Ha) (KL s Ha) Pv) as (P & E & D & He).
  pose proof (gtie_fill_at _ _ _ _ _ _ _ _ _ _ _ _ _ x (GS s) P3 (KL0 s Ha) (TKL s Ha)) as Y.
  assert (Sq : seq (dcomp (dscons x dvar) (dup s)) (dscons x s)) by exact (seq_point_dup_comp _ _ _ _ (seq_sym _ _ (dcomp_id_l _))).
  assert (ET : ty_dsubst1 x (ty_dsubst (dup s) T') = ty_dsubst (dscons x s) T').
  { unfold ty_dsubst1; rewrite ty_dsubst_comp; exact (ty_dsubst_ext _ _ _ Sq). }
  assert (EF : tm_dsubst1 x (fill (ty_dsubst (dup s) T') (dsubst (Ds s) r) (csubst (Ds s) a) (tm_dsubst (dup s) t) (tm_dsubst s b))
      = tm_dsubst (dscons x s) Fi).
  { assert (Ca : csubst (Ds s) a = csubst s ci) by (symmetry; apply csubst_comp).
    rewrite (dsubst_dcomp s delta r), Ca, <- tm_dsubst_fill.
    unfold tm_dsubst1; rewrite tm_dsubst_comp; exact (tm_dsubst_ext _ _ _ Sq). }
  rewrite ET, EF in He, Y.
  pose proof (TE_sym _ _ _ _ (Qx s x Hc)) as Q.
  assert (Ent : entails [] (csubst (dscons x s) (cshift (call a')))).
  { change (call a') with (csubst delta (call c0)); rewrite Ecs; exact (sat_entails_nil _ _ Ha). }
  pose proof (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ Tw Ent)) (Qx s x Hc)) as Eu.
  apply (finish s x _ (ceval Fc (Es s) (dscons x (Ds s)))).
  - refine (gl_one_conv _ _ _ _ _ _ _ _ _ _ (GS s) (ex_intro _ P (ex_intro _ E (conj _ He))) Q Eu).
    exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ (decide_call_point _ _ x Hc) D).
  - exact (gtie_conv _ _ _ _ _ _ Q Eu Y).
  - exact (cper_sym _ _ _ _ _ (GS s) (ics_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh KT s x Ha)).
Qed.

(** The composition's premises hold of the widened tube. *)
Theorem gcom_prem_widen :
  gcom_prem l Ac rho delta Delta A' r r' (cor a (call c0)) Wi b Wc B.
Proof.
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _ (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H) (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H) Hk _ _
    (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H) (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)
    (proj1 (ica_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G Hh KT)) _).
  - intros s x [Ha | Ha]; [exact (proj1 (tube_on s x Ha)) | exact (proj1 (tube_fill s x Ha))].
  - intros s x [Ha | Ha]; [exact (proj2 (tube_on s x Ha)) | exact (proj2 (tube_fill s x Ha))].
  - exact (ckan_at_dvar _ _ _ _ _ _ G G (KA dvar)).
Qed.

(** * The aligned composition *)

Local Notation Tc := (ty_dsubst1 r' T0).
Local Notation Bc := (ty_dsubst1 r' B0).
Local Notation Fn := (tm_dsubst1 r' f0).
Local Notation Vc := (com B0 r r' (cor a (call c0)) (unglue c0 f0 Wc) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B)).
Local Notation Fib := (hfiber Tc Bc (equiv_fun Fn) Vc).

Variables (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype) (ET : stage -> gterm)
  (PF : stage -> gtype) (EF : stage -> gterm).
Hypotheses (DB : forall s, glu l B0 (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l T0 (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PF s) (EF s))
  (Pa : gglue_parts c0 T0 f0 B0 (cenv_shift dshift rho) (dup delta) PB PT EF (dshift_ctx Delta) a' T' f' B')
  (KB : forall s, ckan_at l B0 B0 (Es s) (Es s) (Ds s))
  (GK : forall s, gkan l B0 (Es s) (Ds s))
  (TK : gkan_tie B0 rho delta)
  (KF : forall s, decide [] (csubst (Ds s) (csubst1 r' c0)) = true -> ckan_at l (ty_dshift Fib) (ty_dshift Fib) (Es s) (Es s) (Ds s))
  (HP : forall s, decide [] (csubst (Ds s) (csubst1 r' c0)) = true -> gfiber_parts_kan l (ty_dshift Tc) (ty_dshift Bc) (Es s) (Ds s))
  (TF : forall s, decide [] (csubst (Ds s) (csubst1 r' c0)) = true -> gkan_tie (ty_dshift Fib) (Es s) (Ds s))
  (KW : forall s, ckan_at l (ty_dshift Bc) (ty_dshift Bc) (Es s) (Es s) (Ds s))
  (KG : gkan l (ty_dshift Bc) rho delta) (KX : gkan_tie (ty_dshift Bc) rho delta).

(** [com_glue] is glued and tied to its value at the target. *)
Theorem gl_com_glue_at :
  gl_one l Ac rho (dscons r2 delta) Delta (ty_dsubst1 r2 A') (com_glue a' T' f' B' r1 r2 ci t b)
    (ceval (com_glue c0 T0 f0 B0 r r' a T B) rho delta) /\
  gtie Delta (ty_dsubst1 r2 A') (com_glue a' T' f' B' r1 r2 ci t b)
    (ceval (com_glue c0 T0 f0 B0 r r' a T B) rho delta).
Proof.
  exact (gl_icom_at l c0 T0 f0 B0 rho delta Delta A' r r' (cor a (call c0)) Wi b Wc B G Hoff gcom_prem_widen
    T' f' B' PB EB PT ET PF EF DB DT DF QL Pa KB GK TK KF HP TF KW KG KX).
Qed.

(** The premises of the model's [icom_glue] at the widened tube. *)
Theorem ic_kan_com_glue :
  ic_kan l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' (cor a (call c0)) (cor a (call c0)) Wc Wc B B.
Proof.
  exact (ic_kan_at l c0 T0 f0 B0 rho delta Delta A' r r' (cor a (call c0)) Wi b Wc B G Hoff gcom_prem_widen
    T' f' B' PB EB PT ET PF EF DB DT DF QL Pa KB GK TK KF KW).
Qed.

End ComGlue.

(** * Examples *)

(** Over the booleans as the fiber's part, the widened tube's premises hold. *)
Example gcom_prem_widen_bool l c0 f0 B0 rho delta Delta A' r r' a t b T B T' f' B' : cereg rho ->
  decide [] (csubst delta (call c0)) = false ->
  gcom_prem l (TGlue c0 TBool f0 B0) rho delta Delta A' r r' a t b T B ->
  ty_eq [] (dshift_ctx Delta) A' (TGlue (csubst (dup delta) c0) T' f' B') ->
  (forall s, ckan_at l (TGlue c0 TBool f0 B0) (TGlue c0 TBool f0 B0) (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta)) ->
  (forall s, Semantics.sat (dcomp s delta) (call c0) -> forall s',
     ckan_at l (ty_dsubst (dup dshift) TBool) (ty_dsubst (dup dshift) TBool)
       (cenv_shift s' (cenv_shift dshift (cenv_shift s rho))) (cenv_shift s' (cenv_shift dshift (cenv_shift s rho)))
       (dcomp s' (dup (dcomp s delta)))) ->
  (forall s, Semantics.sat (dcomp s delta) (call c0) -> forall s',
     gkan l (ty_dsubst (dup dshift) TBool) (cenv_shift s' (cenv_shift dshift (cenv_shift s rho))) (dcomp s' (dup (dcomp s delta)))) ->
  (forall s, Semantics.sat (dcomp s delta) (call c0) ->
     gkan_tie (ty_dsubst (dup dshift) TBool) (cenv_shift dshift (cenv_shift s rho)) (dup (dcomp s delta))) ->
  gcom_prem l (TGlue c0 TBool f0 B0) rho delta Delta A' r r' (cor a (call c0))
    (tsplit (cshift (csubst delta a)) t (cshift (call (csubst (dup delta) c0)))
       (fill T' (dsubst delta r) (csubst delta a) t b)) b
    (tsplit (cshift a) T (cshift (call c0)) (fill TBool r a T B)) B.
Proof. intros G Hoff H QL KA KL GKL TKL; exact (gcom_prem_widen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H _ _ _ QL KA KL GKL TKL). Qed.
