(** A Glue line off its cofibration in C4's gluing family (Gluing.v): the parts of its generic
    instance ([gglue_line_parts]), the relation of their base to the closure's
    ([gty_rel_glue_base], [gu_rel]), and the model's premises of composition at the line
    ([gu_hyps]). Part of (n4e5b) of C4's Norm (docs/plans/c4-norm.md), with
    GluingKanGlueUnglue.v.

    Source: Written here, following C3's GluingComAtUnglue.v (CartesianCircle), whose
    [glued_com_unglue_at] reads the line from the type's shape. Departures: a line's instance is
    glued to its closure, so its parts are the clause's at the generic stage, and every other
    stage goes through the closure. A clause does not relate its base to the closure's, and a
    derivation between Glue types says nothing of their bases where the cofibration holds, so
    there the base's relation comes from the codomain of the equivalence's function
    ([gfun_tie], read by [gglue_parts_fun]), at a reflected variable.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision FacesCanon.
From Loquat.CartesianUniverses Require Export GluingKanAt.
From Loquat.CartesianUniverses Require Import GluingReflectVar GluingTieGlue GluingUnglue NbeKanGlueEl NbeSemComplete Presupposition.
Import ListNotations.

(** * The base's relation to its closure *)

Lemma gty_rel_glue_base Gamma a' T' f' B' a T f B rho delta : cereg rho ->
  entails [a'] (csubst delta a) -> entails [csubst delta a] a' ->
  gty_rel Gamma (TGlue a' T' f' B') (TGlue a T f B) rho delta ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     gty_rel (dctx s Gamma) (ty_dsubst s (TPi T' (ty_ren S B'))) (TPi T (ty_ren S B)) (cenv_shift s rho) (dcomp s delta)) ->
  gty_rel Gamma B' B rho delta.
Proof.
  intros Gr Ha1 Ha2 Hr Hon tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  destruct (decide [] (csubst (dcomp tau delta) a)) eqn:Hs.
  - (* Where the cofibration holds, the codomain of the equivalence's function. *)
    assert (H0 : ren_ok xi (dctx dvar (dctx tau Gamma)) Delta) by (rewrite dctx_id; exact Hxi).
    destruct (Hon tau Hs dvar xi Delta H0 HD) as (k & C).
    rewrite ty_dsubst_id in C; cbn [ty_dsubst ty_ren] in C.
    pose proof (cereg_ren xi _ (cereg_shift dvar _ (cereg_shift tau _ Gr))) as Gx.
    pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as Gx0.
    destruct (cteq_pi_fam _ _ _ _ _ _ _ _ _ (fun n => n) dvar GE Gx C) as (Cd & _).
    pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ GE)) as GE0.
    pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gx)) as Gx1.
    pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE0 GE0 GE GE (ceenv_ren_id_shift _ GE) (dcomp_id_l _)
      (ceenv_ren_id_shift _ GE) (dcomp_id_l _) (cteq_refl _ _ _ _ _ _ _ GE0 Gx1 Cd)) as Cs.
    pose proof (cper_creflect _ _ _ _ _ GE (nterm_var 0) Cs) as Pa.
    pose proof (proj1 (cper_reg _ _ _ _ _ Pa)) as Ra.
    pose proof (cteq_pi_parts _ _ _ _ _ _ _ _ _ GE Gx C _ _ Pa) as CP.
    rewrite ty_dsubst_ren, ty_ren_comp in CP.
    exists k; apply (proj2 (cteq_ty_ren_l _ _ _ _ _ _ _ _ GE Gx0)).
    pose proof (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra GE) (cereg_ccons _ _ Ra Gx)) CP) as C1.
    pose proof (proj1 (cteq_ty_ren_l _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra GE) (fun n => Gx n)) C1) as C2.
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (fun n => GE _) Gx (fun n => GE _) Gx0 (fun n => comp_eq_refl _) (seq_refl _)
      (ceenv_ren _ _ _ (ceenv_shift_dvar _ (cereg_shift tau _ Gr))) (dcomp_id_l _) C2).
  - (* Elsewhere the clause of the base. *)
    destruct (Hr tau xi Delta Hxi HD) as (k & R & D); exists k.
    cbn [ty_dsubst ty_ren] in D.
    assert (Hl : decide [] (csubst dvar (csubst tau a')) = false).
    { rewrite csubst_id, (decide_agree _ _ (entails1_csubst tau _ _ Ha1) (entails1_csubst tau _ _ Ha2)).
      unfold dcomp in Hs; rewrite <- csubst_comp in Hs; exact Hs. }
    pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as Gx0.
    destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hs D) as (_ & HB & _).
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift dvar _ GE) (cereg_shift dvar _ Gx0) GE Gx0 (ceenv_shift_dvar _ GE)
      (dcomp_id_l _) (ceenv_shift_dvar _ Gx0) (dcomp_id_l _) (HB dvar)).
Qed.

(** * The line's parts *)

Section Line.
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

Lemma gu_off : decide [] (csubst Dg c0) = false.
Proof. rewrite decide_call_generic in Hoff; exact Hoff. Qed.

Theorem gglue_line_parts : exists a' T' f' B' PB EB PT ET PF EF,
  (forall s, glu l B0 (cenv_shift s Eg) (dcomp s Dg) (PB s) (EB s)) /\
  (forall s, decide [] (csubst (dcomp s Dg) c0) = true -> glu l T0 (cenv_shift s Eg) (dcomp s Dg) (PT s) (ET s)) /\
  (forall s, decide [] (csubst (dcomp s Dg) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s Eg) (dcomp s Dg) (PF s) (EF s)) /\
  ty_eq [] Gg A' (TGlue a' T' f' B') /\ gglue_parts c0 T0 f0 B0 Eg Dg PB PT EF Gg a' T' f' B'.
Proof.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P & E & D & Hp).
  rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
  destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D) as [[Hon _] | [_ (PB & EB & PT & ET & PF & EF & DB & DT & DF & SP & _)]].
  - assert (E0 : true = false) by exact (eq_trans (eq_sym Hon) gu_off); discriminate.
  - destruct (proj1 (SP _ _) Hp) as (_ & a' & T' & f' & B' & Q & Ps).
    exists a', T', f', B', PB, EB, PT, ET, PF, EF; exact (conj DB (conj DT (conj DF (conj Q Ps)))).
Qed.

Variables (a' : cof) (T' : ty) (f' : tm) (B' : ty) (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype)
  (ET : stage -> gterm) (PF : stage -> gtype) (EF : stage -> gterm).
Hypotheses (DB : forall s, glu l B0 (cenv_shift s Eg) (dcomp s Dg) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (dcomp s Dg) c0) = true -> glu l T0 (cenv_shift s Eg) (dcomp s Dg) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (dcomp s Dg) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s Eg) (dcomp s Dg) (PF s) (EF s))
  (QL : ty_eq [] Gg A' (TGlue a' T' f' B'))
  (Pa : gglue_parts c0 T0 f0 B0 Eg Dg PB PT EF Gg a' T' f' B').

(** * The model *)

Lemma gu_env s x : ceenv (cenv_shift (dscons x s) Eg) (Es s).
Proof. exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (fun k => comp_eq_refl _)). Qed.

Lemma gu_seq s x : seq (dcomp (dscons x s) Dg) (Dp s x).
Proof.
  intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

Lemma gu_on s x : decide [] (csubst (dcomp (dscons x s) Dg) c0) = decide [] (csubst (Dp s x) c0).
Proof. f_equal; apply csubst_ext, gu_seq. Qed.

(** The clauses of the generic stage's derivation. *)
Lemma gu_gen : (forall s, cteq l B0 (cenv_shift s Eg) (dcomp s Dg) B0 (cenv_shift s Eg) (dcomp s Dg)) /\
  (forall s, decide [] (csubst (dcomp s Dg) c0) = true ->
     cper (equiv T0 B0) (cenv_shift s Eg) (dcomp s Dg) (ceval f0 (cenv_shift s Eg) (dcomp s Dg))
       (ceval f0 (cenv_shift s Eg) (dcomp s Dg))).
Proof.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & M & _).
  destruct (M dshift (dvar 0)) as (R & D).
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ gu_off gu_off D) as (_ & HB & HE).
  split; [exact HB |].
  intros s Hs; destruct (HE s Hs) as (RE & DE & Rf); exists l, RE; split; [exact DE | exact Rf].
Qed.

Theorem gu_hyps : ic_hyps l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' a a T T B B.
Proof.
  destruct gu_gen as (HB & HE).
  refine (conj (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) (conj _ (conj (fun _ _ => eq_refl) _))).
  - intros s x; pose proof (cereg_shift (dscons x s) _ GE) as Gx.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gx Gx (cereg_shift s _ G) (cereg_shift s _ G) (gu_env s x) (gu_seq s x) (gu_env s x) (gu_seq s x) (HB _)).
  - intros s x Hd; rewrite <- gu_on in Hd.
    pose proof (cereg_shift (dscons x s) _ GE) as Gx; pose proof (cereg_shift s _ G) as Gs.
    pose proof (cper_eenv _ _ _ _ _ _ _ Gx Gs (gu_env s x) (gu_seq s x) (HE _ Hd)) as P.
    pose proof (comp_eq_eval f0 _ _ _ _ (gu_env s x) (gu_seq s x)) as Ec.
    exact (cper_l_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) Ec (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) Ec P)).
Qed.

(** * The base's relation *)

Theorem gu_rel : gty_rel Gg B' B0 Eg Dg.
Proof.
  pose proof Pa as (H1 & H2 & _).
  refine (gty_rel_glue_base _ _ _ _ _ _ _ _ _ _ _ GE H1 H2 (gty_rel_conv _ _ _ _ _ _ GE QL (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) _).
  intros s Hs; exact (proj1 (gglue_parts_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s GE (proj2 (ty_eq_wf_ty _ _ _ _ QL)) Pa Hs)).
Qed.

End Line.

(** * Examples *)

(** The generic instance of a line of Glue types of booleans is a Glue type. *)
Example gglue_line_parts_bool l c0 f0 rho delta Delta A' r r' a t b T B :
  decide [] (csubst delta (call c0)) = false ->
  gcom_prem l (TGlue c0 TBool f0 TBool) rho delta Delta A' r r' a t b T B ->
  exists a' T' f' B', ty_eq [] (dshift_ctx Delta) A' (TGlue a' T' f' B').
Proof.
  intros Hoff H.
  destruct (gglue_line_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoff H)
    as (a' & T' & f' & B' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _).
  exists a', T', f', B'; exact Q.
Qed.
