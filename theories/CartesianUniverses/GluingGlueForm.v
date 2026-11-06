(** The semantic formation rule of C4's Glue types (GluingSemantic.v). Under a
    glued substitution off the cofibration, the parts are the total relations
    (GluingTotal.v) of the base at every stage, and of [T] and the equivalence at
    the stages where the cofibration holds; the term naming the equivalence is
    glued there by its semantic judgment, its relation to its computation comes
    from its typing ([genv_tm_tie]), and these give its function's tie and, by
    reification, its normal form ([gequiv_nf]). On the cofibration the type is its
    [T]. Part (n4d6c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingGlue.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, and the parts are relations
    over stages, by the decision of 2026-11-05 in docs/process/decisions.md on
    how gluing supplies a type's reading.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingEquivTy,
    CartesianUniverses.GluingReflect, CartesianUniverses.GluingTeq,
    CartesianUniverses.Presupposition, CartesianInterval.Decision,
    CartesianInterval.Entailment, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.CartesianInterval Require Entailment Instances.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingEquivTy.
From Loquat.CartesianUniverses Require Import GluingReflect GluingTeq Presupposition.
Import ListNotations.

(** * Glued substitutions under a cofibration *)

(** A glued substitution extends to a cofibration that holds at its stage. *)
Lemma genv_cof a phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  decide [] (csubst delta a) = true -> genv (a :: phi) Gamma Delta tau rho delta.
Proof.
  intros (Hs & HG & H) Hd.
  exact (conj (Instances.sat_cons _ _ _ Hs (decide_sound _ _ Hd)) (conj (wf_ctx_cof_weaken _ a _ HG) H)).
Qed.

Lemma gsem_ty_cof a phi Gamma A : wf_ctx phi Gamma -> gsem_ty phi Gamma A -> gsem_ty (a :: phi) Gamma A.
Proof.
  intros HG (l & I); exists l; intros Delta tau rho delta (Hs & _ & H).
  exact (I _ _ _ _ (conj (fun c Hc => Hs c (or_intror Hc)) (conj HG H))).
Qed.

(** * A Glue type's parts *)

(** The total relations of a part at each stage. *)
Definition gsta l A rho delta : stage -> gtype :=
  fun s => gtot l (gels l) A (cenv_shift s rho) (dcomp s delta).
Definition gste l A rho delta : stage -> gterm :=
  fun s => etot l (gels l) A (cenv_shift s rho) (dcomp s delta).

(** A type glued to a closure is in the closure's total relation. *)
Lemma gty_total l A rho rho' delta Gamma X : cereg rho -> cereg rho' -> ceenv rho rho' ->
  gty l A rho delta Gamma X ->
  glu l A rho' delta (gtot l (gels l) A rho' delta) (etot l (gels l) A rho' delta) /\
  gtot l (gels l) A rho' delta Gamma X.
Proof.
  intros Gr Gr' Ee H; destruct (gty_at _ _ _ _ _ _ Gr H) as (P & E & D & Hp).
  pose proof (glu_ext _ _ _ _ _ _ _ _ Gr Gr' Ee (seq_refl _) D) as D'.
  split; [exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ Gr' (ex_intro _ _ (ex_intro _ _ D'))) |].
  exists P, E; exact (conj D' Hp).
Qed.

(** The same at each stage. *)
Lemma gty_stage l A rho delta Gamma X s : cereg rho -> gty l A rho delta Gamma X ->
  glu l A (cenv_shift s rho) (dcomp s delta) (gsta l A rho delta s) (gste l A rho delta s) /\
  gsta l A rho delta s (dctx s Gamma) (ty_dsubst s X).
Proof.
  intros Gr H; destruct (H s) as (P & E & D & Hp).
  split; [exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (cereg_shift s _ Gr) (ex_intro _ _ (ex_intro _ _ D))) |].
  exists P, E; exact (conj D Hp).
Qed.

Section Parts.
  Variables (phi : list cof) (Gamma : list ty) (a : cof) (T : ty) (f : tm) (B : ty) (l : nat).
  Hypothesis Tf : has_ty (a :: phi) Gamma f (equiv T B).
  Hypothesis WF : wf_ty (a :: phi) Gamma (TPi T (ty_ren S B)).
  Hypothesis IT : forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
    gty l T rho delta Delta (ty_subst tau (ty_dsubst delta T)).
  Hypothesis IE : forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
    gty l (equiv T B) rho delta Delta (ty_subst tau (ty_dsubst delta (equiv T B))).
  Hypothesis IF : forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
    exists k, gl k (equiv T B) rho delta Delta (ty_subst tau (ty_dsubst delta (equiv T B)))
      (tm_subst tau (tm_dsubst delta f)) (ceval f rho delta).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Let T' := ty_subst tau (ty_dsubst delta T).
  Let f' := tm_subst tau (tm_dsubst delta f).
  Let B' := ty_subst tau (ty_dsubst delta B).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let Gs s : cereg (cenv_shift s rho) := cereg_shift s _ Gr.
  Let Gi s : cereg (cenv_ren (fun k => k) (cenv_shift s rho)) := cereg_ren _ _ (Gs s).

  (** The substitution at a later stage where the cofibration holds. *)
  Lemma genv_on s : decide [] (csubst (dcomp s delta) a) = true ->
    genv (a :: phi) Gamma (dctx s Delta) (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n)))
      (cenv_ren (fun k => k) (cenv_shift s rho)) (dcomp s delta).
  Proof.
    intros Hd; refine (genv_cof _ _ _ _ _ _ _ (genv_later s (fun k => k) _ _ _ _ _ _ _ Hg (ren_ok_id _) _) Hd).
    exact (wf_ctx_dsubst s _ (proj1 (proj2 (proj2 Hg)))).
  Qed.

  Lemma gglue_on_ty s : decide [] (csubst (dcomp s delta) a) = true ->
    glu l T (cenv_shift s rho) (dcomp s delta) (gsta l T rho delta s) (gste l T rho delta s) /\
    gsta l T rho delta s (dctx s Delta) (ty_dsubst s T').
  Proof.
    intros Hd; pose proof (IT _ _ _ _ (genv_on s Hd)) as H.
    rewrite <- ty_later, ty_ren_id in H.
    exact (gty_total _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) H).
  Qed.

  Lemma gglue_on_equiv s : decide [] (csubst (dcomp s delta) a) = true ->
    glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (gsta l (equiv T B) rho delta s) (gste l (equiv T B) rho delta s).
  Proof.
    intros Hd; pose proof (IE _ _ _ _ (genv_on s Hd)) as H.
    exact (proj1 (gty_total _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) H)).
  Qed.

  (** The term naming the equivalence, at a stage where the cofibration holds: in
      its total relation, its function tied to the closure's, and its normal form. *)
  Lemma gglue_on_fun s : decide [] (csubst (dcomp s delta) a) = true ->
    gste l (equiv T B) rho delta s (dctx s Delta) (ty_dsubst s (equiv T' B')) (tm_dsubst s f')
      (ceval f (cenv_shift s rho) (dcomp s delta)) /\
    gfun_tie T f B (cenv_shift s rho) (dcomp s delta) (dctx s Delta)
      (ty_dsubst s (TPi T' (ty_ren S B'))) (tm_dsubst s (fst f')) /\
    gequiv_nf T f B (cenv_shift s rho) (dcomp s delta) (dctx s Delta)
      (ty_dsubst s (equiv T' B')) (tm_dsubst s f').
  Proof.
    intros Hd; pose proof (genv_on s Hd) as Hg1.
    pose proof (creg_eval f _ (dcomp s delta) (Gs s)) as Rc.
    pose proof (comp_eq_eval f _ _ (dcomp s delta) _ (ceenv_ren_id (cenv_shift s rho)) (seq_refl _)) as Ec.
    assert (Ei : ty_subst tau (ty_dsubst delta (equiv T B)) = equiv T' B')
      by (rewrite ty_dsubst_equiv, ty_subst_equiv; reflexivity).
    destruct (IF _ _ _ _ Hg1) as (k & G).
    rewrite <- ty_later, <- tm_later, ty_ren_id, tm_ren_id, Ei in G.
    pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) Rc Ec G) as G'.
    pose proof (gglue_on_equiv s Hd) as TF.
    pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ (Gs s) Rc TF G') as He.
    pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Tf Hg1) as Hy.
    rewrite <- ty_later, <- tm_later, ty_ren_id, tm_ren_id, Ei in Hy.
    pose proof (gtie_ext _ _ _ _ _ Rc Ec Hy) as Hy'.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tf Hg1) as Pc.
    pose proof (cper_eenv _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) Pc) as Pc1.
    pose proof (cper_ccof _ _ _ _ _ _ _ (Gs s) Rc Rc (ccof_comp_eq _ _ Ec) (ccof_comp_eq _ _ Ec) Pc1) as Pc2.
    split; [exact He | split].
    - split.
      + pose proof (genv_ty_rel _ _ _ _ _ _ _ WF Hg1) as Hr.
        rewrite <- ty_later, ty_ren_id in Hr.
        assert (Ef : ty_subst tau (ty_dsubst delta (TPi T (ty_ren S B))) = TPi T' (ty_ren S B')).
        { rewrite ty_dsubst_fun; cbn [ty_subst]; rewrite ty_subst_up_shift; reflexivity. }
        rewrite Ef in Hr.
        exact (gty_rel_eenv _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) Hr).
      + pose proof (genv_wf_ty _ _ _ _ _ _ Hg1 _ (has_ty_wf_ty _ _ _ _ Tf)) as WX.
        rewrite <- ty_later, ty_ren_id, Ei, ty_dsubst_equiv in WX.
        rewrite ty_dsubst_equiv in Hy'.
        cbn [tm_dsubst]; rewrite ty_dsubst_fun.
        exact (gtie_fst _ _ _ _ _ _ (TE_refl _ _ _ WX) Rc Hy').
    - destruct (cper_crb_self _ _ _ _ (Gs s) Pc2) as (t & Ct).
      exists t; split; [exact Ct |].
      exact (proj2 (glu_grr _ _ _ _ _ _ TF (Gs s)) _ _ _ _ _ _ He G' Hy' Pc2 Ct).
  Qed.

  (** The parts, off the cofibration or on it. *)
  Lemma gglue_at_parts : (forall s, gsta l B rho delta s (dctx s Delta) (ty_dsubst s B')) ->
    gglue_parts a T f B rho delta (gsta l B rho delta) (gsta l T rho delta) (gste l (equiv T B) rho delta)
      Delta (csubst delta a) T' f' B'.
  Proof.
    intros HB; split; [apply Entailment.E_hyp; now left |].
    split; [apply Entailment.E_hyp; now left | split; [exact HB |]].
    intros s Hd; destruct (gglue_on_fun s Hd) as (He & Hf & Hn).
    exact (conj (proj2 (gglue_on_ty s Hd)) (conj He (conj Hf Hn))).
  Qed.
End Parts.

(** * Formation *)

Theorem gsem_W_glue phi Gamma a T f B : wf_ty phi Gamma (TGlue a T f B) ->
  gsem_ty phi Gamma B -> gsem_ty (a :: phi) Gamma T -> gsem_tm (a :: phi) Gamma f (equiv T B) ->
  gsem_ty phi Gamma (TGlue a T f B).
Proof.
  intros HT IB IT If.
  destruct (wf_glue_inv _ _ _ _ _ _ HT) as (WB & WT & Tf).
  pose proof (wf_ty_wf_ctx _ _ _ WB) as HG.
  pose proof (gsem_ty_cof a _ _ _ HG IB) as IB'.
  pose proof (gsem_W_equiv _ _ _ _ WT (wf_ty_cof_cons _ a _ _ WB) IT IB') as IE.
  pose proof (gsem_tm_inst _ _ _ _ IE If) as IF.
  pose proof (equiv_wf _ _ _ _ WT (wf_ty_cof_cons _ a _ _ WB)) as WE.
  destruct (wf_sigma_inv _ _ _ _ WE) as (WF & _).
  destruct IB as (lb & Ib), IT as (lt & It), IE as (le & Ie).
  pose (l := max lb (max lt le)).
  assert (Lb : lb <= l) by (unfold l; lia).
  assert (Lt : lt <= l) by (unfold l; lia).
  assert (Le : le <= l) by (unfold l; lia).
  pose proof (fun Delta tau rho delta H => gty_cumu lt _ _ _ _ _ _ Lt (It Delta tau rho delta H)) as It'.
  pose proof (fun Delta tau rho delta H => gty_cumu le _ _ _ _ _ _ Le (Ie Delta tau rho delta H)) as Ie'.
  apply (gsem_ty_intro _ _ _ l); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HX; cbn [ty_dsubst ty_subst] in HX |- *.
  destruct (decide [] (csubst delta a)) eqn:Hd.
  - (* On the cofibration, the type is its [T]. *)
    pose proof (It' _ _ _ _ (genv_cof _ _ _ _ _ _ _ Hg Hd)) as H.
    destruct (gty_at _ _ _ _ _ _ Gr H) as (P & E & D & Hp).
    exists P, E; split; [exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ Hd D) |].
    refine (proj1 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D Gr) _ _ _ Hp _).
    exact (TE_sym _ _ _ _ (TE_glue_face _ _ _ _ _ _ HX (decide_sound _ _ Hd))).
  - (* Off it, its parts' total relations. *)
    pose proof (gty_cumu lb _ _ _ _ _ _ Lb (Ib _ _ _ _ Hg)) as HB0.
    pose proof (fun s => gty_stage l B rho delta Delta _ s Gr HB0) as HB.
    pose proof (gglue_at_parts _ _ _ _ _ _ _ Tf WF It' Ie' IF _ _ _ _ Hg (fun s => proj2 (HB s))) as Hp.
    eexists; eexists; split.
    + exact (glu_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd (fun s => proj1 (HB s))
        (fun s H => proj1 (gglue_on_ty _ _ _ _ _ It' _ _ _ _ Hg s H))
        (fun s H => gglue_on_equiv _ _ _ _ _ _ Ie' _ _ _ _ Hg s H) (gty_same_refl _) (gtm_same_refl _)).
    + split; [| do 4 eexists; split; [exact (TE_refl _ _ _ HX) | exact Hp]].
      destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HT) Hg) as (k & C).
      destruct (cteq_crbty _ _ _ _ _ _ _ Gr Gr C) as (N & Rn & _).
      destruct (gglue_parts_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hd (fun s => proj1 (HB s))
        (fun s H => proj1 (gglue_on_ty _ _ _ _ _ It' _ _ _ _ Hg s H)) HX Rn Hp) as (S' & s & X & E & Ng).
      subst N; eexists; split; [exact Rn | split; [exact (nt_glue _ _ _ _ _ _ _ _ _ Ng) |]].
      exact (gty_rel_nbety _ _ _ _ _ _ Gr HD (genv_ty_rel _ _ _ _ _ _ _ HT Hg) Rn).
Qed.

(** * Examples *)

(** A Glue type at the false cofibration needs nothing of its equivalence's
    judgment, no substitution reaching it. *)
Example gsem_glue_bot f : has_ty [ceq d0 d1] [] f (equiv TBool TBool) ->
  gsem_ty [] [] (TGlue (ceq d0 d1) TBool f TBool).
Proof.
  intros Tf.
  pose proof (W_bool [] [] (C_nil [])) as WB.
  pose proof (W_bool [ceq d0 d1] [] (C_nil [ceq d0 d1])) as WT.
  apply (gsem_W_glue _ _ _ _ _ _ (W_glue _ _ _ _ _ _ WB WT Tf) (gsem_W_bool _ _) (gsem_W_bool _ _)).
  intros Delta tau rho delta (Hs & _).
  pose proof (entails_nil_eq _ _ (Hs _ (or_introl eq_refl))) as E; discriminate E.
Qed.
