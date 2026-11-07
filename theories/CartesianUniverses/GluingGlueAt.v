(** What the semantic rules of C4's Glue types share (GluingSemantic.v): a glued
    substitution under a cofibration that holds at its stage, the total relations
    (GluingTotal.v) of a Glue type's parts at each stage, and the clause's parts at
    one closure ([gglue_given], [gglue_at_parts], [gglue_given_clause]). The term
    naming the equivalence, glued, gives its function's tie and, by reification,
    its normal form ([gequiv_nf]). GluingGlueGenv.v supplies these parts at a glued
    substitution. Part (n4d6c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingGlue.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, and the parts are relations
    over stages, by the decision of 2026-11-05 in docs/process/decisions.md on
    how gluing supplies a type's reading.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Entailment Instances.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingEquivTy.
From Loquat.CartesianUniverses Require Import GluingReflect GluingTeq.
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

(** * The parts at one closure *)

(** What a Glue type's clause reads of its parts at one closure: at each later stage where the
    cofibration holds, the part and the equivalence's type glued, the term naming the equivalence glued
    at some level, tied to its value, related to itself in the model, and its type related to the
    closure's. *)
Record gglue_given (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage)
    (Delta : list ty) (T' : ty) (f' : tm) (B' : ty) : Prop := {
  gv_ty : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gty l T (cenv_shift s rho) (dcomp s delta) (dctx s Delta) (ty_dsubst s T');
  gv_equiv : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gty l (equiv T B) (cenv_shift s rho) (dcomp s delta) (dctx s Delta) (ty_dsubst s (equiv T' B'));
  gv_fun : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    exists k, gl k (equiv T B) (cenv_shift s rho) (dcomp s delta) (dctx s Delta) (ty_dsubst s (equiv T' B'))
      (tm_dsubst s f') (ceval f (cenv_shift s rho) (dcomp s delta));
  gv_tie : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gtie (dctx s Delta) (ty_dsubst s (equiv T' B')) (tm_dsubst s f') (ceval f (cenv_shift s rho) (dcomp s delta));
  gv_per : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    cper (equiv T B) (cenv_shift s rho) (dcomp s delta) (ceval f (cenv_shift s rho) (dcomp s delta))
      (ceval f (cenv_shift s rho) (dcomp s delta));
  gv_rel : forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gty_rel (dctx s Delta) (ty_dsubst s (equiv T' B')) (equiv T B) (cenv_shift s rho) (dcomp s delta)
}.

Section Given.
  Variables (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage)
    (Delta : list ty) (T' : ty) (f' : tm) (B' : ty).
  Hypotheses (Gr : cereg rho) (Hv : gglue_given l a T f B rho delta Delta T' f' B').

  Let Gs s : cereg (cenv_shift s rho) := cereg_shift s _ Gr.

  Lemma gglue_on_ty s : decide [] (csubst (dcomp s delta) a) = true ->
    glu l T (cenv_shift s rho) (dcomp s delta) (gsta l T rho delta s) (gste l T rho delta s) /\
    gsta l T rho delta s (dctx s Delta) (ty_dsubst s T').
  Proof.
    intros Hd; exact (gty_total _ _ _ _ _ _ _ (Gs s) (Gs s) (ceenv_refl _) (gv_ty _ _ _ _ _ _ _ _ _ _ _ Hv s Hd)).
  Qed.

  Lemma gglue_on_equiv s : decide [] (csubst (dcomp s delta) a) = true ->
    glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (gsta l (equiv T B) rho delta s) (gste l (equiv T B) rho delta s).
  Proof.
    intros Hd; exact (proj1 (gty_total _ _ _ _ _ _ _ (Gs s) (Gs s) (ceenv_refl _) (gv_equiv _ _ _ _ _ _ _ _ _ _ _ Hv s Hd))).
  Qed.

  (** The term naming the equivalence, at a stage where the cofibration holds: in
      its total relation, tied to the closure's, and its normal form. *)
  Lemma gglue_on_fun s : decide [] (csubst (dcomp s delta) a) = true ->
    gste l (equiv T B) rho delta s (dctx s Delta) (ty_dsubst s (equiv T' B')) (tm_dsubst s f')
      (ceval f (cenv_shift s rho) (dcomp s delta)) /\
    gequiv_tie T f B (cenv_shift s rho) (dcomp s delta) (dctx s Delta)
      (ty_dsubst s (equiv T' B')) (tm_dsubst s f') /\
    gequiv_nf T f B (cenv_shift s rho) (dcomp s delta) (dctx s Delta)
      (ty_dsubst s (equiv T' B')) (tm_dsubst s f').
  Proof.
    intros Hd; pose proof (creg_eval f _ (dcomp s delta) (Gs s)) as Rc.
    destruct (gv_fun _ _ _ _ _ _ _ _ _ _ _ Hv s Hd) as (k & G').
    pose proof (gglue_on_equiv s Hd) as TF.
    pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ (Gs s) Rc TF G') as He.
    pose proof (gv_tie _ _ _ _ _ _ _ _ _ _ _ Hv s Hd) as Hy'.
    pose proof (gv_per _ _ _ _ _ _ _ _ _ _ _ Hv s Hd) as Pc2.
    split; [exact He | split].
    - split; [exact (gv_rel _ _ _ _ _ _ _ _ _ _ _ Hv s Hd) | exact Hy'].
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

  (** The type's clause at the closure, from its base's judgment: the parts' relations at each stage,
      the parts, and off the cofibration the clause they make. *)
  Lemma gglue_given_clause : gty l B rho delta Delta B' ->
    (forall s, glu l B (cenv_shift s rho) (dcomp s delta) (gsta l B rho delta s) (gste l B rho delta s)) /\
    (forall s, decide [] (csubst (dcomp s delta) a) = true ->
       glu l T (cenv_shift s rho) (dcomp s delta) (gsta l T rho delta s) (gste l T rho delta s)) /\
    (forall s, decide [] (csubst (dcomp s delta) a) = true ->
       glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (gsta l (equiv T B) rho delta s) (gste l (equiv T B) rho delta s)) /\
    gglue_parts a T f B rho delta (gsta l B rho delta) (gsta l T rho delta) (gste l (equiv T B) rho delta)
      Delta (csubst delta a) T' f' B' /\
    (decide [] (csubst delta a) = false ->
     glu l (TGlue a T f B) rho delta
       (gglue_ty a T f B rho delta (gsta l B rho delta) (gsta l T rho delta) (gste l (equiv T B) rho delta))
       (gglue_tm a T f B rho delta (gsta l B rho delta) (gste l B rho delta) (gsta l T rho delta) (gste l (equiv T B) rho delta))).
  Proof.
    intros IB; pose proof (fun s => gty_stage l B rho delta Delta _ s Gr IB) as HB.
    pose proof (fun s => proj1 (HB s)) as DB.
    pose proof (fun s H => proj1 (gglue_on_ty s H)) as DT.
    split; [exact DB | split; [exact DT | split; [exact gglue_on_equiv | split]]].
    - exact (gglue_at_parts (fun s => proj2 (HB s))).
    - intros Hd; exact (glu_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd DB DT gglue_on_equiv (gty_same_refl _) (gtm_same_refl _)).
  Qed.
End Given.
