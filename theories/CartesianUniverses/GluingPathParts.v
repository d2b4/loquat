(** A path type's parts in C4's gluing family (Gluing.v), at a glued
    substitution (GluingEnv.v): a glued substitution extends to a line's context
    at any dimension ([genv_line]), and the total relations of the line, as Π's
    and Σ's in GluingPiParts.v, hold the instance's parts, whose reading comes
    from the line's and the endpoints' ([gpath_at_intro]). Part (n4d5) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPaths.v (CartesianCircle).
    Departure: a type's clause holds its reading, which C3's relation does not.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPiParts,
    CartesianUniverses.ContextLaws, CartesianUniverses.CtxConv,
    CartesianUniverses.Functionality, CartesianUniverses.GluingInversion,
    CartesianUniverses.GluingParts, CartesianUniverses.GluingReflect,
    CartesianUniverses.GluingTeq, CartesianUniverses.GluingTotal,
    CartesianUniverses.Inversion, CartesianUniverses.NbeCsemSubst,
    CartesianUniverses.NbePathEnds, CartesianUniverses.NbeRbPath,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSemPath,
    CartesianUniverses.Substitution, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export GluingPiParts.
From Loquat.CartesianUniverses Require Import ContextLaws CtxConv Functionality GluingInversion GluingParts GluingReflect
  GluingTeq GluingTotal Inversion NbeCsemSubst NbePathEnds NbeRbPath NbeSemDsubst NbeSemPath Substitution SubstLaws SyntaxLaws.
Import ListNotations.

(** * Under the binder of a dimension *)

(** A closure related to one at a substitution of dimensions. *)
Lemma cteq_dsubst_r k A rho delta B zeta rho' delta' : cereg rho -> cereg rho' ->
  cteq k A rho delta B rho' (dcomp delta' zeta) -> cteq k A rho delta (ty_dsubst zeta B) rho' delta'.
Proof.
  intros G G' C.
  rewrite <- (ty_dsubst_id A).
  apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G')).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G' G G' (ceenv_refl _) (fun n => eq_refl) (ceenv_refl _) (seq_refl _) C).
Qed.

Theorem genv_line r phi Gamma Delta tau rho delta :
  genv phi Gamma Delta tau rho delta ->
  genv (cshift_ctx phi) (dshift_ctx Gamma) Delta tau rho (dscons r delta).
Proof.
  intros Hg; pose proof Hg as (Hs & HG & HD & Gr & Hp & H).
  pose proof (seq_sym _ _ (dshift_seq r delta)) as Q.
  split; [exact (Instances.sat_shift _ r _ Hs) |].
  split; [exact (wf_ctx_dshift _ _ HG) | split; [exact HD | split; [exact Gr | split]]].
  - refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (csub_per_dlift _ _ _ _ _ _ r Gr Gr Hp)); intros n; reflexivity.
  - intros n B Hn; apply in_ctx_dshift_inv in Hn as (A & HA & ->).
    destruct (H n A HA) as (Hy & l & Hl).
    rewrite ty_dsubst_dscons_dshift; split; [exact Hy |].
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG HA)) Hg) as (k & C).
    exists (max l k).
    refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr
      (cteq_dsubst_r _ _ _ _ _ dshift rho (dscons r delta) Gr Gr
        (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gr Gr Gr Gr (ceenv_refl _) (seq_refl _) (ceenv_refl _) Q C)) _ Hl).
    exact (proj2 (cper_ty_dsubst _ _ _ _ _ _ Gr) (cper_eenv _ _ _ _ _ _ _ Gr Gr (ceenv_refl _) Q (genv_cper _ _ _ _ _ _ _ _ HA Hg))).
Qed.

(** A line's body, at an instance under the fresh dimension. *)
Lemma genv_line_has_ty phi Gamma Delta tau rho delta t A : genv phi Gamma Delta tau rho delta ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  has_ty (cshift_ctx []) (dshift_ctx Delta) (tm_subst (dlift tau) (tm_dsubst (dup delta) t))
    (ty_subst (dlift tau) (ty_dsubst (dup delta) A)).
Proof.
  intros Hg Ht; pose proof Hg as (Hs & _ & HD & _).
  pose proof (has_ty_inst _ _ _ _ _ Ht (Instances.sat_up _ _ Hs)) as H.
  rewrite <- dshift_ctx_dsubst in H.
  exact (has_ty_subst _ _ _ _ _ _ H (subst_ok_dshift _ _ _ _ (genv_ok _ _ _ _ _ _ Hg)) (wf_ctx_dshift _ _ HD)).
Qed.

(** A line's instance, at a later stage and renaming. *)
Lemma ty_line_later r sigma xi tau delta A :
  ty_ren xi (ty_dsubst (dscons r sigma) (ty_subst (dlift tau) (ty_dsubst (dup delta) A))) =
  ty_subst (fun n => tm_ren xi (tm_dsubst sigma (tau n))) (ty_dsubst (dscons r (dcomp sigma delta)) A).
Proof.
  rewrite ty_later.
  rewrite (ty_dsubst_ext A _ (dscons r (dcomp sigma delta)))
    by (intros [| n]; [reflexivity | cbn; unfold dcomp; cbn; destruct (delta n); reflexivity]).
  apply ty_subst_ext; intros n; unfold dlift; rewrite tm_dsubst_dscons_dshift; reflexivity.
Qed.

(** A line's body's instance, likewise, and under the fresh dimension. *)
Lemma tm_line_later r sigma xi tau delta t :
  tm_ren xi (tm_dsubst (dscons r sigma) (tm_subst (dlift tau) (tm_dsubst (dup delta) t))) =
  tm_subst (fun n => tm_ren xi (tm_dsubst sigma (tau n))) (tm_dsubst (dscons r (dcomp sigma delta)) t).
Proof.
  rewrite tm_later.
  rewrite (tm_dsubst_ext t _ (dscons r (dcomp sigma delta)))
    by (intros [| n]; [reflexivity | cbn; unfold dcomp; cbn; destruct (delta n); reflexivity]).
  apply tm_subst_ext; intros n; unfold dlift; rewrite tm_dsubst_dscons_dshift; reflexivity.
Qed.

Lemma tm_dsubst_dscons_shift t : tm_dsubst (dscons (dvar 0) dshift) t = t.
Proof. rewrite (tm_dsubst_ext t _ dvar) by (intros [| n]; reflexivity); apply tm_dsubst_id. Qed.

(** * A path type's parts *)

(** The total relations of the line at a level. *)
Definition gpl l A rho delta : stage -> dim -> gtype :=
  fun s r => gtot l (gels l) A (cenv_shift s rho) (dscons r (dcomp s delta)).
Definition gel l A rho delta : stage -> dim -> gterm :=
  fun s r => etot l (gels l) A (cenv_shift s rho) (dscons r (dcomp s delta)).

Lemma gpath_total l A a0 a1 rho delta k P E : cereg rho -> k <= l -> glu k (TPath A a0 a1) rho delta P E ->
  forall s r, glu l A (cenv_shift s rho) (dscons r (dcomp s delta)) (gpl l A rho delta s r) (gel l A rho delta s r).
Proof.
  intros Gr Hk D s r.
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D) as (PA & EA & DA & _).
  exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (cereg_shift _ _ Gr)
    (ex_intro _ _ (ex_intro _ _ (glu_cumu k _ _ _ _ _ _ Hk (DA s r))))).
Qed.

(** What formation gives at a glued substitution, at the total relations of the
    line: the line's derivations, the instance's parts in them, its reading, and
    its endpoints' normal forms. *)
Definition gpath_at (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (l : nat) : Prop :=
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    (forall s r, glu l A (cenv_shift s rho) (dscons r (dcomp s delta)) (gpl l A rho delta s r) (gel l A rho delta s r)) /\
    gpath_parts a0 a1 rho delta (gpl l A rho delta) (gel l A rho delta) Delta
      (ty_subst (dlift tau) (ty_dsubst (dup delta) A)) (tm_subst tau (tm_dsubst delta a0)) (tm_subst tau (tm_dsubst delta a1)) /\
    tyof (TPath A a0 a1) rho delta Delta (ty_subst tau (ty_dsubst delta (TPath A a0 a1))) /\
    forall b, exists n, crb A rho (dscons (dend b) delta) (ceval (tend b a0 a1) rho delta) n /\
      nf_of Delta (ty_dsubst1 (dend b) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
        (tm_subst tau (tm_dsubst delta (tend b a0 a1))) n.

(** From the line's judgment and the endpoints glued at the line. *)
Lemma gpath_at_intro phi Gamma A a0 a1 : wf_ty phi Gamma (TPath A a0 a1) ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  (forall b Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
     exists l, gl l A rho (dscons (dend b) delta) Delta (ty_subst tau (ty_dsubst (dscons (dend b) delta) A))
       (tm_subst tau (tm_dsubst delta (tend b a0 a1))) (ceval (tend b a0 a1) rho delta)) ->
  exists l, gpath_at phi Gamma A a0 a1 l.
Proof.
  intros HT (la & IA) Hend.
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ HT)) as (k & Hk).
  destruct (wf_path_inv _ _ _ _ _ HT) as (_ & T0 & T1).
  assert (Te : forall b, has_ty phi Gamma (tend b a0 a1) (ty_dsubst1 (dend b) A)) by (intros [|]; assumption).
  exists (max k la); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (Hk _ _ _ _ Hg) as C; pose proof C as (R & Dk).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ Dk Gr Gr) as (P0 & E0 & D0).
  pose proof (gpath_total (max k la) _ _ _ _ _ _ _ _ Gr (Nat.le_max_l _ _) D0) as TA.
  pose proof (fun s => cereg_shift s _ Gr) as Gs.
  (* The line, at every stage and dimension. *)
  assert (HL : forall sigma r, gpl (max k la) A rho delta sigma r (dctx sigma Delta)
      (ty_dsubst (dscons r sigma) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))).
  { intros sigma r.
    pose proof (genv_line r _ _ _ _ _ _ (genv_stage sigma _ _ _ _ _ _ Hg)) as Hl.
    destruct (gty_at _ _ _ _ _ _ (cereg_ren _ _ (Gs sigma)) (gty_cumu la _ _ _ _ _ _ (Nat.le_max_r k la) (IA _ _ _ _ Hl))) as (P & E & D & Hp).
    rewrite <- ty_line_later, ty_ren_id in Hp.
    exists P, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ (cereg_ren _ _ (Gs sigma)) (Gs sigma) (ceenv_ren_id _) (seq_refl _) D) | exact Hp]. }
  (* An endpoint, in the line's relation at its end, and its normal form. *)
  assert (Hb : forall b, gel (max k la) A rho delta dvar (dend b) Delta
      (ty_dsubst1 (dend b) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
      (tm_subst tau (tm_dsubst delta (tend b a0 a1))) (ceval (tend b a0 a1) rho delta) /\
    exists n, crb A rho (dscons (dend b) delta) (ceval (tend b a0 a1) rho delta) n /\
      nf_of Delta (ty_dsubst1 (dend b) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
        (tm_subst tau (tm_dsubst delta (tend b a0 a1))) n).
  { intros b.
    destruct (Hend b _ _ _ _ Hg) as (l' & G).
    rewrite <- ty_line_inst in G.
    pose proof (creg_eval (tend b a0 a1) _ delta Gr) as Rc.
    pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) as Es.
    pose proof (dscons_seq (dend b) _ _ (seq_sym _ _ (dcomp_id_l delta))) as Qs.
    pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr (Gs dvar) Es Qs Rc (comp_eq_refl _) G) as G'.
    pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ (Gs dvar) Rc (TA dvar (dend b)) G') as He.
    split; [exact He |].
    pose proof (cteq_path_end b _ _ _ _ _ _ _ _ _ _ _ Gr Gr C) as Pe.
    destruct (cper_crb_self _ _ _ _ Gr Pe) as (n & Cn).
    exists n; split; [exact Cn |].
    pose proof (genv_tm_tie _ _ _ _ _ _ _ _ (Te b) Hg) as Hy.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in Hy.
    replace (dsubst delta (dend b)) with (dend b) in Hy by (destruct b; reflexivity).
    exact (proj2 (glu_grr _ _ _ _ _ _ (TA dvar (dend b)) (Gs dvar)) _ _ _ _ _ _ He G' Hy
      (cper_eenv _ _ _ _ _ _ _ Gr (Gs dvar) Es Qs Pe) (crb_move _ _ _ _ _ _ _ _ Es Qs (comp_eq_refl _) Cn)). }
  destruct (Hb false) as (B0 & n0 & C0 & N0); destruct (Hb true) as (B1 & n1 & C1 & N1).
  split; [exact TA | split; [exact (conj HL (conj B0 B1)) | split; [| intros b; exact (proj2 (Hb b))]]].
  pose proof (HL dshift (dvar 0)) as Hf; rewrite ty_dsubst_dscons_shift, dctx_dshift in Hf.
  destruct (glu_tyof _ _ _ _ _ _ _ (TA _ _) (Gs _) _ _ Hf) as (NA & RA & Na & _).
  pose proof (crbty_path_of _ _ _ _ _ _ _ _ Gr RA C0 C1) as Rp.
  exists (TPath NA n0 n1); split; [exact Rp | split; [exact (nt_path _ _ _ _ _ _ _ Na N0 N1) |]].
  exact (genv_nbety _ _ _ _ _ _ _ _ HT Hg Rp).
Qed.

(** * Examples *)

(** The empty substitution extends along any dimension. *)
Example genv_line_nil rho r : cereg rho -> genv (cshift_ctx []) (dshift_ctx []) [] var rho (dscons r dvar).
Proof. intros Gr; exact (genv_line r _ _ _ _ _ _ (genv_nil _ Gr)). Qed.
