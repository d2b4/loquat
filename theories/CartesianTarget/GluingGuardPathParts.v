(** The parts of a path type at C5's guarded glued substitutions
    (GluingGuard.v), as GluingPathParts.v has them at every glued
    substitution ([ggpath_at], [ggpath_at_intro]): the line's closure
    and its endpoints' ties from the completeness model's guarded
    judgments (NbeSemGuardPath.v) through GluingGuardEnv.v, the path
    type's at every substitution of dimensions, its endpoints' as
    [cgv_eq]; an endpoint glued at the line ([ggl_line_of]); equations of
    terms at every guarded glued substitution's instance ([ggtm_eq]);
    and a guarded glued substitution under the binder of a dimension
    ([ggenv_dup]), where a term judged under the binder is typed
    ([ggsem_line_has_ty]). GluingGuardPath.v has the rules. Part
    (n5d5e4c3b) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingPathParts.v and
    GluingPathRules.v, restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Export GluingGuardEnv GluingPathRules NbeSemGuardPath.
From Loquat.CartesianTarget Require Import GluingTeq NbePlam NbePathEnds GluingReflect NbeRbPath.
Import ListNotations.

(** * Equations at the instances *)

(** An equation of terms at every guarded glued substitution's instance. *)
Definition ggtm_eq phi Gamma P a k (t u : tm) (A : ty) : Prop :=
  forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
    tm_eq [] Delta (tm_subst tau (tm_dsubst delta t)) (tm_subst tau (tm_dsubst delta u))
      (ty_subst tau (ty_dsubst delta A)).

(** A guarded judgment of types at the identity substitution of
    dimensions. *)
Lemma cgsem_ty_dc_at phi Gamma P a k A :
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta A) (ty_dsubst zeta A)) ->
  cgsem_ty_eq phi Gamma P a k A A.
Proof.
  intros H; specialize (H dvar).
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
    csubst_id, tm_dsubst_id, !ty_dsubst_id in H.
  exact H.
Qed.

(** * Under the binder of a dimension *)

(** A guarded glued substitution, at the context under a fresh dimension. *)
Lemma ggenv_dup phi Gamma P a k Delta tau rho delta : ggenv phi Gamma P a k Delta tau rho delta ->
  ggenv (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) (dshift_ctx Delta)
    (fun n => tm_ren (fun m => m) (tm_dsubst dshift (tau n))) (cenv_ren (fun m => m) (cenv_shift dshift rho))
    (dscons (dvar 0) (dcomp dshift delta)).
Proof.
  intros Hg; rewrite <- dctx_dshift; exact (ggenv_line (dvar 0) _ _ _ _ _ _ _ _ _ (ggenv_stage dshift _ _ _ _ _ _ _ _ _ Hg)).
Qed.

(** A term judged under the binder, at the instance of the line. *)
Lemma ggsem_line_has_ty phi Gamma P a k Delta tau rho delta t A :
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) A ->
  ggsem_tm (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) t A ->
  ggenv phi Gamma P a k Delta tau rho delta ->
  has_ty [] (dshift_ctx Delta) (tm_subst (dlift tau) (tm_dsubst (dup delta) t))
    (ty_subst (dlift tau) (ty_dsubst (dup delta) A)).
Proof.
  intros IA It Hg.
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ IA It _ _ _ _ (ggenv_dup _ _ _ _ _ _ _ _ _ Hg)) as (l & G).
  pose proof (gl_typed _ _ _ _ _ _ _ _ G) as H.
  rewrite <- tm_line_later, <- ty_line_later, tm_dsubst_dscons_shift, ty_dsubst_dscons_shift,
    tm_ren_id, ty_ren_id in H.
  exact H.
Qed.

(** * Formation *)

(** A line's closure at an instance's dimension, from the path type's
    guarded judgment. *)
Lemma ggenv_line_cteq phi Gamma P a k Delta tau rho delta A a0 a1 r :
  cgsem_ty_eq phi Gamma P a k (TPath A a0 a1) (TPath A a0 a1) ->
  ggenv phi Gamma P a k Delta tau rho delta ->
  exists l, cteq l A rho (dscons (dsubst delta r) delta) (ty_dsubst1 r A) rho delta.
Proof.
  intros HP Hg; pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  destruct (ggenv_cteq _ _ _ _ _ _ _ _ _ _ _ (cgsem_wf_dsubst1 _ _ _ _ _ _ _ _ r HP) Hg) as (l & C).
  exists l; apply (cteq_line_inst _ _ _ _ _ Gr).
  pose proof (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ Gr Gr) C) as C1.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gr Gr Gr Gr (ceenv_refl _) (seq_sym _ _ (seq_dsubst1 delta r))
    (ceenv_refl _) (seq_sym _ _ (seq_dsubst1 delta r)) C1).
Qed.

(** An endpoint glued at the line's instance is glued at the line. *)
Lemma ggl_line_of phi Gamma P a k Delta tau rho delta A a0 a1 t r :
  cgsem_ty_eq phi Gamma P a k (TPath A a0 a1) (TPath A a0 a1) ->
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) A ->
  cgsem_tm_eq phi Gamma P a k t t (ty_dsubst1 r A) -> ggsem_tm phi Gamma P a k t (ty_dsubst1 r A) ->
  ggenv phi Gamma P a k Delta tau rho delta ->
  exists l, gl l A rho (dscons (dsubst delta r) delta) Delta (ty_subst tau (ty_dsubst (dscons (dsubst delta r) delta) A))
    (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta).
Proof.
  intros HP (la & IA) Ct It Hg; pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  pose proof (ggenv_line (dsubst delta r) _ _ _ _ _ _ _ _ _ Hg) as Hl.
  destruct (ggenv_line_cteq _ _ _ _ _ _ _ _ _ _ _ _ r HP Hg) as (k' & C).
  destruct (It _ _ _ _ Hg) as (l & T & G).
  exists (max l k').
  refine (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (IA _ _ _ _ Hl)
    (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_sym _ _ _ _ _ _ _ Gr Gr C) _ G)).
  exact (proj1 (cper_ty1 _ _ _ _ _ _ Gr) (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Ct Hg)).
Qed.

(** A path type's parts at every guarded glued substitution, as
    GluingPathParts.v's [gpath_at]. *)
Definition ggpath_at phi Gamma P a k (A : ty) (a0 a1 : tm) (l : nat) : Prop :=
  forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
    (forall s r, glu l A (cenv_shift s rho) (dscons r (dcomp s delta)) (gpl l A rho delta s r) (gel l A rho delta s r)) /\
    gpath_parts a0 a1 rho delta (gpl l A rho delta) (gel l A rho delta) Delta
      (ty_subst (dlift tau) (ty_dsubst (dup delta) A)) (tm_subst tau (tm_dsubst delta a0)) (tm_subst tau (tm_dsubst delta a1)) /\
    tyof (TPath A a0 a1) rho delta Delta (ty_subst tau (ty_dsubst delta (TPath A a0 a1))) /\
    forall b, exists n, crb A rho (dscons (dend b) delta) (ceval (tend b a0 a1) rho delta) n /\
      nf_of Delta (ty_dsubst1 (dend b) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
        (tm_subst tau (tm_dsubst delta (tend b a0 a1))) n.

(** From the path type's guarded judgment at every substitution of
    dimensions, the line's, the endpoints' at every substitution of
    dimensions, and the endpoints glued at the line. *)
Lemma ggpath_at_intro phi Gamma P a k A a0 a1 :
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a)
     (tm_dsubst zeta k) (ty_dsubst zeta (TPath A a0 a1)) (ty_dsubst zeta (TPath A a0 a1))) ->
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) A ->
  (forall b, cgv_eq phi Gamma P a k (tend b a0 a1) (tend b a0 a1) (ty_dsubst1 (dend b) A)) ->
  (forall b Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
     exists l, gl l A rho (dscons (dend b) delta) Delta (ty_subst tau (ty_dsubst (dscons (dend b) delta) A))
       (tm_subst tau (tm_dsubst delta (tend b a0 a1))) (ceval (tend b a0 a1) rho delta)) ->
  exists l, ggpath_at phi Gamma P a k A a0 a1 l.
Proof.
  intros HPz (la & IA) Ve Hend.
  destruct (ggenv_cteq_lvl _ _ _ _ _ _ _ (cgsem_ty_dc_at _ _ _ _ _ _ HPz)) as (k' & Hk).
  exists (max k' la); intros Delta tau rho delta Hg.
  pose proof Hg as ((_ & _ & HD & Gr & _) & _).
  pose proof (Hk _ _ _ _ Hg) as C; pose proof C as (R & Dk).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ Dk Gr Gr) as (P0 & E0 & D0).
  pose proof (gpath_total (max k' la) _ _ _ _ _ _ _ _ Gr (Nat.le_max_l _ _) D0) as TA.
  pose proof (fun s => cereg_shift s _ Gr) as Gs.
  (* The line, at every stage and dimension. *)
  assert (HL : forall sigma r, gpl (max k' la) A rho delta sigma r (dctx sigma Delta)
      (ty_dsubst (dscons r sigma) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))).
  { intros sigma r.
    pose proof (ggenv_line r _ _ _ _ _ _ _ _ _ (ggenv_stage sigma _ _ _ _ _ _ _ _ _ Hg)) as Hl.
    destruct (gty_at _ _ _ _ _ _ (cereg_ren _ _ (Gs sigma)) (gty_cumu la _ _ _ _ _ _ (Nat.le_max_r k' la) (IA _ _ _ _ Hl))) as (P1 & E & D & Hp).
    rewrite <- ty_line_later, ty_ren_id in Hp.
    exists P1, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ (cereg_ren _ _ (Gs sigma)) (Gs sigma) (ceenv_ren_id _) (seq_refl _) D) | exact Hp]. }
  (* An endpoint, in the line's relation at its end, and its normal form. *)
  assert (Hb : forall b, gel (max k' la) A rho delta dvar (dend b) Delta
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
    pose proof (ggenv_tm_tie _ _ _ _ _ _ _ _ _ _ _ (Ve b) Hg) as Hy.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in Hy.
    replace (dsubst delta (dend b)) with (dend b) in Hy by (destruct b; reflexivity).
    exact (proj2 (glu_grr _ _ _ _ _ _ (TA dvar (dend b)) (Gs dvar)) _ _ _ _ _ _ He G' Hy
      (cper_eenv _ _ _ _ _ _ _ Gr (Gs dvar) Es Qs Pe) (crb_move _ _ _ _ _ _ _ _ Es Qs (comp_eq_refl _) Cn)). }
  destruct (Hb false) as (B0 & n0 & C0 & N0); destruct (Hb true) as (B1 & n1 & C1 & N1).
  split; [exact TA | split; [exact (Logic.conj HL (Logic.conj B0 B1)) | split; [| intros b; exact (proj2 (Hb b))]]].
  pose proof (HL dshift (dvar 0)) as Hf; rewrite ty_dsubst_dscons_shift, dctx_dshift in Hf.
  destruct (glu_tyof _ _ _ _ _ _ _ (TA _ _) (Gs _) _ _ Hf) as (NA & RA & Na & _).
  pose proof (crbty_path_of _ _ _ _ _ _ _ _ Gr RA C0 C1) as Rp.
  exists (TPath NA n0 n1); split; [exact Rp | split; [exact (nt_path _ _ _ _ _ _ _ Na N0 N1) |]].
  exact (gty_rel_nbety _ _ _ _ _ _ Gr HD (ggenv_ty_rel _ _ _ _ _ _ _ _ _ _ HPz Hg) Rp).
Qed.

(** * Examples *)

(** At [bool] guarded by [true] where [⊤] holds, [true] equals itself
    at every guarded glued substitution's instance. *)
Example ggtm_eq_true : ggtm_eq [] [] TBool ctop ttrue ttrue ttrue TBool.
Proof.
  intros Delta tau rho delta ((_ & _ & HD & _) & _); cbn.
  exact (Typing.E_refl _ _ _ _ (T_true _ _ HD)).
Qed.
