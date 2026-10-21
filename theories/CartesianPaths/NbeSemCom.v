(** The rules of C1b's judgments for Kan composition, in the semantic
    judgments of NbeSemantic.v: its typing, its congruence, its
    boundary equations, its equations at [bool], and its equation at
    path types.

    Source: Written here, following the model of composition of
    NbeCom.v, NbeComEq.v and NbeComNatural.v. C1b-SNe has no
    composition. As for a split (NbeSemCof.v), the boundary equations
    read the composition's premises, which its typing has and its
    semantic typing does not; [com_coh] carries them from its typing,
    through conversion, to the fundamental lemma.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeSemantic, CartesianPaths.NbeComNatural,
    CartesianPaths.NbeComEq, CartesianPaths.Fundamental, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export NbeSemantic NbeComNatural.
From Loquat.CartesianPaths Require Import NbeComEq Fundamental.
Import ListNotations.

(** * The premises of composition *)

Lemma nbe_env_dup phi Gamma rho delta sigma :
  nbe_env phi Gamma rho delta ->
  nbe_env (cshift_ctx phi) (dshift_ctx Gamma) (venv dshift (venv sigma rho))
    (dup (dcomp sigma delta)).
Proof.
  intros Hg; split; [apply nbe_good_dup, Hg | apply nbe_natural_dup; apply Hg].
Qed.

(** [com_coh φ Γ e]: if [e] is a composition, its premises hold in the
    model. *)
Definition com_coh phi Gamma e : Prop :=
  forall A r r' a t b, e = com A r r' a t b ->
  forall rho delta, nbe_env phi Gamma rho delta -> com_premises phi delta A r a t b rho.

Lemma sem_com_premises phi Gamma A r a t b :
  sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  sem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  sem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  sem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  forall rho delta, nbe_env phi Gamma rho delta ->
  com_premises phi delta A r a t b rho /\ com_natural phi delta A r a t b rho.
Proof.
  intros HA Ht Hb Htb rho delta Hg.
  pose proof (fun sigma => HA _ _ (nbe_env_dup _ _ _ _ sigma Hg)) as SA.
  pose proof (fun sigma => Ht _ _ (nbe_env_cof _ (cshift a) _ _ _ (nbe_env_dup _ _ _ _ sigma Hg)))
    as St.
  destruct (Hb _ _ Hg) as [Tb Nb].
  unfold com_premises, com_natural.
  split; [split; [| split; [| split]] | split; [| split]].
  - intros sigma _; apply SA.
  - intros sigma _; apply St.
  - exact Tb.
  - apply (Htb _ _ (nbe_env_cof _ _ _ _ _ Hg)).
  - intros sigma _; apply SA.
  - intros sigma _; apply St.
  - exact Nb.
Qed.

Lemma coh_T_com phi Gamma A r r' a t b :
  sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  sem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  sem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  sem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  com_coh phi Gamma (com A r r' a t b).
Proof.
  intros HA Ht Hb Htb A1 r1 r1' a1 t1 b1 E; injection E as <- <- <- <- <- <-.
  intros rho delta Hg; exact (proj1 (sem_com_premises _ _ _ _ _ _ _ HA Ht Hb Htb _ _ Hg)).
Qed.

(** * The rules *)

Lemma fund_T_com phi Gamma A r r' a t b :
  sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  sem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  sem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  sem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  sem_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros HA Ht Hb Htb rho delta Hg.
  destruct (sem_com_premises _ _ _ _ _ _ _ HA Ht Hb Htb _ _ Hg) as [P N].
  split; [apply sem_com | apply nat_com]; try apply Hg; assumption.
Qed.

Lemma fund_E_com_refl phi Gamma A r r' a t b :
  sem_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
  com_coh phi Gamma (com A r r' a t b) -> entails phi (ceq r r') ->
  sem_tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
Proof.
  intros H Hc Hr; apply sem_tm_eq_intro; [exact H |].
  intros rho delta Hg sigma Hs; apply (sem_com_refl phi); [apply Hg | | exact Hs | exact Hr].
  exact (proj1 (proj2 (proj2 (Hc _ _ _ _ _ _ eq_refl _ _ Hg)))).
Qed.

Lemma fund_E_com_tube phi Gamma A r r' a t b :
  sem_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
  com_coh phi Gamma (com A r r' a t b) -> entails phi a ->
  sem_tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
Proof.
  intros H Hc Ha; apply sem_tm_eq_intro; [exact H |].
  intros rho delta Hg sigma Hs; apply (sem_com_tube phi); [apply Hg | | exact Hs | exact Ha].
  exact (Hc _ _ _ _ _ _ eq_refl _ _ Hg).
Qed.

Lemma fund_E_com_canon phi Gamma r r' a t b c :
  (c = ttrue \/ c = tfalse) ->
  sem_has_ty phi Gamma (com TBool r r' a t b) TBool ->
  sem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t c TBool ->
  sem_tm_eq phi Gamma b c TBool ->
  sem_tm_eq phi Gamma (com TBool r r' a t b) c TBool.
Proof.
  intros Hc H Ht Hb; apply sem_tm_eq_intro; [exact H |].
  intros rho delta Hg sigma Hs.
  assert (E : forall rho delta sigma, req (eval c rho delta sigma) (RNf c))
    by (destruct Hc as [-> | ->]; intros; apply req_refl).
  eapply req_trans; [| apply req_sym, E].
  apply (sem_com_canon phi); [exact Hc | | | apply Hg | exact Hs].
  - intros tau Htau; eapply req_trans; [| apply E].
    apply (Ht _ _ (nbe_env_cof _ _ _ _ _ (nbe_env_dup _ _ _ _ sigma Hg))), Htau.
  - eapply req_trans; [apply (Hb _ _ Hg), Hs | apply E].
Qed.

Lemma fund_E_com_path phi Gamma A a0 a1 r r' a t b :
  sem_has_ty phi Gamma (com (TPath A a0 a1) r r' a t b) (ty_dsubst1 r' (TPath A a0 a1)) ->
  sem_tm_eq phi Gamma (com (TPath A a0 a1) r r' a t b) (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof.
  intros H; apply sem_tm_eq_intro; [exact H |].
  intros rho delta Hg sigma _; apply sem_com_path, Hg.
Qed.

(** The stage [dvar] after [dup δ] satisfies the hypotheses shifted
    past the direction, when [δ] satisfies them. *)
Lemma sat_dup phi D :
  Fundamental.sat D phi -> Fundamental.sat (dcomp dvar (dup D)) (cshift_ctx phi).
Proof. intros H; eapply sat_seq; [apply seq_sym, dcomp_id_l | apply sat_up, H]. Qed.

Lemma fund_E_com phi Gamma A A' r r1 r' r1' a a' t t' b b' :
  sem_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
  sem_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  sem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  sem_tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
  sem_tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
Proof.
  intros H HA Hr Hr' Ha Ha' Ht Hb; apply sem_tm_eq_intro; [exact H |].
  intros rho delta Hg sigma Hs.
  destruct (HA _ _ (nbe_env_dup _ _ _ _ sigma Hg)) as (WA & WA' & EA).
  pose proof (sat_dup _ _ Hs) as Hd.
  apply (sem_com_cong phi); try assumption.
  - apply Hg.
  - exact (sem_ty_shape _ _ _ _ _ _ WA WA' Hd (EA _ Hd)).
  - apply (Ht _ _ (nbe_env_cof _ _ _ _ _ (nbe_env_dup _ _ _ _ sigma Hg))).
  - apply (Hb _ _ Hg).
Qed.
