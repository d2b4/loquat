(** The equations of Kan composition at sums in C5's completeness
    model (Typing.v's [E_com_inl] and [E_com_inr]; NbeSemJudg.v states
    the judgments): a composition at [TSum A B] whose tube and base
    equal injections into one part equals the injection of the
    composition at that part of their payloads ([csem_com_sinj]). At
    related substitutions, the premises of composition against the
    injections (NbeSemCom.v's [csem_com_prem]) and the Kan predicate at
    the part along the line, under the payloads (NbeKanSum.v's
    [ckan_line_part]), give NbeSumComInj.v's [lit_sum]. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemComNat.v for the
    equations at [zero] and [succ] and NbeSemCom.v's [csem_com_at] for
    the premises. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSumComInj NbeSemCom NbeKanLineEq NbeRbSum NbeSemEquiv
  NbeSumPart.

(** * Substitutions of injections *)

Lemma tm_subst_sinj bp sigma t : tm_subst sigma (sinj bp t) = sinj bp (tm_subst sigma t).
Proof. destruct bp; reflexivity. Qed.

Lemma ty_subst_spart bp sigma A B : ty_subst sigma (spart bp A B) = spart bp (ty_subst sigma A) (ty_subst sigma B).
Proof. destruct bp; reflexivity. Qed.

(** * The equations *)

(** A composition at a sum whose tube and base equal injections into
    the part [bp] equals the injection of the composition at the part,
    at a sum Kan-valid in the line's context. *)
Theorem csem_com_sinj bp phi Gamma A B r r' a t b t' b' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TSum A B) (TSum A B) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TSum A B)) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (sinj bp t') (TSum A B) ->
  csem_tm_eq phi Gamma b (sinj bp b') (ty_dsubst1 r (TSum A B)) ->
  csem_tm_eq phi Gamma (com (TSum A B) r r' a t b) (sinj bp (com (spart bp A B) r r' a t' b'))
    (ty_dsubst1 r' (TSum A B)).
Proof.
  intros HC K Htb Htx Hbx.
  pose proof (ckv_csv _ _ _ _ K) as HS.
  assert (KY : ckanv (cshift_ctx phi) (dshift_ctx Gamma) (spart bp A B) (spart bp A B)).
  { destruct K as (_ & KA & KB); destruct bp; apply ckanv_ckv; assumption. }
  split; [exact (csv_wf_dsubst1 _ _ _ _ r' HS) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (csv_id _ _ _ _ HS) as (_ & l & HAl).
  pose proof (csem_com_prem phi Gamma l (TSum A B) (TSum A B) r r r' r' a a t (sinj bp t') b (sinj bp b')
    delta tau rho tau' rho' HAl (E_refl _ _) (E_refl _ _)
    (E_hyp (a :: phi) a (or_introl eq_refl)) (E_hyp (a :: phi) a (or_introl eq_refl)) Htx Hbx Htb Hs G G' E) as P.
  pose proof (proj1 (proj1 Hbx)) as HG.
  pose proof (com_line_sat _ _ Hs) as Hl; pose proof (com_line_sub _ _ _ _ _ _ _ HG Hs G G' E) as El.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as E0.
  pose proof (com_line_sub _ _ _ _ _ _ _ HG Hs G G E0) as El0.
  apply (proj1 (cper_line_dsubst1 r' (TSum A B) delta tau rho _ _ G)).
  rewrite !tm_subst_sinj in P.
  assert (K0 : forall sigma, ckan_at l
    (part_ty (dcomp sigma delta) (spart bp (ty_subst (dlift tau) A) (ty_subst (dlift tau) B)))
    (part_ty (dcomp sigma delta) (spart bp (ty_subst (dlift tau) A) (ty_subst (dlift tau) B)))
    (part_env (tm_subst tau b) (tm_subst (dlift tau) t) (cenv_shift sigma rho) (dcomp sigma delta))
    (part_env (tm_subst tau b) (tm_subst (dlift tau) t) (cenv_shift sigma rho) (dcomp sigma delta)) dvar).
  { intros sigma; destruct (line_later _ _ _ _ _ _ _ sigma G G Hl El0) as (Hs1 & Ht1).
    rewrite <- ty_subst_spart.
    exact (ckan_line_part _ _ _ _ _ (fun zeta => KY zeta l) _ _ _ _ _ _ _ _ _
      (cereg_shift _ _ G) (cereg_shift _ _ G) Hs1 Ht1). }
  assert (K1 : ckan_at l
    (part_ty delta (spart bp (ty_subst (dlift tau) A) (ty_subst (dlift tau) B)))
    (part_ty delta (spart bp (ty_subst (dlift tau') A) (ty_subst (dlift tau') B)))
    (part_env (tm_subst tau b) (tm_subst (dlift tau) t) rho delta)
    (part_env (sinj bp (tm_subst tau' b')) (sinj bp (tm_subst (dlift tau') t')) rho' delta) dvar).
  { rewrite <- !ty_subst_spart; exact (ckan_line_part _ _ _ _ _ (fun zeta => KY zeta l) _ _ _ _ _ _ _ _ _
      G G' Hl El). }
  pose proof (lit_sum l bp _ _ _ _ rho rho' delta r r r' r' a a _ _ _ _ G G' P K0 K1) as H.
  rewrite tm_subst_sinj.
  apply (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_eval_sinj _ _ _ _ G'))).
  destruct bp; exact H.
Qed.

Corollary csem_com_inl phi Gamma A B r r' a t b t' b' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TSum A B) (TSum A B) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TSum A B)) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B) ->
  csem_tm_eq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B)) ->
  csem_tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinl (com A r r' a t' b')) (ty_dsubst1 r' (TSum A B)).
Proof. exact (csem_com_sinj true phi Gamma A B r r' a t b t' b'). Qed.

Corollary csem_com_inr phi Gamma A B r r' a t b t' b' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TSum A B) (TSum A B) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TSum A B)) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B) ->
  csem_tm_eq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B)) ->
  csem_tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinr (com B r r' a t' b')) (ty_dsubst1 r' (TSum A B)).
Proof. exact (csem_com_sinj false phi Gamma A B r r' a t b t' b'). Qed.

(** * Examples *)

(** Substitution commutes with an injection into the left part. *)
Example tm_subst_tinl sigma t : tm_subst sigma (sinj true t) = tinl (tm_subst sigma t).
Proof. exact (tm_subst_sinj true sigma t). Qed.
