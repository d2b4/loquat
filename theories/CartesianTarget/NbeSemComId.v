(** The equation of Kan composition at identity types in C5's
    completeness model (Typing.v's [E_com_id]; NbeSemJudg.v states the
    judgments): a composition at [TId A a0 a1] whose tube and base equal
    pairs [idpair ct t'] and [idpair cb b'] equals [com_id]'s pair of
    the paper's cofibration and the composition at the path type of
    their paths ([csem_com_id]). At related substitutions, the premises
    of composition against the pairs (NbeSemCom.v's [csem_com_prem])
    and the Kan predicate at the path type along the line, under the
    paths ([ckan_line_idenv], as NbeKanId.v's [ckan_line_id] builds
    it), give NbeIdComPair.v's [lip_id]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemComSum.v for the
    equations at injections. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeIdComPair NbeSemCom NbeKanLineCong
  NbeSemEquiv NbeIdPart NbeComId IdentityLaws.

(** * The path type along a line *)

(** A path type Kan along a line at every substitution of dimensions is
    Kan as the type of a composition at the path type under the
    environment of the paths of a base and a tube. *)
Lemma ckan_line_idenv phi Gamma l A A' a0 a1 a0' a1' :
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)) (ty_dsubst zeta (TPath (ty_dshift A') a0' a1'))) ->
  forall D tau E0 tau' E0' b t b' t', cereg E0 -> cereg E0' ->
  (forall s x, NbeSat.csat (dscons x (dcomp s D)) phi) ->
  (forall s x, csub_per Gamma (dscons x (dcomp s D)) tau (cenv_shift s E0) tau' (cenv_shift s E0')) ->
  ckan_at l (id_line D (ty_subst tau A) (tm_subst tau a0) (tm_subst tau a1))
    (id_line D (ty_subst tau' A') (tm_subst tau' a0') (tm_subst tau' a1'))
    (id_env b t E0 D) (id_env b' t' E0' D) dvar.
Proof.
  intros KX D tau E0 tau' E0' b t b' t' G G'; unfold id_env; rewrite !id_line_part, !id_path_subst.
  exact (ckan_line_two _ _ _ _ _ KX D tau E0 tau' E0' _ _ _ _ G G' (creg_id_b b E0 D G) (creg_id_t t E0 D G)
    (creg_id_b b' E0' D G') (creg_id_t t' E0' D G')).
Qed.

(** * The equation *)

(** A composition at an identity type whose tube and base equal pairs
    equals [com_id]'s pair, at an identity type Kan-valid in the line's
    context. *)
Theorem csem_com_id phi Gamma A a0 a1 r r' a t b ct t' cb b' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TId A a0 a1) (TId A a0 a1) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TId A a0 a1)) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (idpair ct t') (TId A a0 a1) ->
  csem_tm_eq phi Gamma b (idpair cb b') (ty_dsubst1 r (TId A a0 a1)) ->
  csem_tm_eq phi Gamma (com (TId A a0 a1) r r' a t b) (com_id A a0 a1 r r' a ct t' cb b')
    (ty_dsubst1 r' (TId A a0 a1)).
Proof.
  intros HC K Htb Htx Hbx.
  pose proof (ckv_csv _ _ _ _ K) as HS.
  assert (KY : ckanv (cshift_ctx phi) (dshift_ctx Gamma) (TPath (ty_dshift A) a0 a1) (TPath (ty_dshift A) a0 a1))
    by (apply ckanv_path, ckanv_dshift, (ckanv_ckv _ _ _ _ HC), K).
  split; [exact (csv_wf_dsubst1 _ _ _ _ r' HS) |].
  intros delta tau rho tau' rho' Hs G G' E; destruct (csv_id _ _ _ _ HS) as (_ & l & HAl).
  pose proof (csem_com_prem phi Gamma l (TId A a0 a1) (TId A a0 a1) r r r' r' a a t (idpair ct t') b (idpair cb b')
    delta tau rho tau' rho' HAl (E_refl _ _) (E_refl _ _)
    (E_hyp (a :: phi) a (or_introl eq_refl)) (E_hyp (a :: phi) a (or_introl eq_refl)) Htx Hbx Htb Hs G G' E) as P.
  pose proof (proj1 (proj1 Hbx)) as HG.
  pose proof (com_line_sat _ _ Hs) as Hl; pose proof (com_line_sub _ _ _ _ _ _ _ HG Hs G G' E) as El.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E) as E0.
  pose proof (com_line_sub _ _ _ _ _ _ _ HG Hs G G E0) as El0.
  apply (proj1 (cper_line_dsubst1 r' (TId A a0 a1) delta tau rho _ _ G)).
  cbn [tm_subst ty_subst] in P |- *; rewrite tm_subst_com_id.
  assert (K0 : forall sigma, ckan_at l
    (id_line (dcomp sigma delta) (ty_subst (dlift tau) A) (tm_subst (dlift tau) a0) (tm_subst (dlift tau) a1))
    (id_line (dcomp sigma delta) (ty_subst (dlift tau) A) (tm_subst (dlift tau) a0) (tm_subst (dlift tau) a1))
    (id_env (tm_subst tau b) (tm_subst (dlift tau) t) (cenv_shift sigma rho) (dcomp sigma delta))
    (id_env (tm_subst tau b) (tm_subst (dlift tau) t) (cenv_shift sigma rho) (dcomp sigma delta)) dvar).
  { intros sigma; destruct (line_later _ _ _ _ _ _ _ sigma G G Hl El0) as (Hs1 & Ht1).
    exact (ckan_line_idenv _ _ _ _ _ _ _ _ _ (fun zeta => KY zeta l) _ _ _ _ _ _ _ _ _
      (cereg_shift _ _ G) (cereg_shift _ _ G) Hs1 Ht1). }
  assert (K1 : ckan_at l
    (id_line delta (ty_subst (dlift tau) A) (tm_subst (dlift tau) a0) (tm_subst (dlift tau) a1))
    (id_line delta (ty_subst (dlift tau') A) (tm_subst (dlift tau') a0) (tm_subst (dlift tau') a1))
    (id_env (tm_subst tau b) (tm_subst (dlift tau) t) rho delta)
    (id_env (idpair cb (tm_subst tau' b')) (idpair ct (tm_subst (dlift tau') t')) rho' delta) dvar)
    by exact (ckan_line_idenv _ _ _ _ _ _ _ _ _ (fun zeta => KY zeta l) _ _ _ _ _ _ _ _ _ G G' Hl El).
  exact (lip_id l _ _ _ _ _ _ rho rho' delta r r r' r' a a _ _ ct cb _ _ G G' P K0 K1).
Qed.

(** * Examples *)

(** Substitution leaves the cofibrations of [com_id] as they are
    (IdentityLaws.v's [tm_subst_com_id]). *)
Example tm_subst_com_id_bool tau r r' a ct t cb b :
  tm_subst tau (com_id TBool ttrue ttrue r r' a ct t cb b) =
  com_id TBool ttrue ttrue r r' a ct (tm_subst (dlift tau) t) cb (tm_subst tau b).
Proof. exact (tm_subst_com_id tau TBool ttrue ttrue r r' a ct t cb b). Qed.
