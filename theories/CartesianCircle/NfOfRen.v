(** Renaming of C3's normal forms as a relation (NfOf.v): a term
    related to a normal form in a context stays related, after a
    renaming of term variables into a well-formed context, to the
    renamed normal form, at the renamed type. Renaming commutes with
    the eliminations through which a normal form at Π, Σ or path types
    is related, with the instances at a system's faces, and leaves
    cofibrations alone. The gluing relation's clauses at [bool] and the
    circle (Gluing.v) need it to be closed under renaming
    (GluingRenaming.v). Part (d6c3) of C3's Dec (docs/plans/c3-dec.md);
    normal Glue types added by part (l3) of docs/plans/c3-plainness.md.

    Source: Written here, following C2's NfOfRen.v (CartesianGlue),
    with the circle's cases.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NfOf, CartesianCircle.Renaming,
    CartesianCircle.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NfOf.
From Loquat.CartesianCircle Require Import Renaming.
Import ListNotations.

#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 ty_ren_dsubst1 tm_ren_dsubst1
  ty_ren_dshift tm_ren_dshift tm_ren_up_shift ty_dsubst_ren tm_dsubst_ren : nfren.

(** Push renamings through the eliminations and the substitutions of
    dimensions. *)
Ltac nfnorm := repeat progress (cbn [ty_ren tm_ren] in *; autorewrite with nfren in *).

Theorem nf_of_ren_all :
  (forall Gamma u e A, ne_of Gamma u e A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     ne_of Delta (tm_ren xi u) (tm_ren xi e) (ty_ren xi A)) /\
  (forall Gamma A u t, nf_of Gamma A u t -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nf_of Delta (ty_ren xi A) (tm_ren xi u) (tm_ren xi t)) /\
  (forall Gamma C C', nfty_of Gamma C C' -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nfty_of Delta (ty_ren xi C) (ty_ren xi C')) /\
  (forall Gamma T u k th es s, nfsys_of Gamma T u k th es s -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nfsys_of Delta (ty_ren xi T) (tm_ren xi u) k th es (tm_ren xi s)) /\
  (forall Gamma T es S', nftysys_of Gamma T es S' -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nftysys_of Delta (ty_ren xi T) es (ty_ren xi S')).
Proof.
  apply nf_of_all_mut.
  - intros Gamma n A h xi Delta Hxi HD; apply no_var; exact (has_ty_ren _ _ _ _ _ _ Hxi HD h).
  - intros Gamma u e v t A B _ IHe _ IHt xi Delta Hxi HD.
    specialize (IHe xi Delta Hxi HD); specialize (IHt xi Delta Hxi HD); nfnorm.
    exact (no_app _ _ _ _ _ _ _ IHe IHt).
  - intros Gamma u e A B _ IHe xi Delta Hxi HD.
    specialize (IHe xi Delta Hxi HD); nfnorm; exact (no_fst _ _ _ _ _ IHe).
  - intros Gamma u e A B _ IHe xi Delta Hxi HD.
    specialize (IHe xi Delta Hxi HD); nfnorm; exact (no_snd _ _ _ _ _ IHe).
  - intros Gamma u e A a0 a1 i _ IHe xi Delta Hxi HD.
    specialize (IHe xi Delta Hxi HD); nfnorm; exact (no_papp _ _ _ _ _ _ _ IHe).
  - intros Gamma C C' u e v1 t1 v2 t2 _ IHC _ IHe _ IH1 _ IH2 xi Delta Hxi HD.
    specialize (IHC (up_ren xi) _ (ren_ok_up_bool _ _ _ Hxi) (wf_ctx_cons_bool _ _ HD)).
    specialize (IHe xi Delta Hxi HD); specialize (IH1 xi Delta Hxi HD).
    specialize (IH2 xi Delta Hxi HD).
    nfnorm; exact (no_if _ _ _ _ _ _ _ _ _ IHC IHe IH1 IH2).
  - intros Gamma r r' a t b es s bn h Ha Ha' _ IHs _ IHb xi Delta Hxi HD.
    specialize (IHs xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IHb xi Delta Hxi HD).
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; nfnorm.
    exact (no_com _ _ _ _ _ _ _ _ _ h' Ha Ha' IHs IHb).
  - intros Gamma C C' b tb l tl u e h _ IHC _ IHe _ IHb _ IHl xi Delta Hxi HD.
    specialize (IHC (up_ren xi) _ (ren_ok_up _ _ _ TS1 Hxi) (wf_ctx_cons_s1 _ _ HD)).
    specialize (IHe xi Delta Hxi HD); specialize (IHb xi Delta Hxi HD).
    specialize (IHl xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; nfnorm.
    exact (no_s1ind _ _ _ _ _ _ _ _ _ h' IHC IHe IHb IHl).
  - intros Gamma c T f B u e a _ IHu Hc Hca Hac xi Delta Hxi HD.
    specialize (IHu xi Delta Hxi HD); nfnorm; exact (no_unglue _ _ _ _ _ _ _ _ IHu Hc Hca Hac).
  - intros Gamma u u' e A A' _ IH E EA xi Delta Hxi HD.
    exact (no_conv _ _ _ _ _ _ (IH xi Delta Hxi HD) (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)
      (ty_eq_ren _ _ _ _ _ _ Hxi HD EA)).
  - intros Gamma u e _ IH xi Delta Hxi HD; exact (nf_ne _ _ _ (IH xi Delta Hxi HD)).
  - intros Gamma u E xi Delta Hxi HD; exact (nf_true _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma u E xi Delta Hxi HD; exact (nf_false _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma A B u t h _ IH xi Delta Hxi HD.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; cbn [ty_ren] in h'.
    pose proof (proj1 (wf_pi_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ h'))) as HA.
    specialize (IH (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) (C_cons _ _ _ HD HA)); nfnorm.
    exact (nf_lam _ _ _ _ _ h' IH).
  - intros Gamma A B u t1 t2 h _ IH1 _ IH2 xi Delta Hxi HD.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'.
    specialize (IH1 xi Delta Hxi HD); specialize (IH2 xi Delta Hxi HD); nfnorm.
    exact (nf_pair _ _ _ _ _ _ h' IH1 IH2).
  - intros Gamma A a0 a1 u t h _ IH xi Delta Hxi HD.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'.
    specialize (IH xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)); nfnorm.
    exact (nf_plam _ _ _ _ _ _ h' IH).
  - intros Gamma c T f B u es s b h Hc Hces Hesc _ IHs _ IHb xi Delta Hxi HD.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'.
    specialize (IHs xi Delta Hxi HD); specialize (IHb xi Delta Hxi HD); nfnorm.
    exact (nf_glue _ _ _ _ _ _ _ _ _ h' Hc Hces Hesc IHs IHb).
  - intros Gamma u e _ IH xi Delta Hxi HD; exact (nf_ne_s1 _ _ _ (IH xi Delta Hxi HD)).
  - intros Gamma u E xi Delta Hxi HD; exact (nf_base _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma u i E xi Delta Hxi HD; exact (nf_loop _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma r r' a t b es s bn h Ha Ha' _ IHs _ IHb xi Delta Hxi HD.
    specialize (IHs xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IHb xi Delta Hxi HD).
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; nfnorm.
    exact (nf_fhcom _ _ _ _ _ _ _ _ _ h' Ha Ha' IHs IHb).
  - intros Gamma A A' u u' t _ IH E EA xi Delta Hxi HD.
    exact (nf_conv _ _ _ _ _ _ (IH xi Delta Hxi HD) (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)
      (ty_eq_ren _ _ _ _ _ _ Hxi HD EA)).
  - intros Gamma _ xi Delta Hxi HD; exact (nt_bool _ HD).
  - intros Gamma _ xi Delta Hxi HD; exact (nt_s1 _ HD).
  - intros Gamma A A' B B' _ IHA _ IHB xi Delta Hxi HD.
    specialize (IHA xi Delta Hxi HD).
    specialize (IHB (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) (C_cons _ _ _ HD (nfty_of_wf _ _ _ IHA))).
    exact (nt_pi _ _ _ _ _ IHA IHB).
  - intros Gamma A A' B B' _ IHA _ IHB xi Delta Hxi HD.
    specialize (IHA xi Delta Hxi HD).
    specialize (IHB (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) (C_cons _ _ _ HD (nfty_of_wf _ _ _ IHA))).
    exact (nt_sigma _ _ _ _ _ IHA IHB).
  - intros Gamma A A' a0 t0 a1 t1 _ IHA _ IH0 _ IH1 xi Delta Hxi HD.
    specialize (IHA xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IH0 xi Delta Hxi HD); specialize (IH1 xi Delta Hxi HD); nfnorm.
    exact (nt_path _ _ _ _ _ _ _ IHA IH0 IH1).
  - intros Gamma c T f B es T' f' B' Hw Hc Hces Hesc _ IHT _ IHf _ IHB xi Delta Hxi HD.
    pose proof (wf_ty_ren _ _ _ _ _ Hxi HD Hw) as Hw'.
    specialize (IHT xi Delta Hxi HD); specialize (IHf xi Delta Hxi HD).
    specialize (IHB xi Delta Hxi HD); rewrite ty_ren_equiv in IHf.
    cbn [ty_ren] in Hw' |- *; exact (nt_glue _ _ _ _ _ _ _ _ _ Hw' Hc Hces Hesc IHT IHf IHB).
  - intros Gamma C C2 C' _ IH E xi Delta Hxi HD.
    exact (nt_conv _ _ _ _ (IH xi Delta Hxi HD) (ty_eq_ren _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma T u k th xi Delta Hxi HD; exact (ns_nil _ _ _ _ _).
  - intros Gamma T u k th e es n s Hp _ IHn _ IHs xi Delta Hxi HD.
    specialize (IHn xi _ (ren_ok_dsubst _ _ _ _ Hxi) (wf_ctx_dsubst _ _ HD)).
    specialize (IHs xi Delta Hxi HD).
    apply (ns_cons _ _ _ _ _ _ _ _ _ Hp); [| exact IHs].
    rewrite ty_dsubst_ren, tm_dsubst_ren; exact IHn.
  - intros Gamma T xi Delta Hxi HD; exact (nts_nil _ _).
  - intros Gamma T e es T0 S0 Hp _ IHT _ IHS xi Delta Hxi HD.
    specialize (IHT xi _ (ren_ok_dsubst _ _ _ _ Hxi) (wf_ctx_dsubst _ _ HD)).
    specialize (IHS xi Delta Hxi HD).
    cbn [ty_ren tm_ren]; apply (nts_cons _ _ _ _ _ _ Hp); [| exact IHS].
    rewrite ty_dsubst_ren; exact IHT.
Qed.

Corollary nf_of_ren xi Gamma Delta A u t :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> nf_of Gamma A u t ->
  nf_of Delta (ty_ren xi A) (tm_ren xi u) (tm_ren xi t).
Proof. intros Hxi HD H; exact (proj1 (proj2 nf_of_ren_all) _ _ _ _ H _ _ Hxi HD). Qed.

(** * Examples *)

(** [base] stays its own normal form after weakening. *)
Example nf_of_base_weaken : nf_of [TS1] TS1 (tm_ren S tbase) (tm_ren S tbase).
Proof.
  apply (nf_of_ren S [] [TS1] TS1); [| | apply nf_base, E_refl; now repeat constructor].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_s1; constructor.
Qed.

(** [true] stays its own normal form after weakening. *)
Example nf_of_true_weaken : nf_of [TBool] TBool (tm_ren S ttrue) (tm_ren S ttrue).
Proof.
  apply (nf_of_ren S [] [TBool] TBool); [| | exact nf_of_true].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_bool; constructor.
Qed.
