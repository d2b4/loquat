(** Renaming of C4's normal forms as a relation (NfOf.v): a term
    related to a normal form in a context stays related, after a
    renaming of term variables into a well-formed context, to the
    renamed normal form, at the renamed type. Renaming commutes with
    the eliminations through which a normal form at Π, Σ or path types
    is related, with the instances at a system's faces, and leaves
    cofibrations alone. A clause's reading of its type's parts renames
    by [nbety_ren] (NfOfNbe.v), read from the completeness model. The
    gluing relation needs this to be closed under renaming. Part (n4b)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's NfOfRen.v (CartesianCircle),
    with the cases of normal codes, neutrals at decodings and the
    clauses' readings.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NfOfNbe,
    CartesianUniverses.Renaming, CartesianUniverses.ComGlueLaws,
    CartesianUniverses.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NfOfNbe.
From Loquat.CartesianUniverses Require Import Renaming ComGlueLaws Presupposition.
Import ListNotations.

#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 ty_ren_dsubst1 tm_ren_dsubst1
  ty_ren_dshift tm_ren_dshift tm_ren_up_shift ty_dsubst_ren tm_dsubst_ren : nfren.

(** Push renamings through the eliminations and the substitutions of
    dimensions. *)
Ltac nfnorm := repeat progress (cbn [ty_ren tm_ren] in *; autorewrite with nfren in *).

(** The instance of a clause's reading, at a type that a typed term
    has. *)
Local Ltac rdren Hxi Hr h :=
  let Hr' := fresh "Hr'" in
  pose proof (nbety_ren _ _ _ _ _ Hxi (has_ty_wf_ty _ _ _ _ h) Hr) as Hr';
  cbn [ty_ren] in Hr'.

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
  (forall Gamma c T f B es T' f' B', nfglue_of Gamma c T f B es T' f' B' -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nfglue_of Delta c (ty_ren xi T) (tm_ren xi f) (ty_ren xi B) es
       (ty_ren xi T') (tm_ren xi f') (ty_ren xi B')) /\
  (forall Gamma T u k th es s, nfsys_of Gamma T u k th es s -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nfsys_of Delta (ty_ren xi T) (tm_ren xi u) k th es (tm_ren xi s)) /\
  (forall Gamma T es S', nftysys_of Gamma T es S' -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nftysys_of Delta (ty_ren xi T) es (ty_ren xi S')).
Proof.
  apply nf_of_all_mut.
  - (* no_var *)
    intros Gamma n A h xi Delta Hxi HD; apply no_var; exact (has_ty_ren _ _ _ _ _ _ Hxi HD h).
  - (* no_app *)
    intros Gamma u e v t A B NA NB Hu IHe _ IHA _ IHB Hr _ IHt xi Delta Hxi HD.
    pose proof (ne_of_typed _ _ _ _ Hu) as h; rdren Hxi Hr h.
    specialize (IHe xi Delta Hxi HD); specialize (IHA xi Delta Hxi HD);
      specialize (IHt xi Delta Hxi HD).
    specialize (IHB (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) (C_cons _ _ _ HD (nfty_of_wf _ _ _ IHA))).
    nfnorm; exact (no_app _ _ _ _ _ _ _ _ _ IHe IHA IHB Hr' IHt).
  - (* no_fst *)
    intros Gamma u e A B NA NB Hu IHe _ IHA _ IHB Hr xi Delta Hxi HD.
    pose proof (ne_of_typed _ _ _ _ Hu) as h; rdren Hxi Hr h.
    specialize (IHe xi Delta Hxi HD); specialize (IHA xi Delta Hxi HD).
    specialize (IHB (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) (C_cons _ _ _ HD (nfty_of_wf _ _ _ IHA))).
    nfnorm; exact (no_fst _ _ _ _ _ _ _ IHe IHA IHB Hr').
  - (* no_snd *)
    intros Gamma u e A B NA NB Hu IHe _ IHA _ IHB Hr xi Delta Hxi HD.
    pose proof (ne_of_typed _ _ _ _ Hu) as h; rdren Hxi Hr h.
    specialize (IHe xi Delta Hxi HD); specialize (IHA xi Delta Hxi HD).
    specialize (IHB (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) (C_cons _ _ _ HD (nfty_of_wf _ _ _ IHA))).
    nfnorm; exact (no_snd _ _ _ _ _ _ _ IHe IHA IHB Hr').
  - (* no_papp *)
    intros Gamma u e A a0 a1 i NA t0 t1 Hu IHe _ IHA Hr xi Delta Hxi HD.
    pose proof (ne_of_typed _ _ _ _ Hu) as h; rdren Hxi Hr h.
    specialize (IHe xi Delta Hxi HD).
    specialize (IHA xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    nfnorm; exact (no_papp _ _ _ _ _ _ _ _ _ _ IHe IHA Hr').
  - (* no_if *)
    intros Gamma C C' u e v1 t1 v2 t2 _ IHC _ IHe _ IH1 _ IH2 xi Delta Hxi HD.
    specialize (IHC (up_ren xi) _ (ren_ok_up_bool _ _ _ Hxi) (wf_ctx_cons_bool _ _ HD)).
    specialize (IHe xi Delta Hxi HD); specialize (IH1 xi Delta Hxi HD).
    specialize (IH2 xi Delta Hxi HD).
    nfnorm; exact (no_if _ _ _ _ _ _ _ _ _ IHC IHe IH1 IH2).
  - (* no_com *)
    intros Gamma r r' a t b es s bn h Ha Ha' _ IHs _ IHb xi Delta Hxi HD.
    specialize (IHs xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IHb xi Delta Hxi HD).
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; nfnorm.
    exact (no_com _ _ _ _ _ _ _ _ _ h' Ha Ha' IHs IHb).
  - (* no_com_el *)
    intros Gamma A e r r' a t b es s bn h _ IHA Ha Ha' _ IHs _ IHb xi Delta Hxi HD.
    specialize (IHA xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IHs xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IHb xi Delta Hxi HD).
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; nfnorm.
    exact (no_com_el _ _ _ _ _ _ _ _ _ _ _ h' IHA Ha Ha' IHs IHb).
  - (* no_s1ind *)
    intros Gamma C C' b tb l tl u e h _ IHC _ IHe _ IHb _ IHl xi Delta Hxi HD.
    specialize (IHC (up_ren xi) _ (ren_ok_up _ _ _ TS1 Hxi) (wf_ctx_cons_s1 _ _ HD)).
    specialize (IHe xi Delta Hxi HD); specialize (IHb xi Delta Hxi HD).
    specialize (IHl xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; nfnorm.
    exact (no_s1ind _ _ _ _ _ _ _ _ _ h' IHC IHe IHb IHl).
  - (* no_unglue *)
    intros Gamma c T f B u e a es T' f' B' Hu IHu _ IHg Hr Hca Hac xi Delta Hxi HD.
    pose proof (ne_of_typed _ _ _ _ Hu) as h; rdren Hxi Hr h.
    specialize (IHu xi Delta Hxi HD); specialize (IHg xi Delta Hxi HD); nfnorm.
    exact (no_unglue _ _ _ _ _ _ _ _ _ _ _ _ IHu IHg Hr' Hca Hac).
  - (* no_conv *)
    intros Gamma u u' e A A' _ IH E EA xi Delta Hxi HD.
    exact (no_conv _ _ _ _ _ _ (IH xi Delta Hxi HD) (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)
      (ty_eq_ren _ _ _ _ _ _ Hxi HD EA)).
  - intros Gamma u e _ IH xi Delta Hxi HD; exact (nf_ne _ _ _ (IH xi Delta Hxi HD)).
  - intros Gamma u E xi Delta Hxi HD; exact (nf_true _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma u E xi Delta Hxi HD; exact (nf_false _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - (* nf_lam *)
    intros Gamma A B u t NA NB h _ IHA _ IHB Hr _ IH xi Delta Hxi HD.
    rdren Hxi Hr h.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; cbn [ty_ren] in h'.
    specialize (IHA xi Delta Hxi HD).
    pose proof (C_cons _ _ _ HD (nfty_of_wf _ _ _ IHA)) as HD'.
    specialize (IHB (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) HD').
    specialize (IH (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) HD'); nfnorm.
    exact (nf_lam _ _ _ _ _ _ _ h' IHA IHB Hr' IH).
  - (* nf_pair *)
    intros Gamma A B u t1 t2 NA NB h _ IHA _ IHB Hr _ IH1 _ IH2 xi Delta Hxi HD.
    rdren Hxi Hr h.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'.
    specialize (IHA xi Delta Hxi HD).
    specialize (IHB (up_ren xi) _ (ren_ok_up _ _ _ A Hxi) (C_cons _ _ _ HD (nfty_of_wf _ _ _ IHA))).
    specialize (IH1 xi Delta Hxi HD); specialize (IH2 xi Delta Hxi HD); nfnorm.
    exact (nf_pair _ _ _ _ _ _ _ _ h' IHA IHB Hr' IH1 IH2).
  - (* nf_plam *)
    intros Gamma A a0 a1 u t NA t0 t1 h _ IHA Hr _ IH xi Delta Hxi HD.
    rdren Hxi Hr h.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'.
    specialize (IHA xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IH xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)); nfnorm.
    exact (nf_plam _ _ _ _ _ _ _ _ _ h' IHA Hr' IH).
  - (* nf_glue *)
    intros Gamma c T f B u es s b T' f' B' h _ IHg Hr _ IHs _ IHb xi Delta Hxi HD.
    rdren Hxi Hr h.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'.
    specialize (IHg xi Delta Hxi HD); specialize (IHs xi Delta Hxi HD);
      specialize (IHb xi Delta Hxi HD); nfnorm.
    exact (nf_glue _ _ _ _ _ _ _ _ _ _ _ _ h' IHg Hr' IHs IHb).
  - intros Gamma u e _ IH xi Delta Hxi HD; exact (nf_ne_s1 _ _ _ (IH xi Delta Hxi HD)).
  - intros Gamma u E xi Delta Hxi HD; exact (nf_base _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma u i E xi Delta Hxi HD; exact (nf_loop _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - (* nf_fhcom *)
    intros Gamma r r' a t b es s bn h Ha Ha' _ IHs _ IHb xi Delta Hxi HD.
    specialize (IHs xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IHb xi Delta Hxi HD).
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'; nfnorm.
    exact (nf_fhcom _ _ _ _ _ _ _ _ _ h' Ha Ha' IHs IHb).
  - intros Gamma l u e _ IH xi Delta Hxi HD; exact (nf_ne_u _ _ _ _ (IH xi Delta Hxi HD)).
  - intros Gamma u l j E xi Delta Hxi HD; exact (nf_cU _ _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma u l E xi Delta Hxi HD; exact (nf_cbool _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - intros Gamma u l E xi Delta Hxi HD; exact (nf_cs1 _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - (* nf_cpi *)
    intros Gamma l u a b a' b' E _ IHa _ IHb xi Delta Hxi HD.
    specialize (IHa xi Delta Hxi HD).
    pose proof (W_El _ _ _ _ (nf_of_typed _ _ _ _ IHa)) as HA.
    specialize (IHb (up_ren xi) _ (ren_ok_up _ _ _ (TEl a) Hxi) (C_cons _ _ _ HD HA)).
    exact (nf_cpi _ _ _ _ _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E) IHa IHb).
  - (* nf_csigma *)
    intros Gamma l u a b a' b' E _ IHa _ IHb xi Delta Hxi HD.
    specialize (IHa xi Delta Hxi HD).
    pose proof (W_El _ _ _ _ (nf_of_typed _ _ _ _ IHa)) as HA.
    specialize (IHb (up_ren xi) _ (ren_ok_up _ _ _ (TEl a) Hxi) (C_cons _ _ _ HD HA)).
    exact (nf_csigma _ _ _ _ _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E) IHa IHb).
  - (* nf_cpath *)
    intros Gamma l u a a0 a1 a' t0 t1 E _ IHa _ IH0 _ IH1 xi Delta Hxi HD.
    specialize (IHa xi _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)).
    specialize (IH0 xi Delta Hxi HD); specialize (IH1 xi Delta Hxi HD).
    pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E) as E'; nfnorm.
    exact (nf_cpath _ _ _ _ _ _ _ _ _ E' IHa IH0 IH1).
  - (* nf_cglue *)
    intros Gamma l u c t f b es t' f' b' E Hc Hces Hesc _ IHt _ IHf _ IHb xi Delta Hxi HD.
    specialize (IHt xi Delta Hxi HD); specialize (IHf xi Delta Hxi HD);
      specialize (IHb xi Delta Hxi HD).
    pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E) as E'; rewrite ty_ren_equiv in IHf.
    exact (nf_cglue _ _ _ _ _ _ _ _ _ _ _ E' Hc Hces Hesc IHt IHf IHb).
  - (* nf_clift *)
    intros Gamma l u a a' E _ IH xi Delta Hxi HD.
    exact (nf_clift _ _ _ _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E) (IH xi Delta Hxi HD)).
  - intros Gamma c u e _ IH xi Delta Hxi HD; exact (nf_ne_el _ _ _ _ (IH xi Delta Hxi HD)).
  - (* nf_conv *)
    intros Gamma A A' u u' t _ IH E EA xi Delta Hxi HD.
    exact (nf_conv _ _ _ _ _ _ (IH xi Delta Hxi HD) (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)
      (ty_eq_ren _ _ _ _ _ _ Hxi HD EA)).
  - intros Gamma _ xi Delta Hxi HD; exact (nt_bool _ HD).
  - intros Gamma _ xi Delta Hxi HD; exact (nt_s1 _ HD).
  - intros Gamma l _ xi Delta Hxi HD; exact (nt_U _ _ HD).
  - intros Gamma l c e _ IH xi Delta Hxi HD; exact (nt_el _ _ _ _ (IH xi Delta Hxi HD)).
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
  - intros Gamma c T f B es T' f' B' _ IH xi Delta Hxi HD.
    exact (nt_glue _ _ _ _ _ _ _ _ _ (IH xi Delta Hxi HD)).
  - intros Gamma C C2 C' _ IH E xi Delta Hxi HD.
    exact (nt_conv _ _ _ _ (IH xi Delta Hxi HD) (ty_eq_ren _ _ _ _ _ _ Hxi HD E)).
  - (* ng_parts *)
    intros Gamma c T f B es T' f' B' Hw Hc Hces Hesc _ IHT _ IHf _ IHB xi Delta Hxi HD.
    pose proof (wf_ty_ren _ _ _ _ _ Hxi HD Hw) as Hw'.
    specialize (IHT xi Delta Hxi HD); specialize (IHf xi Delta Hxi HD).
    specialize (IHB xi Delta Hxi HD); rewrite ty_ren_equiv in IHf.
    cbn [ty_ren] in Hw'; exact (ng_parts _ _ _ _ _ _ _ _ _ Hw' Hc Hces Hesc IHT IHf IHB).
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

(** [true] stays its own normal form after weakening. *)
Example nf_of_true_weaken : nf_of [TBool] TBool (tm_ren S ttrue) (tm_ren S ttrue).
Proof.
  apply (nf_of_ren S [] [TBool] TBool); [| | exact nf_of_true].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_bool; constructor.
Qed.

(** A code stays its own normal form at its universe after weakening. *)
Example nf_of_cbool_weaken : nf_of [TS1] (TU 0) (tm_ren S (cbool 0)) (tm_ren S (cbool 0)).
Proof.
  apply (nf_of_ren S [] [TS1] (TU 0)); [| | exact nf_of_cbool].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_s1; constructor.
Qed.
