(** The fundamental lemma of C1c's computability predicates for closed
    terms, after Huber: a type or term judged under cofibrations has a
    computable image under every instance of dimensions that satisfies
    them followed by every closed computable substitution of terms, and
    so does the type of a term and of each variable of a context.

    Source: Written here, following C1c's OpenFundamental.v, whose
    cases this file restates for the closed predicates
    (ClosedComputability.v, ClosedTypes.v), and C1b's Fundamental.v
    (CartesianPaths), and through them Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17),
    whose [Γ ⊨ a : A] includes the computability of [A] (Remark 4.2
    (5), p. 17), as the term clause here does. Each rule is answered by
    the lemma for it: [if] by Lemma 4.10 (p. 19, here ClosedIntro.v), Π
    and Σ by their computability at every stage (rules Pi-C and Si-C and
    their cases of elements, §3, pp. 6–7) with the β-equations, paths by
    Case Pa-C (§3, p. 8), [com] by Theorem 4.19 (1) (p. 23, here
    ClosedKanPi.v), and conversion by ClosedConversion.v. Judgmental
    equalities enter only through the closure of the predicates under
    them. Unlike C1b's, the lemma is stated for every context of terms,
    since Π and Σ bind variables of terms. Departure, as in
    OpenFundamental.v: Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16)
    quantifies over pairs of substitutions forced equal and relates the
    two images; the lemma here is unary, at one computable substitution
    of terms.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Decision.
From Loquat.CartesianPiSigma Require Export ClosedIntro.
From Loquat.CartesianPiSigma Require Import OpenInstances ContextLaws Injectivity KanTyping.
Import ListNotations.

(** * The fundamental lemma *)

Theorem fundamental_closed :
  (forall phi Gamma, wf_ctx phi Gamma -> forall rho tau,
     Instances.sat rho phi -> csub tau (dctx rho Gamma) ->
     forall n A, in_ctx Gamma n A -> ccompty (ty_subst tau (ty_dsubst rho A))) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> cfund_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall rho tau,
     Instances.sat rho phi -> csub tau (dctx rho Gamma) ->
     ccompty (ty_subst tau (ty_dsubst rho A)) /\
     ccomp (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t))) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  unfold cfund_ty; apply judg_mut; try (intros; exact I).
  - (* C_nil *)
    intros phi rho tau _ _ n A Hn; inversion Hn.
  - (* C_cons *)
    intros phi Gamma A _ IHG _ IHA rho tau Hs Hc n B Hn.
    cbn [map] in Hc; pose proof (csub_tail _ _ _ Hc) as Hc'.
    inversion Hn as [? ? | ? ? A' ? Hn']; subst; rewrite ty_dsubst_ren, ty_subst_ren.
    + exact (IHA _ _ Hs Hc').
    + exact (IHG _ _ Hs Hc' _ _ Hn').
  - (* W_bool *)
    intros; exact ccompty_bool_closed.
  - (* W_pi *)
    intros phi Gamma A B HA IHA HB IHB rho tau Hs Hc.
    pose proof (wf_ty_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _ (W_pi _ _ _ _ HA HB)) as Hw.
    cbn [ty_dsubst ty_subst] in Hw |- *; apply ccompty_pi.
    split; [exact Hw | exact (ccompfam_inst _ _ _ _ _ _ HA HB IHA IHB Hs Hc)].
  - (* W_sigma *)
    intros phi Gamma A B HA IHA HB IHB rho tau Hs Hc.
    pose proof (wf_ty_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _ (W_sigma _ _ _ _ HA HB))
      as Hw.
    cbn [ty_dsubst ty_subst] in Hw |- *; apply ccompty_sigma.
    split; [exact Hw | exact (ccompfam_inst _ _ _ _ _ _ HA HB IHA IHB Hs Hc)].
  - (* W_path *)
    intros phi Gamma A a0 a1 HA IHA Ha0 IHa0 Ha1 IHa1 rho tau Hs Hc.
    pose proof (wf_ty_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _
                  (W_path _ _ _ _ _ HA Ha0 Ha1)) as Hw.
    pose proof (proj2 (IHa0 rho tau Hs Hc)) as H0; pose proof (proj2 (IHa1 rho tau Hs Hc)) as H1.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H0, H1.
    cbn [ty_dsubst ty_subst] in Hw |- *; apply ccompty_path.
    split; [exact Hw | split; [| split; [exact H0 | exact H1]]].
    intros rho' r; rewrite ty_binder_inst.
    destruct (cbinder_inst phi Gamma rho tau rho' r Hs Hc) as [Hs' Hc'].
    exact (IHA _ _ Hs' Hc').
  - (* T_var *)
    intros phi Gamma n A _ IHG Hn rho tau Hs Hc; cbn [tm_subst tm_dsubst].
    split; [exact (IHG _ _ Hs Hc _ _ Hn) | exact (Hc n _ (in_ctx_dsubst _ _ _ _ Hn))].
  - (* T_true *)
    intros; split; [exact ccompty_bool_closed | exact ccomp_true].
  - (* T_false *)
    intros; split; [exact ccompty_bool_closed |].
    apply ccomp_bool; split; [apply T_false, C_nil |].
    exists tfalse; split; [now right | apply E_refl, T_false, C_nil].
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC IHC Hu IHu Hv1 IHv1 Hv2 IHv2 rho tau Hs Hc.
    pose proof (proj2 (IHu rho tau Hs Hc)) as Hu'; cbn [ty_dsubst ty_subst] in Hu'.
    pose proof (proj2 (IHv1 rho tau Hs Hc)) as H1; pose proof (proj2 (IHv2 rho tau Hs Hc)) as H2.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in H1, H2; cbn [tm_dsubst tm_subst] in H1, H2.
    cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_subst1, ty_subst_subst1.
    assert (HCu : ccompty (ty_subst1 (tm_subst tau (tm_dsubst rho u))
                             (ty_subst (up tau) (ty_dsubst rho C)))).
    { rewrite ty_subst1_up; exact (IHC rho _ Hs (csub_scons _ _ TBool _ Hc Hu')). }
    split; [exact HCu |].
    assert (HB : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
    apply ccomp_if; [| exact HCu | exact Hu' | exact H1 | exact H2].
    exact (wf_ty_os phi (TBool :: Gamma) rho (up tau) [TBool] Hs
             (subst_ok_up _ _ _ _ TBool (csub_ok _ _ Hc) HB) HB _ HC).
  - (* T_lam *)
    intros phi Gamma A B t HA IHA Ht IHt rho tau Hs Hc.
    pose proof (has_ty_wf_ty _ _ _ _ Ht) as HB.
    pose proof (has_ty_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _ _ (T_lam _ _ _ _ _ HA Ht))
      as Hl.
    cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hl |- *.
    split.
    { apply ccompty_pi; split; [exact (has_ty_wf_ty _ _ _ _ Hl) |].
      exact (ccompfam_inst _ _ _ _ _ _ HA HB IHA
               (fun rho tau Hs Hc => proj1 (IHt rho tau Hs Hc)) Hs Hc). }
    apply ccomp_pi; split; [exact Hl |]; intros rho' a Ha.
    pose proof (csub_stage _ _ _ rho' Hc) as Hc'.
    pose proof (sat_comp _ rho' _ Hs) as Hs'.
    cbn [tm_dsubst]; rewrite ty_cstage_up, tm_cstage_up, ty_subst1_up.
    rewrite ty_cstage in Ha.
    destruct (IHt _ _ Hs' (csub_scons _ _ _ _ Hc' Ha)) as [HT Hb].
    pose proof (wf_ty_os _ _ _ _ _ Hs' (csub_ok _ _ Hc') (C_nil []) _ HA) as HA'.
    pose proof (C_cons _ _ _ (C_nil []) HA') as HD.
    pose proof (has_ty_os phi (A :: Gamma) _ _ _ Hs'
                  (subst_ok_up _ _ _ _ _ (csub_ok _ _ Hc') HD) HD _ _ Ht) as Ht'.
    pose proof (E_app_beta _ _ _ _ _ _ HA' Ht' (ccomp_typed _ _ Ha)) as Hbeta.
    rewrite tm_subst1_up, ty_subst1_up in Hbeta.
    apply ccomp_tm_eq with (tm_subst (scons a (fun n => tm_dsubst rho' (tau n)))
                              (tm_dsubst (fun m => dsubst rho' (rho m)) t));
      [exact HT | exact Hb | apply E_sym, Hbeta | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hbeta))].
  - (* T_app *)
    intros phi Gamma A B t u _ IHt _ IHu rho tau Hs Hc.
    destruct (IHt rho tau Hs Hc) as [HT Ht']; destruct (IHu rho tau Hs Hc) as [_ Hu'].
    cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
    rewrite ty_dsubst_subst1, ty_subst_subst1.
    apply ccompty_pi in HT as (_ & Hf).
    destruct (ccompfam_here _ _ Hf) as (_ & Hf' & _).
    split; [exact (Hf' _ Hu') | exact (ccomp_app_here _ _ _ _ Ht' Hu')].
  - (* T_pair *)
    intros phi Gamma A B u v HA IHA HB IHB Hu IHu Hv IHv rho tau Hs Hc.
    pose proof (has_ty_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _ _
                  (T_pair _ _ _ _ _ _ HA HB Hu Hv)) as Hp.
    pose proof (ccompfam_inst _ _ _ _ _ _ HA HB IHA IHB Hs Hc) as Hf.
    pose proof (proj2 (IHu rho tau Hs Hc)) as Hu'.
    pose proof (proj2 (IHv rho tau Hs Hc)) as Hv'.
    rewrite ty_dsubst_subst1, ty_subst_subst1 in Hv'.
    cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
    assert (HT : ccompty (TSigma (ty_subst tau (ty_dsubst rho A))
                            (ty_subst (up tau) (ty_dsubst rho B))))
      by (apply ccompty_sigma; split; [exact (has_ty_wf_ty _ _ _ _ Hp) | exact Hf]).
    split; [exact HT | exact (ccomp_pair _ _ _ _ HT Hu' Hv')].
  - (* T_fst *)
    intros phi Gamma A B t _ IHt rho tau Hs Hc.
    destruct (IHt rho tau Hs Hc) as [HT Ht'].
    cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
    apply ccompty_sigma in HT as (_ & Hf).
    split; [exact (proj1 (ccompfam_here _ _ Hf)) | exact (proj1 (ccomp_proj _ _ _ Ht'))].
  - (* T_snd *)
    intros phi Gamma A B t _ IHt rho tau Hs Hc.
    destruct (IHt rho tau Hs Hc) as [HT Ht'].
    cbn [ty_dsubst ty_subst] in HT, Ht'; cbn [tm_dsubst tm_subst].
    rewrite ty_dsubst_subst1, ty_subst_subst1; cbn [tm_dsubst tm_subst].
    apply ccompty_sigma in HT as (_ & Hf).
    destruct (ccomp_proj _ _ _ Ht') as [H1 H2].
    split; [exact (proj1 (proj2 (ccompfam_here _ _ Hf)) _ H1) | exact H2].
  - (* T_plam *)
    intros phi Gamma A t a0 a1 Ht IHt H0 _ H1 _ rho tau Hs Hc.
    pose proof (has_ty_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _ _
                  (T_plam _ _ _ _ _ _ Ht H0 H1)) as Hp.
    cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
    apply (ccomp_plam _ _ _ _ Hp); intros rho' r.
    destruct (cbinder_inst phi Gamma rho tau rho' r Hs Hc) as [Hs' Hc'].
    destruct (IHt _ _ Hs' Hc') as [HT Hb].
    rewrite <- ty_binder_inst in HT, Hb; rewrite <- tm_binder_inst in Hb.
    split; [exact HT | exact Hb].
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ IHt rho tau Hs Hc.
    destruct (IHt rho tau Hs Hc) as [HT Ht']; cbn [ty_dsubst ty_subst] in HT, Ht'.
    apply ccompty_path in HT as (_ & HL & _); rewrite ccomp_path in Ht'.
    destruct Ht' as [_ Ht']; specialize (Ht' dvar (dsubst rho r)).
    specialize (HL dvar (dsubst rho r)); rewrite tm_dsubst_id in Ht'.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1; cbn [tm_dsubst tm_subst].
    split; [exact HL | exact Ht'].
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ rho tau Hs Hc.
    pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _
      (kan_ok_inst_ctx phi Gamma A r r' a t b rho (conj HA (conj Ht (conj Hb Htb))) Hs)
      (csub_ok _ _ Hc) (C_nil [])) as HK.
    assert (Hc' : csub (dlift tau) (dshift_ctx (dctx rho Gamma)))
      by (rewrite <- dctx_dshift; exact (csub_dsubst dshift _ _ Hc)).
    rewrite dshift_ctx_dsubst in Hc'.
    pose proof (IHA _ _ (sat_up _ _ Hs) Hc') as HL.
    cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
    split; [exact (ccompty_dsubst (dscons (dsubst rho r') dvar) _ HL) |].
    apply ccomp_com; [exact HK | exact HL | |].
    + intros theta Hth.
      rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
      apply IHt.
      * apply sat_cons; [exact (sat_comp _ _ _ (sat_up _ _ Hs)) |].
        rewrite <- csubst_comp, csubst_up_shift; exact Hth.
      * rewrite <- dctx_comp; exact (csub_dsubst theta _ _ Hc').
    + pose proof (proj2 (IHb rho tau Hs Hc)) as H.
      rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
  - (* T_abort *)
    intros phi Gamma A Hbot _ _ rho tau Hs Hc; exfalso.
    exact (Semantics.consistent (sat_entails _ _ _ Hs Hbot)).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA IHA Ht IHt Hu IHu Htu _ rho tau Hs Hc.
    pose proof (has_ty_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _ _
                  (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu)) as Hsp.
    pose proof (IHA rho tau Hs Hc) as HT.
    split; [exact HT |].
    cbn [tm_dsubst tm_subst] in *.
    destruct (Decision.entails_nil_or _ _ (sat_entails _ _ _ Hs Hab)) as [Ha | Hb].
    + apply ccomp_tm_eq with (tm_subst tau (tm_dsubst rho t));
        [exact HT | apply IHt; [now apply sat_cons | exact Hc] | | exact Hsp].
      apply E_sym, E_split_l; [exact Hsp | exact Ha].
    + apply ccomp_tm_eq with (tm_subst tau (tm_dsubst rho u));
        [exact HT | apply IHu; [now apply sat_cons | exact Hc] | | exact Hsp].
      apply E_sym, E_split_r; [exact Hsp | exact Hb].
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ rho tau Hs Hc.
    pose proof (ty_eq_os _ _ _ _ _ Hs (csub_ok _ _ Hc) (C_nil []) _ _ HAB) as HAB'.
    destruct (IHt rho tau Hs Hc) as [HT Ht'].
    split; [exact (ccompty_conv _ _ HAB' HT) | exact (ccomp_conv _ _ _ HAB' Ht')].
Qed.

(** A closed term is computable at its type, and so is the type. *)
Corollary ccomp_closed t A : has_ty [] [] t A -> ccompty A /\ ccomp A t.
Proof.
  intros Ht.
  pose proof (proj1 (proj2 (proj2 fundamental_closed)) _ _ _ _ Ht dvar var
                (fun c Hc => match Hc with end) csub_nil) as H.
  rewrite tm_dsubst_id, tm_subst_id, ty_dsubst_id, ty_subst_id in H; exact H.
Qed.
