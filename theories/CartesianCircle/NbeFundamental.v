(** The fundamental lemma of C3's completeness model: every judgment of
    C3 yields its motive (NbeFundMotive.v), so a typing and an equality
    of terms hold in the semantic judgments of NbeSemJudg.v at every
    substitution of dimensions, with their types valid there at every
    depth, and an equality of types is semantic and Kan at every
    substitution, both sides valid. Each case instantiates the motives
    of its premises at a substitution of dimensions (NbeFundMotive.v's
    [cprep]) and applies the semantic rule at the instance; the cases
    at equalities of types are NbeFundTyEq.v's, those at the rules of
    Glue types NbeFundGlue.v's, and those at the rules of the circle
    NbeFundS1.v's.

    Source: Written here, following C2's NbeFundamental.v
    (CartesianGlue), which follows C1c's (CartesianPiSigma), after Hu,
    Jang and Pientka, Normalization by evaluation for modal dependent
    type theory, JFP 33, 2023, §6.4, Theorem 6.7 (fundamental), p. 29,
    published version.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeFundTyEq, CartesianCircle.NbeFundGlue,
    CartesianCircle.NbeFundS1,
    CartesianCircle.NbeSemVar, CartesianCircle.NbeSemIf, CartesianCircle.NbeSemPi,
    CartesianCircle.NbeSemSigma, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeSemPathLam, CartesianCircle.NbeSemSplit,
    CartesianCircle.NbeSemCom, CartesianCircle.NbeSemComTypes,
    CartesianCircle.NbeSemComBool, CartesianCircle.NbeSemForm, CartesianCircle.NbeKanLineCong,
    CartesianCircle.Induction, CartesianCircle.ContextLaws,
    CartesianCircle.DimStability, CartesianInterval.Entailment,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianCircle Require Export NbeFundTyEq NbeFundGlue NbeFundS1.
From Loquat.CartesianCircle Require Import NbeSemVar NbeSemIf NbeSemPi NbeSemSigma NbeSemPath
  NbeSemPathLam NbeSemSplit NbeSemCom NbeSemComTypes NbeSemComBool NbeSemForm NbeKanLineCong Induction
  ContextLaws DimStability.
Import ListNotations.

(** The motive of the type of a typing. *)
Notation cv_typing_ty H := (proj2 (proj2 (proj2 (proj2 H)))).

(** * The fundamental lemma *)

Theorem cfundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> cvctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> cv_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> cv_typing phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> cv_tyeq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> cv_tmeq phi Gamma t u A).
Proof.
  apply judg_mut.
  - (* C_nil *) intros; exact I.
  - (* C_cons *) intros phi Gamma A _ HG _ HA; exact (conj HG HA).
  - (* W_bool *) intros phi Gamma _ HG; exact (cv_ty_bool _ _ (cvctx_csem _ _ HG)).
  - (* W_pi *) intros phi Gamma A B _ HA _ HB; exact (cv_ty_pi _ _ _ _ HA HB).
  - (* W_sigma *) intros phi Gamma A B _ HA _ HB; exact (cv_ty_sigma _ _ _ _ HA HB).
  - (* W_path *)
    intros phi Gamma A a0 a1 _ HA _ H0 _ H1; exact (cv_ty_path _ _ _ _ _ HA (proj1 H0) (proj1 H1)).
  - (* W_glue *) intros phi Gamma a T f B _ HB _ HT _ Hf; exact (cfund_glue_ty _ _ _ _ _ _ HB HT Hf).
  - (* W_s1 *) intros phi Gamma _ HG; exact (cfund_s1 _ _ HG).
  - (* T_var *)
    intros phi Gamma n A _ HG Hin; ctyping; [| exact (cvctx_var _ _ _ _ HG Hin)].
    intros zeta; apply csem_var; [exact (cvctx_csem _ _ HG zeta) | exact (in_ctx_dsubst _ _ _ _ Hin)].
  - (* T_true *)
    intros phi Gamma _ HG; ctyping; [| exact (cv_ty_bool _ _ (cvctx_csem _ _ HG))].
    intros zeta; exact (csem_true _ _ (cvctx_csem _ _ HG zeta)).
  - (* T_false *)
    intros phi Gamma _ HG; ctyping; [| exact (cv_ty_bool _ _ (cvctx_csem _ _ HG))].
    intros zeta; exact (csem_false _ _ (cvctx_csem _ _ HG zeta)).
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ HC _ Hu _ H1 _ H2; ctyping.
    + csem csem_if.
    + exact (cv_ty_subst1 _ _ _ _ _ (proj1 Hu) HC).
  - (* T_lam *)
    intros phi Gamma A B t _ HA _ Ht; pose proof (cv_typing_ty Ht) as KB; ctyping.
    + csem csem_lam.
    + exact (cv_ty_pi _ _ _ _ HA KB).
  - (* T_app *)
    intros phi Gamma A B t u _ Ht _ Hu.
    destruct (cv_ty_pi_inv _ _ _ _ (cv_typing_ty Ht)) as (KA & KB); ctyping.
    + csem csem_app.
    + exact (cv_ty_subst1 _ _ _ _ _ (proj1 Hu) KB).
  - (* T_pair *)
    intros phi Gamma A B u v _ HA _ HB _ Hu _ Hv; ctyping.
    + csem csem_pair.
    + exact (cv_ty_sigma _ _ _ _ HA HB).
  - (* T_fst *)
    intros phi Gamma A B t _ Ht; destruct (cv_ty_sigma_inv _ _ _ _ (cv_typing_ty Ht)) as (KA & KB); ctyping.
    + csem csem_fst.
    + exact KA.
  - (* T_snd *)
    intros phi Gamma A B t _ Ht; destruct (cv_ty_sigma_inv _ _ _ _ (cv_typing_ty Ht)) as (KA & KB); ctyping.
    + csem csem_snd.
    + refine (cv_ty_subst1 _ _ _ _ _ _ KB); intros zeta.
      exact (csem_fst _ _ _ _ _ _ (proj1 Ht zeta)).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 _ Ht _ H0 _ H1; pose proof (cv_typing_ty Ht) as KA; ctyping.
    + csem csem_plam.
    + refine (cv_ty_path _ _ _ _ _ KA _ _); intros zeta;
        [exact (csem_tm_l _ _ _ _ _ (csem_tm_sym _ _ _ _ _ (proj1 H0 zeta)))
        | exact (csem_tm_l _ _ _ _ _ (csem_tm_sym _ _ _ _ _ (proj1 H1 zeta)))].
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ Ht; pose proof (cv_ty_path_inv _ _ _ _ _ (cv_typing_ty Ht)) as KA; ctyping.
    + intros zeta; cprep zeta; eapply csem_papp; [eauto | apply Entailment.E_refl].
    + exact (cv_ty_dsubst1 _ _ _ _ KA).
  - (* T_com *)
    intros phi Gamma A r r' a t b _ HA _ Ht _ Hb _ Htb; split; [| split; [| split; [| split]]].
    + pose proof (ckv_dc_line _ _ _ _ (proj1 HA)) as KA; csem csem_com.
    + intros ? ? ? ? E; discriminate E.
    + intros A1 r1 r1' a1 t1 b1 E; injection E as <- <- <- <- <- <-.
      exact (conj HA (conj (proj1 Ht) (conj (proj1 Hb) (proj1 Htb)))).
    + intros ? ? ? ? E; discriminate E.
    + exact (cv_ty_dsubst1 _ _ _ _ HA).
  - (* T_glue *)
    intros phi Gamma a T f B t u _ KG _ Hu _ Ht _ Htu; exact (cfund_glue _ _ _ _ _ _ _ _ KG Hu Ht Htu).
  - (* T_unglue *) intros phi Gamma a T f B g _ Hf _ Hg; exact (cfund_unglue _ _ _ _ _ _ _ Hf Hg).
  - (* T_base *) intros phi Gamma _ HG; exact (cfund_base _ _ HG).
  - (* T_loop *) intros phi Gamma r _ HG; exact (cfund_loop _ _ _ HG).
  - (* T_s1ind *)
    intros phi Gamma C b l x _ HC _ Hb _ Hl _ H0 _ H1 _ Hx; exact (cfund_s1ind _ _ _ _ _ _ HC Hb Hl H0 H1 Hx).
  - (* T_abort *)
    intros phi Gamma A Hb _ HA; ctyping; [| exact HA].
    intros zeta; refine (csem_tm_absurd _ _ _ _ _ (proj1 (ckv_csv _ _ _ _ (proj1 HA) zeta)) _).
    exact (Stability.entails_subst _ _ Hb zeta).
  - (* T_split *)
    intros phi Gamma A a t b u Hab _ HA _ Ht _ Hu _ Htu; split; [| split; [| split; [| split]]].
    + csem csem_split.
    + intros a1 t1 b1 u1 E; injection E as <- <- <- <-; exact (conj Hab (conj (proj1 Hu) (proj1 Htu))).
    + intros ? ? ? ? ? ? E; discriminate E.
    + intros ? ? ? ? E; discriminate E.
    + exact HA.
  - (* T_conv *) intros phi Gamma t A B _ Ht _ HAB; exact (cv_typing_conv _ _ _ _ _ HAB Ht).
  - (* TE_refl *) intros phi Gamma A _ HA; exact (cv_tyeq_refl _ _ _ HA).
  - (* TE_sym *) intros; apply cv_tyeq_sym; assumption.
  - (* TE_trans *) intros; eapply cv_tyeq_trans; eassumption.
  - (* TE_pi *) intros phi Gamma A A' B B' _ _ _ HA _ HB; exact (cv_tyeq_pi _ _ _ _ _ _ HA HB).
  - (* TE_sigma *) intros phi Gamma A A' B B' _ _ _ HA _ HB; exact (cv_tyeq_sigma _ _ _ _ _ _ HA HB).
  - (* TE_path *)
    intros phi Gamma A A' a0 a0' a1 a1' _ HA _ H0 _ H1.
    exact (cv_tyeq_path _ _ _ _ _ _ _ _ HA (proj1 H0) (proj1 H1)).
  - (* TE_glue *)
    intros phi Gamma a a' T T' f f' B B' _ KG E1 E2 _ HT _ Hf _ HB.
    exact (cv_tyeq_glue _ _ _ _ _ _ _ _ _ _ KG E1 E2 HT (proj1 Hf) HB).
  - (* TE_glue_face *) intros phi Gamma a T f B _ KG Ha; exact (cv_tyeq_glue_face _ _ _ _ _ _ KG Ha).
  - (* TE_absurd *) intros phi Gamma A B Hb _ KA _ KB; exact (cv_tyeq_absurd _ _ _ _ Hb KA KB).
  - (* TE_split *)
    intros phi Gamma A B a b Hab _ KA _ KB _ Ha _ Hb; exact (cv_tyeq_split _ _ _ _ _ _ Hab KA KB Ha Hb).
  - (* E_refl *) intros phi Gamma t A _ Ht; exact (conj (proj1 Ht) (cv_typing_ty Ht)).
  - (* E_sym *) intros; apply cv_tmeq_sym; assumption.
  - (* E_trans *) intros; eapply cv_tmeq_trans; eassumption.
  - (* E_conv *) intros phi Gamma t u A B _ H _ HAB; exact (cv_tmeq_conv _ _ _ _ _ _ HAB H).
  - (* E_if *)
    intros phi Gamma C C' u u' v1 v1' v2 v2' _ HC _ Hu _ H1 _ H2; split.
    + csem csem_if.
    + exact (cv_ty_subst1 _ _ _ _ _ (cv_eq_l _ _ _ _ _ (proj1 Hu)) (proj1 (proj2 (proj2 HC)))).
  - (* E_lam *)
    intros phi Gamma A B t t' _ HA _ Ht; split.
    + csem csem_lam.
    + exact (cv_ty_pi _ _ _ _ HA (proj2 Ht)).
  - (* E_app *)
    intros phi Gamma A B t t' u u' _ Ht _ Hu; destruct (cv_ty_pi_inv _ _ _ _ (proj2 Ht)) as (KA & KB); split.
    + csem csem_app.
    + exact (cv_ty_subst1 _ _ _ _ _ (cv_eq_l _ _ _ _ _ (proj1 Hu)) KB).
  - (* E_pair *)
    intros phi Gamma A B u u' v v' _ HA _ HB _ Hu _ Hv; split.
    + csem csem_pair.
    + exact (cv_ty_sigma _ _ _ _ HA HB).
  - (* E_fst *)
    intros phi Gamma A B t t' _ Ht; destruct (cv_ty_sigma_inv _ _ _ _ (proj2 Ht)) as (KA & KB); split.
    + csem csem_fst.
    + exact KA.
  - (* E_snd *)
    intros phi Gamma A B t t' _ Ht; destruct (cv_ty_sigma_inv _ _ _ _ (proj2 Ht)) as (KA & KB); split.
    + csem csem_snd.
    + refine (cv_ty_subst1 _ _ _ _ _ _ KB); intros zeta.
      exact (csem_fst _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ (proj1 Ht) zeta)).
  - (* E_plam *)
    intros phi Gamma A t t' a0 a1 _ Hp _ Ht; split.
    + csem csem_plam_cong.
    + exact (cv_typing_ty Hp).
  - (* E_papp *)
    intros phi Gamma A a0 a1 t t' r r' _ Ht Hr; pose proof (cv_ty_path_inv _ _ _ _ _ (proj2 Ht)) as KA; split.
    + csem csem_papp.
    + exact (cv_ty_dsubst1 _ _ _ _ KA).
  - (* E_com *)
    intros phi Gamma A A' r r1 r' r1' a a' t t' b b' _ (Hc & _ & Hcoh & _ & KC) _ (HA & KA & _)
      Hr Hr' Ha Ha' _ Ht _ Hb'.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & _ & _ & Htb); split; [| exact KC].
    clear Hc Hcoh KC; intros zeta; pose proof (csv_dsubst (dup zeta) _ _ _ _ HA) as HA'.
    pose proof (ckanv_dsubst (dup zeta) _ _ _ _ KA) as KA'.
    clear HA KA; cprep zeta; eapply csem_com_cong; dnorm; eauto.
  - (* E_split *)
    intros phi Gamma A a a' t t' b b' u u' _ (Hs & Hcoh & _ & _ & KA) Ha Ha' Hb Hb' _ Ht _ Hu.
    destruct (Hcoh _ _ _ _ eq_refl) as (Hab & Hu1 & Htu); split; [| exact KA].
    clear Hcoh KA; csem csem_split_cong.
  - (* E_glue *)
    intros phi Gamma a a' T f B t t' u u' _ KG E1 E2 _ Ht _ Hu _ Htu.
    exact (cfund_glue_cong _ _ _ _ _ _ _ _ _ _ _ KG E1 E2 Ht Hu Htu).
  - (* E_unglue *)
    intros phi Gamma a a' T f f' B g g' _ Hg E1 E2 _ Hf _ Hgg.
    exact (cfund_unglue_cong _ _ _ _ _ _ _ _ _ _ Hg E1 E2 Hf Hgg).
  - (* E_if_true *)
    intros phi Gamma C v1 v2 _ H; split; [csem csem_if_true | exact (cv_typing_ty H)].
  - (* E_if_false *)
    intros phi Gamma C v1 v2 _ H; split; [csem csem_if_false | exact (cv_typing_ty H)].
  - (* E_app_beta *)
    intros phi Gamma A B t u _ HA _ Ht _ Hu; split.
    + csem csem_app_beta.
    + exact (cv_ty_subst1 _ _ _ _ _ (proj1 Hu) (cv_typing_ty Ht)).
  - (* E_lam_eta *)
    intros phi Gamma A B t _ Ht; split; [csem csem_lam_eta | exact (cv_typing_ty Ht)].
  - (* E_fst_beta *)
    intros phi Gamma A B u v _ HA _ HB _ Hu _ Hv; split; [csem csem_fst_beta | exact HA].
  - (* E_snd_beta *)
    intros phi Gamma A B u v _ HA _ HB _ Hu _ Hv; split.
    + csem csem_snd_beta.
    + exact (cv_ty_subst1 _ _ _ _ _ (proj1 Hu) HB).
  - (* E_pair_eta *)
    intros phi Gamma A B t _ Ht; split; [csem csem_pair_eta | exact (cv_typing_ty Ht)].
  - (* E_path_beta *)
    intros phi Gamma A a0 a1 t r _ Ht; pose proof (cv_ty_path_inv _ _ _ _ _ (cv_typing_ty Ht)) as KA; split.
    + csem csem_path_beta.
    + exact (cv_ty_dsubst1 _ _ _ _ KA).
  - (* E_path_eta *)
    intros phi Gamma A a0 a1 t _ Ht; split; [csem csem_path_eta | exact (cv_typing_ty Ht)].
  - (* E_papp0 *)
    intros phi Gamma A a0 a1 t _ Ht; pose proof (cv_ty_path_inv _ _ _ _ _ (cv_typing_ty Ht)) as KA; split.
    + csem (csem_papp_end false).
    + exact (cv_ty_dsubst1 _ _ _ _ KA).
  - (* E_papp1 *)
    intros phi Gamma A a0 a1 t _ Ht; pose proof (cv_ty_path_inv _ _ _ _ _ (cv_typing_ty Ht)) as KA; split.
    + csem (csem_papp_end true).
    + exact (cv_ty_dsubst1 _ _ _ _ KA).
  - (* E_glue_face *) intros phi Gamma a T f B t u _ H Ha; exact (cfund_glue_face _ _ _ _ _ _ _ _ H Ha).
  - (* E_unglue_face *) intros phi Gamma a T f B g _ H Ha; exact (cfund_unglue_face _ _ _ _ _ _ _ H Ha).
  - (* E_unglue_beta *)
    intros phi Gamma a T f B t u _ KG _ Hu _ Ht _ Htu; exact (cfund_unglue_beta _ _ _ _ _ _ _ _ KG Hu Ht Htu).
  - (* E_glue_eta *) intros phi Gamma a T f B g _ H; exact (cfund_glue_eta _ _ _ _ _ _ _ H).
  - (* E_com_refl *)
    intros phi Gamma A r r' a t b _ (Hc & _ & Hcoh & _ & KC) Hr.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact KC].
    pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; clear Hc Hcoh KA KC; csem csem_com_refl.
  - (* E_com_tube *)
    intros phi Gamma A r r' a t b _ (Hc & _ & Hcoh & _ & KC) Ha.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact KC].
    pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; clear Hc Hcoh KA KC; csem csem_com_tube.
  - (* E_com_true *)
    intros phi Gamma r r' a t b _ (Hc & _ & Hcoh & _ & KC) _ Ht1 _ Hb1.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & Ht & Hb & Htb); split; [| exact KC].
    clear Hc Hcoh KC; intros zeta; cprep zeta.
    eapply csem_com_bool_canon; [left; reflexivity | ..]; dnorm; eauto.
  - (* E_com_false *)
    intros phi Gamma r r' a t b _ (Hc & _ & Hcoh & _ & KC) _ Ht1 _ Hb1.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & Ht & Hb & Htb); split; [| exact KC].
    clear Hc Hcoh KC; intros zeta; cprep zeta.
    eapply csem_com_bool_canon; [right; reflexivity | ..]; dnorm; eauto.
  - (* E_com_pi *)
    intros phi Gamma A B r r' a t b _ (Hc & _ & Hcoh & _ & KC).
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact KC].
    pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; clear Hc Hcoh KA KC; csem csem_com_pi.
  - (* E_com_sigma *)
    intros phi Gamma A B r r' a t b _ (Hc & _ & Hcoh & _ & KC).
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact KC].
    pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; clear Hc Hcoh KA KC; csem csem_com_sigma.
  - (* E_com_path *)
    intros phi Gamma A a0 a1 r r' a t b _ (Hc & _ & Hcoh & _ & KC).
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact KC].
    pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; clear Hc Hcoh KA KC; csem csem_com_path.
  - (* E_com_glue *) intros phi Gamma a T f B r r' c t b _ H; exact (cfund_com_glue _ _ _ _ _ _ _ _ _ _ _ H).
  - (* E_loop *) intros phi Gamma r r' _ HG Hr; exact (cfund_loop_eq _ _ _ _ HG Hr).
  - (* E_s1ind *)
    intros phi Gamma C C' b b' l l' x x' _ Hs _ HC _ Hb _ Hl _ Hx.
    exact (cfund_s1ind_cong _ _ _ _ _ _ _ _ _ _ Hs HC Hb Hl Hx).
  - (* E_loop_end *) intros phi Gamma r _ HG Hr; exact (cfund_loop_end _ _ _ HG Hr).
  - (* E_s1ind_base *) intros phi Gamma C b l _ H; exact (cfund_s1ind_base _ _ _ _ _ H).
  - (* E_s1ind_loop *) intros phi Gamma C b l r _ H; exact (cfund_s1ind_loop _ _ _ _ _ _ H).
  - (* E_s1ind_com *) intros phi Gamma C b l r r' a t u _ H; exact (cfund_s1ind_com _ _ _ _ _ _ _ _ _ _ H).
  - (* E_absurd *)
    intros phi Gamma t A Hb _ Ht; split; [| exact (cv_typing_ty Ht)].
    intros zeta; refine (csem_tm_absurd _ _ _ _ _ (proj1 (ckv_csv _ _ _ _ (proj1 (cv_typing_ty Ht)) zeta)) _).
    exact (Stability.entails_subst _ _ Hb zeta).
  - (* E_split_l *)
    intros phi Gamma A a t b u _ (Hs & _ & _ & _ & KA) Ha; split; [csem csem_split_l | exact KA].
  - (* E_split_r *)
    intros phi Gamma A a t b u _ (Hs & Hcoh & _ & _ & KA) Hb.
    destruct (Hcoh _ _ _ _ eq_refl) as (Hab & Hu & Htu); split; [| exact KA].
    clear Hcoh KA; csem csem_split_r.
  - (* E_split_eta *)
    intros phi Gamma A a t b _ Ht Hab; split; [csem csem_split_eta | exact (cv_typing_ty Ht)].
Qed.
