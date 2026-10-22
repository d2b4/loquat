(** The fundamental lemma of C1c's completeness model: every judgment of
    C1c yields its motive (NbeFundMotive.v), so a typing and an equality
    of terms hold in the semantic judgments of NbeSemJudg.v at every
    substitution of dimensions, with their types valid there and in
    their components, and an equality of types gives a valid pair or
    absurd hypotheses. Each case instantiates the motives of its
    premises at a substitution of dimensions (NbeFundMotive.v's
    [cprep]), as DimStability.v's [judg_dsubst] does, and applies the
    semantic rule at the instance.

    Source: Written here, following C1b's NbeFundamental.v
    (CartesianPaths), after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorem 6.7 (fundamental), p. 29, published version.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeFundMotive, CartesianPiSigma.NbeSemVar,
    CartesianPiSigma.NbeSemIf, CartesianPiSigma.NbeSemPi,
    CartesianPiSigma.NbeSemSigma, CartesianPiSigma.NbeSemPath,
    CartesianPiSigma.NbeSemPathLam, CartesianPiSigma.NbeSemSplit,
    CartesianPiSigma.NbeSemCom, CartesianPiSigma.NbeSemComTypes,
    CartesianPiSigma.NbeSemComBool, CartesianPiSigma.NbeSemForm,
    CartesianPiSigma.Induction, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.SyntaxLaws, CartesianPiSigma.DimStability,
    CartesianInterval.Entailment, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianPiSigma Require Export NbeFundMotive.
From Loquat.CartesianPiSigma Require Import NbeSemVar NbeSemIf NbeSemPi NbeSemSigma NbeSemPath
  NbeSemPathLam NbeSemSplit NbeSemCom NbeSemComTypes NbeSemComBool NbeSemForm Induction
  ContextLaws SyntaxLaws DimStability.
Import ListNotations.

(** * The fundamental lemma *)

Theorem cfundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> cvctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> ckv phi Gamma A A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> cv_typing phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> ckva phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> cv_eq phi Gamma t u A).
Proof.
  apply judg_mut.
  - (* C_nil *) intros; exact I.
  - (* C_cons *) intros phi Gamma A _ HG _ HA; exact (conj HG HA).
  - (* W_bool *) intros phi Gamma _ HG; exact (ckv_bool _ _ (cvctx_csem _ _ HG)).
  - (* W_pi *) intros phi Gamma A B _ HA _ HB; exact (ckv_pi _ _ _ _ _ _ HA HB).
  - (* W_sigma *) intros phi Gamma A B _ HA _ HB; exact (ckv_sigma _ _ _ _ _ _ HA HB).
  - (* W_path *)
    intros phi Gamma A a0 a1 _ HA _ ((H0 & _) & _) _ ((H1 & _) & _); exact (ckv_path _ _ _ _ _ _ _ _ HA H0 H1).
  - (* T_var *)
    intros phi Gamma n A _ HG Hin; ctyping; split; [| exact (cvctx_var _ _ _ _ HG Hin)].
    intros zeta; apply csem_var; [exact (cvctx_csem _ _ HG zeta) | exact (in_ctx_dsubst _ _ _ _ Hin)].
  - (* T_true *)
    intros phi Gamma _ HG; ctyping; split; [| exact (ckv_bool _ _ (cvctx_csem _ _ HG))].
    intros zeta; exact (csem_true _ _ (cvctx_csem _ _ HG zeta)).
  - (* T_false *)
    intros phi Gamma _ HG; ctyping; split; [| exact (ckv_bool _ _ (cvctx_csem _ _ HG))].
    intros zeta; exact (csem_false _ _ (cvctx_csem _ _ HG zeta)).
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ HC _ Hu _ H1 _ H2; ctyping; split.
    + csem csem_if.
    + exact (ckv_subst1 _ _ _ _ _ _ (proj1 (proj1 Hu)) HC).
  - (* T_lam *)
    intros phi Gamma A B t _ HA _ Ht; ctyping; split.
    + pose proof (proj2 (proj1 Ht)) as KB; csem csem_lam.
    + exact (ckv_pi _ _ _ _ _ _ HA (proj2 (proj1 Ht))).
  - (* T_app *)
    intros phi Gamma A B t u _ Ht _ Hu; ctyping; destruct (ckv_pi_inv _ _ _ _ _ _ (proj2 (proj1 Ht))) as (KA & KB); split.
    + csem csem_app.
    + exact (ckv_subst1 _ _ _ _ _ _ (proj1 (proj1 Hu)) KB).
  - (* T_pair *)
    intros phi Gamma A B u v _ HA _ HB _ Hu _ Hv; ctyping; split.
    + csem csem_pair.
    + exact (ckv_sigma _ _ _ _ _ _ HA HB).
  - (* T_fst *)
    intros phi Gamma A B t _ Ht; ctyping; destruct (ckv_sigma_inv _ _ _ _ _ _ (proj2 (proj1 Ht))) as (KA & KB); split.
    + csem csem_fst.
    + exact KA.
  - (* T_snd *)
    intros phi Gamma A B t _ Ht; ctyping; destruct (ckv_sigma_inv _ _ _ _ _ _ (proj2 (proj1 Ht))) as (KA & KB); split.
    + csem csem_snd.
    + refine (ckv_subst1 _ _ _ _ _ _ _ KB); intros zeta.
      exact (csem_fst _ _ _ _ _ _ (proj1 (proj1 Ht) zeta)).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 _ Ht _ H0 _ H1; ctyping; split.
    + csem csem_plam.
    + refine (ckv_path _ _ _ _ _ _ _ _ (proj2 (proj1 Ht)) _ _); intros zeta;
        [exact (csem_tm_l _ _ _ _ _ (csem_tm_sym _ _ _ _ _ (proj1 H0 zeta)))
        | exact (csem_tm_l _ _ _ _ _ (csem_tm_sym _ _ _ _ _ (proj1 H1 zeta)))].
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ Ht; ctyping; pose proof (ckv_path_inv _ _ _ _ _ _ _ _ (proj2 (proj1 Ht))) as KA; split.
    + intros zeta; cprep zeta; eapply csem_papp; [eauto | apply Entailment.E_refl].
    + exact (ckv_dsubst1 _ _ _ _ _ KA).
  - (* T_com *)
    intros phi Gamma A r r' a t b _ HA _ Ht _ Hb _ Htb; split; [| split].
    + split; [| exact (ckv_dsubst1 _ _ _ _ _ HA)].
      pose proof (ckv_dc_line _ _ _ _ HA) as KA; csem csem_com.
    + intros ? ? ? ? E; discriminate E.
    + intros A1 r1 r1' a1 t1 b1 E; injection E as <- <- <- <- <- <-.
      exact (conj HA (conj (proj1 Ht) (conj (proj1 Hb) Htb))).
  - (* T_abort *)
    intros phi Gamma A Hb _ HA; ctyping; exact (cv_eq_absurd _ _ _ _ _ Hb).
  - (* T_split *)
    intros phi Gamma A a t b u Hab _ HA _ Ht _ Hu _ Htu; split; [| split].
    + split; [csem csem_split | exact HA].
    + intros a1 t1 b1 u1 E; injection E as <- <- <- <-; exact (conj Hab (conj (proj1 Hu) Htu)).
    + intros ? ? ? ? ? ? E; discriminate E.
  - (* T_conv *) intros phi Gamma t A B _ Ht _ HAB; exact (cv_typing_conv _ _ _ _ _ HAB Ht).
  - (* TE_refl *) intros phi Gamma A _ HA; right; exact HA.
  - (* TE_sym *) intros; apply ckva_sym; assumption.
  - (* TE_trans *) intros; eapply ckva_trans; eassumption.
  - (* TE_pi *)
    intros phi Gamma A A' B B' _ HA _ [Hb | KA] _ [Hb' | KB]; try (left; assumption).
    right; exact (ckv_pi _ _ _ _ _ _ KA KB).
  - (* TE_sigma *)
    intros phi Gamma A A' B B' _ HA _ [Hb | KA] _ [Hb' | KB]; try (left; assumption).
    right; exact (ckv_sigma _ _ _ _ _ _ KA KB).
  - (* TE_path *)
    intros phi Gamma A A' a0 a0' a1 a1' _ [Hb | KA] _ (H0 & _) _ (H1 & _);
      [left; exact (Stability.entails_unshift _ Hb) |].
    right; exact (ckv_path _ _ _ _ _ _ _ _ KA H0 H1).
  - (* TE_absurd *) intros; left; assumption.
  - (* TE_split *) intros; eapply ckva_split; eassumption.
  - (* E_refl *) intros phi Gamma t A _ Ht; exact (proj1 Ht).
  - (* E_sym *) intros; apply cv_eq_sym; assumption.
  - (* E_trans *) intros; eapply cv_eq_trans; eassumption.
  - (* E_conv *)
    intros phi Gamma t u A B _ H _ HAB; exact (cv_eq_conv _ _ _ _ _ _ _ (Stability.cof_le_refl _) HAB H).
  - (* E_if *)
    intros phi Gamma C C' u u' v1 v1' v2 v2' _ [Hb | KC] _ Hu _ H1 _ H2; [exact (cv_eq_absurd _ _ _ _ _ Hb) |].
    split.
    + csem csem_if.
    + exact (ckv_subst1 _ _ _ _ _ _ (proj1 (cv_eq_l _ _ _ _ _ Hu)) (ckv_l _ _ _ _ KC)).
  - (* E_lam *)
    intros phi Gamma A B t t' _ HA _ Ht; split.
    + csem csem_lam.
    + exact (ckv_pi _ _ _ _ _ _ HA (proj2 Ht)).
  - (* E_app *)
    intros phi Gamma A B t t' u u' _ Ht _ Hu; destruct (ckv_pi_inv _ _ _ _ _ _ (proj2 Ht)) as (KA & KB); split.
    + csem csem_app.
    + exact (ckv_subst1 _ _ _ _ _ _ (proj1 (cv_eq_l _ _ _ _ _ Hu)) KB).
  - (* E_pair *)
    intros phi Gamma A B u u' v v' _ HA _ HB _ Hu _ Hv; split.
    + csem csem_pair.
    + exact (ckv_sigma _ _ _ _ _ _ HA HB).
  - (* E_fst *)
    intros phi Gamma A B t t' _ Ht; destruct (ckv_sigma_inv _ _ _ _ _ _ (proj2 Ht)) as (KA & KB); split.
    + csem csem_fst.
    + exact KA.
  - (* E_snd *)
    intros phi Gamma A B t t' _ Ht; destruct (ckv_sigma_inv _ _ _ _ _ _ (proj2 Ht)) as (KA & KB); split.
    + csem csem_snd.
    + refine (ckv_subst1 _ _ _ _ _ _ _ KB); intros zeta.
      exact (csem_fst _ _ _ _ _ _ (proj1 (cv_eq_l _ _ _ _ _ Ht) zeta)).
  - (* E_plam *)
    intros phi Gamma A t t' a0 a1 _ Hp _ Ht; split.
    + csem csem_plam_cong.
    + exact (proj2 (proj1 Hp)).
  - (* E_papp *)
    intros phi Gamma A a0 a1 t t' r r' _ Ht Hr; pose proof (ckv_path_inv _ _ _ _ _ _ _ _ (proj2 Ht)) as KA; split.
    + csem csem_papp.
    + exact (ckv_dsubst1 _ _ _ _ _ KA).
  - (* E_com *)
    intros phi Gamma A A' r r1 r' r1' a a' t t' b b' _ (Hc & _ & Hcoh) _ [Hb | KA]
      Hr Hr' Ha Ha' _ Ht _ Hb';
      [exact (cv_eq_absurd _ _ _ _ _ (Stability.entails_unshift _ Hb)) |].
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & _ & _ & Htb); split; [| exact (proj2 Hc)].
    pose proof (ckv_dc_line _ _ _ _ KA) as KA'; clear Hc Hcoh; csem csem_com_cong.
  - (* E_split *)
    intros phi Gamma A a a' t t' b b' u u' _ (Hs & Hcoh & _) Ha Ha' Hb Hb' _ Ht _ Hu.
    destruct (Hcoh _ _ _ _ eq_refl) as (Hab & Hu1 & Htu); split; [| exact (proj2 Hs)].
    clear Hcoh; csem csem_split_cong.
  - (* E_if_true *)
    intros phi Gamma C v1 v2 _ H; split; [csem csem_if_true | exact (proj2 (proj1 H))].
  - (* E_if_false *)
    intros phi Gamma C v1 v2 _ H; split; [csem csem_if_false | exact (proj2 (proj1 H))].
  - (* E_app_beta *)
    intros phi Gamma A B t u _ HA _ Ht _ Hu; split.
    + csem csem_app_beta.
    + exact (ckv_subst1 _ _ _ _ _ _ (proj1 (proj1 Hu)) (proj2 (proj1 Ht))).
  - (* E_lam_eta *)
    intros phi Gamma A B t _ Ht; split; [csem csem_lam_eta | exact (proj2 (proj1 Ht))].
  - (* E_fst_beta *)
    intros phi Gamma A B u v _ HA _ HB _ Hu _ Hv; split; [csem csem_fst_beta | exact HA].
  - (* E_snd_beta *)
    intros phi Gamma A B u v _ HA _ HB _ Hu _ Hv; split.
    + csem csem_snd_beta.
    + exact (ckv_subst1 _ _ _ _ _ _ (proj1 (proj1 Hu)) HB).
  - (* E_pair_eta *)
    intros phi Gamma A B t _ Ht; split; [csem csem_pair_eta | exact (proj2 (proj1 Ht))].
  - (* E_path_beta *)
    intros phi Gamma A a0 a1 t r _ Ht; pose proof (ckv_path_inv _ _ _ _ _ _ _ _ (proj2 (proj1 Ht))) as KA; split.
    + csem csem_path_beta.
    + exact (ckv_dsubst1 _ _ _ _ _ KA).
  - (* E_path_eta *)
    intros phi Gamma A a0 a1 t _ Ht; split; [csem csem_path_eta | exact (proj2 (proj1 Ht))].
  - (* E_papp0 *)
    intros phi Gamma A a0 a1 t _ Ht; pose proof (ckv_path_inv _ _ _ _ _ _ _ _ (proj2 (proj1 Ht))) as KA; split.
    + csem (csem_papp_end false).
    + exact (ckv_dsubst1 _ _ _ _ _ KA).
  - (* E_papp1 *)
    intros phi Gamma A a0 a1 t _ Ht; pose proof (ckv_path_inv _ _ _ _ _ _ _ _ (proj2 (proj1 Ht))) as KA; split.
    + csem (csem_papp_end true).
    + exact (ckv_dsubst1 _ _ _ _ _ KA).
  - (* E_com_refl *)
    intros phi Gamma A r r' a t b _ (Hc & _ & Hcoh) Hr.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact (proj2 Hc)].
    pose proof (ckv_dc_line _ _ _ _ KA) as KA'; clear Hc Hcoh KA; csem csem_com_refl.
  - (* E_com_tube *)
    intros phi Gamma A r r' a t b _ (Hc & _ & Hcoh) Ha.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact (proj2 Hc)].
    pose proof (ckv_dc_line _ _ _ _ KA) as KA'; clear Hc Hcoh KA; csem csem_com_tube.
  - (* E_com_true *)
    intros phi Gamma r r' a t b _ (Hc & _ & Hcoh) _ Ht1 _ Hb1.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & Ht & Hb & Htb); split; [| exact (proj2 Hc)].
    clear Hc Hcoh; intros zeta; cprep zeta.
    eapply csem_com_bool_canon; [left; reflexivity | ..]; dnorm; eauto.
  - (* E_com_false *)
    intros phi Gamma r r' a t b _ (Hc & _ & Hcoh) _ Ht1 _ Hb1.
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & Ht & Hb & Htb); split; [| exact (proj2 Hc)].
    clear Hc Hcoh; intros zeta; cprep zeta.
    eapply csem_com_bool_canon; [right; reflexivity | ..]; dnorm; eauto.
  - (* E_com_pi *)
    intros phi Gamma A B r r' a t b _ (Hc & _ & Hcoh).
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact (proj2 Hc)].
    pose proof (ckv_dc_line _ _ _ _ KA) as KA'; clear Hc Hcoh KA; csem csem_com_pi.
  - (* E_com_sigma *)
    intros phi Gamma A B r r' a t b _ (Hc & _ & Hcoh).
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact (proj2 Hc)].
    pose proof (ckv_dc_line _ _ _ _ KA) as KA'; clear Hc Hcoh KA; csem csem_com_sigma.
  - (* E_com_path *)
    intros phi Gamma A a0 a1 r r' a t b _ (Hc & _ & Hcoh).
    destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & Ht & Hb & Htb); split; [| exact (proj2 Hc)].
    pose proof (ckv_dc_line _ _ _ _ KA) as KA'; clear Hc Hcoh KA; csem csem_com_path.
  - (* E_absurd *)
    intros phi Gamma t A Hb _ _; exact (cv_eq_absurd _ _ _ _ _ Hb).
  - (* E_split_l *)
    intros phi Gamma A a t b u _ (Hs & _) Ha; split; [csem csem_split_l | exact (proj2 Hs)].
  - (* E_split_r *)
    intros phi Gamma A a t b u _ (Hs & Hcoh & _) Hb.
    destruct (Hcoh _ _ _ _ eq_refl) as (Hab & Hu & Htu); split; [| exact (proj2 Hs)].
    clear Hcoh; csem csem_split_r.
  - (* E_split_eta *)
    intros phi Gamma A a t b _ Ht Hab; split; [csem csem_split_eta | exact (proj2 (proj1 Ht))].
Qed.
