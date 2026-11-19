(** Presupposition of C5's judgments: every judgment presupposes its
    context; a typed term, its type; an equality of types, both types;
    and an equality of terms, its type and the typing of both sides.
    The rules of equality type only their left sides, so the right
    side of each is typed here, rule by rule, as in C4's
    Presupposition.v (CartesianUniverses), with the rules of natural
    numbers, the empty type, unit, sums and identity types added.

    Source: Written here, following C4's Presupposition.v
    (CartesianUniverses), for the rules of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §§2.1–2.14 and 2.16 (pp. 435–455), which
    presents judgments whose presuppositions hold by construction. The
    equality [E_idJ_pair] is typed through [has_ty_idJ_pair]
    (TransportTyping.v), whose [sdata] the induction hypothesis on the
    rule's equation under the cofibration supplies; the congruences of
    the eliminators, through ElimEqTyping.v.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export TypingInversion ComPiSigmaTyping ComPathTyping
  ComGlueTyping GlueTyping CircleTyping ComUTyping CodeInversion ElimEqTyping.
From Loquat.CartesianTarget Require Import CtxConv.
Import ListNotations.

(** * Contexts *)

Corollary has_ty_wf_ctx phi Gamma t A : has_ty phi Gamma t A -> wf_ctx phi Gamma.
Proof. apply judg_wf_ctx. Qed.

(** * Presupposition *)

Theorem judg_presup :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> True) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> wf_ty phi Gamma A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A ->
     wf_ty phi Gamma A /\ has_ty phi Gamma t A /\ has_ty phi Gamma u A).
Proof.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le)))) as Lty.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le)))) as Ltm.
  pose proof (proj1 (proj2 (proj2 judg_cof_le))) as Lhas.
  pose proof (proj1 (proj2 judg_cof_le)) as Lwf.
  apply judg_mut; try (intros; exact I).
  (* Typing: the type. *)
  - (* T_var *)
    intros phi Gamma n A HG _ Hn; exact (in_ctx_wf _ _ _ _ HG Hn).
  - (* T_true *)
    intros phi Gamma HG _; now apply W_bool.
  - (* T_false *)
    intros phi Gamma HG _; now apply W_bool.
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC _ Hu _ _ _ _ _.
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hu) HC Hu).
  - (* T_lam *)
    intros phi Gamma A B t HA _ HB _ _ _; now apply W_pi.
  - (* T_app *)
    intros phi Gamma A B t u _ HP Hu _; apply wf_pi_inv in HP as [_ HB].
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hu) HB Hu).
  - (* T_pair *)
    intros phi Gamma A B u v HA _ HB _ _ _ _ _; now apply W_sigma.
  - (* T_fst *)
    intros phi Gamma A B t _ HS; exact (proj1 (wf_sigma_inv _ _ _ _ HS)).
  - (* T_snd *)
    intros phi Gamma A B t Ht HS; apply wf_sigma_inv in HS as [_ HB].
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Ht) HB (T_fst _ _ _ _ _ Ht)).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 HA _ _ _ _ (_ & _ & Ha0) _ (_ & _ & Ha1); now apply W_path.
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ HP; apply wf_path_inv in HP as (HA & _).
    exact (wf_ty_dsubst1 _ _ _ r HA).
  - (* T_com *)
    intros phi Gamma A r r' a t b HA _ _ _ _ _ _ _; exact (wf_ty_dsubst1 _ _ _ r' HA).
  - (* T_glue *)
    intros phi Gamma a T f B t u Hw _ _ _ _ _ _ _; exact Hw.
  - (* T_unglue *)
    intros phi Gamma a T f B g HG _ _ _ _ _; exact (proj1 (wf_glue_inv _ _ _ _ _ _ HG)).
  - (* T_base *)
    intros phi Gamma HG _; now apply W_s1.
  - (* T_loop *)
    intros phi Gamma r HG _; now apply W_s1.
  - (* T_s1ind *)
    intros phi Gamma C b l x HC _ _ _ _ _ _ _ _ _ Hx _.
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hx) HC Hx).
  - (* T_abort *)
    intros phi Gamma A _ HA _; exact HA.
  - (* T_split *)
    intros phi Gamma A a t b u _ HA _ _ _ _ _ _ _; exact HA.
  - (* T_conv *)
    intros phi Gamma t A B _ _ _ [_ HB]; exact HB.
  (* Codes: the universe. *)
  - (* T_cU *)
    intros phi Gamma l j HG _ _; now apply W_U.
  - (* T_cbool *)
    intros phi Gamma l HG _; now apply W_U.
  - (* T_cs1 *)
    intros phi Gamma l HG _; now apply W_U.
  - (* T_cpi *)
    intros phi Gamma l a b Ha _ _ _; exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)).
  - (* T_csigma *)
    intros phi Gamma l a b Ha _ _ _; exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)).
  - (* T_cpath *)
    intros phi Gamma l a a0 a1 _ _ Ha0 _ _ _; exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha0)).
  - (* T_cglue *)
    intros phi Gamma l c t f b Hb _ _ _ _ _; exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Hb)).
  - (* T_clift *)
    intros phi Gamma l a Ha _; exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)).
  (* Natural numbers, the empty type, unit, sums and identity types. *)
  - (* T_zero *)
    intros phi Gamma HG _; now apply W_nat.
  - (* T_succ *)
    intros phi Gamma u Hu _; exact (W_nat _ _ (has_ty_wf_ctx _ _ _ _ Hu)).
  - (* T_natrec *)
    intros phi Gamma C z s n HC _ _ _ _ _ Hn _.
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hn) HC Hn).
  - (* T_emptyrec *)
    intros phi Gamma C e HC _ He _.
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ He) HC He).
  - (* T_star *)
    intros phi Gamma HG _; now apply W_unit.
  - (* T_inl *)
    intros phi Gamma A B t HA _ HB _ _ _; now apply W_sum.
  - (* T_inr *)
    intros phi Gamma A B t HA _ HB _ _ _; now apply W_sum.
  - (* T_sumrec *)
    intros phi Gamma A B C l r s HC _ _ _ _ _ _ _ _ _ Hs _.
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hs) HC Hs).
  - (* T_idpair *)
    intros phi Gamma A a0 a1 a p Hw _ _ _ _ _; exact Hw.
  - (* T_idJ *)
    intros phi Gamma A a0 a1 C c p Hp HT _ _ HS _ HC _ _ _ _ _.
    destruct (wf_id_inv _ _ _ _ _ HT) as (_ & Ha0 & _).
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hp) HC
             (has_ty_pair_singleton _ _ _ _ _ _ HS Ha0 Hp)).
  - (* T_cnat *)
    intros phi Gamma l HG _; now apply W_U.
  - (* T_cempty *)
    intros phi Gamma l HG _; now apply W_U.
  - (* T_cunit *)
    intros phi Gamma l HG _; now apply W_U.
  - (* T_csum *)
    intros phi Gamma l a b Ha _ _ _; exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)).
  - (* T_cid *)
    intros phi Gamma l a a0 a1 Ha _ _ _ _ _; exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)).
  (* Equality of types: both sides. *)
  - (* TE_refl *)
    intros phi Gamma A HA _; now split.
  - (* TE_sym *)
    intros phi Gamma A B _ [HA HB]; now split.
  - (* TE_trans *)
    intros phi Gamma A B C _ [HA _] _ [_ HC]; now split.
  - (* TE_pi *)
    intros phi Gamma A A' B B' HA _ HAA' [_ HA'] _ [HB HB'].
    split; [now apply W_pi |]; apply W_pi; [exact HA' |].
    exact (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA' (TE_sym _ _ _ _ HAA') _ HB').
  - (* TE_sigma *)
    intros phi Gamma A A' B B' HA _ HAA' [_ HA'] _ [HB HB'].
    split; [now apply W_sigma |]; apply W_sigma; [exact HA' |].
    exact (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA' (TE_sym _ _ _ _ HAA') _ HB').
  - (* TE_path *)
    intros phi Gamma A A' a0 a0' a1 a1' HAA' [HA HA'] _ (_ & Ha0 & Ha0') _ (_ & Ha1 & Ha1').
    split; [now apply W_path |]; apply W_path; [exact HA' | |].
    + apply T_conv with (ty_dsubst1 d0 A); [exact Ha0' | exact (ty_eq_dsubst1 _ _ _ _ d0 HAA')].
    + apply T_conv with (ty_dsubst1 d1 A); [exact Ha1' | exact (ty_eq_dsubst1 _ _ _ _ d1 HAA')].
  - (* TE_glue *)
    intros phi Gamma a a' T T' f f' B B' Hw _ Ha Ha' HTT [_ HT'] _ (_ & _ & Hf') HBB [_ HB'].
    split; [exact Hw |].
    destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (HB & HT & _).
    assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
    apply W_glue; [exact HB' | exact (Lwf _ _ _ HT' _ Hle) |].
    apply (fun H => Lhas _ _ _ _ H _ Hle), T_conv with (equiv T B); [exact Hf' |].
    apply equiv_eq; [exact HT | exact (Lwf _ _ _ HB _ (cof_le_tl _ _)) | exact HTT |].
    exact (Lty _ _ _ _ HBB _ (cof_le_tl _ _)).
  - (* TE_glue_face *)
    intros phi Gamma a T f B Hw _ Ha; split; [exact Hw |].
    destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & HT & _).
    exact (Lwf _ _ _ HT _ (cof_le_cut _ _ Ha)).
  - (* TE_absurd *)
    intros phi Gamma A B _ HA _ HB _; now split.
  - (* TE_split *)
    intros phi Gamma A B a b _ HA _ HB _ _ _ _ _; now split.
  - (* TE_El *)
    intros phi Gamma l a a' _ (_ & Ha & Ha'); split; eapply W_El; eassumption.
  - (* TE_El_U *)
    intros phi Gamma l j HG Hj; split; [apply (W_El _ _ l), T_cU; assumption | now apply W_U].
  - (* TE_El_bool *)
    intros phi Gamma l HG; split; [apply (W_El _ _ l), T_cbool, HG | now apply W_bool].
  - (* TE_El_s1 *)
    intros phi Gamma l HG; split; [apply (W_El _ _ l), T_cs1, HG | now apply W_s1].
  - (* TE_El_pi *)
    intros phi Gamma l a b Hc _; split; [eapply W_El; exact Hc |].
    destruct (cpi_inv _ _ _ _ _ Hc) as (l0 & Ha & Hb).
    apply W_pi; eapply W_El; eassumption.
  - (* TE_El_sigma *)
    intros phi Gamma l a b Hc _; split; [eapply W_El; exact Hc |].
    destruct (csigma_inv _ _ _ _ _ Hc) as (l0 & Ha & Hb).
    apply W_sigma; eapply W_El; eassumption.
  - (* TE_El_path *)
    intros phi Gamma l a a0 a1 Hc _; split; [eapply W_El; exact Hc |].
    destruct (cpath_inv _ _ _ _ _ _ Hc) as (l0 & Ha & Ha0 & Ha1).
    apply W_path; [eapply W_El; exact Ha | exact Ha0 | exact Ha1].
  - (* TE_El_glue *)
    intros phi Gamma l c t f b Hc _; split; [eapply W_El; exact Hc |].
    destruct (cglue_inv _ _ _ _ _ _ _ Hc) as (l0 & Hb & Ht & Hf).
    apply W_glue; [eapply W_El; exact Hb | eapply W_El; exact Ht | exact Hf].
  - (* TE_El_lift *)
    intros phi Gamma l a Ha _; split; [apply (W_El _ _ (S l)), T_clift, Ha | eapply W_El; exact Ha].
  - (* TE_sum *)
    intros phi Gamma A A' B B' _ [HA HA'] _ [HB HB']; split; now apply W_sum.
  - (* TE_id *)
    intros phi Gamma A A' a0 a0' a1 a1' HAA' [HA HA'] _ (_ & H0 & H0') _ (_ & H1 & H1').
    split; [now apply W_id |]; apply W_id; [exact HA' | |]; apply T_conv with A; assumption.
  - (* TE_El_nat *)
    intros phi Gamma l HG; split; [apply (W_El _ _ l), T_cnat, HG | now apply W_nat].
  - (* TE_El_empty *)
    intros phi Gamma l HG; split; [apply (W_El _ _ l), T_cempty, HG | now apply W_empty].
  - (* TE_El_unit *)
    intros phi Gamma l HG; split; [apply (W_El _ _ l), T_cunit, HG | now apply W_unit].
  - (* TE_El_sum *)
    intros phi Gamma l a b Hc _; split; [eapply W_El; exact Hc |].
    destruct (csum_inv _ _ _ _ _ Hc) as (l0 & Ha & Hb).
    apply W_sum; eapply W_El; eassumption.
  - (* TE_El_id *)
    intros phi Gamma l a a0 a1 Hc _; split; [eapply W_El; exact Hc |].
    destruct (cid_inv _ _ _ _ _ _ Hc) as (l0 & Ha & Ha0 & Ha1).
    apply W_id; [eapply W_El; exact Ha | exact Ha0 | exact Ha1].
  (* Equality of terms: the type and both sides. *)
  - (* E_refl *)
    intros phi Gamma t A Ht HA; now repeat split.
  - (* E_sym *)
    intros phi Gamma t u A _ (HA & Ht & Hu); now repeat split.
  - (* E_trans *)
    intros phi Gamma t u v A _ (HA & Ht & _) _ (_ & _ & Hv); now repeat split.
  - (* E_conv *)
    intros phi Gamma t u A B _ (_ & Ht & Hu) HAB [_ HB].
    repeat split; [exact HB | apply T_conv with A; assumption | apply T_conv with A; assumption].
  - (* E_if *)
    intros phi Gamma C C' u u' v1 v1' v2 v2' HCC' [HC HC'] Hu (_ & Hu1 & Hu2)
      _ (_ & Hv11 & Hv12) _ (_ & Hv21 & Hv22).
    pose proof (has_ty_wf_ctx _ _ _ _ Hu1) as HG.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HC Hu1) | now apply T_if |].
    apply T_conv with (ty_subst1 u' C').
    + apply T_if; [exact HC' | exact Hu2 | |].
      * apply T_conv with (ty_subst1 ttrue C); [exact Hv12 |].
        exact (ty_eq_subst1 _ _ _ _ _ _ HG HCC' (T_true _ _ HG)).
      * apply T_conv with (ty_subst1 tfalse C); [exact Hv22 |].
        exact (ty_eq_subst1 _ _ _ _ _ _ HG HCC' (T_false _ _ HG)).
    + apply TE_trans with (ty_subst1 u C').
      * exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC' Hu1 Hu)).
      * exact (TE_sym _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG HCC' Hu1)).
  - (* E_lam *)
    intros phi Gamma A B t t' HA _ _ (HB & Ht1 & Ht2).
    repeat split; [now apply W_pi | now apply T_lam | now apply T_lam].
  - (* E_app *)
    intros phi Gamma A B t t' u u' _ (HP & Ht1 & Ht2) Hu (_ & Hu1 & Hu2).
    pose proof (has_ty_wf_ctx _ _ _ _ Hu1) as HG; apply wf_pi_inv in HP as [_ HB].
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HB Hu1) | eapply T_app; eassumption |].
    apply T_conv with (ty_subst1 u' B); [eapply T_app; eassumption |].
    exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HB Hu1 Hu)).
  - (* E_pair *)
    intros phi Gamma A B u u' v v' HA _ HB _ Hu (_ & Hu1 & Hu2) _ (_ & Hv1 & Hv2).
    pose proof (has_ty_wf_ctx _ _ _ _ Hu1) as HG.
    repeat split; [now apply W_sigma | now apply T_pair |].
    apply T_pair; [exact HA | exact HB | exact Hu2 |].
    apply T_conv with (ty_subst1 u B); [exact Hv2 |].
    exact (ty_eq_subst1_arg _ _ _ _ _ _ HG HB Hu1 Hu).
  - (* E_fst *)
    intros phi Gamma A B t t' _ (HS & Ht1 & Ht2).
    repeat split; [exact (proj1 (wf_sigma_inv _ _ _ _ HS)) | eapply T_fst; eassumption
      | eapply T_fst; eassumption].
  - (* E_snd *)
    intros phi Gamma A B t t' Ht (HS & Ht1 & Ht2).
    pose proof (has_ty_wf_ctx _ _ _ _ Ht1) as HG; apply wf_sigma_inv in HS as [_ HB].
    repeat split;
      [exact (wf_ty_subst1 _ _ _ _ _ HG HB (T_fst _ _ _ _ _ Ht1)) | eapply T_snd; eassumption |].
    apply T_conv with (ty_subst1 (fst t') B); [eapply T_snd; eassumption |].
    exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HB (T_fst _ _ _ _ _ Ht1)
                             (E_fst _ _ _ _ _ _ Ht))).
  - (* E_plam *)
    intros phi Gamma A t t' a0 a1 Hp HP Ht (HA & Ht1 & Ht2).
    repeat split; [exact HP | exact Hp |]; apply T_plam; [exact HA | exact Ht2 | |].
    + apply E_trans with (tm_dsubst1 d0 t);
        [exact (E_sym _ _ _ _ _ (tm_eq_dsubst1 _ _ _ _ _ d0 Ht)) |].
      exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_path_beta _ _ _ _ _ _ d0 Hp Ht1))
               (E_papp0 _ _ _ _ _ _ Hp)).
    + apply E_trans with (tm_dsubst1 d1 t);
        [exact (E_sym _ _ _ _ _ (tm_eq_dsubst1 _ _ _ _ _ d1 Ht)) |].
      exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_path_beta _ _ _ _ _ _ d1 Hp Ht1))
               (E_papp1 _ _ _ _ _ _ Hp)).
  - (* E_papp *)
    intros phi Gamma A a0 a1 t t' r r' _ (HP & Ht1 & Ht2) Hr.
    apply wf_path_inv in HP as (HA & _).
    repeat split; [exact (wf_ty_dsubst1 _ _ _ r HA) | eapply T_papp; exact Ht1 |].
    apply T_conv with (ty_dsubst1 r' A); [eapply T_papp; exact Ht2 |].
    exact (TE_sym _ _ _ _ (ty_eq_dim _ _ _ _ Hr _ HA)).
  - (* E_com *)
    intros phi Gamma A A' r r1 r' r1' a a' t t' b b' Hc HAr' HAA' [_ HA']
      Hrr1 Hrr1' Haa' Ha'a Ht (_ & _ & Ht2) Hb (_ & _ & Hb2).
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hc) as (HA & _ & _ & Htb).
    repeat split; [exact HAr' | exact Hc |].
    (* At [r] the line [A'] at [r1] is the line [A]. *)
    assert (Hr : ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r1 A'))
      by exact (TE_trans _ _ _ _ _ (ty_eq_dsubst1 _ _ _ _ r HAA') (ty_eq_dim _ _ _ _ Hrr1 _ HA')).
    apply T_conv with (ty_dsubst1 r1' A').
    + apply T_com; [exact HA' | | |].
      * apply T_conv with A; [exact (Lhas _ _ _ _ Ht2 _ (cof_le_swap _ _ _ (entails_shift _ _ Ha'a))) |].
        exact (Lty _ _ _ _ HAA' _ (cof_le_tl _ _)).
      * exact (T_conv _ _ _ _ _ Hb2 Hr).
      * (* The tube at [r1] is the base: [t'] at [r1] is [t'] at [r], which
           is [t] at [r], which is [b] and so [b']. *)
        apply (Ltm (a :: phi)); [| exact (cof_le_swap _ _ _ Ha'a)].
        apply E_conv with (ty_dsubst1 r A);
          [| exact (Lty _ _ _ _ Hr _ (cof_le_tl _ _))].
        apply E_trans with (tm_dsubst1 r t');
          [apply E_sym, (tm_eq_dim _ _ _ _ (entails_le _ _ _ Hrr1 (cof_le_tl _ _)) _ _ Ht2) |].
        apply E_trans with (tm_dsubst1 r t); [exact (E_sym _ _ _ _ _ (tm_eq_dsubst1 (a :: phi) _ _ _ _ r Ht)) |].
        apply E_trans with b; [exact Htb | exact (Ltm _ _ _ _ _ Hb _ (cof_le_tl _ _))].
    + apply TE_trans with (ty_dsubst1 r' A');
        [exact (TE_sym _ _ _ _ (ty_eq_dim _ _ _ _ Hrr1' _ HA')) |].
      exact (TE_sym _ _ _ _ (ty_eq_dsubst1 _ _ _ _ r' HAA')).
  - (* E_split *)
    intros phi Gamma A a a' t t' b b' u u' Hs HA Haa' Ha'a Hbb' Hb'b Ht (_ & _ & Ht2)
      Hu (_ & _ & Hu2).
    destruct (split_inv _ _ _ _ _ _ _ Hs) as (Hab & _ & _ & Htu).
    repeat split; [exact HA | exact Hs |].
    assert (Hle : cof_le (b' :: a' :: phi) (b :: a :: phi)).
    { intros c [<- | [<- | Hc]].
      - apply (entails_weaken _ _ Hb'b); intros x [<- | Hx]; [now left | now right; right].
      - apply (entails_weaken _ _ Ha'a); intros x [<- | Hx]; [now right; left | now right; right].
      - now apply Entailment.E_hyp; right; right. }
    apply T_split.
    + apply (Entailment.E_or_elim _ a b); [| | exact Hab].
      * apply Entailment.E_or_l, Haa'.
      * apply Entailment.E_or_r, Hbb'.
    + exact HA.
    + exact (Lhas _ _ _ _ Ht2 _ (cof_le_swap _ _ _ Ha'a)).
    + exact (Lhas _ _ _ _ Hu2 _ (cof_le_swap _ _ _ Hb'b)).
    + apply E_trans with t; [apply E_sym |].
      { apply (Ltm _ _ _ _ _ Ht); intros c [<- | Hc]; [| now apply Entailment.E_hyp; right; right].
        apply (entails_weaken _ _ Ha'a); intros x [<- | Hx]; [now right; left | now right; right]. }
      apply E_trans with u; [exact (Ltm _ _ _ _ _ Htu _ Hle) |].
      apply (Ltm _ _ _ _ _ Hu); intros c [<- | Hc]; [| now apply Entailment.E_hyp; right; right].
      apply (entails_weaken _ _ Hb'b); intros x [<- | Hx]; [now left | now right; right].
  - (* E_glue *)
    intros phi Gamma a a' T f B t t' u u' Hw _ Ha Ha' Htt (_ & Ht1 & Ht2) Huu (_ & Hu1 & Hu2)
      Htu _.
    destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (_ & _ & Hf).
    destruct (glue_cof_conv _ _ _ _ _ _ _ Hw Ha Ha') as [Hw' HE].
    assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
    repeat split; [exact Hw | now apply T_glue |].
    apply T_conv with (TGlue a' T f B); [| exact HE].
    apply T_glue; [exact Hw' | exact Hu2 | exact (Lhas _ _ _ _ Ht2 _ Hle) |].
    apply (fun H => Ltm _ _ _ _ _ H _ Hle).
    apply E_trans with (app (equiv_fun f) t);
      [exact (tm_eq_equiv_app _ _ _ _ _ _ _ Hf (E_sym _ _ _ _ _ Htt)) |].
    apply E_trans with u; [exact Htu |].
    exact (Ltm _ _ _ _ _ Huu _ (cof_le_tl _ _)).
  - (* E_unglue *)
    intros phi Gamma a a' T f f' B g g' Hg HG Ha Ha' Hff (_ & Hf1 & Hf2) _ (_ & _ & Hg2).
    destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & _).
    repeat split; [exact HB | exact (T_unglue _ _ _ _ _ _ _ HG Hf1 Hg) |].
    assert (Hf2' : has_ty (a' :: phi) Gamma f' (equiv T B))
      by exact (Lhas _ _ _ _ Hf2 _ (cof_le_swap _ _ _ Ha')).
    apply (T_unglue _ _ _ T); [| exact Hf2' |].
    { apply W_glue; [exact HB | exact (Lwf _ _ _ HT _ (cof_le_swap _ _ _ Ha')) | exact Hf2']. }
    apply T_conv with (TGlue a T f B); [exact Hg2 |].
    apply TE_glue;
      [exact HG | exact Ha | exact Ha' | now apply TE_refl | exact Hff | now apply TE_refl].
  - (* E_cpi *)
    intros phi Gamma l a a' b b' Ha _ Eaa (_ & _ & Ha') _ (_ & Hb & Hb').
    pose proof (has_ty_wf_ctx _ _ _ _ Ha) as HG.
    repeat split; [now apply W_U | apply T_cpi; assumption |].
    apply T_cpi; [exact Ha' |].
    apply (has_ty_binder _ _ (TEl a)); [exact HG | eapply W_El; exact Ha' | | exact Hb'].
    apply TE_sym, (TE_El _ _ l), Eaa.
  - (* E_csigma *)
    intros phi Gamma l a a' b b' Ha _ Eaa (_ & _ & Ha') _ (_ & Hb & Hb').
    pose proof (has_ty_wf_ctx _ _ _ _ Ha) as HG.
    repeat split; [now apply W_U | apply T_csigma; assumption |].
    apply T_csigma; [exact Ha' |].
    apply (has_ty_binder _ _ (TEl a)); [exact HG | eapply W_El; exact Ha' | | exact Hb'].
    apply TE_sym, (TE_El _ _ l), Eaa.
  - (* E_cpath *)
    intros phi Gamma l a a' a0 a0' a1 a1' Eaa (_ & Ha & Ha') _ (_ & Ha0 & Ha0') _ (_ & Ha1 & Ha1').
    pose proof (has_ty_wf_ctx _ _ _ _ Ha0) as HG.
    repeat split; [now apply W_U | now apply T_cpath |].
    apply T_cpath; [exact Ha' | |].
    + apply T_conv with (TEl (tm_dsubst1 d0 a)); [exact Ha0' |].
      apply (TE_El _ _ l); exact (tm_eq_dsubst1 _ _ _ _ _ d0 Eaa).
    + apply T_conv with (TEl (tm_dsubst1 d1 a)); [exact Ha1' |].
      apply (TE_El _ _ l); exact (tm_eq_dsubst1 _ _ _ _ _ d1 Eaa).
  - (* E_cglue *)
    intros phi Gamma l c c' t t' f f' b b' Hg HU Hc Hc' Ett (_ & Ht & Ht') _ (_ & _ & Hf')
      Ebb (_ & Hb & Hb').
    assert (Hle : cof_le (c' :: phi) (c :: phi)) by exact (cof_le_swap _ _ _ Hc').
    repeat split; [exact HU | exact Hg |].
    apply T_cglue; [exact Hb' | exact (Lhas _ _ _ _ Ht' _ Hle) |].
    apply (fun H => Lhas _ _ _ _ H _ Hle), T_conv with (equiv (TEl t) (TEl b)); [exact Hf' |].
    apply equiv_eq; [eapply W_El; exact Ht | eapply W_El; exact (Lhas _ _ _ _ Hb _ (cof_le_tl _ _))
      | apply (TE_El _ _ l), Ett |].
    apply (TE_El _ _ l); exact (Ltm _ _ _ _ _ Ebb _ (cof_le_tl _ _)).
  - (* E_cglue_face *)
    intros phi Gamma l c t f b Hb _ Ht _ Hf _ Hc.
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Hb)) | now apply T_cglue |].
    exact (has_ty_cof_cut _ _ _ _ _ Hc Ht).
  - (* E_clift *)
    intros phi Gamma l a a' _ (_ & Ha & Ha').
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)) | now apply T_clift
      | now apply T_clift].
  - (* E_succ *)
    intros phi Gamma u u' _ (_ & Hu1 & Hu2).
    repeat split; [exact (W_nat _ _ (has_ty_wf_ctx _ _ _ _ Hu1)) | now apply T_succ | now apply T_succ].
  - (* E_natrec *)
    intros phi Gamma C C' z z' s s' n n' HC _ HCC' [_ HC'] _ (_ & Hz1 & Hz2) _ (_ & Hs1 & Hs2)
      En (_ & Hn1 & Hn2).
    pose proof (has_ty_wf_ctx _ _ _ _ Hn1) as HG.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HC Hn1) | now apply T_natrec |].
    exact (has_ty_natrec_eq _ _ _ _ _ _ _ _ HG HCC' HC' Hz2 Hs2 Hn1 En Hn2).
  - (* E_emptyrec *)
    intros phi Gamma C C' e e' HCC' [HC HC'] Ee (_ & He1 & He2).
    pose proof (has_ty_wf_ctx _ _ _ _ He1) as HG.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HC He1) | now apply T_emptyrec |].
    exact (T_conv _ _ _ _ _ (T_emptyrec _ _ _ _ HC' He2)
             (ty_eq_motive _ _ TEmpty _ _ _ _ HG HCC' HC' He1 Ee)).
  - (* E_inl *)
    intros phi Gamma A B t t' HA _ HB _ _ (_ & Ht1 & Ht2).
    repeat split; [now apply W_sum | now apply T_inl | now apply T_inl].
  - (* E_inr *)
    intros phi Gamma A B t t' HA _ HB _ _ (_ & Ht1 & Ht2).
    repeat split; [now apply W_sum | now apply T_inr | now apply T_inr].
  - (* E_sumrec *)
    intros phi Gamma A B C C' l l' r r' s s' HCC' [HC HC'] HA _ HB _ _ (_ & Hl1 & Hl2)
      _ (_ & Hr1 & Hr2) Es (_ & Hs1 & Hs2).
    pose proof (has_ty_wf_ctx _ _ _ _ Hs1) as HG.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HC Hs1)
      | exact (T_sumrec _ _ A B C l r s HC HA HB Hl1 Hr1 Hs1) |].
    exact (has_ty_sumrec_eq _ _ _ _ _ _ _ _ _ _ HG HA HB HCC' HC' Hl2 Hr2 Hs1 Es Hs2).
  - (* E_idpair *)
    intros phi Gamma A a0 a1 a a' p p' Hi HT Hc E (_ & _ & Hp2) Eq _.
    destruct Hc as [_ Hc2]; repeat split; [exact HT | exact Hi |].
    apply T_idpair; [exact HT | exact Hp2 |].
    apply E_trans with p.
    + exact (E_sym _ _ _ _ _ (Ltm _ _ _ _ _ E _ (cof_le_tl _ _))).
    + exact (Ltm _ _ _ _ _ Eq _ (cof_le_swap _ _ _ Hc2)).
  - (* E_idJ *)
    intros phi Gamma A A' a0 a1 C C' c c' p p' HAA' [HA HA'] Ep (HT & Hp1 & Hp2) HS _
      HCC' [HC HC'] _ (_ & Hc1 & Hc2).
    pose proof (has_ty_wf_ctx _ _ _ _ Hp1) as HG.
    destruct (wf_id_inv _ _ _ _ _ HT) as (_ & Ha0 & Ha1).
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HC (has_ty_pair_singleton _ _ _ _ _ _ HS Ha0 Hp1))
      | exact (T_idJ _ _ A a0 a1 C c p Hp1 HA HS HC Hc1 HT) |].
    exact (has_ty_idJ_eq _ _ _ _ _ _ _ _ _ _ _ HG HA HA' HAA' Ha0 Ha1 HS HC HC' HCC' Hc2 Ep Hp1 Hp2).
  - (* E_csum *)
    intros phi Gamma l a a' b b' _ (_ & Ha1 & Ha2) _ (_ & Hb1 & Hb2).
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha1)) | now apply T_csum | now apply T_csum].
  - (* E_cid *)
    intros phi Gamma l a a' a0 a0' a1 a1' Eaa (_ & Ha & Ha') _ (_ & H0 & H0') _ (_ & H1 & H1').
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)) | now apply T_cid |].
    apply T_cid; [exact Ha' | |]; apply T_conv with (TEl a); try assumption; exact (TE_El _ _ l _ _ Eaa).
  - (* E_if_true *)
    intros phi Gamma C v1 v2 Hif HT.
    destruct (if_inv _ _ _ _ _ _ _ Hif) as (_ & _ & Hv1 & _); now repeat split.
  - (* E_if_false *)
    intros phi Gamma C v1 v2 Hif HT.
    destruct (if_inv _ _ _ _ _ _ _ Hif) as (_ & _ & _ & Hv2); now repeat split.
  - (* E_natrec_zero *)
    intros phi Gamma C z s Hn HT.
    destruct (natrec_inv _ _ _ _ _ _ _ Hn) as (_ & Hz & _ & _); now repeat split.
  - (* E_natrec_succ *)
    intros phi Gamma C z s n Hs HT; repeat split; [exact HT | exact Hs |].
    exact (has_ty_natrec_succ _ _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hs) Hs).
  - (* E_unit_eta *)
    intros phi Gamma t Ht HT.
    repeat split; [exact HT | exact Ht | exact (T_star _ _ (has_ty_wf_ctx _ _ _ _ Ht))].
  - (* E_sumrec_inl *)
    intros phi Gamma A B C l r t HC _ HA _ HB _ Hl _ Hr _ Ht _.
    pose proof (T_inl _ _ _ _ _ HA HB Ht) as Hi.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Ht) HC Hi)
      | exact (T_sumrec _ _ A B C l r _ HC HA HB Hl Hr Hi)
      | exact (has_ty_sumrec_inl _ _ _ _ _ _ Hl Ht)].
  - (* E_sumrec_inr *)
    intros phi Gamma A B C l r t HC _ HA _ HB _ Hl _ Hr _ Ht _.
    pose proof (T_inr _ _ _ _ _ HA HB Ht) as Hi.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Ht) HC Hi)
      | exact (T_sumrec _ _ A B C l r _ HC HA HB Hl Hr Hi)
      | exact (has_ty_sumrec_inr _ _ _ _ _ _ Hr Ht)].
  - (* E_idJ_pair *)
    intros phi Gamma A a0 a1 C c a p HT _ Hp _ Eq (_ & _ & Hcst) HA _ HS _ HC _ Hc _.
    destruct (wf_id_inv _ _ _ _ _ HT) as (_ & Ha0 & Ha1).
    assert (D : sdata phi Gamma A a0 a1 a p) by (repeat split; assumption).
    pose proof (T_idpair _ _ _ _ _ _ _ HT Hp Eq) as Hi.
    pose proof (has_ty_pair_singleton _ _ _ _ _ _ HS Ha0 Hi) as Hs.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hp) HC Hs)
      | exact (T_idJ _ _ A a0 a1 C c _ Hi HA HS HC Hc HT)
      | exact (has_ty_idJ_pair _ _ _ _ _ _ _ _ _ D HS HC Hc)].
  - (* E_app_beta *)
    intros phi Gamma A B t u HA _ Ht HB Hu _.
    pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HB Hu) | apply T_app with A; [now apply T_lam | exact Hu]
      | exact (has_ty_subst1 _ _ _ _ _ _ HG Ht Hu)].
  - (* E_lam_eta *)
    intros phi Gamma A B t Ht HP.
    pose proof (has_ty_wf_ctx _ _ _ _ Ht) as HG; pose proof (wf_pi_inv _ _ _ _ HP) as [HA HB].
    pose proof (C_cons _ _ _ HG HA) as HG1.
    repeat split; [exact HP | exact Ht |]; apply T_lam; [exact HA | exact HB |].
    rewrite <- (ty_subst1_var0_shift B); eapply T_app;
      [exact (has_ty_weaken _ _ _ _ _ Ht HG1) | apply T_var; [exact HG1 | constructor]].
  - (* E_fst_beta *)
    intros phi Gamma A B u v HA _ HB _ Hu _ Hv _.
    repeat split; [exact HA | eapply T_fst, T_pair; eassumption | exact Hu].
  - (* E_snd_beta *)
    intros phi Gamma A B u v HA _ HB _ Hu _ Hv _.
    pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG; pose proof (T_pair _ _ _ _ _ _ HA HB Hu Hv) as Hp.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HB Hu) | | exact Hv].
    apply T_conv with (ty_subst1 (fst (pair u v)) B); [eapply T_snd, Hp |].
    exact (ty_eq_subst1_arg _ _ _ _ _ _ HG HB (T_fst _ _ _ _ _ Hp)
             (E_fst_beta _ _ _ _ _ _ HA HB Hu Hv)).
  - (* E_pair_eta *)
    intros phi Gamma A B t Ht HS; pose proof (wf_sigma_inv _ _ _ _ HS) as [HA HB].
    repeat split; [exact HS | exact Ht |].
    apply T_pair; [exact HA | exact HB | exact (T_fst _ _ _ _ _ Ht) | exact (T_snd _ _ _ _ _ Ht)].
  - (* E_path_beta *)
    intros phi Gamma A a0 a1 t r Hp HP Ht _.
    pose proof (wf_path_inv _ _ _ _ _ HP) as (HA & _).
    repeat split; [exact (wf_ty_dsubst1 _ _ _ r HA) | eapply T_papp; exact Hp |].
    exact (has_ty_dsubst1 _ _ _ _ r Ht).
  - (* E_path_eta *)
    intros phi Gamma A a0 a1 t Ht HP.
    repeat split; [exact HP | exact Ht |].
    pose proof (has_ty_dshift _ _ _ _ Ht) as Hs; cbn [ty_dshift ty_dsubst] in Hs.
    apply T_plam; [exact (proj1 (wf_path_inv _ _ _ _ _ HP)) | | |].
    + pose proof (T_papp _ _ _ _ _ _ (dvar 0) Hs) as H; rewrite ty_dsubst1_fill in H; exact H.
    + unfold tm_dsubst1 at 1; cbn [tm_dsubst]; fold (tm_dsubst1 d0 (tm_dshift t)).
      rewrite tm_dsubst1_shift; exact (E_papp0 _ _ _ _ _ _ Ht).
    + unfold tm_dsubst1 at 1; cbn [tm_dsubst]; fold (tm_dsubst1 d1 (tm_dshift t)).
      rewrite tm_dsubst1_shift; exact (E_papp1 _ _ _ _ _ _ Ht).
  - (* E_papp0 *)
    intros phi Gamma A a0 a1 t Ht HP; destruct (wf_path_inv _ _ _ _ _ HP) as (HA & Ha0 & _).
    repeat split; [exact (wf_ty_dsubst1 _ _ _ d0 HA) | eapply T_papp; exact Ht | exact Ha0].
  - (* E_papp1 *)
    intros phi Gamma A a0 a1 t Ht HP; destruct (wf_path_inv _ _ _ _ _ HP) as (HA & _ & Ha1).
    repeat split; [exact (wf_ty_dsubst1 _ _ _ d1 HA) | eapply T_papp; exact Ht | exact Ha1].
  - (* E_glue_face *)
    intros phi Gamma a T f B t u Hg HG Ha; repeat split; [exact HG | exact Hg |].
    destruct (glue_inv _ _ _ _ _ _ Hg) as (T1 & f1 & B1 & Hw1 & Ht & HE).
    apply T_conv with (TGlue a T1 f1 B1); [| exact HE].
    apply T_conv with T1; [exact (has_ty_cof_cut _ _ _ _ _ Ha Ht) |].
    apply TE_sym, TE_glue_face; [exact Hw1 | exact Ha].
  - (* E_unglue_face *)
    intros phi Gamma a T f B g Hg HG Ha.
    destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & _ & Hf).
    repeat split; [exact HB | exact (T_unglue _ _ _ _ _ _ _ HG Hf Hg) |].
    apply (has_ty_equiv_app _ _ T); [exact (has_ty_cof_cut _ _ _ _ _ Ha Hf) |].
    exact (T_conv _ _ _ _ _ Hg (TE_glue_face _ _ _ _ _ _ HG Ha)).
  - (* E_unglue_beta *)
    intros phi Gamma a T f B t u Hw _ Hu _ Ht _ Htu _.
    destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (HB & _ & Hf).
    repeat split; [exact HB | | exact Hu].
    exact (T_unglue _ _ _ _ _ _ _ Hw Hf (T_glue _ _ _ _ _ _ _ _ Hw Hu Ht Htu)).
  - (* E_glue_eta *)
    intros phi Gamma a T f B g Hg HG.
    destruct (wf_glue_inv _ _ _ _ _ _ HG) as (_ & HT & Hf).
    assert (Hga : has_ty (a :: phi) Gamma g (TGlue a T f B))
      by exact (Lhas _ _ _ _ Hg _ (cof_le_tl _ _)).
    assert (Haa : entails (a :: phi) a) by (apply E_hyp; now left).
    repeat split; [exact HG | exact Hg |].
    apply T_glue; [exact HG | exact (T_unglue _ _ _ _ _ _ _ HG Hf Hg) | |].
    + apply (T_conv _ _ _ _ _ Hga), TE_glue_face; [| exact Haa].
      exact (Lwf _ _ _ HG _ (cof_le_tl _ _)).
    + apply E_sym; exact (E_unglue_face _ _ _ _ _ _ _ Hga Haa).
  - (* E_com_refl *)
    intros phi Gamma A r r' a t b Hc HAr' Hrr'.
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hc) as (HA & _ & Hb & _).
    repeat split; [exact HAr' | exact Hc |].
    exact (T_conv _ _ _ _ _ Hb (ty_eq_dim _ _ _ _ Hrr' _ HA)).
  - (* E_com_tube *)
    intros phi Gamma A r r' a t b Hc HAr' Ha.
    destruct (com_inv _ _ _ _ _ _ _ _ _ Hc) as (_ & Ht & _ & _).
    repeat split; [exact HAr' | exact Hc |].
    exact (has_ty_cof_cut _ _ _ _ _ Ha (has_ty_dsubst1 (a :: phi) _ _ _ r' Ht)).
  - (* E_com_true *)
    intros phi Gamma r r' a t b Hc HT _ _ _ _.
    repeat split; [exact HT | exact Hc | apply T_true, (has_ty_wf_ctx _ _ _ _ Hc)].
  - (* E_com_false *)
    intros phi Gamma r r' a t b Hc HT _ _ _ _.
    repeat split; [exact HT | exact Hc | apply T_false, (has_ty_wf_ctx _ _ _ _ Hc)].
  - (* E_com_zero *)
    intros phi Gamma r r' a t b Hc HT _ _ _ _.
    repeat split; [exact HT | exact Hc | apply T_zero, (has_ty_wf_ctx _ _ _ _ Hc)].
  - (* E_com_succ *)
    intros phi Gamma r r' a t b t' b' Hc HT Hc' _ _ _ _ _.
    repeat split; [exact HT | exact Hc | now apply T_succ].
  - (* E_com_inl *)
    intros phi Gamma A B r r' a t b t' b' Hc HT Hc' _ _ _ _ _.
    repeat split; [exact HT | exact Hc |].
    change (ty_dsubst1 r' (TSum A B)) with (TSum (ty_dsubst1 r' A) (ty_dsubst1 r' B)) in HT |- *.
    destruct (wf_sum_inv _ _ _ _ HT) as [HA HB]; exact (T_inl _ _ _ _ _ HA HB Hc').
  - (* E_com_inr *)
    intros phi Gamma A B r r' a t b t' b' Hc HT Hc' _ _ _ _ _.
    repeat split; [exact HT | exact Hc |].
    change (ty_dsubst1 r' (TSum A B)) with (TSum (ty_dsubst1 r' A) (ty_dsubst1 r' B)) in HT |- *.
    destruct (wf_sum_inv _ _ _ _ HT) as [HA HB]; exact (T_inr _ _ _ _ _ HA HB Hc').
  - (* E_com_id *)
    intros phi Gamma A a0 a1 r r' a t b ct t' cb b' Hc HT Hc' _ _ _ _ _.
    repeat split; [exact HT | exact Hc | exact Hc'].
  - (* E_com_pi *)
    intros phi Gamma A B r r' a t b Hc HT; repeat split; [exact HT | exact Hc |].
    exact (has_ty_com_pi _ _ _ _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hc)
             (com_inv _ _ _ _ _ _ _ _ _ Hc)).
  - (* E_com_sigma *)
    intros phi Gamma A B r r' a t b Hc HT; repeat split; [exact HT | exact Hc |].
    exact (has_ty_com_sigma _ _ _ _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hc)
             (com_inv _ _ _ _ _ _ _ _ _ Hc)).
  - (* E_com_path *)
    intros phi Gamma A a0 a1 r r' a t b Hc HT; repeat split; [exact HT | exact Hc |].
    exact (has_ty_com_path _ _ _ _ _ _ _ _ _ _ (com_inv _ _ _ _ _ _ _ _ _ Hc)).
  - (* E_com_glue *)
    intros phi Gamma a T f B r r' c t b Hc HT; repeat split; [exact HT | exact Hc |].
    exact (has_ty_com_glue _ _ _ _ _ _ _ _ _ _ _ (com_inv _ _ _ _ _ _ _ _ _ Hc)).
  - (* E_com_U *)
    intros phi Gamma l r r' a t b Hc HT; repeat split; [exact HT | exact Hc |].
    exact (has_ty_com_u _ _ _ _ _ _ _ _ (com_inv _ _ _ _ _ _ _ _ _ Hc)).
  - (* E_loop *)
    intros phi Gamma r r' HG _ _; repeat split; [apply W_s1 | apply T_loop | apply T_loop];
      exact HG.
  - (* E_s1ind *)
    intros phi Gamma C C' b b' l l' x x' Hs HT HCC' [_ HC'] Hbb (_ & _ & Hb2)
      Hll (_ & _ & Hl2) Hxx (_ & _ & Hx2).
    repeat split; [exact HT | exact Hs |].
    exact (has_ty_s1ind_eq _ _ _ _ _ _ _ _ _ _ _ Hs HCC' HC' Hbb Hb2 Hll Hl2 Hxx Hx2).
  - (* E_loop_end *)
    intros phi Gamma r HG _ _; repeat split; [apply W_s1 | apply T_loop | apply T_base];
      exact HG.
  - (* E_s1ind_base *)
    intros phi Gamma C b l Hs HT; repeat split; [exact HT | exact Hs |].
    exact (proj1 (proj2 (s1ind_inv _ _ _ _ _ _ _ Hs))).
  - (* E_s1ind_loop *)
    intros phi Gamma C b l r Hs HT; repeat split; [exact HT | exact Hs |].
    exact (has_ty_s1ind_loop _ _ _ _ _ _ _ Hs).
  - (* E_s1ind_com *)
    intros phi Gamma C b l r r' a t u Hs HT; repeat split; [exact HT | exact Hs |].
    exact (has_ty_s1ind_com _ _ _ _ _ _ _ _ _ _ _ Hs).
  - (* E_lift_U *)
    intros phi Gamma l j HG Hj.
    repeat split; [now apply W_U | now apply T_clift, T_cU | apply T_cU; [exact HG | lia]].
  - (* E_lift_bool *)
    intros phi Gamma l HG.
    repeat split; [now apply W_U | now apply T_clift, T_cbool | now apply T_cbool].
  - (* E_lift_s1 *)
    intros phi Gamma l HG.
    repeat split; [now apply W_U | now apply T_clift, T_cs1 | now apply T_cs1].
  - (* E_lift_pi *)
    intros phi Gamma l a b Ha _ Hb _; pose proof (has_ty_wf_ctx _ _ _ _ Ha) as HG.
    assert (Ha1 : has_ty phi Gamma (clift a) (TU (S l))) by now apply T_clift.
    repeat split; [now apply W_U | now apply T_clift, T_cpi |].
    apply T_cpi; [exact Ha1 |].
    apply (has_ty_binder _ _ (TEl a)); [exact HG | eapply W_El; exact Ha1 | | now apply T_clift].
    exact (TE_El_lift _ _ _ _ Ha).
  - (* E_lift_sigma *)
    intros phi Gamma l a b Ha _ Hb _; pose proof (has_ty_wf_ctx _ _ _ _ Ha) as HG.
    assert (Ha1 : has_ty phi Gamma (clift a) (TU (S l))) by now apply T_clift.
    repeat split; [now apply W_U | now apply T_clift, T_csigma |].
    apply T_csigma; [exact Ha1 |].
    apply (has_ty_binder _ _ (TEl a)); [exact HG | eapply W_El; exact Ha1 | | now apply T_clift].
    exact (TE_El_lift _ _ _ _ Ha).
  - (* E_lift_path *)
    intros phi Gamma l a a0 a1 Ha _ Ha0 _ Ha1 _.
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha0)) | now apply T_clift, T_cpath |].
    apply T_cpath; [now apply T_clift | |].
    + apply T_conv with (TEl (tm_dsubst1 d0 a)); [exact Ha0 |].
      apply TE_sym; exact (TE_El_lift _ _ _ _ (has_ty_dsubst1 _ _ _ _ d0 Ha)).
    + apply T_conv with (TEl (tm_dsubst1 d1 a)); [exact Ha1 |].
      apply TE_sym; exact (TE_El_lift _ _ _ _ (has_ty_dsubst1 _ _ _ _ d1 Ha)).
  - (* E_lift_glue *)
    intros phi Gamma l c t f b Hb _ Ht _ Hf _.
    pose proof (has_ty_cof_weaken _ c _ _ _ Hb) as Hb1.
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Hb)) | now apply T_clift, T_cglue |].
    apply T_cglue; [now apply T_clift | now apply T_clift |].
    apply T_conv with (equiv (TEl t) (TEl b)); [exact Hf |].
    apply equiv_eq; [eapply W_El; exact Ht | eapply W_El; exact Hb1 | |];
      apply TE_sym; [exact (TE_El_lift _ _ _ _ Ht) | exact (TE_El_lift _ _ _ _ Hb1)].
  - (* E_lift_nat *)
    intros phi Gamma l HG; repeat split; [now apply W_U | now apply T_clift, T_cnat | now apply T_cnat].
  - (* E_lift_empty *)
    intros phi Gamma l HG; repeat split; [now apply W_U | now apply T_clift, T_cempty | now apply T_cempty].
  - (* E_lift_unit *)
    intros phi Gamma l HG; repeat split; [now apply W_U | now apply T_clift, T_cunit | now apply T_cunit].
  - (* E_lift_sum *)
    intros phi Gamma l a b Ha _ Hb _.
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)) | now apply T_clift, T_csum |].
    apply T_csum; now apply T_clift.
  - (* E_lift_id *)
    intros phi Gamma l a a0 a1 Ha _ H0 _ H1 _.
    repeat split; [exact (W_U _ _ _ (has_ty_wf_ctx _ _ _ _ Ha)) | now apply T_clift, T_cid |].
    apply T_cid; [now apply T_clift | |]; apply T_conv with (TEl a); try assumption;
      apply TE_sym; exact (TE_El_lift _ _ _ _ Ha).
  - (* E_absurd *)
    intros phi Gamma t A Hbot Ht HA; repeat split; [exact HA | exact Ht | now apply T_abort].
  - (* E_split_l *)
    intros phi Gamma A a t b u Hs HA Ha.
    destruct (split_inv _ _ _ _ _ _ _ Hs) as (_ & Ht & _ & _).
    repeat split; [exact HA | exact Hs | exact (has_ty_cof_cut _ _ _ _ _ Ha Ht)].
  - (* E_split_r *)
    intros phi Gamma A a t b u Hs HA Hb.
    destruct (split_inv _ _ _ _ _ _ _ Hs) as (_ & _ & Hu & _).
    repeat split; [exact HA | exact Hs | exact (has_ty_cof_cut _ _ _ _ _ Hb Hu)].
  - (* E_split_eta *)
    intros phi Gamma A a t b Ht HA Hab; repeat split; [exact HA | exact Ht |].
    apply T_split; [exact Hab | exact HA | now apply has_ty_cof_weaken | now apply has_ty_cof_weaken |].
    apply Typing.E_refl, has_ty_cof_weaken, has_ty_cof_weaken, Ht.
Qed.
(** * Corollaries *)

Corollary has_ty_wf_ty phi Gamma t A : has_ty phi Gamma t A -> wf_ty phi Gamma A.
Proof. intros H; exact (proj1 (proj2 (proj2 judg_presup)) _ _ _ _ H). Qed.

Corollary ty_eq_wf_ty phi Gamma A B :
  ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B.
Proof. apply judg_presup. Qed.

Corollary tm_eq_has_ty phi Gamma t u A :
  tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A.
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 (proj2 judg_presup))) _ _ _ _ _ H)). Qed.

(** * Examples *)

(** The η-expansion of a variable of a function type is typed. *)
Example eta_typed :
  has_ty [] [TPi TBool TBool] (lam (app (tm_ren S (var 0)) (var 0))) (TPi TBool TBool).
Proof.
  assert (HG : wf_ctx [] [TPi TBool TBool])
    by (apply C_cons; [apply C_nil | apply W_pi; repeat constructor]).
  apply (tm_eq_has_ty _ _ _ _ _ (E_lam_eta _ _ _ _ _ (T_var _ _ _ _ HG (in_here _ _)))).
Qed.

(** The composition in a universe is typed, as its equation gives. *)
Example com_u_typed phi l r r' a t b :
  has_ty phi [] (com (TU l) r r' a t b) (TU l) -> has_ty phi [] (com_u r r' a t b) (TU l).
Proof. intros H; exact (proj2 (tm_eq_has_ty _ _ _ _ _ (E_com_U _ _ _ _ _ _ _ _ H))). Qed.
