(** Functionality of the substitution of terms in C5: two
    substitutions that send each variable to judgmentally equal terms
    give judgmentally equal instances of a well-formed type and of a
    typed term.

    Source: Written here, following C4's Functionality.v
    (CartesianUniverses), whose proof this extends with the rules of
    natural numbers, the empty type, unit, sums, Swan's identity types
    and their codes, and through it C3's (CartesianCircle) and C2's
    (CartesianGlue) and C1c's (CartesianPiSigma), and the functionality
    principles of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.5 (p. 441), which the paper states admissible for one
    variable and two equal types or terms, and which hold here for
    substitutions of every variable at one well-formed type or typed
    term, and its admissible substitution of terms (§2.6, p. 441). By
    induction on the typing derivation, each rule answered by its
    congruence rule; only the left substitution need be typed, since
    every rule of judgmental equality types only its left side.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Substitution.
Import ListNotations.

(** * Equal substitutions *)

(** [subst_eq φ τ τ' Γ Δ]: [τ] is a substitution from [Γ] to [Δ], and
    [τ'] sends each variable to a term equal to its image under [τ]. *)
Definition subst_eq (phi : list cof) (tau tau' : nat -> tm)
  (Gamma Delta : list ty) : Prop :=
  subst_ok phi tau Gamma Delta /\
  forall n A, in_ctx Gamma n A ->
    tm_eq phi Delta (tau n) (tau' n) (ty_subst tau A).

Lemma subst_eq_up phi tau tau' Gamma Delta B :
  subst_eq phi tau tau' Gamma Delta -> wf_ctx phi (ty_subst tau B :: Delta) ->
  subst_eq phi (up tau) (up tau') (B :: Gamma) (ty_subst tau B :: Delta).
Proof.
  intros [Hok Heq] HD; pose proof (subst_ok_up _ _ _ _ _ Hok HD) as Hok'.
  split; [exact Hok' |]; intros n A Hn; inversion Hn; subst.
  - change (up tau' 0) with (up tau 0); apply Typing.E_refl, Hok'; constructor.
  - rewrite ty_subst_up_shift; unfold up; simpl.
    exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ _) HD (Heq _ _ H3)).
Qed.

Lemma subst_eq_up_bool phi tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
  subst_eq phi (up tau) (up tau') (TBool :: Gamma) (TBool :: Delta).
Proof.
  intros Hs HD; exact (subst_eq_up _ _ _ _ _ TBool Hs (wf_ctx_cons_bool _ _ HD)).
Qed.

Lemma subst_eq_dshift phi tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta ->
  subst_eq (cshift_ctx phi) (dlift tau) (dlift tau') (dshift_ctx Gamma)
    (dshift_ctx Delta).
Proof.
  intros [Hok Heq]; split; [now apply subst_ok_dshift |].
  intros n B Hn; apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
  rewrite ty_subst_dshift.
  exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ (Heq _ _ HA) dshift).
Qed.

Lemma subst_eq_cof phi a tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta -> subst_eq (a :: phi) tau tau' Gamma Delta.
Proof.
  intros [Hok Heq]; split; [now apply subst_ok_cof |].
  intros n A Hn; apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (Heq _ _ Hn)).
  apply cof_le_tl.
Qed.

Lemma subst_eq_ok phi tau tau' Gamma Delta :
  subst_eq phi tau tau' Gamma Delta -> subst_ok phi tau Gamma Delta.
Proof. now intros [H _]. Qed.

(** * Equal instances *)

Lemma wf_ty_subst phi Gamma A tau Delta :
  wf_ty phi Gamma A -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  wf_ty phi Delta (ty_subst tau A).
Proof. intros H; now apply judg_subst. Qed.

Lemma has_ty_subst phi Gamma t A tau Delta :
  has_ty phi Gamma t A -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  has_ty phi Delta (tm_subst tau t) (ty_subst tau A).
Proof. intros H; now apply judg_subst. Qed.

Lemma ty_eq_subst phi Gamma A B tau Delta :
  ty_eq phi Gamma A B -> subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  ty_eq phi Delta (ty_subst tau A) (ty_subst tau B).
Proof. intros H; now apply judg_subst. Qed.

#[local] Hint Resolve subst_eq_up_bool subst_eq_dshift subst_eq_cof subst_eq_ok
  wf_ctx_cons_bool wf_ctx_cof_weaken wf_ctx_dshift : fsubst.

#[local] Hint Rewrite ty_subst_subst1 ty_subst_dsubst1 tm_subst_dsubst1
  ty_subst_dshift tm_subst_dshift ty_subst_singleton tm_subst_trefl : fnorm.

Ltac fnorm := repeat progress (cbn [ty_subst tm_subst] in *;
  autorewrite with fnorm in *).

Theorem judg_subst_eq :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall tau tau' Delta,
     subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_subst tau A) (ty_subst tau' A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall tau tau' Delta,
     subst_eq phi tau tau' Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_subst tau t) (tm_subst tau' t) (ty_subst tau A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> True) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> True).
Proof.
  apply judg_mut; try (intros; exact I).
  - (* W_bool *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply TE_refl, W_bool, HD.
  - (* W_pi *)
    intros phi Gamma A B HA IHA _ IHB tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ _ _ HA (subst_eq_ok _ _ _ _ _ Hs) HD) as HA'.
    pose proof (C_cons _ _ _ HD HA') as HD'.
    cbn [ty_subst]; apply TE_pi; [exact HA' | now apply IHA |].
    apply IHB; [now apply subst_eq_up | exact HD'].
  - (* W_sigma *)
    intros phi Gamma A B HA IHA _ IHB tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ _ _ HA (subst_eq_ok _ _ _ _ _ Hs) HD) as HA'.
    pose proof (C_cons _ _ _ HD HA') as HD'.
    cbn [ty_subst]; apply TE_sigma; [exact HA' | now apply IHA |].
    apply IHB; [now apply subst_eq_up | exact HD'].
  - (* W_path *)
    intros phi Gamma A a0 a1 _ IHA _ IHa0 _ IHa1 tau tau' Delta Hs HD.
    pose proof (IHa0 _ _ _ Hs HD) as H0; pose proof (IHa1 _ _ _ Hs HD) as H1.
    fnorm; apply TE_path; [apply IHA; eauto with fsubst | exact H0 | exact H1].
  - (* W_glue *)
    intros phi Gamma a T f B HB IHB HT IHT Hf IHf tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ _ _ (W_glue _ _ _ _ _ _ HB HT Hf)
      (subst_eq_ok _ _ _ _ _ Hs) HD) as Hw.
    pose proof (IHf _ _ _ (subst_eq_cof _ a _ _ _ _ Hs) (wf_ctx_cof_weaken _ _ _ HD)) as Hff.
    rewrite ty_subst_equiv in Hff.
    cbn [ty_subst tm_subst] in *; apply TE_glue; [exact Hw | apply E_hyp; now left
      | apply E_hyp; now left | apply IHT; eauto with fsubst | exact Hff | now apply IHB].
  - (* W_s1 *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply TE_refl, W_s1, HD.
  - (* W_U *)
    intros phi Gamma l _ _ tau tau' Delta Hs HD; apply TE_refl, W_U, HD.
  - (* W_El *)
    intros phi Gamma l a _ IHa tau tau' Delta Hs HD.
    cbn [ty_subst]; apply (TE_El _ _ l); exact (IHa _ _ _ Hs HD).
  - (* W_nat *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply TE_refl, W_nat, HD.
  - (* W_empty *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply TE_refl, W_empty, HD.
  - (* W_unit *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply TE_refl, W_unit, HD.
  - (* W_sum *)
    intros phi Gamma A B _ IHA _ IHB tau tau' Delta Hs HD.
    cbn [ty_subst]; apply TE_sum; [now apply IHA | now apply IHB].
  - (* W_id *)
    intros phi Gamma A a0 a1 _ IHA _ IHa0 _ IHa1 tau tau' Delta Hs HD.
    cbn [ty_subst]; apply TE_id; [now apply IHA | now apply IHa0 | now apply IHa1].
  - (* T_var *)
    intros phi Gamma n A _ _ Hn tau tau' Delta [_ Hs] HD; exact (Hs _ _ Hn).
  - (* T_true *)
    intros; apply Typing.E_refl, T_true; assumption.
  - (* T_false *)
    intros; apply Typing.E_refl, T_false; assumption.
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ IHC _ IHu _ IHv1 _ IHv2 tau tau' Delta Hs HD.
    pose proof (IHv1 _ _ _ Hs HD) as H1; pose proof (IHv2 _ _ _ Hs HD) as H2.
    fnorm; apply E_if; [apply IHC; eauto with fsubst | now apply IHu | exact H1 | exact H2].
  - (* T_lam *)
    intros phi Gamma A B t HA _ _ _ _ IHt tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ _ _ HA (subst_eq_ok _ _ _ _ _ Hs) HD) as HA'.
    cbn [ty_subst tm_subst]; apply E_lam; [exact HA' |].
    apply IHt; [now apply subst_eq_up, C_cons | now apply C_cons].
  - (* T_app *)
    intros phi Gamma A B t u _ IHt _ IHu tau tau' Delta Hs HD.
    pose proof (IHt _ _ _ Hs HD) as Ht; pose proof (IHu _ _ _ Hs HD) as Hu.
    fnorm; exact (E_app _ _ _ _ _ _ _ _ Ht Hu).
  - (* T_pair *)
    intros phi Gamma A B u v HA _ HB _ _ IHu _ IHv tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ _ _ HA (subst_eq_ok _ _ _ _ _ Hs) HD) as HA'.
    pose proof (wf_ty_subst _ _ _ _ _ HB
      (subst_ok_up _ _ _ _ _ (subst_eq_ok _ _ _ _ _ Hs) (C_cons _ _ _ HD HA'))
      (C_cons _ _ _ HD HA')) as HB'.
    pose proof (IHu _ _ _ Hs HD) as Hu; pose proof (IHv _ _ _ Hs HD) as Hv.
    fnorm; exact (E_pair _ _ _ _ _ _ _ _ HA' HB' Hu Hv).
  - (* T_fst *)
    intros phi Gamma A B t _ IHt tau tau' Delta Hs HD.
    pose proof (IHt _ _ _ Hs HD) as Ht; fnorm; exact (E_fst _ _ _ _ _ _ Ht).
  - (* T_snd *)
    intros phi Gamma A B t _ IHt tau tau' Delta Hs HD.
    pose proof (IHt _ _ _ Hs HD) as Ht; fnorm; exact (E_snd _ _ _ _ _ _ Ht).
  - (* T_plam *)
    intros phi Gamma A t a0 a1 HA _ Ht IHt H0 _ H1 _ tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ (plam t) (TPath A a0 a1) tau Delta
      (T_plam _ _ _ _ _ _ HA Ht H0 H1) (subst_eq_ok _ _ _ _ _ Hs) HD) as Hl.
    fnorm; eapply E_plam; [exact Hl | apply IHt; eauto with fsubst].
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ IHt tau tau' Delta Hs HD.
    pose proof (IHt _ _ _ Hs HD) as H; fnorm.
    eapply E_papp; [exact H | apply CartesianInterval_Conj.Entailment.E_refl].
  - (* T_com *)
    intros phi Gamma A r r' a t b HA IHA Ht IHt Hb IHb Htb _ tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ (com A r r' a t b) (ty_dsubst1 r' A) tau Delta
      (T_com _ _ _ _ _ _ _ _ HA Ht Hb Htb) (subst_eq_ok _ _ _ _ _ Hs) HD) as Hl.
    pose proof (IHb _ _ _ Hs HD) as Hbb; fnorm.
    eapply E_com; [exact Hl | apply IHA; eauto with fsubst | apply CartesianInterval_Conj.Entailment.E_refl
      | apply CartesianInterval_Conj.Entailment.E_refl | apply E_hyp; now left | apply E_hyp; now left
      | apply IHt; eauto with fsubst | exact Hbb].
  - (* T_glue *)
    intros phi Gamma a T f B t u Hw _ Hu IHu Ht IHt Htu _ tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ tau Delta Hw (subst_eq_ok _ _ _ _ _ Hs) HD) as Hw'.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ Htu tau Delta
      (subst_ok_cof _ a _ _ _ (subst_eq_ok _ _ _ _ _ Hs)) (wf_ctx_cof_weaken _ _ _ HD)) as Htu'.
    cbn [ty_subst tm_subst] in *; eapply E_glue; [exact Hw' | apply E_hyp; now left
      | apply E_hyp; now left | apply IHt; eauto with fsubst | now apply IHu | exact Htu'].
  - (* T_unglue *)
    intros phi Gamma a T f B g _ _ Hf IHf Hg IHg tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ _ _ tau Delta Hg (subst_eq_ok _ _ _ _ _ Hs) HD) as Hg'.
    pose proof (IHf _ _ _ (subst_eq_cof _ a _ _ _ _ Hs) (wf_ctx_cof_weaken _ _ _ HD)) as Hff.
    rewrite ty_subst_equiv in Hff.
    cbn [ty_subst tm_subst] in *; eapply E_unglue; [exact Hg' | apply E_hyp; now left
      | apply E_hyp; now left | exact Hff | now apply IHg].
  - (* T_base *)
    intros; apply Typing.E_refl, T_base; assumption.
  - (* T_loop *)
    intros; apply Typing.E_refl, T_loop; assumption.
  - (* T_s1ind *)
    intros phi Gamma C b l x HC IHC Hb IHb Hl IHl H0 _ H1 _ Hx IHx tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ (s1ind C b l x) (ty_subst1 x C) tau Delta
      (T_s1ind _ _ _ _ _ _ HC Hb Hl H0 H1 Hx) (subst_eq_ok _ _ _ _ _ Hs) HD) as Hi.
    pose proof (C_cons _ _ _ HD (W_s1 _ _ HD)) as HD1.
    pose proof (IHb _ _ _ Hs HD) as Hbb; pose proof (IHx _ _ _ Hs HD) as Hxx.
    pose proof (IHl (dlift tau) (dlift tau') (dshift_ctx Delta)
      (subst_eq_dshift _ _ _ _ _ Hs) (wf_ctx_dshift _ _ HD)) as Hll.
    fnorm; rewrite ty_subst_up_dlift, ty_subst_dshift in Hll.
    eapply E_s1ind; [exact Hi | apply IHC; [exact (subst_eq_up _ _ _ _ _ TS1 Hs HD1)
      | exact HD1] | exact Hbb | exact Hll | exact Hxx].
  - (* T_abort *)
    intros phi Gamma A Hbot HA _ tau tau' Delta Hs HD; apply Typing.E_refl.
    exact (has_ty_subst _ _ abort A tau Delta (T_abort _ _ _ Hbot HA)
      (subst_eq_ok _ _ _ _ _ Hs) HD).
  - (* T_split *)
    intros phi Gamma A a t b u Hab HA _ Ht IHt Hu IHu Htu _ tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ (tsplit a t b u) A tau Delta
      (T_split _ _ _ _ _ _ _ Hab HA Ht Hu Htu) (subst_eq_ok _ _ _ _ _ Hs) HD) as Hl.
    fnorm; eapply E_split; [exact Hl | apply E_hyp; now left | apply E_hyp; now left
      | apply E_hyp; now left | apply E_hyp; now left
      | apply IHt; eauto with fsubst | apply IHu; eauto with fsubst].
  - (* T_conv *)
    intros phi Gamma t A B _ IHt HAB _ tau tau' Delta Hs HD.
    eapply E_conv; [now apply IHt | exact (ty_eq_subst _ _ _ _ _ _ HAB (subst_eq_ok _ _ _ _ _ Hs) HD)].
  - (* T_cU *)
    intros; apply Typing.E_refl, T_cU; assumption.
  - (* T_cbool *)
    intros; apply Typing.E_refl, T_cbool; assumption.
  - (* T_cs1 *)
    intros; apply Typing.E_refl, T_cs1; assumption.
  - (* T_cpi *)
    intros phi Gamma l a b Ha IHa _ IHb tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ _ _ _ _ Ha (subst_eq_ok _ _ _ _ _ Hs) HD) as Ha'.
    pose proof (wf_ctx_cons_El _ _ _ _ HD Ha') as HD'.
    cbn [ty_subst tm_subst] in *; apply E_cpi; [exact Ha' | now apply IHa |].
    apply IHb; [exact (subst_eq_up _ _ _ _ _ (TEl a) Hs HD') | exact HD'].
  - (* T_csigma *)
    intros phi Gamma l a b Ha IHa _ IHb tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ _ _ _ _ Ha (subst_eq_ok _ _ _ _ _ Hs) HD) as Ha'.
    pose proof (wf_ctx_cons_El _ _ _ _ HD Ha') as HD'.
    cbn [ty_subst tm_subst] in *; apply E_csigma; [exact Ha' | now apply IHa |].
    apply IHb; [exact (subst_eq_up _ _ _ _ _ (TEl a) Hs HD') | exact HD'].
  - (* T_cpath *)
    intros phi Gamma l a a0 a1 _ IHa _ IHa0 _ IHa1 tau tau' Delta Hs HD.
    pose proof (IHa0 _ _ _ Hs HD) as H0; pose proof (IHa1 _ _ _ Hs HD) as H1.
    fnorm; apply E_cpath; [apply IHa; eauto with fsubst | exact H0 | exact H1].
  - (* T_cglue *)
    intros phi Gamma l c t f b Hb IHb Ht IHt Hf IHf tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ _ _ tau Delta (T_cglue _ _ _ _ _ _ _ Hb Ht Hf)
      (subst_eq_ok _ _ _ _ _ Hs) HD) as Hw.
    pose proof (IHf _ _ _ (subst_eq_cof _ c _ _ _ _ Hs) (wf_ctx_cof_weaken _ _ _ HD)) as Hff.
    rewrite ty_subst_equiv in Hff.
    cbn [ty_subst tm_subst] in *; apply E_cglue; [exact Hw | apply E_hyp; now left
      | apply E_hyp; now left | apply IHt; eauto with fsubst | exact Hff | now apply IHb].
  - (* T_clift *)
    intros phi Gamma l a _ IHa tau tau' Delta Hs HD.
    cbn [tm_subst ty_subst]; apply E_clift; exact (IHa _ _ _ Hs HD).
  - (* T_zero *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply Typing.E_refl, T_zero, HD.
  - (* T_succ *)
    intros phi Gamma u _ IHu tau tau' Delta Hs HD.
    cbn [tm_subst ty_subst]; apply E_succ; now apply IHu.
  - (* T_natrec *)
    intros phi Gamma C z s n HC IHC _ IHz _ IHs _ IHn tau tau' Delta Hs HD.
    assert (HD1 : wf_ctx phi (TNat :: Delta)) by (apply C_cons; [exact HD | now apply W_nat]).
    pose proof (subst_eq_up _ _ _ _ _ TNat Hs HD1) as Hs1.
    pose proof (wf_ty_subst _ _ _ _ _ HC (subst_eq_ok _ _ _ _ _ Hs1) HD1) as HC'.
    assert (HD2 : wf_ctx phi (ty_subst (up tau) C :: TNat :: Delta)) by (apply C_cons; assumption).
    pose proof (subst_eq_up _ _ _ _ _ C Hs1 HD2) as Hs2.
    pose proof (IHz _ _ _ Hs HD) as Hz; pose proof (IHs _ _ _ Hs2 HD2) as Hs';
      pose proof (IHn _ _ _ Hs HD) as Hn; pose proof (IHC _ _ _ Hs1 HD1) as HC2.
    rewrite ty_subst_natrec_step in Hs'; fnorm.
    now apply E_natrec.
  - (* T_emptyrec *)
    intros phi Gamma C e _ IHC _ IHe tau tau' Delta Hs HD.
    assert (HD1 : wf_ctx phi (TEmpty :: Delta)) by (apply C_cons; [exact HD | now apply W_empty]).
    pose proof (IHe _ _ _ Hs HD) as He.
    pose proof (IHC _ _ _ (subst_eq_up _ _ _ _ _ TEmpty Hs HD1) HD1) as HC.
    fnorm; now apply E_emptyrec.
  - (* T_star *)
    intros phi Gamma _ _ tau tau' Delta Hs HD; apply Typing.E_refl, T_star, HD.
  - (* T_inl *)
    intros phi Gamma A B t HA _ HB _ _ IHt tau tau' Delta Hs HD.
    cbn [tm_subst ty_subst]; apply E_inl; [| | now apply IHt];
      eapply wf_ty_subst; eauto with fsubst.
  - (* T_inr *)
    intros phi Gamma A B t HA _ HB _ _ IHt tau tau' Delta Hs HD.
    cbn [tm_subst ty_subst]; apply E_inr; [| | now apply IHt];
      eapply wf_ty_subst; eauto with fsubst.
  - (* T_sumrec *)
    intros phi Gamma A B C l r s HC IHC HA _ HB _ _ IHl _ IHr _ IHs tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ _ _ HA (subst_eq_ok _ _ _ _ _ Hs) HD) as HA'.
    pose proof (wf_ty_subst _ _ _ _ _ HB (subst_eq_ok _ _ _ _ _ Hs) HD) as HB'.
    assert (HDs : wf_ctx phi (ty_subst tau (TSum A B) :: Delta)) by
      (apply C_cons; [exact HD | cbn [ty_subst]; now apply W_sum]).
    assert (HDA : wf_ctx phi (ty_subst tau A :: Delta)) by (apply C_cons; assumption).
    assert (HDB : wf_ctx phi (ty_subst tau B :: Delta)) by (apply C_cons; assumption).
    pose proof (IHC _ _ _ (subst_eq_up _ _ _ _ _ _ Hs HDs) HDs) as HC2.
    pose proof (IHl _ _ _ (subst_eq_up _ _ _ _ _ _ Hs HDA) HDA) as Hl.
    pose proof (IHr _ _ _ (subst_eq_up _ _ _ _ _ _ Hs HDB) HDB) as Hr.
    pose proof (IHs _ _ _ Hs HD) as Hs'.
    rewrite ty_subst_sumrec_inl in Hl; rewrite ty_subst_sumrec_inr in Hr.
    fnorm; now apply (E_sumrec _ _ (ty_subst tau A) (ty_subst tau B)).
  - (* T_idpair *)
    intros phi Gamma A a0 a1 a p HA _ Hp IHp Heq _ tau tau' Delta Hs HD.
    pose proof (has_ty_subst _ _ _ _ tau Delta (T_idpair _ _ _ _ _ _ _ HA Hp Heq)
      (subst_eq_ok _ _ _ _ _ Hs) HD) as Hw.
    pose proof (IHp _ _ _ Hs HD) as Hp'.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ Heq tau Delta
      (subst_ok_cof _ a _ _ _ (subst_eq_ok _ _ _ _ _ Hs)) (wf_ctx_cof_weaken _ a _ HD)) as Heq'.
    fnorm; apply E_idpair; [exact Hw | apply cof_eq_refl | exact Hp' | exact Heq'].
  - (* T_idJ *)
    intros phi Gamma A a0 a1 C c p _ IHp HA IHA Hsg _ HC IHC _ IHc _ _ tau tau' Delta Hs HD.
    pose proof (wf_ty_subst _ _ _ _ _ Hsg (subst_eq_ok _ _ _ _ _ Hs) HD) as Hsg'.
    assert (HD1 : wf_ctx phi (ty_subst tau (singleton A a1) :: Delta)) by (apply C_cons; assumption).
    pose proof (IHC _ _ _ (subst_eq_up _ _ _ _ _ _ Hs HD1) HD1) as HC2.
    pose proof (IHp _ _ _ Hs HD) as Hp'; pose proof (IHc _ _ _ Hs HD) as Hc'.
    pose proof (IHA _ _ _ Hs HD) as HA'.
    fnorm; now apply (E_idJ _ _ _ _ _ (tm_subst tau a1)).
  - (* T_cnat *)
    intros phi Gamma l _ _ tau tau' Delta Hs HD; apply Typing.E_refl, T_cnat, HD.
  - (* T_cempty *)
    intros phi Gamma l _ _ tau tau' Delta Hs HD; apply Typing.E_refl, T_cempty, HD.
  - (* T_cunit *)
    intros phi Gamma l _ _ tau tau' Delta Hs HD; apply Typing.E_refl, T_cunit, HD.
  - (* T_csum *)
    intros phi Gamma l a b _ IHa _ IHb tau tau' Delta Hs HD.
    cbn [tm_subst ty_subst]; apply E_csum; [now apply IHa | now apply IHb].
  - (* T_cid *)
    intros phi Gamma l a a0 a1 _ IHa _ IHa0 _ IHa1 tau tau' Delta Hs HD.
    cbn [tm_subst ty_subst]; apply E_cid;
      [now apply IHa | now apply IHa0 | now apply IHa1].
Qed.

(** * Substitution of one term *)

Lemma subst_eq_one phi Gamma u u' B :
  wf_ctx phi Gamma -> has_ty phi Gamma u B -> tm_eq phi Gamma u u' B ->
  subst_eq phi (scons u var) (scons u' var) (B :: Gamma) Gamma.
Proof.
  intros HG Hu Huu; split; [now apply subst_ok_one |].
  intros n A Hn; inversion Hn; subst; simpl;
    rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by reflexivity;
    [exact Huu | now apply Typing.E_refl, T_var].
Qed.

(** The paper's [C[u/x]] respects judgmental equality of [u]; with an
    equality of types under the binder instead, it is Inversion.v's
    [ty_eq_subst1]. *)
Corollary ty_eq_subst1_arg phi Gamma C u u' B :
  wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
  tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C).
Proof.
  intros HG HC Hu Huu.
  exact (proj1 (proj2 judg_subst_eq) _ _ _ HC _ _ _ (subst_eq_one _ _ _ _ _ HG Hu Huu) HG).
Qed.

Corollary tm_eq_subst1_arg phi Gamma t A u u' B :
  wf_ctx phi Gamma -> has_ty phi (B :: Gamma) t A -> has_ty phi Gamma u B ->
  tm_eq phi Gamma u u' B ->
  tm_eq phi Gamma (tm_subst (scons u var) t) (tm_subst (scons u' var) t) (ty_subst1 u A).
Proof.
  intros HG Ht Hu Huu.
  exact (proj1 (proj2 (proj2 judg_subst_eq)) _ _ _ _ Ht _ _ _
    (subst_eq_one _ _ _ _ _ HG Hu Huu) HG).
Qed.

(** * Examples *)

(** The family [x. Π(y : bool). Path_bool(x, x)] at
    [(λx. x) true] and at [true] are equal types. *)
Example ty_eq_family_app :
  ty_eq [] [] (ty_subst1 (app (lam (var 0)) ttrue) (TPi TBool (TPath TBool (var 1) (var 1))))
    (ty_subst1 ttrue (TPi TBool (TPath TBool (var 1) (var 1)))).
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  assert (HG2 : wf_ctx [] [TBool; TBool]) by (apply C_cons; [exact HG | apply W_bool, HG]).
  assert (Hl : has_ty [] [] (lam (var 0)) (TPi TBool TBool))
    by (apply T_lam; [apply W_bool, C_nil | apply W_bool, HG
      | apply T_var; [exact HG | exact (in_here [] TBool)]]).
  assert (Happ : has_ty [] [] (app (lam (var 0)) ttrue) TBool)
    by exact (T_app _ _ TBool TBool _ _ Hl (T_true _ _ (C_nil _))).
  apply (ty_eq_subst1_arg _ _ _ _ _ TBool); [apply C_nil | | exact Happ |].
  - apply W_pi; [apply W_bool, HG |].
    apply W_path; [apply W_bool, (wf_ctx_dshift _ _ HG2) | |];
      apply T_var; try exact HG2; repeat constructor;
      exact (in_there _ _ _ _ (in_here [] TBool)).
  - exact (E_app_beta _ _ TBool TBool _ _ (W_bool _ _ (C_nil _))
      (T_var _ _ _ _ HG (in_here [] TBool)) (T_true _ _ (C_nil _))).
Qed.
