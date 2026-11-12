(** Consistency of C1c: every judgment holds in the model of closed
    terms of [ModelValid.v], so [true] and [false] are not judgmentally
    equal.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4: the soundness theorem, Theorem 4.3
    (p. 17), proved by induction on derivations (p. 28), and
    consistency, Corollary 4.22 (p. 29); with the rules of C1c's
    [Typing.v] and the shape of C1b's [Consistency.v]. Departures:
    - The model has only the points 0 and 1 and relates paths by their
      endpoints, so it is not Huber's, and says nothing of paths
      between distinct booleans; canonicity is not proved here.
    - A typed [com] or system also records that its parts agree as its
      typing rule asks ([good]), as C1b's [Consistency.v] does, since
      the equations for [com] and for systems read those parts.
    - Corollary 4.22 states that some closed type has no inhabitant,
      [Path N 0 1]; its proof ends at [⊢ 0 = 1 : N], which the
      uniqueness of Corollary 4.21 excludes. [consistency] here is that
      step with [bool] for [N]: [true] and [false] are not
      judgmentally equal.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ModelSplitRules.
From Loquat.CartesianPiSigma Require Import Induction.
Import ListNotations.

(** * Instances of valid types *)

Lemma scof_tail c phi rho : scof (c :: phi) rho -> scof phi rho.
Proof. intros Hs c' Hc'; apply Hs; right; exact Hc'. Qed.

Lemma vty_cof_wk c phi Gamma A B : vty phi Gamma A B -> vty (c :: phi) Gamma A B.
Proof. intros H rho s s' Hs; apply H, (scof_tail _ _ _ Hs). Qed.

Lemma vctx_cof_wk c phi Gamma : vctx phi Gamma -> vctx (c :: phi) Gamma.
Proof.
  induction Gamma as [| A Gamma IH]; [trivial |].
  intros [HG HA]; exact (conj (IH HG) (vty_cof_wk _ _ _ _ _ HA)).
Qed.

Lemma vty_subst1 phi Gamma A C C' u u' :
  vty phi (A :: Gamma) C C' -> vtm phi Gamma u u' A ->
  vty phi Gamma (ty_subst1 u C) (ty_subst1 u' C').
Proof.
  intros HC Hu rho s s' Hs He; rewrite !ty_cl_subst1; apply HC; [exact Hs |].
  exact (genv_cons _ _ _ _ _ _ _ He (Hu _ _ _ Hs He)).
Qed.

Lemma vty_pi_inst phi Gamma A B u u' :
  vty phi Gamma (TPi A B) (TPi A B) -> vtm phi Gamma u u' A ->
  vty phi Gamma (ty_subst1 u B) (ty_subst1 u' B).
Proof.
  intros H Hu rho s s' Hs He; assert (E := H _ _ _ Hs He); rewrite !ty_cl_pi in E.
  apply teq_pi in E as [_ EB]; rewrite !ty_cl_subst1, <- !bd_cl_inst.
  exact (EB _ _ (Hu _ _ _ Hs He)).
Qed.

Lemma vty_sigma_inst phi Gamma A B u u' :
  vty phi Gamma (TSigma A B) (TSigma A B) -> vtm phi Gamma u u' A ->
  vty phi Gamma (ty_subst1 u B) (ty_subst1 u' B).
Proof.
  intros H Hu rho s s' Hs He; assert (E := H _ _ _ Hs He); rewrite !ty_cl_sigma in E.
  apply teq_sigma in E as [_ EB]; rewrite !ty_cl_subst1, <- !bd_cl_inst.
  exact (EB _ _ (Hu _ _ _ Hs He)).
Qed.

Lemma vty_sigma_fst phi Gamma A B A' B' :
  vty phi Gamma (TSigma A B) (TSigma A' B') -> vty phi Gamma A A'.
Proof.
  intros H rho s s' Hs He; assert (E := H _ _ _ Hs He); rewrite !ty_cl_sigma in E.
  apply teq_sigma in E; apply E.
Qed.

Lemma vty_inst phi Gamma A A' r :
  vty (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  vty phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A').
Proof.
  intros H rho s s' Hs He; rewrite !ty_cl_dsubst1, <- !ln_cl_inst.
  exact (vty_line _ _ _ _ _ _ _ H Hs He _).
Qed.

Lemma vty_path_inst phi Gamma A a0 a1 r :
  vty phi Gamma (TPath A a0 a1) (TPath A a0 a1) ->
  vty phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A).
Proof.
  intros H rho s s' Hs He; assert (E := H _ _ _ Hs He); rewrite !ty_cl_path in E.
  apply teq_path in E as (HL & _); rewrite !ty_cl_dsubst1, <- !ln_cl_inst; apply HL.
Qed.

(** * Soundness *)

(** What the typing of [com] and of a system says of its parts, beyond
    the validity of the term: for [com], its line, tube and base and
    their agreement at [r]; for a system, that its cofibrations cover
    and its branches agree where both hold. *)
Definition good (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  match t with
  | com A0 r r' a t0 b =>
      vty (cshift_ctx phi) (dshift_ctx Gamma) A0 A0 /\
      vtm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t0 t0 A0 /\
      vtm phi Gamma b b (ty_dsubst1 r A0) /\
      vtm (a :: phi) Gamma (tm_dsubst1 r t0) b (ty_dsubst1 r A0)
  | tsplit a t0 b u =>
      (forall rho, scof phi rho -> sat (dval rho) a \/ sat (dval rho) b) /\
      vtm (b :: a :: phi) Gamma t0 u A /\ vtm (b :: phi) Gamma u u A /\
      vtm (a :: phi) Gamma t0 t0 A
  | _ => True
  end.

Lemma good_conv phi Gamma t A B :
  vctx phi Gamma -> vty phi Gamma A B -> good phi Gamma t A -> good phi Gamma t B.
Proof.
  intros HG HAB; destruct t; cbn [good]; try tauto.
  intros (Hc & Hag & Hu & Ht); split; [exact Hc |].
  split; [| split]; (eapply vtm_conv; [| | eassumption]);
    repeat apply vctx_cof_wk; repeat apply vty_cof_wk; assumption.
Qed.

Ltac sp3 := split; [| split].
Ltac sp4 := split; [| split; [| split]].

Theorem judg_sound :
  (forall phi Gamma, wf_ctx phi Gamma -> vctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> vctx phi Gamma /\ vty phi Gamma A A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A ->
     vctx phi Gamma /\ vty phi Gamma A A /\ vtm phi Gamma t t A /\ good phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> vctx phi Gamma /\ vty phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A ->
     vctx phi Gamma /\ vty phi Gamma A A /\ vtm phi Gamma t u A).
Proof.
  apply judg_mut.
  (* Contexts *)
  - intros phi; exact I.
  - intros phi Gamma A _ HG _ (_ & HA); exact (conj HG HA).
  (* Types *)
  - intros phi Gamma _ HG; exact (conj HG (sem_bool _ _)).
  - intros phi Gamma A B _ (HG & HA) _ (_ & HB); split; [exact HG | apply sem_pi; assumption].
  - intros phi Gamma A B _ (HG & HA) _ (_ & HB); split; [exact HG | apply sem_sigma; assumption].
  - intros phi Gamma A a0 a1 _ (_ & HA) _ (HG & _ & H0 & _) _ (_ & _ & H1 & _).
    split; [exact HG | apply sem_path; assumption].
  (* Terms *)
  - intros phi Gamma n A _ HG Hn; sp4; [exact HG | exact (vctx_in _ _ _ _ HG Hn)
                                       | apply sem_var, Hn | exact I].
  - intros phi Gamma _ HG; sp4; [exact HG | apply sem_bool | apply sem_true | exact I].
  - intros phi Gamma _ HG; sp4; [exact HG | apply sem_bool | apply sem_false | exact I].
  - intros phi Gamma C u v1 v2 _ (_ & HC) _ (HG & _ & Hu & _) _ (_ & _ & H1 & _)
      _ (_ & _ & H2 & _).
    sp4; [exact HG | exact (vty_subst1 _ _ _ _ _ _ _ HC Hu) | apply sem_if; assumption
         | exact I].
  - intros phi Gamma A B t _ (HG & HA) _ (_ & HB & Ht & _).
    sp4; [exact HG | apply sem_pi; assumption | apply sem_lam, Ht | exact I].
  - intros phi Gamma A B t u _ (HG & HP & Ht & _) _ (_ & _ & Hu & _).
    sp4; [exact HG | exact (vty_pi_inst _ _ _ _ _ _ HP Hu) | exact (sem_app _ _ _ _ _ _ _ _ Ht Hu)
         | exact I].
  - intros phi Gamma A B u v _ (HG & HA) _ (_ & HB) _ (_ & _ & Hu & _) _ (_ & _ & Hv & _).
    sp4; [exact HG | apply sem_sigma; assumption | apply sem_pair; assumption | exact I].
  - intros phi Gamma A B t _ (HG & HS & Ht & _).
    sp4; [exact HG | exact (vty_sigma_fst _ _ _ _ _ _ HS) | exact (sem_fst _ _ _ _ _ _ Ht)
         | exact I].
  - intros phi Gamma A B t _ (HG & HS & Ht & _).
    sp4; [exact HG | exact (vty_sigma_inst _ _ _ _ _ _ HS (sem_fst _ _ _ _ _ _ Ht))
         | exact (sem_snd _ _ _ _ _ _ HS Ht) | exact I].
  - intros phi Gamma A t a0 a1 _ (_ & HA & _) _ (HG & H0A & H0) _ (_ & H1A & H1).
    sp4; [exact HG | | apply sem_plam; assumption | exact I].
    apply sem_path; [exact HA | exact (vtm_refl_r _ _ _ _ _ HG H0A H0)
                    | exact (vtm_refl_r _ _ _ _ _ HG H1A H1)].
  - intros phi Gamma A a0 a1 t r _ (HG & HP & Ht & _).
    sp4; [exact HG | exact (vty_path_inst _ _ _ _ _ r HP) | | exact I].
    exact (sem_papp _ _ _ _ _ _ _ _ _ HP Ht (Entailment.E_refl _ _)).
  - intros phi Gamma A r r' a t b _ (_ & HA) _ (_ & _ & Ht & _) _ (HG & _ & Hb & _)
      _ (_ & _ & Hag).
    sp4; [exact HG | exact (vty_inst _ _ _ _ r' HA) | | exact (conj HA (conj Ht (conj Hb Hag)))].
    apply sem_com_rule; [exact HG | exact HA | intros; reflexivity | intros; reflexivity
                        | intros; apply iff_refl | exact Ht | exact Hb | exact Hag].
  - intros phi Gamma A Hc _ (HG & HA); sp4; [exact HG | exact HA | apply vtm_absurd, Hc | exact I].
  - intros phi Gamma A a t b u Hab _ (HG & HA) _ (_ & _ & Ht & _) _ (_ & _ & Hu & _)
      _ (_ & _ & Hag).
    assert (Hc : forall rho, scof phi rho -> sat (dval rho) a \/ sat (dval rho) b)
      by (intros rho Hs; exact (scof_entails _ _ _ Hab Hs)).
    sp4; [exact HG | exact HA | | exact (conj Hc (conj Hag (conj Hu Ht)))].
    apply sem_split; [exact Hc | intros; apply iff_refl | intros; apply iff_refl
                     | exact Ht | exact Hu].
  - intros phi Gamma t A B _ (HG & HA & Ht & Hg) _ (_ & HAB).
    sp4; [exact HG | exact (vty_refl_r _ _ _ _ HG HAB) | exact (vtm_conv _ _ _ _ _ _ HG HAB Ht)
         | exact (good_conv _ _ _ _ _ HG HAB Hg)].
  (* Type equality *)
  - intros phi Gamma A _ H; exact H.
  - intros phi Gamma A B _ (HG & H); exact (conj HG (vty_sym _ _ _ _ HG H)).
  - intros phi Gamma A B C _ (HG & H) _ (_ & H'); exact (conj HG (vty_trans _ _ _ _ _ HG H H')).
  - intros phi Gamma A A' B B' _ (HG & _) _ (_ & HA) _ (_ & HB).
    split; [exact HG | apply sem_pi; assumption].
  - intros phi Gamma A A' B B' _ (HG & _) _ (_ & HA) _ (_ & HB).
    split; [exact HG | apply sem_sigma; assumption].
  - intros phi Gamma A A' a0 a0' a1 a1' _ (_ & HA) _ (HG & _ & H0) _ (_ & _ & H1).
    split; [exact HG | apply sem_path; assumption].
  - intros phi Gamma A B Hc _ (HG & _) _ _; split; [exact HG | apply vty_absurd, Hc].
  - intros phi Gamma A B a b Hab _ (HG & _) _ _ _ (_ & Ha) _ (_ & Hb).
    split; [exact HG | exact (vty_split _ _ _ _ _ _ Hab Ha Hb)].
  (* Term equality *)
  - intros phi Gamma t A _ (HG & HA & Ht & _); exact (conj HG (conj HA Ht)).
  - intros phi Gamma t u A _ (HG & HA & H); sp3; [exact HG | exact HA
                                                | exact (vtm_sym _ _ _ _ _ HG HA H)].
  - intros phi Gamma t u v A _ (HG & HA & H) _ (_ & _ & H').
    sp3; [exact HG | exact HA | exact (vtm_trans _ _ _ _ _ _ HG HA H H')].
  - intros phi Gamma t u A B _ (HG & HA & H) _ (_ & HAB).
    sp3; [exact HG | exact (vty_refl_r _ _ _ _ HG HAB) | exact (vtm_conv _ _ _ _ _ _ HG HAB H)].
  - intros phi Gamma C C' u u' v1 v1' v2 v2' _ (HGb & HC) _ (HG & HB & Hu)
      _ (_ & _ & H1) _ (_ & _ & H2).
    sp3; [exact HG | | apply sem_if; assumption].
    exact (vty_subst1 _ _ _ _ _ _ _ (vty_refl_l _ _ _ _ HGb HC) (vtm_refl_l _ _ _ _ _ HG HB Hu)).
  - intros phi Gamma A B t t' _ (HG & HA) _ (_ & HB & Ht).
    sp3; [exact HG | apply sem_pi; assumption | apply sem_lam, Ht].
  - intros phi Gamma A B t t' u u' _ (HG & HP & Ht) _ (_ & HA & Hu).
    sp3; [exact HG | exact (vty_pi_inst _ _ _ _ _ _ HP (vtm_refl_l _ _ _ _ _ HG HA Hu))
         | exact (sem_app _ _ _ _ _ _ _ _ Ht Hu)].
  - intros phi Gamma A B u u' v v' _ (HG & HA) _ (_ & HB) _ (_ & _ & Hu) _ (_ & _ & Hv).
    sp3; [exact HG | apply sem_sigma; assumption | apply sem_pair; assumption].
  - intros phi Gamma A B t t' _ (HG & HS & Ht).
    sp3; [exact HG | exact (vty_sigma_fst _ _ _ _ _ _ HS) | exact (sem_fst _ _ _ _ _ _ Ht)].
  - intros phi Gamma A B t t' _ (HG & HS & Ht).
    sp3; [exact HG | | exact (sem_snd _ _ _ _ _ _ HS Ht)].
    exact (vty_sigma_inst _ _ _ _ _ _ HS (sem_fst _ _ _ _ _ _ (vtm_refl_l _ _ _ _ _ HG HS Ht))).
  - intros phi Gamma A t t' a0 a1 _ (HG & HP & Hp & _) _ (_ & HA & Ht).
    sp3; [exact HG | exact HP | apply sem_plam_eq; assumption].
  - intros phi Gamma A a0 a1 t t' r r' _ (HG & HP & Ht) Hr.
    sp3; [exact HG | exact (vty_path_inst _ _ _ _ _ r HP) | exact (sem_papp _ _ _ _ _ _ _ _ _ HP Ht Hr)].
  - intros phi Gamma A A' r r1 r' r1' a a' t t' b b' _ (HG & HT & _ & HA & _ & _ & Hag)
      _ (_ & HAA) Hr Hr' Ha Ha' _ (_ & _ & Ht) _ (_ & _ & Hb).
    sp3; [exact HG | exact HT |].
    apply sem_com_rule; [exact HG | exact HAA
                        | intros rho Hs; exact (deval_entails _ _ _ _ Hr Hs)
                        | intros rho Hs; exact (deval_entails _ _ _ _ Hr' Hs)
                        | intros rho Hs; exact (sat_cl_iff _ _ _ _ Ha Ha' Hs)
                        | exact Ht | exact Hb | exact Hag].
  - intros phi Gamma A a a' t t' b b' u u' _ (HG & HA & _ & Hc & _) Ha1 Ha2 Hb1 Hb2
      _ (_ & _ & Ht) _ (_ & _ & Hu).
    sp3; [exact HG | exact HA |].
    apply sem_split; [exact Hc | intros rho Hs; exact (sat_cl_iff _ _ _ _ Ha1 Ha2 Hs)
                     | intros rho Hs; exact (sat_cl_iff _ _ _ _ Hb1 Hb2 Hs) | exact Ht | exact Hu].
  - intros phi Gamma C v1 v2 _ (HG & HA & H & _); sp3; [exact HG | exact HA | apply sem_if_true, H].
  - intros phi Gamma C v1 v2 _ (HG & HA & H & _); sp3; [exact HG | exact HA | apply sem_if_false, H].
  - intros phi Gamma A B t u _ (HG & HA) _ (_ & HB & Ht & _) _ (_ & _ & Hu & _).
    sp3; [exact HG | exact (vty_subst1 _ _ _ _ _ _ _ HB Hu) | exact (sem_app_beta _ _ _ _ _ _ Ht Hu)].
  - intros phi Gamma A B t _ (HG & HP & Ht & _); sp3; [exact HG | exact HP | apply sem_lam_eta, Ht].
  - intros phi Gamma A B u v _ (HG & HA) _ _ _ (_ & _ & Hu & _) _ _.
    sp3; [exact HG | exact HA | apply sem_fst_beta, Hu].
  - intros phi Gamma A B u v _ (HG & HA) _ (_ & HB) _ (_ & _ & Hu & _) _ (_ & _ & Hv & _).
    sp3; [exact HG | exact (vty_subst1 _ _ _ _ _ _ _ HB Hu) | apply sem_snd_beta, Hv].
  - intros phi Gamma A B t _ (HG & HS & Ht & _); sp3; [exact HG | exact HS | apply sem_pair_eta, Ht].
  - intros phi Gamma A a0 a1 t r _ (HG & HP & Hp & _).
    sp3; [exact HG | exact (vty_path_inst _ _ _ _ _ r HP) |].
    apply sem_path_beta, (sem_papp _ _ _ _ _ _ _ _ _ HP Hp (Entailment.E_refl _ _)).
  - intros phi Gamma A a0 a1 t _ (HG & HP & Ht & _); sp3; [exact HG | exact HP | apply sem_path_eta, Ht].
  - intros phi Gamma A a0 a1 t _ (HG & HP & Ht & _).
    sp3; [exact HG | exact (vty_path_inst _ _ _ _ _ d0 HP) | exact (sem_papp0 _ _ _ _ _ _ HP Ht)].
  - intros phi Gamma A a0 a1 t _ (HG & HP & Ht & _).
    sp3; [exact HG | exact (vty_path_inst _ _ _ _ _ d1 HP) | exact (sem_papp1 _ _ _ _ _ _ HP Ht)].
  - intros phi Gamma A r r' a t b _ (HG & HT & _ & HA & Ht & Hb & Hag) Hr.
    sp3; [exact HG | exact HT |].
    apply sem_com_refl_rule; try assumption; intros rho Hs; exact (deval_entails _ _ _ _ Hr Hs).
  - intros phi Gamma A r r' a t b _ (HG & HT & Hc & _) Ha.
    sp3; [exact HG | exact HT | apply sem_com_tube; assumption].
  - intros phi Gamma r r' a t b _ (HG & HT & _) _ (_ & _ & Ht) _ (_ & _ & Hb).
    sp3; [exact HG | exact HT | apply sem_com_const; [left; reflexivity | exact Ht | exact Hb]].
  - intros phi Gamma r r' a t b _ (HG & HT & _) _ (_ & _ & Ht) _ (_ & _ & Hb).
    sp3; [exact HG | exact HT | apply sem_com_const; [right; reflexivity | exact Ht | exact Hb]].
  - intros phi Gamma A B r r' a t b _ (HG & HT & Hc & HA & _).
    sp3; [exact HG | exact HT | apply sem_com_pi; assumption].
  - intros phi Gamma A B r r' a t b _ (HG & HT & Hc & HA & _).
    sp3; [exact HG | exact HT | apply sem_com_sigma; assumption].
  - intros phi Gamma A a0 a1 r r' a t b _ (HG & HT & Hc & HA & _).
    sp3; [exact HG | exact HT | apply sem_com_path; assumption].
  - intros phi Gamma t A Hc _ (HG & HA & _); sp3; [exact HG | exact HA | apply vtm_absurd, Hc].
  - intros phi Gamma A a t b u _ (HG & HA & H & _) Ha.
    sp3; [exact HG | exact HA | apply sem_split_l; assumption].
  - intros phi Gamma A a t b u _ (HG & HA & _ & _ & Hag & Hu & _) Hb.
    sp3; [exact HG | exact HA | apply sem_split_r; assumption].
  - intros phi Gamma A a t b _ (HG & HA & Ht & _) Hab.
    sp3; [exact HG | exact HA | apply sem_split_eta; assumption].
Qed.

(** * Consistency *)

Theorem consistency : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H; destruct (proj2 (proj2 (proj2 (proj2 judg_sound))) _ _ _ _ _ H) as (_ & _ & X).
  apply sty_true_false, (X (fun _ => false) var var); [intros c [] | exact I].
Qed.

(** A closed boolean is not equal to both [true] and [false]. *)
Example no_both u :
  tm_eq [] [] u ttrue TBool -> tm_eq [] [] u tfalse TBool -> False.
Proof.
  intros H1 H2; apply consistency.
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ H1) H2).
Qed.
