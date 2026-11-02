(** Uniqueness of the representatives of C2's readings: two
    representatives (Representatives.v) whose erasures are equal, typed
    under no cofibration hypotheses, are judgmentally equal, and two
    neutral ones have equal types. Erasure keeps every head, so the
    proof is by mutual induction on the two representatives, inverting
    the typing of each head (Inversion.v): a neutral [unglue]'s
    equivalence and a [glue]'s partial type, lost by erasure, are equal
    by the injectivity of Glue types on a cofibration that does not
    hold ([glue_eq_inv]); a system's entries are equal at the instance
    of each face, where they are typed under no hypotheses
    ([split_entry_ty], [split_eq]). Part (d6b3) of C2's Dec
    (docs/plans/c2-dec.md), where the decision of (d7), which compares
    readings, was to rest on a gluing (d6c) relating each term to a
    representative of its reading. Since part (d6b4) the gluing relates
    a term to a normal form (NfOf.v), unique by NfOfUnique.v, and of
    this file only the first three lemmas ([in_ctx_fun], [disj_inj],
    [ty_eq_subst1_both]) are on its route; the uniqueness of
    representatives is kept, audited (decisions.md, 2026-10-23,
    "normal forms as a relation").

    Source: Written here. C1c's readback writes typed normal forms
    (CartesianPiSigma's NormalForms.v), so no uniqueness up to erasure
    is needed there.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.Representatives, CartesianGlue.Inversion,
    CartesianGlue.TypingInversion, CartesianGlue.Functionality,
    CartesianInterval.Entailment, CartesianInterval.Normal,
    CartesianInterval.Stability, CartesianInterval.FaceSystems, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Normal Stability FaceSystems.
From Loquat.CartesianInterval Require Entailment.
From Loquat.CartesianGlue Require Import Representatives Inversion TypingInversion Functionality.
Import ListNotations.

(** * Lemmas *)

Lemma in_ctx_fun Gamma n A B : in_ctx Gamma n A -> in_ctx Gamma n B -> A = B.
Proof.
  intros H; revert B; induction H as [| Gamma n A C H IH]; intros B' H'; inversion H'; subst;
    [reflexivity |]; now rewrite (IH _ ltac:(eassumption)).
Qed.

Lemma disj_inj es es' : disj es = disj es' -> es = es'.
Proof.
  revert es'; induction es as [| [r s] es IH]; intros [| [r' s'] es'] H; cbn in H;
    try discriminate; [reflexivity |].
  injection H as -> -> H; now rewrite (IH _ H).
Qed.

(** An equality of instances of two equal families at equal terms. *)
Lemma ty_eq_subst1_both phi Gamma A B B' u u' :
  ty_eq phi (A :: Gamma) B B' -> tm_eq phi Gamma u u' A ->
  ty_eq phi Gamma (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  intros EB Eu; pose proof (tm_eq_has_ty _ _ _ _ _ Eu) as [Hu Hu'].
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  apply (TE_trans _ _ _ (ty_subst1 u' B)).
  - exact (ty_eq_subst1_arg _ _ _ _ _ _ HG (proj1 (ty_eq_wf_ty _ _ _ _ EB)) Hu Eu).
  - exact (ty_eq_subst1 _ _ _ _ _ _ HG EB Hu').
Qed.

(** * Uniqueness *)

Definition ne_unique (e1 : tm) : Prop :=
  forall Gamma A1 e2 A2, erase_tm e1 = erase_tm e2 ->
    has_ty [] Gamma e1 A1 -> has_ty [] Gamma e2 A2 -> rep_ne e2 ->
    tm_eq [] Gamma e1 e2 A1 /\ ty_eq [] Gamma A1 A2.

Definition nf_unique (v1 : tm) : Prop :=
  forall Gamma A v2, erase_tm v1 = erase_tm v2 ->
    has_ty [] Gamma v1 A -> has_ty [] Gamma v2 A -> rep_nf v2 -> tm_eq [] Gamma v1 v2 A.

Definition ty_unique (C1 : ty) : Prop :=
  forall Gamma C2, erase_ty C1 = erase_ty C2 ->
    wf_ty [] Gamma C1 -> wf_ty [] Gamma C2 -> rep_ty C2 -> ty_eq [] Gamma C1 C2.

(** Systems are compared under hypotheses [phi] that the cofibration of
    each of their equations entails. *)
Definition sys_unique (k : cof -> cof) (u : eqn -> nat -> dim) (es : list eqn) (s1 : tm) :
  Prop :=
  forall phi Gamma T s2, erase_tm s1 = erase_tm s2 -> sys_ok k u ->
    (forall e, In e es -> cof_le [k (eqc e)] phi) ->
    has_ty phi Gamma s1 T -> has_ty phi Gamma s2 T -> rep_sys k u es s2 -> tm_eq phi Gamma s1 s2 T.

Ltac no_ne := match goal with H : rep_ne _ |- _ => solve [inversion H] end.

Theorem rep_unique_all :
  (forall e, rep_ne e -> ne_unique e) /\ (forall v, rep_nf v -> nf_unique v) /\
  (forall C, rep_ty C -> ty_unique C) /\
  (forall k u es s, rep_sys k u es s -> sys_unique k u es s).
Proof.
  apply rep_mut; unfold ne_unique, nf_unique, ty_unique, sys_unique.
  (* var *)
  - intros n Gamma A1 e2 A2 Heq H1 H2 _; destruct e2; cbn in Heq; try discriminate.
    injection Heq as <-.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (_ & Hn1) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (_ & Hn2) & E2).
    rewrite (in_ctx_fun _ _ _ _ Hn1 Hn2) in E1.
    split; [exact (E_refl _ _ _ _ H1) | exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) E2)].
  (* app *)
  - intros e v _ IHe _ IHv Gamma A1 e2 A2 Heq H1 H2 Hr2; destruct e2; cbn in Heq;
      try discriminate; injection Heq as Heq Heq'; inversion Hr2; subst.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (P1 & Q1 & Ht1 & Hu1 & ->) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (P2 & Q2 & Ht2 & Hu2 & ->) & E2).
    destruct (IHe _ _ _ _ Heq Ht1 Ht2 ltac:(eassumption)) as [Ett EP].
    destruct (pi_inj _ _ _ _ _ EP) as [EA EB].
    pose proof (IHv _ _ _ Heq' Hu1
      (T_conv _ _ _ _ _ Hu2 (TE_sym _ _ _ _ EA)) ltac:(eassumption)) as Euu.
    split; [exact (E_conv _ _ _ _ _ _ (E_app _ _ _ _ _ _ _ _ Ett Euu) E1) |].
    apply (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1)),
      (TE_trans _ _ _ _ _ (ty_eq_subst1_both _ _ _ _ _ _ _ EB Euu)), E2.
  (* fst *)
  - intros e _ IHe Gamma A1 e2 A2 Heq H1 H2 Hr2; destruct e2; cbn in Heq;
      try discriminate; injection Heq as Heq; inversion Hr2; subst.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (Q1 & Ht1) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (Q2 & Ht2) & E2).
    destruct (IHe _ _ _ _ Heq Ht1 Ht2 ltac:(eassumption)) as [Ett EP].
    destruct (sigma_inj _ _ _ _ _ EP) as [EA _].
    split; [exact (E_conv _ _ _ _ _ _ (E_fst _ _ _ _ _ _ Ett) E1) |].
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) (TE_trans _ _ _ _ _ EA E2)).
  (* snd *)
  - intros e _ IHe Gamma A1 e2 A2 Heq H1 H2 Hr2; destruct e2; cbn in Heq;
      try discriminate; injection Heq as Heq; inversion Hr2; subst.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (P1 & Q1 & Ht1 & ->) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (P2 & Q2 & Ht2 & ->) & E2).
    destruct (IHe _ _ _ _ Heq Ht1 Ht2 ltac:(eassumption)) as [Ett EP].
    destruct (sigma_inj _ _ _ _ _ EP) as [_ EB].
    split; [exact (E_conv _ _ _ _ _ _ (E_snd _ _ _ _ _ _ Ett) E1) |].
    apply (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1)),
      (TE_trans _ _ _ _ _ (ty_eq_subst1_both _ _ _ _ _ _ _ EB (E_fst _ _ _ _ _ _ Ett))), E2.
  (* papp *)
  - intros e i _ IHe Gamma A1 e2 A2 Heq H1 H2 Hr2; destruct e2; cbn in Heq;
      try discriminate; injection Heq as Heq <-; inversion Hr2; subst.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (L1 & a0 & a1 & Ht1 & ->) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (L2 & b0 & b1 & Ht2 & ->) & E2).
    destruct (IHe _ _ _ _ Heq Ht1 Ht2 ltac:(eassumption)) as [Ett EP].
    destruct (path_eq_inv _ _ _ _ _ _ _ EP) as (EA & _ & _).
    split; [exact (E_conv _ _ _ _ _ _ (E_papp _ _ _ _ _ _ _ _ _ Ett (Entailment.E_refl _ _)) E1) |].
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1)
      (TE_trans _ _ _ _ _ (ty_eq_dsubst1 [] _ _ _ _ EA) E2)).
  (* if *)
  - intros C e v1 v2 _ IHC _ IHe _ IHv1 _ IHv2 Gamma A1 e2 A2 Heq H1 H2 Hr2; destruct e2;
      cbn in Heq; try discriminate; injection Heq as HeqC Heqe Heq1 Heq2; inversion Hr2; subst.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (HC1 & He1 & Hv1 & Hw1 & ->) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (HC2 & He2 & Hv2 & Hw2 & ->) & E2).
    pose proof (has_ty_wf_ctx _ _ _ _ He1) as HG.
    pose proof (IHC _ _ HeqC HC1 HC2 ltac:(eassumption)) as EC.
    destruct (IHe _ _ _ _ Heqe He1 He2 ltac:(eassumption)) as [Eee _].
    pose proof (IHv1 _ _ _ Heq1 Hv1
      (T_conv _ _ _ _ _ Hv2 (ty_eq_subst1 _ _ _ _ _ _ HG (TE_sym _ _ _ _ EC) (T_true _ _ HG)))
      ltac:(eassumption))
      as Ev1.
    pose proof (IHv2 _ _ _ Heq2 Hw1
      (T_conv _ _ _ _ _ Hw2 (ty_eq_subst1 _ _ _ _ _ _ HG (TE_sym _ _ _ _ EC) (T_false _ _ HG)))
      ltac:(eassumption))
      as Ev2.
    split; [exact (E_conv _ _ _ _ _ _ (E_if _ _ _ _ _ _ _ _ _ _ EC Eee Ev1 Ev2) E1) |].
    apply (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1)),
      (TE_trans _ _ _ _ _ (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eee)), E2.
  (* com *)
  - intros r r' es T b _ IHT _ IHb Gamma A1 e2 A2 Heq H1 H2 Hr2; destruct e2; cbn in Heq;
      try discriminate; inversion Hr2; subst; cbn in Heq.
    injection Heq as <- <- Hes HeqT Heqb; apply disj_inj in Hes; subst es0.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (Hk1 & ->) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (Hk2 & ->) & E2).
    pose proof Hk1 as (HA & Ht1 & Hb1 & _); destruct Hk2 as (_ & Ht2 & Hb2 & _).
    assert (Hinv : forall e, In e es -> cof_le [cshift (eqc e)] [cshift (disj es)])
      by (intros e He c [<- | []]; exact (proj2 sys_ok_tube e es He)).
    pose proof (IHT _ _ _ _ HeqT sys_ok_tube Hinv Ht1 Ht2 ltac:(eassumption)) as Ett.
    pose proof (IHb _ _ _ Heqb Hb1 Hb2 ltac:(eassumption)) as Ebb.
    split; [| exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) E2)].
    refine (E_conv _ _ _ _ _ _ _ E1); apply E_com;
      [exact (has_ty_kan _ _ _ _ _ _ _ _ Hk1) | exact (TE_refl _ _ _ HA)
      | apply Entailment.E_refl | apply Entailment.E_refl | apply entails_head
      | apply entails_head | exact Ett | exact Ebb].
  (* unglue *)
  - intros a f e Ha _ IHe Gamma A1 e2 A2 Heq H1 H2 Hr2; destruct e2; cbn in Heq;
      try discriminate; injection Heq as <- Heq; inversion Hr2; subst.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (T1 & B1 & -> & Hf1 & He1) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (T2 & B2 & -> & Hf2 & He2) & E2).
    destruct (IHe _ _ _ _ Heq He1 He2 ltac:(eassumption)) as [Eee EG].
    destruct (glue_eq_inv _ _ _ _ _ _ _ _ _ Ha Ha EG) as (_ & _ & EB & _ & _ & Ef).
    split; [| exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) (TE_trans _ _ _ _ _ EB E2))].
    refine (E_conv _ _ _ _ _ _ _ E1); apply (E_unglue _ _ _ _ _ _ _ _ _ _ He1);
      [apply entails_head .. | exact Ef | exact Eee].
  (* a neutral, as a normal form *)
  - intros e He IHe Gamma A v2 Heq H1 H2 Hr2; inversion Hr2; subst;
      [exact (proj1 (IHe _ _ _ _ Heq H1 H2 ltac:(eassumption))) |
       destruct He; cbn in Heq; discriminate ..].
  (* true, false *)
  - intros Gamma A v2 Heq H1 _ _; destruct v2; cbn in Heq; try discriminate.
    exact (E_refl _ _ _ _ H1).
  - intros Gamma A v2 Heq H1 _ _; destruct v2; cbn in Heq; try discriminate.
    exact (E_refl _ _ _ _ H1).
  (* lam *)
  - intros t _ IHt Gamma A v2 Heq H1 H2 Hr2; destruct v2; cbn in Heq; try discriminate;
      injection Heq as Heq; inversion Hr2; subst; try no_ne.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (P & Q & -> & HP & Ht1) & E1).
    pose proof (lam_inv _ _ _ _ (T_conv _ _ _ _ _ H2 (TE_sym _ _ _ _ E1))) as Ht2.
    refine (E_conv _ _ _ _ _ _ _ E1); apply (E_lam _ _ _ _ _ _ HP).
    exact (IHt _ _ _ Heq Ht1 Ht2 ltac:(eassumption)).
  (* pair *)
  - intros t w _ IHt _ IHw Gamma A v2 Heq H1 H2 Hr2; destruct v2; cbn in Heq;
      try discriminate; injection Heq as Heqt Heqw; inversion Hr2; subst; try no_ne.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (P & Q & -> & HP & HQ & Ht1 & Hw1) & E1).
    destruct (pair_inv _ _ _ _ _ (T_conv _ _ _ _ _ H2 (TE_sym _ _ _ _ E1))) as [Ht2 Hw2].
    pose proof (IHt _ _ _ Heqt Ht1 Ht2 ltac:(eassumption)) as Ett.
    pose proof (IHw _ _ _ Heqw Hw1 (T_conv _ _ _ _ _ Hw2
      (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ HQ) (E_sym _ _ _ _ _ Ett)))
      ltac:(eassumption)) as Eww.
    exact (E_conv _ _ _ _ _ _ (E_pair _ _ _ _ _ _ _ _ HP HQ Ett Eww) E1).
  (* plam *)
  - intros t _ IHt Gamma A v2 Heq H1 H2 Hr2; destruct v2; cbn in Heq; try discriminate;
      injection Heq as Heq; inversion Hr2; subst; try no_ne.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (L & a0 & a1 & -> & Ht1 & _ & _) & E1).
    destruct (plam_inv _ _ _ _ _ (T_conv _ _ _ _ _ H2 (TE_sym _ _ _ _ E1))) as (Ht2 & _ & _).
    refine (E_conv _ _ _ _ _ _ _ E1); apply E_plam;
      [exact (T_conv _ _ _ _ _ H1 (TE_sym _ _ _ _ E1)) |].
    exact (IHt _ _ _ Heq Ht1 Ht2 ltac:(eassumption)).
  (* glue *)
  - intros es t b Ha _ IHt _ IHb Gamma A v2 Heq H1 H2 Hr2; destruct v2; cbn in Heq;
      try discriminate; inversion Hr2; subst; try no_ne; cbn in Heq.
    injection Heq as Hes Heqt Heqb; apply disj_inj in Hes; subst es0.
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (T1 & f1 & B1 & -> & HW & Hb1 & Ht1 & Htb) & E1).
    destruct (has_ty_inv _ _ _ _ H2) as (X2 & (T2 & f2 & B2 & -> & _ & Hb2 & Ht2 & _) & E2).
    destruct (glue_eq_inv _ _ _ _ _ _ _ _ _ Ha Ha (TE_trans _ _ _ _ _ E1 (TE_sym _ _ _ _ E2)))
      as (_ & _ & EB & ET & _ & _).
    pose proof (IHb _ _ _ Heqb Hb1 (T_conv _ _ _ _ _ Hb2 (TE_sym _ _ _ _ EB)) ltac:(eassumption))
      as Ebb.
    assert (Hinv : forall e, In e es -> cof_le [eqc e] [disj es])
      by (intros e He c [<- | []]; exact (eqc_disj e es He)).
    pose proof (IHt _ _ _ _ Heqt sys_ok_glue Hinv Ht1 (T_conv _ _ _ _ _ Ht2 (TE_sym _ _ _ _ ET))
      ltac:(eassumption)) as Ett.
    refine (E_conv _ _ _ _ _ _ _ E1); apply E_glue;
      [exact HW | apply entails_head | apply entails_head | exact Ett | exact Ebb | exact Htb].
  (* Bool *)
  - intros Gamma C2 Heq H1 _ _; destruct C2; cbn in Heq; try discriminate.
    exact (TE_refl _ _ _ H1).
  (* Pi, Sigma *)
  - intros A B _ IHA _ IHB Gamma C2 Heq H1 H2 Hr2; destruct C2; cbn in Heq; try discriminate;
      injection Heq as HeqA HeqB; inversion Hr2; subst.
    destruct (wf_pi_inv _ _ _ _ H1) as [HA HB]; destruct (wf_pi_inv _ _ _ _ H2) as [HA' HB'].
    pose proof (IHA _ _ HeqA HA HA' ltac:(eassumption)) as EA.
    apply (TE_pi _ _ _ _ _ _ HA EA), (IHB _ _ HeqB HB); [| assumption].
    exact (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA EA _ HB').
  - intros A B _ IHA _ IHB Gamma C2 Heq H1 H2 Hr2; destruct C2; cbn in Heq; try discriminate;
      injection Heq as HeqA HeqB; inversion Hr2; subst.
    destruct (wf_sigma_inv _ _ _ _ H1) as [HA HB]; destruct (wf_sigma_inv _ _ _ _ H2) as [HA' HB'].
    pose proof (IHA _ _ HeqA HA HA' ltac:(eassumption)) as EA.
    apply (TE_sigma _ _ _ _ _ _ HA EA), (IHB _ _ HeqB HB); [| assumption].
    exact (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA EA _ HB').
  (* Path *)
  - intros A a0 a1 _ IHA _ IH0 _ IH1 Gamma C2 Heq H1 H2 Hr2; destruct C2; cbn in Heq;
      try discriminate; injection Heq as HeqA Heq0 Heq1; inversion Hr2; subst.
    destruct (wf_path_inv _ _ _ _ _ H1) as (HA & H01 & H11).
    destruct (wf_path_inv _ _ _ _ _ H2) as (HA' & H02 & H12).
    pose proof (IHA _ _ HeqA HA HA' ltac:(eassumption)) as EA.
    apply (TE_path [] _ _ _ _ _ _ _ EA).
    + exact (IH0 _ _ _ Heq0 H01
        (T_conv _ _ _ _ _ H02 (ty_eq_dsubst1 [] _ _ _ _ (TE_sym _ _ _ _ EA))) ltac:(eassumption)).
    + exact (IH1 _ _ _ Heq1 H11
        (T_conv _ _ _ _ _ H12 (ty_eq_dsubst1 [] _ _ _ _ (TE_sym _ _ _ _ EA))) ltac:(eassumption)).
  (* the empty system *)
  - intros k u phi Gamma T s2 _ _ _ H1 _ Hr2; inversion Hr2; subst.
    exact (E_refl _ _ _ _ H1).
  (* a system's first entry *)
  - intros k u e es n s Hp Hfix _ IHn _ IHs phi Gamma T s2 Heq Hok Hinv H1 H2 Hr2.
    inversion Hr2 as [| ? ? ? ? n2 s2' _ Hfix2 Hn2r Hr2']; subst; cbn in Heq;
      injection Heq as Heqn Heqs.
    pose proof (Hinv e (or_introl eq_refl)) as Hc; destruct (proj1 Hok e Hp) as [Hu Hsat].
    pose proof (split_entry_ty _ _ _ _ _ _ Hc _ _ Hsat Hfix H1) as Hn1.
    pose proof (split_entry_ty _ _ _ _ _ _ Hc _ _ Hsat Hfix2 H2) as Hn2.
    destruct (split_inv _ _ _ _ _ _ _ H1) as (_ & _ & Hs1 & _).
    destruct (split_inv _ _ _ _ _ _ _ H2) as (_ & _ & Hs2 & _).
    apply (split_eq _ _ _ _ _ _ Hc _ _ _ _ Hu Hfix Hfix2 H1).
    + exact (IHn _ _ _ Heqn Hn1 Hn2 Hn2r).
    + apply (IHs _ _ _ _ Heqs Hok); [| exact Hs1 | exact Hs2 | exact Hr2'].
      intros e' He' c [<- | Hc']; [exact (proj2 Hok e' es He') |].
      exact (Hinv e' (or_intror He') c Hc').
Qed.

Theorem rep_ne_unique Gamma e1 e2 A1 A2 :
  rep_ne e1 -> rep_ne e2 -> erase_tm e1 = erase_tm e2 ->
  has_ty [] Gamma e1 A1 -> has_ty [] Gamma e2 A2 ->
  tm_eq [] Gamma e1 e2 A1 /\ ty_eq [] Gamma A1 A2.
Proof.
  intros H1 H2 Heq Ht1 Ht2; exact (proj1 rep_unique_all _ H1 _ _ _ _ Heq Ht1 Ht2 H2).
Qed.

Theorem rep_nf_unique Gamma v1 v2 A :
  rep_nf v1 -> rep_nf v2 -> erase_tm v1 = erase_tm v2 ->
  has_ty [] Gamma v1 A -> has_ty [] Gamma v2 A -> tm_eq [] Gamma v1 v2 A.
Proof.
  intros H1 H2 Heq Ht1 Ht2; exact (proj1 (proj2 rep_unique_all) _ H1 _ _ _ Heq Ht1 Ht2 H2).
Qed.

Theorem rep_ty_unique Gamma C1 C2 :
  rep_ty C1 -> rep_ty C2 -> erase_ty C1 = erase_ty C2 ->
  wf_ty [] Gamma C1 -> wf_ty [] Gamma C2 -> ty_eq [] Gamma C1 C2.
Proof.
  intros H1 H2 Heq Ht1 Ht2.
  exact (proj1 (proj2 (proj2 rep_unique_all)) _ H1 _ _ Heq Ht1 Ht2 H2).
Qed.
