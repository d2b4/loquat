(** The laws of C1c's relations of NbePer.v, proved together by
    induction on the type: at a closure equal to some closure, [cper]
    is a partial equivalence, the same as at that closure; and [cteq]
    is symmetric and transitive, on either side. They are proved
    together because [cper] at [Σ] asks [cteq] of its family.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46): the PER [Π A F] of a PER [A] and a family [F]
    of PERs, and the universes, proved PERs simultaneously with their
    definition, with their extension functions respecting their
    equality. Departure: the laws of [cteq] join the induction, as C1c's
    [cper] at [Σ] refers to [cteq].

    System: CartesianPiSigma. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export NbePer.

(** * The partial-equivalence laws *)

(** At a closure equal to another, [cper] is the other's relation, and
    a partial equivalence. *)
Definition claws (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  (forall c c', cper A rho delta c c' <-> cper A' rho' delta' c c') /\
  (forall c c', cper A rho delta c c' -> cper A rho delta c' c) /\
  (forall c c' c'', cper A rho delta c c' -> cper A rho delta c' c'' ->
     cper A rho delta c c'').

(** Two closures equal to a third have the same relation. *)
Lemma claws_move B rho1 delta1 rho2 delta2 B' rho' delta' :
  (forall rho delta, cteq B rho delta B' rho' delta' -> claws B rho delta B' rho' delta') ->
  cteq B rho1 delta1 B' rho' delta' -> cteq B rho2 delta2 B' rho' delta' ->
  forall c c', cper B rho1 delta1 c c' <-> cper B rho2 delta2 c c'.
Proof.
  intros L H1 H2 c c'. rewrite (proj1 (L _ _ H1)), (proj1 (L _ _ H2)). reflexivity.
Qed.

Lemma claws_refl A rho delta A' rho' delta' c c' :
  claws A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c c.
Proof. intros (_ & S & T) H. eapply T; [exact H | apply S, H]. Qed.

(** The laws of two equal closures: [claws], symmetry, and
    transitivity on either side. [cper] at [Σ] asks [cteq] of its
    family, so these are proved together. *)
Definition cteq_laws (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  claws A rho delta A' rho' delta' /\
  cteq A' rho' delta' A rho delta /\
  (forall A'' rho'' delta'', cteq A rho delta A'' rho'' delta'' ->
     cteq A' rho' delta' A'' rho'' delta'') /\
  (forall A'' rho'' delta'', cteq A' rho' delta' A'' rho'' delta'' ->
     cteq A rho delta A'' rho'' delta'').

Theorem cteq_laws_hold A : forall rho delta A' rho' delta',
  cteq A rho delta A' rho' delta' -> cteq_laws A rho delta A' rho' delta'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho delta A' rho' delta' H;
    destruct A' as [| A' B' | A' B' | A' a0' a1']; try contradiction H.
  - split; [split; [reflexivity | split] |
      split; [exact I | split; intros A'' rho'' delta'' H''; exact H'']].
    + intros c c' (R & R' & S & S' & Hc). split; [exact R' | split; [exact R |]].
      split; [exact S' | split; [exact S |]].
      intros sigma. destruct (Hc sigma) as (t & H1 & H2).
      exists t; split; assumption.
    + intros c c' c'' (R & _ & S & _ & H1) (_ & R'' & _ & S'' & H2).
      split; [exact R | split; [exact R'' |]]. split; [exact S | split; [exact S'' |]].
      intros sigma.
      destruct (H1 sigma) as (t & Ha & Hb), (H2 sigma) as (t' & Hb' & Hc).
      rewrite (cnf_unique _ _ _ _ Hb Hb') in Ha. exists t'; split; assumption.
  - destruct H as (HA & HB).
    pose proof (fun xi sigma => IHA _ _ _ _ _ (HA xi sigma)) as LL.
    pose proof (fun xi sigma => proj1 (LL xi sigma)) as LA.
    pose proof (fun xi sigma a a' Ha => proj1 (IHB _ _ _ _ _ (HB xi sigma a a' Ha))) as LB.
    pose proof (fun xi sigma a a' => claws_refl _ _ _ _ _ _ a a' (LA xi sigma)) as RA.
    cbn beta in LB, RA.
    split; [split; [split | split] | split; [| split]].
    + intros (R & R' & Hf). split; [exact R | split; [exact R' |]].
      intros xi sigma a a' Ha.
      pose proof (proj2 (proj1 (LA xi sigma) a a') Ha) as Ha0.
      apply (proj1 (LB xi sigma a a (RA _ _ _ _ Ha0))), Hf, Ha0.
    + intros (R & R' & Hf). split; [exact R | split; [exact R' |]].
      intros xi sigma a a' Ha.
      pose proof (RA _ _ _ _ Ha) as Haa.
      apply (proj1 (LB xi sigma a a Haa)), Hf, (proj1 (LA xi sigma)), Ha.
    + (* [f' a] and [f a'] relate at [B] read at [a'], which is [B] read
         at [a], since both equal [B'] read at [a]. *)
      intros f f' (R & R' & Hf). split; [exact R' | split; [exact R |]].
      intros xi sigma a a' Ha.
      pose proof (proj1 (proj2 (LA xi sigma)) _ _ Ha) as Ha'.
      pose proof (proj1 (proj2 (LB _ _ _ _ Ha')) _ _ (Hf xi sigma a' a Ha')) as E.
      refine (proj1 (claws_move _ _ _ _ _ _ _ _ (fun r d H => proj1 (IHB r d _ _ _ H))
        (HB _ _ _ _ Ha') (HB _ _ _ _ (RA _ _ _ _ Ha)) _ _) E).
    + intros f f' f'' (R & _ & H1) (_ & R'' & H2).
      split; [exact R | split; [exact R'' |]].
      intros xi sigma a a' Ha.
      eapply (proj2 (proj2 (LB _ _ _ _ (RA _ _ _ _ Ha))));
        [apply H1, (RA _ _ _ _ Ha) | apply H2, Ha].
    + split; [intros xi sigma; apply (proj1 (proj2 (LL xi sigma))) |].
      intros xi sigma a a' Ha. apply (proj2 (proj1 (LA xi sigma) a a')) in Ha.
      apply (proj1 (proj2 (IHB _ _ _ _ _
        (HB xi sigma a' a (proj1 (proj2 (LA xi sigma)) _ _ Ha))))).
    + intros A'' rho'' delta'' H''.
      destruct A'' as [| A'' B'' | A'' B'' | A'' a0'' a1'']; try contradiction H''.
      destruct H'' as (HA'' & HB''). split.
      * intros xi sigma. apply (proj1 (proj2 (proj2 (LL xi sigma)))), HA''.
      * intros xi sigma a a' Ha. pose proof (proj2 (proj1 (LA xi sigma) a a') Ha) as Ha0.
        apply (proj1 (proj2 (proj2 (IHB _ _ _ _ _ (HB xi sigma a a (RA _ _ _ _ Ha0)))))),
          HB'', Ha0.
    + intros A'' rho'' delta'' H''.
      destruct A'' as [| A'' B'' | A'' B'' | A'' a0'' a1'']; try contradiction H''.
      destruct H'' as (HA'' & HB''). split.
      * intros xi sigma. apply (proj2 (proj2 (proj2 (LL xi sigma)))), HA''.
      * intros xi sigma a a' Ha.
        apply (proj2 (proj2 (proj2 (IHB _ _ _ _ _ (HB xi sigma a a (RA _ _ _ _ Ha)))))), HB''.
        apply (proj1 (proj1 (LA xi sigma) a a')), Ha.
  - destruct H as (HA0 & HB0 & HA & HB).
    pose proof (IHA _ _ _ _ _ HA0) as LL0.
    pose proof (proj1 LL0) as LA0.
    pose proof (fun a a' => claws_refl _ _ _ _ _ _ a a' LA0) as RA0.
    pose proof (fun xi sigma => IHA _ _ _ _ _ (HA xi sigma)) as LL.
    pose proof (fun xi sigma => proj1 (LL xi sigma)) as LA.
    pose proof (fun xi sigma a a' => claws_refl _ _ _ _ _ _ a a' (LA xi sigma)) as RA.
    cbn beta in RA0, RA.
    assert (MB : forall a1 a2 a', cper A rho delta a1 a' -> cper A rho delta a2 a' ->
      forall c c', cper B (ccons a1 rho) delta c c' <-> cper B (ccons a2 rho) delta c c')
      by (intros a1 a2 a' H1 H2; exact (claws_move _ _ _ _ _ _ _ _
            (fun r d H => proj1 (IHB r d _ _ _ H)) (HB0 _ _ H1) (HB0 _ _ H2))).
    split; [split; [split | split] | split; [| split]].
    + (* A neutral's family equals [B]'s, which equals [B']'s. *)
      intros (R & R' & H1 & H2 & N). split; [exact R | split; [exact R' |]].
      split; [apply LA0, H1 |].
      split; [apply (proj1 (proj1 (IHB _ _ _ _ _ (HB0 _ _ (RA0 _ _ H1))))), H2 |].
      intros d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha.
      pose proof (proj2 (proj1 (LA xi sigma) a a') Ha) as Ha0.
      exact (proj1 (proj2 (proj2 (IHB _ _ _ _ _ (HB xi sigma a a (RA _ _ _ _ Ha0))))) _ _ _
        (N d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha0)).
    + intros (R & R' & H1 & H2 & N). split; [exact R | split; [exact R' |]].
      apply (proj1 LA0) in H1. split; [exact H1 |].
      split; [apply (proj1 (proj1 (IHB _ _ _ _ _ (HB0 _ _ (RA0 _ _ H1))))), H2 |].
      intros d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha.
      pose proof (proj1 (proj1 (LA xi sigma) a a') Ha) as Ha'.
      exact (proj2 (proj2 (proj2 (IHB _ _ _ _ _ (HB xi sigma a a (RA _ _ _ _ Ha))))) _ _ _
        (N d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha')).
    + intros c c' (R & R' & H1 & H2 & N). split; [exact R' | split; [exact R |]].
      pose proof (proj1 (proj2 LA0) _ _ H1) as H1'.
      split; [exact H1' |]. split.
      * apply (MB _ _ _ H1 (RA0 _ _ H1')).
        apply (proj1 (proj2 (proj1 (IHB _ _ _ _ _ (HB0 _ _ H1))))), H2.
      * intros d xi sigma m A1 B1 rho1 delta1 e Hd. apply (N d). tauto.
    + intros c c' c'' (R & _ & H1 & H2 & N) (_ & R'' & H3 & H4 & N').
      split; [exact R | split; [exact R'' |]].
      split; [eapply (proj2 (proj2 LA0)); eassumption |]. split.
      * apply (MB _ _ _ H1 (RA0 _ _ (proj1 (proj2 LA0) _ _ H1))) in H4.
        eapply (proj2 (proj2 (proj1 (IHB _ _ _ _ _ (HB0 _ _ (RA0 _ _ H1)))))); eassumption.
      * intros d xi sigma m A1 B1 rho1 delta1 e [Hd | Hd]; [apply (N d) | apply (N' d)]; tauto.
    + split; [exact (proj1 (proj2 LL0)) |].
      split; [intros a a' Ha; apply (proj2 (proj1 LA0 a a')) in Ha;
        exact (proj1 (proj2 (IHB _ _ _ _ _ (HB0 a' a (proj1 (proj2 LA0) _ _ Ha))))) |].
      split; [intros xi sigma; apply (proj1 (proj2 (LL xi sigma))) |].
      intros xi sigma a a' Ha. apply (proj2 (proj1 (LA xi sigma) a a')) in Ha.
      apply (proj1 (proj2 (IHB _ _ _ _ _
        (HB xi sigma a' a (proj1 (proj2 (LA xi sigma)) _ _ Ha))))).
    + intros A'' rho'' delta'' H''.
      destruct A'' as [| A'' B'' | A'' B'' | A'' a0'' a1'']; try contradiction H''.
      destruct H'' as (HA0'' & HB0'' & HA'' & HB'').
      split; [exact (proj1 (proj2 (proj2 LL0)) _ _ _ HA0'') |].
      split; [intros a a' Ha; pose proof (proj2 (proj1 LA0 a a') Ha) as Ha0;
        exact (proj1 (proj2 (proj2 (IHB _ _ _ _ _ (HB0 a a (RA0 _ _ Ha0))))) _ _ _
          (HB0'' _ _ Ha0)) |].
      split.
      * intros xi sigma. apply (proj1 (proj2 (proj2 (LL xi sigma)))), HA''.
      * intros xi sigma a a' Ha. pose proof (proj2 (proj1 (LA xi sigma) a a') Ha) as Ha0.
        apply (proj1 (proj2 (proj2 (IHB _ _ _ _ _ (HB xi sigma a a (RA _ _ _ _ Ha0)))))),
          HB'', Ha0.
    + intros A'' rho'' delta'' H''.
      destruct A'' as [| A'' B'' | A'' B'' | A'' a0'' a1'']; try contradiction H''.
      destruct H'' as (HA0'' & HB0'' & HA'' & HB'').
      split; [exact (proj2 (proj2 (proj2 LL0)) _ _ _ HA0'') |].
      split; [intros a a' Ha;
        exact (proj2 (proj2 (proj2 (IHB _ _ _ _ _ (HB0 a a (RA0 _ _ Ha))))) _ _ _
          (HB0'' _ _ (proj1 (proj1 LA0 a a') Ha))) |].
      split.
      * intros xi sigma. apply (proj2 (proj2 (proj2 (LL xi sigma)))), HA''.
      * intros xi sigma a a' Ha.
        apply (proj2 (proj2 (proj2 (IHB _ _ _ _ _ (HB xi sigma a a (RA _ _ _ _ Ha)))))), HB''.
        apply (proj1 (proj1 (LA xi sigma) a a')), Ha.
  - destruct H as (HS & H0 & H1 & Q0 & Q1).
    pose proof (IHA _ _ _ _ _ H0) as LL0. pose proof (IHA _ _ _ _ _ H1) as LL1.
    destruct (proj1 LL0) as (L0 & S0 & T0). destruct (proj1 LL1) as (L1 & S1 & T1).
    pose proof (fun sigma r => IHA _ _ _ _ _ (HS sigma r)) as LL.
    pose proof (fun sigma r => proj1 (LL sigma r)) as LS.
    split; [split; [split | split] | split; [| split]].
    + intros (R & R' & P & E0 & E0' & E1 & E1').
      split; [exact R | split; [exact R' |]].
      split; [intros sigma r; apply (proj1 (LS sigma r)), P |].
      repeat split; apply L0 + apply L1; eapply T0 + eapply T1; eassumption.
    + intros (R & R' & P & E0 & E0' & E1 & E1').
      split; [exact R | split; [exact R' |]].
      split; [intros sigma r; apply (proj1 (LS sigma r)), P |].
      repeat split; (eapply T0; [apply L0; eassumption | apply S0, Q0])
        + (eapply T1; [apply L1; eassumption | apply S1, Q1]).
    + intros c c' (R & R' & P & E0 & E0' & E1 & E1').
      split; [exact R' | split; [exact R |]].
      split; [intros sigma r; apply (proj1 (proj2 (LS sigma r))), P |].
      repeat split; assumption.
    + intros c c' c'' (R & _ & P & E0 & E0' & E1 & E1') (_ & R'' & P' & F0 & F0' & F1 & F1').
      split; [exact R | split; [exact R'' |]].
      split; [intros sigma r; eapply (proj2 (proj2 (LS sigma r))); [apply P | apply P'] |].
      repeat split; assumption.
    + split; [intros sigma r; exact (proj1 (proj2 (LL sigma r))) |].
      split; [exact (proj1 (proj2 LL0)) | split; [exact (proj1 (proj2 LL1)) | split]].
      * apply L0, S0, Q0.
      * apply L1, S1, Q1.
    + intros A'' rho'' delta'' H''.
      destruct A'' as [| A'' B'' | A'' B'' | A'' a0'' a1'']; try contradiction H''.
      destruct H'' as (HS'' & H0'' & H1'' & Q0'' & Q1'').
      split; [intros sigma r; exact (proj1 (proj2 (proj2 (LL sigma r))) _ _ _ (HS'' sigma r)) |].
      split; [exact (proj1 (proj2 (proj2 LL0)) _ _ _ H0'') |].
      split; [exact (proj1 (proj2 (proj2 LL1)) _ _ _ H1'') | split].
      * apply L0. eapply T0; [apply S0, Q0 | exact Q0''].
      * apply L1. eapply T1; [apply S1, Q1 | exact Q1''].
    + intros A'' rho'' delta'' H''.
      destruct A'' as [| A'' B'' | A'' B'' | A'' a0'' a1'']; try contradiction H''.
      destruct H'' as (HS'' & H0'' & H1'' & Q0'' & Q1'').
      split; [intros sigma r; exact (proj2 (proj2 (proj2 (LL sigma r))) _ _ _ (HS'' sigma r)) |].
      split; [exact (proj2 (proj2 (proj2 LL0)) _ _ _ H0'') |].
      split; [exact (proj2 (proj2 (proj2 LL1)) _ _ _ H1'') | split].
      * eapply T0; [exact Q0 | apply L0, Q0''].
      * eapply T1; [exact Q1 | apply L1, Q1''].
Qed.

Corollary cteq_claws A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' -> claws A rho delta A' rho' delta'.
Proof. intros H; apply (proj1 (cteq_laws_hold _ _ _ _ _ _ H)). Qed.

Corollary cteq_sym A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' -> cteq A' rho' delta' A rho delta.
Proof. intros H; apply (proj1 (proj2 (cteq_laws_hold _ _ _ _ _ _ H))). Qed.

Corollary cteq_trans A rho delta A' rho' delta' A'' rho'' delta'' :
  cteq A rho delta A' rho' delta' -> cteq A' rho' delta' A'' rho'' delta'' ->
  cteq A rho delta A'' rho'' delta''.
Proof. intros H; apply (proj2 (proj2 (proj2 (cteq_laws_hold _ _ _ _ _ _ H)))). Qed.
