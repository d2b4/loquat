(** The laws of C3's relations at a Glue closure off its cofibration
    (NbeClaws.v states them), from the laws at its [T] and its [B]: the
    case of Glue types in NbePerLaws.v's induction.

    Source: Written here, following C2's NbePerLawsGlue.v
    (CartesianGlue), unchanged, and through it C1c's NbePerLaws.v
    (CartesianPiSigma), its cases of Π and Σ, and through it Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §4.4 (p. 46). Departure: the
    equality of Glue closures asks that their [unglue]s interchange
    (NbePer.v), and the interchange of [unglue]s is symmetric and
    transitive on related computations (NbeClaws.v), which gives the
    laws of that clause; [cper] at a Glue closure off its cofibration
    relates the [unglue]s of either closure alike; and the readbacks of
    the equivalences agree as equality does (NbePerGlue.v's [ceqv]).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePerGlue,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export NbePerGlue.
Import ListNotations.

(** * The laws at one stage *)

Section Level.

Variables (a : cof) (T B : ty).
Hypothesis IHT : forall rho delta A' rho' delta',
  cteq T rho delta A' rho' delta' -> cteq_laws T rho delta A' rho' delta'.
Hypothesis IHB : forall rho delta A' rho' delta',
  cteq B rho delta A' rho' delta' -> cteq_laws B rho delta A' rho' delta'.

(** At closures whose cofibrations hold at the same later stages, and
    whose [B]s are equal and [T]s equal where they hold, the relations
    of [B] and of [T] where [a] holds are equivalent and partial
    equivalences. *)
Lemma glue_level a' T' B' rho delta rho' delta' :
  (forall s, decide [] (csubst (dcomp s delta) a) = decide [] (csubst (dcomp s delta') a')) ->
  cteq B rho delta B' rho' delta' ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     cteq T (cenv_shift s rho) (dcomp s delta) T' (cenv_shift s rho') (dcomp s delta')) ->
  claws B rho delta B' rho' delta' /\ per (cper B rho delta) /\ per (ctper a T rho delta) /\
  (forall c c', ctper a T rho delta c c' <-> ctper a' T' rho' delta' c c').
Proof.
  intros D HB HT. pose proof (proj1 (IHB _ _ _ _ _ HB)) as LB.
  split; [exact LB | split; [exact (claws_per _ _ _ _ _ _ LB) |]].
  assert (LT : forall s, decide [] (csubst (dcomp s delta) a) = true ->
             claws T (cenv_shift s rho) (dcomp s delta) T' (cenv_shift s rho') (dcomp s delta'))
    by (intros s Hs; exact (proj1 (IHT _ _ _ _ _ (HT s Hs)))).
  split.
  - split; [intros c c' H s Hs | intros c c' c'' H H' s Hs];
      destruct (LT s Hs) as (_ & S & Tr); [apply S, H, Hs | eapply Tr; [apply H | apply H']; exact Hs].
  - intros c c'; split; intros H s Hs.
    + rewrite <- D in Hs. apply (proj1 (LT s Hs)), H, Hs.
    + apply (proj1 (LT s Hs)), H. rewrite <- D; exact Hs.
Qed.

Variables (f : tm).

(** The relations at the base stage and at a later stage, from
    [gteq]. *)
Lemma gteq_base a' T' f' B' rho delta rho' delta' :
  gteq a T f B rho delta a' T' f' B' rho' delta' ->
  claws B rho delta B' rho' delta' /\ per (cper B rho delta) /\ per (ctper a T rho delta) /\
  (forall c c', ctper a T rho delta c c' <-> ctper a' T' rho' delta' c c').
Proof. intros (D & B0 & _ & Ts & _). apply glue_level; assumption. Qed.

Lemma gteq_shift a' T' f' B' rho delta rho' delta' sigma :
  gteq a T f B rho delta a' T' f' B' rho' delta' ->
  claws B (cenv_shift sigma rho) (dcomp sigma delta) B' (cenv_shift sigma rho')
    (dcomp sigma delta') /\
  per (cper B (cenv_shift sigma rho) (dcomp sigma delta)) /\
  per (ctper a T (cenv_shift sigma rho) (dcomp sigma delta)) /\
  (forall c c', ctper a T (cenv_shift sigma rho) (dcomp sigma delta) c c' <->
     ctper a' T' (cenv_shift sigma rho') (dcomp sigma delta') c c').
Proof.
  intros (D & _ & Bs & _ & Tss & _).
  apply glue_level; [exact (dec_shift _ _ _ _ D sigma) | apply Bs |].
  intros s Hs; apply Tss, Hs.
Qed.

Lemma gteq_claws a' T' f' B' rho delta rho' delta' :
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  gteq a T f B rho delta a' T' f' B' rho' delta' ->
  claws (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta'.
Proof.
  intros E E' G. destruct (gteq_base _ _ _ _ _ _ _ _ G) as (LB & PB & PT & ET).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 G))))))) as I.
  destruct PB as (Bs & Bt), PT as (Ps & Pt).
  split; [| split]; [intros c c' | intros c c' | intros c c' c''];
    rewrite ?(cper_glue_off _ _ _ _ _ _ _ _ E), ?(cper_glue_off _ _ _ _ _ _ _ _ E').
  - split; intros (Rc & Rc' & H1 & H2); split; [exact Rc | split; [exact Rc' |] | exact Rc |
      split; [exact Rc' |]].
    + split; [apply (proj1 LB) | apply ET, H2].
      exact (proj1 (proj2 (ich_four _ _ (conj Bs Bt) (conj Ps Pt) _ _ _ _ I Rc Rc' H2
        (or_introl H1)))).
    + apply ET in H2. split; [| exact H2].
      exact (proj1 (ich_four _ _ (conj Bs Bt) (conj Ps Pt) _ _ _ _ I Rc Rc' H2
        (or_intror (proj2 (proj1 LB _ _) H1)))).
  - intros (Rc & Rc' & H1 & H2). split; [exact Rc' | split; [exact Rc |]].
    split; [apply Bs, H1 | apply Ps, H2].
  - intros (Rc & _ & H1 & H2) (_ & Rc'' & H3 & H4). split; [exact Rc | split; [exact Rc'' |]].
    split; [eapply Bt | eapply Pt]; eassumption.
Qed.

Lemma gteq_sym a' T' f' B' rho delta rho' delta' :
  gteq a T f B rho delta a' T' f' B' rho' delta' ->
  gteq a' T' f' B' rho' delta' a T f B rho delta.
Proof.
  intros G. pose proof G as (D & B0 & Bs & Ts & Tss & F & I & Is & Q).
  split; [intros sigma; symmetry; apply D |].
  split; [exact (proj1 (proj2 (IHB _ _ _ _ _ B0))) |].
  split; [intros sigma; exact (proj1 (proj2 (IHB _ _ _ _ _ (Bs sigma)))) |].
  split; [intros sigma Hs; rewrite <- D in Hs; exact (proj1 (proj2 (IHT _ _ _ _ _ (Ts _ Hs)))) |].
  split; [intros sigma s Hs; rewrite <- (dec_shift _ _ _ _ D) in Hs;
    exact (proj1 (proj2 (IHT _ _ _ _ _ (Tss _ _ Hs)))) |].
  split.
  - intros sigma Hs x x' Hx. rewrite <- D in Hs.
    pose proof (proj1 (IHT _ _ _ _ _ (Ts _ Hs))) as (LT & ST & _).
    pose proof (proj1 (IHB _ _ _ _ _ (Bs sigma))) as (LB & SB & _).
    apply LB, SB, F; [exact Hs |]. apply ST, LT, Hx.
  - destruct (gteq_base _ _ _ _ _ _ _ _ G) as (LB & PB & PT & ET).
    split.
    + exact (ich_iff _ _ _ _ _ _ (proj1 LB) ET (ich_sym _ _ PB PT _ _ I)).
    + split; [| exact (ceqv_sym _ _ _ _ _ _ _ _ _ _ _ _ D Q)].
      intros sigma Hs. rewrite <- D in Hs.
      destruct (gteq_shift _ _ _ _ _ _ _ _ sigma G) as (LBs & PBs & PTs & ETs).
      exact (ich_iff _ _ _ _ _ _ (proj1 LBs) ETs (ich_sym _ _ PBs PTs _ _ (Is _ Hs))).
Qed.

Lemma gteq_trans_l a' T' f' B' rho delta rho' delta' a'' T'' f'' B'' rho'' delta'' :
  gteq a T f B rho delta a' T' f' B' rho' delta' ->
  gteq a T f B rho delta a'' T'' f'' B'' rho'' delta'' ->
  gteq a' T' f' B' rho' delta' a'' T'' f'' B'' rho'' delta''.
Proof.
  intros G G''. pose proof G as (D & B0 & Bs & Ts & Tss & F & I & Is & Q).
  destruct G'' as (D'' & B0'' & Bs'' & Ts'' & Tss'' & F'' & I'' & Is'' & Q'').
  split; [intros sigma; rewrite <- D; apply D'' |].
  split; [exact (proj1 (proj2 (proj2 (IHB _ _ _ _ _ B0))) _ _ _ B0'') |].
  split; [intros sigma; exact (proj1 (proj2 (proj2 (IHB _ _ _ _ _ (Bs sigma)))) _ _ _ (Bs'' sigma)) |].
  split; [intros sigma Hs; rewrite <- D in Hs;
    exact (proj1 (proj2 (proj2 (IHT _ _ _ _ _ (Ts _ Hs)))) _ _ _ (Ts'' _ Hs)) |].
  split; [intros sigma s Hs; rewrite <- (dec_shift _ _ _ _ D) in Hs;
    exact (proj1 (proj2 (proj2 (IHT _ _ _ _ _ (Tss _ _ Hs)))) _ _ _ (Tss'' _ _ Hs)) |].
  split.
  - (* [f' x] and [f'' x'] both relate to [f x]. *)
    intros sigma Hs x x' Hx. rewrite <- D in Hs.
    pose proof (proj1 (IHT _ _ _ _ _ (Ts _ Hs))) as (LT & ST & TT).
    pose proof (proj1 (IHB _ _ _ _ _ (Bs sigma))) as (LB & SB & TB).
    apply LT in Hx. apply LB.
    eapply TB; [apply SB, F; [exact Hs | eapply TT; [exact Hx | apply ST, Hx]] |
      apply F''; [exact Hs | exact Hx]].
  - destruct (gteq_base _ _ _ _ _ _ _ _ G) as (LB & PB & PT & ET).
    split.
    + exact (ich_iff _ _ _ _ _ _ (proj1 LB) ET (ich_trans _ _ PB PT _ _ _ I I'')).
    + split; [| exact (ceqv_trans_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D Q Q'')].
      intros sigma Hs. rewrite <- D in Hs.
      destruct (gteq_shift _ _ _ _ _ _ _ _ sigma G) as (LBs & PBs & PTs & ETs).
      exact (ich_iff _ _ _ _ _ _ (proj1 LBs) ETs
        (ich_trans _ _ PBs PTs _ _ _ (Is _ Hs) (Is'' _ Hs))).
Qed.

Lemma gteq_trans_r a' T' f' B' rho delta rho' delta' a'' T'' f'' B'' rho'' delta'' :
  gteq a T f B rho delta a' T' f' B' rho' delta' ->
  gteq a' T' f' B' rho' delta' a'' T'' f'' B'' rho'' delta'' ->
  gteq a T f B rho delta a'' T'' f'' B'' rho'' delta''.
Proof.
  intros G G'. pose proof G as (D & B0 & Bs & Ts & Tss & F & I & Is & Q).
  destruct G' as (D' & B0' & Bs' & Ts' & Tss' & F' & I' & Is' & Q').
  split; [intros sigma; rewrite D; apply D' |].
  split; [exact (proj2 (proj2 (proj2 (IHB _ _ _ _ _ B0))) _ _ _ B0') |].
  split; [intros sigma; exact (proj2 (proj2 (proj2 (IHB _ _ _ _ _ (Bs sigma)))) _ _ _ (Bs' sigma)) |].
  split; [intros sigma Hs; pose proof Hs as Hs'; rewrite D in Hs';
    exact (proj2 (proj2 (proj2 (IHT _ _ _ _ _ (Ts _ Hs)))) _ _ _ (Ts' _ Hs')) |].
  split; [intros sigma s Hs; pose proof Hs as Hs'; rewrite (dec_shift _ _ _ _ D) in Hs';
    exact (proj2 (proj2 (proj2 (IHT _ _ _ _ _ (Tss _ _ Hs)))) _ _ _ (Tss' _ _ Hs')) |].
  split.
  - (* [f x] relates to [f' x'], which relates to [f'' x']. *)
    intros sigma Hs x x' Hx. pose proof Hs as Hs'; rewrite D in Hs'.
    pose proof (proj1 (IHT _ _ _ _ _ (Ts _ Hs))) as (LT & ST & TT).
    pose proof (proj1 (IHB _ _ _ _ _ (Bs sigma))) as (LB & SB & TB).
    eapply TB; [exact (F _ Hs x x' Hx) | apply LB, (F' _ Hs')].
    apply LT. eapply TT; [apply ST, Hx | exact Hx].
  - destruct (gteq_base _ _ _ _ _ _ _ _ G) as (LB & PB & PT & ET).
    assert (EB : forall x y, cper B' rho' delta' x y <-> cper B rho delta x y)
      by (intros x y; symmetry; apply LB).
    assert (EP : forall x y, ctper a' T' rho' delta' x y <-> ctper a T rho delta x y)
      by (intros x y; symmetry; apply ET).
    split.
    + exact (ich_trans_r _ _ PB PT _ _ _ I (ich_iff _ _ _ _ _ _ EB EP I')).
    + split; [| exact (ceqv_trans_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D Q Q')].
      intros sigma Hs. pose proof Hs as Hs'; rewrite D in Hs'.
      destruct (gteq_shift _ _ _ _ _ _ _ _ sigma G) as (LBs & PBs & PTs & ETs).
      assert (EBs : forall x y, cper B' (cenv_shift sigma rho') (dcomp sigma delta') x y <->
                cper B (cenv_shift sigma rho) (dcomp sigma delta) x y)
        by (intros x y; symmetry; apply LBs).
      assert (EPs : forall x y,
                ctper a' T' (cenv_shift sigma rho') (dcomp sigma delta') x y <->
                ctper a T (cenv_shift sigma rho) (dcomp sigma delta) x y)
        by (intros x y; symmetry; apply ETs).
      exact (ich_trans_r _ _ PBs PTs _ _ _ (Is _ Hs) (ich_iff _ _ _ _ _ _ EBs EPs (Is' _ Hs'))).
Qed.

(** * The laws at a Glue closure *)

(** On its cofibration, a Glue closure is its [T]; off it, the laws
    hold of [gteq]. *)
Lemma cteq_laws_glue rho delta A' rho' delta' :
  cteq (TGlue a T f B) rho delta A' rho' delta' ->
  cteq_laws (TGlue a T f B) rho delta A' rho' delta'.
Proof.
  intros H. destruct (decide [] (csubst delta a)) eqn:E.
  - assert (H' : cteq T rho delta A' rho' delta')
      by (simpl in H; rewrite E in H; destruct (ty_head A' delta'); exact H).
    apply cteq_laws_head_l. simpl. rewrite E.
    apply (proj1 (cteq_laws_head_l T _ _ _ _ _)), IHT, H'.
  - destruct (cteq_glue_inv _ _ _ _ _ _ _ _ _ E H) as (a' & T' & f' & B' & Eh & E').
    assert (G : gteq a T f B rho delta a' T' f' B' rho' delta').
    { apply (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ E E').
      apply cteq_head_r in H; rewrite Eh in H; exact H. }
    apply cteq_laws_head_r. rewrite Eh.
    split; [exact (gteq_claws _ _ _ _ _ _ _ _ E E' G) |].
    split; [apply cteq_glue_off; [exact E' | exact E | apply gteq_sym, G] |].
    split; intros A'' rho'' delta'' H''.
    + destruct (cteq_glue_inv _ _ _ _ _ _ _ _ _ E H'') as (a'' & T'' & f'' & B'' & Eh'' & E'').
      apply cteq_head_r; rewrite Eh''. apply cteq_head_r in H''; rewrite Eh'' in H''.
      apply cteq_glue_off in H''; [| exact E | exact E''].
      apply cteq_glue_off; [exact E' | exact E'' |]. eapply gteq_trans_l; eassumption.
    + destruct (cteq_glue_inv _ _ _ _ _ _ _ _ _ E' H'') as (a'' & T'' & f'' & B'' & Eh'' & E'').
      apply cteq_head_r; rewrite Eh''. apply cteq_head_r in H''; rewrite Eh'' in H''.
      apply cteq_glue_off in H''; [| exact E' | exact E''].
      apply cteq_glue_off; [exact E | exact E'' |]. eapply gteq_trans_r; eassumption.
Qed.

End Level.
