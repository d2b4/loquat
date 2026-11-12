(** Top-level cut elimination for classical processes: every well-typed
    process reduces to one that is not a cut, and so acts on one of its
    endpoints. It is proved for a hereditary predicate: a process
    reduces to an action whose continuations satisfy the predicate in
    turn. Commuting conversions rename continuations, so the predicate
    carries a height that renaming keeps. A cut of two such processes
    satisfies it, by induction on the size of the cut type and then on
    the two heights: a principal reduction leaves cuts on smaller
    types, and a commuting conversion leaves a cut of lower height
    under an action.

    Source: Written here, following the cut elimination of Wadler
    (Propositions as Sessions, JFP 24(2-3), 2014, the version read;
    first at ICFP 2012), §3.7, Theorem 2, p. 404, where every process
    reduces to one that is not a cut, the top-level form of cut
    elimination for classical linear logic; his proof is a sketch, and
    the induction on the cut type and the heights is written here.
    Theorem 2 is stated for all of CP; here it holds for the fragment
    of `Syntax.v`, which has the units 1 and ⊥, ⊗, ⅋, ⊕ and &, but no
    forwarding, no units 0 and ⊤, no exponentials and no quantifiers,
    so the axiom cases of his sketch do not arise. His reduction is
    taken up to the structural equivalence of §3.7 (p. 402); here it is
    `steps`, the closure of `Typing.v`'s `step`, whose rule `S_sym`
    swaps the sides of a cut and `S_cut` reduces under one, in place of
    that equivalence and of the sketch's recursive elimination of a cut
    within a cut. The hereditary predicate is Session.Hereditary.

    System: Session. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Arith Lia Relations.
From Loquat.Session Require Import Syntax Typing Safety Progress
  RenamingSteps Hereditary.

(** * Cuts *)

Fixpoint size (A : sty) : nat :=
  match A with
  | One | Bot => 1
  | Tensor A B | Par A B | Plus A B | With A B => S (size A + size B)
  end.

Lemma size_dual A : size (dual A) = size A.
Proof. induction A; simpl; auto. Qed.

(** The cut lemma, for cut types of size [s] and heights summing to at
    most [k]. *)
Definition cut_hn (s k : nat) : Prop := forall A n m P Q G,
  size A = s -> n + m <= k -> hn n P -> hn m Q ->
  proc_ok G (cut A P Q) -> HN (cut A P Q).

(** A step of a cut of two actions leads to a process satisfying [HN],
    given the cut lemma for smaller types and for lower heights. *)
Lemma step_hn s k
  (Hout : forall A P Q G, size A < s -> HN P -> HN Q ->
    proc_ok G (cut A P Q) -> HN (cut A P Q))
  (Hin : forall k', k' < k -> cut_hn s k') :
  forall X R, step X R -> forall A n m P Q G, X = cut A P Q ->
  size A = s -> n + m <= k -> top n P -> top m Q -> proc_ok G X -> HN R.
Proof.
  assert (Htop : forall n P, top n P -> hn n P)
    by (intros n0 P0 H0; apply hn_top; exists P0;
        split; [constructor | exact H0]).
  induction 1 as [Q0 | A1 B P1 P2 R0 | A1 B P1 Q1 Q2 | A1 B P1 Q1 Q2 | A x P0 Q0
                 | A x P1 P2 Q0 Ho | A x P1 P2 Q0 Ho | A x P0 Q0 | A x P0 Q0
                 | A x P0 Q0 | A x P1 P2 Q0 | A P0 P0' Q0 Hst IH
                 | A P0 Q0 R Hst IH];
    intros A' n m P Q G E Hsz Hk TP TQ Ht; injection E as <- <- <-.
  (* Principal reductions: the cut lemma at smaller types. *)
  - destruct TQ as (m' & -> & HQ0).
    destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & _ & _ & TQ).
    destruct (wait_inv _ _ _ TQ) as [_ TQ0].
    exists m'. exact (hn_ren _ _ HQ0 _ TQ0 _).
  - destruct TP as (n' & -> & HP1 & HP2). destruct TQ as (m' & -> & HR0).
    pose proof (preservation _ _ (S_send A1 B P1 P2 R0) _ Ht) as Ht'.
    destruct (cut_inv _ _ _ _ Ht') as (H1 & H2 & _ & _ & Tin).
    simpl in Hsz.
    apply (Hout B _ _ G); [lia | exists n'; exact HP2 | | exact Ht'].
    exact (Hout A1 _ _ _ ltac:(lia) (ex_intro _ n' HP1) (ex_intro _ m' HR0)
      Tin).
  - destruct TP as (n' & -> & HP1). destruct TQ as (m' & -> & HQ1 & HQ2).
    pose proof (preservation _ _ (S_selL A1 B P1 Q1 Q2) _ Ht) as Ht'.
    simpl in Hsz.
    exact (Hout A1 _ _ _ ltac:(lia) (ex_intro _ n' HP1) (ex_intro _ m' HQ1)
      Ht').
  - destruct TP as (n' & -> & HP1). destruct TQ as (m' & -> & HQ1 & HQ2).
    pose proof (preservation _ _ (S_selR A1 B P1 Q1 Q2) _ Ht) as Ht'.
    simpl in Hsz.
    exact (Hout B _ _ _ ltac:(lia) (ex_intro _ n' HP1) (ex_intro _ m' HQ2) Ht').
  (* Commuting conversions: the cut lemma at lower heights. *)
  - destruct TP as (n' & -> & HP0).
    pose proof (preservation _ _ (C_wait A x P0 Q0) _ Ht) as Ht'.
    destruct (wait_inv _ _ _ Ht') as [_ Tin].
    destruct (Hin (n' + m) ltac:(lia) A n' m P0 Q0 _ Hsz (le_n _) HP0
      (Htop _ _ TQ) Tin) as [h Hh].
    exists (S h). exact (hn_wait _ _ _ _ (rt1n_refl _ _ _) Hh).
  - destruct TP as (n' & -> & HP1 & HP2).
    destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & _ & TPs & _).
    destruct (send_inv _ _ _ _ TPs) as (K1 & K2 & C & D & _ & _ & TP1 & _).
    pose proof (preservation _ _ (C_send_r A x P1 P2 Q0 Ho) _ Ht) as Ht'.
    destruct (send_inv _ _ _ _ Ht') as (L1 & L2 & C' & D' & _ & _ & _ & Tin).
    destruct (Hin (n' + m) ltac:(lia) A n' m P2 Q0 _ Hsz (le_n _) HP2
      (Htop _ _ TQ) Tin) as [h Hh].
    exists (S (Nat.max n' h)). apply (hn_send _ _ _ _ _ (rt1n_refl _ _ _)).
    + exact (hn_mono _ _ (hn_ren _ _ HP1 _ TP1 _) _ (Nat.le_max_l _ _)).
    + exact (hn_mono _ _ Hh _ (Nat.le_max_r _ _)).
  - destruct TP as (n' & -> & HP1 & HP2).
    destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & _ & TPs & TQ0).
    destruct (send_inv _ _ _ _ TPs) as (K1 & K2 & C & D & _ & _ & TP1 & TP2).
    pose proof (preservation _ _ (C_send_l A x P1 P2 Q0 Ho) _ Ht) as Ht'.
    destruct (send_inv _ _ _ _ Ht') as (L1 & L2 & C' & D' & _ & _ & Tin & _).
    destruct (Hin (n' + m) ltac:(lia) A n' m _ _ _ Hsz (le_n _)
      (hn_ren _ _ HP1 _ TP1 swap) (hn_ren _ _ (Htop _ _ TQ) _ TQ0 (up_ren S))
      Tin) as [h Hh].
    exists (S (Nat.max h n')). apply (hn_send _ _ _ _ _ (rt1n_refl _ _ _)).
    + exact (hn_mono _ _ Hh _ (Nat.le_max_l _ _)).
    + exact (hn_mono _ _ (hn_ren _ _ HP2 _ TP2 _) _ (Nat.le_max_r _ _)).
  - destruct TP as (n' & -> & HP0).
    destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & _ & TPr & TQ0).
    destruct (recv_inv _ _ _ TPr) as (C & D & _ & TP0).
    pose proof (preservation _ _ (C_recv A x P0 Q0) _ Ht) as Ht'.
    destruct (recv_inv _ _ _ Ht') as (C' & D' & _ & Tin).
    destruct (Hin (n' + m) ltac:(lia) A n' m _ _ _ Hsz (le_n _)
      (hn_ren _ _ HP0 _ TP0 swap) (hn_ren _ _ (Htop _ _ TQ) _ TQ0 (up_ren S))
      Tin) as [h Hh].
    exists (S h). exact (hn_recv _ _ _ _ (rt1n_refl _ _ _) Hh).
  - destruct TP as (n' & -> & HP0).
    pose proof (preservation _ _ (C_selL A x P0 Q0) _ Ht) as Ht'.
    destruct (selL_inv _ _ _ Ht') as (C & D & _ & Tin).
    destruct (Hin (n' + m) ltac:(lia) A n' m P0 Q0 _ Hsz (le_n _) HP0
      (Htop _ _ TQ) Tin) as [h Hh].
    exists (S h). exact (hn_selL _ _ _ _ (rt1n_refl _ _ _) Hh).
  - destruct TP as (n' & -> & HP0).
    pose proof (preservation _ _ (C_selR A x P0 Q0) _ Ht) as Ht'.
    destruct (selR_inv _ _ _ Ht') as (C & D & _ & Tin).
    destruct (Hin (n' + m) ltac:(lia) A n' m P0 Q0 _ Hsz (le_n _) HP0
      (Htop _ _ TQ) Tin) as [h Hh].
    exists (S h). exact (hn_selR _ _ _ _ (rt1n_refl _ _ _) Hh).
  - destruct TP as (n' & -> & HP1 & HP2).
    pose proof (preservation _ _ (C_offer A x P1 P2 Q0) _ Ht) as Ht'.
    destruct (offer_inv _ _ _ _ Ht') as (C & D & _ & Tin1 & Tin2).
    destruct (Hin (n' + m) ltac:(lia) A n' m P1 Q0 _ Hsz (le_n _) HP1
      (Htop _ _ TQ) Tin1) as [h1 Hh1].
    destruct (Hin (n' + m) ltac:(lia) A n' m P2 Q0 _ Hsz (le_n _) HP2
      (Htop _ _ TQ) Tin2) as [h2 Hh2].
    exists (S (Nat.max h1 h2)). apply (hn_offer _ _ _ _ _ (rt1n_refl _ _ _)).
    + exact (hn_mono _ _ Hh1 _ (Nat.le_max_l _ _)).
    + exact (hn_mono _ _ Hh2 _ (Nat.le_max_r _ _)).
  (* An action does not reduce. *)
  - destruct P0; simpl in TP; try contradiction; apply step_cut in Hst;
      discriminate.
  (* The mirror image, by the same cases. *)
  - apply (IH (dual A) m n Q0 P0 G eq_refl);
      [now rewrite size_dual | lia | exact TQ | exact TP |].
    exact (cut_flip _ _ _ _ Ht).
Qed.

Lemma cut_hn_all s : (forall A P Q G, size A < s -> HN P -> HN Q ->
  proc_ok G (cut A P Q) -> HN (cut A P Q)) -> forall k, cut_hn s k.
Proof.
  intros Hout k. induction k as [k IHk] using lt_wf_ind.
  intros A n m P Q G Hsz Hk HP HQ Ht.
  apply hn_top in HP as (P' & HsP & TP').
  apply hn_top in HQ as (Q' & HsQ & TQ').
  pose proof (preservation_steps _ _ _ (steps_cut_l _ _ _ _ HsP) Ht) as T1.
  pose proof (preservation_steps _ _ _ (steps_cut_l _ _ _ _ HsQ)
    (cut_flip _ _ _ _ T1)) as T2.
  pose proof (cut_flip _ _ _ _ T2) as T3. rewrite dual_involutive in T3.
  destruct (progress _ _ T3 eq_refl) as [R HR].
  destruct (step_hn s k Hout IHk _ _ HR A n m P' Q' G eq_refl Hsz Hk TP' TQ' T3)
    as [h Hh].
  exists h. apply (hn_back _ _ _ (steps_cut_l _ _ _ _ HsP)).
  assert (Hs1 : steps (cut A P' Q') R)
    by (econstructor; [exact HR | constructor]).
  pose proof (hn_back _ _ _ Hs1 Hh) as H.
  apply hn_sym, (hn_back _ _ _ (steps_cut_l _ _ _ _ HsQ)), hn_sym in H.
  rewrite dual_involutive in H. exact H.
Qed.

Theorem cut_HN A P Q G : HN P -> HN Q -> proc_ok G (cut A P Q) ->
  HN (cut A P Q).
Proof.
  assert (H : forall s A P Q G, size A = s -> HN P -> HN Q ->
    proc_ok G (cut A P Q) -> HN (cut A P Q)).
  { intros s. induction s as [s IHs] using lt_wf_ind.
    intros A0 P0 Q0 G0 Hs [n HP] [m HQ] Ht.
    exact (cut_hn_all s
      (fun A' P' Q' G' Hlt => IHs (size A') Hlt A' P' Q' G' eq_refl)
      (n + m) A0 n m P0 Q0 G0 Hs (le_n _) HP HQ Ht). }
  exact (H _ A P Q G eq_refl).
Qed.

(** * Cut elimination *)

Theorem typed_HN G P : proc_ok G P -> HN P.
Proof.
  induction 1 as [G x Hx He | G x P Hx Ht [h IH]
                 | G G1 G2 x A B P Q Hx Hs HP [h IHP] HQ [h' IHQ]
                 | G x A B P Hx Ht [h IH] | G x A B P Hx Ht [h IH]
                 | G x A B P Hx Ht [h IH]
                 | G x A B P Q Hx HP [h IHP] HQ [h' IHQ]
                 | G G1 G2 A P Q Hs HP IHP HQ IHQ].
  - exists 0. exact (hn_close _ _ _ (rt1n_refl _ _ _)).
  - exists (S h). exact (hn_wait _ _ _ _ (rt1n_refl _ _ _) IH).
  - exists (S (Nat.max h h')). apply (hn_send _ _ _ _ _ (rt1n_refl _ _ _)).
    + exact (hn_mono _ _ IHP _ (Nat.le_max_l _ _)).
    + exact (hn_mono _ _ IHQ _ (Nat.le_max_r _ _)).
  - exists (S h). exact (hn_recv _ _ _ _ (rt1n_refl _ _ _) IH).
  - exists (S h). exact (hn_selL _ _ _ _ (rt1n_refl _ _ _) IH).
  - exists (S h). exact (hn_selR _ _ _ _ (rt1n_refl _ _ _) IH).
  - exists (S (Nat.max h h')). apply (hn_offer _ _ _ _ _ (rt1n_refl _ _ _)).
    + exact (hn_mono _ _ IHP _ (Nat.le_max_l _ _)).
    + exact (hn_mono _ _ IHQ _ (Nat.le_max_r _ _)).
  - exact (cut_HN _ _ _ _ IHP IHQ (T_cut _ _ _ _ _ _ Hs HP HQ)).
Qed.

(** Every well-typed process reduces to one that is not a cut. *)
Corollary top_cut_elim G P : proc_ok G P ->
  exists P', steps P P' /\ subject P' <> None.
Proof.
  intros Ht. destruct (typed_HN _ _ Ht) as [n Hn].
  apply hn_top in Hn as (P' & Hs & Htop). exists P'. split; [exact Hs |].
  destruct P'; simpl in *; try discriminate; contradiction.
Qed.

(** * Examples *)

(** The process [pass] of Session.Typing reduces to an action. *)
Example pass_cut_elim : exists P', steps pass P' /\ subject P' <> None.
Proof. exact (top_cut_elim _ _ pass_typed). Qed.
