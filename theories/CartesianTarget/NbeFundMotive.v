(** The motives of the fundamental lemma of C5's completeness model,
    and their laws. A context is valid entry by entry ([cvctx]), each
    entry by the motive of a well-formed type ([cv_ty],
    NbeValidDeep.v: validity at every substitution of dimensions with
    every Glue type's parts at every depth). An equality of terms
    holds in the semantic judgments at every substitution of
    dimensions ([cv_eq]), and its motive ([cv_tmeq]) carries its
    type's [cv_ty], as C1c's does: [E_app] and [E_snd] read the family
    of their Π or Σ type, which the semantic judgment at the type does
    not give. A typing carries it too: [T_unglue] reads the [B] of its
    Glue type, which [ckv] drops where [φ] entails the cofibration. A
    typing also carries the premises of a split ([csplit_coh]) and of
    a composition ([ccom_coh]), as in C1c, the line a [cv_ty], whose
    parts the equation of composition at a Glue line reads
    (NbeSemComGlue.v), of an eliminator of the circle ([cs1ind_coh]),
    with the premises of its scrutinee's composition, since
    [E_s1ind_loop] and [E_s1ind_com] premise only the typing of the
    [s1ind] (NbeSemS1indComRule.v), of a code ([ccode_coh]), since
    the equality of its decoding with its type premises only the
    code's typing, and of a successor and of the natural numbers'
    eliminator ([cnat_coh]), since [E_natrec_zero] and [E_natrec_succ]
    premise only the typing of the [natrec], whose scrutinee is a
    successor in the second. An equality of types is semantic at every
    substitution of dimensions with the Kan predicate of the pair
    there ([csv], [ckanv] of NbeKanLineEq.v), and both sides are
    [cv_ty] ([cv_tyeq]): the motive C3 chose on 2026-10-23 and C4
    kept, since [ckv] of a pair is not closed under [TE_split]. The
    tactics at the end instantiate the motives of a rule's premises at
    a substitution of dimensions, ending with DimStability.v's
    [dprep]. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeFundMotive.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeValidDeep NbeKanLineEq.
From Loquat.CartesianTarget Require Import DimStability NbeKanUGlueOff.
Import ListNotations.

(** * The motives *)

Fixpoint cvctx (phi : list cof) (Gamma : list ty) : Prop :=
  match Gamma with
  | [] => True
  | A :: Gamma => cvctx phi Gamma /\ cv_ty phi Gamma A
  end.

Definition cv_tyeq (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  csv phi Gamma A A' /\ ckanv phi Gamma A A' /\ cv_ty phi Gamma A /\ cv_ty phi Gamma A'.

Definition cv_eq (phi : list cof) (Gamma : list ty) (t u : tm) (A : ty) : Prop :=
  forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t)
    (tm_dsubst zeta u) (ty_dsubst zeta A).

Notation cv_has phi Gamma t A := (cv_eq phi Gamma t t A).

(** The premises of [T_split] that [E_split] and [E_split_r] read. *)
Definition csplit_coh (phi : list cof) (Gamma : list ty) (e : tm) (A : ty) : Prop :=
  forall a t b u, e = tsplit a t b u ->
  entails phi (cor a b) /\ cv_has (b :: phi) Gamma u A /\ cv_eq (b :: a :: phi) Gamma t u A.

(** The premises of [T_com] that the rules of composition read. *)
Definition ccom_coh (phi : list cof) (Gamma : list ty) (e : tm) : Prop :=
  forall A r r' a t b, e = com A r r' a t b ->
  cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
  cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
  cv_has phi Gamma b (ty_dsubst1 r A) /\ cv_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A).

(** The premises of [T_s1ind] that the rules of the eliminator of the
    circle read, with those of its scrutinee's composition. *)
Definition cs1ind_coh (phi : list cof) (Gamma : list ty) (e : tm) : Prop :=
  forall C b l x, e = s1ind C b l x ->
  cv_ty phi (TS1 :: Gamma) C /\ cv_has phi Gamma b (ty_subst1 tbase C) /\
  cv_has (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) /\
  cv_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) /\
  cv_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) /\
  cv_has phi Gamma x TS1 /\ ccom_coh phi Gamma x.

(** The premises of a code's typing that the equality of its decoding
    with its type reads ([TE_El_pi] to [TE_El_glue]), whose only
    premise is that typing, at a level of the code's parts; and of
    C5's codes of sums and identity types ([TE_El_sum], [TE_El_id]). *)
Definition ccode_coh (phi : list cof) (Gamma : list ty) (e : tm) : Prop :=
  (forall a b, e = cpi a b \/ e = csigma a b -> exists j,
     cv_has phi Gamma a (TU j) /\ cv_has phi (TEl a :: Gamma) b (TU j)) /\
  (forall a a0 a1, e = cpath a a0 a1 -> exists j,
     cv_has (cshift_ctx phi) (dshift_ctx Gamma) a (TU j) /\
     cv_has phi Gamma a0 (TEl (tm_dsubst1 d0 a)) /\ cv_has phi Gamma a1 (TEl (tm_dsubst1 d1 a))) /\
  (forall c t f b, e = cglue c t f b -> exists j,
     cv_has phi Gamma b (TU j) /\ cv_has (c :: phi) Gamma t (TU j) /\
     cv_has (c :: phi) Gamma f (equiv (TEl t) (TEl b))) /\
  (forall a b, e = csum a b -> exists j, cv_has phi Gamma a (TU j) /\ cv_has phi Gamma b (TU j)) /\
  (forall a a0 a1, e = cid a a0 a1 -> exists j,
     cv_has phi Gamma a (TU j) /\ cv_has phi Gamma a0 (TEl a) /\ cv_has phi Gamma a1 (TEl a)).

(** The premises of [T_succ], and of [T_natrec] with the predecessor
    of a successor scrutinee, that [E_natrec_zero] and [E_natrec_succ]
    read. *)
Definition cnat_coh (phi : list cof) (Gamma : list ty) (e : tm) : Prop :=
  (forall n, e = tsucc n -> cv_has phi Gamma n TNat) /\
  (forall C z s n, e = natrec C z s n ->
     cv_ty phi (TNat :: Gamma) C /\ cv_has phi Gamma z (ty_subst1 tzero C) /\
     cv_has phi (C :: TNat :: Gamma) s (natrec_step_ty C) /\ cv_has phi Gamma n TNat /\
     forall n0, n = tsucc n0 -> cv_has phi Gamma n0 TNat).

Definition cv_typing (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  cv_has phi Gamma t A /\ csplit_coh phi Gamma t A /\ ccom_coh phi Gamma t /\ cs1ind_coh phi Gamma t /\
  ccode_coh phi Gamma t /\ cnat_coh phi Gamma t /\ cv_ty phi Gamma A.

Definition cv_tmeq (phi : list cof) (Gamma : list ty) (t u : tm) (A : ty) : Prop :=
  cv_eq phi Gamma t u A /\ cv_ty phi Gamma A.

(** The motive of the type of a typing. *)
Notation cv_typing_ty H := (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))).

(** A typing of a term that is neither a split, a composition, an
    eliminator of the circle, a code of a Π, Σ, path, Glue, sum or
    identity type, a successor nor an eliminator of the natural
    numbers. *)
Lemma cv_typing_intro phi Gamma t A : cv_has phi Gamma t A -> cv_ty phi Gamma A ->
  (forall a t1 b u, t <> tsplit a t1 b u) -> (forall B r r' a t1 b, t <> com B r r' a t1 b) ->
  (forall C b l x, t <> s1ind C b l x) -> (forall a b, t <> cpi a b) -> (forall a b, t <> csigma a b) ->
  (forall a a0 a1, t <> cpath a a0 a1) -> (forall c t1 f b, t <> cglue c t1 f b) ->
  (forall a b, t <> csum a b) -> (forall a a0 a1, t <> cid a a0 a1) -> (forall n, t <> tsucc n) ->
  (forall C z s n, t <> natrec C z s n) -> cv_typing phi Gamma t A.
Proof.
  intros H HA Hs Hc Hi Hp Hg Hl Hu Hsum Hid Hsu Hn.
  split; [exact H | split; [| split; [| split; [| split; [| split; [| exact HA]]]]]].
  - intros a t1 b u E; destruct (Hs _ _ _ _ E).
  - intros B r r' a t1 b E; destruct (Hc _ _ _ _ _ _ E).
  - intros C b l x E; destruct (Hi _ _ _ _ E).
  - split; [| split; [| split; [| split]]].
    + intros a b [E | E]; [destruct (Hp _ _ E) | destruct (Hg _ _ E)].
    + intros a a0 a1 E; destruct (Hl _ _ _ E).
    + intros c t1 f b E; destruct (Hu _ _ _ _ E).
    + intros a b E; destruct (Hsum _ _ E).
    + intros a a0 a1 E; destruct (Hid _ _ _ E).
  - split; [intros n E; destruct (Hsu _ E) | intros C z s n E; destruct (Hn _ _ _ _ E)].
Qed.

(** * Contexts *)

Lemma cvctx_csem phi Gamma : cvctx phi Gamma ->
  forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma).
Proof.
  induction Gamma as [| A Gamma IH]; intros H zeta; [apply csem_ctx_nil |].
  destruct H as (HG & HA).
  exact (csem_ctx_cons _ _ _ (IH HG zeta) (csem_ty_wf_l _ _ _ _ (ckv_csv _ _ _ _ (proj1 HA) zeta))).
Qed.

Lemma cvctx_var phi Gamma n A : cvctx phi Gamma -> in_ctx Gamma n A -> cv_ty phi Gamma A.
Proof.
  intros H Hin; revert H; induction Hin as [Gamma B | Gamma A B n Hin IH]; intros (HG & HB);
    refine (cv_ty_wk _ _ _ _ (fun zeta => csem_ty_wf_l _ _ _ _ (ckv_csv _ _ _ _ (proj1 HB) zeta)) _);
    [exact HB | exact (IH HG)].
Qed.

(** * Equalities of types *)

(** A valid pair is Kan at every substitution of dimensions and level:
    the clauses of the [com_u] codes that NbeKanLineEq.v's [ckanv_ckv]
    asks hold ([cuhyps_kan_all], NbeKanUGlueOff.v). *)
Lemma ckanv_of_ckv phi Gamma A A' : ckv phi Gamma A A' -> ckanv phi Gamma A A'.
Proof. apply ckanv_ckv; exact cuhyps_kan_all. Qed.

Lemma cv_tyeq_refl phi Gamma A : cv_ty phi Gamma A -> cv_tyeq phi Gamma A A.
Proof.
  intros K; exact (Logic.conj (ckv_csv _ _ _ _ (proj1 K)) (Logic.conj (ckanv_of_ckv _ _ _ _ (proj1 K)) (Logic.conj K K))).
Qed.

Lemma cv_tyeq_sym phi Gamma A A' : cv_tyeq phi Gamma A A' -> cv_tyeq phi Gamma A' A.
Proof.
  intros (H & K & KA & KA'); exact (Logic.conj (csv_sym _ _ _ _ H) (Logic.conj (ckanv_sym _ _ _ _ H K) (Logic.conj KA' KA))).
Qed.

Lemma cv_tyeq_trans phi Gamma A A' A'' : cv_tyeq phi Gamma A A' -> cv_tyeq phi Gamma A' A'' ->
  cv_tyeq phi Gamma A A''.
Proof.
  intros (H & K & KA & _) (H' & K' & _ & KA''); split; [exact (csv_trans _ _ _ _ _ H H') |].
  exact (Logic.conj (ckanv_trans _ _ _ _ _ H K K') (Logic.conj KA KA'')).
Qed.

(** Splits and absurd hypotheses, given both sides valid. *)
Lemma cv_tyeq_split phi Gamma A A' a b : entails phi (cor a b) ->
  cv_ty phi Gamma A -> cv_ty phi Gamma A' ->
  cv_tyeq (a :: phi) Gamma A A' -> cv_tyeq (b :: phi) Gamma A A' -> cv_tyeq phi Gamma A A'.
Proof.
  intros Hab KA KA' (Ha & Ka & _) (Hb & Kb & _); split; [| exact (Logic.conj (ckanv_split _ _ _ _ _ _ Hab Ka Kb) (Logic.conj KA KA'))].
  intros zeta; exact (csem_ty_split _ _ _ _ _ _ (proj1 (ckv_csv _ _ _ _ (proj1 KA) zeta))
    (CartesianInterval_Conj.Stability.entails_subst _ _ Hab zeta) (Ha zeta) (Hb zeta)).
Qed.

Lemma cv_tyeq_absurd phi Gamma A A' : entails phi cbot ->
  cv_ty phi Gamma A -> cv_ty phi Gamma A' -> cv_tyeq phi Gamma A A'.
Proof.
  intros Hb KA KA'; split; [| exact (Logic.conj (ckanv_absurd _ _ _ _ Hb) (Logic.conj KA KA'))].
  intros zeta; exact (csem_ty_absurd _ _ _ _ (proj1 (ckv_csv _ _ _ _ (proj1 KA) zeta))
    (CartesianInterval_Conj.Stability.entails_subst _ _ Hb zeta)).
Qed.

Lemma cv_tyeq_le psi phi Gamma A A' : CartesianInterval_Conj.Stability.cof_le psi phi ->
  cv_tyeq phi Gamma A A' -> cv_tyeq psi Gamma A A'.
Proof.
  intros Hle (H & K & KA & KA'); split; [exact (csv_le _ _ _ _ _ Hle H) |].
  exact (Logic.conj (ckanv_le _ _ _ _ _ Hle K) (Logic.conj (cv_ty_le _ _ _ _ Hle KA) (cv_ty_le _ _ _ _ Hle KA'))).
Qed.

(** * Equalities of terms *)

Lemma csem_tm_l phi Gamma t u A : csem_tm_eq phi Gamma t u A -> csem_has_ty phi Gamma t A.
Proof. intros H; exact (csem_tm_trans _ _ _ _ _ _ H (csem_tm_sym _ _ _ _ _ H)). Qed.

Lemma cv_eq_l phi Gamma t u A : cv_eq phi Gamma t u A -> cv_has phi Gamma t A.
Proof. intros H zeta; exact (csem_tm_l _ _ _ _ _ (H zeta)). Qed.

Lemma cv_eq_sym phi Gamma t u A : cv_eq phi Gamma t u A -> cv_eq phi Gamma u t A.
Proof. intros H zeta; exact (csem_tm_sym _ _ _ _ _ (H zeta)). Qed.

Lemma cv_eq_trans phi Gamma t u v A : cv_eq phi Gamma t u A -> cv_eq phi Gamma u v A ->
  cv_eq phi Gamma t v A.
Proof. intros H H' zeta; exact (csem_tm_trans _ _ _ _ _ _ (H zeta) (H' zeta)). Qed.

(** Conversion, under stronger hypotheses. *)
Lemma cv_eq_conv psi phi Gamma t u A B : CartesianInterval_Conj.Stability.cof_le psi phi -> cv_tyeq phi Gamma A B ->
  cv_eq psi Gamma t u A -> cv_eq psi Gamma t u B.
Proof.
  intros Hle HAB H; destruct (cv_tyeq_le _ _ _ _ _ Hle HAB) as (HS & _).
  intros zeta; exact (csem_tm_conv _ _ _ _ _ _ (H zeta) (HS zeta)).
Qed.

Lemma csplit_coh_conv phi Gamma t A B : cv_tyeq phi Gamma A B ->
  csplit_coh phi Gamma t A -> csplit_coh phi Gamma t B.
Proof.
  intros HAB H a t1 b u E; destruct (H _ _ _ _ E) as (Hab & Hu & Htu).
  split; [exact Hab | split].
  - exact (cv_eq_conv _ _ _ _ _ _ _ (CartesianInterval_Conj.Stability.cof_le_tl _ _) HAB Hu).
  - exact (cv_eq_conv _ _ _ _ _ _ _ (CartesianInterval_Conj.Stability.cof_le_incl _ _ (fun c H => in_cons _ _ _ (in_cons _ _ _ H))) HAB Htu).
Qed.

Lemma cv_typing_conv phi Gamma t A B : cv_tyeq phi Gamma A B ->
  cv_typing phi Gamma t A -> cv_typing phi Gamma t B.
Proof.
  intros HAB (H & Hs & Hc & Hi & Hd & Hn & _); split; [exact (cv_eq_conv _ _ _ _ _ _ _ (CartesianInterval_Conj.Stability.cof_le_incl _ _ (fun c H => H)) HAB H) |].
  exact (Logic.conj (csplit_coh_conv _ _ _ _ _ HAB Hs) (Logic.conj Hc (Logic.conj Hi (Logic.conj Hd (Logic.conj Hn (proj2 (proj2 (proj2 HAB)))))))).
Qed.

Lemma cv_tmeq_sym phi Gamma t u A : cv_tmeq phi Gamma t u A -> cv_tmeq phi Gamma u t A.
Proof. intros (H & K); exact (Logic.conj (cv_eq_sym _ _ _ _ _ H) K). Qed.

Lemma cv_tmeq_trans phi Gamma t u v A : cv_tmeq phi Gamma t u A -> cv_tmeq phi Gamma u v A ->
  cv_tmeq phi Gamma t v A.
Proof. intros (H & K) (H' & _); exact (Logic.conj (cv_eq_trans _ _ _ _ _ _ H H') K). Qed.

Lemma cv_tmeq_conv phi Gamma t u A B : cv_tyeq phi Gamma A B ->
  cv_tmeq phi Gamma t u A -> cv_tmeq phi Gamma t u B.
Proof.
  intros HAB (H & _); split; [exact (cv_eq_conv _ _ _ _ _ _ _ (CartesianInterval_Conj.Stability.cof_le_incl _ _ (fun c H => H)) HAB H) |].
  exact (proj2 (proj2 (proj2 HAB))).
Qed.

(** * Instances at a substitution of dimensions *)

(** Keep the semantic part of each motive, read a valid pair as its
    equality at every substitution of dimensions, then instantiate
    every hypothesis at [σ], and those under a binder of a dimension at
    [dup σ]. *)
Ltac cprep sigma :=
  repeat match goal with
  | H : cv_typing _ _ _ _ |- _ => destruct H as (H & _ & _ & _ & _ & _ & _)
  | H : cv_tmeq _ _ _ _ _ |- _ => destruct H as (H & _)
  | H : cv_eq _ _ _ _ _ |- _ => unfold cv_eq in H
  | H : cv_ty _ _ _ |- _ => destruct H as (H & _)
  | H : cv_tyeq _ _ _ _ |- _ => destruct H as (H & _ & _ & _); unfold csv in H
  | K : ckv _ _ _ _ |- _ => let H := fresh "H" in
      pose proof (ckv_csv _ _ _ _ K) as H; unfold csv in H; clear K
  | H : cvctx _ _ |- _ => pose proof (cvctx_csem _ _ H); clear H
  end;
  dprep sigma.

(** The semantic part of a case: instantiate, apply the rule. *)
Ltac csem rule := let zeta := fresh "zeta" in
  intros zeta; cprep zeta; eapply rule; dnorm; eauto.

Ltac ctyping := apply cv_typing_intro; [| | intros * E; discriminate E ..].

(** The composition's line, valid at every substitution of
    dimensions. *)
Lemma ckv_dc_line phi Gamma A A' : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  forall zeta, ckv (map (csubst (dup zeta)) (cshift_ctx phi)) (dctx (dup zeta) (dshift_ctx Gamma))
    (ty_dsubst (dup zeta) A) (ty_dsubst (dup zeta) A').
Proof. intros K zeta; exact (ckv_dsubst _ _ _ _ _ K). Qed.

(** * Examples *)

(** A universe is a type of the motive at the empty context, equal to
    itself as a judgment at every substitution of dimensions. *)
Example cv_ty_univ_csv l : csv [] [] (TU l) (TU l).
Proof. exact (ckv_csv _ _ _ _ (proj1 (cv_ty_univ [] [] l (fun _ => I)))). Qed.
