(** A Kan predicate of the cubical rungs' completeness model, on
    computations, over the classes of NbeModel.v, whose instances are
    C4's and C5's: a line of types is Kan at a level when two
    compositions in it, along equal directions and under equivalent
    cofibrations, with lines equal at that level and related bases and
    tubes, and with the left side's tube agreeing with its base at the
    source, are related at the target; when a composition is related to
    its tube at the target where its cofibration holds; and when it is
    related to its base along a trivial direction. This file unfolds
    [com] at Π, Σ and path types into the right sides of their
    equations, from which the cases at those types start, and at a Glue
    type whose cofibration holds along the line into [com] at its [T],
    so that such a right side is Kan as its [T] is, and so is such a
    left side.

    Source: Written here, for the shared cubical library, from C4's and
    C5's NbeKan.v (CartesianUniverses, CartesianTarget), identical but
    for their imports, with the rung's definitions and lemmas read as
    the classes' fields. C4's followed C3's NbeKan.v (CartesianCircle)
    with a level on [cteq], so that [ckan_at] takes one and [ckan] asks
    it at every level, and with a right side that is a Glue type on its
    cofibration reduced to its [T] by symmetry ([cteq_glue_on_r]); C3's
    follows C2's and C1c's NbeKan.v, and through them C1c's OpenKan.v,
    whose predicate [kan_comp] it reads in the completeness model, with
    the boundary equations [E_com_tube] and [E_com_refl]. The left side
    on its cofibration, [ckan_at_glue_on_l], is from C4's and C5's
    NbeKanGlueOn.v, identical but for their imports, whose cases off
    the cofibration stay in the rungs. A composition
    at a Glue type on its cofibration composes as its [T] by the
    evaluation, after Sterling and Angiuli, Normalization for Cubical
    Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 2, p. 4.

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.LibCubical Require Import NbeModel.

Section Kan.
Context {dim cof ty tm rd : Type} {HI : NbeInterval dim cof}
  {HB : NbeBase dim cof ty tm rd}.

Local Notation stage := (nat -> dim).
Local Notation cenv := (nat -> comp dim rd).

(** * The predicate *)

(** [ckan_at l A A' ρ ρ' δ]: compositions in the lines [A] under [ρ]
    and [A'] under [ρ'], equal at the level [l], whose dimension [0] is
    the direction of composition, are related at the target, to their tube at the target
    where the cofibration holds, and to their base along a trivial
    direction. The right side may differ from the left in its
    directions and its cofibration, as the congruence [E_com] allows. *)
Definition ckan_at (l : nat) (A A' : ty) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b',
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall sigma, sat (dcomp sigma delta) a <-> sat (dcomp sigma delta) a') ->
  (forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) ->
  cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  (forall sigma, sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  cper A rho (dscons (dsubst delta r') delta)
    (ceval (com A r r' a t b) rho delta) (ceval (com A' r1 r1' a' t' b') rho' delta) /\
  (sat delta a -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval b' rho' delta)).

(** The premises of [ckan_at A A'] at one right side. *)
Definition ckan_prem (l : nat) (A A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm) : Prop :=
  dsubst delta r = dsubst delta r1 /\ dsubst delta r' = dsubst delta r1' /\
  (forall sigma, sat (dcomp sigma delta) a <-> sat (dcomp sigma delta) a') /\
  (forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) /\
  cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) /\
  (forall sigma x, sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) /\
  (forall sigma, sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

(** [ckan A]: the line [A] is Kan at every level, right side,
    environments and stage. A line whose type has a family, at Σ or Π,
    is asked [ckan_at] only where its family can be read at the filler, since
    relating [B[F/x]] under [ρ] to [B] under [F] consed to [ρ] is the
    substitution lemma of evaluation that the semantic judgments avoid
    (NbeSubst.v). *)
Definition ckan (A : ty) : Prop :=
  forall l A' rho rho' delta, cereg rho -> cereg rho' -> ckan_at l A A' rho rho' delta.

(** * Unfolding [com] at Π, Σ and path types *)

(** A term that evaluates as another with one fuel less is cofinal
    with it. *)
Lemma ccof_unfold t u rho delta : cereg rho ->
  (forall n e sigma, eval (S n) t e delta sigma = eval n u e delta sigma) ->
  ccof (ceval t rho delta) (ceval u rho delta).
Proof.
  intros G E; apply ccof_intro; intros m; [exists m | exists (S m)]; intros sigma;
    rewrite !ceval_at.
  - destruct m as [| n]; [apply rle_eval_0 |]; rewrite E; apply eval_le; [lia | apply env_le_refl].
  - rewrite E; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

Context {HPi : NbePi dim cof ty tm rd} {HSigma : NbeSigma dim cof ty tm rd}
  {HPath : NbePath dim cof ty tm rd} {HGlue : NbeGlue dim cof ty tm rd}.

Lemma ccof_com_pi A B r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TPi A B) r r' a t b) rho delta) (ceval (com_pi A B r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | intros; apply eval_com_pi]. Qed.

Lemma ccof_com_sigma A B r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TSigma A B) r r' a t b) rho delta)
    (ceval (com_sigma A B r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | intros; apply eval_com_sigma]. Qed.

Lemma ccof_com_path A a0 a1 r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TPath A a0 a1) r r' a t b) rho delta)
    (ceval (com_path A a0 a1 r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | intros; apply eval_com_path]. Qed.

(** * A Glue type on its cofibration along the line *)

(** Where the cofibration of a Glue type holds along the whole line,
    composition in it evaluates as composition in its [T]
    (Evaluation.v), and the line is [T]'s at each of its stages. *)
Lemma ccof_com_glue_on c T f B r r' a t b rho delta : cereg rho ->
  decide0 (csubst delta (call c)) = true ->
  ccof (ceval (com (TGlue c T f B) r r' a t b) rho delta) (ceval (com T r r' a t b) rho delta).
Proof.
  intros G H; apply ccof_unfold; [exact G |]; intros n e sigma.
  rewrite eval_com_glue, (decide0_dcomp _ sigma _ H); reflexivity.
Qed.

(** A right closure that is a Glue type on its cofibration is equal
    to whatever its [T] is equal to. *)
Lemma cteq_glue_on_r l A rho delta c T f B rho' delta' : cereg rho -> cereg rho' ->
  decide0 (csubst delta' c) = true ->
  cteq l A rho delta (TGlue c T f B) rho' delta' -> cteq l A rho delta T rho' delta'.
Proof.
  intros G G' Hc H; apply cteq_sym; [exact G' | exact G |].
  apply cteq_sym in H; [| exact G | exact G'].
  exact (cteq_glue_l_inv _ _ _ _ _ _ _ _ _ _ Hc H).
Qed.

(** So a right side that is such a Glue type is Kan as its [T] is. *)
Lemma ckan_at_glue_r l A c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide0 (csubst delta (call c)) = true ->
  ckan_at l A T rho rho' delta -> ckan_at l A (TGlue c T f B) rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (HA' : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  T (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; apply (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (decide0_call_at _ _ sigma x Hc) (HA sigma x)). }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht Htb) as (P & Q).
  split; [| exact Q].
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (ccof_sym _ _ (ccof_com_glue_on _ _ _ _ _ _ _ _ _ _ _ G' Hc)) P).
Qed.

(** A left side whose cofibration holds along the line is Kan as its
    [T]: its line, base and tube relate as [T]'s, and its composition
    evaluates as [T]'s. *)
Lemma ckan_at_glue_on_l l A' c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide0 (csubst delta (call c)) = true ->
  ckan_at l T A' rho rho' delta -> ckan_at l (TGlue c T f B) A' rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (Hx : forall sigma x, decide0 (csubst (dscons x (dcomp sigma delta)) c) = true)
    by (intros sigma x; exact (decide0_call_at _ _ sigma x Hc)).
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  assert (HA' : forall sigma x, cteq l T (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; exact (cteq_glue_l_inv _ _ _ _ _ _ _ _ _ _ (Hx sigma x) (HA sigma x)). }
  rewrite (cper_glue_on _ _ _ _ _ _ _ _ G (decide0_call_point _ _ _ Hc)) in Hb.
  assert (Ht' : forall sigma x, sat (dcomp sigma delta) a ->
     cper T (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).
  { intros sigma x Hs; specialize (Ht sigma x Hs).
    rewrite (cper_glue_on _ _ _ _ _ _ _ _ (Gs sigma) (Hx sigma x)) in Ht; exact Ht. }
  assert (Htb' : forall sigma, sat (dcomp sigma delta) a ->
     cper T (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).
  { intros sigma Hs; specialize (Htb sigma Hs).
    rewrite (cper_glue_on _ _ _ _ _ _ _ _ (Gs sigma) (Hx sigma _)) in Htb; exact Htb. }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht' Htb') as (P & Q & R).
  pose proof (ccof_sym _ _ (ccof_com_glue_on c T f B r r' a t b rho delta G Hc)) as Hcof.
  pose proof (creg_eval (com (TGlue c T f B) r r' a t b) rho delta G) as Rc.
  rewrite !(cper_glue_on _ _ _ _ _ _ _ _ G (decide0_call_point _ _ _ Hc)).
  split; [| split].
  - exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof P).
  - intros Hs; exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof (Q Hs)).
  - intros E; exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof (R E)).
Qed.

End Kan.
