(** What moves along C3's [c1sim] (NbeS1indRule.v), the chains of
    steps to a computation similar to one cofinal to the last: shifts,
    tubes and bases ([c1sim_shift], [c1sim_tube_base]); the circle's
    relation [cs1] and its clauses [chcom] and [s1stuck]
    ([c1sim_cs1], [c1sim_chcom], [c1sim_s1stuck]); and [s1vrel]
    itself ([s1vrel_sim]), with it at the pairs of [s1coh]
    ([s1coh_vrel_sim]) and at the tube at the source against the base
    ([s1src_vrel_sim]). The scrutinees of the [s1ind]s in the case
    [cs1_hcom] of NbeS1indRule.v's induction are reached by [c1sim]
    from the computations [cs1] relates, so the inductive hypotheses
    at those computations' tubes, bases and pairs of [s1coh] move to
    the scrutinees' own.

    Source: Written here, from C3's NbeS1Order.v, whose laws move the
    clauses of [cs1] along [cle1], and NbeSimS1.v, which moves them
    along [csim].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indRule, CartesianCircle.NbeS1Order,
    CartesianCircle.NbeKanS1Read, CartesianCircle.NbeSimS1, CartesianCircle.NbeSimClo,
    CartesianCircle.NbeS1Laws.

    License: MIT. *)

From Loquat.CartesianCircle Require Export NbeS1indRule.
From Loquat.CartesianCircle Require Import NbeS1Order NbeKanS1Read NbeSimS1 NbeSimClo NbeS1Laws.

(** * Shifts, tubes and bases *)

Lemma c1sim_shift s c d : c1sim c d -> c1sim (comp_shift s c) (comp_shift s d).
Proof.
  induction 1 as [c d e M (L & U) Se | c e d _ IH1 _ IH2]; [| exact (c1sim_trans _ _ _ IH1 IH2)].
  apply (c1sim_step _ _ (comp_shift s e)); [apply cmono_shift, M | split; apply cle1_shift; assumption
    | apply csim_shift, Se].
Qed.

Lemma c1sim_tube_base c d : c1sim c d -> c1sim (chtube c) (chtube d) /\ c1sim (chbase c) (chbase d).
Proof.
  induction 1 as [c d e M (L & U) Se | c e d _ (IHt1 & IHb1) _ (IHt2 & IHb2)];
    [| split; eapply c1sim_trans; eassumption].
  destruct (cle1_tube_base _ _ L) as (Lt & Lb); destruct (cle1_tube_base _ _ U) as (Ut & Ub).
  destruct (cmono_tube_base _ M) as (Mt & Mb); destruct (csim_tube_base _ _ Se) as (St & Sb).
  split; [exact (c1sim_step _ _ _ Mt (conj Lt Ut) St) | exact (c1sim_step _ _ _ Mb (conj Lb Ub) Sb)].
Qed.

(** * The circle's relation and its clauses *)

Lemma c1sim_cs1_l c d x : cmono x -> c1sim c d -> cs1 c x -> cs1 d x.
Proof.
  intros Mx; induction 1 as [c d e M Q Se | c e d _ IH1 _ IH2]; intros S; [| exact (IH2 (IH1 S))].
  refine (cs1_sim_l _ _ (cs1_move _ _ _ _ M Mx Q (c1cof_comp_eq _ _ (comp_eq_refl _)) S) _ _ Se (csim_refl _)).
Qed.

Lemma c1sim_cs1 c c' d d' : cmono c' -> cmono d -> c1sim c d -> c1sim c' d' -> cs1 c c' -> cs1 d d'.
Proof.
  intros M' Md P P' S; apply cs1_sym, (c1sim_cs1_l c' d' d Md P'), cs1_sym, (c1sim_cs1_l c d c' M' P S).
Qed.

Lemma c1sim_chcom c d r r' a : c1sim c d -> chcom c r r' a -> chcom d r r' a.
Proof.
  induction 1 as [c d e M (L & _) Se | c e d _ IH1 _ IH2]; intros H; [| exact (IH2 (IH1 H))].
  exact (proj2 (chcom_sim _ _ _ _ _ Se) (chcom_cle _ _ _ _ _ (cmono_c0mono _ M) (cle1_c0le _ _ L) H)).
Qed.

Lemma c1sim_s1stuck c d r r' a : c1sim c d -> s1stuck c r r' a -> s1stuck d r r' a.
Proof.
  induction 1 as [c d e M (L & _) Se | c e d _ IH1 _ IH2]; intros H; [| exact (IH2 (IH1 H))].
  exact (proj2 (s1stuck_sim _ _ _ _ _ Se) (s1stuck_cle _ _ _ _ _ M L H)).
Qed.

(** * The relation of the [s1ind]s *)

(** [s1vrel] holds at any computations reached by [c1sim] from two it
    holds at. *)
Lemma s1vrel_sim c c' d d' : c1sim c d -> c1sim c' d' -> s1vrel c c' -> s1vrel d d'.
Proof.
  intros P P' H phi Gamma C C' delta tau tau' rho rho' sigma HK KK Hs G G' E Q Q'.
  exact (H phi Gamma C C' delta tau tau' rho rho' sigma HK KK Hs G G' E (c1sim_trans _ _ _ P Q)
    (c1sim_trans _ _ _ P' Q')).
Qed.

(** [s1vrel] at the pairs of [s1coh] moves along [c1sim]. *)
Lemma s1coh_vrel_sim c x r r' a : c1sim c x -> (forall e e', s1coh c r r' a e e' -> s1vrel e e') ->
  forall e e', s1coh x r r' a e e' -> s1vrel e e'.
Proof.
  intros P K e e' Q; destruct (c1sim_tube_base _ _ P) as (Pt & Pb).
  destruct Q as [s Q | s Q Ha | s s' z Q Ha Ha' | s s' Q Ha].
  - exact (s1vrel_sim _ _ _ _ (c1sim_shift s _ _ P) (c1sim_shift s _ _ Pb) (K _ _ (s1coh_diag c r r' a s Q))).
  - exact (s1vrel_sim _ _ _ _ (c1sim_shift s _ _ P) (c1sim_shift _ _ _ Pt) (K _ _ (s1coh_tube c r r' a s Q Ha))).
  - exact (s1vrel_sim _ _ _ _ (c1sim_shift _ _ _ (proj1 (c1sim_tube_base _ _ (c1sim_shift s _ _ P))))
      (c1sim_shift _ _ _ Pt) (K _ _ (s1coh_htube c r r' a s s' z Q Ha Ha'))).
  - exact (s1vrel_sim _ _ _ _ (c1sim_shift s' _ _ (proj2 (c1sim_tube_base _ _ (c1sim_shift s _ _ P))))
      (c1sim_shift _ _ _ Pb) (K _ _ (s1coh_hbase c r r' a s s' Q Ha))).
Qed.

(** [s1vrel] at the tube at the source against the base moves along
    [c1sim]. *)
Lemma s1src_vrel_sim c x r a : c1sim c x ->
  (forall s, Semantics.sat s a ->
     s1vrel (comp_shift (dscons (dsubst s r) s) (chtube c)) (comp_shift s (chbase c))) ->
  forall s, Semantics.sat s a ->
    s1vrel (comp_shift (dscons (dsubst s r) s) (chtube x)) (comp_shift s (chbase x)).
Proof.
  intros P K s Ha; destruct (c1sim_tube_base _ _ P) as (Pt & Pb).
  exact (s1vrel_sim _ _ _ _ (c1sim_shift _ _ _ Pt) (c1sim_shift _ _ _ Pb) (K s Ha)).
Qed.
