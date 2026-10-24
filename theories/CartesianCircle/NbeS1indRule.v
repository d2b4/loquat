(** C3's rule of the [s1ind] of a variable (NbeS1indVar.v's [s1var]),
    by induction on the circle's relation [cs1] (NbePerS1.v) between
    the computations its scrutinees are cofinal to at a stage: at
    [cs1_nf] by NbeSemS1indNf.v's [s1v_stage_nf], and at [cs1_hcom]
    from the inductive hypotheses at the tubes, the bases and the pairs
    of [s1coh], that case taken here as a premise ([s1vrel_hcom]).
    The relation at every stage, which moves along cofinality, gives
    the rule by NbeReify.v's [crefl] ([s1v_rule_sim], [s1v_rule_of]). The induction is over every context, motive and pair of
    substitutions at once, since the [s1ind]s inside [s1ind_comt] are
    instances of [s1var] in a larger context (NbeS1indVar.v), and the
    cofinality lets the scrutinees read the tubes and bases through
    the environment of [s1ind_comt].

    Source: Written here, for the rule of [s1ind] at a stuck
    composition (Typing.v's [s1ind_com], after Sterling and Angiuli,
    arXiv 2101.11479v2, Figs. 10 and 11, p. 21), after C3's
    NbeSemIf.v, whose congruence takes [crefl]'s disjunct stage by
    stage.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSemS1indNf, CartesianCircle.NbeS1Order,
    CartesianCircle.NbeKanS1Read, CartesianCircle.NbeKanValid,
    CartesianCircle.NbeKanLineEq, CartesianCircle.NbeReify,
    CartesianCircle.NbeSemEquiv, CartesianCircle.NbeSimClo,
    CartesianCircle.NbeSimS1, CartesianInterval.Instances,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianCircle Require Export NbeSemS1indNf.
From Loquat.CartesianCircle Require Import NbeS1Order NbeKanS1Read NbeKanValid NbeKanLineEq NbeReify
  NbeSemEquiv NbeSimClo NbeSimS1.

(** * The relation at one stage *)

(** [c1sim c d]: [d] is reached from [c] by steps to a computation
    similar to one cofinal to the last. The scrutinee of an [s1ind]
    read in a larger context, with its terms renamed, is similar to
    the scrutinee it renames, not cofinal to it; and a scrutinee is
    similar to a computation cofinal to the one [cs1] relates, whose
    tubes and bases are related again. *)
Inductive c1sim : comp -> comp -> Prop :=
| c1sim_step c d e : cmono e -> c1cof c e -> csim d e -> c1sim c d
| c1sim_trans c e d : c1sim c e -> c1sim e d -> c1sim c d.

Lemma c1sim_cof c c' d : c1cof c c' -> c1sim c' d -> c1sim c d.
Proof.
  intros Q S; revert c Q; induction S as [c' d e M Q' Se | c' e d _ IH1 S2 _]; intros c Q.
  - exact (c1sim_step _ _ e M (c1cof_trans _ _ _ Q Q') Se).
  - exact (c1sim_trans _ _ _ (IH1 c Q) S2).
Qed.

Lemma c1sim_refl c : cmono c -> c1sim c c.
Proof. intros M; exact (c1sim_step _ _ c M (c1cof_comp_eq _ _ (comp_eq_refl _)) (csim_refl _)). Qed.

(** A normal form, and its stability, move along [c1sim]. *)
Lemma c1sim_crnf c d t : c1sim c d -> crnf c t -> crnf d t.
Proof.
  induction 1 as [c d e M (Le & _) Se | c e d _ IH1 _ IH2]; intros N; [| exact (IH2 (IH1 N))].
  exact (proj2 (crnf_sim _ _ _ Se) (crnf_cle _ _ _ (cmono_c0mono _ M) (cle1_c0le _ _ Le) N)).
Qed.

Lemma c1sim_cs1stab c d t : c1sim c d -> cs1stab c t -> cs1stab d t.
Proof.
  induction 1 as [c d e M (Le & _) Se | c e d _ IH1 _ IH2]; intros N; [| exact (IH2 (IH1 N))].
  exact (proj2 (cs1stab_sim _ _ _ Se) (cs1stab_cle _ _ _ M Le N)).
Qed.

(** [s1vrel c c']: for any two substitutions related in the context of
    [s1var], at a motive valid at every substitution of dimensions and
    Kan, whose scrutinees at the stage [σ] are reached from [c] and
    [c'] by [c1sim], the two [s1ind]s at [σ] read one neutral or are related: the
    disjunct of NbeReify.v's [crefl] at [σ]. *)
Definition s1vrel (c c' : comp) : Prop :=
  forall phi Gamma C C' delta tau tau' rho rho' sigma,
  csv phi (TS1 :: Gamma) C C' -> ckanv phi (TS1 :: Gamma) C C' ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per (s1vctx C Gamma) delta tau rho tau' rho' ->
  c1sim c (comp_shift sigma (ceval (tau 0) rho delta)) -> c1sim c' (comp_shift sigma (ceval (tau' 0) rho' delta)) ->
  let A := ty_subst (scons (tau 0) tau) (ty_ren (up_ren (fun k => 3 + k)) C) in
  (exists e, ~ (e = ttrue \/ e = tfalse) /\ ~ s1canon e /\
     cneu A (cenv_shift sigma rho) (dcomp sigma delta) (ceval (tm_subst tau (s1var C)) rho delta) sigma e /\
     cneu A (cenv_shift sigma rho) (dcomp sigma delta) (ceval (tm_subst tau' (s1var C')) rho' delta) sigma e) \/
  cper A (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (ceval (tm_subst tau (s1var C)) rho delta))
    (comp_shift sigma (ceval (tm_subst tau' (s1var C')) rho' delta)).

(** The relation holds at any computations cofinal to two it holds
    at. *)
Lemma s1vrel_cof c c' e e' : c1cof c e -> c1cof c' e' -> s1vrel c c' -> s1vrel e e'.
Proof.
  intros Q Q' H phi Gamma C C' delta tau tau' rho rho' sigma HK KK Hs G G' E P P'.
  exact (H phi Gamma C C' delta tau tau' rho rho' sigma HK KK Hs G G' E (c1sim_cof _ _ _ Q P)
    (c1sim_cof _ _ _ Q' P')).
Qed.

(** At [cs1_nf], by NbeSemS1indNf.v's [s1v_stage_nf], the normal form
    moved to the scrutinees along their cofinality and similarity. *)
Lemma s1vrel_nf c c' t : crnf c t -> crnf c' t -> cs1stab c t -> cs1stab c' t -> s1vrel c c'.
Proof.
  intros N N' S S' phi Gamma C C' delta tau tau' rho rho' sigma HK _ Hs G G' E P P'; cbv zeta.
  apply (s1v_stage_nf phi Gamma C C' HK delta tau tau' rho rho' Hs G G' E sigma t);
    [exact (c1sim_crnf _ _ _ P N) | exact (c1sim_crnf _ _ _ P' N') | exact (c1sim_cs1stab _ _ _ P S)
    | exact (c1sim_cs1stab _ _ _ P' S')].
Qed.

(** * The induction *)

(** The case [cs1_hcom], with the inductive hypotheses: the relation at
    two stuck compositions related by [cs1], from the relation at their
    tubes, their bases, each tube at the source against its base, and
    the pairs of [s1coh]. *)
Definition s1vrel_hcom : Prop := forall c c' r r' a a', cs1 c c' -> chcom c r r' a -> chcom c' r r' a' ->
  (forall sigma x, Semantics.sat sigma a ->
     s1vrel (comp_shift (dscons x sigma) (chtube c)) (comp_shift (dscons x sigma) (chtube c'))) ->
  (forall sigma, s1vrel (comp_shift sigma (chbase c)) (comp_shift sigma (chbase c'))) ->
  (forall sigma, Semantics.sat sigma a ->
     s1vrel (comp_shift (dscons (dsubst sigma r) sigma) (chtube c)) (comp_shift sigma (chbase c))) ->
  (forall sigma, Semantics.sat sigma a' ->
     s1vrel (comp_shift (dscons (dsubst sigma r) sigma) (chtube c')) (comp_shift sigma (chbase c'))) ->
  (forall d d', s1coh c r r' a d d' -> s1vrel d d') -> (forall d d', s1coh c' r r' a' d d' -> s1vrel d d') ->
  s1vrel c c'.

(** Given the case [cs1_hcom], [cs1] gives the relation. *)
Theorem s1vrel_cs1 : s1vrel_hcom -> forall c c', cs1 c c' -> s1vrel c c'.
Proof.
  intros Hh c c' S.
  induction S as [c c' t N N' T T' | c c' r r' a a' Hc Hc' Ha St IHt Sb IHb Sl IHl Sr IHr Kc IHk Uc Kc' IHk' Uc'].
  - exact (s1vrel_nf _ _ _ N N' T T').
  - apply (Hh c c' r r' a a'); try assumption.
    exact (cs1_hcom _ _ _ _ _ _ Hc Hc' Ha St Sb Sl Sr Kc Uc Kc' Uc').
Qed.

(** * The rule *)

Section Rule.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty).
Hypotheses (HK : csv phi (TS1 :: Gamma) C C') (KK : ckanv phi (TS1 :: Gamma) C C').
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per (s1vctx C Gamma) delta tau rho tau' rho').

(** The motive at the scrutinee. *)
Local Notation A := (ty_subst (scons (tau 0) tau) (ty_ren (up_ren (fun k => 3 + k)) C)).

(** The motives at the two scrutinees are equal types. *)
Lemma s1v_teq : cteq A rho delta (ty_subst (scons (tau' 0) tau') (ty_ren (up_ren (fun k => 3 + k)) C')) rho' delta.
Proof.
  assert (E0 : csub_per (TS1 :: s1vctx C Gamma) delta (scons (tau 0) tau) rho (scons (tau' 0) tau') rho')
    by exact (conj E (proj2 E)).
  exact (proj2 (s1v_motive _ _ _ _ (csv_id _ _ _ _ HK) (csv_dshift _ _ _ _ HK)) _ _ _ _ _ Hs G G' E0).
Qed.

(** The [s1ind]s of a variable under two related substitutions are
    related if at every stage either their scrutinees are cofinal up
    to similarity to two computations at which [s1vrel] holds, or
    the two are related there: [crefl] stage by stage. *)
Theorem s1v_rule_sim :
  (forall sigma, (exists c c', s1vrel c c' /\ c1sim c (comp_shift sigma (ceval (tau 0) rho delta)) /\
     c1sim c' (comp_shift sigma (ceval (tau' 0) rho' delta))) \/
   cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma (ceval (tm_subst tau (s1var C)) rho delta))
     (comp_shift sigma (ceval (tm_subst tau' (s1var C')) rho' delta))) ->
  cper A rho delta (ceval (tm_subst tau (s1var C)) rho delta) (ceval (tm_subst tau' (s1var C')) rho' delta).
Proof.
  intros Hr; pose proof s1v_teq as Te.
  assert (TA : cteq A rho delta A rho delta) by exact (cteq_trans _ _ _ _ _ _ _ _ _ Te (cteq_sym _ _ _ _ _ _ Te)).
  apply (crefl A rho delta _ _ G TA (creg_eval _ _ _ G) (creg_eval _ _ _ G')); intros sigma.
  destruct (Hr sigma) as [(c & c' & H & P & P') | P]; [| right; exact P].
  exact (H phi Gamma C C' delta tau tau' rho rho' sigma HK KK Hs G G' E P P').
Qed.

(** Its instance at the scrutinees themselves. *)
Theorem s1v_rule_of :
  (forall sigma, s1vrel (comp_shift sigma (ceval (tau 0) rho delta)) (comp_shift sigma (ceval (tau' 0) rho' delta))) ->
  cper A rho delta (ceval (tm_subst tau (s1var C)) rho delta) (ceval (tm_subst tau' (s1var C')) rho' delta).
Proof.
  intros Hr; apply s1v_rule_sim; intros sigma; left; do 2 eexists; split; [apply Hr |].
  split; apply c1sim_refl, creg_shift, creg_eval; assumption.
Qed.

(** Given the case [cs1_hcom], the [s1ind]s of a variable under two
    related substitutions are related, from the scrutinees' [cs1] at
    each stage. *)
Theorem s1v_rule : s1vrel_hcom ->
  cper A rho delta (ceval (tm_subst tau (s1var C)) rho delta) (ceval (tm_subst tau' (s1var C')) rho' delta).
Proof.
  intros Hh; apply s1v_rule_of; intros sigma.
  destruct (proj2 E) as (_ & _ & P).
  exact (s1vrel_cs1 Hh _ _ (P sigma)).
Qed.

End Rule.
