(** Laws of C4's completeness model for the Kan predicate at Σ
    (NbeKanSigma.v; C4's Norm, part (n3d8g3a), docs/plans/c4-norm.md):
    the relation at a Σ type from its two components and the clauses of
    each side, on its neutral readings and on its second projections at
    related first projections; the parts of equal Σ types, also under
    renamings and stages; the readings of [com] at a Σ type, which are
    never neutral; moving a relation between a stage and its identity
    shift; and the filler at the target of its line.

    Source: Written here, following C3's NbeKanSigmaLaws.v
    (CartesianCircle), unchanged but for its imports and C4's relation
    at Σ, read through NbeSemSigmaRel.v's [cper_sigma_iff]. Departures:
    C4's relation at Σ has a clause on the second projections at
    related first projections under every renaming and stage, which C3's
    has not ([csig_snd]), and its neutral clause relates reflections
    ([csig_ne]), where C3's equates closures; [cper_sigma_intro] asks
    the Σ type equal to itself; [cteq_sigma_parts] and [cteq_sigma_fam]
    read NbeSigmaRel.v's inversions at [cteq], since C4's [cteq] is a
    derivation where C3's is a proposition by recursion on the type.
    C3's file follows C2's and C1c's NbeKanSigmaLaws.v, written for
    C1c's NbeKanSigma.v, which follows C1c's OpenKanSigma.v
    ([kan_comp_sigma]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeSemSigma, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSigmaRel,
    CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanFill NbeSemSigma.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeSemDsubst NbeSigmaRel SubstLaws.

(** * The relation at Σ from its parts *)

Lemma cper_sigma_fst A B rho0 delta0 c c' d d' : cereg rho0 -> creg d -> creg d' ->
  ccof (cfst c) d -> ccof (cfst c') d' -> cper (TSigma A B) rho0 delta0 c c' ->
  cper A rho0 delta0 d d'.
Proof.
  intros G0 Rd Rd' H H' P; pose proof P as (l & R & D & _).
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G0 D) in P; destruct P as (_ & _ & P & _).
  exact (cper_r_ccof _ _ _ _ _ _ G0 Rd' H' (cper_l_ccof _ _ _ _ _ _ G0 Rd H P)).
Qed.

Lemma cper_sigma_snd A B rho0 delta0 c c' d d' e : cereg rho0 -> creg d -> creg d' -> creg e ->
  ccof (cfst c) e -> ccof (csnd c) d -> ccof (csnd c') d' -> cper (TSigma A B) rho0 delta0 c c' ->
  cper B (ccons e rho0) delta0 d d'.
Proof.
  intros G0 Rd Rd' Re He H H' P; pose proof P as (l & R & D & _).
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G0 D) in P; destruct P as (Rc & Rc' & _ & P & _).
  pose proof (cereg_ccons _ _ (creg_fst _ Rc) G0) as G1.
  pose proof (cereg_ccons _ _ Re G0) as G2.
  refine (cper_cenv_cof _ _ _ _ _ _ G1 G2
    (cenv_cof_ccons _ _ _ _ (creg_fst _ Rc) Re G0 G0 He (cenv_cof_refl _)) _).
  exact (cper_r_ccof _ _ _ _ _ _ G1 Rd' H' (cper_l_ccof _ _ _ _ _ _ G1 Rd H P)).
Qed.

(** The clause of [cper] at Σ on the neutral readings of one side. *)
Definition csig_ne (A B : ty) (rho0 : cenv) (delta0 : stage) (d : comp) : Prop :=
  forall xi sigma m A1 B1 rho1 delta1 e, d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
  forall a a', cper A (cenv_ren xi (cenv_shift sigma rho0)) (dcomp sigma delta0) a a' ->
  forall e', nterm e' ->
  cper B (ccons a (cenv_ren xi (cenv_shift sigma rho0))) (dcomp sigma delta0)
    (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho0))) (dcomp sigma delta0) e')
    (creflect B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 e').

(** The clause of [cper] at Σ on the second projection of one side at
    a first projection related to its own, under every renaming and
    stage; C3's relation at Σ has none. *)
Definition csig_snd (A B : ty) (rho0 : cenv) (delta0 : stage) (d : comp) : Prop :=
  forall xi sigma a,
  cper A (cenv_ren xi (cenv_shift sigma rho0)) (dcomp sigma delta0) a (cfst (cren xi (comp_shift sigma d))) ->
  cper B (ccons a (cenv_ren xi (cenv_shift sigma rho0))) (dcomp sigma delta0)
    (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d))).

Lemma csig_ne_r A B rho0 delta0 c c' : cereg rho0 -> cper (TSigma A B) rho0 delta0 c c' ->
  csig_ne A B rho0 delta0 c'.
Proof.
  intros G0 P; pose proof P as (l & R & D & _).
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G0 D) in P; destruct P as (_ & _ & _ & _ & N & _).
  intros xi sigma m A1 B1 rho1 delta1 e Hd; exact (N c' xi sigma m A1 B1 rho1 delta1 e (or_intror eq_refl) Hd).
Qed.

Lemma csig_snd_r A B rho0 delta0 c c' : cereg rho0 -> cper (TSigma A B) rho0 delta0 c c' ->
  csig_snd A B rho0 delta0 c'.
Proof.
  intros G0 P; pose proof P as (l & R & D & _).
  apply (cper_sigma_iff _ _ _ _ _ _ _ _ G0 D) in P; destruct P as (_ & _ & _ & _ & _ & S).
  intros xi sigma a; exact (S c' xi sigma a (or_intror eq_refl)).
Qed.

(** Equal Σ types have equal domains, and families equal at related
    computations. *)
Lemma cteq_sigma_parts l A B rho0 delta0 A1 B1 rho1 delta1 : cereg rho0 -> cereg rho1 ->
  cteq l (TSigma A B) rho0 delta0 (TSigma A1 B1) rho1 delta1 ->
  cteq l A rho0 delta0 A1 rho1 delta1 /\
  (forall a a', cper A rho0 delta0 a a' -> cteq l B (ccons a rho0) delta0 B1 (ccons a' rho1) delta1).
Proof.
  intros G0 G1 (R & D).
  destruct (teq_sigma_rel _ _ _ _ _ _ _ _ _ _ _ D) as (RA0 & RB0 & DA & DB & _).
  split; [exists RA0; exact DA |].
  intros a a' P; exists (RB0 a a'); apply DB.
  exact (proj1 (cper_iff _ _ _ _ _ _ _ _ a a' G0 G1 DA) P).
Qed.

(** A Σ type equal to itself has its domain equal to itself, and its
    family's instances at related computations equal, under every
    renaming and stage. *)
Lemma cteq_sigma_fam l A B rho0 delta0 xi sigma a a' : cereg rho0 ->
  cteq l (TSigma A B) rho0 delta0 (TSigma A B) rho0 delta0 ->
  let E := cenv_ren xi (cenv_shift sigma rho0) in
  cteq l A E (dcomp sigma delta0) A E (dcomp sigma delta0) /\
  (cper A E (dcomp sigma delta0) a a' ->
   cteq l B (ccons a E) (dcomp sigma delta0) B (ccons a' E) (dcomp sigma delta0)).
Proof.
  intros G0 (R & D) E.
  destruct (teq_sigma_fam _ _ _ _ _ _ _ _ _ _ _ D) as (RA & RB & DA & DB).
  assert (GE : cereg E) by (apply cereg_ren, cereg_shift, G0).
  split; [exists (RA xi sigma); exact (DA xi sigma) |].
  intros P; exists (RB xi sigma a a'); apply DB.
  exact (proj1 (cper_iff _ _ _ _ _ _ _ _ a a' GE GE (DA xi sigma)) P).
Qed.

Lemma csig_ne_com A B A0 B0 r r' a t b rho delta rho0 delta0 :
  csig_ne A0 B0 rho0 delta0 (ceval (com (TSigma A B) r r' a t b) rho delta).
Proof. intros xi sigma [| [| m]] A1 B1 rho1 delta1 e Hd; discriminate. Qed.

(** Computations related at a Σ type that is equal to itself, from
    their components and the clauses of each side. *)
Lemma cper_sigma_intro l A B rho0 delta0 c c' : cereg rho0 ->
  cteq l (TSigma A B) rho0 delta0 (TSigma A B) rho0 delta0 -> creg c -> creg c' ->
  csig_ne A B rho0 delta0 c -> csig_ne A B rho0 delta0 c' ->
  csig_snd A B rho0 delta0 c -> csig_snd A B rho0 delta0 c' ->
  cper A rho0 delta0 (cfst c) (cfst c') -> cper B (ccons (cfst c) rho0) delta0 (csnd c) (csnd c') ->
  cper (TSigma A B) rho0 delta0 c c'.
Proof.
  intros G0 (R & D) Rc Rc' N N' S S' P1 P2; apply (proj2 (cper_sigma_iff _ _ _ _ _ _ _ _ G0 D)).
  split; [exact Rc | split; [exact Rc' | split; [exact P1 | split; [exact P2 | split]]]].
  - intros d xi sigma m A1 B1 rho1 delta1 e [-> | ->]; [apply N | apply N'].
  - intros d xi sigma a [-> | ->]; [apply S | apply S'].
Qed.

(** * Moving between a stage and its identity shift *)

Lemma cper_at_id X rho0 x delta0 c c' : cereg rho0 ->
  cper X rho0 (dscons x delta0) c c' <->
  cper X (cenv_shift dvar rho0) (dscons x (dcomp dvar delta0)) c c'.
Proof.
  intros G0; assert (Q : seq (dscons x delta0) (dscons x (dcomp dvar delta0)))
    by (apply seq_sym, dscons_seq, dcomp_id_l).
  assert (G1 : cereg (cenv_shift dvar rho0)) by cregs.
  split; [apply (cper_eenv _ _ _ _ _ _ _ G0 G1 (ceenv_sym _ _ (ceenv_shift_id _ G0)) Q)
         | apply (cper_eenv _ _ _ _ _ _ _ G1 G0 (ceenv_shift_id _ G0) (seq_sym _ _ Q))].
Qed.

Lemma cper_at_id_cons X rho0 e x delta0 c c' : cereg rho0 -> creg e ->
  cper X (ccons e rho0) (dscons x delta0) c c' <->
  cper X (ccons e (cenv_shift dvar rho0)) (dscons x (dcomp dvar delta0)) c c'.
Proof.
  intros G0 Re; assert (Q : seq (dscons x delta0) (dscons x (dcomp dvar delta0)))
    by (apply seq_sym, dscons_seq, dcomp_id_l).
  assert (E : ceenv (ccons e rho0) (ccons e (cenv_shift dvar rho0)))
    by (apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_sym, ceenv_shift_id, G0]).
  assert (G1 : cereg (ccons e rho0)) by (apply cereg_ccons; [exact Re | exact G0]).
  assert (G2 : cereg (ccons e (cenv_shift dvar rho0))) by (apply cereg_ccons; [exact Re | cregs]).
  split; [apply (cper_eenv _ _ _ _ _ _ _ G1 G2 E Q)
         | apply (cper_eenv _ _ _ _ _ _ _ G2 G1 (ceenv_sym _ _ E) (seq_sym _ _ Q))].
Qed.

(** The filler at the target is the composition. *)
Lemma tm_dsubst1_fill r' A r a u v :
  tm_dsubst (dscons r' dvar) (fill A r a u v) = com A r r' a u v.
Proof.
  unfold fill; cbn [tm_dsubst]; f_equal.
  - rewrite ty_dsubst_comp; etransitivity; [| apply ty_dsubst_id];
      apply ty_dsubst_ext; intros [| n]; reflexivity.
  - destruct r; reflexivity.
  - unfold cshift; rewrite csubst_comp; etransitivity; [| apply csubst_id];
      apply csubst_ext; intros n; reflexivity.
  - rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id];
      apply tm_dsubst_ext; intros [| n]; reflexivity.
  - unfold tm_dshift; rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id];
      apply tm_dsubst_ext; intros n; reflexivity.
Qed.
