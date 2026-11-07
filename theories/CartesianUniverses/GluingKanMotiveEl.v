(** The case of the Kan predicate's induction (GluingKanMotive.v) at decoding lines of codes. A
    decoding line equal to a closure, reading at the identity stage a code natural in [unat]'s
    sense, is Kan by GluingKanCode.v's [gkan_el_code] given the predicate at the abstraction of
    the code's decoding, which is equal to the closure (NbeElAbs.v's [teq_el_abs]) and has the
    decoding's head, neither a decoding nor a Glue type on its cofibration, since every code
    the line reads is at its head (NbeKanGlueAny.v's [teq_el_cheads]); so the predicate at the
    lines at their head gives it ([gkan_el_line]). With GluingKanMotiveHeads.v's unfolding at
    Glue lines on their cofibrations, the predicate at the lines at their head and at the
    decoding lines that read no natural code gives the motive ([gkan_mot_head_unfold]): the
    unfoldings of a line end after one step. Part (n4e7e5b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeElPrem.v, whose [el_abs_line_at] moves the line to
    the abstraction in the completeness model. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingKanMotiveHeads.
From Loquat.CartesianUniverses Require Import GluingKanCode NbeElAbs NbeKanGlueAny NbeComEl.
Import List.ListNotations.

(** * Heads *)

(** An abstraction has its type's head. *)
Lemma chead_abs ctx j A d : chead (ty_abs ctx j A) d <-> chead A d.
Proof. destruct A; cbn [ty_abs chead]; tauto. Qed.

(** A type under a substitution of dimensions has its head at the composed stage. *)
Lemma chead_dsubst tau A d : chead (ty_dsubst tau A) d <-> chead A (dcomp d tau).
Proof. destruct A; cbn [ty_dsubst chead]; try tauto; rewrite (decide_sim _ _ _ _ (seq_refl _)); tauto. Qed.

(** * A decoding line of a code *)

Section ElLine.

Variables (l j : nat) (X : ty) (E : cenv) (D : stage) (u : tm) (rho : cenv) (delta : stage)
  (A1 : ty) (delta1 : stage).
Hypotheses (GE : cereg E) (G : cereg rho)
  (C : cteq l (TEl u) (cenv_shift dshift rho) (dup delta) X E D).

(** The line's environment and stage at which [gkan_el_code] reads its code. *)
Let E1 := cenv_shift dshift (cenv_shift dvar rho).
Let D1 := dup (dcomp dvar delta).

(** The line at that environment and stage. *)
Lemma el_line_id : cteq l (TEl u) E1 D1 X E D.
Proof.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  assert (G2 : cereg E1) by (unfold E1; reg).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 GE G2 GE _ _ (ceenv_refl _) (seq_refl _) C).
  - exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G (dcomp_id_r _)))).
  - intros n; symmetry; apply dup_ext, dcomp_id_l.
Qed.

(** The line at the generic point of the composition's line. *)
Lemma el_line_pt :
  cteq l (TEl u) (cenv_shift (dscons (dvar 0) dshift) E1) (dcomp (dscons (dvar 0) dshift) D1) X E D.
Proof.
  assert (G2 : cereg E1) by (unfold E1; reg).
  assert (G3 : cereg (cenv_shift (dscons (dvar 0) dshift) E1)) by reg.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G2 GE G3 GE _ _ (ceenv_refl _) (seq_refl _) el_line_id).
  - exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ G2 dup_id) (ceenv_shift_dvar _ G2))).
  - exact (seq_sym _ _ (seq_dup_id_comp _)).
Qed.

(** A decoding line equal to the closure, reading at the identity stage a natural code, is Kan
    given the predicate at every line at its head equal to the closure: the abstraction of the
    code's decoding is equal to the closure ([teq_el_abs]) and at its head, since the code is
    ([teq_el_cheads]). *)
Theorem gkan_el_line :
  (forall A rho delta, cereg rho -> chead A (dup delta) ->
     cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta) ->
  ccode (ceval u E1 D1) dvar A1 delta1 -> unat (teq j) (ceval u E1 D1) -> gkan l (TEl u) rho delta.
Proof.
  intros H Hc Hn.
  apply (gkan_el_code l j u rho delta A1 delta1 G Hc Hn); intros T B.
  assert (G2 : cereg E1) by (unfold E1; reg).
  assert (Rb : creg (ceval B (cenv_shift dvar rho) (dcomp dvar delta))) by (apply creg_eval; reg).
  assert (RT : creg (cvtube (ceval T E1 D1))) by (apply creg_cvtube, creg_eval, G2).
  assert (Gk : cereg (ccode_env (ceval u E1 D1) dvar)) by reg.
  destruct el_line_id as (R0 & D0); destruct el_line_pt as (R & Dt).
  destruct (teq_el_abs u E1 D1 A1 delta1 _ _ G2 Rb RT Hc l _ _ _ _ dshift (dvar 0) _ _ _ _ GE D0 Dt) as (R' & DX).
  apply H.
  - exact (cereg_abs_env _ _ _ _ Rb RT Gk).
  - apply chead_abs, chead_dsubst.
    apply (chead_seq A1 delta1); [| exact (teq_el_cheads _ _ _ _ _ _ _ _ _ _ D0 Hc _ _ _ Hc)].
    exact (seq_sym _ _ (seq_dup_id_comp _)).
  - exists R'; exact DX.
Qed.

End ElLine.

(** * The motive *)

(** The predicate at every line at its head equal to the closure, and at every decoding line equal
    to it that does not read a natural code at the identity stage, gives the motive. *)
Corollary gkan_mot_head_unfold l j X E D : cereg E ->
  (forall A rho delta, cereg rho -> chead A (dup delta) ->
     cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta) ->
  (forall u rho delta, cereg rho -> cteq l (TEl u) (cenv_shift dshift rho) (dup delta) X E D ->
     gkan l (TEl u) rho delta \/
     exists A1 delta1,
       ccode (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) dvar A1 delta1 /\
       unat (teq j) (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta)))) ->
  gkan_mot l X E D.
Proof.
  intros GE H HE; apply gkan_mot_glue_unfold; [exact GE |]; intros A rho delta G NG C.
  destruct A; try (apply H; [exact G | cbn [chead]; tauto | exact C]).
  - apply H; [exact G | | exact C]; cbn [chead]; cbn [glue_on] in NG.
    destruct (decide [] (csubst (dup delta) c)); [contradiction | reflexivity].
  - destruct (HE t rho delta G C) as [K | (A1 & delta1 & Hc & Hn)]; [exact K |].
    exact (gkan_el_line l j X E D t rho delta A1 delta1 GE G C H Hc Hn).
Qed.
