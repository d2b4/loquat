(** The leaves of the Kan predicate's induction (GluingKanMotive.v): the motive at [bool], the
    circle, a universe and a decoding of a neutral code. A line at its head equal to [bool], the
    circle or a universe is that type ([cteq_head_closed]), Kan by GluingKan.v's [gkan_bool] and
    [gkan_s1] and GluingKanUniv.v's [gkan_univ], the last given the predicate at the level below.
    A decoding line equal to a closure reads a code or a neutral code at the identity stage; a
    neutral one is Kan by GluingKanEl.v's [gkan_el_ne], and a code one by GluingKanMotiveEl.v's
    [gkan_mot_head_unfold] given the code's naturality, which stays a hypothesis
    ([gkan_mot_code_nat]). A decoding of a neutral code is equal to no line at its head and to no
    decoding line reading a code (NbeReflectNe.v's [teq_ne_inv]), so its motive needs no
    hypothesis ([gkan_mot_ne]). Part (n4e7e5c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) goes by the size of the line and has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export GluingKanMotiveEl.
From Loquat.CartesianUniverses Require Import GluingKanUniv GluingKanEl NbeReflectNe NbeElPoints NbeKanGlueAny NbeRegularRead.

(** * Lines at their head *)

(** A type at its head is at its head in the environment's sense. *)
Lemma chead_lhead A rho delta : chead A delta -> lhead A rho delta.
Proof. destruct A; cbn [chead lhead]; tauto. Qed.

(** A line at its head equal to [bool], the circle or a universe is that type. *)
Lemma cteq_head_closed l A rho delta X E D : chead A delta -> cteq l A rho delta X E D ->
  X = TBool \/ X = TS1 \/ (exists j, X = TU j) -> A = X.
Proof.
  intros Hh (R & H) HX; unfold teq in H.
  destruct HX as [-> | [-> | (j & ->)]]; inversion H; subst; cbn [chead] in Hh;
    solve [reflexivity | contradiction | congruence].
Qed.

(** * Decoding lines *)

(** The predicate at every line at its head equal to the closure, and the naturality of every
    code that a decoding line equal to it reads at the identity stage, give the motive. *)
Theorem gkan_mot_code_nat l j X E D : cereg E ->
  (forall A rho delta, cereg rho -> chead A (dup delta) ->
     cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta) ->
  (forall u rho delta A1 delta1, cereg rho -> cteq l (TEl u) (cenv_shift dshift rho) (dup delta) X E D ->
     ccode (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) dvar A1 delta1 ->
     unat (teq j) (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta)))) ->
  gkan_mot l X E D.
Proof.
  intros GE H HN; apply (gkan_mot_head_unfold l j X E D GE H); intros u rho delta G C.
  destruct (el_line_id l X E D u rho delta GE G C) as (R & C1).
  destruct (teq_el_code_ne _ _ _ _ _ _ _ _ _ C1) as [(A1 & d1 & Hc) | (e & He)].
  - right; exists A1, d1; split; [exact Hc | exact (HN u rho delta A1 d1 G C Hc)].
  - left; exact (gkan_el_ne l u rho delta e G He).
Qed.

(** * The leaves *)

Section Leaves.

Variables (l j : nat) (E : cenv) (D : stage).
Hypothesis (GE : cereg E).

(** The naturality of the codes the decoding lines equal to the closure [X] read. *)
Let code_nat (X : ty) : Prop :=
  forall u rho delta A1 delta1, cereg rho -> cteq l (TEl u) (cenv_shift dshift rho) (dup delta) X E D ->
  ccode (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) dvar A1 delta1 ->
  unat (teq j) (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))).

Theorem gkan_mot_bool : code_nat TBool -> gkan_mot l TBool E D.
Proof.
  apply (gkan_mot_code_nat l j _ E D GE); intros A rho delta G Hh C.
  rewrite (cteq_head_closed _ _ _ _ _ _ _ Hh C (or_introl eq_refl)); exact (gkan_bool l rho delta G).
Qed.

Theorem gkan_mot_s1 : code_nat TS1 -> gkan_mot l TS1 E D.
Proof.
  apply (gkan_mot_code_nat l j _ E D GE); intros A rho delta G Hh C.
  rewrite (cteq_head_closed _ _ _ _ _ _ _ Hh C (or_intror (or_introl eq_refl))); exact (gkan_s1 l rho delta G).
Qed.

(** At a universe, given the predicate at the level below. *)
Theorem gkan_mot_univ k : (forall X rho delta, cereg rho -> gkan k X rho delta) ->
  code_nat (TU k) -> gkan_mot l (TU k) E D.
Proof.
  intros K; apply (gkan_mot_code_nat l j _ E D GE); intros A rho delta G Hh C.
  rewrite (cteq_head_closed _ _ _ _ _ _ _ Hh C (or_intror (or_intror (ex_intro _ k eq_refl)))).
  exact (gkan_univ l k rho delta G K).
Qed.

(** At a decoding of a neutral code, with no hypothesis. *)
Theorem gkan_mot_ne t e : ccne (ceval t E D) dvar e -> gkan_mot l (TEl t) E D.
Proof.
  intros He.
  (* No line at its head is equal to the decoding. *)
  assert (Nh : forall A rho delta, cereg rho -> chead A delta ->
             cteq l A rho delta (TEl t) E D -> False).
  { intros A rho delta G Hh C.
    destruct (cteq_sym _ _ _ _ _ _ _ G GE C) as (R & H).
    destruct (teq_ne_inv _ _ _ _ _ _ _ _ _ _ (cereg_mono _ GE) H He (chead_lhead _ _ _ Hh))
      as ((t2 & e2 & -> & _) & _).
    exact Hh. }
  apply (gkan_mot_code_nat l j _ E D GE).
  - intros A rho delta G Hh C; exfalso.
    exact (Nh A _ _ (cereg_shift _ _ G) Hh C).
  - intros u rho delta A1 delta1 G C Hc; exfalso.
    pose proof (el_line_id l _ E D u rho delta GE G C) as C1.
    assert (G1 : cereg (cenv_shift dshift (cenv_shift dvar rho))) by reg.
    pose proof (cteq_el_code_l _ _ _ _ _ _ _ _ _ G1 Hc C1) as C2.
    destruct C1 as (R & H1).
    refine (Nh A1 _ _ (cereg_code _ _ (creg_eval _ _ _ G1)) _ C2).
    exact (teq_el_cheads _ _ _ _ _ _ _ _ _ _ H1 Hc _ _ _ Hc).
Qed.

End Leaves.
