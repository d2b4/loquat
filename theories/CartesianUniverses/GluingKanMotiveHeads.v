(** The unfoldings of the Kan predicate's induction (GluingKanMotive.v) at Glue types on their
    cofibrations and at decodings of codes. At the closure, a derivation at a Glue type on its
    cofibration is one at its [T] ([gkan_mot_glue_on]), and one at a decoding of a code is one
    at the code's decoding, to which a line equal to the decoding is equal ([cteq_el_code_l],
    [gkan_mot_el_code]). At the line, a Glue line on its cofibration along the whole line is
    Kan where its [T] is (GluingKanGlueOn.v's [gkan_glue_on]), and its [T] is equal to the
    closure, so the motive holds given the predicate at the lines that are not Glue types on
    their cofibrations ([gkan_mot_glue_unfold]), by induction on the line. Part (n4e7e5a) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) goes by the size of the line.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingKanMotiveGlue.
From Loquat.CartesianUniverses Require Import GluingKanGlueOn NbeRegularRead.
Import List.ListNotations.

(** * At the closure *)

(** A decoding of a code equal to a closure has the code's decoding equal to it. *)
Lemma cteq_el_code_l l t E D A1 delta1 Y rho delta : cereg E ->
  ccode (ceval t E D) dvar A1 delta1 ->
  cteq l (TEl t) E D Y rho delta -> cteq l A1 (ccode_env (ceval t E D) dvar) delta1 Y rho delta.
Proof.
  intros GE K (R & H); unfold teq in H.
  inversion H; subst.
  - exfalso; exact (H0 _ _ K).
  - exists R; exact (H2 _ _ K).
  - exfalso; exact (H0 _ _ K).
  - destruct H1 as (e & _ & He & _); exfalso.
    exact (ccne_ccode _ _ _ _ _ (proj1 (creg_eval _ _ _ GE)) He K).
Qed.

(** The motive at a code's decoding is the motive at the decoding of the code. *)
Lemma gkan_mot_el_code l t E D A1 delta1 : cereg E -> ccode (ceval t E D) dvar A1 delta1 ->
  gkan_mot l A1 (ccode_env (ceval t E D) dvar) delta1 -> gkan_mot l (TEl t) E D.
Proof.
  intros GE K M A rho delta G C.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  assert (GK : cereg (ccode_env (ceval t E D) dvar)) by exact (cereg_code _ _ (creg_eval _ _ _ GE)).
  apply M; [exact G |].
  exact (cteq_sym _ _ _ _ _ _ _ GK G1 (cteq_el_code_l _ _ _ _ _ _ _ _ _ GE K (cteq_sym _ _ _ _ _ _ _ G1 GE C))).
Qed.

(** The motive at a Glue type's [T], on its cofibration, is the motive at the Glue type. *)
Lemma gkan_mot_glue_on l a T f B E D : cereg E -> decide [] (csubst D a) = true ->
  gkan_mot l T E D -> gkan_mot l (TGlue a T f B) E D.
Proof.
  intros GE Ha M A rho delta G C.
  apply M; [exact G |].
  exact (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) GE Ha C).
Qed.

(** * At the line *)

(** A Glue type on its cofibration at the stage. *)
Definition glue_on (A : ty) (delta : stage) : Prop :=
  match A with TGlue a _ _ _ => decide [] (csubst delta a) = true | _ => False end.

(** The predicate at every line equal to the closure that is not a Glue type on its
    cofibration along the line gives the motive. *)
Theorem gkan_mot_glue_unfold l X E D : cereg E ->
  (forall A rho delta, cereg rho -> ~ glue_on A (dup delta) ->
     cteq l A (cenv_shift dshift rho) (dup delta) X E D -> gkan l A rho delta) ->
  gkan_mot l X E D.
Proof.
  intros GE H A; induction A; intros rho delta G C; try (apply H; [exact G | cbn; tauto | exact C]).
  destruct (decide [] (csubst (dup delta) c)) eqn:Hc.
  - apply (gkan_glue_on l c A1 t A2 rho delta G (eq_trans (decide_call_generic c delta) Hc)).
    exact (IHA1 rho delta G (cteq_glue_on_l _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) GE Hc C)).
  - apply H; [exact G | unfold glue_on; rewrite Hc; discriminate | exact C].
Qed.
