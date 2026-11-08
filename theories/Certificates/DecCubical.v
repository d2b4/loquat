(** Certificates of the Dec cells of map section 7: for C1a and
    C1a-Conj a [Decider] of entailment, and for C1b, C1b-SNe and C1c a bundle of one
    [Decider] for each judgment (LibCert's [PropDeciders.v]), built
    from their decision procedures. The contexts of C1b and C1c pair
    cofibrations with types. C1b and C1b-SNe decide their whole syntax;
    C1c decides well-formedness and typing on its bidirectional
    fragment, the contexts and types that [bidir_ctx] and [bidir_ty]
    accept and the terms that [bidir] accepts in checking mode, and
    conversion on its whole syntax.

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/backlog.md); each certificate restates its system's
    [Decision.v], [CheckerDecision.v] and [FaceDecision.v].

    System: Certificates. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCert Require Import PropDeciders.
From Loquat.CartesianInterval Require Decision.
From Loquat.CartesianInterval_Conj Require Decision.
From Loquat.CartesianPaths Require CheckerDecision FaceDecision.
From Loquat.CartesianPaths_SNe Require CheckerDecision Decision.
From Loquat.CartesianPiSigma Require CheckerDecision FaceDecision.

(** * C1a *)

Definition c1a_dec :
  Decider (fun _ => True)
    (fun '(phi, a) => Loquat.CartesianInterval.Entailment.entails phi a) :=
  {| decide '(phi, a) := Loquat.CartesianInterval.Decision.decide phi a;
     decide_correct '(phi, a) _ :=
       conj (Loquat.CartesianInterval.Decision.decide_sound phi a)
         (Loquat.CartesianInterval.Decision.decide_complete phi a) |}.

(** * C1a-Conj *)

Definition c1a_conj_dec :
  Decider (fun _ => True)
    (fun '(phi, a) => Loquat.CartesianInterval_Conj.Entailment.entails phi a) :=
  {| decide '(phi, a) := Loquat.CartesianInterval_Conj.Decision.decide phi a;
     decide_correct '(phi, a) _ :=
       conj (Loquat.CartesianInterval_Conj.Decision.decide_sound phi a)
         (Loquat.CartesianInterval_Conj.Decision.decide_complete phi a) |}.

(** * C1b *)

Definition c1b_deciders :
  PropDeciders (fun _ => True) (fun _ => True) (fun _ => True)
    (fun '(phi, G) => Loquat.CartesianPaths.Typing.wf_ctx phi G)
    (fun '(phi, G) A => Loquat.CartesianPaths.Typing.wf_ty phi G A)
    (fun '(phi, G) t A => Loquat.CartesianPaths.Typing.has_ty phi G t A)
    (fun '(phi, G) A B => Loquat.CartesianPaths.Typing.ty_eq phi G A B)
    (fun '(phi, G) A t u => Loquat.CartesianPaths.Typing.tm_eq phi G t u A).
Proof.
  split.
  - refine {| decide '(phi, G) := Loquat.CartesianPaths.CheckerDecision.check_ctx phi G |}.
    intros [phi G] _; exact (Loquat.CartesianPaths.CheckerDecision.check_ctx_spec phi G).
  - refine {| decide '((phi, G), A) := Loquat.CartesianPaths.Checker.check_ty phi G A |}.
    intros [[phi G] A] (_ & _ & HG).
    exact (Loquat.CartesianPaths.CheckerDecision.check_ty_spec phi G A HG).
  - refine {| decide '((phi, G), t, A) := Loquat.CartesianPaths.Checker.check phi G t A |}.
    intros [[[phi G] t] A] (_ & _ & _ & _ & HA).
    exact (Loquat.CartesianPaths.CheckerDecision.check_spec phi G t A HA).
  - refine {| decide i := match i with
      | {| cty_ctx := (phi, G); cty_l := A; cty_r := B; cty_wf_l := HA; cty_wf_r := HB |} =>
          sumbool_bool (Loquat.CartesianPaths.FaceDecision.ty_eq_hyp_dec phi G A B HA HB)
      end |}.
    intros [[phi G] A B HA HB] _; apply sumbool_bool_correct.
  - refine {| decide i := match i with
      | {| cwt_ctx := (phi, G); cwt_ty := A; cwt_l := t; cwt_r := u;
           cwt_wf := HA; cwt_ty_l := Ht; cwt_ty_r := Hu |} =>
          sumbool_bool (Loquat.CartesianPaths.FaceDecision.tm_eq_hyp_dec phi G t u A HA Ht Hu)
      end |}.
    intros [[phi G] A t u HA Ht Hu] _; apply sumbool_bool_correct.
Defined. (* transparent, so that its [decide] fields unfold *)

(** * C1b-SNe *)

Definition c1b_sne_deciders :
  PropDeciders (fun _ => True) (fun _ => True) (fun _ => True)
    Loquat.CartesianPaths_SNe.Typing.wf_ctx Loquat.CartesianPaths_SNe.Typing.wf_ty
    Loquat.CartesianPaths_SNe.Typing.has_ty Loquat.CartesianPaths_SNe.Typing.ty_eq
    (fun G A t u => Loquat.CartesianPaths_SNe.Typing.tm_eq G t u A).
Proof.
  split.
  - refine {| decide G := Loquat.CartesianPaths_SNe.CheckerDecision.check_ctx G |}.
    intros G _; exact (Loquat.CartesianPaths_SNe.CheckerDecision.check_ctx_spec G).
  - refine {| decide '(G, A) := Loquat.CartesianPaths_SNe.Checker.check_ty G A |}.
    intros [G A] (_ & _ & HG).
    exact (Loquat.CartesianPaths_SNe.CheckerDecision.check_ty_spec G A HG).
  - refine {| decide '(G, t, A) := Loquat.CartesianPaths_SNe.Checker.check G t A |}.
    intros [[G t] A] (_ & _ & _ & _ & HA).
    exact (Loquat.CartesianPaths_SNe.CheckerDecision.check_spec G t A HA).
  - refine {| decide i := sumbool_bool (Loquat.CartesianPaths_SNe.Decision.ty_eq_dec
                (cty_ctx i) (cty_l i) (cty_r i) (cty_wf_l i) (cty_wf_r i)) |}.
    intros i _; apply sumbool_bool_correct.
  - refine {| decide i := sumbool_bool (Loquat.CartesianPaths_SNe.Decision.tm_eq_dec
                (cwt_ctx i) (cwt_l i) (cwt_r i) (cwt_ty i) (cwt_ty_l i) (cwt_ty_r i)) |}.
    intros i _; apply sumbool_bool_correct.
Defined. (* transparent, so that its [decide] fields unfold *)

(** * C1c *)

Definition c1c_deciders :
  PropDeciders
    (fun '(_, G) => Loquat.CartesianPiSigma.CheckerDecision.bidir_ctx G = true)
    (fun A => Loquat.CartesianPiSigma.Checker.bidir_ty A = true)
    (fun t => Loquat.CartesianPiSigma.Checker.bidir t true = true)
    (fun '(phi, G) => Loquat.CartesianPiSigma.Typing.wf_ctx phi G)
    (fun '(phi, G) A => Loquat.CartesianPiSigma.Typing.wf_ty phi G A)
    (fun '(phi, G) t A => Loquat.CartesianPiSigma.Typing.has_ty phi G t A)
    (fun '(phi, G) A B => Loquat.CartesianPiSigma.Typing.ty_eq phi G A B)
    (fun '(phi, G) A t u => Loquat.CartesianPiSigma.Typing.tm_eq phi G t u A).
Proof.
  split.
  - refine {| decide '(phi, G) :=
      when_true (Loquat.CartesianPiSigma.CheckerDecision.bidir_ctx G) (fun HG =>
        sumbool_bool (Loquat.CartesianPiSigma.CheckerDecision.wf_ctx_dec phi G HG)) |}.
    intros [phi G] HG; apply (when_true_correct _ _ (fun _ => sumbool_bool_correct _) HG).
  - refine {| decide '((phi, G), A) :=
      when_true (Loquat.CartesianPiSigma.CheckerDecision.bidir_ctx G) (fun HG =>
      when_true (Loquat.CartesianPiSigma.Checker.bidir_ty A) (fun HA =>
        sumbool_bool (Loquat.CartesianPiSigma.CheckerDecision.wf_ty_dec phi G A HG HA))) |}.
    intros [[phi G] A] (HG & HA & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => sumbool_bool_correct _) HA) HG).
  - refine {| decide '((phi, G), t, A) :=
      when_true (Loquat.CartesianPiSigma.CheckerDecision.bidir_ctx G) (fun HG =>
      when_true (Loquat.CartesianPiSigma.Checker.bidir_ty A) (fun HA =>
      when_true (Loquat.CartesianPiSigma.Checker.bidir t true) (fun Ht =>
        sumbool_bool (Loquat.CartesianPiSigma.CheckerDecision.has_ty_dec phi G t A HG HA Ht)))) |}.
    intros [[[phi G] t] A] (HG & HA & Ht & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => sumbool_bool_correct _) Ht) HA) HG).
  - refine {| decide i := match i with
      | {| cty_ctx := (phi, G); cty_l := A; cty_r := B; cty_wf_l := HA; cty_wf_r := HB |} =>
          sumbool_bool (Loquat.CartesianPiSigma.FaceDecision.ty_eq_hyp_dec phi G A B HA HB)
      end |}.
    intros [[phi G] A B HA HB] _; apply sumbool_bool_correct.
  - refine {| decide i := match i with
      | {| cwt_ctx := (phi, G); cwt_ty := A; cwt_l := t; cwt_r := u;
           cwt_wf := HA; cwt_ty_l := Ht; cwt_ty_r := Hu |} =>
          sumbool_bool (Loquat.CartesianPiSigma.FaceDecision.tm_eq_hyp_dec phi G t u A HA Ht Hu)
      end |}.
    intros [[phi G] A t u HA Ht Hu] _; apply sumbool_bool_correct.
Defined. (* transparent, so that its [decide] fields unfold *)
