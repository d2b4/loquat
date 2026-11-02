(** Certificate of C4-SNe's Dec cell: a bundle of one [Decider] for
    each judgment (LibCert's [PropDeciders.v]), built from C4-SNe's
    decision procedures. C4-SNe decides its whole syntax: the checker
    rejects every term and type outside its fragment.

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/decisions.md), after [DecCubical.v]'s certificate of
    C1b-SNe; it restates C4-SNe's [Decision.v] and
    [CheckerDecision.v].

    System: Certificates. Layer: algorithms.
    Dependencies: LibCert.PropDeciders,
    CartesianUniverses_SNe.CheckerDecision.

    License: MIT. *)

From Loquat.LibCert Require Import PropDeciders.
From Loquat.CartesianUniverses_SNe Require CheckerDecision.

(** * The certificate *)

Definition c4_sne_deciders :
  PropDeciders (fun _ => True) (fun _ => True) (fun _ => True)
    Loquat.CartesianUniverses_SNe.Typing.wf_ctx Loquat.CartesianUniverses_SNe.Typing.wf_ty
    Loquat.CartesianUniverses_SNe.Typing.has_ty Loquat.CartesianUniverses_SNe.Typing.ty_eq
    (fun G A t u => Loquat.CartesianUniverses_SNe.Typing.tm_eq G t u A).
Proof.
  split.
  - refine {| decide G := Loquat.CartesianUniverses_SNe.CheckerDecision.check_ctx G |}.
    intros G _; exact (Loquat.CartesianUniverses_SNe.CheckerDecision.check_ctx_spec G).
  - refine {| decide '(G, A) := Loquat.CartesianUniverses_SNe.Checker.check_ty G A |}.
    intros [G A] (_ & _ & HG).
    exact (Loquat.CartesianUniverses_SNe.CheckerDecision.check_ty_spec G A HG).
  - refine {| decide '(G, t, A) := Loquat.CartesianUniverses_SNe.Checker.check G t A |}.
    intros [[G t] A] (_ & _ & _ & _ & HA).
    exact (Loquat.CartesianUniverses_SNe.CheckerDecision.check_spec G t A HA).
  - refine {| decide i := sumbool_bool (Loquat.CartesianUniverses_SNe.Decision.ty_eq_dec
                (cty_ctx i) (cty_l i) (cty_r i) (cty_wf_l i) (cty_wf_r i)) |}.
    intros i _; apply sumbool_bool_correct.
  - refine {| decide i := sumbool_bool (Loquat.CartesianUniverses_SNe.Decision.tm_eq_dec
                (cwt_ctx i) (cwt_l i) (cwt_r i) (cwt_ty i) (cwt_ty_l i) (cwt_ty_r i)) |}.
    intros i _; apply sumbool_bool_correct.
Defined. (* transparent, so that its [decide] fields unfold *)
