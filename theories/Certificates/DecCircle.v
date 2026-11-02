(** Certificate of C3's Dec cell: a bundle of one [Decider] for each
    judgment on given domains (LibCert's [PropDecidersOn]), built from
    C3's decision procedures. Its contexts pair cofibrations with
    types. Well-formedness and typing are decided on C3's fragment,
    which depends on the hypotheses (the contexts and types that
    [bidir_ctx] and [bidir_ty] accept and the terms that [bidir]
    accepts in checking mode); conversion is decided for all inputs.
    Part (d8d) of C3's Dec (docs/plans/c3-dec.md); its domains were
    plain until parts (l6a) and (l6b) of docs/plans/c3-plainness.md.

    Source: Written here, following [DecGlue.v]'s certificate of C2,
    unchanged but for its names; it restates C3's [Decision.v] and
    [CheckerDecision.v].

    System: Certificates. Layer: algorithms.
    Dependencies: LibCert.PropDeciders, CartesianCircle.CheckerDecision,
    CartesianCircle.Decision.

    License: MIT. *)

From Loquat.LibCert Require Import PropDeciders.
From Loquat.CartesianCircle Require CheckerDecision Decision.

(** * The certificate *)

(** Well-formedness and typing on the fragment, which depends on the
    hypotheses, conversion on all inputs. *)
Definition c3_deciders :
  PropDecidersOn
    (fun '(phi, G) => Loquat.CartesianCircle.CheckerDecision.bidir_ctx phi G = true)
    (fun '(phi, _) A => Loquat.CartesianCircle.Checker.bidir_ty phi A = true)
    (fun '(phi, _) t => Loquat.CartesianCircle.Checker.bidir phi t true = true)
    (fun '(phi, G) => Loquat.CartesianCircle.Typing.wf_ctx phi G)
    (fun '(phi, G) A => Loquat.CartesianCircle.Typing.wf_ty phi G A)
    (fun '(phi, G) t A => Loquat.CartesianCircle.Typing.has_ty phi G t A)
    (fun _ _ _ => True)
    (fun _ _ _ _ => True)
    (fun '(phi, G) A B => Loquat.CartesianCircle.Typing.ty_eq phi G A B)
    (fun '(phi, G) A t u => Loquat.CartesianCircle.Typing.tm_eq phi G t u A).
Proof.
  split.
  - refine {| decide '(phi, G) :=
      when_true (Loquat.CartesianCircle.CheckerDecision.bidir_ctx phi G) (fun HG =>
        sumbool_bool (Loquat.CartesianCircle.CheckerDecision.wf_ctx_dec phi G HG)) |}.
    intros [phi G] HG; apply (when_true_correct _ _ (fun _ => sumbool_bool_correct _) HG).
  - refine {| decide '((phi, G), A) :=
      when_true (Loquat.CartesianCircle.CheckerDecision.bidir_ctx phi G) (fun HG =>
      when_true (Loquat.CartesianCircle.Checker.bidir_ty phi A) (fun HA =>
        sumbool_bool (Loquat.CartesianCircle.CheckerDecision.wf_ty_dec phi G A HG HA))) |}.
    intros [[phi G] A] (HG & HA & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => sumbool_bool_correct _) HA) HG).
  - refine {| decide '((phi, G), t, A) :=
      when_true (Loquat.CartesianCircle.CheckerDecision.bidir_ctx phi G) (fun HG =>
      when_true (Loquat.CartesianCircle.Checker.bidir_ty phi A) (fun HA =>
      when_true (Loquat.CartesianCircle.Checker.bidir phi t true) (fun Ht =>
        sumbool_bool (Loquat.CartesianCircle.CheckerDecision.has_ty_dec phi G t A HG HA Ht)))) |}.
    intros [[[phi G] t] A] (HG & HA & Ht & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => sumbool_bool_correct _) Ht) HA) HG).
  - refine {| decide i := match i with
      | {| cty_ctx := (phi, G); cty_l := A; cty_r := B; cty_wf_l := HA; cty_wf_r := HB |} =>
          sumbool_bool (Loquat.CartesianCircle.Decision.ty_eq_dec_cof phi G A B HA HB)
      end |}.
    intros [[phi G] A B HA HB] _; apply sumbool_bool_correct.
  - refine {| decide i := match i with
      | {| cwt_ctx := (phi, G); cwt_ty := A; cwt_l := t; cwt_r := u;
           cwt_wf := HA; cwt_ty_l := Ht; cwt_ty_r := Hu |} =>
          sumbool_bool (Loquat.CartesianCircle.Decision.tm_eq_dec_cof phi G t u A HA Ht Hu)
      end |}.
    intros [[phi G] A t u HA Ht Hu] _; apply sumbool_bool_correct.
Defined. (* transparent, so that its [decide] fields unfold *)
