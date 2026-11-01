(** Certificate of C3's Dec cell, which is partial: a bundle of one
    [Decider] for each judgment on given domains (LibCert's
    [PropDecidersOn]), built from C3's decision procedures. Its contexts
    pair cofibrations with types. Well-formedness and typing are
    decided on C3's fragment, which depends on the hypotheses (the
    contexts and types that [bidir_ctx] and [bidir_ty] accept and the
    terms that [bidir] accepts in checking mode), for plain contexts,
    types and terms (Plain.v, tested by PlainDec.v); conversion is
    decided for plain inputs. Part (d8d) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following [DecGlue.v]'s certificate of C2,
    unchanged but for its names; it restates C3's [Decision.v] and
    [CheckerDecision.v].

    System: Certificates. Layer: algorithms.
    Dependencies: LibCert.PropDeciders, CartesianCircle.Plain,
    CartesianCircle.PlainDec, CartesianCircle.CheckerDecision,
    CartesianCircle.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import Bool.
From Loquat.LibCert Require Import PropDeciders.
From Loquat.CartesianCircle Require Plain PlainDec CheckerDecision Decision.

(** * The fragment *)

(** C3's fragment of contexts, of types and of terms in checking mode,
    which depends on the hypotheses, tested with plainness. *)
Definition c3_frag_ctx phi G : bool :=
  Loquat.CartesianCircle.CheckerDecision.bidir_ctx phi G
  && Loquat.CartesianCircle.PlainDec.plain_ctxb G.

Definition c3_frag_ty phi A : bool :=
  Loquat.CartesianCircle.Checker.bidir_ty phi A && Loquat.CartesianCircle.PlainDec.plain_tyb A.

Definition c3_frag_tm phi t : bool :=
  Loquat.CartesianCircle.Checker.bidir phi t true && Loquat.CartesianCircle.PlainDec.plain_tmb t.

Lemma c3_frag_ctx_spec phi G : c3_frag_ctx phi G = true <->
  Loquat.CartesianCircle.CheckerDecision.bidir_ctx phi G = true
  /\ Loquat.CartesianCircle.Plain.plain_ctx G.
Proof.
  unfold c3_frag_ctx; rewrite andb_true_iff, Loquat.CartesianCircle.PlainDec.plain_ctxb_spec.
  reflexivity.
Qed.

Lemma c3_frag_ty_spec phi A : c3_frag_ty phi A = true <->
  Loquat.CartesianCircle.Checker.bidir_ty phi A = true /\ Loquat.CartesianCircle.Plain.plain_ty A.
Proof.
  unfold c3_frag_ty; rewrite andb_true_iff, Loquat.CartesianCircle.PlainDec.plain_tyb_spec.
  reflexivity.
Qed.

Lemma c3_frag_tm_spec phi t : c3_frag_tm phi t = true <->
  Loquat.CartesianCircle.Checker.bidir phi t true = true /\ Loquat.CartesianCircle.Plain.plain_tm t.
Proof.
  unfold c3_frag_tm; rewrite andb_true_iff, Loquat.CartesianCircle.PlainDec.plain_tmb_spec.
  reflexivity.
Qed.

(** * The certificate *)

(** Well-formedness and typing on the fragment, conversion on plain
    inputs. *)
Definition c3_deciders :
  PropDecidersOn
    (fun '(phi, G) => Loquat.CartesianCircle.CheckerDecision.bidir_ctx phi G = true
       /\ Loquat.CartesianCircle.Plain.plain_ctx G)
    (fun '(phi, _) A => Loquat.CartesianCircle.Checker.bidir_ty phi A = true
       /\ Loquat.CartesianCircle.Plain.plain_ty A)
    (fun '(phi, _) t => Loquat.CartesianCircle.Checker.bidir phi t true = true
       /\ Loquat.CartesianCircle.Plain.plain_tm t)
    (fun '(phi, G) => Loquat.CartesianCircle.Typing.wf_ctx phi G)
    (fun '(phi, G) A => Loquat.CartesianCircle.Typing.wf_ty phi G A)
    (fun '(phi, G) t A => Loquat.CartesianCircle.Typing.has_ty phi G t A)
    (fun '(_, G) A B => Loquat.CartesianCircle.Plain.plain_ctx G
       /\ Loquat.CartesianCircle.Plain.plain_ty A /\ Loquat.CartesianCircle.Plain.plain_ty B)
    (fun '(_, G) A t u => Loquat.CartesianCircle.Plain.plain_ctx G
       /\ Loquat.CartesianCircle.Plain.plain_ty A /\ Loquat.CartesianCircle.Plain.plain_tm t
       /\ Loquat.CartesianCircle.Plain.plain_tm u)
    (fun '(phi, G) A B => Loquat.CartesianCircle.Typing.ty_eq phi G A B)
    (fun '(phi, G) A t u => Loquat.CartesianCircle.Typing.tm_eq phi G t u A).
Proof.
  split.
  - refine {| decide '(phi, G) :=
      when_true (c3_frag_ctx phi G) (fun HG =>
        sumbool_bool (Loquat.CartesianCircle.CheckerDecision.wf_ctx_dec phi G
          (proj1 (proj1 (c3_frag_ctx_spec phi G) HG))
          (proj2 (proj1 (c3_frag_ctx_spec phi G) HG)))) |}.
    intros [phi G] HG.
    apply (when_true_correct _ _ (fun _ => sumbool_bool_correct _)), c3_frag_ctx_spec, HG.
  - refine {| decide '((phi, G), A) :=
      when_true (c3_frag_ctx phi G) (fun HG =>
      when_true (c3_frag_ty phi A) (fun HA =>
        sumbool_bool (Loquat.CartesianCircle.CheckerDecision.wf_ty_dec phi G A
          (proj1 (proj1 (c3_frag_ctx_spec phi G) HG))
          (proj2 (proj1 (c3_frag_ctx_spec phi G) HG))
          (proj1 (proj1 (c3_frag_ty_spec phi A) HA))
          (proj2 (proj1 (c3_frag_ty_spec phi A) HA))))) |}.
    intros [[phi G] A] (HG & HA & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => sumbool_bool_correct _) (proj2 (c3_frag_ty_spec _ _) HA))).
    exact (proj2 (c3_frag_ctx_spec _ _) HG).
  - refine {| decide '((phi, G), t, A) :=
      when_true (c3_frag_ctx phi G) (fun HG =>
      when_true (c3_frag_ty phi A) (fun HA =>
      when_true (c3_frag_tm phi t) (fun Ht =>
        sumbool_bool (Loquat.CartesianCircle.CheckerDecision.has_ty_dec phi G t A
          (proj1 (proj1 (c3_frag_ctx_spec phi G) HG))
          (proj2 (proj1 (c3_frag_ctx_spec phi G) HG))
          (proj1 (proj1 (c3_frag_ty_spec phi A) HA))
          (proj2 (proj1 (c3_frag_ty_spec phi A) HA))
          (proj1 (proj1 (c3_frag_tm_spec phi t) Ht))
          (proj2 (proj1 (c3_frag_tm_spec phi t) Ht)))))) |}.
    intros [[[phi G] t] A] (HG & HA & Ht & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => sumbool_bool_correct _)
        (proj2 (c3_frag_tm_spec _ _) Ht)) (proj2 (c3_frag_ty_spec _ _) HA))).
    exact (proj2 (c3_frag_ctx_spec _ _) HG).
  - refine {| decide i := match i with
      | {| cty_ctx := (phi, G); cty_l := A; cty_r := B; cty_wf_l := HA; cty_wf_r := HB |} =>
          when_true (Loquat.CartesianCircle.PlainDec.plain_ctxb G) (fun PG =>
          when_true (Loquat.CartesianCircle.PlainDec.plain_tyb A) (fun PA =>
          when_true (Loquat.CartesianCircle.PlainDec.plain_tyb B) (fun PB =>
            sumbool_bool (Loquat.CartesianCircle.Decision.ty_eq_dec_cof phi G A B
              (proj1 (Loquat.CartesianCircle.PlainDec.plain_ctxb_spec G) PG)
              (proj1 (Loquat.CartesianCircle.PlainDec.plain_tyb_spec A) PA)
              (proj1 (Loquat.CartesianCircle.PlainDec.plain_tyb_spec B) PB) HA HB))))
      end |}.
    intros [[phi G] A B HA HB] (PG & PA & PB).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => sumbool_bool_correct _)
        (proj2 (Loquat.CartesianCircle.PlainDec.plain_tyb_spec _) PB))
        (proj2 (Loquat.CartesianCircle.PlainDec.plain_tyb_spec _) PA))).
    exact (proj2 (Loquat.CartesianCircle.PlainDec.plain_ctxb_spec _) PG).
  - refine {| decide i := match i with
      | {| cwt_ctx := (phi, G); cwt_ty := A; cwt_l := t; cwt_r := u;
           cwt_wf := HA; cwt_ty_l := Ht; cwt_ty_r := Hu |} =>
          when_true (Loquat.CartesianCircle.PlainDec.plain_ctxb G) (fun PG =>
          when_true (Loquat.CartesianCircle.PlainDec.plain_tyb A) (fun PA =>
          when_true (Loquat.CartesianCircle.PlainDec.plain_tmb t) (fun Pt =>
          when_true (Loquat.CartesianCircle.PlainDec.plain_tmb u) (fun Pu =>
            sumbool_bool (Loquat.CartesianCircle.Decision.tm_eq_dec_cof phi G t u A
              (proj1 (Loquat.CartesianCircle.PlainDec.plain_ctxb_spec G) PG)
              (proj1 (Loquat.CartesianCircle.PlainDec.plain_tyb_spec A) PA)
              (proj1 (Loquat.CartesianCircle.PlainDec.plain_tmb_spec t) Pt)
              (proj1 (Loquat.CartesianCircle.PlainDec.plain_tmb_spec u) Pu) HA Ht Hu)))))
      end |}.
    intros [[phi G] A t u HA Ht Hu] (PG & PA & Pt & Pu).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => when_true_correct _ _
        (fun _ => sumbool_bool_correct _)
          (proj2 (Loquat.CartesianCircle.PlainDec.plain_tmb_spec _) Pu))
          (proj2 (Loquat.CartesianCircle.PlainDec.plain_tmb_spec _) Pt))
          (proj2 (Loquat.CartesianCircle.PlainDec.plain_tyb_spec _) PA))).
    exact (proj2 (Loquat.CartesianCircle.PlainDec.plain_ctxb_spec _) PG).
Defined. (* transparent, so that its [decide] fields unfold *)
