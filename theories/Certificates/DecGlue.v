(** Certificate of C2's Dec cell, which is partial: a bundle of one
    [Decider] for each judgment on given domains (LibCert's
    [PropDecidersOn]), built from C2's decision procedures. Its contexts
    pair cofibrations with types. Well-formedness and typing are
    decided on C2's fragment, which depends on the hypotheses (the
    contexts and types that [bidir_ctx] and [bidir_ty] accept and the
    terms that [bidir] accepts in checking mode), for plain contexts,
    types and terms (Plain.v, tested by PlainDec.v); conversion is
    decided for plain inputs. Part (d8d) of C2's Dec
    (docs/plans/c2-dec.md).

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/backlog.md), after [DecCubical.v]'s certificate of
    C1c; it restates C2's [Decision.v] and [CheckerDecision.v].

    System: Certificates. Layer: algorithms.
    Dependencies: LibCert.PropDeciders, CartesianGlue.Plain,
    CartesianGlue.PlainDec, CartesianGlue.CheckerDecision,
    CartesianGlue.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import Bool.
From Loquat.LibCert Require Import PropDeciders.
From Loquat.CartesianGlue Require Plain PlainDec CheckerDecision Decision.

(** * The fragment *)

(** C2's fragment of contexts, of types and of terms in checking mode,
    which depends on the hypotheses, tested with plainness. *)
Definition c2_frag_ctx phi G : bool :=
  Loquat.CartesianGlue.CheckerDecision.bidir_ctx phi G
  && Loquat.CartesianGlue.PlainDec.plain_ctxb G.

Definition c2_frag_ty phi A : bool :=
  Loquat.CartesianGlue.Checker.bidir_ty phi A && Loquat.CartesianGlue.PlainDec.plain_tyb A.

Definition c2_frag_tm phi t : bool :=
  Loquat.CartesianGlue.Checker.bidir phi t true && Loquat.CartesianGlue.PlainDec.plain_tmb t.

Lemma c2_frag_ctx_spec phi G : c2_frag_ctx phi G = true <->
  Loquat.CartesianGlue.CheckerDecision.bidir_ctx phi G = true
  /\ Loquat.CartesianGlue.Plain.plain_ctx G.
Proof.
  unfold c2_frag_ctx; rewrite andb_true_iff, Loquat.CartesianGlue.PlainDec.plain_ctxb_spec.
  reflexivity.
Qed.

Lemma c2_frag_ty_spec phi A : c2_frag_ty phi A = true <->
  Loquat.CartesianGlue.Checker.bidir_ty phi A = true /\ Loquat.CartesianGlue.Plain.plain_ty A.
Proof.
  unfold c2_frag_ty; rewrite andb_true_iff, Loquat.CartesianGlue.PlainDec.plain_tyb_spec.
  reflexivity.
Qed.

Lemma c2_frag_tm_spec phi t : c2_frag_tm phi t = true <->
  Loquat.CartesianGlue.Checker.bidir phi t true = true /\ Loquat.CartesianGlue.Plain.plain_tm t.
Proof.
  unfold c2_frag_tm; rewrite andb_true_iff, Loquat.CartesianGlue.PlainDec.plain_tmb_spec.
  reflexivity.
Qed.

(** * The certificate *)

(** Well-formedness and typing on the fragment, conversion on plain
    inputs. *)
Definition c2_deciders :
  PropDecidersOn
    (fun '(phi, G) => Loquat.CartesianGlue.CheckerDecision.bidir_ctx phi G = true
       /\ Loquat.CartesianGlue.Plain.plain_ctx G)
    (fun '(phi, _) A => Loquat.CartesianGlue.Checker.bidir_ty phi A = true
       /\ Loquat.CartesianGlue.Plain.plain_ty A)
    (fun '(phi, _) t => Loquat.CartesianGlue.Checker.bidir phi t true = true
       /\ Loquat.CartesianGlue.Plain.plain_tm t)
    (fun '(phi, G) => Loquat.CartesianGlue.Typing.wf_ctx phi G)
    (fun '(phi, G) A => Loquat.CartesianGlue.Typing.wf_ty phi G A)
    (fun '(phi, G) t A => Loquat.CartesianGlue.Typing.has_ty phi G t A)
    (fun '(_, G) A B => Loquat.CartesianGlue.Plain.plain_ctx G
       /\ Loquat.CartesianGlue.Plain.plain_ty A /\ Loquat.CartesianGlue.Plain.plain_ty B)
    (fun '(_, G) A t u => Loquat.CartesianGlue.Plain.plain_ctx G
       /\ Loquat.CartesianGlue.Plain.plain_ty A /\ Loquat.CartesianGlue.Plain.plain_tm t
       /\ Loquat.CartesianGlue.Plain.plain_tm u)
    (fun '(phi, G) A B => Loquat.CartesianGlue.Typing.ty_eq phi G A B)
    (fun '(phi, G) A t u => Loquat.CartesianGlue.Typing.tm_eq phi G t u A).
Proof.
  split.
  - refine {| decide '(phi, G) :=
      when_true (c2_frag_ctx phi G) (fun HG =>
        sumbool_bool (Loquat.CartesianGlue.CheckerDecision.wf_ctx_dec phi G
          (proj1 (proj1 (c2_frag_ctx_spec phi G) HG))
          (proj2 (proj1 (c2_frag_ctx_spec phi G) HG)))) |}.
    intros [phi G] HG.
    apply (when_true_correct _ _ (fun _ => sumbool_bool_correct _)), c2_frag_ctx_spec, HG.
  - refine {| decide '((phi, G), A) :=
      when_true (c2_frag_ctx phi G) (fun HG =>
      when_true (c2_frag_ty phi A) (fun HA =>
        sumbool_bool (Loquat.CartesianGlue.CheckerDecision.wf_ty_dec phi G A
          (proj1 (proj1 (c2_frag_ctx_spec phi G) HG))
          (proj2 (proj1 (c2_frag_ctx_spec phi G) HG))
          (proj1 (proj1 (c2_frag_ty_spec phi A) HA))
          (proj2 (proj1 (c2_frag_ty_spec phi A) HA))))) |}.
    intros [[phi G] A] (HG & HA & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => sumbool_bool_correct _) (proj2 (c2_frag_ty_spec _ _) HA))).
    exact (proj2 (c2_frag_ctx_spec _ _) HG).
  - refine {| decide '((phi, G), t, A) :=
      when_true (c2_frag_ctx phi G) (fun HG =>
      when_true (c2_frag_ty phi A) (fun HA =>
      when_true (c2_frag_tm phi t) (fun Ht =>
        sumbool_bool (Loquat.CartesianGlue.CheckerDecision.has_ty_dec phi G t A
          (proj1 (proj1 (c2_frag_ctx_spec phi G) HG))
          (proj2 (proj1 (c2_frag_ctx_spec phi G) HG))
          (proj1 (proj1 (c2_frag_ty_spec phi A) HA))
          (proj2 (proj1 (c2_frag_ty_spec phi A) HA))
          (proj1 (proj1 (c2_frag_tm_spec phi t) Ht))
          (proj2 (proj1 (c2_frag_tm_spec phi t) Ht)))))) |}.
    intros [[[phi G] t] A] (HG & HA & Ht & _).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => sumbool_bool_correct _)
        (proj2 (c2_frag_tm_spec _ _) Ht)) (proj2 (c2_frag_ty_spec _ _) HA))).
    exact (proj2 (c2_frag_ctx_spec _ _) HG).
  - refine {| decide i := match i with
      | {| cty_ctx := (phi, G); cty_l := A; cty_r := B; cty_wf_l := HA; cty_wf_r := HB |} =>
          when_true (Loquat.CartesianGlue.PlainDec.plain_ctxb G) (fun PG =>
          when_true (Loquat.CartesianGlue.PlainDec.plain_tyb A) (fun PA =>
          when_true (Loquat.CartesianGlue.PlainDec.plain_tyb B) (fun PB =>
            sumbool_bool (Loquat.CartesianGlue.Decision.ty_eq_dec_cof phi G A B
              (proj1 (Loquat.CartesianGlue.PlainDec.plain_ctxb_spec G) PG)
              (proj1 (Loquat.CartesianGlue.PlainDec.plain_tyb_spec A) PA)
              (proj1 (Loquat.CartesianGlue.PlainDec.plain_tyb_spec B) PB) HA HB))))
      end |}.
    intros [[phi G] A B HA HB] (PG & PA & PB).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => sumbool_bool_correct _)
        (proj2 (Loquat.CartesianGlue.PlainDec.plain_tyb_spec _) PB))
        (proj2 (Loquat.CartesianGlue.PlainDec.plain_tyb_spec _) PA))).
    exact (proj2 (Loquat.CartesianGlue.PlainDec.plain_ctxb_spec _) PG).
  - refine {| decide i := match i with
      | {| cwt_ctx := (phi, G); cwt_ty := A; cwt_l := t; cwt_r := u;
           cwt_wf := HA; cwt_ty_l := Ht; cwt_ty_r := Hu |} =>
          when_true (Loquat.CartesianGlue.PlainDec.plain_ctxb G) (fun PG =>
          when_true (Loquat.CartesianGlue.PlainDec.plain_tyb A) (fun PA =>
          when_true (Loquat.CartesianGlue.PlainDec.plain_tmb t) (fun Pt =>
          when_true (Loquat.CartesianGlue.PlainDec.plain_tmb u) (fun Pu =>
            sumbool_bool (Loquat.CartesianGlue.Decision.tm_eq_dec_cof phi G t u A
              (proj1 (Loquat.CartesianGlue.PlainDec.plain_ctxb_spec G) PG)
              (proj1 (Loquat.CartesianGlue.PlainDec.plain_tyb_spec A) PA)
              (proj1 (Loquat.CartesianGlue.PlainDec.plain_tmb_spec t) Pt)
              (proj1 (Loquat.CartesianGlue.PlainDec.plain_tmb_spec u) Pu) HA Ht Hu)))))
      end |}.
    intros [[phi G] A t u HA Ht Hu] (PG & PA & Pt & Pu).
    apply (when_true_correct _ _ (fun _ => when_true_correct _ _
      (fun _ => when_true_correct _ _ (fun _ => when_true_correct _ _
        (fun _ => sumbool_bool_correct _)
          (proj2 (Loquat.CartesianGlue.PlainDec.plain_tmb_spec _) Pu))
          (proj2 (Loquat.CartesianGlue.PlainDec.plain_tmb_spec _) Pt))
          (proj2 (Loquat.CartesianGlue.PlainDec.plain_tyb_spec _) PA))).
    exact (proj2 (Loquat.CartesianGlue.PlainDec.plain_ctxb_spec _) PG).
Defined. (* transparent, so that its [decide] fields unfold *)
