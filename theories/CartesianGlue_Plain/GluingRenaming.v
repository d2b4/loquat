(** Renaming of C2-Plain's gluing relation (Gluing.v): a term glued to a
    reading stays glued, after a renaming of its context, to the renamed
    reading; so a glued value does. The clause at [bool] renames the
    normal form with the term (NfOfRen.v); a renaming leaves
    cofibrations alone, so the clause at a Glue type reads the same
    side. Part (q4) of the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingRenaming.v
    (CartesianGlue) for the fragment, after Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.2.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingConv,
    CartesianGlue_Plain.EvalRen, CartesianGlue_Plain.Stability,
    CartesianGlue.ContextLaws, CartesianGlue.SyntaxLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export GluingConv EvalRen.
From Loquat.CartesianGlue_Plain Require Import Stability.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws.
Import ListNotations.

(** * Renaming *)

Theorem rglued_ren T : forall Delta Delta' xi u a,
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> rglued Delta T u a ->
  rglued Delta' (ty_ren xi T) (tm_ren xi u) (rd_ren xi a).
Proof.
  induction T as [| | | | c T1 IH1 e B IHB]; intros Delta Delta' xi u a Hxi HD Hu;
    cbn [rglued ty_ren] in *; try easy;
    destruct Hu as [Hu H]; split; try exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu).
  - split; [destruct a; simpl in *; easy |].
    intros t Ht; rewrite rnfo_ren in Ht.
    destruct (rnfo a) as [t0 |]; simpl in Ht; [| discriminate].
    injection Ht as <-; exact (nf_of_ren _ _ _ _ _ _ Hxi HD (proj2 H t0 eq_refl)).
  - destruct (decide [] c); [exact (IH1 _ _ _ _ _ Hxi HD H) |].
    rewrite <- rd_ren_unglue; exact (IHB _ _ _ _ _ Hxi HD H).
Qed.

Corollary glued_ren xi Delta Delta' T u v :
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> glued Delta T u v ->
  glued Delta' (ty_ren xi T) (tm_ren xi u) (vren xi v).
Proof.
  intros Hxi HD H sigma; rewrite ty_dsubst_ren, tm_dsubst_ren.
  exact (rglued_ren _ _ _ _ _ _ (ren_ok_dsubst sigma _ _ _ Hxi) (wf_ctx_dsubst0 sigma _ HD)
    (H sigma)).
Qed.
