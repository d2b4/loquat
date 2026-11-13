(** The pointwise laws of the substitutions of dimensions that the
    computability of the Kan equation of path types for open terms
    uses: the instance of the tube's line at [dins1] and [dswap], at a
    cofibration's instance and at the endpoints, and the line of the
    left side at a dimension under a substitution. Each holds at every
    index by computation, after splitting it into [0], [1] and the
    rest.

    Source: Written here, for LibCubical's OpenKanPathRow.v, whose
    module type [OpenKanPathJudgments] takes them as fields, which C1c's
    to C3's RowOpenKanPath.v bind to these lemmas; the proofs are those
    that C1c's to C3's OpenKanPath.v gave inline, after Angiuli et al.,
    Syntax and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.10 (p. 447).

    System: CartesianInterval. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Import SyntaxLaws.

Lemma dswap_ins1 theta n :
  dscons (theta 1) (fun m => dsubst theta (dins1 m)) n = dsubst theta (dswap n).
Proof. destruct n as [|[|n]]; reflexivity. Qed.

Lemma dup_ins1_dswap theta n :
  dsubst (dscons (theta 1) dvar) (dup (fun m => dsubst theta (dins1 m)) n)
  = dsubst theta (dswap n).
Proof. destruct n as [|[|n]]; cbn; try reflexivity; apply dsubst_shift_dim. Qed.

Lemma dscons_ins1_dswap theta e n :
  theta 1 = e -> (forall sigma, dsubst sigma e = e) ->
  dsubst theta (dswap n) = dsubst (fun m => dsubst theta (dins1 m)) (dscons e dvar n).
Proof. intros H He; destruct n as [|[|n]]; cbn; rewrite ?He; congruence. Qed.

Lemma cshift_ins1 theta a :
  csubst (fun n => dsubst theta (dins1 n)) (cshift a) = csubst theta (cshift (cshift a)).
Proof. unfold cshift; rewrite !csubst_comp; now apply csubst_ext. Qed.

Lemma dup_dup_dscons rho s r n :
  dsubst (fun m => dsubst (dscons s dvar) (dup (dscons (dsubst rho r) dvar) m))
    (dup (dup rho) n)
  = dsubst (dscons s rho) (dup (dscons r dvar) n).
Proof.
  destruct n as [|[|n]]; cbn; try reflexivity.
  - rewrite !dsubst_comp; apply dsubst_ext; intros m; cbn; apply dsubst_id.
  - rewrite !dsubst_comp; etransitivity; [| apply dsubst_id];
      apply dsubst_ext; intros m; reflexivity.
Qed.

Lemma dup_dup_dswap rho s e n :
  dsubst (fun m => dsubst (fun k => dsubst (dscons e dvar) (dup (dscons s dvar) k)) (dswap m))
    (dup (dup rho) n)
  = dsubst (fun m => dsubst (dscons s dvar) (dup (dscons e dvar) m)) (dup (dup rho) n).
Proof.
  destruct n as [|[|n]]; cbn; rewrite ?dsubst_shift_dim; try reflexivity.
  rewrite !dsubst_comp; apply dsubst_ext; intros m; reflexivity.
Qed.

Lemma dscons_shift_dup_dswap rho s n :
  dscons (dshift_dim s) (dup rho) n
  = dsubst (fun m => dsubst (dup (dscons s dvar)) (dswap m)) (dup (dup rho) n).
Proof.
  destruct n as [|[|n]]; cbn; try reflexivity.
  rewrite !dsubst_comp; apply dsubst_ext; intros m; reflexivity.
Qed.
