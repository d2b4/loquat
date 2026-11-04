(** The laws of the substitutions of dimensions and of ∀ that the
    computability of the Kan equation of Glue types for open terms
    uses: a substitution is one of index [0] after the lift of the
    rest, on dimensions and on cofibrations; a substitution of a
    shifted [∀z.α] is [∀] of the lifted substitution of [α];
    [∀z.α] holding with no hypothesis gives [α]; and a cofibration
    that holds with none may be added to a list.

    Source: Written here, for LibCubical's OpenKanGlue.v, whose
    hypotheses they discharge for C2 and C3; the proofs are those that
    C2's and C3's OpenKanGlue.v gave inline, after Angiuli et al.,
    Syntax and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.4 (pp. 437–439) for ∀ and §2.11 (p. 449) for
    the equation.

    System: CartesianInterval. Layer: syntax.
    Dependencies: CartesianInterval.Stability,
    CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability NormalEquiv.
Import ListNotations.

(** A substitution splits at index [0]. *)
Lemma dsubst_dup_split theta n :
  theta n = dsubst (dscons (dsubst theta (dvar 0)) dvar) (dup (fun m => dsubst theta (dshift m)) n).
Proof. destruct n as [|n]; [reflexivity | symmetry; apply dsubst_shift_dim]. Qed.

Lemma csubst_dup_split theta a :
  csubst theta a
  = csubst1 (dsubst theta (dvar 0)) (csubst (dup (fun n => dsubst theta (dshift n))) a).
Proof. unfold csubst1; rewrite csubst_comp; apply csubst_ext, dsubst_dup_split. Qed.

(** A substitution of a shifted [∀z.α]. *)
Lemma csubst_cshift_call theta a :
  csubst theta (cshift (call a)) = call (csubst (dup (fun n => dsubst theta (dshift n))) a).
Proof. unfold cshift; rewrite csubst_comp; reflexivity. Qed.

(** [∀z.α] with no hypothesis gives [α], at the fresh dimension. *)
Lemma entails_all_nil a : entails [] (call a) -> entails [] a.
Proof.
  intros H; pose proof (entails_subst _ _ H dshift) as H'; cbn [map csubst] in H'.
  pose proof (E_all_elim _ _ (dvar 0) H') as H''; now rewrite csubst1_var0_up_shift in H''.
Qed.

(** A cofibration that holds with no hypothesis may be added. *)
Lemma cof_le_add_nil y z : entails [] z -> cof_le [y] [y; z].
Proof.
  intros Hz e [<- | [<- | []]];
    [apply E_hyp; now left | apply (entails_weaken _ _ Hz); intros ? []].
Qed.
