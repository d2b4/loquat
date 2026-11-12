(** Consistency and canonicity for C4-SNe: [true] and [false] are not
    judgmentally equal, and a closed term of [bool] equals exactly one
    of them; so there is no closed path from [true] to [false].

    Source: Written here, following CartesianPaths_SNe.Canonicity
    (C1b-SNe), which follows Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Corollaries 4.21 (Canonicity) and 4.22
    (Consistency, proved as the absence of a path from [0] to [1]),
    p. 29, stated for [N] and its numerals, here with [bool] for [N],
    as C1b-SNe does. As in C1b-SNe, consistency comes from the completeness of evaluation
    (Completeness.v), since [true] and [false] have different normal
    forms, and canonicity from normalization: the normal form of a term
    of [bool] is a normal boolean (the model of Model.v), equal to the
    term (Soundness.v), and no neutral is typed in the empty context.
    Departure: C1b-SNe excludes closed neutrals by a judgment of
    well-shaped terms; here typing is inverted directly, on the three
    neutral forms. As in C1b-SNe, the term may have free dimension
    variables.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Normal.
Import ListNotations.

(** * Consistency *)

Theorem consistency : ~ tm_eq [] ttrue tfalse TBool.
Proof. intros H; apply completeness in H; discriminate H. Qed.

(** * Canonicity *)

(** The normal form of a term of [bool] is a normal boolean. *)
Lemma norm_bool Gamma u : has_ty Gamma u TBool -> nfb (norm Gamma TBool u).
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ H) as HG.
  pose proof (has_ty_typed _ _ _ _ _ H (env_good _ HG (fun n => n)) dvar) as Hty.
  unfold norm, fuel; simpl in *; unfold rtyped in Hty.
  destruct (eval u (env Gamma (fun n => n)) dvar dvar); simpl in *; tauto.
Qed.

(** Inversion of the typing of the neutral forms' heads. *)
Lemma has_ty_var_inv Gamma n A : has_ty Gamma (var n) A -> exists B, in_ctx Gamma n B.
Proof.
  remember (var n) as s eqn:Es; induction 1; try discriminate; eauto.
  injection Es; intros; subst; eauto.
Qed.

Lemma has_ty_papp_inv Gamma e r A :
  has_ty Gamma (papp e r) A -> exists B a0 a1, has_ty Gamma e (TPath B a0 a1).
Proof.
  remember (papp e r) as s eqn:Es; induction 1; try discriminate; eauto.
  injection Es; intros; subst; eauto.
Qed.

Lemma has_ty_if_inv Gamma C u v1 v2 A : has_ty Gamma (tif C u v1 v2) A -> has_ty Gamma u TBool.
Proof.
  remember (tif C u v1 v2) as s eqn:Es; induction 1; try discriminate; eauto.
  injection Es; intros; subst; eauto.
Qed.

(** No neutral form is typed without variables. *)
Lemma ne_closed e : ne e -> forall A, ~ has_ty [] e A.
Proof.
  induction 1 as [n | e i He IH | C e v1 v2 HC He IH H1 H2]; intros A Ht.
  - destruct (has_ty_var_inv _ _ _ Ht) as (B & HB); inversion HB.
  - destruct (has_ty_papp_inv _ _ _ _ Ht) as (B & a0 & a1 & Hte); eapply IH, Hte.
  - eapply IH, has_ty_if_inv, Ht.
Qed.

(** A closed boolean equals a constant. *)
Lemma bool_closed u :
  has_ty [] u TBool -> exists c, (c = ttrue \/ c = tfalse) /\ tm_eq [] u c TBool.
Proof.
  intros H; pose proof (norm_sound _ _ _ H) as Hu.
  exists (norm [] TBool u); split; [| exact Hu].
  destruct (norm_bool _ _ H) as [E | [E | Hne]]; auto.
  exfalso; apply (ne_closed _ Hne TBool).
  exact (proj2 (tm_eq_typed _ _ _ _ Hu)).
Qed.

Theorem canonicity u :
  has_ty [] u TBool -> exists! c, (c = ttrue \/ c = tfalse) /\ tm_eq [] u c TBool.
Proof.
  intros H; destruct (bool_closed _ H) as (c & Hc & Huc).
  exists c; split; [now split |].
  intros c' [Hc' Huc']; assert (E : tm_eq [] c c' TBool) by eauto using E_trans, E_sym.
  destruct Hc as [-> | ->], Hc' as [-> | ->]; auto; exfalso;
    apply consistency; auto using E_sym.
Qed.

(** The proof of Huber's Corollary 4.22 (Consistency), which shows
    that [Path N 0 1] has no inhabitant, here with [bool] for [N]: there
    is no closed path from [true] to [false]. Its application at a dimension variable equals
    one constant, and at [0] and at [1] it equals [true] and [false]. *)
Corollary no_path_true_false p : ~ has_ty [] p (TPath TBool ttrue tfalse).
Proof.
  intros H.
  destruct (bool_closed _ (T_papp _ _ _ _ _ (dvar 0) H)) as (c & Hc & Hpc).
  assert (Hend : forall e, tm_eq [] (papp (tm_dsubst (dscons e dvar) p) e) c TBool)
    by (intros e; destruct Hc as [-> | ->]; exact (tm_eq_dsubst (dscons e dvar) _ _ _ _ Hpc)).
  pose proof (has_ty_dsubst (dscons d0 dvar) _ _ _ H) as H0.
  pose proof (has_ty_dsubst (dscons d1 dvar) _ _ _ H) as H1.
  apply consistency.
  apply (E_trans _ _ (papp (tm_dsubst (dscons d0 dvar) p) d0));
    [apply E_sym, (E_papp0 _ TBool ttrue tfalse), H0 |].
  apply (E_trans _ _ c); [apply Hend | apply E_sym].
  apply (E_trans _ _ (papp (tm_dsubst (dscons d1 dvar) p) d1));
    [apply E_sym, (E_papp1 _ TBool ttrue tfalse), H1 | apply Hend].
Qed.

(** * Examples *)

(** A closed boolean read through the universe: [if true then false else
    true], at the decoding of [bool]'s code, equals exactly one
    constant. *)
Example canonicity_El :
  exists! c, (c = ttrue \/ c = tfalse) /\
    tm_eq [] (tif (ty_ren S (TEl (cbool 0))) ttrue tfalse ttrue) c TBool.
Proof.
  apply canonicity.
  assert (HE : ty_eq [] (TEl (cbool 0)) TBool) by apply TE_El_bool, C_nil.
  apply T_conv with (TEl (cbool 0)); [| exact HE].
  apply T_if; [apply W_El, T_cbool, C_nil | apply T_true, C_nil | |];
    eapply T_conv; [| apply TE_sym, HE | | apply TE_sym, HE];
    [apply T_false | apply T_true]; apply C_nil.
Qed.
