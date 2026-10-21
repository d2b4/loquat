(** Judgments of C1b under a restriction, from their instances: two
    terms typed in a context of cofibrations [φ], without term
    variables, are judgmentally equal there when every substitution of
    dimensions that makes [φ] hold makes them equal. Equalities of
    terms, and of types, under [φ] follow from those on each face of
    [φ].

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23): a judgment under
    [φ] follows from its instances at the irreducible faces of [φ], each
    substituted back along the face. Here the faces are the choices of
    one equation from the normal form of each cofibration of [φ], and
    the substitution of a face is its most general unifier, both from
    C1a ([Decision.v], [Normal.v], [Unify.v]); the cases are joined by
    systems, through [E_split_eta] and [E_split], and for types by
    [TE_split].

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.DimConv, CartesianPaths.CofStability,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import NormalEquiv Unify Decision.
From Loquat.CartesianPaths Require Export DimConv CofStability.
Import ListNotations.

(** * Case analysis on a cofibration *)

Lemma has_ty_cof_cons phi a Gamma t A :
  has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A.
Proof.
  intros H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  apply cof_le_incl, incl_tl, incl_refl.
Qed.

Lemma wf_ty_cof_cons phi a Gamma A :
  wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
Proof.
  intros H; apply (proj1 (proj2 judg_cof_le) _ _ _ H).
  apply cof_le_incl, incl_tl, incl_refl.
Qed.

Lemma tm_eq_cof_le phi psi Gamma t u A :
  tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
Proof. intros H; apply (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H). Qed.

(** Two terms equal on each side of a disjunction are equal. *)
Lemma tm_eq_or phi Gamma a b t u A :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hab HA Ht Hu Ha Hb.
  apply (E_trans _ _ _ (tsplit a t b t)); [now apply E_split_eta |].
  apply (E_trans _ _ _ (tsplit a u b u)); [| apply E_sym; now apply E_split_eta].
  apply E_split; auto using E_hyp, in_eq.
  apply T_split; auto using has_ty_cof_cons.
  apply E_refl; auto using has_ty_cof_cons.
Qed.

Lemma tm_eq_disj es :
  forall phi Gamma t u A, entails phi (disj es) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall e, In e es -> tm_eq (eqc e :: phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction es as [| e es IH]; intros phi Gamma t u A Hes HA Ht Hu He; simpl in Hes.
  - apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
  - apply (tm_eq_or _ _ _ _ _ _ _ Hes HA Ht Hu); [now apply He, in_eq |].
    apply IH; auto using wf_ty_cof_cons, has_ty_cof_cons, E_hyp, in_eq.
    intros e' He'; apply (tm_eq_cof_le _ _ _ _ _ _ (He e' (in_cons _ _ _ He'))).
    apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.

(** Two terms equal at each choice of one equation from each
    disjunction are equal. *)
Lemma tm_eq_choices Ds :
  forall phi Gamma t u A, (forall D, In D Ds -> entails phi (disj D)) ->
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  (forall C, In C (choices Ds) -> tm_eq (map eqc C ++ phi) Gamma t u A) ->
  tm_eq phi Gamma t u A.
Proof.
  induction Ds as [| D Ds IH]; intros phi Gamma t u A HD HA Ht Hu HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (tm_eq_disj D); auto using in_eq.
    intros e He; apply IH; auto using wf_ty_cof_cons, has_ty_cof_cons.
    + intros D' HD'; apply (entails_weaken phi); [apply HD; now right |].
      apply incl_tl, incl_refl.
    + intros C HC'; apply (tm_eq_cof_le _ _ _ _ _ _ (HC _ (choices_cons _ _ _ _ He HC'))).
      apply cof_le_incl; intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left |].
        right; now right.
Qed.

(** Two types equal at each choice of one equation from each
    disjunction are equal, likewise. *)
Lemma ty_eq_cof_le phi psi Gamma A B :
  ty_eq phi Gamma A B -> cof_le psi phi -> ty_eq psi Gamma A B.
Proof. intros H; apply (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ H). Qed.

Lemma ty_eq_disj es :
  forall phi Gamma A B, entails phi (disj es) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall e, In e es -> ty_eq (eqc e :: phi) Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  induction es as [| e es IH]; intros phi Gamma A B Hes HA HB He; simpl in Hes.
  - now apply TE_absurd.
  - apply (TE_split _ _ _ _ _ _ Hes HA HB); [now apply He, in_eq |].
    apply IH; auto using wf_ty_cof_cons, E_hyp, in_eq.
    intros e' He'; apply (ty_eq_cof_le _ _ _ _ _ (He e' (in_cons _ _ _ He'))).
    apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.

Lemma ty_eq_choices Ds :
  forall phi Gamma A B, (forall D, In D Ds -> entails phi (disj D)) ->
  wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  (forall C, In C (choices Ds) -> ty_eq (map eqc C ++ phi) Gamma A B) ->
  ty_eq phi Gamma A B.
Proof.
  induction Ds as [| D Ds IH]; intros phi Gamma A B HD HA HB HC.
  - exact (HC [] (or_introl eq_refl)).
  - apply (ty_eq_disj D); auto using in_eq.
    intros e He; apply IH; auto using wf_ty_cof_cons.
    + intros D' HD'; apply (entails_weaken phi); [apply HD; now right |].
      apply incl_tl, incl_refl.
    + intros C HC'; apply (ty_eq_cof_le _ _ _ _ _ (HC _ (choices_cons _ _ _ _ He HC'))).
      apply cof_le_incl; intros c Hc; simpl in Hc; destruct Hc as [<- | Hc].
      * apply in_app_iff; right; now left.
      * apply in_app_iff in Hc as [Hc | Hc]; apply in_app_iff; [now left |].
        right; now right.
Qed.

(** * Faces and their unifiers *)

(** A choice takes an equation from each disjunction. *)
Lemma choices_hit Ds C :
  In C (choices Ds) -> forall D, In D Ds -> exists e, In e D /\ In e C.
Proof.
  revert C; induction Ds as [| D0 Ds IH]; intros C HC D HD; [destruct HD |].
  simpl in HC; apply in_flat_map in HC as (e & He & HC).
  apply in_map_iff in HC as (C' & <- & HC').
  destruct HD as [<- | HD].
  - exists e; split; [exact He | now left].
  - destruct (IH C' HC' D HD) as (e' & He' & HeC); exists e'; split; [exact He' | now right].
Qed.

(** The unifier of a choice for [φ] makes [φ] hold. *)
Lemma unifier_holds phi C theta :
  In C (choices (map nf phi)) -> unifies theta C ->
  forall c, In c phi -> entails [] (csubst theta c).
Proof.
  intros HC Hth c Hc.
  destruct (choices_hit _ _ HC (nf c) (in_map _ _ _ Hc)) as (e & He & HeC).
  assert (Hce : entails [eqc e] c).
  { apply (proj2 (nf_equiv c [eqc e])), (in_disj _ e); [exact He | apply E_hyp; now left]. }
  apply (entails_cut_all _ _ (entails_subst _ _ Hce theta)).
  intros c' [<- | []]; unfold eqc; simpl; rewrite (Hth e HeC); apply Entailment.E_refl.
Qed.

(** * Judgments from their instances *)

Theorem tm_eq_of_instances phi t u A :
  wf_ty phi [] A -> has_ty phi [] t A -> has_ty phi [] u A ->
  (forall theta, (forall c, In c phi -> entails [] (csubst theta c)) ->
     tm_eq [] [] (tm_dsubst theta t) (tm_dsubst theta u) (ty_dsubst theta A)) ->
  tm_eq phi [] t u A.
Proof.
  intros HA Ht Hu Hinst.
  apply (tm_eq_choices (map nf phi)); auto.
  - intros D HD; apply in_map_iff in HD as (c & <- & Hc).
    apply (proj1 (nf_equiv c phi)), E_hyp, Hc.
  - intros C HC; set (psi := map eqc C ++ phi).
    assert (Hle : cof_le psi phi)
      by (apply cof_le_incl; intros c Hc; apply in_app_iff; now right).
    assert (HtC : forall e, In e C -> entails psi (eqc e))
      by (intros e He; apply E_hyp, in_app_iff; left; now apply in_map).
    pose proof (solve_entails psi C dvar HtC ltac:(intros k; apply Entailment.E_refl))
      as Hs.
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HA psi Hle) as HA'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht psi Hle) as Ht'.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu psi Hle) as Hu'.
    destruct (solve dvar C) as [theta |] eqn:Hsolve.
    + destruct (solve_unifies C dvar theta ltac:(intros k; reflexivity) Hsolve)
        as (_ & Hun & _).
      pose proof (Hinst theta (unifier_holds phi C theta HC Hun)) as Hi.
      apply (tm_eq_cof_le _ psi) in Hi; [| intros c []].
      apply (E_trans _ _ _ (tm_dsubst theta t)); [now apply tm_eq_dsubst_conv |].
      apply (E_trans _ _ _ (tm_dsubst theta u)).
      * apply E_conv with (ty_dsubst theta A); [exact Hi |].
        apply TE_sym; now apply ty_eq_dsubst_conv.
      * apply E_sym; now apply tm_eq_dsubst_conv.
    + apply (E_trans _ _ _ abort); [| apply E_sym]; now apply E_absurd.
Qed.
