(** Computability of C1c's Kan operation for closed terms, at [bool]:
    the predicate that a [com] in a line [A] whose line is computable,
    whose tube is computable where its cofibration holds and whose base
    is computable is computable, and its case of [bool], where the tube
    is the base's constant where its cofibration holds. The other type
    formers take the predicate for smaller types as a hypothesis
    (ClosedKanPath.v, ClosedKanSigma.v, ClosedKanPi.v).

    Source: Written here, following C1b's KanComputability.v
    (CartesianPaths), whose case of [bool] this file restates for C1c's
    closed predicates (ClosedComputability.v, ClosedTypes.v), and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Theorem 4.19 (1) (p. 23), with the computability of
    terms under a restriction, [I, φ ⊩ u : A] (§3, p. 6). Departures:
    the composition goes from any dimension [r] to any [r'], where the
    paper's goes from 0 to 1; as in C1b's KanComputability.v, the
    predicates read terms up to judgmental equality, so of Theorem 4.19
    only the first conclusion of (1), that the composition is
    computable, is proved, and here only at [bool]; and in [bool], the
    equation under the cofibration follows from its instances
    (Restriction.v, Huber's Remark 4.18).

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianPiSigma Require Export ClosedConversion Restriction KanTyping.
Import ListNotations.

(** * Terms under a cofibration *)

(** The paper's [I, φ ⊩ u : A]: every instance that makes [φ] hold is
    computable. *)
Definition ccomp_on (a : cof) (A : ty) (t : tm) : Prop :=
  forall rho, entails [] (csubst rho a) -> ccomp (ty_dsubst rho A) (tm_dsubst rho t).

Lemma ccomp_on_dsubst a A t sigma :
  ccomp_on a A t -> ccomp_on (csubst sigma a) (ty_dsubst sigma A) (tm_dsubst sigma t).
Proof.
  intros H rho Hr; rewrite ty_dsubst_comp, tm_dsubst_comp.
  apply H; now rewrite <- csubst_comp.
Qed.

(** * The predicate *)

(** [ckan_comp A]: every [com] in the line [A] whose parts are
    computable is computable. *)
Definition ckan_comp (A : ty) : Prop :=
  forall r r' a t b,
  kan_ok [] [] A r r' a t b -> ccompty A ->
  ccomp_on (cshift a) A t -> ccomp (ty_dsubst1 r A) b ->
  ccomp (ty_dsubst1 r' A) (com A r r' a t b).

(** * [com] at [bool] *)

(** The tube is the base's constant where [α] holds, since a boolean
    line is constant. *)
Theorem ckan_comp_bool : ckan_comp TBool.
Proof.
  intros r r' a t b HK _ Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  destruct HK as (_ & Ht & _ & Htb).
  change (has_ty [cshift a] [] t TBool) in Ht.
  change (ty_dsubst1 r' TBool) with TBool in *; change (ty_dsubst1 r TBool) with TBool in *.
  destruct Hb as [_ (c & Hc & Hbc)].
  assert (Hcd : forall rho, tm_dsubst rho c = c) by (destruct Hc as [-> | ->]; reflexivity).
  assert (Htc : tm_eq [cshift a] [] t c TBool).
  { apply tm_eq_of_instances; [apply W_bool, C_nil | exact Ht
      | destruct Hc as [-> | ->]; [apply T_true, C_nil | apply T_false, C_nil] |].
    intros theta Hth; specialize (Hth _ (or_introl eq_refl)).
    set (rho := fun n => theta (S n)).
    assert (Hrho : entails [] (csubst rho a))
      by (unfold cshift in Hth; rewrite csubst_comp in Hth; exact Hth).
    (* The line of the tube, with [z] free, is a constant [c0]. *)
    destruct (Hton (dup rho)) as [_ (c0 & Hc0 & Ht0)].
    { rewrite csubst_up_shift; exact (entails_shift _ _ Hrho). }
    change (ty_dsubst (dup rho) TBool) with TBool in Ht0.
    assert (Hc0d : forall rho, tm_dsubst rho c0 = c0)
      by (destruct Hc0 as [-> | ->]; reflexivity).
    pose proof (tm_eq_dsubst (dscons (theta 0) dvar) _ _ _ _ Ht0) as Hth0.
    pose proof (tm_eq_dsubst (dscons (dsubst rho r) dvar) _ _ _ _ Ht0) as Hr0.
    rewrite tm_dsubst_comp, Hc0d in Hth0, Hr0.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Htb rho) as Htb'.
    apply (tm_eq_cof_le _ []) in Htb'; [| intros c' [<- | []]; exact Hrho].
    pose proof (tm_eq_dsubst rho _ _ _ _ Hbc) as Hbc'; rewrite Hcd in Hbc'.
    (* At [z = r] it is the base, so [c0] is [c]. *)
    assert (Hcc : c0 = c).
    { apply bool_const_unique; [exact Hc0 | exact Hc |].
      replace (tm_dsubst rho (tm_dsubst1 r t))
        with (tm_dsubst (fun n => dsubst (dscons (dsubst rho r) dvar) (dup rho n)) t) in Htb'
        by (unfold tm_dsubst1; rewrite !tm_dsubst_comp; apply tm_dsubst_ext;
            intros [|n]; cbn; [reflexivity | apply dsubst_shift_dim]).
      apply E_trans with (tm_dsubst (fun n => dsubst (dscons (dsubst rho r) dvar) (dup rho n)) t);
        [now apply E_sym | apply E_trans with (tm_dsubst rho b); [exact Htb' | exact Hbc']]. }
    subst c0; rewrite Hcd; erewrite tm_dsubst_ext; [exact Hth0 |].
    intros [|n]; cbn; [reflexivity | symmetry; apply dsubst_shift_dim]. }
  split; [exact Hcom |]; exists c; split; [exact Hc |].
  destruct Hc as [-> | ->]; [apply E_com_true | apply E_com_false]; assumption.
Qed.

(** * Examples *)

(** Coercion of [true] along the constant line of [bool] is computable. *)
Example ccomp_coe_true : ccomp TBool (coe TBool d0 d1 ttrue).
Proof.
  apply (ckan_comp_bool d0 d1 cbot abort ttrue); [| apply ccompty_bool_closed | |].
  - repeat split; cbn.
    + apply W_bool, C_nil.
    + apply T_abort; [apply E_hyp; now left | apply W_bool, C_nil].
    + apply T_true, C_nil.
    + assert (Hbot : entails [cbot] cbot) by (apply E_hyp; now left).
      apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd; try exact Hbot.
      * apply T_abort; [exact Hbot | apply W_bool, C_nil].
      * apply T_true, C_nil.
  - intros rho Hr; exfalso; apply consistent; exact Hr.
  - exact ccomp_true.
Qed.
