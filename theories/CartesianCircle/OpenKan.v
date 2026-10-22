(** Computability of the Kan operation of C3 for open terms, one type
    former at a time: the predicate that a [com] in a line [A] whose
    line is computable, whose tube is computable where its cofibration
    holds and whose base is computable is computable, and its cases of
    [bool], where each stage decides between the boundary, the tube, the
    constant of a constant tube and base, and a neutral [com] whose tube
    is a normal system, and of the circle, where it decides between the
    boundary, the tube and a normal composition whose tube is a normal
    system. The other type formers take the predicate for smaller types
    as a hypothesis (OpenKanPath.v).

    Source: Written here, following C2's OpenKan.v (CartesianGlue),
    whose statements hold unchanged over C3's judgments, and through it
    C1c's and C1b's, after Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23); and Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021,
    arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22), for the neutral
    [com] at [bool], their [fhcom] with a tube of normal forms, and
    Fig. 10 (p. 21), for the normal [fhcom] in the circle. Unlike
    [bool], the circle has no case of a constant tube and base: a
    composition in it off its boundary and tube is a normal form
    however its parts compare, as the paper's [fhcom] is.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.NormalSystems,
    CartesianCircle.ComPathTyping, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NormalSystems ComPathTyping.
Import ListNotations.

(** * The predicate *)

(** [kan_comp A]: every [com] in the line [A] whose parts are
    computable is computable. *)
Definition kan_comp (A : ty) : Prop :=
  forall Gamma r r' a t b,
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).

(** * [com] at [bool], at one stage *)

Lemma com_bool_nf Gamma r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma TBool r r' a t b ->
  ocomp Gamma TBool b -> ocomp_on (cshift a) (dshift_ctx Gamma) TBool t ->
  exists v, nf_tm SBool v /\ tm_eq [] Gamma (com TBool r r' a t b) v TBool.
Proof.
  intros HG HK Hb Hon.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TBool) with TBool in Hcom.
  destruct HK as (_ & Ht & _ & Htb); cbn [cshift_ctx map] in Ht.
  destruct (ocomp_bool_nf _ _ Hb) as (nb & Hnb & Hbnb).
  destruct (entails_dec [] (ceq r r')) as [Hrr | Hr].
  - (* The boundary: [com] is its base. *)
    exists nb; split; [exact Hnb |].
    apply E_trans with b; [| exact Hbnb].
    exact (E_com_refl _ _ TBool r r' a t b Hcom Hrr).
  - destruct (entails_dec [] a) as [Ha | Ha].
    + (* The tube holds: [com] is the tube at [r']. *)
      pose proof (Hon (dscons r' dvar)) as Hr'.
      rewrite dctx_dscons_dshift, dctx_id in Hr'.
      destruct (ocomp_bool_nf _ _ (Hr' ltac:(change (entails [] (csubst1 r' (cshift a)));
                         rewrite csubst1_shift; exact Ha)))
        as (v & Hv & Htv).
      exists v; split; [exact Hv |].
      apply E_trans with (tm_dsubst1 r' t); [| exact Htv].
      exact (E_com_tube _ _ TBool r r' a t b Hcom Ha).
    + destruct (tube_sys (dshift_ctx Gamma) TBool SBool (cshift a) t (or_introl (conj eq_refl eq_refl))
                  (wf_ctx_dshift _ _ HG) Ht Hon)
        as (T & HT & HtT & Hconst).
      assert (Hdec : {is_bool nb /\ sys_const nb T} + {~ (is_bool nb /\ sys_const nb T)}).
      { destruct (is_bool_dec nb) as [Hc | Hc]; [| right; intros [H _]; contradiction].
        assert (Heq : forall n, {n = nb} + {n <> nb})
          by (destruct nb; try (exfalso; destruct Hc; discriminate);
              [exact tm_eq_true_dec | exact tm_eq_false_dec]).
        destruct (sys_const_dec nb T Heq) as [HcT | HcT]; [now left |].
        right; intros [_ H]; contradiction. }
      destruct Hdec as [[Hc HcT] | Hnc].
      * (* A constant tube and base: [com] is the constant. *)
        exists nb; split; [destruct Hc as [-> | ->]; constructor |].
        pose proof (Hconst nb (fun phi => has_ty_bool_const _ _ _
                      (proj1 judg_cof_le _ _ (wf_ctx_dshift _ _ HG) _ (cof_le_nil _)) Hc) HcT)
          as Htc.
        destruct Hc as [-> | ->]; [apply E_com_true | apply E_com_false]; assumption.
      * exists (com TBool r r' a T nb); split.
        -- do 2 constructor; auto; intros <-; apply Hr, Entailment.E_refl.
        -- eapply E_com; try (apply Entailment.E_refl); try (apply E_hyp; now left);
             [exact Hcom | apply TE_refl, W_bool, wf_ctx_dshift, HG | exact HtT | exact Hbnb].
Qed.

(** * [com] at [bool] *)

Theorem kan_comp_bool : kan_comp TBool.
Proof.
  intros Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TBool) with TBool in *; change (ty_dsubst1 r TBool) with TBool in *.
  apply ocomp_bool; split; [exact Hcom |]; intros rho.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
  rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
  exact (com_bool_nf _ _ _ _ _ _ (wf_ctx_dsubst rho _ HG) Kr (ocomp_dsubst rho _ _ _ Hb) Hr).
Qed.

(** * [com] in the circle, at one stage *)

Lemma com_s1_nf Gamma r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma TS1 r r' a t b ->
  ocomp Gamma TS1 b -> ocomp_on (cshift a) (dshift_ctx Gamma) TS1 t ->
  exists v, nf_tm SS1 v /\ tm_eq [] Gamma (com TS1 r r' a t b) v TS1.
Proof.
  intros HG HK Hb Hon.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TS1) with TS1 in Hcom.
  destruct HK as (_ & Ht & _ & Htb); cbn [cshift_ctx map] in Ht.
  destruct (ocomp_s1_nf _ _ Hb) as (nb & Hnb & Hbnb).
  destruct (entails_dec [] (ceq r r')) as [Hrr | Hr].
  - (* The boundary: [com] is its base. *)
    exists nb; split; [exact Hnb |].
    apply E_trans with b; [| exact Hbnb].
    exact (E_com_refl _ _ TS1 r r' a t b Hcom Hrr).
  - destruct (entails_dec [] a) as [Ha | Ha].
    + (* The tube holds: [com] is the tube at [r']. *)
      pose proof (Hon (dscons r' dvar)) as Hr'.
      rewrite dctx_dscons_dshift, dctx_id in Hr'.
      destruct (ocomp_s1_nf _ _ (Hr' ltac:(change (entails [] (csubst1 r' (cshift a)));
                         rewrite csubst1_shift; exact Ha)))
        as (v & Hv & Htv).
      exists v; split; [exact Hv |].
      apply E_trans with (tm_dsubst1 r' t); [| exact Htv].
      exact (E_com_tube _ _ TS1 r r' a t b Hcom Ha).
    + (* Otherwise [com] is the paper's [fhcom], with a normal tube. *)
      destruct (tube_sys (dshift_ctx Gamma) TS1 SS1 (cshift a) t (or_intror (conj eq_refl eq_refl))
                  (wf_ctx_dshift _ _ HG) Ht Hon)
        as (T & HT & HtT & _).
      exists (com TS1 r r' a T nb); split.
      * apply nf_fhcom; auto; intros <-; apply Hr, Entailment.E_refl.
      * eapply E_com; try (apply Entailment.E_refl); try (apply E_hyp; now left);
          [exact Hcom | apply TE_refl, W_s1, wf_ctx_dshift, HG | exact HtT | exact Hbnb].
Qed.

(** * [com] in the circle *)

Theorem kan_comp_s1 : kan_comp TS1.
Proof.
  intros Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TS1) with TS1 in *; change (ty_dsubst1 r TS1) with TS1 in *.
  apply ocomp_s1; split; [exact Hcom |]; intros rho.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map ty_dsubst] in Kr.
  pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
  rewrite csubst_up_shift, <- dshift_ctx_dsubst in Hr.
  exact (com_s1_nf _ _ _ _ _ _ (wf_ctx_dsubst rho _ HG) Kr (ocomp_dsubst rho _ _ _ Hb) Hr).
Qed.
