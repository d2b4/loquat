(** The clause of C2's fundamental lemma of open terms for an equality
    of types, for binders, Π and Σ types: computability at every
    instance and computable substitution ([ofund_ty]) passes along a
    binder's type to an equal one, and between two Π or two Σ types
    whose parts are equal and pass it.

    In C1c the computability of a type passes to any type equal to it,
    by induction on their sizes through the inversion of type equality
    (C1c's OpenTypeConv.v). In C2 this needs the fundamental lemma: a
    Glue type on a cofibration that holds equals its partial type, but
    is computable only if its base is, and an arbitrary well-formed
    base is computable only by the fundamental lemma. So the
    fundamental lemma carries the equivalence of the two sides'
    computability along the derivation of an equality, rule by rule,
    and this file proves its cases for Π and Σ types.

    Source: Written here, beside Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), whose
    [Γ ⊨ A = B] is proved with the other judgments by induction on the
    derivation (p. 28), as here, and C1c's OpenFundamental.v, whose
    cases of the formation of Π and Σ types these follow.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.OpenInstances,
    CartesianGlue.OpenConversion, CartesianGlue.Presupposition,
    CartesianGlue.Injectivity, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export OpenInstances OpenConversion Presupposition.
From Loquat.CartesianGlue Require Import Injectivity.
Import ListNotations.

(** * A binder's type *)

(** A computable substitution for a context extended by [A'] is one for
    the context extended by a type [A] equal to it. *)
Lemma osub_binder phi Gamma A A' rho tau Delta :
  wf_ty phi Gamma A -> wf_ty phi Gamma A' -> ty_eq phi Gamma A' A -> sat rho phi ->
  osub tau (dctx rho (A' :: Gamma)) Delta -> osub tau (dctx rho (A :: Gamma)) Delta.
Proof.
  intros HA HA' E Hs Hos; pose proof (osub_tail _ _ _ _ Hos) as Hos'.
  destruct Hos as [HD H]; split; [exact HD |]; intros n C Hn; cbn [map] in Hn.
  inversion Hn as [? ? | ? ? C' ? Hm]; subst.
  - pose proof (H _ _ (in_here _ _)) as H0; rewrite ty_subst_ren in H0 |- *.
    pose proof (osub_ok _ _ _ Hos') as Hok.
    exact (ocomp_conv _ _ _ _ HD (wf_ty_os _ _ _ _ _ Hs Hok HD _ HA')
             (wf_ty_os _ _ _ _ _ Hs Hok HD _ HA) (ty_eq_os _ _ _ _ _ Hs Hok HD _ _ E) H0).
  - exact (H _ _ (in_there _ _ _ _ Hm)).
Qed.

(** The computability of a type under a binder passes to a binder of an
    equal type. *)
Lemma ofund_ty_binder phi Gamma A A' B :
  wf_ty phi Gamma A -> wf_ty phi Gamma A' -> ty_eq phi Gamma A' A ->
  ofund_ty phi (A :: Gamma) B -> ofund_ty phi (A' :: Gamma) B.
Proof.
  intros HA HA' E H rho tau Delta Hs Hos.
  exact (H _ _ _ Hs (osub_binder _ _ _ _ _ _ _ HA HA' E Hs Hos)).
Qed.

(** * The parts of a family *)

(** A computable family gives a computable domain and a computable
    family at every computable substitution of the extended context. *)
Lemma ofund_fam_parts phi Gamma A B :
  (forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
     ocompfam Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst (up tau) (ty_dsubst rho B))) ->
  ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof.
  intros H; split.
  - intros rho tau Delta Hs Hos.
    exact (proj1 (ocompfam_here _ _ _ (H _ _ _ Hs Hos) (proj1 Hos))).
  - intros rho tau Delta Hs Hos; pose proof (osub_tail _ _ _ _ Hos) as Hos'.
    destruct (ocompfam_here _ _ _ (H _ _ _ Hs Hos') (proj1 Hos)) as [_ HB].
    pose proof (proj2 Hos _ _ (in_here _ _)) as H0; rewrite ty_subst_ren in H0.
    specialize (HB _ H0); rewrite ty_subst1_up in HB.
    replace (ty_subst tau (ty_dsubst rho B))
      with (ty_subst (scons (tau 0) (fun n => tau (S n))) (ty_dsubst rho B)); [exact HB |].
    apply ty_subst_ext; now intros [|n].
Qed.

Lemma ofund_ty_pi_parts phi Gamma A B :
  ofund_ty phi Gamma (TPi A B) -> ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof.
  intros H; apply ofund_fam_parts; intros rho tau Delta Hs Hos.
  specialize (H _ _ _ Hs Hos); cbn [ty_dsubst ty_subst] in H.
  exact (proj2 (proj2 (proj1 (ocompty_pi _ _ _) H))).
Qed.

Lemma ofund_ty_sigma_parts phi Gamma A B :
  ofund_ty phi Gamma (TSigma A B) -> ofund_ty phi Gamma A /\ ofund_ty phi (A :: Gamma) B.
Proof.
  intros H; apply ofund_fam_parts; intros rho tau Delta Hs Hos.
  specialize (H _ _ _ Hs Hos); cbn [ty_dsubst ty_subst] in H.
  exact (proj2 (proj2 (proj1 (ocompty_sigma _ _ _) H))).
Qed.

(** * Formation *)

(** The cases of the formation of Π and Σ types, as in C1c's
    OpenFundamental.v. *)
Lemma ofund_ty_pi phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B -> ofund_ty phi Gamma (TPi A B).
Proof.
  intros HA HB IHA IHB rho tau Delta Hs Hos.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ (W_pi _ _ _ _ HA HB))
    as Hw.
  cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_pi.
  split; [exact (proj1 Hos) | split; [exact Hw |]].
  exact (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos).
Qed.

Lemma ofund_ty_sigma phi Gamma A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  ofund_ty phi Gamma A -> ofund_ty phi (A :: Gamma) B -> ofund_ty phi Gamma (TSigma A B).
Proof.
  intros HA HB IHA IHB rho tau Delta Hs Hos.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ (W_sigma _ _ _ _ HA HB))
    as Hw.
  cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_sigma.
  split; [exact (proj1 Hos) | split; [exact Hw |]].
  exact (ocompfam_inst _ _ _ _ _ _ _ HA HB IHA IHB Hs Hos).
Qed.

(** * Equal Π and Σ types *)

(** Two Π types whose domains and families are equal, each pair
    passing computability both ways, pass it both ways. *)
Theorem ofund_ty_pi_eq phi Gamma A A' B B' :
  ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
  (ofund_ty phi Gamma A <-> ofund_ty phi Gamma A') ->
  (ofund_ty phi (A :: Gamma) B <-> ofund_ty phi (A :: Gamma) B') ->
  ofund_ty phi Gamma (TPi A B) <-> ofund_ty phi Gamma (TPi A' B').
Proof.
  intros EA EB IA IB.
  destruct (ty_eq_wf_ty _ _ _ _ EA) as [HA HA'].
  destruct (ty_eq_wf_ty _ _ _ _ EB) as [HB HB'].
  pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA' (TE_sym _ _ _ _ EA) _ HB') as HB''.
  split; intros H.
  - destruct (ofund_ty_pi_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_pi; [exact HA' | exact HB'' | now apply IA |].
    apply (ofund_ty_binder _ _ A); [exact HA | exact HA' | exact (TE_sym _ _ _ _ EA) |].
    now apply IB.
  - destruct (ofund_ty_pi_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_pi; [exact HA | exact HB | now apply IA |].
    apply IB, (ofund_ty_binder _ _ A'); [exact HA' | exact HA | exact EA | exact H2].
Qed.

Theorem ofund_ty_sigma_eq phi Gamma A A' B B' :
  ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
  (ofund_ty phi Gamma A <-> ofund_ty phi Gamma A') ->
  (ofund_ty phi (A :: Gamma) B <-> ofund_ty phi (A :: Gamma) B') ->
  ofund_ty phi Gamma (TSigma A B) <-> ofund_ty phi Gamma (TSigma A' B').
Proof.
  intros EA EB IA IB.
  destruct (ty_eq_wf_ty _ _ _ _ EA) as [HA HA'].
  destruct (ty_eq_wf_ty _ _ _ _ EB) as [HB HB'].
  pose proof (wf_ty_binder _ _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA' (TE_sym _ _ _ _ EA) _ HB') as HB''.
  split; intros H.
  - destruct (ofund_ty_sigma_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_sigma; [exact HA' | exact HB'' | now apply IA |].
    apply (ofund_ty_binder _ _ A); [exact HA | exact HA' | exact (TE_sym _ _ _ _ EA) |].
    now apply IB.
  - destruct (ofund_ty_sigma_parts _ _ _ _ H) as [H1 H2].
    apply ofund_ty_sigma; [exact HA | exact HB | now apply IA |].
    apply IB, (ofund_ty_binder _ _ A'); [exact HA' | exact HA | exact EA | exact H2].
Qed.

(** * Examples *)

(** [bool] is computable in any context, and so is [bool → bool]. *)
Example ofund_ty_bool_arrow : ofund_ty [] [] (TPi TBool TBool).
Proof.
  assert (Hb : forall Gamma, ofund_ty [] Gamma TBool)
    by (intros Gamma rho tau Delta _ Hos; exact (ocompty_bool_wf _ (proj1 Hos))).
  assert (HB : wf_ty [] [] TBool) by apply W_bool, C_nil.
  apply ofund_ty_pi;
    [exact HB | apply W_bool, C_cons; [apply C_nil | exact HB] | apply Hb | apply Hb].
Qed.
