(** The term clause of C3's fundamental lemma of open terms, rule by
    rule, for the formation of booleans and path types, variables,
    booleans, conversion and systems: computability at every instance
    and computable substitution ([ofund_tm], [ofund_ty]) of the
    conclusion from that of the premises; and the closure of [ofund_tm]
    under equality of terms, which gives the clause for an equality of
    terms from either side. OpenTermsPiSigma.v has the rules of Π, Σ,
    paths and [com], OpenTermsGlue.v those of Glue.

    Source: Written here, following C2's OpenTerms.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments;
    through it, following C1c's OpenFundamental.v (CartesianPiSigma),
    whose cases of the typing rules these are, and through it Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3
    (Soundness, p. 17), whose [Γ ⊨ a : A] includes the computability of
    [A] (Remark 4.2 (5), p. 17).

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenTypeEqGlue, CartesianCircle.OpenIf,
    CartesianInterval.Semantics, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics Decision.
From Loquat.CartesianCircle Require Export OpenTypeEqGlue OpenIf.
Import ListNotations.

(** * Formation *)

Lemma ofund_ty_bool phi Gamma : ofund_ty phi Gamma TBool.
Proof. intros rho tau Delta _ Hos; exact (ocompty_bool_wf _ (proj1 Hos)). Qed.

Lemma ofund_ty_path phi Gamma A a0 a1 :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  ofund_tm phi Gamma a0 (ty_dsubst1 d0 A) -> ofund_tm phi Gamma a1 (ty_dsubst1 d1 A) ->
  ofund_ty phi Gamma (TPath A a0 a1).
Proof.
  intros HA Ha0 Ha1 IHA IHa0 IHa1 rho tau Delta Hs Hos.
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _
                (W_path _ _ _ _ _ HA Ha0 Ha1)) as Hw.
  pose proof (proj2 (IHa0 rho tau Delta Hs Hos)) as H0.
  pose proof (proj2 (IHa1 rho tau Delta Hs Hos)) as H1.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H0, H1.
  cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_path.
  split; [exact (proj1 Hos) | split; [exact Hw | split; [| split; [exact H0 | exact H1]]]].
  intros rho' r; rewrite ty_binder_inst.
  destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
  exact (IHA _ _ _ Hs' Hos').
Qed.

(** * Variables, booleans and conversion *)

Lemma ofund_tm_var phi Gamma n A :
  in_ctx Gamma n A -> ofund_ty phi Gamma A -> ofund_tm phi Gamma (var n) A.
Proof.
  intros Hn IHA rho tau Delta Hs Hos; cbn [tm_subst tm_dsubst].
  split; [exact (IHA _ _ _ Hs Hos) |].
  exact (proj2 Hos n _ (in_ctx_dsubst _ _ _ _ Hn)).
Qed.

Lemma ofund_tm_true phi Gamma : ofund_tm phi Gamma ttrue TBool.
Proof.
  intros rho tau Delta _ Hos; cbn.
  split; [exact (ocompty_bool_wf _ (proj1 Hos)) |].
  apply ocomp_bool; split; [apply T_true, Hos |]; intros delta; exists ttrue; split; [constructor |].
  apply E_refl, T_true, wf_ctx_dsubst, Hos.
Qed.

Lemma ofund_tm_false phi Gamma : ofund_tm phi Gamma tfalse TBool.
Proof.
  intros rho tau Delta _ Hos; cbn.
  split; [exact (ocompty_bool_wf _ (proj1 Hos)) |].
  apply ocomp_bool; split; [apply T_false, Hos |]; intros delta; exists tfalse; split; [constructor |].
  apply E_refl, T_false, wf_ctx_dsubst, Hos.
Qed.

Lemma ofund_tm_conv phi Gamma t A B :
  ty_eq phi Gamma A B -> ofund_ty phi Gamma B -> ofund_tm phi Gamma t A -> ofund_tm phi Gamma t B.
Proof.
  intros HAB IHB IHt rho tau Delta Hs Hos.
  pose proof (ty_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ HAB) as HAB'.
  split; [exact (IHB _ _ _ Hs Hos) |].
  exact (ocomp_conv _ _ _ _ (proj1 Hos) HAB' (proj2 (IHt _ _ _ Hs Hos))).
Qed.

(** The term clause passes along an equality of terms. *)
Lemma ofund_tm_eq phi Gamma t u A :
  tm_eq phi Gamma t u A -> ofund_tm phi Gamma t A -> ofund_tm phi Gamma u A.
Proof.
  intros E IHt rho tau Delta Hs Hos.
  destruct (IHt _ _ _ Hs Hos) as [HT Ht].
  split; [exact HT |].
  apply (ocomp_tm_eq _ _ _ _ HT Ht);
    [exact (tm_eq_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ _ E) |].
  exact (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _
           (proj2 (tm_eq_has_ty _ _ _ _ _ E))).
Qed.

Lemma ofund_tm_if phi Gamma C u v1 v2 :
  wf_ty phi (TBool :: Gamma) C -> ofund_ty phi (TBool :: Gamma) C ->
  ofund_tm phi Gamma u TBool -> ofund_tm phi Gamma v1 (ty_subst1 ttrue C) ->
  ofund_tm phi Gamma v2 (ty_subst1 tfalse C) ->
  ofund_tm phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  intros HC IHC IHu IHv1 IHv2 rho tau Delta Hs Hos.
  assert (Hup : osub (up tau) (dctx rho (TBool :: Gamma)) (TBool :: Delta))
    by (apply (osub_up _ _ _ TBool Hos), ocompty_bool_wf, Hos).
  pose proof (proj2 (IHu rho tau Delta Hs Hos)) as Hu'; cbn [ty_dsubst ty_subst] in Hu'.
  pose proof (IHv1 rho tau Delta Hs Hos) as [HT1 H1].
  pose proof (IHv2 rho tau Delta Hs Hos) as [HT2 H2].
  rewrite ty_dsubst_subst1, ty_subst_subst1 in HT1, HT2, H1, H2;
    cbn [tm_dsubst tm_subst] in HT1, HT2, H1, H2.
  cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_subst1, ty_subst_subst1.
  assert (HCu : ocompty Delta (ty_subst1 (tm_subst tau (tm_dsubst rho u))
                                 (ty_subst (up tau) (ty_dsubst rho C)))).
  { rewrite ty_subst1_up; exact (IHC rho _ _ Hs (osub_scons _ _ _ TBool _ Hos Hu')). }
  split; [exact HCu |].
  apply ocomp_if; [exact (proj1 Hos) | exact (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hup) (proj1 Hup) _ HC) | |
    exact HCu | exact HT1 | exact HT2 | exact Hu' | exact H1 | exact H2].
  (* The motive at each stage, with its variable reflected. *)
  intros delta.
  assert (Hd : osub (up (fun n => tm_dsubst delta (tau n)))
                 (dctx (fun m => dsubst delta (rho m)) (TBool :: Gamma))
                 (TBool :: dctx delta Delta)).
  { rewrite <- dctx_comp; apply (osub_up _ (dctx delta (dctx rho Gamma)) _ TBool).
    - exact (osub_dsubst _ _ _ _ Hos).
    - apply ocompty_bool_wf, wf_ctx_dsubst, Hos. }
  pose proof (IHC _ _ _ (sat_comp _ _ _ Hs) Hd) as H.
  rewrite ty_dsubst_subst, ty_dsubst_comp; erewrite ty_subst_ext; [exact H |].
  intros [|n]; cbn; [reflexivity | apply tm_dsubst_ren].
Qed.

(** * Cofibrations *)

Lemma ofund_tm_abort phi Gamma A : entails phi cbot -> ofund_tm phi Gamma abort A.
Proof.
  intros Hbot rho tau Delta Hs _; exfalso.
  exact (Semantics.consistent (sat_entails _ _ _ Hs Hbot)).
Qed.

Lemma ofund_tm_split phi Gamma A a t b u :
  entails phi (cor a b) -> has_ty phi Gamma (tsplit a t b u) A ->
  ofund_ty phi Gamma A -> ofund_tm (a :: phi) Gamma t A -> ofund_tm (b :: phi) Gamma u A ->
  ofund_tm phi Gamma (tsplit a t b u) A.
Proof.
  intros Hab Hsp IHA IHt IHu rho tau Delta Hs Hos.
  pose proof (has_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ _ Hsp) as Hsp'.
  pose proof (IHA rho tau Delta Hs Hos) as HT.
  split; [exact HT |].
  cbn [tm_dsubst tm_subst] in *.
  destruct (Decision.entails_nil_or _ _ (sat_entails _ _ _ Hs Hab)) as [Ha | Hb].
  - apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho t));
      [exact HT | apply IHt; [now apply sat_cons | exact Hos] | | exact Hsp'].
    apply E_sym, E_split_l; [exact Hsp' | exact Ha].
  - apply ocomp_tm_eq with (tm_subst tau (tm_dsubst rho u));
      [exact HT | apply IHu; [now apply sat_cons | exact Hos] | | exact Hsp'].
    apply E_sym, E_split_r; [exact Hsp' | exact Hb].
Qed.

(** * Examples *)

(** [if true then false else true] is computable at [bool] under no
    hypotheses. *)
Example ofund_tm_if_bool : ofund_tm [] [] (tif TBool ttrue tfalse ttrue) TBool.
Proof.
  apply (ofund_tm_if _ _ TBool ttrue); [apply W_bool, C_cons; [apply C_nil | apply W_bool, C_nil] |
    apply ofund_ty_bool | apply ofund_tm_true | apply ofund_tm_false | apply ofund_tm_true].
Qed.
