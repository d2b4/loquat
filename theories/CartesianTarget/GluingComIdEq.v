(** The equation of a composition at an identity type in C5 whose tube
    is a pair at every consistent clause of its cofibration's normal
    form, for its gluing (part (n5d5c6c2) of C5's Norm,
    docs/plans/c5-norm.md). [E_com_id] asks the tube as one pair under
    the whole cofibration, which GluingIdJoin.v's [idpair_join] gives
    where the clauses' pairs agree on overlaps. A composition whose base
    is the pair of [cb] and [b0] is then [com_id] of the joined pair and
    the base's ([com_id_pair]): the composition of the paths has the
    premises of the Kan predicate where the tube's paths at the source
    agree with [b0] on the cofibration ([com_id_tube]), and is constant
    on [com_id]'s cofibration, along its tube by [tsys_id_const] and along
    a trivial direction by the base's ([com_id_const]), so that [com_id]
    is typed ([com_id_typed]). The agreements on
    overlaps are hypotheses here; the gluing gives them.

    Source: Written here, following C5's GluingComSumEq.v ([com_sum_inj],
    the equation of a composition at a sum whose tube is an injection at
    every clause) and KanEquations.v's [com_id], after Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, MSCS 31, 2021, published
    version, §2.16. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Clauses.
From Loquat.CartesianTarget Require Import NfOfClauses GluingClauseSys GluingIdJoin Presupposition.
Import ListNotations.

(** * The composition *)

(** An equation under a clause over [cshift_ctx φ], at a point [r] of the direction. *)
Lemma tm_eq_dsubst1_cons c0 phi Gamma t u X r : tm_eq (c0 :: cshift_ctx phi) (dshift_ctx Gamma) t u X ->
  tm_eq (csubst1 r c0 :: phi) Gamma (tm_dsubst1 r t) (tm_dsubst1 r u) (ty_dsubst1 r X).
Proof.
  intros H; pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H (dscons r dvar)) as H'.
  cbn [map] in H'; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H'; exact H'.
Qed.

(** [tm_eq_dnf] at the clauses' instances at a point [r] of the direction. *)
Lemma tm_eq_dnf_dsubst1 r Cs : forall psi Gamma u v X,
  (forall C, In C Cs -> tm_eq (csubst1 r (conj C) :: psi) Gamma u v X) ->
  entails psi (csubst1 r (dnf Cs)) -> wf_ty psi Gamma X -> has_ty psi Gamma u X -> has_ty psi Gamma v X ->
  tm_eq psi Gamma u v X.
Proof.
  induction Cs as [| C Cs IH]; intros psi Gamma u v X H Hc HX Hu Hv; cbn [dnf] in Hc.
  - exact (tm_eq_absurd2 _ _ _ _ _ Hc Hu Hv).
  - apply (tm_eq_or _ _ _ _ _ _ _ Hc HX Hu Hv); [apply H; now left |].
    apply IH; [intros C' HC' | apply entails_head | now apply wf_ty_cof_cons | now apply has_ty_cof_weaken | now apply has_ty_cof_weaken].
    refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (H C' (or_intror HC')) _ _).
    apply cof_le_incl; intros x [<- | Hx]; [now left | now right; right].
Qed.

Lemma cof_le_head a0 phi : cof_le (a0 :: phi) [a0].
Proof. intros x [<- | []]; apply entails_head. Qed.

(** A composition at [TId A a0 a1], whose tube is, under each consistent
    clause of its cofibration, a pair, the pairs agreeing on overlaps, and
    whose base is the pair of [cb] and [b0], the tube's paths at the
    source agreeing with [b0] on the cofibration. *)
Section Com.
Variables (Delta : list ty) (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof) (t b : tm)
  (c : list Normal.eqn -> cof) (p : list Normal.eqn -> tm) (Cs : list (list Normal.eqn)) (cb : cof) (b0 : tm).
Local Notation P := (TPath (ty_dshift A) a0 a1).
Local Notation I := (TId A a0 a1).
Hypotheses (HK : kan_ok [] Delta I r r' a t b) (Hent : entails [cshift a] (dnf Cs)).
Hypothesis Hcl : forall C, In C Cs -> clause_ok C = true ->
  tm_eq (conj C :: [cshift a]) (dshift_ctx Delta) t (idpair (c C) (p C)) I /\
  has_ty (conj C :: [cshift a]) (dshift_ctx Delta) (p C) P /\
  tm_eq (c C :: conj C :: [cshift a]) (dshift_ctx Delta) (p C) (plam (tm_dshift a0)) P.
Hypothesis Hov : forall C C', In C Cs -> In C' Cs -> clause_ok C = true -> clause_ok C' = true ->
  tm_eq (conj C' :: conj C :: [cshift a]) (dshift_ctx Delta) (p C) (p C') P /\
  entails (c C :: conj C' :: conj C :: [cshift a]) (c C').
Hypothesis Htb : forall C, In C Cs -> clause_ok C = true ->
  tm_eq (csubst1 r (conj C) :: [a]) Delta (tm_dsubst1 r (p C)) b0 (ty_dsubst1 r P).
Hypotheses (Hb0 : has_ty [] Delta b0 (ty_dsubst1 r P))
  (Eb0 : tm_eq [cb] Delta b0 (tm_dsubst1 r (plam (tm_dshift a0))) (ty_dsubst1 r P))
  (Eb : tm_eq [] Delta b (idpair cb b0) (ty_dsubst1 r I)).

Let HW : wf_ty [] (dshift_ctx Delta) I := proj1 HK.
Let Htt : has_ty [cshift a] (dshift_ctx Delta) t I := proj1 (proj2 HK).
Let HI1 : wf_ty [cshift a] (dshift_ctx Delta) I := wf_ty_cof_cons _ _ _ _ HW.

(** The premises of the composition of the paths. *)
Lemma com_id_tube : kan_ok [] Delta P r r' a (tsys p Cs) b0.
Proof.
  pose proof (tsys_id _ _ _ _ _ _ _ _ _ HI1 Hcl Hov _ (cof_le_incl _ _ (incl_refl _)) Hent) as [Ht' Et'].
  split; [exact (wf_id_path _ _ _ _ _ HW _ (cof_le_incl _ _ (incl_refl _))) |].
  split; [exact Ht' |]; split; [exact Hb0 |].
  pose proof (has_ty_dsubst1 [a] Delta _ _ r Ht') as Htr.
  apply (tm_eq_dnf_dsubst1 r Cs); [| | exact (has_ty_wf_ty _ _ _ _ Htr) | exact Htr | exact (has_ty_cof_weaken _ _ _ _ _ Hb0)].
  - intros C HC; destruct (clause_ok C) eqn:Hok.
    + exact (E_trans _ _ _ _ _ _ (tm_eq_dsubst1_cons _ [a] _ _ _ _ r (Et' C HC Hok)) (Htb C HC Hok)).
    + apply tm_eq_absurd2; [| exact (has_ty_cof_weaken _ _ _ _ _ Htr) | exact (has_ty_cof_weaken _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hb0))].
      pose proof (entails_subst _ _ (clause_absurd_hyp C [cshift a] Hok) (dscons r dvar)) as H.
      cbn [map] in H; fold (csubst1 r (conj C)) (csubst1 r (cshift a)) in H; rewrite csubst1_shift in H; exact H.
  - pose proof (entails_subst _ _ Hent (dscons r dvar)) as H.
    cbn [map] in H; fold (csubst1 r (dnf Cs)) (csubst1 r (cshift a)) in H; rewrite csubst1_shift in H; exact H.
Qed.

Let Ht'0 := tsys_id _ _ _ _ _ _ _ _ _ HI1 Hcl Hov _ (cof_le_incl _ _ (incl_refl _)) Hent.
Let HP : wf_ty [] (dshift_ctx Delta) P := wf_id_path _ _ _ _ _ HW _ (cof_le_incl _ _ (incl_refl _)).
Let Hcom : has_ty [] Delta (com P r r' a (tsys p Cs) b0) (ty_dsubst1 r' P) := has_ty_kan _ _ _ _ _ _ _ _ com_id_tube.

Local Notation X' := (ty_dsubst1 r' P).
Local Notation refl' := (tm_dsubst1 r' (plam (tm_dshift a0))).

Let Wk psi Y : wf_ty [] Delta Y -> wf_ty psi Delta Y.
Proof. intros H; exact (proj1 (proj2 judg_cof_le) _ _ _ H _ (fun _ (H : In _ []) => match H with end)). Qed.
Let Hk psi u Y : has_ty [] Delta u Y -> has_ty psi Delta u Y.
Proof. intros H; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H _ (fun _ (H : In _ []) => match H with end)). Qed.

(** On the tube's side of [com_id]'s cofibration. *)
Lemma com_id_const_tube : tm_eq [cand a (csubst1 r' (tcof c Cs))] Delta (com P r r' a (tsys p Cs) b0) refl' X'.
Proof.
  set (psi := [cand a (csubst1 r' (tcof c Cs))]).
  assert (Ha : entails psi a) by exact (entails_and_l _ _ _ (entails_head _ _)).
  refine (E_trans _ _ _ _ _ _ (E_com_tube _ _ _ _ _ _ _ _ (Hk psi _ _ Hcom) Ha) _).
  pose proof (tm_eq_dsubst1_cons _ [a] _ _ _ _ r' (tsys_id_const _ _ _ _ _ _ _ _ _ HI1 Hent Hcl Hov)) as E.
  refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E _ _).
  intros x [<- | [<- | []]]; [exact (entails_and_r _ _ _ (entails_head _ _)) | exact Ha].
Qed.

(** On the base's side. *)
Lemma com_id_const_base : tm_eq [cand (ceq r r') cb] Delta (com P r r' a (tsys p Cs) b0) refl' X'.
Proof.
  set (psi := [cand (ceq r r') cb]).
  assert (Hrr : entails psi (ceq r r')) by exact (entails_and_l _ _ _ (entails_head _ _)).
  refine (E_trans _ _ _ _ _ _ (E_com_refl _ _ _ _ _ _ _ _ (Hk psi _ _ Hcom) Hrr) _).
  assert (HPs : wf_ty (cshift_ctx psi) (dshift_ctx Delta) P) by exact (proj1 (proj2 judg_cof_le) _ _ _ HP _ (fun _ (H : In _ []) => match H with end)).
  pose proof (ty_eq_dim _ _ _ _ Hrr _ HPs) as EX.
  assert (E1 : tm_eq psi Delta b0 (tm_dsubst1 r (plam (tm_dshift a0))) X').
  { refine (E_conv _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Eb0 _ _) EX).
    intros x [<- | []]; exact (entails_and_r _ _ _ (entails_head _ _)). }
  refine (E_trans _ _ _ _ _ _ E1 _).
  destruct (wf_id_inv _ _ _ _ _ HW) as (HA & H0 & H1).
  pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ E1)) as Hr.
  unfold tm_dsubst1, ty_dsubst1 in *; rewrite !NbeSemIdJRead.tm_dsubst_plam_const in *; rewrite NbeSemIdJRead.ty_dsubst_tpath_shift in *.
  apply (E_plam _ _ _ _ _ _ _ Hr).
  pose proof (tm_eq_dim _ _ _ _ Hrr _ _ (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H0 (cshift_ctx psi) (fun _ (H : In _ []) => match H with end))) as E0.
  pose proof (E_conv _ _ _ _ _ _ E0 (ty_eq_dim _ _ _ _ Hrr _ (proj1 (proj2 judg_cof_le) _ _ _ HA (cshift_ctx psi) (fun _ (H : In _ []) => match H with end)))) as E0'.
  exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E0' dshift).
Qed.

(** On the whole of [com_id]'s cofibration, the composition of the paths is constant. *)
Lemma com_id_const : tm_eq [cor (cand a (csubst1 r' (tcof c Cs))) (cand (ceq r r') cb)] Delta
  (com P r r' a (tsys p Cs) b0) refl' X'.
Proof.
  set (cf := cor (cand a (csubst1 r' (tcof c Cs))) (cand (ceq r r') cb)).
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ com_id_const_tube (cand a (csubst1 r' (tcof c Cs)) :: [cf])
    (cof_le_head _ _)) as E1.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ com_id_const_base (cand (ceq r r') cb :: [cf])
    (cof_le_head _ _)) as E2.
  pose proof (wf_ty_dsubst1 [] Delta I r' HW) as HWr.
  pose proof (Hk [cf] _ _ Hcom) as Hc.
  unfold ty_dsubst1, tm_dsubst1 in *; rewrite ?NbeSemIdJRead.ty_dsubst_tpath_shift, ?NbeSemIdJRead.tm_dsubst_plam_const in *; cbn [ty_dsubst] in *.
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HWr [cf] (fun _ (H : In _ []) => match H with end)) as HWc.
  destruct (wf_id_inv _ _ _ _ _ HWc) as (HA & H0 & H1).
  assert (Hends : tm_eq [cf] Delta (tm_dsubst (dscons r' dvar) a0) (tm_dsubst (dscons r' dvar) a1) (ty_dsubst (dscons r' dvar) A)).
  { apply (tm_eq_or _ _ _ _ _ _ _ (entails_head _ _) HA H0 H1).
    - exact (const_path_ends _ _ _ _ _ HWr _ (fun _ (H : In _ []) => match H with end) (proj2 (tm_eq_has_ty _ _ _ _ _ E1))).
    - exact (const_path_ends _ _ _ _ _ HWr _ (fun _ (H : In _ []) => match H with end) (proj2 (tm_eq_has_ty _ _ _ _ _ E2))). }
  exact (tm_eq_or _ _ _ _ _ _ _ (entails_head _ _) (wf_id_path _ _ _ _ _ HWr _ (fun _ (H : In _ []) => match H with end)) Hc
    (const_path_typed _ _ _ _ _ HWr _ (fun _ (H : In _ []) => match H with end) Hends) E1 E2).
Qed.

(** [com_id] of the joined pair is typed. *)
Lemma com_id_typed : has_ty [] Delta (com_id A a0 a1 r r' a (tcof c Cs) (tsys p Cs) cb b0) (ty_dsubst1 r' I).
Proof.
  pose proof com_id_const as E.
  pose proof (wf_ty_dsubst1 [] Delta I r' HW) as HWr.
  pose proof (Hk [] _ _ Hcom) as Hc.
  unfold com_id, ty_dsubst1, tm_dsubst1 in *; rewrite ?NbeSemIdJRead.ty_dsubst_tpath_shift, ?NbeSemIdJRead.tm_dsubst_plam_const in *; cbn [ty_dsubst] in *.
  exact (T_idpair _ _ _ _ _ _ _ HWr Hc E).
Qed.

(** A composition at an identity type whose tube is a pair at every consistent clause of its
    cofibration and whose base is a pair is [com_id] of the joined pair and the base. *)
Theorem com_id_pair : kan_ok [] Delta P r r' a (tsys p Cs) b0 /\
  tm_eq [] Delta (com I r r' a t b) (com_id A a0 a1 r r' a (tcof c Cs) (tsys p Cs) cb b0) (ty_dsubst1 r' I) /\
  tm_eq [cor (cand a (csubst1 r' (tcof c Cs))) (cand (ceq r r') cb)] Delta
    (com P r r' a (tsys p Cs) b0) (tm_dsubst1 r' (plam (tm_dshift a0))) (ty_dsubst1 r' P).
Proof.
  split; [exact com_id_tube | split; [| exact com_id_const]].
  pose proof (idpair_join _ _ _ _ _ _ _ _ _ HI1 Hent Htt Hcl Hov) as Et.
  exact (E_com_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ HK) com_id_typed Et Eb).
Qed.

End Com.
