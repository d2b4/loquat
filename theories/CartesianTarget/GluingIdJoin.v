(** A term of an identity type in C5 that is a pair at every consistent
    clause of a normal form is one pair, for the gluing of a composition
    at an identity type (part (n5d5c6c2) of C5's Norm,
    docs/plans/c5-norm.md). An element of an identity type has no
    projections, so where the pairs agree on the overlaps of two clauses,
    their paths are joined by [tsplit] ([tsys], GluingClauseSys.v),
    constant under the disjunction of each clause's cofibration under the
    clause ([tcof], [tsys_id_const]), and the term is the pair of the two
    ([idpair_join]). A constant path makes its ends equal and is typed
    where they are ([const_path_ends], [const_path_typed]).

    Source: Written here, following C5's GluingComSumEq.v, whose
    [tm_eq_inj_proj] makes a term equal to an injection the injection of
    its projection, with the system of the paths in place of the
    projection. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Clauses.
From Loquat.CartesianTarget Require Import NfOfClauses GluingClauseSys Presupposition.

(** * The joined pair *)

(** At hypotheses [φ] that entail the disjunction of the clauses [Cs], a
    term [u] of an identity type that is the pair of [c C] and [p C] under
    each consistent clause [C], the pairs agreeing on the overlaps of two
    clauses, is the pair of the joined cofibration and the system of the
    paths. *)
Section Join.
Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 u : tm)
  (c : list Normal.eqn -> cof) (p : list Normal.eqn -> tm) (Cs : list (list Normal.eqn)).
Local Notation P := (TPath (ty_dshift A) a0 a1).
Local Notation I := (TId A a0 a1).
Hypotheses (HI : wf_ty phi Gamma I) (Hc : entails phi (dnf Cs)) (Hu : has_ty phi Gamma u I).
Hypothesis Hcl : forall C, In C Cs -> clause_ok C = true ->
  tm_eq (conj C :: phi) Gamma u (idpair (c C) (p C)) I /\ has_ty (conj C :: phi) Gamma (p C) P /\
  tm_eq (c C :: conj C :: phi) Gamma (p C) (plam (tm_dshift a0)) P.
Hypothesis Hov : forall C C', In C Cs -> In C' Cs -> clause_ok C = true -> clause_ok C' = true ->
  tm_eq (conj C' :: conj C :: phi) Gamma (p C) (p C') P /\ entails (c C :: conj C' :: conj C :: phi) (c C').

Let Hparts := wf_id_inv _ _ _ _ _ HI.

Lemma wf_id_path psi : cof_le psi phi -> wf_ty psi Gamma P.
Proof.
  intros H; destruct Hparts as (HA & H0 & H1).
  apply W_path; [exact (wf_ty_dshift _ _ _ (proj1 (proj2 judg_cof_le) _ _ _ HA _ H)) | |]; rewrite ty_dsubst1_shift;
    [exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H0 _ H) | exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H1 _ H)].
Qed.

(** A constant path from [a0] to [a1] makes them equal, and their equality types it. *)
Lemma const_path_ends psi : cof_le psi phi -> has_ty psi Gamma (plam (tm_dshift a0)) P -> tm_eq psi Gamma a0 a1 A.
Proof.
  intros Hle H; destruct Hparts as (HA & H0 & H1).
  pose proof (has_ty_dshift _ _ _ _ (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H0 _ Hle)) as H0'.
  pose proof (E_papp1 _ _ _ _ _ _ H) as E1; pose proof (E_path_beta _ _ _ _ _ _ d1 H) as E2.
  specialize (E2 H0'); rewrite ty_dsubst1_shift in E1, E2; rewrite tm_dsubst1_shift in E2.
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E2) E1).
Qed.

Lemma const_path_typed psi : cof_le psi phi -> tm_eq psi Gamma a0 a1 A -> has_ty psi Gamma (plam (tm_dshift a0)) P.
Proof.
  intros H E; destruct Hparts as (HA & H0 & H1).
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H0 _ H) as H0'.
  apply T_plam; [exact (wf_ty_dshift _ _ _ (proj1 (proj2 judg_cof_le) _ _ _ HA _ H)) | exact (has_ty_dshift _ _ _ _ H0') | |];
    rewrite tm_dsubst1_shift, ty_dsubst1_shift; [exact (Typing.E_refl _ _ _ _ H0') | exact E].
Qed.

Lemma tsys_id psi : cof_le psi phi -> entails psi (dnf Cs) ->
  has_ty psi Gamma (tsys p Cs) P /\
  (forall C, In C Cs -> clause_ok C = true -> tm_eq (conj C :: psi) Gamma (tsys p Cs) (p C) P).
Proof.
  apply (tsys_typed phi Gamma P p (wf_id_path _ (cof_le_incl _ _ (incl_refl _))) Cs).
  - intros C HC Hok; exact (proj1 (proj2 (Hcl C HC Hok))).
  - intros C C' HC HC' Hok Hok'; exact (proj1 (Hov C C' HC HC' Hok Hok')).
Qed.

(** The joined path is constant under the joined cofibration. *)
Lemma tsys_id_const : tm_eq (tcof c Cs :: phi) Gamma (tsys p Cs) (plam (tm_dshift a0)) P.
Proof.
  assert (Hle : cof_le (tcof c Cs :: phi) phi) by apply cof_le_tl.
  assert (Hcl' : forall C, In C Cs -> clause_ok C = true -> tm_eq (c C :: conj C :: phi) Gamma (tsys p Cs) (plam (tm_dshift a0)) P).
  { intros C HC Hok.
    assert (H1 : cof_le (c C :: conj C :: phi) phi) by (intros x Hx; apply E_hyp; cbn; tauto).
    assert (H2 : cof_le (c C :: conj C :: phi) (conj C :: phi)) by apply cof_le_tl.
    pose proof (proj2 (tsys_id _ H1 (entails_le _ _ _ (entails_dnf_in C Cs phi HC) H2)) C HC Hok) as E.
    refine (E_trans _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E _ _) (proj2 (proj2 (Hcl C HC Hok)))).
    intros x [<- | Hx]; apply E_hyp; cbn; tauto. }
  destruct Hparts as (HA & H0 & H1).
  assert (E : tm_eq (tcof c Cs :: phi) Gamma a0 a1 A).
  { apply tcof_tm_eq; [| exact (proj1 (proj2 judg_cof_le) _ _ _ HA _ Hle)
      | exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H0 _ Hle) | exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H1 _ Hle)].
    intros C HC Hok; exact (const_path_ends (c C :: conj C :: phi) ltac:(intros x Hx; apply E_hyp; cbn; tauto) (proj2 (tm_eq_has_ty _ _ _ _ _ (Hcl' C HC Hok)))). }
  apply tcof_tm_eq; [exact Hcl' | exact (wf_id_path _ Hle) | | exact (const_path_typed _ Hle E)].
  exact (proj1 (tsys_id _ Hle (entails_le _ _ _ Hc Hle))).
Qed.

Lemma idpair_join_typed : has_ty phi Gamma (idpair (tcof c Cs) (tsys p Cs)) I.
Proof.
  exact (T_idpair _ _ _ _ _ _ _ HI (proj1 (tsys_id _ (cof_le_incl _ _ (incl_refl _)) Hc)) tsys_id_const).
Qed.

(** A term that is a pair at every consistent clause is the pair of the joined cofibration and path. *)
Theorem idpair_join : tm_eq phi Gamma u (idpair (tcof c Cs) (tsys p Cs)) I.
Proof.
  apply (tm_eq_dnf Cs); [| exact Hc | exact HI | exact Hu | exact idpair_join_typed].
  intros C HC.
  assert (Hle : cof_le (conj C :: phi) phi) by apply cof_le_tl.
  destruct (clause_ok C) eqn:Hok.
  2: { apply tm_eq_absurd2; [exact (clause_absurd_hyp C phi Hok) | exact (has_ty_cof_weaken _ _ _ _ _ Hu)
         | exact (has_ty_cof_weaken _ _ _ _ _ idpair_join_typed)]. }
  destruct (Hcl C HC Hok) as (Eu & Hp & Ep).
  refine (E_trans _ _ _ _ _ _ Eu _).
  apply E_idpair.
  - exact (T_idpair _ _ _ _ _ _ _ (proj1 (proj2 judg_cof_le) _ _ _ HI _ Hle) Hp Ep).
  - split.
    + apply (tcof_intro c Cs _ C HC Hok); [apply E_hyp; cbn; tauto | apply entails_head].
    + apply tcof_cases; intros C' HC' Hok'.
      apply (entails_le _ _ _ (proj2 (Hov C' C HC' HC Hok' Hok))); intros x Hx; apply E_hyp; cbn in *; tauto.
  - exact (E_sym _ _ _ _ _ (proj2 (tsys_id _ (cof_le_incl _ _ (incl_refl _)) Hc) C HC Hok)).
  - exact Ep.
Qed.
End Join.
