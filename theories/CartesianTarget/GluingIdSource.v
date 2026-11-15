(** The paths of a composition's tube at an identity type in C5's gluing
    family, at the source, equal the base's path on the cofibration, for
    part (n5d5c6c2) of C5's Norm (docs/plans/c5-norm.md). Given at each
    consistent clause [C] of the cofibration a pair of the tube, as
    GluingIdClausePairs.v's [gip_clauses] gives them, and the base's pair,
    as GluingIdPart.v's [gip_base] gives it, the path of [C]'s pair at the
    source equals the base's path under [C] at the source
    ([gis_source]), as GluingComIdClauses.v's [com_id_pair_clauses] asks.
    That instance of [C] is one clause ([gis_conj]), so it suffices to
    compare the two at its unifier ([tm_eq_clauses]). There the stage
    consed to the source factors through [C]'s unifier, so the pair's
    path, moved there, is glued to the path of the tube at the source
    (GluingIdOverlap.v's [gio_gl]); the base's path, moved there, is
    glued to the path of the base ([gis_gl_base]); and the tube at the
    source and the base are related in the completeness model
    ([gp_model]), so their paths read back alike ([cper_crb], [gl_reify],
    [nf_of_unique]).

    Source: Written here, following C5's GluingIdOverlap.v
    ([gio_overlap]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingIdOverlap.
From Loquat.CartesianTarget Require Import NbeSemIdJRead GluingReflect NfOfUnique NbeIdPart GluingClauseSys
  GluingComIdClauses GluingIdJoin Presupposition.
Import ListNotations.

(** The instance of a clause at a point is a clause. *)
Definition clause_at (x : dim) (C : list Normal.eqn) : list Normal.eqn :=
  map (fun e => (dsubst (dscons x dvar) (Datatypes.fst e), dsubst (dscons x dvar) (Datatypes.snd e))) C.

Lemma gis_conj x C : csubst1 x (conj C) = conj (clause_at x C).
Proof. induction C as [| e C IH]; [reflexivity | cbn; exact (f_equal (cand _) IH)]. Qed.

Section Source.
Variables (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TId A a0 a1) rho delta Delta A' r r' a t b T Bm).
Variables (L : ty) (e0 e1 : tm).
Hypothesis (QL : ty_eq [] (dshift_ctx Delta) A' (TId L e0 e1)).

Local Notation Y := (TPath (ty_dshift A) a0 a1).
Local Notation X := (TPath (ty_dshift L) e0 e1).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).
Local Notation W th := (dctx th (dshift_ctx Delta)).
Local Notation Cs := (stuck_clauses (csubst delta a)).
Local Notation sC C := (NbeStageCases.face_stage C dvar).
Local Notation tc C := (ctube T rho delta (sC C) (face_mgu C 0)).
Local Notation q := (dsubst delta r).

Let GS s : cereg (Es s) := cereg_shift s _ G.

Variables (c : list Normal.eqn -> cof) (p : list Normal.eqn -> tm).
Hypothesis Hcp : forall C, In C Cs -> clause_ok C = true ->
  (exists cf', cidp (tc C) cf' /\ entails [c C] cf' /\ entails [cf'] (c C)) /\
  has_ty [] (W (face_mgu C)) (p C) (ty_dsubst (face_mgu C) X) /\
  tm_eq [] (W (face_mgu C)) (tm_dsubst (face_mgu C) t) (idpair (c C) (p C)) (ty_dsubst (face_mgu C) (TId L e0 e1)) /\
  tm_eq [c C] (W (face_mgu C)) (p C) (tm_dsubst (face_mgu C) (plam (tm_dshift e0))) (ty_dsubst (face_mgu C) X) /\
  gl l Y (Es (sC C)) (Dp (sC C) (face_mgu C 0)) (W (face_mgu C)) (ty_dsubst (face_mgu C) X) (p C) (cidpath (tc C)).

Variables (cb : cof) (b0 : tm).
Hypotheses (Eb : tm_eq [] Delta b (idpair cb b0) (ty_dsubst1 q (TId L e0 e1)))
  (Gb : gl l Y (Es dvar) (Dp dvar q) Delta (ty_dsubst1 q X) b0 (cidpath (ceval Bm rho delta))).

(** The base's path is tied to the base's pair's path. *)
Lemma gis_btie : gtie Delta (ty_dsubst1 q X) b0 (cidpath (ceval Bm rho delta)).
Proof.
  pose proof (ty_eq_dsubst (dscons q dvar) _ _ _ QL) as Q; rewrite dctx_dscons_dshift, dctx_id in Q.
  pose proof (gtie_idpath _ _ _ _ _ _ _ _ _ Q Eb (creg_eval _ _ _ G) (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as R.
  unfold ty_dsubst1; rewrite ty_dsubst_tpath_shift; exact R.
Qed.

(** The base's path, at a stage [th] and at the source there. *)
Lemma gis_gl_base th : gl l Y (Es th) (Dp th (dsubst th q)) (dctx th Delta) (ty_dsubst th (ty_dsubst1 q X))
  (tm_dsubst th b0) (cidpath (comp_shift th (ceval Bm rho delta))).
Proof.
  pose proof (creg_eval Bm rho delta G) as Rb.
  pose proof (gl_dsubst _ th _ _ _ _ _ _ _ (GS dvar) (creg_idpath _ Rb) Gb) as K.
  refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (GS _)) (GS th) _ _ (creg_idpath _ (creg_shift _ _ Rb))
    (comp_eq_refl _) K).
  - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G (fun _ => eq_refl))).
  - intros [| i]; [reflexivity |]; unfold dcomp; cbn; now rewrite dsubst_id.
Qed.

(** A stage satisfying the instance of a clause at the source, consed
    to the source there, satisfies the clause. *)
Lemma gis_sat th C : sat_conj th (clause_at q C) -> sat_conj (dscons (dsubst th q) th) C.
Proof.
  intros Hs e He.
  pose proof (proj1 (Semantics.sat_csubst th (dscons q dvar) (eqc e)) (Hs _ (in_map _ _ _ He))) as K.
  refine (proj1 (Semantics.sat_ext _ _ _ _) K); intros [| n]; reflexivity.
Qed.

Section At.
Variables (C : list Normal.eqn) (HC : In C Cs) (Hok : clause_ok C = true).

(** At a stage whose instance at the source satisfies the clause. *)
Lemma gis_at th : sat_conj (dscons (dsubst th q) th) C ->
  tm_eq [] (dctx th Delta) (tm_dsubst th (tm_dsubst1 q (p C))) (tm_dsubst th b0) (ty_dsubst th (ty_dsubst1 q X)).
Proof.
  intros Sc; pose (s := dscons (dsubst th q) th).
  assert (Fac : forall n, dsubst s (face_mgu C n) = s n) by (intros n; exact (face_mgu_factor C s (dvar n) Hok Sc)).
  assert (Fs : forall i, s (S i) = th i) by reflexivity.
  destruct (gio_cof l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 c p Hcp C s th _ Fac Fs eq_refl HC Hok)
    as (cf & HA & _).
  pose proof (gio_sat_j delta a C s th _ Fac Fs eq_refl HC Hok) as Sa.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & _ & _ & PB).
  assert (Eq : dsubst (dcomp th delta) r = dsubst th q) by (symmetry; exact (dsubst_comp _ _ _)).
  pose proof (PB th Sa) as M; rewrite Eq in M.
  destruct (cper_id_path _ _ _ _ _ _ _ _ (GS th) M HA) as (_ & Pc).
  pose proof Pc as (l0 & R & D0 & _).
  destruct (cper_crb l0 _ _ _ _ _ _ _ _ (GS th) (GS th) (ex_intro _ R D0) Pc) as (n & R1 & R2).
  pose proof (gl_reify _ _ _ _ _ _ _ _ _ (GS th)
    (gio_gl l A a0 a1 rho delta Delta a t T G L e0 e1 c p Hcp C s th _ Fac Fs eq_refl HC Hok)
    (gio_gtie l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 QL c p Hcp C s th _ Fac Fs eq_refl HC Hok)
    (cper_refl _ _ _ _ _ (GS th) Pc) R1) as N1.
  pose proof (gl_reify _ _ _ _ _ _ _ _ _ (GS th) (gis_gl_base th)
    (gtie_dsubst th _ _ _ _ (creg_idpath _ (creg_eval Bm rho delta G)) gis_btie)
    (cper_refl _ _ _ _ _ (GS th) (cper_sym _ _ _ _ _ (GS th) Pc)) R2) as N2.
  assert (Es0 : forall k, dsubst th (dscons q dvar k) = s k) by (intros [| k]; reflexivity).
  unfold ty_dsubst1, tm_dsubst1 in *.
  rewrite (proj1 dsubst_comp_all), (proj1 dsubst_ext_all X (fun k => dsubst th (dscons q dvar k)) s Es0) in N2 |- *.
  rewrite (proj2 dsubst_comp_all), (proj2 dsubst_ext_all (p C) (fun k => dsubst th (dscons q dvar k)) s Es0).
  change (dctx s (dshift_ctx Delta)) with (dctx (dscons (dsubst th q) th) (dshift_ctx Delta)) in N1.
  rewrite dctx_dscons_dshift in N1.
  exact (nf_of_unique _ _ _ _ _ N1 N2).
Qed.

(** The path of the clause's pair at the source equals the base's path
    under the clause at the source, and so under the cofibration too. *)
Theorem gis_source : tm_eq (csubst1 q (conj C) :: [csubst delta a]) Delta (tm_dsubst1 q (p C)) b0 (ty_dsubst1 q X).
Proof.
  assert (HX : wf_ty [conj C] (dshift_ctx Delta) X).
  { apply (wf_id_path [] _ L e0 e1 (proj2 (ty_eq_wf_ty _ _ _ _ QL))).
    apply cof_le_incl; intros z []. }
  assert (Hp : has_ty [conj C] (dshift_ctx Delta) (p C) X).
  { refine (lift_ty C [] _ Hok (wf_ty_wf_ctx _ _ _ HX) _ _ HX _).
    exact (proj1 (proj2 (Hcp C HC Hok))). }
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hp (dscons q dvar)) as Hq.
  cbn [map] in Hq; rewrite dshift_ctx_dsubst1 in Hq.
  refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) [csubst1 q (conj C)] _ _ _ _ _ _ _);
    [| refine (cof_le_incl _ _ _); intros z [<- | []]; now left].
  change (csubst (dscons q dvar) (conj C)) with (csubst1 q (conj C)) in Hq.
  rewrite gis_conj in Hq |- *.
  apply (tm_eq_clauses [clause_at q C]).
  - intros D [<- | []] HD; exact (gis_at _ (gis_sat _ _ (face_mgu_sat _ HD))).
  - exact (entails_dnf_in (clause_at q C) [clause_at q C] [] (in_eq _ _)).
  - exact Hq.
  - refine (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Gb) _ _).
    apply cof_le_incl; intros z [].
Qed.
End At.

End Source.
