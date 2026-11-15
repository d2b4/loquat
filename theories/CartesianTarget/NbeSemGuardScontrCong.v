(** [sgen_line] and [scontr_path] in the guarded judgments of C5's
    completeness model (NbeSemGuard.v), congruent in the type, ends,
    cofibration and path: two pairs' data (NbeSemGuardSdata.v's
    [cgsdata]), their cofibrations equal and their paths related at
    every substitution of dimensions ([cgsrel]), and their types a
    pair that the motive of a type equality relates (NbeKanPair.v's
    [ckp]), give related lines,
    pairs in the singleton type and paths [scontr_path], as the
    congruence of [J] (E_idJ) needs at two pairs (NbeSemGuardIdJ.v's
    [cgv_scontr_path_cong] at every substitution of dimensions). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardSgen.v and
    NbeSemGuardScontr.v, whose reflexive lemmas the proofs reuse; the
    tubes are related case by case, by their readings where each of
    their cofibrations holds.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanLineEq NbeSemGuardId NbeSemGuardSigma ScontrTyping NbeKanValidDsubst
  NbeKanPair.
From Loquat.CartesianTarget Require Export NbeSemGuardScontr.
Import ListNotations.

(** * Two pairs' data, related *)

(** The cofibrations are equal and the paths related at every
    substitution of dimensions, at the left pair's type. *)
Definition cgsrel phi Gamma PT cg kg A a0 a1 (a a' : cof) (p p' : tm) : Prop :=
  cof_eq phi a a' /\ cgv_eq phi Gamma PT cg kg p p' (TPath (ty_dshift A) a0 a1).

Lemma cgsrel_dsubst zeta phi Gamma PT cg kg A a0 a1 a a' p p' :
  cgsrel phi Gamma PT cg kg A a0 a1 a a' p p' ->
  cgsrel (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta PT) (csubst zeta cg)
    (tm_dsubst zeta kg) (ty_dsubst zeta A) (tm_dsubst zeta a0) (tm_dsubst zeta a1)
    (csubst zeta a) (csubst zeta a') (tm_dsubst zeta p) (tm_dsubst zeta p').
Proof.
  intros ((Ha & Ha') & Hp).
  assert (EP : ty_dsubst zeta (TPath (ty_dshift A) a0 a1)
    = TPath (ty_dshift (ty_dsubst zeta A)) (tm_dsubst zeta a0) (tm_dsubst zeta a1))
    by (cbn [ty_dsubst]; now rewrite ty_dsubst_up_shift).
  pose proof (cgv_dsubst zeta _ _ _ _ _ _ _ _ Hp) as Hp'; rewrite EP in Hp'.
  exact (Logic.conj (Logic.conj (entails_subst _ _ Ha zeta) (entails_subst _ _ Ha' zeta)) Hp').
Qed.

Lemma cgsrel_shift phi Gamma PT cg kg A a0 a1 a a' p p' :
  cgsrel phi Gamma PT cg kg A a0 a1 a a' p p' ->
  cgsrel (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (ty_dshift A) (tm_dshift a0) (tm_dshift a1) (cshift a) (cshift a') (tm_dshift p) (tm_dshift p').
Proof. exact (cgsrel_dsubst dshift phi Gamma PT cg kg A a0 a1 a a' p p'). Qed.

Lemma cgsrel_le psi phi Gamma PT cg kg A a0 a1 a a' p p' : cof_le psi phi ->
  cgsrel phi Gamma PT cg kg A a0 a1 a a' p p' -> cgsrel psi Gamma PT cg kg A a0 a1 a a' p p'.
Proof.
  intros Hi ((Ha & Ha') & Hp).
  exact (Logic.conj (Logic.conj (entails_le _ _ _ Ha (cof_le_cons _ _ a Hi))
    (entails_le _ _ _ Ha' (cof_le_cons _ _ a' Hi))) (cgv_le _ _ _ _ _ _ _ _ _ Hi Hp)).
Qed.

(** A pair's data related to itself. *)
Lemma cgsrel_refl phi Gamma PT cg kg A a0 a1 a p :
  cgsdata phi Gamma PT cg kg A a0 a1 a p -> cgsrel phi Gamma PT cg kg A a0 a1 a a p p.
Proof. intros D; split; [split; apply E_hyp; now left | exact (proj1 (proj2 (proj2 D)))]. Qed.

(** A disjunction with equal right sides. *)
Lemma cof_eq_or phi b a a' : cof_eq phi a a' -> cof_eq phi (cor b a) (cor b a').
Proof.
  assert (H : forall c c', entails (c :: phi) c' -> entails (cor b c :: phi) (cor b c')).
  { intros c c' Hc; apply (E_or_elim _ b c); [apply E_or_l, E_hyp; now left | | apply E_hyp; now left].
    apply E_or_r; refine (entails_le _ _ _ Hc _); apply cof_le_cons, cof_le_tl. }
  intros (Ha & Ha'); exact (Logic.conj (H _ _ Ha) (H _ _ Ha')).
Qed.

(** * The tubes and the lines *)

Section Tube.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A A' : ty) (a0 a1 a0' a1' : tm) (a a' : cof) (p p' : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis D' : cgsdata phi Gamma PT cg kg A' a0' a1' a' p'.
Hypothesis R : cgsrel phi Gamma PT cg kg A a0 a1 a a' p p'.
Hypothesis HA : cgsem_ty_eq phi Gamma PT cg kg A A'.

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).
Local Notation tube_at a p x y :=
  (tsplit (ceq x d0) (papp p d1) (cor (ceq x d1) a) (tsplit (ceq x d1) (papp p y) a (papp p d1))).

(** A reading of both tubes where a cofibration holds relates them. *)
Lemma cgsem_sgen_tube_case psi x y r : cof_le psi phi ->
  J psi (tube_at a p x y) (papp p r) A -> J psi (tube_at a' p' x y) (papp p' r) A' ->
  J psi (tube_at a p x y) (tube_at a' p' x y) A.
Proof.
  intros Hi H H'.
  pose proof (cgsem_papp _ _ _ _ _ _ _ _ _ _ r r (cgv_at _ _ _ _ _ _ _ _ (proj2 R))
    (CartesianInterval_Conj.Entailment.E_refl _ _)) as P; rewrite ty_dsubst1_shift in P.
  refine (cgsem_tm_trans _ _ _ _ _ _ _ _ _ H (cgsem_tm_trans _ _ _ _ _ _ _ _ _
    (cgsem_tm_le _ _ _ _ _ _ _ _ _ Hi P) (cgsem_tm_sym _ _ _ _ _ _ _ _ _))).
  exact (cgsem_tm_conv _ _ _ _ _ _ _ _ _ H' (cgsem_ty_le _ _ _ _ _ _ _ _ Hi (cgsem_ty_sym _ _ _ _ _ _ _ HA))).
Qed.

Lemma cgsem_sgen_tube_cong psi x y : cof_le psi phi ->
  entails psi (cor (ceq x d0) (cor (ceq x d1) a)) -> J psi (tube_at a p x y) (tube_at a' p' x y) A.
Proof.
  intros Hi Hc.
  assert (L : forall c psi', cof_le psi' psi -> cof_le (c :: psi') phi)
    by (intros c psi' H; exact (cgsem_le_cons _ _ _ (fun z Hz => entails_le _ _ _ (Hi z Hz) H))).
  assert (Hl : forall c psi', entails (c :: psi') c) by (intros c psi'; apply E_hyp; now left).
  apply (cgsem_tm_or _ _ _ _ _ _ (ceq x d0) (cor (ceq x d1) a) _ _ Hc
    (cgsem_ty_le _ _ _ _ _ _ _ _ Hi (cgsdata_ty _ _ _ _ _ _ _ _ _ _ D))).
  - pose proof (L (ceq x d0) psi (fun z Hz => E_hyp _ _ Hz)) as Li.
    exact (cgsem_sgen_tube_case _ x y d1 Li
      (cgsem_sgen_tube_x0 _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Li D) x y (Hl _ _))
      (cgsem_sgen_tube_x0 _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Li D') x y (Hl _ _))).
  - pose proof (L (cor (ceq x d1) a) psi (fun z Hz => E_hyp _ _ Hz)) as Li.
    apply (cgsem_tm_or _ _ _ _ _ _ (ceq x d1) a _ _ (Hl _ _)
      (cgsem_ty_le _ _ _ _ _ _ _ _ Li (cgsdata_ty _ _ _ _ _ _ _ _ _ _ D))).
    + pose proof (L (ceq x d1) (cor (ceq x d1) a :: psi) (fun z Hz => E_hyp _ _ (in_cons _ _ _ Hz))) as Lj.
      exact (cgsem_sgen_tube_case _ x y y Lj
        (cgsem_sgen_tube_x1 _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Lj D) x y (Hl _ _))
        (cgsem_sgen_tube_x1 _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Lj D') x y (Hl _ _))).
    + pose proof (L a (cor (ceq x d1) a :: psi) (fun z Hz => E_hyp _ _ (in_cons _ _ _ Hz))) as Lj.
      pose proof (entails_le _ _ _ (proj1 (proj1 R)) (cof_le_cons _ _ a Li)) as Ha'.
      exact (cgsem_sgen_tube_case _ x y d1 Lj
        (cgsem_sgen_tube_cof _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Lj D) x y (Hl _ _))
        (cgsem_sgen_tube_cof _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Lj D') x y Ha')).
Qed.

End Tube.

Section Line.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A A' : ty) (a0 a1 a0' a1' : tm) (a a' : cof) (p p' : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis D' : cgsdata phi Gamma PT cg kg A' a0' a1' a' p'.
Hypothesis R : cgsrel phi Gamma PT cg kg A a0 a1 a a' p p'.
Hypothesis K : ckp phi (PT :: Gamma) A A'.

Theorem cgsem_sgen_line_cong x y :
  cgsem_tm_eq phi Gamma PT cg kg (sgen_line A x y a p) (sgen_line A' x y a' p') A.
Proof.
  pose proof (ckp_dshift _ _ _ _ K) as K1.
  pose proof (cof_eq_or _ (ceq x d0) _ _ (cof_eq_or _ (ceq x d1) _ _ (proj1 R))) as Hc.
  pose proof (cgsem_sgen_tube_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D) (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D')
    (cgsrel_shift _ _ _ _ _ _ _ _ _ _ _ _ R) (cgsem_ty_of _ _ _ _ _ _ _ (ckp_eq _ _ _ _ K1))
    _ (dshift_dim x) (dvar 0) (cof_le_tl _ _) (E_hyp _ _ (in_eq _ _))) as Ht.
  pose proof (cgsem_papp _ _ _ _ _ _ _ _ _ _ d1 d1 (cgv_at _ _ _ _ _ _ _ _ (proj2 R))
    (CartesianInterval_Conj.Entailment.E_refl _ _)) as Hb.
  pose proof (cgsem_com_cong _ _ _ _ _ _ _ d1 d1 y y _ _ _ _ _ _ (ckp_csv _ _ _ _ K1)
    (proj1 (proj2 K1)) (cgsem_sgen_tube1_at _ _ _ _ _ _ _ _ _ _ D x)
    (CartesianInterval_Conj.Entailment.E_refl _ _) (CartesianInterval_Conj.Entailment.E_refl _ _)
    (proj1 Hc) (proj2 Hc) Ht Hb) as E.
  rewrite ty_dsubst1_shift in E; exact E.
Qed.

End Line.

(** * The pair at [r] and the path in the singleton type *)

Section Pair.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A A' : ty) (a0 a1 a0' a1' : tm) (a a' : cof) (p p' : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis D' : cgsdata phi Gamma PT cg kg A' a0' a1' a' p'.
Hypothesis R : cgsrel phi Gamma PT cg kg A a0 a1 a a' p p'.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckp phi (PT :: Gamma) A A'.
Hypothesis Ha1 : csem_has_ty phi (PT :: Gamma) a1 A.

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).
Local Notation line A a p r := (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p)).

Lemma cgsem_sgen_plam_cong r :
  J phi (plam (line A a p r)) (plam (line A' a' p' r)) (TPath (ty_dshift A) (sgen_line A r d0 a p) a1).
Proof.
  apply cgsem_plam_cong; [exact (cgsem_sgen_plam _ _ _ _ _ _ _ _ _ _ D HU (ckp_l _ _ _ _ K) r) |].
  exact (cgsem_sgen_line_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D) (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D')
    (cgsrel_shift _ _ _ _ _ _ _ _ _ _ _ _ R) (ckp_dshift _ _ _ _ K) (dshift_dim r) (dvar 0)).
Qed.

Lemma cgsem_sgen_pair_cong r :
  J phi (pair (sgen_line A r d0 a p) (idpair (cor (ceq r d0) a) (plam (line A a p r))))
    (pair (sgen_line A' r d0 a' p') (idpair (cor (ceq r d0) a') (plam (line A' a' p' r))))
    (singleton A a1).
Proof.
  pose proof (ckp_l _ _ _ _ K) as KA.
  apply cgsem_pair_singleton; [exact (ckv_eq _ _ _ _ KA) | exact Ha1
    | exact (cgsem_sgen_line_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D D' R K r d0) |].
  apply cgsem_idpair; [exact (cgsem_sgen_tid _ _ _ _ _ _ _ _ _ _ D HU KA r)
    | exact (cof_eq_or _ _ _ _ (proj1 R)) | exact (cgsem_sgen_plam_cong r)
    | exact (cgsem_sgen_plam_eq _ _ _ _ _ _ _ _ _ _ D HU KA r)].
Qed.

End Pair.

Section Path.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A A' : ty) (a0 a1 a0' a1' : tm) (a a' : cof) (p p' : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis D' : cgsdata phi Gamma PT cg kg A' a0' a1' a' p'.
Hypothesis R : cgsrel phi Gamma PT cg kg A a0 a1 a a' p p'.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckp phi (PT :: Gamma) A A'.
Hypothesis Ha1 : csem_has_ty phi (PT :: Gamma) a1 A.
Hypothesis Ha1s : csem_has_ty (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) (tm_dshift a1) (ty_dshift A).

Theorem cgsem_scontr_path_cong :
  cgsem_tm_eq phi Gamma PT cg kg (scontr_path A a p) (scontr_path A' a' p')
    (TPath (ty_dshift (singleton A a1)) (pair a1 (trefl a1)) (pair a0 (idpair a p))).
Proof.
  unfold scontr_path; apply cgsem_plam_cong;
    [exact (cgsem_scontr_path _ _ _ _ _ _ _ _ _ _ D HU (ckp_l _ _ _ _ K) Ha1 Ha1s) |].
  change (ty_dshift (singleton A a1)) with (ty_dsubst dshift (singleton A a1)).
  rewrite ty_dsubst_singleton, !tm_dsubst1_scontr_line.
  exact (cgsem_sgen_pair_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D) (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D')
    (cgsrel_shift _ _ _ _ _ _ _ _ _ _ _ _ R) HU (ckp_dshift _ _ _ _ K) Ha1s (dvar 0)).
Qed.

End Path.

(** * Examples *)

(** The constant path at [true] related to itself. *)
Example cgsrel_refl_true :
  cgsrel [] [] TBool ctop ttrue TBool ttrue ttrue ctop ctop (plam ttrue) (plam ttrue).
Proof.
  split; [split; apply E_hyp; now left |].
  exact (proj1 (proj2 (proj2 cgsdata_refl_true))).
Qed.
