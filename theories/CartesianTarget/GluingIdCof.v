(** The cofibration of a composition at an identity type in C5's
    gluing family, for part (n5d5c6c3d) of C5's Norm
    (docs/plans/c5-norm.md). Off a trivial direction and off its
    cofibration, where the base of a composition at [TId A a0 a1] reads
    a pair of the cofibration [cb'] and its tube at every consistent
    clause of the cofibration reads a pair, NbeComId.v's
    [rcof_com_id_pair] reads the composition as a pair of [vidcof]'s
    cofibration. Where [cb'] is equivalent to [cb] and the tube's
    cofibration at each clause [C] to [c C], that cofibration is
    equivalent to the joined one of [com_id] ([gid_cof]), which
    gid_tm's pair case asks of [gkan_id]'s composition: the two hold at
    the same stages ([gidc_sat]), by NbeIdLeft.v's [sat_vidcof] and
    [sat_tcof], and entailment is complete. The tube's cofibration at a
    clause is the one [vidcof] reads there ([gidc_tube], [gidc_pairs]).

    Source: Written here, following C5's NbeIdLeft.v ([sat_vidcof], the
    stages at which [vidcof] holds) and NbeKanIdLaws.v
    ([tube_clause_ridpair], the tube's pair at a clause where the
    composition reads it).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingIdOut NbeComId NbeIdLeft NbeIdLeftBack NbeIdJPair
  GluingClauseSys NbeStageCases.
Import ListNotations.

(** The joined cofibration holds where one of its clauses and that
    clause's cofibration hold. *)
Lemma sat_tcof (c : list Normal.eqn -> cof) Cs s : Semantics.sat s (tcof c Cs) <->
  exists C, In C Cs /\ clause_ok C = true /\ Semantics.sat s (conj C) /\ Semantics.sat s (c C).
Proof.
  induction Cs as [| C Cs IH]; cbn [tcof].
  - split; [intros H; cbn in H; discriminate H | intros (C & [] & _)].
  - destruct (clause_ok C) eqn:Ok; cbn [Semantics.sat].
    + split.
      * intros [(H1 & H2) | H]; [exists C; repeat split; auto; left; reflexivity |].
        destruct (proj1 IH H) as (C' & HC & O & H1 & H2); exists C'; repeat split; auto; right; exact HC.
      * intros (C' & [<- | HC] & O & H1 & H2); [left; split; assumption | right; apply IH; exists C'; auto].
    + rewrite IH; split; intros (C' & HC & O & H1 & H2).
      * exists C'; repeat split; auto; right; exact HC.
      * destruct HC as [<- | HC]; [congruence | exists C'; auto].
Qed.

Lemma sat_one x y s : entails [x] y -> Semantics.sat s x -> Semantics.sat s y.
Proof. intros E H; apply (Semantics.entails_sound _ _ E); intros z [<- | []]; exact H. Qed.

Section Cof.
Variables (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (r r' : dim) (a : cof) (T Bm : tm).
Hypothesis G : cereg rho.

Local Notation Cs := (stuck_clauses (csubst delta a)).
Local Notation sC C := (NbeStageCases.face_stage C dvar).
Local Notation tc C := (ctube T rho delta (sC C) (face_mgu C 0)).
Local Notation q := (dsubst delta r).
Local Notation q' := (dsubst delta r').
Local Notation cc := (ceval (com (TId A a0 a1) r r' a T Bm) rho delta).
Local Notation d := (dcomp dvar delta).
Local Notation Tc := (ceval T (cenv_shift dshift (cenv_shift dvar rho)) (dup d)).

Variables (c : list Normal.eqn -> cof) (cb cb' : cof).
Hypotheses (Hc : forall C, In C Cs -> clause_ok C = true ->
    exists cf', cidp (tc C) cf' /\ entails [c C] cf' /\ entails [cf'] (c C))
  (Hb : cidp (ceval Bm rho delta) cb') (Hb1 : entails [cb] cb') (Hb2 : entails [cb'] cb)
  (Er : q <> q') (Ea : decide [] (csubst delta a) = false).

Local Notation J := (cor (cand (csubst delta a) (csubst1 q' (tcof c Cs))) (cand (ceq q q') cb)).

Let RT : creg Tc := creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)).

Lemma gidc_d : csubst d a = csubst delta a.
Proof. apply CartesianInterval_Conj.Syntax.csubst_ext, dcomp_id_l. Qed.

(** The tube read at a clause's stage reads its pair, with its
    cofibration, at the stage at which the composition reads it. *)
Lemma gidc_tube C cf : cidp (tc C) cf -> cidp (comp_shift (face_mgu C) Tc) cf.
Proof.
  intros (n & p & Hn); unfold NbeStageCases.face_stage in Hn.
  pose proof (proj1 (com_tube_le n T rho delta dvar (face_mgu C) G)) as L1.
  rewrite Hn in L1; destruct (ridpair_le _ _ _ L1) as (w & Ew).
  assert (L2 : rle (eval n T (venv dshift (venv dvar (cat rho (S n)))) (dup d) (face_mgu C))
                 (Tc (S n) (face_mgu C))).
  { unfold ceval; apply (proj1 (fuel_mono n (S n) (le_S _ _ (le_n n)))); [apply env_le_refl | apply seq_refl]. }
  rewrite Ew in L2; destruct (ridpair_le _ _ _ L2) as (w2 & E2).
  pose proof ((proj2 RT) (S n) _ _ (seq_sym _ _ (dcomp_id_l (face_mgu C)))) as R.
  exists (S n); unfold comp_shift, vshift.
  destruct (Tc (S n) (dcomp dvar (face_mgu C))) eqn:E; rewrite E2 in R; cbn [rrel] in R; try contradiction.
  destruct R as (<- & _); eexists; reflexivity.
Qed.

Lemma gidc_csubst1 s x : Semantics.sat s (csubst1 q' x) <-> Semantics.sat (dscons (dsubst s q') s) x.
Proof. unfold csubst1; rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros [| n]; reflexivity. Qed.

(** A clause of the cofibration's normal form, at any dimension,
    entails the cofibration. *)
Lemma gidc_clause_sat s y C : In C Cs -> Semantics.sat (dscons y s) (conj C) ->
  Semantics.sat s (csubst delta a).
Proof.
  intros HC H; apply sat_conj_iff in H.
  assert (H1 : Semantics.sat (dscons y s) (cshift (ccanon (csubst delta a))))
    by (apply sat_nf; exists C; split; assumption).
  apply sat_cshift in H1.
  apply (sat_one _ _ _ (proj2 (ccanon_entails _ Ea))).
  refine (proj1 (Semantics.sat_ext _ _ _ _) H1); intros n; reflexivity.
Qed.

(** The tube's pairs at the clauses, at a fuel where it reads them all,
    with cofibrations equivalent to the clauses' cofibrations. *)
Lemma gidc_pairs M : clauses_forall Cs (Tc M) is_ridpair = true ->
  forall C, In C Cs -> clause_ok C = true -> exists c0 p0,
    Tc M (dcomp dvar (face_mgu C)) = RIdPair c0 p0 /\ entails [c C] c0 /\ entails [c0] (c C).
Proof.
  intros HM C HC Ok.
  pose proof (proj1 (forallb_forall _ _) HM C HC) as X; cbv beta in X; rewrite Ok in X.
  destruct (is_ridpair_inv _ X) as (c0 & p0 & E0).
  destruct (Hc C HC Ok) as (cf' & Hcf & H1 & H2).
  assert (Z : cidp (comp_shift (face_mgu C) Tc) c0) by (exists M, p0; exact E0).
  rewrite (cidp_unique _ (proj1 (creg_shift _ _ RT)) _ _ Z (gidc_tube C cf' Hcf)) in E0.
  exists cf', p0; split; [exact E0 | split; assumption].
Qed.

(** Where the tube reads its pairs at every clause, the cofibration
    [vidcof] reads holds exactly where [com_id]'s joined one does. *)
Lemma gidc_sat M s : clauses_forall Cs (Tc M) is_ridpair = true ->
  Semantics.sat s J <-> Semantics.sat s (vidcof q q' Cs (Tc M) cb').
Proof.
  intros HM; pose proof (gidc_pairs M HM) as P; cbn [Semantics.sat]; split.
  - intros [(Ha & Ht) | (Hq & Hcb)].
    + apply gidc_csubst1, sat_tcof in Ht as (C & HC & Ok & H1 & H2).
      destruct (P C HC Ok) as (c0 & p0 & E0 & K1 & _).
      exact (vidcof_clause s q q' Cs (Tc M) cb' C c0 p0 HC Ok E0 H1 (sat_one _ _ _ K1 H2)).
    + exact (vidcof_base s q q' Cs (Tc M) cb' Hq (sat_one _ _ _ Hb1 Hcb)).
  - intros H; destruct (sat_vidcof _ _ _ _ _ _ H) as [(Hq & Hcb) | (C & c0 & p0 & HC & Ok & E0 & H1 & H2)].
    + right; split; [exact Hq | exact (sat_one _ _ _ Hb2 Hcb)].
    + left; split; [exact (gidc_clause_sat s _ C HC H1) |].
      apply gidc_csubst1, sat_tcof; exists C; split; [exact HC | split; [exact Ok | split; [exact H1 |]]].
      destruct (P C HC Ok) as (c1 & p1 & E1 & _ & K2).
      rewrite E0 in E1; injection E1 as <- _; exact (sat_one _ _ _ K2 H2).
Qed.

(** Off the direction and the cofibration, where the base and the tube
    at every consistent clause read pairs, the composition reads a pair
    whose cofibration is equivalent to [com_id]'s joined one. *)
Theorem gid_cof : exists cf', cidp cc cf' /\ entails [J] cf' /\ entails [cf'] J.
Proof.
  assert (Ed : forall x, dsubst d x = dsubst delta x) by (intros x; rewrite dsubst_dcomp, dsubst_id; reflexivity).
  assert (Rb : creg (ceval Bm rho delta)) by apply creg_eval, G.
  assert (Hw : cidp (comp_shift dvar (ceval Bm rho delta)) cb')
    by exact (cidp_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rb)) Hb).
  assert (HT : forall C, In C (stuck_clauses (csubst d a)) -> clause_ok C = true ->
             exists m, is_ridpair (Tc m (dcomp dvar (face_mgu C))) = true).
  { rewrite gidc_d; intros C HC Ok; destruct (Hc C HC Ok) as (cf' & Hcf & _).
    destruct (gidc_tube _ _ Hcf) as (m & p & Em); exists m.
    unfold comp_shift, vshift in Em; rewrite Em; reflexivity. }
  destruct (com_id_pair_fuel a T Bm rho delta dvar G cb' Hw HT) as (M & p & HM & HTM).
  assert (Hr : Unify.dim_eqb (dsubst d r) (dsubst d r') = false).
  { destruct (Unify.dim_eqb _ _) eqn:E; [| reflexivity].
    apply Unify.dim_eqb_spec in E; rewrite !Ed in E; contradiction. }
  assert (Ha : decide [] (csubst d a) = false) by (rewrite gidc_d; exact Ea).
  pose proof (rcof_com_id_pair A a0 a1 r r' a T Bm rho delta dvar G M cb' p Hr Ha HM HTM) as Rc.
  destruct (proj2 Rc 0) as (m & Le); destruct (ridpair_le _ _ _ Le) as (w & Em).
  rewrite gidc_d, !Ed in Em; rewrite gidc_d in HTM.
  exists (vidcof q q' Cs (Tc M) cb'); split; [exists m, w; exact Em |].
  split; apply CartesianInterval_Conj.Decision.entails_complete; intros s Hs; apply (gidc_sat M s HTM);
    exact (Hs _ (or_introl eq_refl)).
Qed.

End Cof.
