(** The pairs of a composition's tube at an identity type in C5's
    gluing family agree on overlaps, for part (n5d5c6c2) of C5's Norm
    (docs/plans/c5-norm.md). Given at each consistent clause of the
    cofibration a pair of the tube, as GluingIdClausePairs.v's
    [gip_clauses] gives them, the paths of two clauses' pairs are equal,
    and their cofibrations interprovable, at the unifier of the two
    clauses joined ([gio_overlap]), as GluingComIdClauses.v's
    [com_id_pair_clauses] asks: that unifier factors through each
    clause's ([face_mgu_factor]), so the pairs' paths, moved there, are
    glued to the path of the tube at the joined clause ([gio_gl]) and
    read back alike ([gl_reify], [nf_of_unique]); and the pairs'
    cofibrations, moved there, are equivalent to its one cofibration, by
    the stability of a pair's reading ([cper_id_cstab], [gio_cof]).
    Those moves are stated at any stage that factors through a clause's
    unifier, of which the unifier of two clauses joined is one;
    GluingIdSource.v uses them at the source.

    Source: Written here, following C5's GluingComIdNe.v (the tube at a
    clause reified) and GluingComIdClauses.v ([entails_overlap]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingIdClausePairs.
From Loquat.CartesianTarget Require Import NbeSemIdJRead GluingReflect NfOfUnique NbeIdPart.
Import ListNotations.

Section Overlap.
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

Let GS s : cereg (Es s) := cereg_shift s _ G.

Variables (c : list Normal.eqn -> cof) (p : list Normal.eqn -> tm).
Hypothesis Hcp : forall C, In C Cs -> clause_ok C = true ->
  (exists cf', cidp (tc C) cf' /\ entails [c C] cf' /\ entails [cf'] (c C)) /\
  has_ty [] (W (face_mgu C)) (p C) (ty_dsubst (face_mgu C) X) /\
  tm_eq [] (W (face_mgu C)) (tm_dsubst (face_mgu C) t) (idpair (c C) (p C)) (ty_dsubst (face_mgu C) (TId L e0 e1)) /\
  tm_eq [c C] (W (face_mgu C)) (p C) (tm_dsubst (face_mgu C) (plam (tm_dshift e0))) (ty_dsubst (face_mgu C) X) /\
  gl l Y (Es (sC C)) (Dp (sC C) (face_mgu C 0)) (W (face_mgu C)) (ty_dsubst (face_mgu C) X) (p C) (cidpath (tc C)).

Lemma gio_sat C : In C Cs -> clause_ok C = true -> Semantics.sat (dcomp (sC C) delta) a.
Proof.
  intros HC Hok; apply (NbeStageCases.face_stage_sat a delta dvar C); [| exact Hok].
  rewrite (csubst_ext _ _ _ (dcomp_id_l delta)); exact HC.
Qed.

Lemma gio_ctx C : dctx (sC C) Delta = W (face_mgu C).
Proof.
  rewrite <- (dctx_dscons_dshift (face_mgu C 0)); apply map_ext; intros Z.
  exact (proj1 dsubst_ext_all Z _ _ (clause_dscons C)).
Qed.

(** The path of a clause's pair is tied to the pair's path. *)
Lemma gio_tie C : In C Cs -> clause_ok C = true ->
  gtie (W (face_mgu C)) (ty_dsubst (face_mgu C) X) (p C) (cidpath (tc C)).
Proof.
  intros HC Hok; destruct (Hcp C HC Hok) as (_ & _ & Eu & _ & _).
  pose proof (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H (sC C) (face_mgu C 0) (gio_sat C HC Hok)) as Tt.
  rewrite gio_ctx, (proj1 dsubst_ext_all _ _ _ (clause_dscons C)), (proj2 dsubst_ext_all _ _ _ (clause_dscons C)) in Tt.
  pose proof (ty_eq_dsubst (face_mgu C) _ _ _ QL) as Q; cbn [ty_dsubst] in Q, Eu.
  pose proof (gtie_idpath _ _ _ _ _ _ _ _ _ Q Eu (creg_eval _ _ _ (GS _)) Tt) as R.
  rewrite ty_dsubst_tpath_shift; exact R.
Qed.

(** The tube at a point of a stage satisfying the cofibration, in the
    completeness model. *)
Lemma gio_model s x : Semantics.sat (dcomp s delta) a ->
  cper (TId A a0 a1) (Es s) (Dp s x) (ctube T rho delta s x) (ctube T rho delta s x).
Proof.
  intros Ha; destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & _ & PT & _).
  exact (PT s x Ha).
Qed.

(** * At a stage through a clause's unifier *)

(** A stage [th] that factors through a clause's unifier, as the
    unifier of two clauses joined does, of tail [s] and head [x]. *)
Section Move.
Variables (C : list Normal.eqn) (th s : stage) (x : dim).
Hypotheses (Fac : forall n, dsubst th (face_mgu C n) = th n) (Fs : forall i, th (S i) = s i) (Fx : th 0 = x).

Lemma gio_fs : seq (dcomp th (sC C)) s.
Proof. intros i; unfold NbeStageCases.face_stage, dcomp; cbn; rewrite <- Fs; exact (Fac (S i)). Qed.

Lemma gio_env : ceenv (cenv_shift th (Es (sC C))) (Es s).
Proof. exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G gio_fs)). Qed.

Lemma gio_seq : seq (dcomp th (Dp (sC C) (face_mgu C 0))) (Dp s x).
Proof.
  intros [| i]; [exact (eq_trans (Fac 0) Fx) |]; unfold dcomp; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_ext; intros k; exact (gio_fs k).
Qed.

Lemma gio_tube : comp_eq (comp_shift th (tc C)) (ctube T rho delta s x).
Proof.
  exact (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (GS _)) (comp_eq_eval _ _ _ _ _ gio_env gio_seq)).
Qed.

Lemma gio_ty Z : ty_dsubst th (ty_dsubst (face_mgu C) Z) = ty_dsubst th Z.
Proof. rewrite (proj1 dsubst_comp_all); exact (proj1 dsubst_ext_all Z _ _ Fac). Qed.

Lemma gio_dctx : dctx th (W (face_mgu C)) = W th.
Proof. rewrite map_map; apply map_ext; exact gio_ty. Qed.

Lemma gio_path : comp_eq (comp_shift th (cidpath (tc C))) (cidpath (ctube T rho delta s x)).
Proof. exact (comp_eq_idpath _ _ gio_tube). Qed.

Hypotheses (HC : In C Cs) (Hok : clause_ok C = true).

(** The path of the clause's pair, at the stage. *)
Lemma gio_gl : gl l Y (Es s) (Dp s x) (W th) (ty_dsubst th X) (tm_dsubst th (p C)) (cidpath (ctube T rho delta s x)).
Proof.
  destruct (Hcp C HC Hok) as (_ & _ & _ & _ & Hg).
  pose proof (gl_dsubst _ th _ _ _ _ _ _ _ (GS _) (creg_idpath _ (creg_eval _ _ _ (GS _))) Hg) as K.
  rewrite gio_dctx, gio_ty in K.
  exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (GS _)) (GS _) gio_env gio_seq
    (creg_idpath _ (creg_eval _ _ _ (GS _))) gio_path K).
Qed.

Lemma gio_gtie : gtie (W th) (ty_dsubst th X) (tm_dsubst th (p C)) (cidpath (ctube T rho delta s x)).
Proof.
  pose proof (gtie_dsubst th _ _ _ _ (creg_idpath _ (creg_eval _ _ _ (GS _))) (gio_tie C HC Hok)) as K.
  rewrite gio_dctx, gio_ty in K.
  exact (gtie_ext _ _ _ _ _ (creg_idpath _ (creg_eval _ _ _ (GS _))) gio_path K).
Qed.

Lemma gio_sat_j : Semantics.sat (dcomp s delta) a.
Proof.
  exact (proj1 (Semantics.sat_ext _ _ _ (fun n => gio_seq (S n))) (Semantics.sat_mono _ th _ (gio_sat C HC Hok))).
Qed.

(** The cofibration of the clause's pair, at the stage, is equivalent
    to the reading's there. *)
Lemma gio_cof : exists cfJ, cidp (ctube T rho delta s x) cfJ /\ entails [csubst th (c C)] cfJ /\ entails [cfJ] (csubst th (c C)).
Proof.
  destruct (Hcp C HC Hok) as ((cf' & Hc & H1 & H2) & _).
  pose proof (cper_id_cstab _ _ _ _ _ _ _ (GS _) (gio_model (sC C) (face_mgu C 0) (gio_sat C HC Hok))) as St.
  destruct (proj2 (proj2 (St th)) cf' Hc) as (cfA & HA & EA).
  pose proof (Semantics.entails_sound _ _ (entails_subst _ _ H1 th)) as S1.
  pose proof (Semantics.entails_sound _ _ (entails_subst _ _ H2 th)) as S2.
  cbn [map] in S1, S2.
  exists cfA; split; [exact (cidp_ext _ _ _ gio_tube HA) |].
  split; apply entails_complete; intros sigma Hs.
  - apply (proj2 (EA sigma)), S1; intros z [<- | []]; apply Hs; now left.
  - apply S2; intros z [<- | []]; apply (proj1 (EA sigma)), Hs; now left.
Qed.
End Move.

(** The paths of two clauses' pairs are equal, and their cofibrations
    interprovable, at the unifier of the two clauses joined: there both
    are glued to the path of one pair, so they read back alike, and
    their cofibrations are equivalent to its one cofibration. *)
Theorem gio_overlap C C' : In C Cs -> In C' Cs -> clause_ok C = true -> clause_ok C' = true ->
  clause_ok (C ++ C') = true ->
  tm_eq [] (W (face_mgu (C ++ C'))) (tm_dsubst (face_mgu (C ++ C')) (p C)) (tm_dsubst (face_mgu (C ++ C')) (p C'))
    (ty_dsubst (face_mgu (C ++ C')) X) /\
  entails [csubst (face_mgu (C ++ C')) (c C)] (csubst (face_mgu (C ++ C')) (c C')).
Proof.
  intros HC HC' Hok Hok' Hj.
  destruct (proj1 (sat_conj_app _ _ _) (face_mgu_sat _ Hj)) as (S1 & S2).
  assert (F1 : forall n, dsubst (face_mgu (C ++ C')) (face_mgu C n) = face_mgu (C ++ C') n)
    by (intros n; exact (face_mgu_factor C _ (dvar n) Hok S1)).
  assert (F2 : forall n, dsubst (face_mgu (C ++ C')) (face_mgu C' n) = face_mgu (C ++ C') n)
    by (intros n; exact (face_mgu_factor C' _ (dvar n) Hok' S2)).
  assert (Fs : forall i, face_mgu (C ++ C') (S i) = sC (C ++ C') i) by reflexivity.
  destruct (gio_cof C _ _ _ F1 Fs eq_refl HC Hok) as (cfA & HA & A1 & _).
  destruct (gio_cof C' _ _ _ F2 Fs eq_refl HC' Hok') as (cfB & HB & _ & B2).
  split.
  - pose proof (cper_id_path _ _ _ _ _ _ _ _ (GS _) (gio_model _ _ (gio_sat_j C _ _ _ F1 Fs eq_refl HC Hok)) HA) as (_ & Pc).
    destruct (cper_crb_self _ _ _ _ (GS _) Pc) as (n & Rn).
    pose proof (gl_reify _ _ _ _ _ _ _ _ _ (GS _) (gio_gl C _ _ _ F1 Fs eq_refl HC Hok) (gio_gtie C _ _ _ F1 Fs eq_refl HC Hok) Pc Rn) as N1.
    pose proof (gl_reify _ _ _ _ _ _ _ _ _ (GS _) (gio_gl C' _ _ _ F2 Fs eq_refl HC' Hok') (gio_gtie C' _ _ _ F2 Fs eq_refl HC' Hok') Pc Rn) as N2.
    exact (nf_of_unique _ _ _ _ _ N1 N2).
  - rewrite (cidp_unique _ (proj1 (creg_eval _ _ _ (GS _))) _ _ HA HB) in A1.
    exact (entails1_trans _ _ _ A1 B2).
Qed.
End Overlap.
