(** Two compositions at sums reading injections into one part, in C5's
    completeness model. Under the premises of the Kan predicate at
    [TSum A B] against [TSum A' B'], where the base reads an injection
    into the part [bp] and so does the tube at every stage that
    satisfies the cofibration, both compositions read injections into
    [bp] at every stage ([inj_reads], by NbeSumStab.v's [stab_finish])
    and keep their heads (NbeSumStab.v's [cstab_com_sum]); their
    payloads are related at the part ([inj_payload]), each to the left
    side's composition at the part by NbeSumOutPart.v's
    [cper_sum_out_part], the left side's through its premises with
    itself and the right side's through the premises swapped, by the
    symmetry of the predicate at the parts (NbeKanSelf.v's
    [ckan_at_sym]); so, renamed and shifted by NbeSubst.v's [cper_kripke], they
    are related at the sum ([sum_kan_inj]), neither reading a neutral.
    Heads and [cstab] persist under renamings ([cpart_ren],
    [cstab_ren]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumOutPart.v, its payload
    related to the right side's composition at the part, and
    NbeSumGlue.v, the clauses of the relation at a sum at each renaming
    and stage.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeModelInstance NbeKanSelf NbeSumStab NbeSumOutPart NbeSumHead.

(** * Heads under renamings *)

Lemma cpart_ren bp xi c : cpart bp c -> cpart bp (cren xi c).
Proof.
  rewrite !cpart_iff; intros (m & H); exists m; unfold cren, vren.
  destruct bp, (c m dvar); cbn in *; try discriminate; reflexivity.
Qed.

Lemma cpart_unren bp xi c : cpart bp (cren xi c) -> cpart bp c.
Proof.
  rewrite !cpart_iff; intros (m & H); exists m; unfold cren, vren in H.
  destruct bp, (c m dvar); cbn in *; try discriminate; reflexivity.
Qed.

Lemma cstab_ren xi c : cstab c -> cstab (cren xi c).
Proof.
  intros S s; destruct (S s) as (Sl & Sr & Si); split; [| split].
  - intros X; apply (cpart_ren true), Sl, (cpart_unren true xi), X.
  - intros X; apply (cpart_ren false), Sr, (cpart_unren false xi), X.
  - intros cf (m & p & E); unfold cren, vren in E.
    destruct (c m dvar) eqn:Q; try discriminate.
    cbn in E; injection E as -> _.
    destruct (Si cf ltac:(exists m, r; exact Q)) as (cf' & (m' & p' & E') & H).
    exists cf'; split; [| exact H].
    exists m', (rd_ren xi p'); unfold comp_shift, vshift, cren, vren in *; rewrite E'; reflexivity.
Qed.

Lemma cout_ren xi c : comp_eq (cout (cren xi c)) (cren xi (cout c)).
Proof.
  intros m s; unfold cout, vout, cren, vren; destruct (c m s); cbn; apply req_refl.
Qed.

(** * Heads read at every stage *)

(** Where the base and the tube on the cofibration read injections into
    [bp], a composition at a sum reads one at every stage. *)
Lemma inj_reads l bp A B X' r r1 r' r1' a a' t t' b b' rho rho' delta sigma : cereg rho ->
  ckan_prem l (TSum A B) X' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  cpart bp (ceval b rho delta) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a -> cpart bp (ctube t rho delta sigma x)) ->
  cpart bp (comp_shift sigma (ceval (com (TSum A B) r r' a t b) rho delta)).
Proof.
  intros G P Hw Hf.
  apply (cpart_stage _ _ _ (creg_eval _ _ _ G)).
  pose proof P as (_ & _ & _ & _ & Hb & _).
  assert (Hw' : cpart bp (comp_shift sigma (ceval b rho delta)))
    by (destruct (cper_sum_cstab _ _ _ _ _ _ G Hb sigma) as (Sl & Sr & _); destruct bp; [apply Sl, Hw | apply Sr, Hw]).
  apply (stab_finish A B r r' a t b rho delta G bp sigma).
  - intros _; exact Hw'.
  - intros _ Ha; apply Hf, NbeStageCases.decide_csat, Ha.
  - intros _ _; split; [exact Hw' |].
    intros C HC Ok; apply Hf, (NbeStageCases.face_stage_sat a delta sigma C HC Ok).
Qed.

(** * Two compositions reading injections into one part *)

Section Inj.

Variables (l : nat) (bp : bool) (A B A' B' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TSum A B) (TSum A' B') rho rho' delta r r1 r' r1' a a' t t' b b')
  (Hw : cpart bp (ceval b rho delta))
  (Hf : forall sigma x, Semantics.sat (dcomp sigma delta) a -> cpart bp (ctube t rho delta sigma x)).

Let Y := spart bp A B.
Let Y' := spart bp A' B'.
Let D1 := dscons (dsubst delta r') delta.
Let L := ceval (com (TSum A B) r r' a t b) rho delta.
Let L' := ceval (com (TSum A' B') r1 r1' a' t' b') rho' delta.

Hypotheses
  (K : forall sigma, ckan_at l (part_ty (dcomp sigma delta) Y) (part_ty (dcomp sigma delta) Y')
    (part_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (part_env b' t' (cenv_shift sigma rho') (dcomp sigma delta)) dvar)
  (K0 : forall sigma, ckan_at l (part_ty (dcomp sigma delta) Y) (part_ty (dcomp sigma delta) Y)
    (part_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (part_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar).

(** The right side's base and tube read injections into [bp] too. *)
Lemma inj_hw' : cpart bp (ceval b' rho' delta).
Proof.
  destruct P as (_ & _ & _ & _ & Hb & _).
  exact (proj1 (cper_sum_part bp _ _ _ _ _ _ G Hb Hw)).
Qed.

Lemma inj_hf' sigma x : Semantics.sat (dcomp sigma delta) a' -> cpart bp (ctube t' rho' delta sigma x).
Proof.
  intros Hs; destruct P as (_ & _ & Ea & _ & _ & Ht & _).
  apply (proj2 (Ea sigma)) in Hs.
  exact (proj1 (cper_sum_part bp _ _ _ _ _ _ (cereg_shift _ _ G) (Ht sigma x Hs) (Hf sigma x Hs))).
Qed.

(** The payloads are related at the part. *)
Lemma inj_payload : cper Y rho D1 (cout L) (cout L').
Proof.
  pose proof P as (Er & Er' & _).
  pose proof (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as Ps.
  pose proof (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G Ps) as Pll.
  assert (Ks : forall sigma, ckan_at l (part_ty (dcomp sigma delta) Y') (part_ty (dcomp sigma delta) Y)
    (part_env b' t' (cenv_shift sigma rho') (dcomp sigma delta))
    (part_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar)
    by (intros sigma; apply ckan_at_sym; [apply cereg_part_env, cereg_shift, G
      | apply cereg_part_env, cereg_shift, G' | apply K]).
  pose proof (cper_sum_out_part l bp A B A B rho rho delta r r r' r' a a t t b b G G Pll Hw Hf K0) as O1.
  pose proof (cper_sum_out_part l bp A' B' A B rho' rho delta r1 r r1' r' a' a t' t b' b G' G Ps
    inj_hw' inj_hf' Ks) as O2.
  assert (C : cteq l Y rho D1 Y' rho' D1)
    by exact (cteq_sum_part l bp _ _ _ _ _ _ _ _ G G'
      (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)).
  rewrite <- Er' in O2.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G G' C)) in O2.
  exact (cper_trans _ _ _ _ _ _ G O1 (cper_sym _ _ _ _ _ G O2)).
Qed.

(** So the two compositions are related at the sum. *)
Theorem sum_kan_inj : cper (TSum A B) rho D1 L L'.
Proof.
  pose proof (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as Prr.
  assert (CL : cteq l (TSum A B) rho D1 (TSum A B) rho D1)
    by exact (cteq_refl _ _ _ _ _ _ _ G G'
      (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)).
  apply (cper_sum_intro l A B rho D1 L L' G CL (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - (* at each renaming and stage, both read injections into the part,
       keeping their heads, with related payloads *)
    intros xi sigma.
    assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
    assert (CY : cteq l Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)
                   Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)).
    { destruct CL as (R0 & D0); destruct (teq_sum_part _ _ bp _ _ _ _ _ _ _ _ _ D0) as (RX & DX).
      exists (RX xi sigma); exact (DX xi sigma). }
    pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G GE CY inj_payload) as PK.
    apply (cper_ext _ _ _ _ _ _ _ GE (comp_eq_sym _ _ (cout_ren xi (comp_shift sigma L)))
      (comp_eq_sym _ _ (cout_ren xi (comp_shift sigma L')))
      (creg_out _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))))
      (creg_out _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G'))))) in PK.
    pose proof (cpart_ren bp xi _ (inj_reads _ bp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G P Hw Hf)) as H1.
    pose proof (cpart_ren bp xi _
      (inj_reads _ bp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G' Prr inj_hw' inj_hf')) as H2.
    split; [apply cstab_ren, (cstab_com_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P) |].
    split; [apply cstab_ren, (cstab_com_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' Prr) |].
    unfold Y in PK; destruct bp; [left | right; left]; (split; [exact H1 | split; [exact H2 | exact PK]]).
  - (* neither reads a neutral *)
    intros d xi sigma tau m A2 B2 rho2 delta2 e Hd He e' Ne; exfalso.
    destruct Hd as [-> | ->].
    + exact (cpart_cneut bp _ e (proj1 (creg_shift sigma _ (creg_eval _ _ _ G)))
        (inj_reads _ bp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G P Hw Hf)
        (cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G) He)).
    + exact (cpart_cneut bp _ e (proj1 (creg_shift sigma _ (creg_eval _ _ _ G')))
        (inj_reads _ bp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G' Prr inj_hw' inj_hf')
        (cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G') He)).
Qed.

End Inj.
