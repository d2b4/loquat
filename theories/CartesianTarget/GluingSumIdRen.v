(** The cases at sums and identity types of the closure of C5's gluing
    family under renaming (GluingFamilyRen.v): a part of such a type at a
    renamed closure is the part at the composite renaming, and a term's
    payload, endpoint or path, glued at the identity renaming (the payload
    and the path at every later stage), is glued at the renaming by the
    induction's hypothesis at that part. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following the cases at Π and Σ of C4's
    GluingPairRen.v (CartesianUniverses), for the clauses of
    GluingClauses.v at sums and identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingPairRen.
From Loquat.CartesianTarget Require Import GluingFamilyMove NbeKanSumInj NbeKanIdPair NbeIdGlue
  NbeReflectSum NfOfRen NbeRenLaws.
Import ListNotations.

(** * Readings under a renaming *)

Lemma cinl_ren xi c : cinl c -> cinl (cren xi c).
Proof.
  intros [m H]; exists m; cbv [cren vren]; destruct (c m dvar); try discriminate H; reflexivity.
Qed.

Lemma cinr_ren xi c : cinr c -> cinr (cren xi c).
Proof.
  intros [m H]; exists m; cbv [cren vren]; destruct (c m dvar); try discriminate H; reflexivity.
Qed.

(** A sum type's parts at a renamed closure are those at the composite. *)
Lemma gsum_parts_ren xi A B rho delta PA PB Gamma Delta T1 T2 : cereg rho -> ren_ok xi Gamma Delta ->
  gsum_parts A B rho delta PA PB Gamma T1 T2 ->
  gsum_parts A B (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
    (fun z => PB (fun n => z (xi n))) Delta (ty_ren xi T1) (ty_ren xi T2).
Proof.
  intros Gr Hxi (G1 & G2 & H); split; [exact (gty_rel_ren _ _ _ _ _ _ _ Gr Hxi G1) |].
  split; [exact (gty_rel_ren _ _ _ _ _ _ _ Gr Hxi G2) |]; intros s z Theta Hz HT.
  destruct (H s (fun n => z (xi n)) Theta (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst s _ _ _ Hxi) Hz) HT)
    as [H1 H2].
  rewrite !ty_dsubst_ren, !ty_ren_comp; exact (Logic.conj H1 H2).
Qed.

(** An identity type's path type, renamed, is the path type of the renamed
    type and endpoints. *)
Lemma ty_ren_idpath xi T1 t0 t1 :
  ty_ren xi (TPath (ty_dshift T1) t0 t1) = TPath (ty_dshift (ty_ren xi T1)) (tm_ren xi t0) (tm_ren xi t1).
Proof. cbn [ty_ren]; rewrite ty_ren_dshift; reflexivity. Qed.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** The induction's hypothesis at a part's identity renaming, at every
      stage. *)
  Definition glu_ren_at xi A rho delta (PA : (nat -> nat) -> stage -> gtype)
      (EA : (nat -> nat) -> stage -> gterm) : Prop :=
    forall s, exists P' E', glu_ l G A (cenv_ren xi (cenv_ren (fun n => n) (cenv_shift s rho))) (dcomp s delta) P' E' /\
      glu_renames xi (PA (fun n => n) s) (EA (fun n => n) s) P' E'.

  (** A part's derivations at the renamed closure, at the composite. *)
  Lemma glu_part_move xi A rho delta PA EA : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    forall z s, glu_ l G A (cenv_ren z (cenv_shift s (cenv_ren xi rho))) (dcomp s delta)
      (PA (fun n => z (xi n)) s) (EA (fun n => z (xi n)) s).
  Proof.
    intros Gr HA z s.
    exact (glu_move l G Gext _ _ _ _ _ (HA _ s) (cereg_ren _ _ (cereg_shift s _ Gr)) _ _
      (cereg_ren z _ (cereg_shift s _ (cereg_ren xi _ Gr))) (ceenv_part_ren xi z s rho) (seq_refl _)).
  Qed.

  (** A term glued at a part's identity renaming is glued, renamed, at the
      renaming, along an equal computation. *)
  Lemma glu_part_ren xi A rho delta PA EA s : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    glu_ren_at xi A rho delta PA EA ->
    forall Gamma Delta T v c c', ren_ok xi Gamma Delta -> wf_ctx [] Delta -> creg c' -> comp_eq (cren xi c) c' ->
    EA (fun n => n) s Gamma T v c -> EA xi s Delta (ty_ren xi T) (tm_ren xi v) c'.
  Proof.
    intros Gr HA IA Gamma Delta T v c c' Hxi HD Rc' Ec H.
    destruct (IA s) as (P1 & E1 & D1 & L1).
    pose proof (proj2 (L1 _ _ Hxi HD) _ _ _ H) as H'.
    assert (Gi := cereg_ren (fun n => n) _ (cereg_shift s _ Gr)).
    assert (Gv := cereg_ren xi _ (cereg_shift s _ Gr)).
    assert (S1 := proj2 (proj2 (glu_laws l G Gext _ _ _ _ _ D1 (cereg_ren _ _ Gi)) _ _ _ _ Gv
      (ceenv_ren_comp _ _ _) (seq_refl _) (HA xi s))).
    exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (HA xi s) Gv Rc' Ec (proj1 (S1 _ _ _ _) H')).
  Qed.

  (** A term glued at a part's identity renaming at every later stage is
      so, renamed, at the renaming: renaming commutes with restaging. *)
  Lemma glu_part_ren_out xi A rho delta PA EA : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    glu_ren_at xi A rho delta PA EA ->
    forall Gamma Delta T v c c', ren_ok xi Gamma Delta -> wf_ctx [] Delta -> creg c' -> comp_eq (cren xi c) c' ->
    gout EA (fun n => n) dvar Gamma T v c -> gout (fun z => EA (fun n => z (xi n))) (fun n => n) dvar Delta
      (ty_ren xi T) (tm_ren xi v) c'.
  Proof.
    intros Gr HA IA Gamma Delta T v c c' Hxi HD Rc' Ec H tau.
    rewrite ty_dsubst_ren, tm_dsubst_ren.
    exact (glu_part_ren _ _ _ _ _ _ _ Gr HA IA _ _ _ _ _ _ (ren_ok_dsubst _ _ _ _ Hxi) (wf_ctx_dsubst _ _ HD)
      (creg_shift _ _ Rc') (comp_eq_shift tau _ _ Ec) (H tau)).
  Qed.

  (** * Sums *)

  Lemma glu_sum_ren xi A B rho delta PA EA PB EB P E : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    (forall z s, glu_ l G B (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PB z s) (EB z s)) ->
    glu_ren_at xi A rho delta PA EA -> glu_ren_at xi B rho delta PB EB ->
    gty_same P (gsum_ty A B rho delta PA PB) ->
    gtm_same E (gsum_tm A B rho delta PA EA PB EB) ->
    exists P' E', glu_ l G (TSum A B) (cenv_ren xi rho) delta P' E' /\ glu_renames xi P E P' E'.
  Proof.
    intros Gr HA HB IA IB HP HE.
    exists (gsum_ty A B (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
      (fun z => PB (fun n => z (xi n)))).
    exists (gsum_tm A B (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
      (fun z => EA (fun n => z (xi n))) (fun z => PB (fun n => z (xi n))) (fun z => EB (fun n => z (xi n)))).
    split; [exact (glu_sum _ _ _ _ _ _ _ _ _ _ _ _ (glu_part_move xi _ _ _ _ _ Gr HA)
      (glu_part_move xi _ _ _ _ _ Gr HB) (gty_same_refl _) (gtm_same_refl _)) |].
    intros Gamma Delta Hxi HD; split.
    - intros T H; apply HP in H; destruct H as (Ht & T1 & T2 & E1 & Hp).
      split; [exact (tyof_ren _ _ _ _ _ _ _ Hxi HD Ht) |].
      exists (ty_ren xi T1), (ty_ren xi T2); split;
        [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) | exact (gsum_parts_ren _ _ _ _ _ _ _ _ _ _ _ Gr Hxi Hp)].
    - intros T u c H; apply HE in H; destruct H as (Hb & T1 & T2 & E1 & Hp & H).
      assert (Ro := creg_out _ (creg_ren xi _ (proj1 Hb))).
      assert (Eo := comp_eq_sym _ _ (cout_ren xi c)).
      split; [exact (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) |].
      exists (ty_ren xi T1), (ty_ren xi T2); split; [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) |].
      split; [exact (gsum_parts_ren _ _ _ _ _ _ _ _ _ _ _ Gr Hxi Hp) |].
      destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | (e & Hn & Hf)]].
      + left; split; [exact (cinl_ren _ _ Hl) |]; exists (tm_ren xi v); split;
          [exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Ev)
          | exact (glu_part_ren_out _ _ _ _ _ _ Gr HA IA _ _ _ _ _ _ Hxi HD Ro Eo Hv)].
      + right; left; split; [exact (cinr_ren _ _ Hl) |]; exists (tm_ren xi v); split;
          [exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Ev)
          | exact (glu_part_ren_out _ _ _ _ _ _ Gr HB IB _ _ _ _ _ _ Hxi HD Ro Eo Hv)].
      + right; right; exists (tm_ren xi e); split;
          [exact (cneut_sum_ren _ _ _ Hn) | exact (ne_of_ren _ _ _ _ _ _ Hxi HD Hf)].
  Qed.

  (** * Identity types *)

  Lemma gid_parts_ren xi A a0 a1 rho delta PA EA PP Gamma Delta T1 t0 t1 : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    glu_ren_at xi A rho delta PA EA -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    gid_parts A a0 a1 rho delta PA EA PP Gamma T1 t0 t1 ->
    gid_parts A a0 a1 (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
      (fun z => EA (fun n => z (xi n))) (fun z => PP (fun n => z (xi n)))
      Delta (ty_ren xi T1) (tm_ren xi t0) (tm_ren xi t1).
  Proof.
    intros Gr HA IA Hxi HD (G1 & H & H0 & H1).
    assert (Gx := cereg_ren xi _ Gr).
    split; [exact (gty_rel_ren _ _ _ _ _ _ _ Gr Hxi G1) | split; [| split]].
    - intros s z Theta Hz HT.
      destruct (H s (fun n => z (xi n)) Theta (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst s _ _ _ Hxi) Hz) HT)
        as [K1 K2].
      rewrite <- ty_ren_idpath, !ty_dsubst_ren, !ty_ren_comp; exact (Logic.conj K1 K2).
    - exact (Logic.conj (glu_part_ren_out _ _ _ _ _ _ Gr HA IA _ _ _ _ _ _ Hxi HD (creg_eval _ _ _ Gx)
        (comp_eq_ren_eval _ _ _ _) (proj1 H0)) (gtie_ext _ _ _ _ _ (creg_eval _ _ _ Gx) (comp_eq_ren_eval _ _ _ _)
        (gtie_ren _ _ _ _ _ _ (creg_eval _ _ _ Gr) Hxi (proj2 H0)))).
    - exact (Logic.conj (glu_part_ren_out _ _ _ _ _ _ Gr HA IA _ _ _ _ _ _ Hxi HD (creg_eval _ _ _ Gx)
        (comp_eq_ren_eval _ _ _ _) (proj1 H1)) (gtie_ext _ _ _ _ _ (creg_eval _ _ _ Gx) (comp_eq_ren_eval _ _ _ _)
        (gtie_ren _ _ _ _ _ _ (creg_eval _ _ _ Gr) Hxi (proj2 H1)))).
  Qed.

  Lemma glu_id_ren xi A a0 a1 rho delta PA EA PP EP P E : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    (forall z s, glu_ l G (TPath (ty_dshift A) a0 a1) (cenv_ren z (cenv_shift s rho)) (dcomp s delta)
       (PP z s) (EP z s)) ->
    glu_ren_at xi A rho delta PA EA -> glu_ren_at xi (TPath (ty_dshift A) a0 a1) rho delta PP EP ->
    gty_same P (gid_ty A a0 a1 rho delta PA EA PP) ->
    gtm_same E (gid_tm A a0 a1 rho delta PA EA PP EP) ->
    exists P' E', glu_ l G (TId A a0 a1) (cenv_ren xi rho) delta P' E' /\ glu_renames xi P E P' E'.
  Proof.
    intros Gr HA HB IA IB HP HE.
    exists (gid_ty A a0 a1 (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
      (fun z => EA (fun n => z (xi n))) (fun z => PP (fun n => z (xi n)))).
    exists (gid_tm A a0 a1 (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
      (fun z => EA (fun n => z (xi n))) (fun z => PP (fun n => z (xi n))) (fun z => EP (fun n => z (xi n)))).
    split; [exact (glu_id _ _ _ _ _ _ _ _ _ _ _ _ _ (glu_part_move xi _ _ _ _ _ Gr HA)
      (glu_part_move xi _ _ _ _ _ Gr HB) (gty_same_refl _) (gtm_same_refl _)) |].
    intros Gamma Delta Hxi HD; split.
    - intros T H; apply HP in H; destruct H as (Ht & T1 & t0 & t1 & E1 & Hp).
      split; [exact (tyof_ren _ _ _ _ _ _ _ Hxi HD Ht) |].
      exists (ty_ren xi T1), (tm_ren xi t0), (tm_ren xi t1); split;
        [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) | exact (gid_parts_ren _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr HA IA Hxi HD Hp)].
    - intros T u c H; apply HE in H; destruct H as (Hb & T1 & t0 & t1 & E1 & Hp & H).
      split; [exact (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) |].
      exists (ty_ren xi T1), (tm_ren xi t0), (tm_ren xi t1); split; [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) |].
      split; [exact (gid_parts_ren _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr HA IA Hxi HD Hp) |].
      destruct H as [(cf & cf' & p & Hc & F1 & F2 & Ep & Epp & Hw) | (e & Hn & Hf)].
      + left; exists cf, cf', (tm_ren xi p); split; [exact (cidp_ren _ _ _ Hc) |].
        split; [exact F1 | split; [exact F2 | split; [| split]]].
        * exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Ep).
        * pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi (wf_ctx_cof_weaken _ _ _ HD) Epp) as K.
          rewrite ty_ren_idpath in K; cbn [tm_ren] in K; rewrite tm_ren_dshift in K; exact K.
        * pose proof (glu_part_ren_out _ _ _ _ _ _ Gr HB IB _ _ _ _ _ _ Hxi HD
            (creg_idpath _ (creg_ren xi _ (proj1 Hb))) (comp_eq_sym _ _ (cidpath_ren xi c)) Hw) as K.
          rewrite ty_ren_idpath in K; exact K.
      + right; exists (tm_ren xi e); split;
          [exact (cneut_id_ren _ _ _ Hn) | exact (ne_of_ren _ _ _ _ _ _ Hxi HD Hf)].
  Qed.
End Family.

(** * Examples *)

(** A computation reading a left injection at a stage still reads one
    once renamed. *)
Example cinl_ren_shift (c : comp) : cinl c -> cinl (cren S c).
Proof. exact (cinl_ren S c). Qed.
