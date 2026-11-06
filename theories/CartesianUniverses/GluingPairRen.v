(** The Π and Σ cases of the closure of C4's gluing family under renaming
    (GluingFamilyRen.v): a part of such a type at a renamed closure is the
    part at the composite renaming, so that their relations are given by
    composing. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingRenaming.v and
    GluingTypesRen.v (CartesianCircle).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingClausesRen,
    CartesianUniverses.GluingTotal, CartesianUniverses.GluingFamilyMove,
    CartesianUniverses.GluingMove, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeCtx, CartesianUniverses.Renaming,
    CartesianUniverses.ContextLaws, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingClausesRen GluingTotal.
From Loquat.CartesianUniverses Require Import GluingFamilyMove GluingMove NbeRenLaws NbeRegular
  NbeSubstWk NbeSubst NbeKanFill NbeCtx Renaming ContextLaws SubstLaws SyntaxLaws.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** The relations [P'] and [E'] hold of what [xi] renames [P] and [E] to. *)
  Definition glu_renames (xi : nat -> nat) (P : gtype) (E : gterm) (P' : gtype) (E' : gterm) : Prop :=
    forall Gamma Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    (forall T, P Gamma T -> P' Delta (ty_ren xi T)) /\
    (forall T u c, E Gamma T u c -> E' Delta (ty_ren xi T) (tm_ren xi u) (cren xi c)).

  Lemma glu_renames_tot xi A rho delta P E P' E' :
    glu_ l G A rho delta P' E' -> glu_renames xi P E P' E' ->
    glu_renames xi P E (gtot l G A rho delta) (etot l G A rho delta).
  Proof.
    intros D L Gamma Delta Hxi HD; split.
    - intros T H; exists P', E'; exact (conj D (proj1 (L _ _ Hxi HD) _ H)).
    - intros T u c H; exists P', E'; exact (conj D (proj2 (L _ _ Hxi HD) _ _ _ H)).
  Qed.

  (** A Π or Σ type's parts at a renamed closure are those at the composite. *)
  Lemma glu_pair_parts xi A B rho delta PA EA PB EB : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    (forall z s x, cper A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) x x ->
       glu_ l G B (ccons x (cenv_ren z (cenv_shift s rho))) (dcomp s delta) (PB z s x) (EB z s x)) ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s (cenv_ren xi rho))) (dcomp s delta)
       (PA (fun n => z (xi n)) s) (EA (fun n => z (xi n)) s)) /\
    (forall z s x, cper A (cenv_ren z (cenv_shift s (cenv_ren xi rho))) (dcomp s delta) x x ->
       glu_ l G B (ccons x (cenv_ren z (cenv_shift s (cenv_ren xi rho)))) (dcomp s delta)
         (PB (fun n => z (xi n)) s x) (EB (fun n => z (xi n)) s x)).
  Proof.
    intros Gr HA HB.
    assert (Rc := fun z s => cereg_ren z _ (cereg_shift s _ Gr)).
    assert (Rr := fun z s => cereg_ren z _ (cereg_shift s _ (cereg_ren xi _ Gr))).
    split.
    - intros z s; exact (glu_move l G Gext _ _ _ _ _ (HA _ s) (Rc _ s) _ _ (Rr z s)
        (ceenv_part_ren xi z s rho) (seq_refl _)).
    - intros z s x Hx; pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
      exact (glu_move l G Gext _ _ _ _ _ (HB _ s x (cper_part_ren _ _ _ _ _ _ _ Gr Hx))
        (cereg_ccons _ _ Rx (Rc _ s)) _ _ (cereg_ccons _ _ Rx (Rr z s))
        (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_part_ren xi z s rho)) (seq_refl _)).
  Qed.

  Lemma glu_pi_ren xi A B rho delta PA EA PB EB P E : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    (forall z s x, cper A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) x x ->
       glu_ l G B (ccons x (cenv_ren z (cenv_shift s rho))) (dcomp s delta) (PB z s x) (EB z s x)) ->
    gty_same P (gpair_ty TPi A rho delta PA EA PB (TPi A B)) ->
    gtm_same E (gpi_tm A B rho delta PA EA PB EB) ->
    exists P' E', glu_ l G (TPi A B) (cenv_ren xi rho) delta P' E' /\ glu_renames xi P E P' E'.
  Proof.
    intros Gr HA HB HP HE.
      destruct (glu_pair_parts xi _ _ _ _ _ _ _ _ Gr HA HB) as [FA FB].
      exists (gpair_ty TPi A (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
        (fun z => EA (fun n => z (xi n))) (fun z => PB (fun n => z (xi n))) (TPi A B)).
      exists (gpi_tm A B (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
        (fun z => EA (fun n => z (xi n))) (fun z => PB (fun n => z (xi n))) (fun z => EB (fun n => z (xi n)))).
      split; [exact (glu_pi _ _ _ _ _ _ _ _ _ _ _ _ FA FB (gty_same_refl _) (gtm_same_refl _)) |].
      intros Gamma Delta Hxi HD; split.
      + intros T H; apply HP in H; destruct H as (Ht & T1 & T2 & E1 & Hf).
        split; [exact (tyof_ren _ _ _ _ _ _ _ Hxi HD Ht) |].
        exists (ty_ren xi T1), (ty_ren (up_ren xi) T2); split;
          [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) | exact (gfam_ren _ _ _ _ _ _ _ _ _ _ _ Gr Hxi Hf)].
      + intros T u c H; apply HE in H; destruct H as (Hb & T1 & T2 & E1 & Hf & H).
        pose proof (proj1 Hb) as Rc.
        split; [exact (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) |].
        exists (ty_ren xi T1), (ty_ren (up_ren xi) T2); split; [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) |].
        split; [exact (gfam_ren _ _ _ _ _ _ _ _ _ _ _ Gr Hxi Hf) |].
        intros z Theta Hz HT b x Hx Hb2.
        pose proof (cper_part_ren _ _ _ _ _ _ _ Gr Hx) as Hx'.
        pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
        rewrite ty_ren_comp in Hb2.
        pose proof (H _ Theta (ren_ok_comp _ _ _ _ _ Hxi Hz) HT b x Hx' Hb2) as H'.
        rewrite tm_ren_comp, ty_ren_comp, (ty_ren_ext T2 _ (up_ren (fun n => z (xi n)))) by (intros [| n]; reflexivity).
        exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (HB _ dvar x Hx')
          (cereg_ccons _ _ Rx (cereg_ren _ _ (cereg_shift _ _ Gr)))
          (creg_app _ _ (creg_ren _ _ (creg_ren _ _ Rc)) Rx)
          (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_comp _ _ _)) (comp_eq_refl _)) H').
  Qed.

  Lemma glu_sigma_ren xi A B rho delta PA EA PB EB P E : cereg rho ->
    (forall z s, glu_ l G A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) (PA z s) (EA z s)) ->
    (forall z s x, cper A (cenv_ren z (cenv_shift s rho)) (dcomp s delta) x x ->
       glu_ l G B (ccons x (cenv_ren z (cenv_shift s rho))) (dcomp s delta) (PB z s x) (EB z s x)) ->
    (exists P' E', glu_ l G A (cenv_ren xi (cenv_ren (fun n => n) (cenv_shift dvar rho))) (dcomp dvar delta) P' E' /\
       glu_renames xi (PA (fun n => n) dvar) (EA (fun n => n) dvar) P' E') ->
    (forall x, cper A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       exists P' E', glu_ l G B (cenv_ren xi (ccons x (cenv_ren (fun n => n) (cenv_shift dvar rho)))) (dcomp dvar delta) P' E' /\
         glu_renames xi (PB (fun n => n) dvar x) (EB (fun n => n) dvar x) P' E') ->
    gty_same P (gpair_ty TSigma A rho delta PA EA PB (TSigma A B)) ->
    gtm_same E (gsigma_tm A B rho delta PA EA PB EB) ->
    exists P' E', glu_ l G (TSigma A B) (cenv_ren xi rho) delta P' E' /\ glu_renames xi P E P' E'.
  Proof.
    intros Gr HA HB IHA0 IHB0 HP HE; assert (Gx := cereg_ren xi _ Gr).
      destruct (glu_pair_parts xi _ _ _ _ _ _ _ _ Gr HA HB) as [FA FB].
      exists (gpair_ty TSigma A (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
        (fun z => EA (fun n => z (xi n))) (fun z => PB (fun n => z (xi n))) (TSigma A B)).
      exists (gsigma_tm A B (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n)))
        (fun z => EA (fun n => z (xi n))) (fun z => PB (fun n => z (xi n))) (fun z => EB (fun n => z (xi n)))).
      split; [exact (glu_sigma _ _ _ _ _ _ _ _ _ _ _ _ FA FB (gty_same_refl _) (gtm_same_refl _)) |].
      intros Gamma Delta Hxi HD; split.
      + intros T H; apply HP in H; destruct H as (Ht & T1 & T2 & E1 & Hf).
        split; [exact (tyof_ren _ _ _ _ _ _ _ Hxi HD Ht) |].
        exists (ty_ren xi T1), (ty_ren (up_ren xi) T2); split;
          [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) | exact (gfam_ren _ _ _ _ _ _ _ _ _ _ _ Gr Hxi Hf)].
      + intros T u c H; apply HE in H; destruct H as (Hb & T1 & T2 & E1 & Hf & Hx & H1 & H2).
        pose proof (proj1 Hb) as Rc.
        assert (Rcx := creg_ren xi _ Rc).
        assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
        assert (Gv := cereg_ren xi _ (cereg_shift dvar _ Gr)).
        pose proof (gsigma_guard _ _ _ _ Gr Rc Hx) as Hx0.
        pose proof (proj1 (cper_reg _ _ _ _ _ Hx0)) as Rx0.
        assert (Fs := comp_eq_ren_fst xi c).
        assert (Hy : cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta)
                       (cfst (cren xi c)) (cfst (cren xi c))).
        { exact (cper_ext _ _ _ _ _ _ _ Gv Fs Fs (creg_fst _ Rcx) (creg_fst _ Rcx) (Hx xi)). }
        pose proof (proj1 (cper_reg _ _ _ _ _ Hy)) as Ry.
        split; [exact (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) |].
        exists (ty_ren xi T1), (ty_ren (up_ren xi) T2); split; [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E1) |].
        split; [exact (gfam_ren _ _ _ _ _ _ _ _ _ _ _ Gr Hxi Hf) | split; [| split]].
        * intros z.
          refine (cper_move _ _ _ _ _ _ _ _ _
            (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_ren _ _ (cereg_shift _ _ Gx))
            (ceenv_part_ren xi z dvar rho) (seq_refl _) _ _ _ _ (Hx (fun n => z (xi n)))).
          1, 2: exact (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_ren_comp _ _ _))
            (comp_eq_ren _ _ _ Fs)).
          1, 2: exact (creg_ren _ _ (creg_fst _ Rcx)).
        * destruct IHA0 as (P1 & E1' & D1 & L1).
          pose proof (proj2 (L1 _ _ Hxi HD) _ _ _ H1) as H1'.
          assert (S1 := proj2 (proj2 (glu_laws l G Gext _ _ _ _ _ D1 (cereg_ren _ _ Gi)) _ _ _ _ Gv
            (ceenv_ren_comp _ _ _) (seq_refl _) (HA xi dvar))).
          exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (HA xi dvar) Gv (creg_fst _ Rcx) Fs (proj1 (S1 _ _ _ _) H1')).
        * destruct (IHB0 (cfst c) Hx0) as (P1 & E1' & D1 & L1).
          pose proof (proj2 (L1 _ _ Hxi HD) _ _ _ H2) as H2'.
          rewrite ty_ren_subst1 in H2'.
          assert (Ec : ceenv (cenv_ren xi (ccons (cfst c) (cenv_ren (fun n => n) (cenv_shift dvar rho))))
                         (ccons (cfst (cren xi c)) (cenv_ren xi (cenv_shift dvar rho)))).
          { intros [| k]; [exact Fs |]; exact (comp_eq_ren_comp _ _ _). }
          assert (S1 := proj2 (proj2 (glu_laws l G Gext _ _ _ _ _ D1 (cereg_ren _ _ (cereg_ccons _ _ Rx0 Gi)))
            _ _ _ _ (cereg_ccons _ _ Ry Gv) Ec (seq_refl _) (HB xi dvar _ Hy))).
          exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ (HB xi dvar _ Hy) (cereg_ccons _ _ Ry Gv) (creg_snd _ Rcx)
            (comp_eq_ren_snd xi c) (proj1 (S1 _ _ _ _) H2')).
  Qed.
End Family.

(** * Examples *)

(** Any renamed relation holds of a relation that holds of nothing. *)
Example glu_renames_empty xi P' E' :
  glu_renames xi (fun _ _ => False) (fun _ _ _ _ => False) P' E'.
Proof. intros Gamma Delta _ _; split; [intros _ [] | intros _ _ _ []]. Qed.
