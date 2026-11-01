(** C4's completeness model at [Σ] under a renaming and a stage (C4's
    Norm, part (n3d7b3c4c2b2b), docs/plans/c4-norm.md): a related pair,
    shifted and renamed, is related by every derivation from the
    shifted and renamed closure ([teq_rel_ren]), and a derivation at
    [Σ] relates, renamed, the second projections at one argument of a
    pair it relates ([teq_sigma_snd_at_pair]).

    Source: Written here, following NbeReflectPi.v's [teq_pi_self] and
    [teq_arg_shift]. Departures: the relation at [Π] relates
    applications under every renaming and stage, so [teq_pi_self]
    reads them off it; the relation at [Σ] relates first and second
    projections at the identity only, so the pair is moved by the laws
    under stages and renamings ([teq_shift], [teq_ren]), which asks the
    relation at the universes to respect renamings ([U_ren]), and its
    second projections at the argument are related to its own by the
    conjunct of [teq_sigma].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSigmaSndAt, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbePerShift, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbePerRen, CartesianUniverses.NbeShiftLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerExt NbePerShift NbePerSym NbePerRen NbeShiftLaws.
From Loquat.CartesianUniverses Require Export NbeSigmaSndAt.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_ren : forall j, j < l -> forall xi c c', U j c c' -> U j (cren xi c) (cren xi c').

(** * Related pairs under a renaming and a stage *)

(** A pair related by a derivation, shifted by [σ] and renamed by [ξ],
    is related by every derivation from the closure shifted and
    renamed. *)
Lemma teq_rel_ren X rho delta X' rho' delta' R0 xi sigma u v Y rY dY RY :
  cereg rho -> cereg rho' -> teq_ l U X rho delta X' rho' delta' R0 -> R0 u v ->
  teq_ l U X (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Y rY dY RY -> cereg rY ->
  RY (cren xi (comp_shift sigma u)) (cren xi (comp_shift sigma v)).
Proof.
  intros Gr Gr' D H DY GY.
  destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D Gr Gr' sigma) as (Rs & Ds & Hs).
  exact (teq_ren l U U_creg U_ext U_ren _ _ _ _ _ _ _ Ds (cereg_shift _ _ Gr) (cereg_shift _ _ Gr') xi
           _ _ _ _ DY GY _ _ (Hs _ _ H)).
Qed.

(** A derivation at [Σ] from a closure to itself relates, renamed by
    [ξ], the second projections at [b] of a pair it relates, when every
    derivation from the renamed domain relates [b] to itself and to
    the right side's first projection. *)
Lemma teq_sigma_snd_at_pair A B rho delta R xi x y b : cereg rho -> creg x -> creg y -> creg b ->
  teq_ l U (TSigma A B) rho delta (TSigma A B) rho delta R -> R x y ->
  (forall Y rY dY RY, teq_ l U A (cenv_ren xi rho) delta Y rY dY RY -> cereg rY -> RY b b) ->
  (forall Y rY dY RY, teq_ l U A (cenv_ren xi rho) delta Y rY dY RY -> cereg rY -> RY b (cfst (cren xi y))) ->
  exists R', teq_ l U B (ccons b (cenv_ren xi rho)) delta B (ccons b (cenv_ren xi rho)) delta R' /\
    R' (csnd_at (cren xi x) b) (csnd_at (cren xi y) b).
Proof.
  intros Gr Rx Ry Rb D P Hbb Hby.
  destruct (teq_sigma_snd_at l U _ _ _ _ _ _ _ _ _ D) as (RA2 & RB2 & DA2 & DB2 & HS).
  destruct (teq_sigma_rel l U _ _ _ _ _ _ _ _ _ D) as (RA0 & RB0 & TA & TB & HP).
  pose proof (cereg_ren xi _ Gr) as Gx.
  assert (G1 : cereg (cenv_ren xi (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  pose proof (ceenv_ren xi _ _ (ceenv_shift_dvar _ Gr)) as E1.
  (* The domain's relation at the identity stage, at the renamed closure. *)
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 xi dvar) G1 G1) as (MvA & XA).
  assert (DAx : teq_ l U A (cenv_ren xi rho) delta A (cenv_ren xi rho) delta (RA2 xi dvar))
    by (apply MvA; first [exact Gx | exact E1 | apply dcomp_id_l]).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DAx (cereg_mono _ Gx) (cereg_mono _ Gx)) as (_ & SyA & TrA).
  pose proof (Hbb _ _ _ _ DAx Gx) as Hb.
  pose proof (Hby _ _ _ _ DAx Gx) as Hby0.
  destruct (HP _ _ P) as (P1 & P2).
  pose proof (teq_ren l U U_creg U_ext U_ren _ _ _ _ _ _ _ TA Gr Gr xi _ _ _ _ DAx Gx _ _ P1) as Hf0.
  assert (EXx : comp_eq (cren xi (comp_shift dvar x)) (cren xi x)) by (apply comp_eq_ren, comp_eq_shift_dvar, Rx).
  assert (EXy : comp_eq (cren xi (comp_shift dvar y)) (cren xi y)) by (apply comp_eq_ren, comp_eq_shift_dvar, Ry).
  assert (Rx' : creg (cren xi (comp_shift dvar x))) by (apply creg_ren, creg_shift, Rx).
  assert (Ry' : creg (cren xi (comp_shift dvar y))) by (apply creg_ren, creg_shift, Ry).
  assert (Hf : RA2 xi dvar (cfst (cren xi (comp_shift dvar x))) (cfst (cren xi (comp_shift dvar y)))).
  { refine (XA _ _ _ _ Hf0 _ _ _ _).
    - eapply comp_eq_trans; [apply comp_eq_ren_fst | apply comp_eq_fst, comp_eq_sym, EXx].
    - eapply comp_eq_trans; [apply comp_eq_ren_fst | apply comp_eq_fst, comp_eq_sym, EXy].
    - apply creg_fst, Rx'.
    - apply creg_fst, Ry'. }
  assert (Hby1 : RA2 xi dvar b (cfst (cren xi (comp_shift dvar y)))).
  { refine (XA _ _ _ _ Hby0 (comp_eq_refl _) _ Rb (creg_fst _ Ry')); apply comp_eq_fst, comp_eq_sym, EXy. }
  pose proof (TrA _ _ _ Hby1 (SyA _ _ Hf)) as Hbx1.
  (* Each side's second projection at [b] is related to its own, by the conjunct. *)
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr)) as (_ & SyR & TrR).
  pose proof (HS _ _ (TrR _ _ _ P (SyR _ _ P)) x xi dvar b (or_introl eq_refl) Hbx1) as Q1.
  pose proof (HS _ _ (TrR _ _ _ (SyR _ _ P) P) y xi dvar b (or_introl eq_refl) Hby1) as Q3.
  (* The second projections, renamed, are related by the law under renamings. *)
  assert (Gc : cereg (ccons (cfst (cren xi (comp_shift dvar x))) (cenv_ren xi (cenv_shift dvar rho))))
    by (apply cereg_ccons; [apply creg_fst, Rx' | exact G1]).
  assert (Gd : cereg (ccons (cfst (cren xi (comp_shift dvar y))) (cenv_ren xi (cenv_shift dvar rho))))
    by (apply cereg_ccons; [apply creg_fst, Ry' | exact G1]).
  assert (Gcx : cereg (cenv_ren xi (ccons (cfst x) rho))) by (apply cereg_ren, cereg_ccons; [apply creg_fst, Rx | exact Gr]).
  assert (Ecx : ceenv (ccons (cfst (cren xi (comp_shift dvar x))) (cenv_ren xi (cenv_shift dvar rho)))
                  (cenv_ren xi (ccons (cfst x) rho))).
  { intros [| k]; cbn.
    - eapply comp_eq_trans; [apply comp_eq_fst, EXx | apply comp_eq_sym, comp_eq_ren_fst].
    - apply E1. }
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 _ _ _ _ Hf) Gc Gd) as (MvB & XB).
  assert (DBx : teq_ l U B (cenv_ren xi (ccons (cfst x) rho)) delta
                  B (ccons (cfst (cren xi (comp_shift dvar y))) (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta)
                  (RB2 xi dvar (cfst (cren xi (comp_shift dvar x))) (cfst (cren xi (comp_shift dvar y)))))
    by (apply MvB; first [exact Gcx | exact Gd | exact Ecx | apply dcomp_id_l | apply ceenv_refl | apply seq_refl]).
  pose proof (teq_ren l U U_creg U_ext U_ren _ _ _ _ _ _ _ (TB _ _ P1)
                (cereg_ccons _ _ (creg_fst _ Rx) Gr) (cereg_ccons _ _ (creg_fst _ Ry) Gr) xi _ _ _ _ DBx Gd _ _ P2) as Q20.
  assert (Q2 : RB2 xi dvar (cfst (cren xi (comp_shift dvar x))) (cfst (cren xi (comp_shift dvar y)))
                (csnd (cren xi (comp_shift dvar x))) (csnd (cren xi (comp_shift dvar y)))).
  { refine (XB _ _ _ _ Q20 _ _ (creg_snd _ Rx') (creg_snd _ Ry')).
    - eapply comp_eq_trans; [apply comp_eq_ren_snd | apply comp_eq_snd, comp_eq_sym, EXx].
    - eapply comp_eq_trans; [apply comp_eq_ren_snd | apply comp_eq_snd, comp_eq_sym, EXy]. }
  (* The three relations are the family's at [b], by irrelevance. *)
  assert (CA : forall a a', RA2 xi dvar a a' -> creg a /\ creg a')
    by (intros a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (DA2 xi dvar) _ _ Ha)).
  assert (FI := fam_irrel l U U_creg (RA2 xi dvar) (RB2 xi dvar) B _ _ B _ _
           (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA2 xi dvar) (cereg_mono _ G1) (cereg_mono _ G1)))
           CA (cereg_mono _ G1) (cereg_mono _ G1) (DB2 xi dvar)
           (fun a a' Ha => proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB2 _ _ _ _ Ha)
                                    (cereg_mono _ (cereg_ccons _ _ (proj1 (CA _ _ Ha)) G1))
                                    (cereg_mono _ (cereg_ccons _ _ (proj2 (CA _ _ Ha)) G1))))).
  pose proof (proj1 (FI _ _ _ _ Hbx1 Hb Hb _ _) Q1) as Q1'.
  pose proof (proj1 (FI _ _ _ _ Hby1 Hb Hb _ _) Q3) as Q3'.
  pose proof (proj1 (FI _ _ _ _ Hf Hb (SyA _ _ Hbx1) _ _) Q2) as Q2'.
  assert (G0 : cereg (ccons b (cenv_ren xi (cenv_shift dvar rho)))) by (apply cereg_ccons; assumption).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB2 _ _ _ _ Hb) (cereg_mono _ G0) (cereg_mono _ G0))
    as (_ & SyB & TrB).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 _ _ _ _ Hb) G0 G0) as (Mv & X).
  assert (Gb : cereg (ccons b (cenv_ren xi rho))) by (apply cereg_ccons; assumption).
  assert (Eb : ceenv (ccons b (cenv_ren xi (cenv_shift dvar rho))) (ccons b (cenv_ren xi rho)))
    by (apply ceenv_ccons; [apply comp_eq_refl | exact E1]).
  exists (RB2 xi dvar b b); split; [apply Mv; first [exact Gb | exact Eb | apply dcomp_id_l] |].
  refine (X _ _ _ _ (TrB _ _ _ (TrB _ _ _ Q1' Q2') (SyB _ _ Q3')) _ _ _ _).
  - apply comp_eq_snd_at; [exact EXx | apply comp_eq_refl].
  - apply comp_eq_snd_at; [exact EXy | apply comp_eq_refl].
  - apply creg_snd_at; [apply creg_ren, Rx | exact Rb].
  - apply creg_snd_at; [apply creg_ren, Ry | exact Rb].
Qed.
End Sigma.

(** * Examples *)

(** Renaming a computation commutes with shifting it, as the moves of
    a pair under a renaming and a stage use. *)
Example cren_shift_comm xi sigma c : comp_shift sigma (cren xi c) = cren xi (comp_shift sigma c).
Proof. reflexivity. Qed.
