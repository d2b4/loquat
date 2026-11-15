(** A closure of C5's completeness model ([teq_], NbePer.v) has a
    derivation of the gluing family (Gluing.v), at every level and
    stage: an induction on the model's derivation, on its left
    closure, with the parts of Π, Σ, path, sum, identity and Glue
    types given as total relations (GluingTotal.v), since the
    induction gives each only as an existential. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingTeq.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingFamilyRen.
From Loquat.CartesianTarget Require Import NbeRegularRead.
Import ListNotations.

(** * Existence *)

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** A closure's derivation, at its total relations. *)
  Lemma glu_total_of A rho delta : cereg rho -> (exists P E, glu_ l G A rho delta P E) ->
    glu_ l G A rho delta (gtot l G A rho delta) (etot l G A rho delta).
  Proof. intros Gr (P & E & D); exact (glu_total l G Gext _ _ _ _ _ D Gr). Qed.

  (** A derivation at a Π or Σ type, from one at each of its parts. *)
  Lemma glu_parts_total A B rho delta : cereg rho ->
    (forall xi s, exists P E, glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) P E) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       exists P E, glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) P E) ->
    (forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
       (gtot l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta))
       (etot l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta))) /\
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta)
         (gtot l G B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta))
         (etot l G B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta))).
  Proof.
    intros Gr HA HB; assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)); split.
    - intros xi s; exact (glu_total_of _ _ _ (Rr xi s) (HA xi s)).
    - intros xi s x Hx; exact (glu_total_of _ _ _
        (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (Rr xi s)) (HB xi s x Hx)).
  Qed.
End Family.

(** Every closure of the completeness model has a derivation. *)
Theorem glu_of_teq l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  exists P E, glu l A rho delta P E.
Proof.
  assert (Gx := fun k (_ : k < l) => gels_ext l k).
  unfold teq, glu.
  induction 1 as
    [ rho delta rho' delta' R HR | rho delta rho' delta' R HR | rho delta rho' delta' R HR
    | rho delta rho' delta' R HR | rho delta rho' delta' R HR | j rho delta rho' delta' R Hj HR
    | A B rho delta A' B' rho' delta' RA RB R HA IHA HB IHB HR
    | A B rho delta A' B' rho' delta' RA0 RB0 RA RB R HA0 IHA0 HB0 IHB0 HA IHA HB IHB HF HR
    | A a0 a1 rho delta A' a0' a1' rho' delta' RA RA0 RA1 R HA IHA HA0 IHA0 HA1 IHA1 H0 H1 HR
    | A B rho delta A' B' rho' delta' RA RB R HA IHA HB IHB HR HrA HrB
    | A a0 a1 rho delta A' a0' a1' rho' delta' RA RP R HA IHA HB IHB HR H0 H1 Hr
    | a T f B rho delta a' T' f' B' rho' delta' RB0 RB RT RT2 R RE Hoff Hoff' Hdec HB0 IHB0 HB IHB
        HT IHT HT2 IHT2 Hm H1 H2 H3 H4 HR HE IHE Hf
    | a T f B rho delta A' rho' delta' R Hon HT IHT
    | A rho delta a' T' f' B' rho' delta' R Hl Hon HT IHT
    | t rho delta A' rho' delta' Rn R Hc HD IHD HN IHN HM IHM Hh
    | A rho delta t' rho' delta' Rn R Hl Hc HD IHD HN IHN HM IHM Hh
    | t rho delta t' rho' delta' Rs R Rq Rq' He Hs Hr IHr HR Hc1 Hq IHq Hc2 Hq' IHq' Hn IHn Hn' IHn' Hh Hh' ];
    intros Gr Gr'.
  - do 2 eexists; apply glu_bool; [apply gty_same_refl | apply gtm_same_refl].
  - do 2 eexists; apply glu_s1; [apply gty_same_refl | apply gtm_same_refl].
  - do 2 eexists; apply glu_nat; [apply gty_same_refl | apply gtm_same_refl].
  - do 2 eexists; apply glu_empty; [apply gty_same_refl | apply gtm_same_refl].
  - do 2 eexists; apply glu_unit; [apply gty_same_refl | apply gtm_same_refl].
  - do 2 eexists; apply glu_univ; [exact Hj | apply gty_same_refl | apply gtm_same_refl].
  - assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    assert (Rr' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
    destruct (glu_parts_total l (gels l) Gx A B rho delta Gr
      (fun xi s => IHA xi s (Rr xi s) (Rr' xi s))
      (fun xi s x Hx => let Rx := proj1 (cper_reg _ _ _ _ _ Hx) in
         IHB xi s x x (proj1 (cper_iff l _ _ _ _ _ _ _ x x (Rr xi s) (Rr' xi s) (HA xi s)) Hx)
           (cereg_ccons _ _ Rx (Rr xi s)) (cereg_ccons _ _ Rx (Rr' xi s)))) as [FA FB].
    do 2 eexists; refine (glu_pi _ _ _ _ _ _ _ _ _ _ _ _ FA FB (gty_same_refl _) (gtm_same_refl _)).
  - assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    assert (Rr' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
    destruct (glu_parts_total l (gels l) Gx A B rho delta Gr
      (fun xi s => IHA xi s (Rr xi s) (Rr' xi s))
      (fun xi s x Hx => let Rx := proj1 (cper_reg _ _ _ _ _ Hx) in
         IHB xi s x x (proj1 (cper_iff l _ _ _ _ _ _ _ x x (Rr xi s) (Rr' xi s) (HA xi s)) Hx)
           (cereg_ccons _ _ Rx (Rr xi s)) (cereg_ccons _ _ Rx (Rr' xi s)))) as [FA FB].
    do 2 eexists; refine (glu_sigma _ _ _ _ _ _ _ _ _ _ _ _ FA FB (gty_same_refl _) (gtm_same_refl _)).
  - assert (FA : forall s r, glu_ l (gels l) A (cenv_shift s rho) (dscons r (dcomp s delta))
      (gtot l (gels l) A (cenv_shift s rho) (dscons r (dcomp s delta)))
      (etot l (gels l) A (cenv_shift s rho) (dscons r (dcomp s delta))))
      by (intros s r; exact (glu_total_of l _ Gx _ _ _ (cereg_shift _ _ Gr)
            (IHA s r (cereg_shift _ _ Gr) (cereg_shift _ _ Gr')))).
    do 2 eexists; refine (glu_path _ _ _ _ _ _ _ _ _ _ _ FA (gty_same_refl _) (gtm_same_refl _)).
  - assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    assert (Rr' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
    assert (FA := fun xi s => glu_total_of l _ Gx _ _ _ (Rr xi s) (IHA xi s (Rr xi s) (Rr' xi s))).
    assert (FB := fun xi s => glu_total_of l _ Gx _ _ _ (Rr xi s) (IHB xi s (Rr xi s) (Rr' xi s))).
    do 2 eexists; refine (glu_sum _ _ _ _ _ _ _ _ _ _ _ _ FA FB (gty_same_refl _) (gtm_same_refl _)).
  - assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
    assert (Rr' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
    assert (FA := fun xi s => glu_total_of l _ Gx _ _ _ (Rr xi s) (IHA xi s (Rr xi s) (Rr' xi s))).
    assert (FB := fun xi s => glu_total_of l _ Gx _ _ _ (Rr xi s) (IHB xi s (Rr xi s) (Rr' xi s))).
    do 2 eexists; refine (glu_id _ _ _ _ _ _ _ _ _ _ _ _ _ FA FB (gty_same_refl _) (gtm_same_refl _)).
  - assert (Gs := fun s => cereg_shift s _ Gr); assert (Gs' := fun s => cereg_shift s _ Gr').
    assert (DB : forall s, glu_ l (gels l) B (cenv_shift s rho) (dcomp s delta)
        (gtot l (gels l) B (cenv_shift s rho) (dcomp s delta))
        (etot l (gels l) B (cenv_shift s rho) (dcomp s delta)))
      by (intros s; exact (glu_total_of l _ Gx _ _ _ (Gs s) (IHB s (Gs s) (Gs' s)))).
    assert (FT : forall s, decide [] (csubst (dcomp s delta) a) = true ->
      glu_ l (gels l) T (cenv_shift s rho) (dcomp s delta)
        (gtot l (gels l) T (cenv_shift s rho) (dcomp s delta))
        (etot l (gels l) T (cenv_shift s rho) (dcomp s delta)))
      by (intros s Hs; exact (glu_total_of l _ Gx _ _ _ (Gs s) (IHT s Hs (Gs s) (Gs' s)))).
    assert (FF : forall s, decide [] (csubst (dcomp s delta) a) = true ->
      glu_ l (gels l) (equiv T B) (cenv_shift s rho) (dcomp s delta)
        (gtot l (gels l) (equiv T B) (cenv_shift s rho) (dcomp s delta))
        (etot l (gels l) (equiv T B) (cenv_shift s rho) (dcomp s delta)))
      by (intros s Hs; exact (glu_total_of l _ Gx _ _ _ (Gs s) (IHE s Hs (Gs s) (Gs' s)))).
    do 2 eexists; refine (glu_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoff DB FT FF (gty_same_refl _) (gtm_same_refl _)).
  - destruct (IHT Gr Gr') as (P & E & D); exists P, E; exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ Hon D).
  - exact (IHT Gr Gr').
  - destruct (proj1 Hc) as (A1 & delta1 & Hc0).
    destruct (IHD _ _ Hc0 (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr') as (P & E & D).
    exists P, E; exact (glu_el _ _ _ _ _ _ _ _ _ Hc0 D).
  - destruct (proj1 Hc) as (A1 & delta1 & Hc0).
    exact (IHD _ _ Hc0 Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))).
  - destruct He as (e & e' & H1 & _).
    do 2 eexists; apply (glu_ne _ _ _ _ _ e _ _ H1); [apply gty_same_refl | apply gtm_same_refl].
Qed.

(** And at its right-hand closure. *)
Corollary glu_of_teq_r l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  exists P E, glu l A' rho' delta' P E.
Proof.
  intros D G G'.
  exact (glu_of_teq _ _ _ _ _ _ _ _ (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ G) (cereg_mono _ G'))) G' G).
Qed.

(** ... and at every stage. *)
Corollary glu_of_teq_shift l A rho delta A' rho' delta' R tau :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  exists P E, glu l A (cenv_shift tau rho) (dcomp tau delta) P E.
Proof.
  intros D Gr Gr'; destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr' tau) as (R' & D' & _).
  exact (glu_of_teq _ _ _ _ _ _ _ _ D' (cereg_shift _ _ Gr) (cereg_shift _ _ Gr')).
Qed.

(** A closure related to itself in the model has one, by [cper]. *)
Corollary glu_of_cper A rho delta c c' : cereg rho -> cper A rho delta c c' ->
  exists l P E, glu l A rho delta P E.
Proof.
  intros Gr (l & R & D & _); destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P & E & H).
  exists l, P, E; exact H.
Qed.

(** * Examples *)

(** [bool]'s closure has a derivation, at any stage. *)
Example glu_of_teq_bool l rho delta tau (Gr : cereg rho) :
  exists P E, glu l TBool (cenv_shift tau rho) (dcomp tau delta) P E.
Proof.
  refine (glu_of_teq_shift l TBool rho delta TBool rho delta bool_rel tau _ Gr Gr).
  apply teq_bool; intros c c'; reflexivity.
Qed.
