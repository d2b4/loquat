(** The Kan predicate of C5's completeness model against every right
    side, at every closure valid at the points it reaches
    ([ckan_at_valid]; [cvalid], NbeKanValidParts.v), by induction on
    the closure's size, as NbeKanLineAll.v's [ckan_line_ckv_gen]. A
    decoding is NbeKanLineEl.v's [ckan_at_el], [bool], the circle, a
    universe, [nat], the empty type and unit NbeKanCon.v's
    [ckan_at_con_any], and Π, Σ, path, Glue and sum types take their
    parts' predicates, each at an instance of a part that [cvalid_sb]
    moves validity to; a sum's parts at the environments of its
    compositions ([csum_parts_valid], NbeKanSumAny.v's [csum_parts]),
    at a stage whose instances are the sum's ([seq_part_stage]). An
    identity type takes the predicate at the path type of its
    compositions ([cid_parts_valid], NbeKanIdAny.v's [cid_parts]),
    valid there as an instance of the identity type's
    ([seq_id_stage]) and Kan by the case of path types, which asks
    only its type's size. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanValidAny.v
    (CartesianUniverses), whose header gives the sources; the cases at
    sums and identity types are new.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export NbeKanValidParts.
From Loquat.CartesianTarget Require Import NbeKanCon NbeKanSigmaAny NbeKanPathAny NbeKanSumAny NbeKanIdAny
  NbeComId NbeIdPart NbeSumPart NbeKanLineAll SyntaxLaws.
Import ListNotations.

(** * The size of an instance *)

Lemma ty_size_subst A : forall sg, ty_size (ty_subst sg A) = ty_size A.
Proof. induction A; intros sg; cbn [ty_subst ty_size]; auto. Qed.

Lemma ty_size_inst sg tau A : ty_size (ty_subst sg (ty_dsubst tau A)) = ty_size A.
Proof. rewrite ty_size_subst; apply ty_size_dsubst. Qed.

(** * The induction's motive *)

Definition ckan_valid (l : nat) (Y : ty) : Prop :=
  forall P rho delta A1 E1, cvalid Y P -> cereg rho -> cereg E1 ->
  (forall E D, preach rho delta E D -> P E D) -> ckan_at l Y A1 rho E1 delta.

(** * The stages of a sum's parts and an identity type's path type *)

Lemma seq_part_stage D x1 s1 D0 : seq D (dscons x1 (dcomp s1 dvar)) ->
  seq (dcomp D (dup D0)) (dscons x1 (dcomp s1 D0)).
Proof.
  intros HD; refine (seq_trans _ _ _ (dcomp_dup_r_seq D D0) _); intros [| m]; [exact (HD 0) |].
  cbn [dscons]; unfold dcomp; apply dsubst_seq; intros j; exact (HD (S j)).
Qed.

Lemma seq_id_stage r D x1 s1 D0 : seq D (dscons x1 (dcomp s1 dvar)) ->
  seq (dcomp (dscons r D) (dcomp dshift (dup D0))) (dscons x1 (dcomp s1 D0)).
Proof.
  intros HD [| m]; [exact (HD 0) |].
  unfold dcomp, dup; cbn [dscons]; rewrite !dsubst_comp; apply dsubst_seq; intros j; exact (HD (S j)).
Qed.

Section Parts.

Variables (l n : nat).
Hypothesis IH : forall Y, ty_size Y < n -> ckan_valid l Y.

(** An instance of a valid type, at variables, at a line whose points' instances are points of the type. *)
Lemma ckan_inst A P (xi : nat -> nat) tau rho1 delta1 A1 E1 : ty_size A < n -> cvalid A P -> cereg rho1 -> cereg E1 ->
  (forall E D, preach rho1 delta1 E D -> exists D2, seq (dcomp D tau) D2 /\ P (fun k => E (xi k)) D2) ->
  ckan_at l (ty_subst (fun n => var (xi n)) (ty_dsubst tau A)) A1 rho1 E1 delta1.
Proof.
  intros Hn HV G G1 HP.
  apply (IH _ (eq_ind_r (fun m => m < n) Hn (ty_size_inst _ _ _)) (preach rho1 delta1)); [| exact G | exact G1 | exact (fun _ _ H => H)].
  apply (cvalid_sb _ P); [exact HV |].
  intros E D Hp; destruct (HP _ _ Hp) as (D2 & Q & Hq); destruct (preach_form _ _ _ _ G Hp) as (GE & _).
  exists (fun k => E (xi k)), D2; split; [exact Hq | exact (cclo_sb_vars _ _ _ _ _ _ GE Q)].
Qed.

Lemma ckan_dsubst A P tau rho1 delta1 A1 E1 : ty_size A < n -> cvalid A P -> cereg rho1 -> cereg E1 ->
  (forall E D, preach rho1 delta1 E D -> exists D2, seq (dcomp D tau) D2 /\ P E D2) ->
  ckan_at l (ty_dsubst tau A) A1 rho1 E1 delta1.
Proof.
  intros Hn HV G G1 HP; rewrite <- (ty_subst_vars_id (ty_dsubst tau A)).
  exact (ckan_inst A P (fun n => n) tau rho1 delta1 A1 E1 Hn HV G G1 HP).
Qed.

(** A family's instance at a term in a type related to itself at each point of [P]. *)
Lemma ckan_fam A B P rho delta rho2 (xi : nat -> nat) DF u B1 E1 : ty_size B < n -> cereg rho -> cereg rho2 -> cereg E1 ->
  (forall E D, preach rho delta E D -> P E D) -> (forall E D, P E D -> exists l, cteq l A E D A E D) ->
  kreach rho rho delta (fun k => rho2 (xi k)) (fun k => rho2 (xi k)) DF ->
  (forall s x, cper A (cenv_shift s (fun k => rho2 (xi k))) (dscons x (dcomp s DF))
     (ceval u (cenv_shift s rho2) (dscons x (dcomp s DF))) (ceval u (cenv_shift s rho2) (dscons x (dcomp s DF)))) ->
  cvalid B (pts_cons A P) ->
  ckan_at l (ty_subst (scons u (fun n => var (xi n))) B) B1 rho2 E1 DF.
Proof.
  intros Hn G G2 G1 HP HS K Hu HV.
  rewrite <- (ty_dsubst_id B).
  apply (IH _ (eq_ind_r (fun m => m < n) Hn (ty_size_inst _ _ _)) (preach rho2 DF)); [| exact G2 | exact G1 | exact (fun _ _ H => H)].
  apply (cvalid_sb _ (pts_cons A P)); [exact HV |].
  intros E D Hp; destruct (preach_form _ _ _ _ G2 Hp) as (GE & xi1 & s1 & x1 & HE & HD).
  rewrite ty_dsubst_id.
  exists (ccons (ceval u E D) (fun k => E (xi k))), D; split; [| exact (cclo_sb_inst _ _ _ _ _ GE)].
  set (X := cenv_shift s1 (fun k => rho2 (xi k))).
  assert (GX : cereg X) by (intros k; apply creg_shift, G2).
  assert (GE0 : cereg (fun k => E (xi k))) by (intros k; apply GE).
  assert (Q0 : ceenv (fun k => E (xi k)) (cenv_ren xi1 X)) by (intros k; exact (HE (xi k))).
  assert (Hq : P (fun k => E (xi k)) D).
  { apply HP, (preach_intro _ _ _ _ _ _ xi1 s1 x1 K GE0 Q0 HD). }
  exists (ceval u E D), (fun k => E (xi k)); split; [reflexivity | split; [exact Hq |]].
  destruct (HS _ _ Hq) as (l0 & T).
  set (D3 := dscons x1 (dcomp s1 DF)) in *.
  set (F2 := cenv_shift s1 rho2) in *.
  assert (GF2 : cereg F2) by (apply cereg_shift, G2).
  assert (GR : cereg (cenv_ren xi1 (cenv_shift dvar X))) by (apply cereg_ren, cereg_shift, GX).
  assert (Q1 : ceenv (cenv_ren xi1 (cenv_shift dvar X)) (fun k => E (xi k))).
  { exact (ceenv_trans _ _ _ (ceenv_ren xi1 _ _ (ceenv_shift_dvar _ GX)) (ceenv_sym _ _ Q0)). }
  assert (S1 : seq (dcomp dvar D3) D) by exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ HD)).
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE0 GE0 GR GE0 (ceenv_sym _ _ Q1) (seq_sym _ _ S1) (ceenv_refl _) (seq_refl _) T) as T1.
  pose proof (cper_kripke _ _ _ _ xi1 dvar _ _ _ _ _ GX GE0 T1 (Hu s1 x1)) as P1.
  apply (cper_eenv _ _ _ _ _ _ _ GR GE0 Q1 S1) in P1.
  assert (C : comp_eq (cren xi1 (comp_shift dvar (ceval u F2 D3))) (ceval u E D)).
  { refine (comp_eq_trans _ _ _ (comp_eq_eval_kripke _ _ _ _ _ GF2) _).
    apply comp_eq_eval; [| exact S1].
    refine (ceenv_trans _ _ _ (ceenv_ren xi1 _ _ (ceenv_shift_dvar _ GF2)) (ceenv_sym _ _ HE)). }
  pose proof (creg_eval u E D GE) as RE.
  exact (cper_ext _ _ _ _ _ _ _ GE0 C C RE RE P1).
Qed.

(** ** Π *)

Lemma seq_point_dup_shift D x1 s1 x T : seq D (dscons x1 (dcomp s1 (dscons x T))) ->
  seq (dcomp D (dup dshift)) (dscons x1 (dcomp s1 T)).
Proof. intros HD [| m]; [exact (HD 0) | exact (HD (S (S m)))]. Qed.

Lemma cpi_parts_valid A B P rho delta : ty_size A < n -> ty_size B < n -> cvalid (TPi A B) P -> cereg rho ->
  (forall E D, preach rho delta E D -> P E D) -> cpi_parts l A B rho delta.
Proof.
  intros HnA HnB (HS & VA & VB) G HP; split; intros xi sigma z e He; destruct (cper_reg _ _ _ _ _ He) as (Re & _);
    pose proof (kreach_ren1 rho rho delta xi sigma) as K0;
    assert (GF : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G);
    assert (GC : cereg (ccons e (cenv_ren xi (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
  - intros s x A1 E1 G1; rewrite ty_dsubst_ren, ty_ren_vars.
    apply (ckan_inst A P); [exact HnA | exact VA | apply cereg_shift, GC | exact G1 |].
    intros E D Hp; destruct (preach_form _ _ _ _ (cereg_shift s _ GC) Hp) as (GE & xi1 & s1 & x1 & HE & HD).
    exists (dcomp D (dup dshift)); split; [apply seq_refl |].
    apply HP, (preach_intro _ _ _ _ _ _ xi1 s1 x1 (kreach_shift _ _ _ s _ _ _ K0)); [intros k; apply GE | intros k; exact (HE (S k)) |].
    exact (seq_point_dup_shift _ _ _ _ _ HD).
  - intros u Hu B1 E1 G1.
    refine (ckan_fam A B P rho delta _ S _ u B1 E1 HnB G GC G1 HP HS K0 _ VB).
    intros s x; exact (proj1 (cper_ty_ren _ _ _ _ _ _ (cereg_shift s _ GC)) (Hu s x)).
Qed.

(** ** Σ *)

Lemma csigma_parts_valid A B P rho delta : ty_size A < n -> ty_size B < n -> cvalid (TSigma A B) P -> cereg rho ->
  (forall E D, preach rho delta E D -> P E D) -> csigma_parts l A B rho delta.
Proof.
  intros HnA HnB (HS & VA & VB) G HP; split; [| split].
  - intros A1 E1 G1; rewrite <- (ty_dsubst_id A).
    apply (ckan_dsubst A P); [exact HnA | exact VA | exact G | exact G1 |].
    intros E D Hp; exists D; split; [exact (dcomp_id_r _) | exact (HP _ _ Hp)].
  - intros sigma y A1 E1 G1.
    apply (ckan_dsubst A P); [exact HnA | exact VA | apply cereg_shift, G | exact G1 |].
    intros E D Hp; destruct (preach_form _ _ _ _ (cereg_shift sigma _ G) Hp) as (GE & xi1 & s1 & x1 & HE & HD).
    exists (dcomp D (dup dshift)); split; [apply seq_refl |].
    apply HP, (preach_intro _ _ _ _ _ _ xi1 s1 x1 (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) GE HE).
    exact (seq_point_dup_shift _ _ _ _ _ HD).
  - intros u Hu B1 E1 G1.
    exact (ckan_fam A B P rho delta rho (fun n => n) delta u B1 E1 HnB G G G1 HP HS (kreach_refl _ _ _) Hu VB).
Qed.

(** ** Path types *)

Lemma cpath_parts_valid A a0 a1 P rho delta : ty_size A < n -> cvalid (TPath A a0 a1) P -> cereg rho ->
  (forall E D, preach rho delta E D -> P E D) -> cpath_parts l A rho delta.
Proof.
  intros HnA VA G HP sigma y A1 E1 G1.
  apply (ckan_dsubst A (pts_dim P)); [exact HnA | exact VA | apply cereg_shift, G | exact G1 |].
  intros E D Hp; destruct (preach_form _ _ _ _ (cereg_shift sigma _ G) Hp) as (GE & xi1 & s1 & x1 & HE & HD).
  exists (dscons (D 1) (dscons (D 0) (fun m => D (S (S m))))); split; [intros [| [| m]]; reflexivity |].
  exists (D 1), (dscons (D 0) (fun m => D (S (S m)))); split; [reflexivity |].
  apply HP, (preach_intro _ _ _ _ _ _ xi1 s1 x1 (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) GE HE).
  intros [| m]; [exact (HD 0) | exact (HD (S (S m)))].
Qed.

(** ** Glue types *)

Lemma cglue_reach X (Q : stage -> Prop) P P' rho delta : ty_size X < n -> cvalid X P' -> cereg rho ->
  (forall E D, preach rho delta E D -> P E D) -> (forall E D, P E D -> Q D -> P' E D) ->
  (forall D D', seq D D' -> Q D' -> Q D) -> ckan_reach l Q X rho delta.
Proof.
  intros Hn VX G HP HQ HQs zeta E0 D0 A1 E1 GE0 GE1 H.
  apply (ckan_dsubst X P'); [exact Hn | exact VX | exact GE0 | exact GE1 |].
  intros E D Hp; destruct (preach_form _ _ _ _ GE0 Hp) as (GE & xi1 & s1 & x1 & HE & HD).
  destruct (H s1 x1) as (sigma0 & x0 & Q0 & S0 & Hq).
  assert (S1 : seq (dcomp D zeta) (dscons x0 (dcomp sigma0 delta)))
    by exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ HD (seq_refl _)) S0).
  exists (dcomp D zeta); split; [apply seq_refl |].
  apply HQ; [| exact (HQs _ _ S1 Hq)].
  apply HP, (preach_intro _ _ _ _ _ _ xi1 sigma0 x0 (kreach_refl _ _ _) GE); [| exact S1].
  exact (ceenv_trans _ _ _ HE (ceenv_ren xi1 _ _ Q0)).
Qed.

Lemma cglue_parts_valid a T f B P rho delta : ty_size T < n -> ty_size B < n -> cvalid (TGlue a T f B) P -> cereg rho ->
  (forall E D, preach rho delta E D -> P E D) -> cglue_parts l a T B rho delta.
Proof.
  intros HnT HnB (VT & VB) G HP; split.
  - apply (cglue_reach T _ P (pts_on a P)); try assumption.
    + intros E D Hp Hd; split; assumption.
    + intros D D' Q Hd; rewrite (decide_seq a _ _ Q); exact Hd.
  - apply (cglue_reach B _ P P); try assumption.
    + intros E D Hp _; exact Hp.
    + intros; exact I.
Qed.

(** ** Sums *)

(** A part's type is an instance of the part at variables, at a stage
    whose points' instances are the sum's. *)
Lemma csum_parts_valid A B P rho delta : ty_size A < n -> ty_size B < n -> cvalid (TSum A B) P -> cereg rho ->
  (forall E D, preach rho delta E D -> P E D) -> csum_parts l A B rho delta.
Proof.
  intros HnA HnB (VA & VB) G HP bp sigma s b t X E GE.
  pose proof (cereg_shift s _ (cereg_shift sigma _ G)) as GF.
  unfold part_ty; rewrite ty_ren_vars.
  apply (ckan_inst (spart bp A B) P); [destruct bp; assumption | destruct bp; assumption | apply cereg_part_env, GF | exact GE |].
  intros E' D' Hp; destruct (preach_form _ _ _ _ (cereg_part_env b t _ _ GF) Hp) as (GE' & xi1 & s1 & x1 & HE & HD).
  exists (dscons x1 (dcomp s1 (dcomp s (dcomp sigma delta)))); split; [exact (seq_part_stage _ _ _ _ HD) |].
  apply HP, (preach_intro _ _ _ _ _ _ xi1 s1 x1 (kreach_shift _ _ _ s _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _))));
    [intros k; apply GE' | intros k; exact (HE (S (S k))) | apply seq_refl].
Qed.

(** ** Identity types *)

(** The path type of an identity type's composition is valid at the
    points of its environment, its type an instance of the identity
    type's at variables; so it is Kan by the case of path types, whose
    type is of the identity type's size. *)
Lemma cid_parts_valid A a0 a1 P rho delta : ty_size A < n -> cvalid (TId A a0 a1) P -> cereg rho ->
  (forall E D, preach rho delta E D -> P E D) -> cid_parts l A a0 a1 rho delta.
Proof.
  intros HnA VA G HP sigma s b t X E GE.
  pose proof (cereg_shift s _ (cereg_shift sigma _ G)) as GF.
  pose proof (cereg_id_env b t _ (dcomp s (dcomp sigma delta)) GF) as G1.
  assert (V : cvalid (id_line (dcomp s (dcomp sigma delta)) A a0 a1)
    (preach (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) dvar)).
  { unfold id_line, ty_dshift, part_ty; cbn [cvalid]; rewrite ty_dsubst_ren, ty_dsubst_comp, ty_ren_vars.
    apply (cvalid_sb _ P); [exact VA |].
    intros E' D' (r & D'' & -> & Hp); destruct (preach_form _ _ _ _ G1 Hp) as (GE' & xi1 & s1 & x1 & HE & HD).
    exists (fun k => E' (S (S k))), (dscons x1 (dcomp s1 (dcomp s (dcomp sigma delta)))); split.
    - apply HP, (preach_intro _ _ _ _ _ _ xi1 s1 x1
        (kreach_shift _ _ _ s _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _))));
        [intros k; apply GE' | intros k; exact (HE (S (S k))) | apply seq_refl].
    - exact (cclo_sb_vars _ _ _ _ _ _ GE' (seq_id_stage _ _ _ _ _ HD)). }
  assert (Hn : ty_size (ty_dshift (part_ty (dcomp s (dcomp sigma delta)) A)) < n).
  { unfold ty_dshift, part_ty; rewrite ty_dsubst_ren, ty_ren_vars, ty_size_inst, ty_size_dsubst; exact HnA. }
  unfold id_line in V |- *; apply ckan_at_path_parts_any;
    [exact G1 | exact GE | exact (cpath_parts_valid _ _ _ _ _ _ Hn V G1 (fun _ _ H => H)) |].
  intros sigma'; refine (cpath_parts_valid _ _ _
    (preach (cenv_shift sigma' (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))) dvar) _ _ _
    (cvalid_later _ _ _ _ _ _ V G1 (kreach_shift _ _ _ sigma' _ _ _ (kreach_refl _ _ _)) (fun _ _ H => H))
    (cereg_shift _ _ G1) (fun _ _ H => H)).
  rewrite ty_size_dsubst; exact Hn.
Qed.

End Parts.

Lemma preach_shift rho delta s x : cereg rho -> preach rho delta (cenv_shift s rho) (dscons x (dcomp s delta)).
Proof.
  intros G; apply (preach_intro _ _ rho delta _ _ (fun n => n) s x (kreach_refl _ _ _)); [apply cereg_shift, G | | apply seq_refl].
  exact (ceenv_sym _ _ (ceenv_ren_id _)).
Qed.

(** * Every valid closure *)

Theorem ckan_valid_all l X : ckan_valid l X.
Proof.
  induction X as [X IH] using ty_size_ind.
  destruct X as [| A B | A B | A a0 a1 | a T f B | | j | t | | | | A B | A a0 a1]; intros P rho delta A1 E1 HV G G1 HP.
  - exact (ckan_at_bool_any _ _ _ _ _ G G1).
  - assert (HA : ty_size A < ty_size (TPi A B)) by (cbn [ty_size]; lia).
    assert (HB : ty_size B < ty_size (TPi A B)) by (cbn [ty_size]; lia).
    apply ckan_at_pi_parts_any; [exact G | exact G1 | exact (cpi_parts_valid _ _ IH _ _ _ _ _ HA HB HV G HP) |].
    intros sigma.
    refine (cpi_parts_valid _ _ IH _ _ (preach (cenv_shift sigma rho) dvar) _ _ _ _ (cvalid_later (TPi A B) _ _ _ _ _ HV G (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) HP) (cereg_shift _ _ G) (fun _ _ H => H));
      rewrite ty_size_dsubst; assumption.
  - assert (HA : ty_size A < ty_size (TSigma A B)) by (cbn [ty_size]; lia).
    assert (HB : ty_size B < ty_size (TSigma A B)) by (cbn [ty_size]; lia).
    apply ckan_at_sigma_parts_any; [exact G | exact G1 | exact (csigma_parts_valid _ _ IH _ _ _ _ _ HA HB HV G HP) |].
    intros sigma.
    refine (csigma_parts_valid _ _ IH _ _ (preach (cenv_shift sigma rho) dvar) _ _ _ _ (cvalid_later (TSigma A B) _ _ _ _ _ HV G (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) HP) (cereg_shift _ _ G) (fun _ _ H => H));
      rewrite ty_size_dsubst; assumption.
  - assert (HA : ty_size A < ty_size (TPath A a0 a1)) by (cbn [ty_size]; lia).
    apply ckan_at_path_parts_any; [exact G | exact G1 | exact (cpath_parts_valid _ _ IH _ _ _ _ _ _ HA HV G HP) |].
    intros sigma.
    refine (cpath_parts_valid _ _ IH _ _ _ (preach (cenv_shift sigma rho) dvar) _ _ _ (cvalid_later (TPath A a0 a1) _ _ _ _ _ HV G (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) HP) (cereg_shift _ _ G) (fun _ _ H => H)).
    rewrite ty_size_dsubst; assumption.
  - assert (HT : ty_size T < ty_size (TGlue a T f B)) by (cbn [ty_size]; lia).
    assert (HB : ty_size B < ty_size (TGlue a T f B)) by (cbn [ty_size]; lia).
    exact (ckan_at_glue_parts_any _ _ _ _ _ _ _ _ G G1 (cglue_parts_valid _ _ IH _ _ _ _ _ _ _ HT HB HV G HP) _).
  - exact (ckan_at_s1_any _ _ _ _ _ G G1).
  - exact (ckan_at_univ_any _ _ _ _ _ _ G G1).
  - destruct HV as (j & Hj).
    apply (ckan_at_el _ j _ _ _ _ _ G G1).
    intros sigma x; exact (Hj _ _ (HP _ _ (preach_shift _ _ _ _ G))).
  - exact (ckan_at_nat_any _ _ _ _ _ G G1).
  - exact (ckan_at_empty_any _ _ _ _ _ G G1).
  - exact (ckan_at_unit_any _ _ _ _ _ G G1).
  - assert (HA : ty_size A < ty_size (TSum A B)) by (cbn [ty_size]; lia).
    assert (HB : ty_size B < ty_size (TSum A B)) by (cbn [ty_size]; lia).
    apply ckan_at_sum_parts_any; [exact G | exact G1 | exact (csum_parts_valid _ _ IH _ _ _ _ _ HA HB HV G HP) |].
    intros sigma.
    refine (csum_parts_valid _ _ IH _ _ (preach (cenv_shift sigma rho) dvar) _ _ _ _
      (cvalid_later (TSum A B) _ _ _ _ _ HV G (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) HP)
      (cereg_shift _ _ G) (fun _ _ H => H)); rewrite ty_size_dsubst; assumption.
  - assert (HA : ty_size A < ty_size (TId A a0 a1)) by (cbn [ty_size]; lia).
    apply ckan_at_id_parts_any; [exact G | exact G1 | exact (cid_parts_valid _ _ IH _ _ _ _ _ _ HA HV G HP) |].
    intros sigma.
    refine (cid_parts_valid _ _ IH _ _ _ (preach (cenv_shift sigma rho) dvar) _ _ _
      (cvalid_later (TId A a0 a1) _ _ _ _ _ HV G (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) HP)
      (cereg_shift _ _ G) (fun _ _ H => H)); rewrite ty_size_dsubst; assumption.
Qed.

(** The theorem, at the points of the closure's lines themselves. *)
Corollary ckan_at_valid l X A1 rho E1 delta : cereg rho -> cereg E1 -> cvalid X (preach rho delta) ->
  ckan_at l X A1 rho E1 delta.
Proof. intros G G1 HV; exact (ckan_valid_all l X _ _ _ _ _ HV G G1 (fun _ _ H => H)). Qed.

(** * Examples *)

(** A Π type of [bool]s is valid, and so Kan, at every closure. *)
Example ckan_at_valid_pi_bool l A1 rho E1 delta : cereg rho -> cereg E1 -> ckan_at l (TPi TBool TBool) A1 rho E1 delta.
Proof.
  intros G G1; apply ckan_at_valid; [exact G | exact G1 |].
  split; [| exact (Logic.conj I I)].
  intros E D _; exists 0, bool_rel; apply teq_bool; intros c c'; reflexivity.
Qed.

(** A decoding is valid where its code is related at one universe. *)
Example ckan_at_valid_el l j t A1 rho E1 delta : cereg rho -> cereg E1 ->
  (forall E D, preach rho delta E D -> exists c, cper (TU j) E D (ceval t E D) c) ->
  ckan_at l (TEl t) A1 rho E1 delta.
Proof. intros G G1 H; apply ckan_at_valid; [exact G | exact G1 | exists j; exact H]. Qed.
