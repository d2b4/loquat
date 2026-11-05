(** Codes of Glue types at a universe in C4's completeness model
    (C4's Norm, part (n3d8g7c4a2b2), docs/plans/c4-norm.md). Read as
    NbeGlueReadings.v says, two such codes are related at the universe
    ([urel_cglue]) when their parts are related at the stages where the
    cofibrations hold, their Glue types are equal at every stage and
    renaming, they read back alike, and they have the Kan clause at
    the decodings ([ukel], hypotheses since part (n3d8h1c3)); their codes persist and are
    natural ([unat_cglue]).

    Source: Written here. C3 (CartesianCircle) has no universes; the
    clauses follow [univ_ccon_lvl] and [unat_ccon_lvl]
    (NbeSemCodesPi.v) off the cofibration and [unat_shift_at]
    (NbeUnatStages.v) on it; from a stage off it to one on it,
    [TEl (var 0)] moves to the part's decoding by [teq_el_cof]
    (NbeElCof.v) ([cglue_off_on]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianInterval.StageDecisions,
    CartesianUniverses.NbeGlueReadings, CartesianUniverses.NbeUnatStages,
    CartesianUniverses.NbeCofLevels, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbePerUnfold, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbeElCof, CartesianUniverses.NbeSubstWk, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision StageDecisions.
From Loquat.CartesianUniverses Require Import NbeUnatStages NbeCofLevels NbePerLaws NbePerUnfold NbeRenLaws
  NbeElCof NbeSubstWk.
From Loquat.CartesianUniverses Require Export NbeGlueReadings.
Import ListNotations.

(** * Natural codes *)

Section Unat.

Variables (l : nat) (c : cof) (t f b : tm) (rho : cenv) (delta : stage).
Hypothesis G : cereg rho.

Let X := ceval (cglue c t f b) rho delta.
Let T := ceval t rho delta.
Let A := TGlue c (TEl t) f (TEl b).

(** The part is related to itself at the universe where the cofibration
    holds, and the Glue type is equal to itself, at every stage and
    renaming. *)
Hypothesis HT : forall xi sigma, decide [] (csubst (dcomp sigma delta) c) = true ->
  urel l (teq l) (ceval t (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (ceval t (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
Hypothesis HA : forall xi sigma,
  cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta).

Lemma creg_cglue : creg X.
Proof. apply creg_eval, G. Qed.

Lemma comp_eq_ren_id d : comp_eq (cren (fun n => n) d) d.
Proof. intros m s; apply rd_ren_id. Qed.

(** From a stage where the cofibration holds, the code is related to
    itself at the universe. *)
Lemma urel_cglue_on sigma : decide [] (csubst (dcomp sigma delta) c) = true ->
  urel l (teq l) (comp_shift sigma X) (comp_shift sigma X).
Proof.
  intros Ds; pose proof (HT (fun n => n) sigma Ds) as H.
  assert (F : ccof (ceval t (cenv_ren (fun n => n) (cenv_shift sigma rho)) (dcomp sigma delta))
                (comp_shift sigma X)).
  { refine (ccof_trans _ _ _ (ccof_comp_eq _ _ _) (ccof_sym _ _ (ccof_cglue_on c t f b rho delta G sigma Ds))).
    refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_ren_eval _ _ _ _)) _).
    refine (comp_eq_trans _ _ _ (comp_eq_ren_id _) _).
    exact (comp_eq_sym _ _ (comp_eq_shift_eval sigma t rho delta G)). }
  exact (urel_cof l (uels_cof l) _ _ _ _ H F F (creg_shift _ _ creg_cglue) (creg_shift _ _ creg_cglue)).
Qed.

(** Off the cofibration at [σ] and on it at [s ∘ σ], [TEl (var 0)] under
    the code shifted to [s ∘ σ] is equal to the shift of the Glue type,
    which unfolds to its part: both read what the part reads. *)
Lemma cglue_off_on xi sigma s : decide [] (csubst (dcomp sigma delta) c) = false ->
  decide [] (csubst (dcomp (dcomp s sigma) delta) c) = true ->
  exists R, teq l (TEl (var 0)) (fun _ => cren xi (comp_shift (dcomp s sigma) X)) dvar
    A (cenv_ren xi (cenv_shift s (ccode_env X sigma))) (dcomp s (dcomp sigma delta)) R.
Proof.
  intros Dsg Ds; set (tau := dcomp s sigma) in *.
  assert (GEr : cereg (cenv_ren xi (cenv_shift tau rho))) by exact (cereg_ren _ _ (cereg_shift _ _ G)).
  assert (GEy : cereg (fun _ : nat => cren xi (comp_shift tau X)))
    by exact (fun _ => creg_ren _ _ (creg_shift _ _ creg_cglue)).
  pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_shift sigma _ G))) as Gss.
  pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma creg_cglue))) as GE1.
  destruct (teq_decode_urel l t _ _ t _ _ GEr GEr (HT xi tau Ds)) as (R0 & D0).
  assert (F : ccof (ceval (var 0) (fun _ : nat => cren xi (comp_shift tau X)) dvar)
                (ceval t (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta))).
  { refine (ccof_trans _ _ _ (ccof_var 0 _ dvar GEy) _).
    refine (ccof_trans _ _ _ (ccof_ren xi _ _ (ccof_cglue_on c t f b rho delta G tau Ds)) _).
    apply ccof_comp_eq; refine (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_eval tau t rho delta G)) _).
    apply comp_eq_ren_eval. }
  pose proof (teq_el_cof l (uels l) (fun i _ => uels_creg l i) (fun i Hi => proj2 (uels_laws l i Hi))
                (fun i Hi => uels_cof l i Hi) _ _ _ _ _ _ _ D0 GEr GEr (var 0) _ dvar GEy F) as D1.
  pose proof (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D1 GEy GEr) _ _ _ _ GEy Gss (ceenv_refl _) (seq_refl _)
                (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_comp s sigma rho G)))
                (dcomp_assoc s sigma delta)) as D2.
  pose proof (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D2 GEy Gss) _ _ GEy GE1 (cenv_cof_refl _)
                (cenv_cof_ren _ _ _ (cenv_cof_shift _ _ _ (cenv_cof_sym _ _
                   (cenv_cof_cglue_off c t f b rho delta G sigma Dsg))))) as D3.
  exists R0; apply (teq_glue_r_any l (uels l) _ _ _ _ _ _ _ D3 (cereg_mono _ GEy)).
  rewrite decide_assoc; exact Ds.
Qed.

(** The codes of a code of a Glue type persist and are natural: on the
    cofibration by the part's, off it by the Glue type's, and from a
    stage off it to one on it by [cglue_off_on]. *)
Theorem unat_cglue : unat (teq l) X.
Proof.
  pose proof creg_cglue as CX.
  split; [| split; [| split]].
  4:{ intros sigma A1 d1 K; destruct (decide [] (csubst (dcomp sigma delta) c)) eqn:Dsg.
      - destruct (ccode_stage_seq _ _ _ _ _ CX (seq_sym _ _ (dcomp_id_l sigma)) K) as (d2 & K2 & S).
        apply (chead_seq _ d2); [first [exact S | exact (seq_sym _ _ S)] |].
        exact (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 (urel_cglue_on _ Dsg)))))) dvar A1 d2 K2).
      - destruct (ccode_cglue_off_eq c t f b rho delta _ _ _ Dsg K) as (-> & ->); exact Dsg. }
  - intros sigma A1 d1 K s.
    destruct (decide [] (csubst (dcomp (dcomp s sigma) delta) c)) eqn:Ds.
    + destruct (univ_at_shift _ _ _ _ (fun n => n) CX CX (proj1 (urel_cglue_on _ Ds)))
        as [(e & He & _) | (A2 & d2 & _ & _ & _ & K2 & _)];
        [right; exists e; exact He | left; exists A2, d2; exact K2].
    + left; exists A, (dcomp (dcomp s sigma) delta); exact (ccode_cglue_off c t f b rho delta _ Ds).
  - intros xi sigma s A1 d1 A2 d2 K1 K2.
    destruct (decide [] (csubst (dcomp sigma delta) c)) eqn:Dsg.
    + exact (proj1 (unat_shift_at l X sigma CX (proj1 (proj2 (proj2 (urel_cglue_on _ Dsg)))) A1 d1 K1)
               xi s A2 d2 K2).
    + destruct (ccode_cglue_off_eq c t f b rho delta _ _ _ Dsg K1) as (-> & ->).
      pose proof (cereg_ren xi _ (cereg_shift s _ (cereg_code _ sigma CX))) as GE1.
      destruct (decide [] (csubst (dcomp (dcomp s sigma) delta) c)) eqn:Ds.
      * destruct (cglue_off_on xi sigma s Dsg Ds) as (R & D); exists R.
        set (tau := dcomp s sigma) in *.
        assert (GEy : cereg (fun _ : nat => cren xi (comp_shift tau X)))
          by exact (fun _ => creg_ren _ _ (creg_shift _ _ CX)).
        destruct (ccode_id_shift _ _ _ _ CX K2) as (d3 & K3 & S3).
        destruct (ccode_cle _ _ _ _ _ (proj2 (ccof_var 0 _ dvar GEy)) (proj2 (ccode_ren _ _ _ _ _) K3))
          as (d4 & K4 & S4).
        pose proof (teq_el_inv l (var 0) _ dvar _ _ _ R A2 d4 GEy D K4) as D1.
        pose proof (cereg_code _ dvar (creg_eval (var 0) _ dvar GEy)) as Gv.
        pose proof (cereg_code _ dvar (creg_ren xi _ (creg_shift tau _ CX))) as Gr.
        pose proof (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D1 Gv GE1) _ _ Gr GE1
                      (cenv_cof_code _ _ dvar (ccof_var 0 _ dvar GEy)) (cenv_cof_refl _)) as D2.
        exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D2 Gr GE1) _ _ _ _
                 (cereg_ren xi _ (cereg_code _ tau CX)) GE1
                 (ceenv_trans _ _ _ (ceenv_code_ren xi _ dvar)
                    (ceenv_ren _ _ _ (ceenv_code_seq X _ _ CX (dcomp_id_l tau))))
                 (seq_sym _ _ (seq_trans _ _ _ S3 S4)) (ceenv_refl _) (seq_refl _)).
      * destruct (ccode_cglue_off_eq c t f b rho delta _ _ _ Ds K2) as (-> & ->).
        destruct (HA xi (dcomp s sigma)) as (R & D); exists R.
        assert (Gr : cereg (cenv_ren xi (cenv_shift (dcomp s sigma) rho))) by apply cereg_ren, cereg_shift, G.
        assert (Gr' : cereg (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))))
          by apply cereg_ren, cereg_shift, cereg_shift, G.
        pose proof (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D Gr Gr) _ _ _ _ Gr Gr' (ceenv_refl _) (seq_refl _)
                      (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))) (dcomp_assoc _ _ _)) as D1.
        apply (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D1 Gr Gr'));
          [apply cereg_ren, cereg_code, CX | exact GE1 | |].
        -- apply cenv_cof_ren, cenv_cof_sym, (cenv_cof_cglue_off c t f b rho delta G _ Ds).
        -- apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym, (cenv_cof_cglue_off c t f b rho delta G _ Dsg).
  - intros xi sigma s A1 d1 e K1 Ke.
    destruct (decide [] (csubst (dcomp sigma delta) c)) eqn:Dsg.
    + exact (proj2 (unat_shift_at l X sigma CX (proj1 (proj2 (proj2 (urel_cglue_on _ Dsg)))) A1 d1 K1)
               xi s e Ke).
    + destruct (ccode_cglue_off_eq c t f b rho delta _ _ _ Dsg K1) as (-> & ->).
      destruct (decide [] (csubst (dcomp (dcomp s sigma) delta) c)) eqn:Ds;
        [exact (cglue_off_on xi sigma s Dsg Ds) |].
      destruct (ccne_ccode _ _ _ _ _ (creg_mono _ CX) Ke (ccode_cglue_off c t f b rho delta _ Ds)).
Qed.

End Unat.

(** * The relation at the universe *)

Section Urel.

Variables (l : nat) (c c' : cof) (t f b t' f' b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').

Let X := ceval (cglue c t f b) rho delta.
Let X' := ceval (cglue c' t' f' b') rho' delta.
Let A := TGlue c (TEl t) f (TEl b).
Let A' := TGlue c' (TEl t') f' (TEl b').

(** The cofibrations agree at every stage; the parts are related at
    the universe where they hold, and the Glue types are equal, at
    every stage and renaming; and the codes read back alike. *)
Hypothesis Dc : forall sigma,
  decide [] (csubst (dcomp sigma delta) c) = decide [] (csubst (dcomp sigma delta) c').
Hypothesis HT : forall xi sigma, decide [] (csubst (dcomp sigma delta) c) = true ->
  urel l (teq l) (ceval t (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (ceval t' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)).
Hypothesis HA : forall xi sigma,
  cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta).
Hypothesis HU : urb_rel l X X'.
Hypothesis HK : ukel (teq l) X.
Hypothesis HK' : ukel (teq l) X'.

Theorem urel_cglue : urel l (teq l) X X'.
Proof.
  pose proof (creg_cglue c t f b rho delta G) as CX; pose proof (creg_cglue c' t' f' b' rho' delta G') as CX'.
  pose proof (fun xi sigma => cereg_ren xi _ (cereg_shift sigma _ G)) as Gs.
  pose proof (fun xi sigma => cereg_ren xi _ (cereg_shift sigma _ G')) as Gs'.
  destruct (urel_per l (fun i Hi => proj1 (uels_laws l i Hi)) (fun i Hi => proj2 (uels_laws l i Hi)))
    as (Sy & Tr).
  unfold urel; split; [| split; [exact HU | split; [| split; [| split; [exact HK | exact HK']]]]].
  - split; [exact CX | split; [exact CX' |]]; intros xi sigma.
    destruct (decide [] (csubst (dcomp sigma delta) c)) eqn:Ds.
    + pose proof (eq_trans (eq_sym (Dc sigma)) Ds) as Ds'.
      assert (F : forall c0 t0 f0 b0 rho0, cereg rho0 -> decide [] (csubst (dcomp sigma delta) c0) = true ->
                ccof (ceval t0 (cenv_ren (fun n => n) (cenv_shift sigma rho0)) (dcomp sigma delta))
                  (comp_shift sigma (ceval (cglue c0 t0 f0 b0) rho0 delta))).
      { intros c0 t0 f0 b0 rho0 G0 D0.
        refine (ccof_trans _ _ _ (ccof_comp_eq _ _ _) (ccof_sym _ _ (ccof_cglue_on c0 t0 f0 b0 rho0 delta G0 sigma D0))).
        refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_ren_eval _ _ _ _)) _).
        refine (comp_eq_trans _ _ _ (comp_eq_ren_id _) _).
        exact (comp_eq_sym _ _ (comp_eq_shift_eval sigma t0 rho0 delta G0)). }
      pose proof (urel_cof l (uels_cof l) _ _ _ _ (HT (fun n => n) sigma Ds) (F c t f b rho G Ds)
                    (F c' t' f' b' rho' G' Ds') (creg_shift _ _ CX) (creg_shift _ _ CX')) as U.
      exact (univ_at_shift _ _ _ _ xi CX CX' (proj1 U)).
    + pose proof (eq_trans (eq_sym (Dc sigma)) Ds) as Ds'.
      right; exists A, (dcomp sigma delta), A', (dcomp sigma delta).
      destruct (HA xi sigma) as (R & D); exists R.
      split; [exact (ccode_cglue_off c t f b rho delta _ Ds) |].
      split; [exact (ccode_cglue_off c' t' f' b' rho' delta _ Ds') |].
      apply (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D (Gs xi sigma) (Gs' xi sigma)));
        [apply cereg_ren, cereg_code, CX | apply cereg_ren, cereg_code, CX' | |];
        apply cenv_cof_ren, cenv_cof_sym; [exact (cenv_cof_cglue_off c t f b rho delta G _ Ds)
                                         | exact (cenv_cof_cglue_off c' t' f' b' rho' delta G' _ Ds')].
  - apply (unat_cglue l c t f b rho delta G).
    + intros xi sigma Ds; exact (Tr _ _ _ (HT xi sigma Ds) (Sy _ _ (HT xi sigma Ds))).
    + intros xi sigma; exact (cteq_refl _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (HA xi sigma)).
  - apply (unat_cglue l c' t' f' b' rho' delta G').
    + intros xi sigma Ds; rewrite <- Dc in Ds.
      exact (Tr _ _ _ (Sy _ _ (HT xi sigma Ds)) (HT xi sigma Ds)).
    + intros xi sigma; exact (cteq_refl _ _ _ _ _ _ _ (Gs' xi sigma) (Gs xi sigma)
                                (cteq_sym _ _ _ _ _ _ _ (Gs xi sigma) (Gs' xi sigma) (HA xi sigma))).
Qed.

End Urel.
