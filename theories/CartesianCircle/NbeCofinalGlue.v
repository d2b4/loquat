(** The cofinal order of C3's computations, toward the theorem of
    NbeCofinal.v that the relations of NbePer.v respect it: cofinal
    equivalence of computations and environments ([ccof], [cenv_cof]),
    preserved by shifting, renaming, application, the projections, path
    application, [unglue] and evaluation; the statements [cper_cle_at]
    and [cteq_cle_at] of the theorem at one type, and their proof at a
    Glue type from those at its parts [T] and [B].

    Source: Written here, following C2's NbeCofinalGlue.v
    (CartesianGlue), with the circle among the types, and through it
    C1c's NbeCofinal.v (CartesianPiSigma), whose definitions, lemmas and statements these
    are, with the laws of [unglue] and the case of Glue types; split
    from NbeCofinal.v for the line guideline, as NbeSimGlue.v is from
    NbeSim.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePerExt, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NbePerExt.

Import ListNotations.

(** * Cofinal equivalence *)

Definition ccof (c d : comp) : Prop := cle c d /\ cle d c.
Definition cenv_cof (rho rho' : cenv) : Prop := cenv_le rho rho' /\ cenv_le rho' rho.

Lemma ccof_refl c : ccof c c.
Proof. split; apply cle_refl. Qed.

Lemma ccof_sym c d : ccof c d -> ccof d c.
Proof. intros []; split; assumption. Qed.

Lemma ccof_trans c d e : ccof c d -> ccof d e -> ccof c e.
Proof. intros [H1 H2] [H3 H4]; split; eapply cle_trans; eassumption. Qed.

Lemma cenv_cof_sym rho rho' : cenv_cof rho rho' -> cenv_cof rho' rho.
Proof. intros []; split; assumption. Qed.

Lemma cenv_cof_refl rho : cenv_cof rho rho.
Proof. split; apply cenv_le_refl. Qed.

Lemma cenv_mono_reg rho : cereg rho -> cenv_mono rho.
Proof. intros H k; apply H. Qed.

Lemma ccof_shift tau c d : ccof c d -> ccof (comp_shift tau c) (comp_shift tau d).
Proof. intros []; split; apply cle_shift; assumption. Qed.

Lemma ccof_ren xi c d : ccof c d -> ccof (cren xi c) (cren xi d).
Proof. intros []; split; apply cle_ren; assumption. Qed.

Lemma ccof_app f f' x x' : creg f -> creg f' -> creg x -> creg x' ->
  ccof f f' -> ccof x x' -> ccof (capp f x) (capp f' x').
Proof.
  intros (Mf & _) (Mf' & _) (Mx & _) (Mx' & _) [] []; split; apply cle_app; assumption.
Qed.

Lemma ccof_fst c d : ccof c d -> ccof (cfst c) (cfst d).
Proof. intros []; split; apply cle_fst; assumption. Qed.

Lemma ccof_snd c d : ccof c d -> ccof (csnd c) (csnd d).
Proof. intros []; split; apply cle_snd; assumption. Qed.

Lemma ccof_papp c d r : creg c -> creg d -> ccof c d -> ccof (cpapp c r) (cpapp d r).
Proof. intros (Mc & _) (Md & _) []; split; apply cle_papp; assumption. Qed.

Lemma cle_unglue_env a rho rho' delta wf wf' c c' : cmono wf' -> cmono c' -> cle wf wf' ->
  cle c c' -> cle (cunglue a rho delta wf c) (cunglue a rho' delta wf' c').
Proof.
  intros Hw Hc H1 H2 m; destruct (cle_unglue a rho delta _ _ _ _ Hw Hc H1 H2 m) as (m' & H).
  exists m'; unfold cunglue in *; rewrite (vunglue_at_env m' a (cat rho' m') (cat rho m')); exact H.
Qed.

Lemma ccof_unglue a rho rho' delta wf wf' c c' : creg wf -> creg wf' -> creg c -> creg c' ->
  ccof wf wf' -> ccof c c' -> ccof (cunglue a rho delta wf c) (cunglue a rho' delta wf' c').
Proof.
  intros (Mw & _) (Mw' & _) (Mc & _) (Mc' & _) [] []; split; apply cle_unglue_env; assumption.
Qed.

Lemma ccof_eval t rho rho' delta : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  ccof (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros G G' []; split; apply cle_eval; try assumption; apply cenv_mono_reg; assumption.
Qed.

(** [unglue] along an equivalence evaluated in cofinal environments. *)
Lemma ccof_unglue_eval a f rho rho' delta c d : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  creg c -> creg d -> ccof c d ->
  ccof (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho' delta (ceval f rho' delta) d).
Proof.
  intros G G' E Rc Rd H; apply ccof_unglue; auto using creg_eval.
  apply ccof_eval; assumption.
Qed.

Lemma cenv_cof_shift tau rho rho' :
  cenv_cof rho rho' -> cenv_cof (cenv_shift tau rho) (cenv_shift tau rho').
Proof. intros []; split; apply cenv_le_shift; assumption. Qed.

Lemma cenv_cof_ren xi rho rho' :
  cenv_cof rho rho' -> cenv_cof (cenv_ren xi rho) (cenv_ren xi rho').
Proof. intros []; split; apply cenv_le_ren; assumption. Qed.

Lemma cenv_cof_ccons x x' rho rho' : creg x -> creg x' -> cereg rho -> cereg rho' ->
  ccof x x' -> cenv_cof rho rho' -> cenv_cof (ccons x rho) (ccons x' rho').
Proof.
  intros (Mx & _) (Mx' & _) G G' [] []; split; apply cenv_le_ccons; try assumption;
    apply cenv_mono_reg; assumption.
Qed.

(** * Normal forms at [bool] *)

Lemma cnf_cle c d sigma t : cmono d -> cle c d -> cnf c sigma t -> cnf d sigma t.
Proof.
  intros Hd H (m & Hc). destruct (H m) as (m1 & H1). exists m1; intros m' Hm.
  apply (rnfo_le (c m sigma)); [apply (cle_up d m1 m' (c m) Hd H1 Hm) | apply Hc; lia].
Qed.

(** * The relations respect cofinal equivalence *)

Lemma cenv_le_cne c d sigma : cle c d -> cenv_le (cne_env c sigma) (cne_env d sigma).
Proof.
  intros H m. destruct (H m) as (m' & Hm). exists m'; intros k s; apply rd_env_rle, Hm.
Qed.

Lemma cenv_cof_cne c d sigma : ccof c d -> cenv_cof (cne_env c sigma) (cne_env d sigma).
Proof. intros []; split; apply cenv_le_cne; assumption. Qed.

Definition cper_cle_at (A : ty) : Prop := forall rho rho' delta c c' d d',
  cereg rho -> cereg rho' -> cenv_cof rho rho' -> ccof c d -> ccof c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta d d'.

Definition cteq_cle_at (A : ty) : Prop := forall A' rho1 rho1' delta1 rho2 rho2' delta2,
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho1 rho1' -> cenv_cof rho2 rho2' ->
  cteq A rho1 delta1 A' rho2 delta2 -> cteq A rho1' delta1 A' rho2' delta2.

(** * Glue types *)

Lemma ceqv_cle a T f B rho1 rho1' delta1 T2 f2 B2 rho2 rho2' delta2 :
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho1 rho1' -> cenv_cof rho2 rho2' ->
  ceqv a T f B rho1 delta1 T2 f2 B2 rho2 delta2 -> ceqv a T f B rho1' delta1 T2 f2 B2 rho2' delta2.
Proof.
  assert (M : forall A g rho rho' xi sigma delta t, cereg rho -> cereg rho' -> cenv_cof rho rho' ->
    crbe A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
      (ceval g (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) t ->
    crbe A (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)
      (ceval g (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)) t).
  { intros A g rho rho' xi sigma delta t G G' E.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ G)) as K.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ G')) as K'.
    pose proof (cenv_cof_ren xi _ _ (cenv_cof_shift sigma _ _ E)) as EK.
    apply crbe_cle; [exact (cenv_mono_reg _ K') | exact (proj1 (creg_eval _ _ _ K')) |
      exact (proj1 EK) | exact (proj1 (ccof_eval _ _ _ _ K K' EK))]. }
  intros G1 G1' G2 G2' E1 E2 Q xi sigma Hs. destruct (Q xi sigma Hs) as (t & Q1 & Q2).
  exists t; split; [exact (M _ _ _ _ _ _ _ _ G1 G1' E1 Q1) | exact (M _ _ _ _ _ _ _ _ G2 G2' E2 Q2)].
Qed.

Lemma cper_cteq_cle_glue a T f B :
  cper_cle_at T -> cteq_cle_at T -> cper_cle_at B -> cteq_cle_at B ->
  cper_cle_at (TGlue a T f B) /\ cteq_cle_at (TGlue a T f B).
Proof.
  intros IHT IHTt IHB IHBt; split.
  - intros rho rho' delta c c' d d' G G' E Hd Hd' Rd Rd' (Rc & Rc' & H).
    split; [exact Rd | split; [exact Rd' |]]; cbn [cper] in H |- *.
    destruct (decide [] (csubst delta a)); [exact (IHT _ _ _ _ _ _ _ G G' E Hd Hd' Rd Rd' H) |].
    destruct H as (H1 & H2); split.
    + refine (IHB _ _ _ _ _ _ _ G G' E _ _ _ _ H1);
        auto using ccof_unglue_eval, creg_unglue, creg_eval.
    + intros sigma Hs.
      exact (IHT _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') (cenv_cof_shift _ _ _ E)
        (ccof_shift _ _ _ Hd) (ccof_shift _ _ _ Hd') (creg_shift _ _ Rd) (creg_shift _ _ Rd')
        (H2 sigma Hs)).
  - intros A'' rho1 rho1' delta1 rho2 rho2' delta2 G1 G1' G2 G2' E1 E2 H.
    cbn [cteq] in H |- *.
    destruct (ty_head A'' delta2) as [| | | | a2 T2 f2 B2 |];
      destruct (decide [] (csubst delta1 a)); try exact (IHTt _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 H);
      try contradiction H.
    (* Both heads are Glue types off their cofibrations: each clause
       moves to the cofinal environments, its premises moved back. *)
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    pose proof (cenv_cof_sym _ _ E1) as E1r.
    pose proof (fun s => cereg_shift s _ G1) as G1s. pose proof (fun s => cereg_shift s _ G1') as G1s'.
    pose proof (fun s => cereg_shift s _ G2) as G2s. pose proof (fun s => cereg_shift s _ G2') as G2s'.
    pose proof (fun s => cenv_cof_shift s _ _ E1) as E1s.
    pose proof (fun s => cenv_cof_shift s _ _ E2) as E2s.
    pose proof (fun s => cenv_cof_shift s _ _ E1r) as E1rs.
    pose proof (cenv_cof_sym _ _ E2) as E2r.
    pose proof (fun s => cenv_cof_shift s _ _ E2r) as E2rs.
    split; [exact H1 |].
    split; [exact (IHBt _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 H2) |].
    split; [intros sigma; exact (IHBt _ _ _ _ _ _ _ (G1s sigma) (G1s' sigma) (G2s sigma)
      (G2s' sigma) (E1s sigma) (E2s sigma) (H3 sigma)) |].
    split; [intros sigma Hs; exact (IHTt _ _ _ _ _ _ _ (G1s sigma) (G1s' sigma) (G2s sigma)
      (G2s' sigma) (E1s sigma) (E2s sigma) (H4 sigma Hs)) |].
    split; [intros sigma s Hs; exact (IHTt _ _ _ _ _ _ _ (cereg_shift s _ (G1s sigma))
      (cereg_shift s _ (G1s' sigma)) (cereg_shift s _ (G2s sigma)) (cereg_shift s _ (G2s' sigma))
      (cenv_cof_shift s _ _ (E1s sigma)) (cenv_cof_shift s _ _ (E2s sigma)) (H5 sigma s Hs)) |].
    split.
    { intros sigma Hs x x' Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
      pose proof (IHT _ _ _ _ _ _ _ (G1s' sigma) (G1s sigma) (E1rs sigma) (ccof_refl x)
        (ccof_refl x') Rx Rx' Hx) as Hx0.
      refine (IHB _ _ _ _ _ _ _ (G1s sigma) (G1s' sigma) (E1s sigma) _ _ _ _ (H6 sigma Hs x x' Hx0));
        auto 6 using ccof_app, creg_fst, creg_eval, creg_app, ccof_fst, ccof_eval, ccof_refl. }
    split; [| split]; [intros c c' Rc Rc' Hu Ht .. |].
    1-2: first
      [ refine (IHB _ _ _ _ _ _ _ G1 G1' E1 _ _ _ _ (H7 c c' Rc Rc'
          (IHB _ _ _ _ _ _ _ G1' G1 E1r _ _ _ _ Hu)
          (fun s Hs => IHT _ _ _ _ _ _ _ (G1s' s) (G1s s) (E1rs s) (ccof_refl _) (ccof_refl _)
             (creg_shift _ _ Rc) (creg_shift _ _ Rc') (Ht s Hs))));
        auto using ccof_unglue_eval, creg_unglue, creg_eval, ccof_refl; fail
      | refine (IHB _ _ _ _ _ _ _ G1 G1' E1 _ _ _ _ (H8 c c' Rc Rc'
          (IHB _ _ _ _ _ _ _ G1' G1 E1r _ _ _ _ Hu)
          (fun s Hs => IHT _ _ _ _ _ _ _ (G1s' s) (G1s s) (E1rs s) (ccof_refl _) (ccof_refl _)
             (creg_shift _ _ Rc) (creg_shift _ _ Rc') (Ht s Hs))));
        auto using ccof_unglue_eval, creg_unglue, creg_eval, ccof_refl; fail ].
    (split; [| split; [| exact (ceqv_cle _ _ _ _ _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 E2 H11)]]);
      intros sigma c c' Hs Rc Rc' Hu Ht; first
      [ refine (IHB _ _ _ _ _ _ _ (G1s sigma) (G1s' sigma) (E1s sigma) _ _ _ _ (H9 sigma c c' Hs Rc Rc'
          (IHB _ _ _ _ _ _ _ (G1s' sigma) (G1s sigma) (E1rs sigma) _ _ _ _ Hu)
          (fun s Hs' => IHT _ _ _ _ _ _ _ (cereg_shift s _ (G1s' sigma)) (cereg_shift s _ (G1s sigma))
             (cenv_cof_shift s _ _ (E1rs sigma)) (ccof_refl _) (ccof_refl _)
             (creg_shift _ _ Rc) (creg_shift _ _ Rc') (Ht s Hs'))));
        auto using ccof_unglue_eval, creg_unglue, creg_eval, ccof_refl; fail
      | refine (IHB _ _ _ _ _ _ _ (G1s sigma) (G1s' sigma) (E1s sigma) _ _ _ _ (H10 sigma c c' Hs Rc Rc'
          (IHB _ _ _ _ _ _ _ (G1s' sigma) (G1s sigma) (E1rs sigma) _ _ _ _ Hu)
          (fun s Hs' => IHT _ _ _ _ _ _ _ (cereg_shift s _ (G1s' sigma)) (cereg_shift s _ (G1s sigma))
             (cenv_cof_shift s _ _ (E1rs sigma)) (ccof_refl _) (ccof_refl _)
             (creg_shift _ _ Rc) (creg_shift _ _ Rc') (Ht s Hs'))));
        auto using ccof_unglue_eval, creg_unglue, creg_eval, ccof_refl; fail ].
Qed.
