(** Toward C4's completeness model under the cofinal order of
    computations (Computations.v): cofinal equivalence of computations
    and environments, each below some fuel of the other, kept by
    shifting, renaming, application, the projections, path
    application, ungluing, evaluation and reflection; what a computation
    reads moves up the order (normal forms, neutral codes, codes up to
    pointwise equal stages); and the relation at [bool] respects
    cofinal equivalence. The circle's laws are in NbeCofS1.v. Part
    (n3d6a1) of C4's Norm (docs/plans/c4-norm.md); part (n3d8h1b) adds
    the clause at the decodings of NbeKanClause.v ([ukel_cof]). [ccof]
    and [cenv_cof] are defined in NbeKanClause.v, before the relations.

    Source: Written here, following C3's NbeCofinalGlue.v
    (CartesianCircle), whose definitions of cofinal equivalence and
    its laws are restated here. Departures:
    C4's application, projections and path application are monotone
    only at monotone computations, so their laws ask regularity; and
    the codes and closures at their head ([lhead]), which C3 does not
    have, have laws of their own.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeExtReadings, CartesianUniverses.Fuel,
    CartesianUniverses.FuelOrder, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel FuelOrder.
From Loquat.CartesianUniverses Require Export NbeExtReadings.

(** * Cofinal equivalence *)

Lemma ccof_refl c : ccof c c.
Proof. split; apply cle_refl. Qed.

Lemma ccof_sym c d : ccof c d -> ccof d c.
Proof. intros []; split; assumption. Qed.

Lemma ccof_trans c d e : ccof c d -> ccof d e -> ccof c e.
Proof. intros [H1 H2] [H3 H4]; split; eapply cle_trans; eassumption. Qed.

Lemma cenv_cof_refl rho : cenv_cof rho rho.
Proof. split; apply cenv_le_refl. Qed.

Lemma cenv_cof_sym rho rho' : cenv_cof rho rho' -> cenv_cof rho' rho.
Proof. intros []; split; assumption. Qed.

(** Pointwise equal computations are cofinal. *)
Lemma ccof_comp_eq c d : comp_eq c d -> ccof c d.
Proof. intros E; split; intros m; exists m; intros s; apply (E m s). Qed.

Lemma ccof_shift tau c d : ccof c d -> ccof (comp_shift tau c) (comp_shift tau d).
Proof. intros []; split; apply cle_shift; assumption. Qed.

Lemma ccof_ren xi c d : ccof c d -> ccof (cren xi c) (cren xi d).
Proof. intros []; split; apply cle_ren; assumption. Qed.

Lemma ccof_app f f' x x' : creg f -> creg f' -> creg x -> creg x' ->
  ccof f f' -> ccof x x' -> ccof (capp f x) (capp f' x').
Proof.
  intros (Mf & _) (Mf' & _) (Mx & _) (Mx' & _) [] []; split; apply cle_app; assumption.
Qed.

Lemma ccof_fst c d : creg c -> creg d -> ccof c d -> ccof (cfst c) (cfst d).
Proof. intros (Mc & _) (Md & _) []; split; apply cle_fst; assumption. Qed.

Lemma ccof_snd c d : creg c -> creg d -> ccof c d -> ccof (csnd c) (csnd d).
Proof. intros (Mc & _) (Md & _) []; split; apply cle_snd; assumption. Qed.

Lemma ccof_snd_at c d a b : creg c -> creg d -> creg a -> creg b -> ccof c d -> ccof a b ->
  ccof (csnd_at c a) (csnd_at d b).
Proof.
  intros (Mc & _) (Md & _) (Ma & _) (Mb & _) [] []; split; apply cle_snd_at; assumption.
Qed.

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
Proof. intros G G' []; split; apply cle_eval; try assumption; apply cereg_mono; assumption. Qed.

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

(** The environments holding only cofinally equivalent computations. *)
Lemma cenv_cof_const c d : ccof c d -> cenv_cof (fun _ => c) (fun _ => d).
Proof.
  intros [H1 H2]; split; intros m;
    [destruct (H1 m) as (m' & L) | destruct (H2 m) as (m' & L)]; exists m'; intros k; exact L.
Qed.

Lemma cenv_cof_ccons x x' rho rho' : creg x -> creg x' -> cereg rho -> cereg rho' ->
  ccof x x' -> cenv_cof rho rho' -> cenv_cof (ccons x rho) (ccons x' rho').
Proof.
  intros (Mx & _) (Mx' & _) G G' [] []; split; apply cenv_le_ccons; try assumption;
    apply cereg_mono; assumption.
Qed.

(** Reflection at cofinal environments and pointwise equal stages. *)
Lemma cle_reflect A rho rho' delta delta' e : cenv_mono rho' -> cenv_le rho rho' -> seq delta delta' ->
  cle (creflect A rho delta e) (creflect A rho' delta' e).
Proof.
  intros M H S m; destruct (H m) as (m' & H'); exists (Nat.max m m').
  apply vreflect_le; [lia | apply (cenv_le_up rho' m'); [exact M | exact H' | lia] | exact S].
Qed.

Lemma ccof_reflect A rho rho' delta delta' e : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  seq delta delta' -> ccof (creflect A rho delta e) (creflect A rho' delta' e).
Proof.
  intros G G' [] S; split; apply cle_reflect; try assumption; try apply cereg_mono; try assumption.
  apply seq_sym, S.
Qed.

(** * Readings *)

Lemma cnf_cle c d sigma t : cmono d -> cle c d -> cnf c sigma t -> cnf d sigma t.
Proof.
  intros Hd H (m & Hc). destruct (H m) as (m1 & H1). exists m1; intros m' Hm.
  apply (rnfo_le (c m sigma)); [apply (cle_up d m1 m' (c m) Hd H1 Hm) | apply Hc; lia].
Qed.

Lemma ccne_cle c d sigma e : cle c d -> ccne c sigma e -> ccne d sigma e.
Proof. intros H (m & Hc); destruct (H m) as (m' & H'); exists m'; pose proof (H' sigma) as Q.
  rewrite Hc in Q; exact Q. Qed.

Lemma ccode_cle c d sigma A delta : cle c d -> ccode c sigma A delta ->
  exists delta', ccode d sigma A delta' /\ seq delta delta'.
Proof.
  intros H (m & rho & Hc); destruct (H m) as (m' & H'); pose proof (H' sigma) as Q; rewrite Hc in Q.
  destruct (rle_code_inv _ _ _ _ Q) as (rho' & delta' & Hd & Hs).
  exists delta'; split; [exists m', rho'; exact Hd | exact Hs].
Qed.

(** Every code at its head, along cofinal computations
    (NbePer.v's [cheads]). *)
Lemma cheads_cle c d : cle c d -> cheads d -> cheads c.
Proof.
  intros Q H sigma A1 d1 Hc; destruct (ccode_cle _ _ _ _ _ Q Hc) as (d2 & Hd & S).
  exact (chead_seq _ _ _ (seq_sym _ _ S) (H _ _ _ Hd)).
Qed.

Lemma cenv_le_cne c d sigma : cle c d -> cenv_le (cne_env c sigma) (cne_env d sigma).
Proof. intros H m; destruct (H m) as (m' & Hm); exists m'; intros k s; apply rd_env_rle, Hm. Qed.

Lemma cenv_cof_cne c d sigma : ccof c d -> cenv_cof (cne_env c sigma) (cne_env d sigma).
Proof. intros []; split; apply cenv_le_cne; assumption. Qed.

Lemma cenv_le_code c d sigma : cle c d -> cenv_le (ccode_env c sigma) (ccode_env d sigma).
Proof. intros H m; destruct (H m) as (m' & Hm); exists m'; intros k s; apply rd_cenv_rle, Hm. Qed.

Lemma cread_cle c d sigma : cle c d -> cread c sigma -> cread d sigma.
Proof.
  intros H [(B & b & Hb) | (x & Hx)]; [left | right; exists x; exact (ccne_cle _ _ _ _ H Hx)].
  destruct (ccode_cle _ _ _ _ _ H Hb) as (b' & Hb' & _); exists B, b'; exact Hb'.
Qed.

Lemma ccodes_cle c d : cle c d -> ccodes c -> ccodes d.
Proof.
  intros H [(A & e & Hc) Hs]; split.
  - destruct (ccode_cle _ _ _ _ _ H Hc) as (e' & Hc' & _); exists A, e'; exact Hc'.
  - intros sigma; destruct (Hs sigma) as [(B & b & Hb) | (x & Hx)]; [left | right; exists x; exact (ccne_cle _ _ _ _ H Hx)].
    destruct (ccode_cle _ _ _ _ _ H Hb) as (b' & Hb' & _); exists B, b'; exact Hb'.
Qed.

Lemma cenv_cof_code c d sigma : ccof c d -> cenv_cof (ccode_env c sigma) (ccode_env d sigma).
Proof. intros []; split; apply cenv_le_code; assumption. Qed.

(** The clause at the decodings of a regular computation holds at a
    cofinally equivalent one, which reads the same codes at pointwise
    equal stages, with cofinally equivalent environments. *)
Lemma ucl_cof E c d : creg c -> creg d -> ccof c d -> ucl E c -> ucl E d.
Proof.
  intros Cc Cd Q K A1 d1 H A rho delta S.
  destruct (ccode_cle _ _ _ _ _ (proj2 Q) H) as (d2 & H2 & E2).
  apply (K _ _ H2), (clsame_trans _ _ _ _ _ _ _ _ _ (clsame_cof _ _ _ _ _ (cereg_code _ _ Cc)
    (cereg_code _ _ Cd) (cenv_cof_code _ _ _ Q) (seq_sym _ _ E2)) S).
Qed.

Lemma ukel_cof E c d : creg c -> creg d -> cle c d -> cle d c -> ukel E c -> ukel E d.
Proof.
  intros Cc Cd L L' K xi s; apply (ucl_cof _ _ _ (creg_ren _ _ (creg_shift _ _ Cc))
    (creg_ren _ _ (creg_shift _ _ Cd)) (conj (cle_ren _ _ _ (cle_shift _ _ _ L))
    (cle_ren _ _ _ (cle_shift _ _ _ L'))) (K xi s)).
Qed.

(** A closure at its head stays at its head at a cofinal environment. *)
Lemma lhead_cof A rho rho' delta : cenv_mono rho -> cenv_le rho' rho ->
  lhead A rho delta -> lhead A rho' delta.
Proof.
  intros M H; destruct A; cbn [lhead]; try tauto.
  intros Hl A1 d1 Hc; destruct (ccode_cle _ _ _ _ _ (cle_eval t _ _ delta M H) Hc) as (d2 & Hc2 & _).
  exact (Hl _ _ Hc2).
Qed.

(** * The relation at [bool] *)

Lemma rnfs_le a b : rle b a -> rnfs a -> rnfs b.
Proof.
  intros Q [-> | (t & ->)]; destruct b; simpl in Q; try contradiction; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

Lemma cboolean_cof c d : creg c -> creg d -> ccof c d -> cboolean c -> cboolean d.
Proof.
  intros (Mc & _) (Md & _) [L L'] (Hn & Hs); split.
  - intros m sigma; destruct (L' m) as (m' & H); apply (rnfs_le (c m' sigma)); [apply H | apply Hn].
  - intros sigma s t Ht H; apply (cnf_cle c); [exact Md | exact L |].
    apply Hs; [exact Ht | apply (cnf_cle d); assumption].
Qed.

Lemma bool_rel_cof c c' d d' : bool_rel c c' -> ccof c d -> ccof c' d' ->
  creg d -> creg d' -> bool_rel d d'.
Proof.
  intros (Rc & Rc' & Bc & Bc' & H) E E' Rd Rd'.
  split; [exact Rd | split; [exact Rd' | split; [apply (cboolean_cof c); assumption |
    split; [apply (cboolean_cof c'); assumption |]]]].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists t; split; [apply (cnf_cle c); [apply Rd | apply E | exact Ht] | apply (cnf_cle c'); [apply Rd' | apply E' | exact Ht']].
Qed.

(** * Examples *)

(** A computation related to itself at [bool] is related at [bool] to
    a regular computation cofinally equivalent to it. *)
Example bool_rel_cof_refl c d : bool_rel c c -> ccof c d -> creg d -> bool_rel c d.
Proof.
  intros H E Rd; pose proof H as (Rc & _).
  exact (bool_rel_cof _ _ _ _ H (ccof_refl c) E Rc Rd).
Qed.
