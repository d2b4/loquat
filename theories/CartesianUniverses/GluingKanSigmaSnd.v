(** A Σ line's composition in C4's gluing family, its second components: a second
    projection moved to the line at the filler ([ss_snd]), and the premises of the
    composition of the second components ([gsig_snd_prem]), with the family's relation to
    its closure at the filler ([ss_rel]). Part (n4e4d2) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtSigma.v (CartesianCircle), whose
    [tube_snd], [glued_snd_eval] and the premises of the second composition in
    [glued_com_at_sigma] these are. Departure: C3 moves a second projection to the line by
    the equation of the filler to the tube or the base (FillTyping.v's [fill_tube],
    [fill_base]); here the line's type comes from the clause and gluing's types are unique
    ([tyof_unique]), so the projection is read at the family by the model's relation of
    its first projection to the filler.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanSigmaFill.
From Loquat.CartesianUniverses Require Import NbeKanInst NbeRbPi NbeSemComplete Presupposition.
Import ListNotations.

Section Snd.
Variables (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSigma A1 B1) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (L1 L2 : ty) (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
  (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm).
Hypotheses (DA : forall xi s, glu l A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DB : forall xi s x, cper A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) x x ->
     glu l B1 (ccons x (cenv_ren xi (cenv_shift s Eg))) (dcomp s Dg) (PB xi s x) (EB xi s x))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TSigma L1 L2))
  (Hf : gfam A1 Eg Dg PA EA PB (dshift_ctx Delta) L1 L2).

Local Notation q := (dsubst delta r).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).
Local Notation FL := (ty_dsubst (dup dshift) A1).
Local Notation F := (fill A1 r a (fst T) (fst B)).
Local Notation Fl := (fill L1 q (csubst delta a) (fst t) (fst b)).
Local Notation BF := (ty_subst1 F B1).
Local Notation Tq := (ty_subst1 Fl L2).
Local Notation Fx s x := (ceval F (Es s) (Dp s x)).

(** The Kan predicates of the first components' line and of the filler's. *)
Hypotheses (K1 : ckan_at l A1 A1 rho rho delta)
  (KF : forall s, ckan_at l FL FL (cenv_shift s Eg) (cenv_shift s Eg) (dcomp s (dup delta)))
  (GF : forall s, gkan l FL (cenv_shift s Eg) (dcomp s (dup delta)))
  (TF : gkan_tie FL Eg (dup delta)).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let Mo2 := ss_model l A1 B1 rho delta Delta A' r r' a t b T B G H KF.
Let MB := proj1 (proj2 (proj2 (proj2 (proj2 Mo2)))).
Let MT := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Mo2))))).
Let Fk s y := ss_fk l A1 B1 rho delta Delta A' r r' a t b T B G H KF s y.
Let Fc s x W := ss_fam_cteq l A1 B1 rho delta Delta A' r r' a t b T B G H KF s x W.
Let Fm := ss_fam l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB EB DA DB QL Hf K1 KF GF TF.
Let Gt := ss_gty l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB EB DA DB QL Hf K1 KF GF TF.

(** * A second projection at the family *)

(** A term of the line at a point whose first projection is related to the filler: its
    second projection, glued at the family at the filler, and its tie. *)
Theorem ss_snd s x u c c' : creg c -> creg c' -> ccof (csnd c) c' ->
  gl l (TSigma A1 B1) (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  cper A1 (Es s) (Dp s x) (cfst c) (Fx s x) ->
  cper BF (Es s) (Dp s x) c' c' ->
  gl l BF (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) Tq) (snd u) c' /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) Tq) (snd u) c'.
Proof.
  intros Rc Rc' Cc Gu Tu Pf Pc.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H s x) as (P & Q & D & Hp).
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA0 & EA0 & PB0 & EB0 & HA & HB & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & S1 & S2 & Qs & Hf0).
  pose proof (gtie_fst _ _ _ _ _ _ Qs Rc Tu) as Tf.
  pose proof (gl_snd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) Rc HA HB Hf0 Gu Tf) as R0.
  destruct (cper_reg _ _ _ _ _ Pf) as (Rf & _).
  assert (GW : cereg (ccons (cfst c) (Es s))) by (apply cereg_ccons; [exact Rf | apply GS]).
  assert (GW0 : cereg (ccons (cfst c) (cenv_ren (fun n => n) (cenv_shift dvar (Es s)))))
    by (apply cereg_ccons; [exact Rf | apply cereg_ren, cereg_shift, GS]).
  assert (E0 : ceenv (ccons (cfst c) (cenv_ren (fun n => n) (cenv_shift dvar (Es s)))) (ccons (cfst c) (Es s)))
    by (apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren_id_shift, GS]).
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ GW0 GW E0 (dcomp_id_l _) (creg_snd _ Rc) (comp_eq_refl _) R0) as R1.
  pose proof (cper_l_ccof _ _ _ _ _ _ (GS s) (creg_snd _ Rc) (ccof_sym _ _ Cc) Pc) as Pc0.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GW (GS s) (Fc s x _ Pf) Pc0 R1) as R2.
  rewrite Nat.max_id in R2.
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ (GS s) (Gt s x) R2) as R3.
  split; [exact R3 |].
  pose proof (tyof_unique _ _ _ _ _ _ _ _ (GS s) (ceenv_refl _) (seq_refl _)
    (gl_tyof _ _ _ _ _ _ _ _ (GS s) R2) (gl_tyof _ _ _ _ _ _ _ _ (GS s) R3)) as EX.
  destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ Qs))) as (_ & W2).
  pose proof (gl_typed _ _ _ _ _ _ _ _ (gl_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) Rc HA HB Hf0 Gu)) as Hfst.
  exact (gtie_ty _ _ _ _ _ EX (gtie_ccof _ _ _ _ _ Rc' Cc (gtie_snd _ _ _ _ _ _ W2 Hfst Qs Rc Tu))).
Qed.

(** * The line in the model *)

(** The family at the filler, related to the closure at the first components' filler. *)
Theorem ss_rel : gty_rel (dshift_ctx Delta) Tq BF Eg (dup delta).
Proof.
  pose proof (gty_rel_conv _ _ _ _ _ _ (cereg_shift _ _ G) QL (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hr.
  intros tau z Theta Hz HT.
  destruct (Hr tau z Theta Hz HT) as (k & C); cbn [ty_dsubst ty_ren] in C.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  assert (Gr : cereg (cenv_ren z (cenv_shift tau Eg))) by (apply cereg_ren, cereg_shift, cereg_shift, G).
  pose proof (ss_fill_tie l A1 B1 rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB DA QL Hf K1 KF TF tau z Theta Hz HT) as Hy.
  apply (cper_r_eq _ _ _ _ _ _ GT (creg_eval _ _ _ Gr) (comp_eq_eval_kripke _ _ _ _ _ (cereg_shift _ _ G))) in Hy.
  pose proof (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ GT Gr C) _ _ Hy) as C2.
  exists k; rewrite ty_dsubst_subst1, ty_ren_subst1.
  exact (cteq_inst_both _ _ _ _ _ _ (fun n => n) _ _ _ GT Gr C2).
Qed.

(** * The tube and the base *)

Lemma ss_tube s x : Semantics.sat (dcomp s delta) a ->
  gl l BF (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) Tq) (tm_dsubst (dscons x s) (snd t)) (ctube (snd T) rho delta s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) Tq) (tm_dsubst (dscons x s) (snd t)) (ctube (snd T) rho delta s x).
Proof.
  intros Ha; cbn [tm_dsubst].
  assert (Rc : creg (ctube T rho delta s x)) by apply creg_eval, GS.
  assert (Rf : creg (ctube (fst T) rho delta s x)) by apply creg_eval, GS.
  refine (ss_snd s x _ _ _ Rc (creg_eval _ _ _ (GS s)) (ccof_sym _ _ (ccof_eval_snd _ _ _ (GS s)))
    (gp_tube_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H s x Ha) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Ha) _ _).
  - pose proof (proj1 (proj2 (Fk s x)) Ha) as F2; cbv zeta in F2.
    exact (cper_l_ccof _ _ _ _ _ _ (GS s) (creg_fst _ Rc) (ccof_eval_fst _ _ _ (GS s)) (cper_sym _ _ _ _ _ (GS s) F2)).
  - exact (MT s x Ha).
Qed.

Lemma ss_base : gl l BF rho (dscons q delta) Delta (ty_dsubst1 q Tq) (snd b) (ceval (snd B) rho delta) /\
  gtie Delta (ty_dsubst1 q Tq) (snd b) (ceval (snd B) rho delta).
Proof.
  assert (Sq0 : seq (Dp dvar q) (dscons q delta)) by exact (dscons_seq _ _ _ (dcomp_id_l _)).
  assert (RB : creg (ceval B rho delta)) by apply creg_eval, G.
  assert (RsB : creg (ceval (snd B) rho delta)) by apply creg_eval, G.
  assert (Tf : gtie (dctx dvar Delta) (ty_dsubst (dscons q dvar) A') b (ceval B rho delta))
    by (rewrite dctx_id; exact (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  assert (Eq0 : dsubst (dcomp dvar delta) r = q) by (rewrite dsubst_dcomp, dsubst_id; reflexivity).
  assert (P0 : cper A1 (Es dvar) (Dp dvar q) (cfst (ceval B rho delta)) (Fx dvar q)).
  { pose proof (proj2 (proj2 (Fk dvar q)) Eq0) as F3; cbv zeta in F3.
    pose proof (cper_sym _ _ _ _ _ (GS dvar) F3) as F4.
    pose proof (cper_l_eq _ _ _ _ _ _ (GS dvar) (creg_eval _ _ _ G) (comp_eq_shift_dvar _ (creg_eval _ _ _ G)) F4) as F5.
    exact (cper_l_ccof _ _ _ _ _ _ (GS dvar) (creg_fst _ RB) (ccof_eval_fst _ _ _ G) F5). }
  assert (P1b : cper BF (Es dvar) (Dp dvar q) (ceval (snd B) rho delta) (ceval (snd B) rho delta)).
  { refine (cper_eenv _ _ _ _ _ _ _ G (GS dvar) (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ Sq0) _).
    exact MB. }
  destruct (ss_snd dvar q b _ _ RB RsB (ccof_sym _ _ (ccof_eval_snd _ _ _ G))
    (gp_base_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H) Tf P0 P1b) as (R1 & R2).
  rewrite dctx_id in R1, R2; split; [| exact R2].
  exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GS dvar) G (ceenv_shift_dvar _ G) Sq0 RsB (comp_eq_refl _) R1).
Qed.

(** * The premises *)

Lemma ss_kan : kan_ok [] Delta Tq q (dsubst delta r') (csubst delta a) (snd t) (snd b).
Proof.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL) as K.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Hb0 & _).
  exact (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hb0) K).
Qed.

Theorem gsig_snd_prem : ckan_at l BF BF rho rho delta ->
  gcom_prem l BF rho delta Delta Tq r r' a (snd t) (snd b) (snd T) (snd B).
Proof.
  intros K.
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _ ss_rel Fm ss_kan _ _ (proj1 ss_base) (proj2 ss_base) Mo2 K).
  - intros s x Ha.
    exact (gl_one_of_gl _ _ _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS s)) (proj1 (ss_tube s x Ha))).
  - intros s x Ha; exact (proj2 (ss_tube s x Ha)).
Qed.

End Snd.

(** * Examples *)

(** The premises of the second components, along a line of pairs of booleans. *)
Example gsig_snd_prem_bool l rho delta Delta A' r r' a t b T B L1 L2 PA EA PB EB :
  cereg rho -> gcom_prem l (TSigma TBool TBool) rho delta Delta A' r r' a t b T B ->
  (forall xi s, glu l TBool (cenv_ren xi (cenv_shift s (cenv_shift dshift rho)))
     (dcomp s (dscons (dvar 0) (dcomp dshift delta))) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper TBool (cenv_ren xi (cenv_shift s (cenv_shift dshift rho)))
       (dcomp s (dscons (dvar 0) (dcomp dshift delta))) x x ->
     glu l TBool (ccons x (cenv_ren xi (cenv_shift s (cenv_shift dshift rho))))
       (dcomp s (dscons (dvar 0) (dcomp dshift delta))) (PB xi s x) (EB xi s x)) ->
  ty_eq [] (dshift_ctx Delta) A' (TSigma L1 L2) ->
  gfam TBool (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta)) PA EA PB (dshift_ctx Delta) L1 L2 ->
  gkan_tie TBool (cenv_shift dshift rho) (dup delta) ->
  gcom_prem l TBool rho delta Delta (ty_subst1 (fill L1 (dsubst delta r) (csubst delta a) (fst t) (fst b)) L2)
    r r' a (snd t) (snd b) (snd T) (snd B).
Proof.
  intros G H DA DB QL Hf TF.
  assert (Gs : forall s, cereg (cenv_shift s (cenv_shift dshift rho))) by (intros; apply cereg_shift, cereg_shift, G).
  refine (gsig_snd_prem l TBool TBool rho delta Delta A' r r' a t b T B G H L1 L2 PA EA PB EB DA DB QL Hf
    (ckan_at_bool _ _ _ _ G G) (fun s => ckan_at_bool _ _ _ _ (Gs s) (Gs s)) (fun s => gkan_bool _ _ _ (Gs s)) TF
    (ckan_at_bool _ _ _ _ G G)).
Qed.
