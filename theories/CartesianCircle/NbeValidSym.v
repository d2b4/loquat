(** Symmetry and transitivity of validity at every substitution of
    dimensions ([ckv], NbeKanValid.v) in C3's completeness model. [ckv]
    reads its right side by its head under [φ] ([ty_head_at]), so a
    pair is valid where its right side's head is, and conversely; the
    proofs of C1c's NbeValid.v then go through the head, with the case
    of a left Glue type on its cofibration read as its [T]. At two Glue
    types off their cofibration, the cofibrations, [T] and [B] are
    exchanged or composed, and the equivalences move between the types
    of equivalences of the two sides by NbeSemEquiv.v.

    Source: Written here, following C2's NbeValidSym.v (CartesianGlue),
    with the circle's case added to its inductions; C2's file is written
    here, following C1c's NbeValid.v (CartesianPiSigma), for the Glue
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11 (p.
    448), read in the completeness model of NbePer.v at judgment level
    (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSemEquiv, CartesianCircle.NbeValidSubst,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianCircle Require Export NbeSemEquiv.
From Loquat.CartesianCircle Require Import NbeValidSubst.
Import ListNotations.

(** * A pair and its right side's head *)

(** A head under [φ] is no Glue type that [φ] puts on its
    cofibration. *)
Lemma ty_head_at_glue phi A c T f B : ty_head_at phi A = TGlue c T f B -> decide phi c = false.
Proof.
  induction A as [| | | | a T1 IHT f1 B1 _ |]; cbn [ty_head_at]; try discriminate.
  destruct (decide phi a) eqn:Ha; [exact IHT |]; intros E; injection E as <- <- <- <-; exact Ha.
Qed.

(** A left side is valid where its head is, and conversely. *)
Lemma ckv_head_l A' : forall phi Gamma X, ckv phi Gamma (ty_head_at phi A') X ->
  csv phi Gamma A' X -> ckv phi Gamma A' X.
Proof.
  induction A' as [| | | | a T IHT f B _ |]; intros phi Gamma X K H; cbn [ty_head_at] in K; try exact K.
  destruct (decide phi a) eqn:Ha; [| exact K].
  split; [exact H |]; cbn [ckv]; rewrite Ha; apply (IHT _ _ _ K).
  exact (csv_trans _ _ _ _ _
    (csv_sym _ _ _ _ (csv_glue_face _ _ _ _ _ _ (csv_wf_l _ _ _ _ H) (decide_sound _ _ Ha))) H).
Qed.

Lemma ckv_to_head A' : forall phi Gamma X, ckv phi Gamma A' X -> ckv phi Gamma (ty_head_at phi A') X.
Proof.
  induction A' as [| | | | a T IHT f B _ |]; intros phi Gamma X K; cbn [ty_head_at]; try exact K.
  destruct (decide phi a) eqn:Ha; [| exact K].
  apply IHT; destruct K as (_ & K); cbn [ckv] in K; rewrite Ha in K; exact K.
Qed.

(** * Symmetry *)

Lemma ckv_sym A : forall phi Gamma A', ckv phi Gamma A A' -> ckv phi Gamma A' A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |]; intros phi Gamma A' HK.
  5: destruct (decide phi a) eqn:Ha.
  5: { destruct HK as (H & K); cbn [ckv] in K; rewrite Ha in K.
    apply (ckv_head_r _ _ _ _ _ (IHT _ _ _ K)); [cbn [ty_head_at]; rewrite Ha; reflexivity |].
    exact (csv_trans _ _ _ _ _ (ckv_csv _ _ _ _ K) (csv_sym _ _ _ _ H)). }
  all: pose proof (ckv_csv _ _ _ _ HK) as H.
  all: apply ckv_head_l; [| exact (csv_sym _ _ _ _ H)].
  all: pose proof (csv_trans _ _ _ _ _ (csv_sym _ _ _ _ (csv_head _ _ _ (csv_wf_r _ _ _ _ H)))
    (csv_sym _ _ _ _ H)) as H'.
  all: destruct HK as (_ & K); cbn [ckv] in K; try rewrite Ha in K.
  all: destruct (ty_head_at phi A') as [| A1 B1 | A1 B1 | A1 b0 b1 | c1 T1 f1 B1 |] eqn:Eh;
    try contradiction.
  all: split; [exact H' |]; cbn [ckv ty_head_at].
  - exact I.
  - destruct K as (KA & KB); split; [exact (IHA _ _ _ KA) |].
    exact (ckv_ctx_conv _ _ _ _ _ _ (ckv_csv _ _ _ _ KA) (IHB _ _ _ KB)).
  - destruct K as (KA & KB); split; [exact (IHA _ _ _ KA) |].
    exact (ckv_ctx_conv _ _ _ _ _ _ (ckv_csv _ _ _ _ KA) (IHB _ _ _ KB)).
  - exact (IHA _ _ _ K).
  - destruct K as (E1 & E2 & KT & KB & Hf).
    destruct (decide phi c1) eqn:Hc.
    { rewrite (decide_complete _ _ (entails_le _ _ _ E2 (cof_le_cut _ _ (decide_sound _ _ Hc)))) in Ha.
      discriminate. }
    rewrite Ha; pose proof (cof_le_swap _ _ _ E2) as Hle.
    split; [exact E2 |]; split; [exact E1 |].
    split; [exact (ckv_le _ _ _ _ _ Hle (IHT _ _ _ KT)) |]; split; [exact (IHB _ _ _ KB) |].
    intros zeta; apply (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta Hle)), csem_tm_sym.
    exact (csem_equiv_conv _ _ _ _ _ _ _ _ (ckv_csv _ _ _ _ KT)
      (csv_le _ _ _ _ _ (cof_le_tl _ _) (ckv_csv _ _ _ _ KB)) Hf zeta).
  - exact I.
Qed.

Corollary ckv_r phi Gamma A A' : ckv phi Gamma A A' -> ckv phi Gamma A' A'.
Proof. intros K; exact (ckv_l _ _ _ _ (ckv_sym _ _ _ _ K)). Qed.

(** * Transitivity *)

Lemma ckv_trans A : forall phi Gamma A' A'', ckv phi Gamma A A' -> ckv phi Gamma A' A'' ->
  ckv phi Gamma A A''.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros phi Gamma A' A'' HK HK';
    pose proof (csv_trans _ _ _ _ _ (ckv_csv _ _ _ _ HK) (ckv_csv _ _ _ _ HK')) as H;
    split; [exact H | |exact H | |exact H | |exact H | |exact H | |exact H |]; cbn [ckv].
  5: destruct (decide phi a) eqn:Ha.
  5: { destruct HK as (_ & K); cbn [ckv] in K; rewrite Ha in K; exact (IHT _ _ _ _ K HK'). }
  all: pose proof (ckv_to_head _ _ _ _ HK') as K2.
  all: destruct HK as (_ & K); cbn [ckv] in K; try rewrite Ha in K.
  all: destruct (ty_head_at phi A') as [| A1 B1 | A1 B1 | A1 b0 b1 | c1 T1 f1 B1 |] eqn:Eh;
    try contradiction.
  all: destruct K2 as (_ & K2); cbn [ckv] in K2; try rewrite (ty_head_at_glue _ _ _ _ _ _ Eh) in K2.
  all: destruct (ty_head_at phi A'') as [| A2 B2 | A2 B2 | A2 e0 e1 | c2 T2 f2 B2 |] eqn:Eh2;
    try contradiction; try exact I.
  1, 2: destruct K as (KA & KB), K2 as (KA2 & KB2); split; [exact (IHA _ _ _ _ KA KA2) |];
    refine (IHB _ _ _ _ KB _);
    exact (ckv_ctx_conv _ _ _ _ _ _ (csv_sym _ _ _ _ (ckv_csv _ _ _ _ KA)) KB2).
  - exact (IHA _ _ _ _ K K2).
  - destruct K as (E1 & E2 & KT & KB & Hf), K2 as (E1' & E2' & KT' & KB' & Hf').
    pose proof (cof_le_swap _ _ _ E1) as L1; pose proof (cof_le_swap _ _ _ E2) as L2.
    split; [exact (entails_le _ _ _ E1' L1) |].
    split; [exact (entails_le _ _ _ E2 (cof_le_swap _ _ _ E2')) |].
    split; [exact (IHT _ _ _ _ KT (ckv_le _ _ _ _ _ L1 KT')) |]; split; [exact (IHB _ _ _ _ KB KB') |].
    intros zeta; refine (csem_tm_trans _ _ _ _ _ _ (Hf zeta) _).
    apply (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta L1)).
    exact (csem_equiv_conv _ _ _ _ _ _ _ _ (csv_le _ _ _ _ _ L2 (csv_sym _ _ _ _ (ckv_csv _ _ _ _ KT)))
      (csv_le _ _ _ _ _ (cof_le_tl _ _) (csv_sym _ _ _ _ (ckv_csv _ _ _ _ KB))) Hf' zeta).
Qed.
