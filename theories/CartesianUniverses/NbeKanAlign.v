(** The aligned composition in C4's completeness model (C4's Norm,
    part (n3d8g5f2), docs/plans/c4-norm.md), where the Glue line's
    cofibration holds along the whole line: there the aligned
    composition [com_glue] is related to the composition in [T], since
    its widened tube is [T]'s filler there and the incoherent
    composition is related to its tube (NbeKanIcom.v). The premises of
    the incoherent composition that its fibers and the line of [B]
    give are bundled as [ic_kan].

    Source: Written here, following C3's NbeKanAlign.v
    (CartesianCircle), with C4's PER laws and [cper_split] (NbeSplit.v),
    which ask no equal types, so without C3's line at the identity.
    C3's file follows C2's NbeKanAlign.v (CartesianGlue) and C2's
    OpenKanGlue.v ([kan_comp_glue]), for the definitions of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (the aligned
    composition at Glue types, p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanAlignTube,
    CartesianUniverses.NbeKanIcom, CartesianUniverses.NbeKanIcomTube,
    CartesianUniverses.NbeSplit, CartesianUniverses.NbeLineStage,
    CartesianUniverses.NbeLineInstance, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeUnglueCross,
    CartesianUniverses.NbeSemUnglue, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeKanSigmaLaws, CartesianUniverses.ComGlue,
    CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanAlignTube.
From Loquat.CartesianUniverses Require Import NbeKanIcom NbeKanIcomTube NbeSplit NbeLineStage
  NbeLineInstance NbeSubst NbeSemDsubst NbeSubstWk NbeShiftLaws NbeUnglueCross NbeSemUnglue NbeKanFill
  NbeKanSigmaLaws ComGlue.
Import ListNotations.

(** * The premises from the fibers and the line of [B] *)

(** The premises of the incoherent composition beside [ic_hyps]: the
    line of [B] Kan at every later stage, the constant line at
    [B⟨r'/z⟩] Kan, and, where [α⟨r'/z⟩] holds, the fibers over the
    compositions in [B] Kan, equal and contractible. *)
Definition ic_kan (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty)
  (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim) (c c' : cof) (t t' b b' : tm) : Prop :=
  let v := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b) in
  let v' := com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b') in
  let A := hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v in
  let A' := hfiber (ty_dsubst1 r1' T') (ty_dsubst1 r1' B') (equiv_fun (tm_dsubst1 r1' f')) v' in
  (forall s, ckan_at l B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) /\
  ckan_at l (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B')) rho rho' delta /\
  (forall s, ckan_at l (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B'))
     (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) /\
  (forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) ->
     ckan_at l (ty_dshift A) (ty_dshift A') (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) /\
  (forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
     cteq l A (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
       A' (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta))) /\
  (forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
     cper (contractible A) (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
       (ceval (app (snd (tm_dsubst1 r' f)) v) (cenv_shift sigma (cenv_shift s rho))
          (dcomp sigma (dcomp s delta)))
       (ceval (app (snd (tm_dsubst1 r1' f')) v') (cenv_shift sigma (cenv_shift s rho'))
          (dcomp sigma (dcomp s delta)))).

Lemma cper_icom_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' :
  cereg rho -> cereg rho' ->
  ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  ic_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval (icom_glue a T f B r r' c t b) rho delta)
    (ceval (icom_glue a' T' f' B' r1 r1' c' t' b') rho' delta).
Proof.
  intros G G' H (K & KW0 & KW & KA & HA & HK).
  exact (cper_icom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K KW0 KW KA HA HK).
Qed.

Lemma cper_icom_tube_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' :
  cereg rho -> cereg rho' ->
  ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  ic_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  Semantics.sat delta (cor c (ceq r r')) ->
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval (icom_glue a T f B r r' c t b) rho delta)
    (ceval (tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b') rho' delta).
Proof.
  intros G G' H (K & KW0 & KW & KA & HA & HK).
  exact (cper_icom_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K KW0 KW KA HA HK).
Qed.

(** * The aligned composition on the cofibration *)

Section Align.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).

Let W := tsplit (cshift c) t (cshift (call a)) (fill T r c t b).
Let W' := tsplit (cshift c') t' (cshift (call a')) (fill T' r1 c' t' b').

Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KT : forall s, Semantics.sat (dcomp s delta) (call a) ->
     forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta))))
  (KT0 : ckan_at l T T' rho rho' delta)
  (KTs : forall s, Semantics.sat (dcomp s delta) (call a) ->
     ckan_at l T T' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (Kic : ic_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1'
     (cor c (call a)) (cor c' (call a')) W W' b b').

Lemma ica_call0 : Semantics.sat delta (call a) -> Semantics.sat delta (call a').
Proof.
  intros Ha; apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)),
    (ica_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar),
    (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Ha.
Qed.

(** Where [∀z.α] holds, the other side's widened tube at [r'] is
    related to the composition in [T]: by the other tube where [β]
    holds, and elsewhere by the other filler, which is there the other
    composition. *)
Lemma ica_tube_com : Semantics.sat delta (call a) ->
  cper T rho (dscons (dsubst delta r') delta) (ceval W' rho' (dscons (dsubst delta r') delta))
    (ceval (com T r r' c t b) rho delta).
Proof.
  intros Ha; pose proof (ica_call0 Ha) as Ha'.
  pose proof (ckan_prem_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' Ha Ha' (proj1 H)) as PT.
  pose proof PT as (Er & Er' & Ec & HL & Hb & Ht & Htb).
  pose proof (KT0 _ _ _ _ _ _ _ _ _ _ Er Er' Ec HL Hb Ht Htb) as (K1 & _).
  assert (Ks : forall s,
    cper T (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r') (dcomp s delta))
      (ceval (com T r r' c t b) (cenv_shift s rho) (dcomp s delta))
      (ceval (com T' r1 r1' c' t' b') (cenv_shift s rho') (dcomp s delta)) /\
    (Semantics.sat (dcomp s delta) c ->
     cper T (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r') (dcomp s delta))
       (ceval (com T r r' c t b) (cenv_shift s rho) (dcomp s delta))
       (ceval t' (cenv_shift s rho') (dscons (dsubst (dcomp s delta) r') (dcomp s delta))))).
  { intros s; destruct (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' PT)
      as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
    destruct (KTs s (sat_later _ _ _ Ha) _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (P1 & P2 & _).
    exact (conj P1 P2). }
  assert (Mv : forall s u, cper T (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r') (dcomp s delta))
      (ceval u (cenv_shift s rho') (dscons (dsubst (dcomp s delta) r') (dcomp s delta)))
      (ceval (com T r r' c t b) (cenv_shift s rho) (dcomp s delta)) ->
    cper T (cenv_shift s rho) (dcomp s (dscons (dsubst delta r') delta))
      (comp_shift s (ceval u rho' (dscons (dsubst delta r') delta)))
      (comp_shift s (ceval (com T r r' c t b) rho delta))).
  { intros s u P.
    apply (cper_eenv _ (cenv_shift s rho) _ (dscons (dsubst (dcomp s delta) r') (dcomp s delta)));
      [apply cereg_shift, G | apply cereg_shift, G | apply ceenv_refl | apply seq_sym, seq_shift_cons |].
    pose proof (comp_eq_eval_line u rho' delta (dsubst delta r') s G') as Q.
    rewrite <- dsubst_dcomp in Q.
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G')) Q _).
    exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) P). }
  apply cper_split; [exact G | exact G' | exact (cper_refl _ _ _ _ _ G K1) | |].
  - intros s Hs; apply Mv.
    apply (proj1 (entails_shift_stage s _ delta c')), (proj2 (Ec s)) in Hs.
    exact (cper_sym _ _ _ _ _ (cereg_shift _ _ G) (proj2 (Ks s) Hs)).
  - intros s _; apply Mv.
    assert (Es : dsubst (dcomp s delta) r' = dsubst (dcomp s delta) r1')
      by (rewrite !dsubst_dcomp, Er'; reflexivity).
    apply (proj1 (cper_l_dsubst T _ _ _ (fill T' r1 c' t' b') (dscons r1' dvar) (cenv_shift s rho')
      (dcomp s delta) (dscons (dsubst (dcomp s delta) r') (dcomp s delta)) (cereg_shift _ _ G)
      (cereg_shift _ _ G') (creg_eval _ _ _ (cereg_shift _ _ G))
      ltac:(intros [| n]; [exact (eq_sym Es) | reflexivity]))).
    rewrite tm_dsubst1_fill.
    exact (cper_sym _ _ _ _ _ (cereg_shift _ _ G) (proj1 (Ks s))).
Qed.

(** Where [∀z.α] holds, the aligned composition is related to the
    composition in [T]: the incoherent composition is related to the
    other side's widened tube, which is there the other tube or the
    other filler at [r']. *)
Theorem cper_com_glue_on : Semantics.sat delta (call a) ->
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval (com_glue a T f B r r' c t b) rho delta)
    (ceval (com T r r' c t b) rho delta).
Proof.
  intros Ha; pose proof (ica_call0 Ha) as Ha'.
  pose proof (ica_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KT) as HW.
  refine (cper_trans _ _ _ _ _ _ G
    (cper_icom_tube_kan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW Kic (or_introl (or_intror Ha))) _).
  refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G'
    (sat_entails_nil delta (cor c' (call a')) (or_intror Ha')))) _).
  apply (cper_ty1 _ _ _ _ _ _ G), (cper_l_tm1 _ _ _ _ _ _ _ _ G G' (creg_eval _ _ _ G)).
  pose proof H as ((_ & Er' & _) & _); rewrite <- Er'.
  apply (proj2 (cper_glue_on _ _ _ _ _ _ _ _ G (proj2 (decide_csubst _ _) (sat_call_point _ _ _ Ha)))).
  exact (ica_tube_com Ha).
Qed.

End Align.
