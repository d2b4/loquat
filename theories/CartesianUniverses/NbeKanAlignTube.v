(** The aligned composition's tube in C4's completeness model (C4's
    Norm, part (n3d8g5f1), docs/plans/c4-norm.md): the tube
    [β ↦ t, ∀z.α ↦ fill_T] of the aligned composition at two Glue
    lines is related to the other where [β ∨ ∀z.α] holds, and to the
    base at [r], so that the premises of the incoherent composition
    (NbeKanIcom.v) hold of it.

    Source: Written here, following C3's NbeKanAlignTube.v
    (CartesianCircle), with C4's PER laws and [cper_split]
    (NbeSplit.v), which ask no equal types. C3's file follows C2's
    NbeKanAlignTube.v (CartesianGlue) and C2's OpenKanGlue.v
    ([kan_comp_glue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 (the aligned
    composition at Glue types, p. 449).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanIcomAlign.
From Loquat.CartesianUniverses Require Import NbeSplit NbeLineStage NbeSubst NbeSemDsubst NbeCperStat
  NbeShiftLaws NbeUnglueCross.
Import ListNotations.

(** * A split along a line *)

Lemma comp_eq_ctube_shift t rho delta sigma x s : cereg rho ->
  comp_eq (comp_shift s (ctube t rho delta sigma x)) (ctube t rho delta (dcomp s sigma) (dsubst s x)).
Proof.
  intros G; unfold ctube; eapply comp_eq_trans; [apply comp_eq_shift_eval, cereg_shift, G |].
  apply comp_eq_eval; [apply ceenv_shift_comp, G | apply seq_later_line].
Qed.

(** A tube that splits on [β] is related to a computation along the
    line that each branch is related to, at each later stage where [β]
    selects it. *)
Lemma cper_split_tube A rho rho0 delta c e t u (V : stage -> dim -> comp) sigma x :
  cereg rho -> cereg rho0 ->
  (forall s, comp_eq (comp_shift s (V sigma x)) (V (dcomp s sigma) (dsubst s x))) ->
  cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) (V sigma x) (V sigma x) ->
  (forall s, Semantics.sat (dcomp (dcomp s sigma) delta) c ->
     cper A (cenv_shift (dcomp s sigma) rho) (dscons (dsubst s x) (dcomp (dcomp s sigma) delta))
       (ctube t rho0 delta (dcomp s sigma) (dsubst s x)) (V (dcomp s sigma) (dsubst s x))) ->
  (forall s, ~ Semantics.sat (dcomp (dcomp s sigma) delta) c ->
     cper A (cenv_shift (dcomp s sigma) rho) (dscons (dsubst s x) (dcomp (dcomp s sigma) delta))
       (ctube u rho0 delta (dcomp s sigma) (dsubst s x)) (V (dcomp s sigma) (dsubst s x))) ->
  cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube (tsplit (cshift c) t (cshift e) u) rho0 delta sigma x) (V sigma x).
Proof.
  intros G G0 VS VV Ht Hu.
  assert (Back : forall s w, cper A (cenv_shift (dcomp s sigma) rho)
      (dscons (dsubst s x) (dcomp (dcomp s sigma) delta))
      (ctube w rho0 delta (dcomp s sigma) (dsubst s x)) (V (dcomp s sigma) (dsubst s x)) ->
    cper A (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dscons x (dcomp sigma delta)))
      (comp_shift s (ceval w (cenv_shift sigma rho0) (dscons x (dcomp sigma delta))))
      (comp_shift s (V sigma x))).
  { intros s w P; destruct (cper_reg _ _ _ _ _ VV) as (R & _).
    apply (cper_eenv _ (cenv_shift (dcomp s sigma) rho) _ (dscons (dsubst s x) (dcomp (dcomp s sigma) delta)));
      [apply cereg_shift, G | apply cereg_shift, cereg_shift, G | apply ceenv_sym, ceenv_shift_comp, G |
       apply seq_sym, seq_later_line |].
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ (cereg_shift _ _ G0)))
      (comp_eq_sym _ _ (comp_eq_ctube_shift _ _ _ _ _ _ G0)) _).
    exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ R) (comp_eq_sym _ _ (VS s)) P). }
  unfold ctube at 1; apply cper_split; [apply cereg_shift, G | apply cereg_shift, G0 | exact VV | |].
  - intros s Hs; apply Back, Ht.
    apply sat_later_iff, (proj1 (entails_shift_stage s x _ c) Hs).
  - intros s Hs; apply Back, Hu.
    intros Hc; apply Hs, (proj2 (entails_shift_stage s x _ c)), sat_later_iff, Hc.
Qed.

(** * The filler of [T] along the line *)

Section AlignTube.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KT : forall s, Semantics.sat (dcomp s delta) (call a) ->
     forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta)))).

Let F := fill T r c t b.
Let F' := fill T' r1 c' t' b'.
Let GL := TGlue a T f B.

Let W := tsplit (cshift c) t (cshift (call a)) F.
Let W' := tsplit (cshift c') t' (cshift (call a')) F'.

(** Where [∀z.α] holds, the filler of [T] is related at the Glue line
    to the other, to the other tube where [β] holds, and to the other
    base at [r]. *)
Lemma ics_fill S y : Semantics.sat (dcomp S delta) (call a) ->
  cper GL (cenv_shift S rho) (dscons y (dcomp S delta))
    (ctube F rho delta S y) (ctube F' rho' delta S y) /\
  (Semantics.sat (dcomp S delta) c ->
   cper GL (cenv_shift S rho) (dscons y (dcomp S delta)) (ctube F rho delta S y) (ctube t' rho' delta S y)) /\
  (dsubst (dcomp S delta) r = y ->
   cper GL (cenv_shift S rho) (dscons y (dcomp S delta))
     (ctube F rho delta S y) (comp_shift S (ceval b' rho' delta))).
Proof.
  intros Ha; destruct (ica_fill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H S Ha (KT S Ha) dvar y)
    as (F1 & F2 & F3).
  assert (GS : forall E, cereg E -> cereg (cenv_shift S E)) by (intros; apply cereg_shift; assumption).
  assert (G2 : cereg (cenv_shift dvar (cenv_shift S rho))) by (do 2 apply cereg_shift; exact G).
  assert (Mv : forall X w w',
    cper X (cenv_shift dvar (cenv_shift S rho)) (dscons y (dcomp dvar (dcomp S delta))) w w' ->
    cper X (cenv_shift S rho) (dscons y (dcomp S delta)) w w')
    by (intros X w w'; apply (cper_eenv _ _ _ _ _ _ _ G2 (GS _ G)
          (ceenv_shift_dvar _ (GS _ G)) (seq_dvar_cons _ _))).
  assert (L : forall E e, cereg E ->
    comp_eq (ceval e (cenv_shift dvar (cenv_shift S E)) (dscons y (dcomp dvar (dcomp S delta))))
      (ctube e E delta S y))
    by (intros E e GE; apply comp_eq_eval; [apply ceenv_shift_dvar, GS, GE | apply seq_dvar_cons]).
  assert (R : forall E e, cereg E -> creg (ctube e E delta S y)) by (intros; apply creg_eval, GS; assumption).
  pose proof (proj2 (decide_csubst _ _) (sat_call_point _ _ y Ha)) as D.
  split; [| split]; [| intros Hc | intros Hr]; apply (proj2 (cper_glue_on _ _ _ _ _ _ _ _ (GS _ G) D)), Mv;
    refine (cper_l_eq _ _ _ _ _ _ G2 (R _ _ G) (L _ _ G) _).
  - exact (cper_r_eq _ _ _ _ _ _ G2 (R _ _ G') (L _ _ G') F1).
  - exact (cper_r_eq _ _ _ _ _ _ G2 (R _ _ G') (L _ _ G') (F2 (sat_later _ _ _ Hc))).
  - refine (cper_r_eq _ _ _ _ _ _ G2 (creg_shift _ _ (creg_eval _ _ _ G')) _ (F3 _));
      [| rewrite <- Hr, !dsubst_dcomp, dsubst_id; reflexivity].
    eapply comp_eq_trans; [apply comp_eq_shift_eval, GS, G' |].
    eapply comp_eq_trans; [apply comp_eq_eval; [apply ceenv_shift_dvar, GS, G' | apply dcomp_id_l] |].
    apply comp_eq_sym, comp_eq_shift_eval, G'.
Qed.

Let later sigma s e : Semantics.sat (dcomp sigma delta) e -> Semantics.sat (dcomp (dcomp s sigma) delta) e.
Proof. intros He; apply sat_later_iff, sat_later, He. Qed.

(** * The widened tubes *)

(** Where [β ∨ ∀z.α] holds, the widened tubes are related: both are
    related to the other tube where [β] holds, and to the other filler
    where [∀z.α] does. *)
Lemma ics_left sigma x : Semantics.sat (dcomp sigma delta) c ->
  cper GL (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube W rho delta sigma x) (ctube t' rho' delta sigma x).
Proof.
  pose proof H as ((_ & _ & _ & _ & _ & Ht & _) & _).
  assert (GS : forall S, cereg (cenv_shift S rho)) by (intros; apply cereg_shift, G).
  intros Hc.
  apply (cper_split_tube _ _ _ _ _ _ _ _ _ _ _ G G (fun s => comp_eq_ctube_shift _ _ _ _ _ _ G') (cper_refl_r _ _ _ _ _ (GS _) (Ht sigma x Hc))).
  - intros s Hs; exact (Ht _ _ Hs).
  - intros s Hs; exfalso; exact (Hs (later _ _ _ Hc)).
Qed.

(** Where [∀z.α] holds, the widened tube is related to the other filler. *)
Lemma ics_right sigma x : Semantics.sat (dcomp sigma delta) (call a) ->
  cper GL (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube W rho delta sigma x) (ctube F' rho' delta sigma x).
Proof.
  pose proof H as ((_ & _ & _ & _ & _ & Ht & _) & _).
  assert (GS : forall S, cereg (cenv_shift S rho)) by (intros; apply cereg_shift, G).
  intros Ha.
  apply (cper_split_tube _ _ _ _ _ _ _ _ _ _ _ G G (fun s => comp_eq_ctube_shift _ _ _ _ _ _ G') (cper_refl_r _ _ _ _ _ (GS _) (proj1 (ics_fill sigma x Ha)))).
  - intros s Hs; destruct (ics_fill (dcomp s sigma) (dsubst s x) (later _ _ _ Ha)) as (F1 & F2 & _).
    exact (cper_trans _ _ _ _ _ _ (GS _) (Ht _ _ Hs) (cper_trans _ _ _ _ _ _ (GS _) (cper_sym _ _ _ _ _ (GS _) (F2 Hs)) F1)).
  - intros s _; exact (proj1 (ics_fill _ _ (later _ _ _ Ha))).
Qed.

Theorem ics_tube sigma x : Semantics.sat (dcomp sigma delta) (cor c (call a)) ->
  cper GL (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube W rho delta sigma x) (ctube W' rho' delta sigma x).
Proof.
  pose proof H as ((_ & _ & Ec & _ & _ & Ht & _) & _).
  assert (GS : forall S, cereg (cenv_shift S rho)) by (intros; apply cereg_shift, G).
  assert (Two : forall V, cper GL (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) (ctube W rho delta sigma x) V ->
    cper GL (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) (ctube W' rho' delta sigma x) V ->
    cper GL (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
      (ctube W rho delta sigma x) (ctube W' rho' delta sigma x))
    by (intros V L R; exact (cper_trans _ _ _ _ _ _ (GS _) L (cper_sym _ _ _ _ _ (GS _) R))).
  assert (VS : forall e s, comp_eq (comp_shift s (ctube e rho' delta sigma x))
                 (ctube e rho' delta (dcomp s sigma) (dsubst s x)))
    by (intros; apply comp_eq_ctube_shift, G').
  intros [Hc | Ha].
  - pose proof (cper_refl_r _ _ _ _ _ (GS _) (Ht sigma x Hc)) as VV.
    apply (Two (ctube t' rho' delta sigma x)).
    + exact (ics_left _ _ Hc).
    + apply (cper_split_tube _ _ _ _ _ _ _ _ _ _ _ G G' (VS t') VV).
      * intros s Hs; exact (cper_refl_r _ _ _ _ _ (GS _) (Ht _ _ (proj2 (Ec _) Hs))).
      * intros s Hs; exfalso; exact (Hs (proj1 (Ec _) (later _ _ _ Hc))).
  - pose proof (cper_refl_r _ _ _ _ _ (GS _) (proj1 (ics_fill sigma x Ha))) as VV.
    (* where [β] holds, the other tube is related to the other filler *)
    assert (TF : forall s, Semantics.sat (dcomp (dcomp s sigma) delta) c ->
      cper GL (cenv_shift (dcomp s sigma) rho) (dscons (dsubst s x) (dcomp (dcomp s sigma) delta))
        (ctube t' rho' delta (dcomp s sigma) (dsubst s x)) (ctube F' rho' delta (dcomp s sigma) (dsubst s x))).
    { intros s Hs; destruct (ics_fill (dcomp s sigma) (dsubst s x) (later _ _ _ Ha)) as (F1 & F2 & _).
      exact (cper_trans _ _ _ _ _ _ (GS _) (cper_sym _ _ _ _ _ (GS _) (F2 Hs)) F1). }
    apply (Two (ctube F' rho' delta sigma x)).
    + exact (ics_right _ _ Ha).
    + apply (cper_split_tube _ _ _ _ _ _ _ _ _ _ _ G G' (VS F') VV).
      * intros s Hs; exact (TF s (proj2 (Ec _) Hs)).
      * intros s _; exact (cper_refl_r _ _ _ _ _ (GS _) (proj1 (ics_fill _ _ (later _ _ _ Ha)))).
Qed.

(** The bases at each later stage, read at [r]. *)
Lemma ics_base sigma :
  cper GL (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (comp_shift sigma (ceval b rho delta)) (comp_shift sigma (ceval b' rho' delta)).
Proof.
  pose proof H as ((_ & _ & _ & _ & Hb & _) & _).
  exact (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
    (seq_shift_cons _ _ _) (cper_shift _ _ _ _ _ sigma G Hb)).
Qed.

(** Where [β ∨ ∀z.α] holds, the widened tube at [r] is the base: by
    the tube where [β] holds, and by the filler where [∀z.α] does. *)
Theorem ics_tube_base sigma : Semantics.sat (dcomp sigma delta) (cor c (call a)) ->
  cper GL (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube W rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta)).
Proof.
  intros Hca; pose proof H as ((_ & _ & _ & _ & _ & _ & Htb) & _).
  assert (GS : forall S, cereg (cenv_shift S rho)) by (intros; apply cereg_shift, G).
  assert (Er : forall s, dsubst s (dsubst (dcomp sigma delta) r) = dsubst (dcomp (dcomp s sigma) delta) r)
    by (intros; rewrite !dsubst_dcomp; reflexivity).
  apply (cper_split_tube _ _ _ _ _ _ _ _ (fun S _ => comp_shift S (ceval b rho delta)) _ _ G G).
  - intros s; apply comp_eq_shift_comp, creg_eval, G.
  - exact (cper_refl _ _ _ _ _ (GS _) (ics_base sigma)).
  - intros s Hs; rewrite Er; exact (Htb _ Hs).
  - intros s Hs; rewrite Er.
    assert (Ha : Semantics.sat (dcomp (dcomp s sigma) delta) (call a))
      by (destruct Hca as [Hc | Ha]; [exfalso; exact (Hs (later _ _ _ Hc)) | exact (later _ _ _ Ha)]).
    exact (cper_trans _ _ _ _ _ _ (GS _) (proj2 (proj2 (ics_fill _ _ Ha)) eq_refl)
      (cper_sym _ _ _ _ _ (GS _) (ics_base _))).
Qed.

(** The premises of the incoherent composition hold of the aligned
    composition's widened tube. *)
Theorem ica_hyps :
  ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a')) W W' b b'.
Proof.
  pose proof H as ((Er & Er' & _ & HA & Hb & _) & Rest).
  split; [| exact Rest].
  split; [exact Er |]; split; [exact Er' |]; split; [| split; [exact HA |]; split; [exact Hb |]].
  - intros s; exact (ica_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H s).
  - split; [exact ics_tube | exact ics_tube_base].
Qed.

End AlignTube.
