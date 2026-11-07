(** What a derivation between two Glue types off their cofibrations at
    the line's generic point says at the points of the line (C4's Norm,
    parts (n3d8h2c3b) and (n4e8b), docs/plans/c4-norm.md). The derivation
    is a [teq_glue] ([teq_glue_glue_inv]), whose clauses hold at every
    later stage of it, and so at every point of every later stage of the
    line ([gen_point]). Where the cofibration holds, at the pairs reached
    ([kreach]), the parts' types are read off the equivalences' types
    (NbeEquivParts.v), every pair reached being a renaming of a later
    stage ([kreach_norm]). NbeKanGlueParts.v reads them.

    Source: Written here, following NbeKanLineGlueOff.v's
    [ckan_at_glue_glue_valid] and NbeKanLineGlueAll.v's [ic_kan_line],
    which read the same premises off the semantic judgments; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeEquivParts.
From Loquat.CartesianUniverses Require Import NbeKanLineEl NbeKanLineGlueAll Equivalences.
Import ListNotations.

(** * The derivation at the generic point *)

(** A derivation between two Glue types off their cofibrations is a
    [teq_glue]: its clauses at every later stage. *)
Lemma teq_glue_glue_inv l a T f B a' T' f' B' E D E' D' R :
  decide [] (csubst D a) = false -> decide [] (csubst D' a') = false ->
  teq l (TGlue a T f B) E D (TGlue a' T' f' B') E' D' R ->
  (forall s, decide [] (csubst (dcomp s D) a) = decide [] (csubst (dcomp s D') a')) /\
  (forall s, cteq l B (cenv_shift s E) (dcomp s D) B' (cenv_shift s E') (dcomp s D')) /\
  (forall s, decide [] (csubst (dcomp s D) a) = true -> exists RE,
     teq l (equiv T B) (cenv_shift s E) (dcomp s D) (equiv T' B') (cenv_shift s E') (dcomp s D') RE /\
     RE (ceval f (cenv_shift s E) (dcomp s D)) (ceval f' (cenv_shift s E') (dcomp s D'))).
Proof.
  intros Ea Ea' X; inversion X; subst; try congruence.
  split; [exact H9 | split; [intros s; exists (RB s); exact (H11 s) |]].
  intros s Hs; exists (RE s); split; [exact (H25 s Hs) | exact (H26 s Hs)].
Qed.

(** * Stages *)

Lemma env_later F E s sigma : cereg F -> ceenv E (cenv_shift s F) ->
  ceenv (cenv_shift sigma E) (cenv_shift (dcomp sigma s) F).
Proof. intros GF H; exact (ceenv_trans _ _ _ (ceenv_shift sigma _ _ H) (ceenv_shift_comp _ _ _ GF)). Qed.

Lemma stage_later D D0 s sigma : seq D (dcomp s D0) -> seq (dcomp sigma D) (dcomp (dcomp sigma s) D0).
Proof. intros H; exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl sigma) H) (seq_sym _ _ (dcomp_assoc _ _ _))). Qed.

Lemma seq_point_sh1 x sigma D r :
  seq (dcomp (dscons x (dcomp sigma D)) (fun n => dsubst dshift (dscons r dvar n))) (dscons (dsubst (dcomp sigma D) r) (dcomp sigma D)).
Proof. intros [| n]; unfold dcomp; cbn; rewrite <- ?dsubst_dcomp; reflexivity. Qed.

Lemma seq_point_sh2 x sigma y D r :
  seq (dcomp (dscons x (dcomp sigma (dscons y D))) (fun n => dsubst dshift (dsubst dshift (dscons r dvar n))))
    (dscons (dsubst (dcomp sigma D) r) (dcomp sigma D)).
Proof. intros [| n]; unfold dcomp; cbn; rewrite <- ?dsubst_dcomp; reflexivity. Qed.

Section GlueClauses.

Variables (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Ea : decide [] (csubst (dup delta) a) = false) (Ea' : decide [] (csubst (dup delta) a') = false).

(** * The points of the line *)

(** Every point of a later stage is a later stage of the generic
    point. *)
Lemma gen_point E sigma x : cereg E ->
  ceenv (cenv_shift (dscons x sigma) (cenv_shift dshift E)) (cenv_shift sigma E) /\
  seq (dcomp (dscons x sigma) (dscons (dvar 0) (dcomp dshift delta))) (dscons x (dcomp sigma delta)).
Proof.
  intros GE; split.
  - refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ GE) (ceenv_shift_seq _ _ _ GE _)); intros n; reflexivity.
  - intros [| n]; [reflexivity |]; unfold dcomp; cbn; rewrite <- dsubst_dcomp; reflexivity.
Qed.

(** * The derivation's clauses at the points *)

Let Eg := cenv_shift dshift rho.
Let Eg' := cenv_shift dshift rho'.
Let gen := dscons (dvar 0) (dcomp dshift delta).

Section Gen.

Variable R0 : crel.
Hypothesis D0 : teq l (TGlue a T f B) Eg gen (TGlue a' T' f' B') Eg' gen R0.

Lemma gen_off : decide [] (csubst gen a) = false /\ decide [] (csubst gen a') = false.
Proof. unfold gen; rewrite !(decide_seq _ _ _ (seq_dup_dshift delta)); split; assumption. Qed.

(** Where the cofibration holds at a point of a later stage, the parts
    are related at every renaming of it. *)
Lemma parts_at xi s y : decide [] (csubst (dscons y (dcomp s delta)) a) = true ->
  cteq l T (cenv_ren xi (cenv_shift s rho)) (dscons y (dcomp s delta))
    T' (cenv_ren xi (cenv_shift s rho')) (dscons y (dcomp s delta)) /\
  cteq l B (cenv_ren xi (cenv_shift s rho)) (dscons y (dcomp s delta))
    B' (cenv_ren xi (cenv_shift s rho')) (dscons y (dcomp s delta)).
Proof.
  intros Hy; destruct gen_off as (Eo & Eo').
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eo Eo' D0) as (_ & _ & HE).
  destruct (gen_point rho s y G) as (Q & S); destruct (gen_point rho' s y G') as (Q' & S').
  rewrite <- (decide_seq a _ _ S) in Hy; destruct (HE _ Hy) as (RE & X & Hf).
  assert (Gt : cereg (cenv_shift (dscons y s) Eg)) by (apply cereg_shift, cereg_shift, G).
  assert (Gt' : cereg (cenv_shift (dscons y s) Eg')) by (apply cereg_shift, cereg_shift, G').
  destruct (teq_equiv_parts _ _ _ _ _ _ _ _ _ _ _ _ Gt Gt' (creg_eval _ _ _ Gt) (creg_eval _ _ _ Gt') X Hf)
    as (PT & PB).
  (* moved from the later stage of the generic point *)
  assert (M : forall Y Y', cteq l Y (cenv_ren xi (cenv_shift dvar (cenv_shift (dscons y s) Eg)))
      (dcomp dvar (dcomp (dscons y s) gen)) Y' (cenv_ren xi (cenv_shift dvar (cenv_shift (dscons y s) Eg')))
      (dcomp dvar (dcomp (dscons y s) gen)) ->
    cteq l Y (cenv_ren xi (cenv_shift s rho)) (dscons y (dcomp s delta))
      Y' (cenv_ren xi (cenv_shift s rho')) (dscons y (dcomp s delta))).
  { intros Y Y' C.
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_ren xi _ _ (ceenv_trans _ _ _ (ceenv_shift_dvar _ Gt) Q))
      (seq_trans _ _ _ (dcomp_id_l _) S) (ceenv_ren xi _ _ (ceenv_trans _ _ _ (ceenv_shift_dvar _ Gt') Q'))
      (seq_trans _ _ _ (dcomp_id_l _) S') C);
      apply cereg_ren, cereg_shift; try assumption; apply cereg_shift; assumption. }
  split; apply M; [exact (PT xi dvar) | exact (PB xi dvar)].
Qed.

(** The parts at [r'] at every pair reached from a later stage where
    the cofibration holds there. *)
Lemma reached_parts E E' D s r0 r2 : cereg E -> cereg E' -> ceenv E (cenv_shift s rho) ->
  ceenv E' (cenv_shift s rho') -> seq D (dcomp s delta) -> dsubst D r0 = dsubst D r2 ->
  forall E1 E1' D1, kreach E E' D E1 E1' D1 -> Semantics.sat D1 (csubst1 r0 a) ->
  cteq l (ty_dsubst1 r0 T) E1 D1 (ty_dsubst1 r2 T') E1' D1 /\
  cteq l (ty_dsubst1 r0 B) E1 D1 (ty_dsubst1 r2 B') E1' D1.
Proof.
  intros GE GE' HE HE' HD Er E1 E1' D1 K Ha.
  destruct (kreach_reg _ _ _ _ _ _ GE GE' K) as (G1 & G1').
  pose proof (NbeKanLineGlueAll.kreach_dim _ _ _ _ _ _ _ _ K Er) as Er1.
  destruct (kreach_norm _ _ _ _ _ _ GE GE' K) as (xi & sigma & H1 & H1' & HD1).
  assert (Q : ceenv (cenv_ren xi (cenv_shift (dcomp sigma s) rho)) E1)
    by exact (ceenv_sym _ _ (ceenv_trans _ _ _ H1 (ceenv_ren xi _ _ (env_later _ _ _ _ G HE)))).
  assert (Q' : ceenv (cenv_ren xi (cenv_shift (dcomp sigma s) rho')) E1')
    by exact (ceenv_sym _ _ (ceenv_trans _ _ _ H1' (ceenv_ren xi _ _ (env_later _ _ _ _ G' HE')))).
  assert (S1 : seq D1 (dcomp (dcomp sigma s) delta))
    by exact (seq_trans _ _ _ HD1 (stage_later _ _ _ _ HD)).
  assert (Hy : decide [] (csubst (dscons (dsubst D1 r0) (dcomp (dcomp sigma s) delta)) a) = true).
  { rewrite <- (decide_seq a _ _ (dscons_seq _ _ _ S1)).
    apply (proj2 (decide_csubst _ _)), (proj1 (Semantics.sat_csubst1 _ _ _)), Ha. }
  destruct (parts_at xi _ _ Hy) as (PT & PB).
  assert (S2 : seq (dscons (dsubst D1 r0) (dcomp (dcomp sigma s) delta)) (dcomp D1 (dscons r0 dvar)))
    by (intros [| n]; [reflexivity | exact (eq_sym (S1 n))]).
  assert (S2' : seq (dscons (dsubst D1 r0) (dcomp (dcomp sigma s) delta)) (dcomp D1 (dscons r2 dvar)))
    by (intros [| n]; [exact Er1 | exact (eq_sym (S1 n))]).
  assert (GR : cereg (cenv_ren xi (cenv_shift (dcomp sigma s) rho))) by (apply cereg_ren, cereg_shift, G).
  assert (GR' : cereg (cenv_ren xi (cenv_shift (dcomp sigma s) rho'))) by (apply cereg_ren, cereg_shift, G').
  unfold ty_dsubst1; split; apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G1 G1'));
    [exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GR GR' G1 G1' Q S2 Q' S2' PT) |
     exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GR GR' G1 G1' Q S2 Q' S2' PB)].
Qed.

End Gen.

End GlueClauses.
