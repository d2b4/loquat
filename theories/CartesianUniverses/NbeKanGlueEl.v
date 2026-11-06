(** The Kan predicate of C4's completeness model at two Glue types off
    their cofibrations at the line's generic point, whose [T] and [B]
    are decodings of codes related at [TU j], against a right side
    related to them at the line's later stages only (C4's Norm, part
    (n3d8h2c3b), docs/plans/c4-norm.md). The derivation at the generic
    point is a [teq_glue] ([teq_glue_glue_inv]), whose clauses hold at
    every later stage of it, and so at every point of every later stage
    of the line ([gen_point]): they give NbeKanGlue.v's
    [ckan_at_glue_glue] the lines of [B] equal, the cofibrations
    deciding alike and the equivalences related where they hold. The
    decodings are Kan against every right side by NbeKanLineEl.v's
    [ckan_at_el], and the incoherent composition's premises come from
    NbeKanIcomKan.v's [ic_kan_widened], whose types at [r'] at the
    pairs reached ([kreach]) where the cofibration holds there are read
    off the equivalences' types (NbeEquivParts.v), every pair reached
    being a renaming of a later stage ([kreach_norm]).

    Source: Written here, following NbeKanLineGlueOff.v's
    [ckan_at_glue_glue_valid] and NbeKanLineGlueAll.v's [ic_kan_line],
    which read the same premises off the semantic judgments; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanGlue,
    CartesianUniverses.NbeKanIcomKan, CartesianUniverses.NbeKanLineEl,
    CartesianUniverses.NbeEquivParts, CartesianUniverses.NbeReach,
    CartesianUniverses.NbeKanLineGlueAll, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeElPrem, CartesianUniverses.NbeAbsKripke,
    CartesianUniverses.NbeKanLeftSubst, CartesianUniverses.Equivalences,
    CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanGlue NbeKanIcomKan NbeEquivParts.
From Loquat.CartesianUniverses Require Import NbeKanLineEl NbeKanLineGlueAll NbeReach NbeSemDsubst NbeAbsKripke NbeElPrem
  NbeKanLeftSubst Equivalences.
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

(** Every pair reached is a renaming of a later stage. *)
Lemma kreach_norm E E' D E1 E1' D1 : cereg E -> cereg E' -> kreach E E' D E1 E1' D1 ->
  exists xi sigma, ceenv E1 (cenv_ren xi (cenv_shift sigma E)) /\
    ceenv E1' (cenv_ren xi (cenv_shift sigma E')) /\ seq D1 (dcomp sigma D).
Proof.
  intros G G' K; induction K as [| xi s E1 E1' D1 K (xi0 & s0 & H1 & H1' & HD) |
    s E1 E1' D1 K (xi0 & s0 & H1 & H1' & HD)].
  - exists (fun n => n), dvar; split; [| split].
    + exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G))).
    + exact (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ G'))).
    + exact (seq_sym _ _ (dcomp_id_l D)).
  - exists (fun n => xi (xi0 n)), (dcomp s s0); split; [| split].
    + exact (ceenv_trans _ _ _ (ceenv_kripke xi s _ _ H1) (ceenv_kripke2 xi0 s0 xi s E G)).
    + exact (ceenv_trans _ _ _ (ceenv_kripke xi s _ _ H1') (ceenv_kripke2 xi0 s0 xi s E' G')).
    + exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) HD) (seq_sym _ _ (dcomp_assoc s s0 D))).
  - exists (fun n => xi0 n), (dcomp s s0); split; [| split].
    + refine (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_ren_id _)) _).
      exact (ceenv_trans _ _ _ (ceenv_kripke (fun n => n) s _ _ H1) (ceenv_kripke2 xi0 s0 (fun n => n) s E G)).
    + refine (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_ren_id _)) _).
      exact (ceenv_trans _ _ _ (ceenv_kripke (fun n => n) s _ _ H1') (ceenv_kripke2 xi0 s0 (fun n => n) s E' G')).
    + exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) HD) (seq_sym _ _ (dcomp_assoc s s0 D))).
Qed.

(** * Stages *)

Lemma env_later F E s sigma : cereg F -> ceenv E (cenv_shift s F) ->
  ceenv (cenv_shift sigma E) (cenv_shift (dcomp sigma s) F).
Proof. intros GF H; exact (ceenv_trans _ _ _ (ceenv_shift sigma _ _ H) (ceenv_shift_comp _ _ _ GF)). Qed.

Lemma stage_later D D0 s sigma : seq D (dcomp s D0) -> seq (dcomp sigma D) (dcomp (dcomp sigma s) D0).
Proof. intros H; exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl sigma) H) (seq_sym _ _ (dcomp_assoc _ _ _))). Qed.

Lemma seq_point_dup x sigma y D : seq (dcomp (dscons x (dcomp sigma (dscons y D))) (dup dshift)) (dscons x (dcomp sigma D)).
Proof. intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn; reflexivity. Qed.

Lemma seq_point_sh1 x sigma D r :
  seq (dcomp (dscons x (dcomp sigma D)) (fun n => dsubst dshift (dscons r dvar n))) (dscons (dsubst (dcomp sigma D) r) (dcomp sigma D)).
Proof. intros [| n]; unfold dcomp; cbn; rewrite <- ?dsubst_dcomp; reflexivity. Qed.

Lemma seq_point_sh2 x sigma y D r :
  seq (dcomp (dscons x (dcomp sigma (dscons y D))) (fun n => dsubst dshift (dsubst dshift (dscons r dvar n))))
    (dscons (dsubst (dcomp sigma D) r) (dcomp sigma D)).
Proof. intros [| n]; unfold dcomp; cbn; rewrite <- ?dsubst_dcomp; reflexivity. Qed.

Section GlueEl.

Variables (l j : nat) (a : cof) (u f w : tm) (a' : cof) (T' : ty) (f' : tm) (B' : ty)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (UB : forall sigma x, exists c, cper (TU j) rho delta (ceval w (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c)
  (UT : forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a) = true ->
     exists c, cper (TU j) rho delta (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c)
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

(** The decoding of a term whose code is related at [TU j] at the
    points where [P] holds is Kan at a substitution of dimensions,
    against every right side, where every point it reaches is one. *)
Lemma ckan_el_at v (P : stage -> Prop) zeta E0 D0 A1 E1 :
  (forall sigma x, P (dscons x (dcomp sigma delta)) ->
     exists c, cper (TU j) rho delta (ceval v (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c) ->
  cereg E0 -> cereg E1 ->
  (forall sigma x, exists sigma0 x0, ceenv (cenv_shift sigma E0) (cenv_shift sigma0 rho) /\
     seq (dcomp (dscons x (dcomp sigma D0)) zeta) (dscons x0 (dcomp sigma0 delta)) /\
     P (dscons x0 (dcomp sigma0 delta))) ->
  ckan_at l (ty_dsubst zeta (TEl v)) A1 E0 E1 D0.
Proof.
  intros HV GE0 GE1 HPt; cbn [ty_dsubst].
  apply (ckan_at_el l j _ _ _ _ _ GE0 GE1).
  intros sigma x; destruct (HPt sigma x) as (sigma0 & x0 & HE & HD & HPx).
  destruct (HV sigma0 x0 HPx) as (c & Hc); exists c; apply (cper_univ_move j rho delta).
  refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ (cereg_shift _ _ GE0)) (csim_dsubst_at _ _ _ _) _).
  exact (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ (cereg_shift _ _ GE0))
           (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ HE) (seq_sym _ _ HD)) Hc).
Qed.

(** * The derivation's clauses at the points *)

Let Eg := cenv_shift dshift rho.
Let Eg' := cenv_shift dshift rho'.
Let gen := dscons (dvar 0) (dcomp dshift delta).

Section Gen.

Variable R0 : crel.
Hypothesis D0 : teq l (TGlue a (TEl u) f (TEl w)) Eg gen (TGlue a' T' f' B') Eg' gen R0.

Lemma gen_off : decide [] (csubst gen a) = false /\ decide [] (csubst gen a') = false.
Proof. unfold gen; rewrite !(decide_seq _ _ _ (seq_dup_dshift delta)); split; assumption. Qed.

(** Where the cofibration holds at a point of a later stage, the parts
    are related at every renaming of it. *)
Lemma parts_at xi s y : decide [] (csubst (dscons y (dcomp s delta)) a) = true ->
  cteq l (TEl u) (cenv_ren xi (cenv_shift s rho)) (dscons y (dcomp s delta))
    T' (cenv_ren xi (cenv_shift s rho')) (dscons y (dcomp s delta)) /\
  cteq l (TEl w) (cenv_ren xi (cenv_shift s rho)) (dscons y (dcomp s delta))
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
  cteq l (ty_dsubst1 r0 (TEl u)) E1 D1 (ty_dsubst1 r2 T') E1' D1 /\
  cteq l (ty_dsubst1 r0 (TEl w)) E1 D1 (ty_dsubst1 r2 B') E1' D1.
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

(** The incoherent composition's premises at a later stage, by
    NbeKanIcomKan.v's [ic_kan_widened]. *)
Lemma ic_at E E' D s r r1 r' r1' c c' t t' b b' : cereg E -> cereg E' -> ceenv E (cenv_shift s rho) ->
  ceenv E' (cenv_shift s rho') -> seq D (dcomp s delta) ->
  ic_hyps l a (TEl u) f (TEl w) a' T' f' B' E E' D r r1 r' r1' c c' t t' b b' ->
  ic_kan l a (TEl u) f (TEl w) a' T' f' B' E E' D r r1 r' r1' (cor c (call a)) (cor c' (call a'))
    (tsplit (cshift c) t (cshift (call a)) (fill (TEl u) r c t b))
    (tsplit (cshift c') t' (cshift (call a')) (fill T' r1 c' t' b')) b b'.
Proof.
  intros GE GE' HE HE' HD H.
  assert (Er : dsubst D r' = dsubst D r1') by exact (proj1 (proj2 (proj1 H))).
  pose proof (fun s1 => env_later _ _ _ s1 G HE) as HE1.
  pose proof (fun s1 sigma => env_later _ _ _ sigma G (HE1 s1)) as HE2.
  pose proof (fun s1 sigma sigma' => env_later _ _ _ sigma' G (HE2 s1 sigma)) as HE3.
  pose proof (fun s1 => stage_later _ _ _ s1 HD) as HD1.
  pose proof (fun s1 sigma => stage_later _ _ _ sigma (HD1 s1)) as HD2.
  pose proof (fun s1 sigma sigma' => stage_later _ _ _ sigma' (HD2 s1 sigma)) as HD3.
  assert (GS : forall s1 F, cereg F -> cereg (cenv_shift s1 F)) by (intros; apply cereg_shift; assumption).
  apply (ic_kan_widened _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE' H).
  - intros s1 Ha sigma y; apply (ckan_el_at u (fun D => decide [] (csubst D a) = true)); [exact UT | auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma (dcomp s1 s))), x; split; [exact (HE3 _ _ _) | split].
    + exact (seq_trans _ _ _ (seq_point_dup _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq x _ _ (seq_trans _ _ _ (stage_later _ _ _ (dcomp sigma' sigma) (HD1 s1))
        (dcomp_seq _ _ _ _ (dcomp_assoc _ _ _) (seq_refl _))))).
      exact (sat_call_at _ _ _ _ Ha).
  - intros s1; rewrite <- (SyntaxLaws.ty_dsubst_id (TEl w)).
    apply (ckan_el_at w (fun _ => True)); [intros sigma x _; exact (UB sigma x) | auto | auto |].
    intros sigma x; exists (dcomp sigma (dcomp s1 s)), x; split; [exact (HE2 _ _) | split; [| exact I]].
    exact (seq_trans _ _ _ (dcomp_id_r _) (dscons_seq _ _ _ (HD2 _ _))).
  - intros s1; unfold ty_dshift, ty_dsubst1; rewrite (SyntaxLaws.ty_dsubst_comp (TEl w)).
    apply (ckan_el_at w (fun _ => True)); [intros sigma x _; exact (UB sigma x) | auto | auto |].
    intros sigma x; exists (dcomp sigma (dcomp s1 s)), (dsubst (dcomp sigma (dcomp s1 D)) r'); split; [exact (HE2 _ _) | split; [| exact I]].
    exact (seq_trans _ _ _ (seq_point_sh1 _ _ _ _) (dscons_seq _ _ _ (HD2 _ _))).
  - intros s1 sigma y; unfold ty_dshift, ty_dsubst1; rewrite !(SyntaxLaws.ty_dsubst_comp (TEl w)).
    apply (ckan_el_at w (fun _ => True)); [intros sigma0 x _; exact (UB sigma0 x) | auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma (dcomp s1 s))), (dsubst (dcomp sigma' (dcomp sigma (dcomp s1 D))) r').
    split; [exact (HE3 _ _ _) | split; [| exact I]].
    exact (seq_trans _ _ _ (seq_point_sh2 _ _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
  - intros s1 Ha; unfold ty_dshift, ty_dsubst1; rewrite (SyntaxLaws.ty_dsubst_comp (TEl u)).
    apply (ckan_el_at u (fun D => decide [] (csubst D a) = true)); [exact UT | auto | auto |].
    intros sigma x; exists (dcomp sigma (dcomp s1 s)), (dsubst (dcomp sigma (dcomp s1 D)) r'); split; [exact (HE2 _ _) | split].
    + exact (seq_trans _ _ _ (seq_point_sh1 _ _ _ _) (dscons_seq _ _ _ (HD2 _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq _ _ _ (HD2 _ _))).
      apply (proj2 (decide_csubst _ _)), (proj1 (Semantics.sat_csubst1 _ _ _)), Semantics.sat_mono, Ha.
  - intros s1 Ha sigma y; unfold ty_dshift, ty_dsubst1; rewrite !(SyntaxLaws.ty_dsubst_comp (TEl u)).
    apply (ckan_el_at u (fun D => decide [] (csubst D a) = true)); [exact UT | auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma (dcomp s1 s))), (dsubst (dcomp sigma' (dcomp sigma (dcomp s1 D))) r').
    split; [exact (HE3 _ _ _) | split].
    + exact (seq_trans _ _ _ (seq_point_sh2 _ _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq _ _ _ (HD3 _ _ _))).
      apply (proj2 (decide_csubst _ _)), (proj1 (Semantics.sat_csubst1 _ _ _)), Semantics.sat_mono, Semantics.sat_mono, Ha.
  - intros E1 E1' D1 K Ha; exact (proj1 (reached_parts _ _ _ _ _ _ GE GE' HE HE' HD Er _ _ _ K Ha)).
  - intros E1 E1' D1 K Ha; exact (proj2 (reached_parts _ _ _ _ _ _ GE GE' HE HE' HD Er _ _ _ K Ha)).
Qed.

End Gen.

(** * The Kan predicate *)

Theorem ckan_at_glue_el : ckan_at l (TGlue a (TEl u) f (TEl w)) (TGlue a' T' f' B') rho rho' delta.
Proof.
  intros r r1 r' r1' c c' t t' b b' Er Er' Ec HA.
  destruct (HA dshift (dvar 0)) as (R0 & D0).
  destruct gen_off as (Eo & Eo').
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eo Eo' D0) as (Hdec & HB & HE).
  revert r r1 r' r1' c c' t t' b b' Er Er' Ec HA.
  pose proof (fun s sigma => env_later rho (cenv_shift s rho) s sigma G (ceenv_refl _)) as HE2.
  pose proof (fun s sigma sigma' => env_later _ _ _ sigma' G (HE2 s sigma)) as HE3.
  pose proof (fun s sigma => stage_later _ _ _ sigma (seq_refl (dcomp s delta))) as HD2.
  pose proof (fun s sigma sigma' => stage_later _ _ _ sigma' (HD2 s sigma)) as HD3.
  assert (GS : forall s1 F, cereg F -> cereg (cenv_shift s1 F)) by (intros; apply cereg_shift; assumption).
  apply (ckan_at_glue_glue l a (TEl u) f (TEl w) a' T' f' B' rho rho' delta G G').
  - intros sigma x; destruct (gen_point rho sigma x G) as (Q & S); destruct (gen_point rho' sigma x G') as (Q' & S').
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)) (cereg_shift _ _ (cereg_shift _ _ G'))
      (cereg_shift _ _ G) (cereg_shift _ _ G') Q S Q' S' (HB (dscons x sigma))).
  - intros sigma x; destruct (gen_point rho sigma x G) as (_ & S); rewrite <- !(decide_seq _ _ _ S); exact (Hdec _).
  - intros sigma x Hx; destruct (gen_point rho sigma x G) as (Q & S); destruct (gen_point rho' sigma x G') as (Q' & S').
    rewrite <- (decide_seq _ _ _ S) in Hx; destruct (HE _ Hx) as (RE & X & Hf).
    assert (Gt : cereg (cenv_shift (dscons x sigma) Eg)) by (apply cereg_shift, cereg_shift, G).
    assert (Gt' : cereg (cenv_shift (dscons x sigma) Eg')) by (apply cereg_shift, cereg_shift, G').
    pose proof (cper_eenv _ _ _ _ _ _ _ Gt (cereg_shift _ _ G) Q S (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gt Gt' X) Hf))
      as P.
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G)) (comp_eq_eval _ _ _ _ _ Q S) _).
    exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G'))
      (comp_eq_eval _ _ _ _ _ Q' S') P).
  - intros s Ha sigma y; apply (ckan_el_at u (fun D => decide [] (csubst D a) = true)); [exact UT | auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma s)), x; split; [exact (HE3 _ _ _) | split].
    + exact (seq_trans _ _ _ (seq_point_dup _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq x _ _ (seq_trans _ _ _
        (stage_later _ _ _ (dcomp sigma' sigma) (seq_refl (dcomp s delta)))
        (dcomp_seq _ _ _ _ (dcomp_assoc _ _ _) (seq_refl _))))).
      exact (sat_call_at _ _ _ _ Ha).
  - intros s Ha; rewrite <- (SyntaxLaws.ty_dsubst_id (TEl u)).
    apply (ckan_el_at u (fun D => decide [] (csubst D a) = true)); [exact UT | auto | auto |].
    intros sigma x; exists (dcomp sigma s), x; split; [exact (HE2 _ _) | split].
    + exact (seq_trans _ _ _ (dcomp_id_r _) (dscons_seq _ _ _ (HD2 _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq x _ _ (HD2 _ _))); exact (sat_call_at _ _ _ _ Ha).
  - intros r r1 r' r1' c c' t t' b b' H.
    exact (ic_at R0 D0 _ _ _ dvar _ _ _ _ _ _ _ _ _ _ G G' (ceenv_sym _ _ (ceenv_shift_dvar _ G))
      (ceenv_sym _ _ (ceenv_shift_dvar _ G')) (seq_sym _ _ (dcomp_id_l delta)) H).
  - intros s _ r r1 r' r1' c c' t t' b b' H.
    exact (ic_at R0 D0 _ _ _ s _ _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (ceenv_refl _) (ceenv_refl _) (seq_refl _) H).
Qed.

End GlueEl.
