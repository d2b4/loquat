(** The Kan predicate of C4's completeness model at two Glue types off
    their cofibrations at the line's generic point, against a right side
    related to them at the line's later stages only, given the predicate
    at their parts [T] and [B] against every right side at the points
    reached ([ckan_reach], [cglue_parts]; C4's Norm, parts (n3d8h2c3b) and
    (n4e8b), docs/plans/c4-norm.md). NbeKanGlueClauses.v reads the
    derivation at the generic point: its clauses give NbeKanGlue.v's
    [ckan_at_glue_glue] the lines of [B] equal, the cofibrations deciding
    alike and the equivalences related where they hold. The incoherent
    composition's premises come from NbeKanIcomKan.v's [ic_kan_widened].

    Source: Written here, following NbeKanLineGlueOff.v's
    [ckan_at_glue_glue_valid] and NbeKanLineGlueAll.v's [ic_kan_line],
    which read the same premises off the semantic judgments; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanGlue NbeKanIcomKan NbeKanGlueClauses.
From Loquat.CartesianUniverses Require Import NbeKanLineEl NbeSemDsubst.
Import ListNotations.

(** * Parts against every right side *)

(** A type is Kan against every right side, at each substitution of
    dimensions and pair reached whose every point is a later point of the
    line where [P] holds. *)
Definition ckan_reach (l : nat) (P : stage -> Prop) (X : ty) (rho : cenv) (delta : stage) : Prop :=
  forall zeta E0 D0 A1 E1, cereg E0 -> cereg E1 ->
  (forall sigma x, exists sigma0 x0, ceenv (cenv_shift sigma E0) (cenv_shift sigma0 rho) /\
     seq (dcomp (dscons x (dcomp sigma D0)) zeta) (dscons x0 (dcomp sigma0 delta)) /\
     P (dscons x0 (dcomp sigma0 delta))) ->
  ckan_at l (ty_dsubst zeta X) A1 E0 E1 D0.

(** What a Glue type's Kan predicate asks of its parts: [T] where the
    cofibration holds, and [B] everywhere. *)
Definition cglue_parts (l : nat) (a : cof) (T B : ty) (rho : cenv) (delta : stage) : Prop :=
  ckan_reach l (fun D => decide [] (csubst D a) = true) T rho delta /\
  ckan_reach l (fun _ => True) B rho delta.

Section GlueParts.

Variables (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KT : ckan_reach l (fun D => decide [] (csubst D a) = true) T rho delta)
  (KB : ckan_reach l (fun _ => True) B rho delta)
  (Ea : decide [] (csubst (dup delta) a) = false) (Ea' : decide [] (csubst (dup delta) a') = false).

Let Eg := cenv_shift dshift rho.
Let Eg' := cenv_shift dshift rho'.
Let gen := dscons (dvar 0) (dcomp dshift delta).

Section Gen.

Variable R0 : crel.
Hypothesis D0 : teq l (TGlue a T f B) Eg gen (TGlue a' T' f' B') Eg' gen R0.

(** The incoherent composition's premises at a later stage, by
    NbeKanIcomKan.v's [ic_kan_widened]. *)
Lemma ic_at E E' D s r r1 r' r1' c c' t t' b b' : cereg E -> cereg E' -> ceenv E (cenv_shift s rho) ->
  ceenv E' (cenv_shift s rho') -> seq D (dcomp s delta) ->
  ic_hyps l a T f B a' T' f' B' E E' D r r1 r' r1' c c' t t' b b' ->
  ic_kan l a T f B a' T' f' B' E E' D r r1 r' r1' (cor c (call a)) (cor c' (call a'))
    (tsplit (cshift c) t (cshift (call a)) (fill T r c t b))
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
  - intros s1 Ha sigma y; apply KT; [auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma (dcomp s1 s))), x; split; [exact (HE3 _ _ _) | split].
    + exact (seq_trans _ _ _ (seq_dcomp_dup_dshift _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq x _ _ (seq_trans _ _ _ (stage_later _ _ _ (dcomp sigma' sigma) (HD1 s1))
        (dcomp_seq _ _ _ _ (dcomp_assoc _ _ _) (seq_refl _))))).
      exact (sat_call_at _ _ _ _ Ha).
  - intros s1; rewrite <- (SyntaxLaws.ty_dsubst_id B).
    apply KB; [auto | auto |].
    intros sigma x; exists (dcomp sigma (dcomp s1 s)), x; split; [exact (HE2 _ _) | split; [| exact I]].
    exact (seq_trans _ _ _ (dcomp_id_r _) (dscons_seq _ _ _ (HD2 _ _))).
  - intros s1; unfold ty_dshift, ty_dsubst1; rewrite (SyntaxLaws.ty_dsubst_comp B).
    apply KB; [auto | auto |].
    intros sigma x; exists (dcomp sigma (dcomp s1 s)), (dsubst (dcomp sigma (dcomp s1 D)) r'); split; [exact (HE2 _ _) | split; [| exact I]].
    exact (seq_trans _ _ _ (seq_point_sh1 _ _ _ _) (dscons_seq _ _ _ (HD2 _ _))).
  - intros s1 sigma y; unfold ty_dshift, ty_dsubst1; rewrite !(SyntaxLaws.ty_dsubst_comp B).
    apply KB; [auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma (dcomp s1 s))), (dsubst (dcomp sigma' (dcomp sigma (dcomp s1 D))) r').
    split; [exact (HE3 _ _ _) | split; [| exact I]].
    exact (seq_trans _ _ _ (seq_point_sh2 _ _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
  - intros s1 Ha; unfold ty_dshift, ty_dsubst1; rewrite (SyntaxLaws.ty_dsubst_comp T).
    apply KT; [auto | auto |].
    intros sigma x; exists (dcomp sigma (dcomp s1 s)), (dsubst (dcomp sigma (dcomp s1 D)) r'); split; [exact (HE2 _ _) | split].
    + exact (seq_trans _ _ _ (seq_point_sh1 _ _ _ _) (dscons_seq _ _ _ (HD2 _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq _ _ _ (HD2 _ _))).
      apply (proj2 (decide_csubst _ _)), (proj1 (Semantics.sat_csubst1 _ _ _)), Semantics.sat_mono, Ha.
  - intros s1 Ha sigma y; unfold ty_dshift, ty_dsubst1; rewrite !(SyntaxLaws.ty_dsubst_comp T).
    apply KT; [auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma (dcomp s1 s))), (dsubst (dcomp sigma' (dcomp sigma (dcomp s1 D))) r').
    split; [exact (HE3 _ _ _) | split].
    + exact (seq_trans _ _ _ (seq_point_sh2 _ _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq _ _ _ (HD3 _ _ _))).
      apply (proj2 (decide_csubst _ _)), (proj1 (Semantics.sat_csubst1 _ _ _)), Semantics.sat_mono, Semantics.sat_mono, Ha.
  - intros E1 E1' D1 K Ha; exact (proj1 (reached_parts l a T f B a' T' f' B' rho rho' delta G G' Ea Ea' R0 D0 _ _ _ _ _ _ GE GE' HE HE' HD Er _ _ _ K Ha)).
  - intros E1 E1' D1 K Ha; exact (proj2 (reached_parts l a T f B a' T' f' B' rho rho' delta G G' Ea Ea' R0 D0 _ _ _ _ _ _ GE GE' HE HE' HD Er _ _ _ K Ha)).
Qed.

End Gen.

(** * The Kan predicate *)

Theorem ckan_at_glue_parts : ckan_at l (TGlue a T f B) (TGlue a' T' f' B') rho rho' delta.
Proof.
  intros r r1 r' r1' c c' t t' b b' Er Er' Ec HA.
  destruct (HA dshift (dvar 0)) as (R0 & D0).
  destruct (gen_off a a' delta Ea Ea') as (Eo & Eo').
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eo Eo' D0) as (Hdec & HB & HE).
  revert r r1 r' r1' c c' t t' b b' Er Er' Ec HA.
  pose proof (fun s sigma => env_later rho (cenv_shift s rho) s sigma G (ceenv_refl _)) as HE2.
  pose proof (fun s sigma sigma' => env_later _ _ _ sigma' G (HE2 s sigma)) as HE3.
  pose proof (fun s sigma => stage_later _ _ _ sigma (seq_refl (dcomp s delta))) as HD2.
  pose proof (fun s sigma sigma' => stage_later _ _ _ sigma' (HD2 s sigma)) as HD3.
  assert (GS : forall s1 F, cereg F -> cereg (cenv_shift s1 F)) by (intros; apply cereg_shift; assumption).
  apply (ckan_at_glue_glue l a T f B a' T' f' B' rho rho' delta G G').
  - intros sigma x; destruct (gen_point delta rho sigma x G) as (Q & S); destruct (gen_point delta rho' sigma x G') as (Q' & S').
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)) (cereg_shift _ _ (cereg_shift _ _ G'))
      (cereg_shift _ _ G) (cereg_shift _ _ G') Q S Q' S' (HB (dscons x sigma))).
  - intros sigma x; destruct (gen_point delta rho sigma x G) as (_ & S); rewrite <- !(decide_seq _ _ _ S); exact (Hdec _).
  - intros sigma x Hx; destruct (gen_point delta rho sigma x G) as (Q & S); destruct (gen_point delta rho' sigma x G') as (Q' & S').
    rewrite <- (decide_seq _ _ _ S) in Hx; destruct (HE _ Hx) as (RE & X & Hf).
    assert (Gt : cereg (cenv_shift (dscons x sigma) Eg)) by (apply cereg_shift, cereg_shift, G).
    assert (Gt' : cereg (cenv_shift (dscons x sigma) Eg')) by (apply cereg_shift, cereg_shift, G').
    pose proof (cper_eenv _ _ _ _ _ _ _ Gt (cereg_shift _ _ G) Q S (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gt Gt' X) Hf))
      as P.
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G)) (comp_eq_eval _ _ _ _ _ Q S) _).
    exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G'))
      (comp_eq_eval _ _ _ _ _ Q' S') P).
  - intros s Ha sigma y; apply KT; [auto | auto |].
    intros sigma' x; exists (dcomp sigma' (dcomp sigma s)), x; split; [exact (HE3 _ _ _) | split].
    + exact (seq_trans _ _ _ (seq_dcomp_dup_dshift _ _ _ _) (dscons_seq _ _ _ (HD3 _ _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq x _ _ (seq_trans _ _ _
        (stage_later _ _ _ (dcomp sigma' sigma) (seq_refl (dcomp s delta)))
        (dcomp_seq _ _ _ _ (dcomp_assoc _ _ _) (seq_refl _))))).
      exact (sat_call_at _ _ _ _ Ha).
  - intros s Ha; rewrite <- (SyntaxLaws.ty_dsubst_id T).
    apply KT; [auto | auto |].
    intros sigma x; exists (dcomp sigma s), x; split; [exact (HE2 _ _) | split].
    + exact (seq_trans _ _ _ (dcomp_id_r _) (dscons_seq _ _ _ (HD2 _ _))).
    + rewrite <- (decide_seq a _ _ (dscons_seq x _ _ (HD2 _ _))); exact (sat_call_at _ _ _ _ Ha).
  - intros r r1 r' r1' c c' t t' b b' H.
    exact (ic_at R0 D0 _ _ _ dvar _ _ _ _ _ _ _ _ _ _ G G' (ceenv_sym _ _ (ceenv_shift_dvar _ G))
      (ceenv_sym _ _ (ceenv_shift_dvar _ G')) (seq_sym _ _ (dcomp_id_l delta)) H).
  - intros s _ r r1 r' r1' c c' t t' b b' H.
    exact (ic_at R0 D0 _ _ _ s _ _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (ceenv_refl _) (ceenv_refl _) (seq_refl _) H).
Qed.

End GlueParts.
