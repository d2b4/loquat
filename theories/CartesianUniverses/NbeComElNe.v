(** Composition at a decoding in C4's completeness model where the code
    line reads a neutral code (C4's Norm, part (n3d8g6d2),
    docs/plans/c4-norm.md): off the cofibration and along a direction
    not trivial, the readbacks of the composition's base and of its tube
    at the faces of its cofibration are defined, by the premises of the
    Kan predicate ([crb_com_el_base], [crb_com_el_tube]), so that the
    composition reads, up to the fuel, the reflection of the neutral
    composition of those readbacks at the decoding at the target
    ([rcof_com_el_reflect]), through [vcom_el] at the neutral
    (NbeComEl.v's [rcof_com_el_ne]); part (n3d8g6d3) restated it after
    [vcom_el]'s reflection.

    Source: Written here, after C4's NbeComBool.v, whose stuck
    composition at [bool] reads a normal form once its base and its tube
    on the faces do, with the tube on a face read at the face's stage
    (StageCases.v's [face_stage]); C3 has no universes. The readbacks
    come from the relations by C4's [cper_crb] (NbeCperStat.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeComEl, CartesianUniverses.NbeComStage,
    CartesianUniverses.Fuel, CartesianUniverses.FuelOrder,
    CartesianUniverses.NbeKanIcomPrem, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeElPrem,
    CartesianInterval.Decision, CartesianInterval.Faces,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision Faces StageCases.
From Loquat.CartesianUniverses Require Export NbeComEl.
From Loquat.CartesianUniverses Require Import NbeComStage Fuel FuelOrder NbeKanIcomPrem
  NbeCperStat NbeKanFill NbeSubstWk NbeShiftLaws NbeElPrem.
Import ListNotations.

(** * The neutral composition at one fuel *)

(** At a neutral code, [vcom_el] reflects at the decoding at the target
    the neutral composition of the readbacks of its tube at the faces
    and of its base, when both are defined. *)
Lemma vcom_el_ne n e c rho d r r' a T w :
  vcom_el (S n) (RNf e) c rho d r r' a T w =
  match rsys (faces a) (fun e' => readback n (TEl c) (venv (dup (face_mgu e')) (venv dshift rho))
                                   (dcomp (dup (face_mgu e')) (dup d)) (vshift (dup (face_mgu e')) T)),
        readback n (TEl c) rho (dscons r d) w with
  | Some Ts, Some b => reflect n (TEl c) rho (dscons r' d) (com (TEl (unlift e)) r r' (disj (faces a)) Ts b)
  | _, _ => RBot
  end.
Proof. reflexivity. Qed.

(** * Readbacks from relations *)

(** A computation related to another reads back at its own closure. *)
Lemma cper_crb_l A rho delta c c' : cereg rho -> cper A rho delta c c' -> exists x, crb A rho delta c x.
Proof.
  intros G (l & R & T & H).
  destruct (cper_crb l A rho delta A rho delta c c' G G (ex_intro _ R T) (ex_intro _ l (ex_intro _ R (conj T H))))
    as (x & H1 & _).
  exists x; exact H1.
Qed.

(** * At a stage where the code line reads a neutral code *)

Section ElNe.

Variables (c : tm) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta sigma : stage).

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let F := faces (csubst d a).

Hypothesis (G : cereg rho).

(** Where the base and the tube on each face read back, [vcom_el] at a
    neutral reads, up to the fuel, the reflection at the decoding at the
    target of the neutral composition of those readbacks. *)
Lemma rcof_vcom_el_ne e xb (f : eqn -> tm) :
  crb (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb ->
  (forall e', In e' F -> crb (TEl c) (cenv_shift (dup (face_mgu e')) E) (dcomp (dup (face_mgu e')) (dup d))
                          (comp_shift (dup (face_mgu e')) (ceval t E (dup d))) (f e')) ->
  exists Ts, rsys F (fun e' => Some (f e')) = Some Ts /\
    rcof (fun m => vcom_el m (RNf e) c (venv sigma (cat rho m)) d (dsubst d r) (dsubst d r')
      (csubst d a) (ceval t E (dup d) m) (comp_shift sigma (ceval b rho delta) m))
      (fun m => reflect m (TEl c) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com (TEl (unlift e)) (dsubst d r) (dsubst d r') (disj F) Ts xb)).
Proof.
  intros (mb & Hb) Ht.
  destruct (rsys_defined F (fun e' => Some (f e'))) as (Ts & HTs); [intros; discriminate |].
  exists Ts; split; [exact HTs |].
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (Gt : creg (ceval t E (dup d))) by exact (creg_eval t E (dup d) GE).
  assert (Gb : creg (comp_shift sigma (ceval b rho delta))) by exact (creg_shift sigma _ (creg_eval b rho delta G)).
  destruct (ev_forall F (fun e' m => readback m (TEl c) (cat (cenv_shift (dup (face_mgu e')) E) m)
    (dcomp (dup (face_mgu e')) (dup d)) (comp_shift (dup (face_mgu e')) (ceval t E (dup d)) m) = Some (f e')))
    as (mt & Hmt).
  { intros e' He'; destruct (Ht e' He') as (m1 & H1); exists m1; intros m' Hm'.
    pose proof (cereg_shift (dup (face_mgu e')) _ GE) as GE'.
    pose proof (creg_shift (dup (face_mgu e')) _ Gt) as Gt'.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (GE' k)) (proj1 Gt') Hm' H1). }
  set (M := Nat.max mb mt).
  (* From [M] on, [vcom_el] reflects the neutral composition. *)
  assert (HK : forall n, M <= n ->
    vcom_el (S n) (RNf e) c (venv sigma (cat rho (S n))) d (dsubst d r) (dsubst d r')
      (csubst d a) (ceval t E (dup d) (S n)) (comp_shift sigma (ceval b rho delta) (S n)) =
    reflect n (TEl c) (venv sigma (cat rho (S n))) (dscons (dsubst d r') d)
      (com (TEl (unlift e)) (dsubst d r) (dsubst d r') (disj F) Ts xb)).
  { intros n Hn; rewrite vcom_el_ne; fold F.
    rewrite (rsys_ext F _ (fun e' => Some (f e'))), HTs.
    2:{ intros e' He'; refine (readback_le n n _ _ _ _ _ _ _ _ (le_n n) _ (seq_refl _) _
          (Hmt n ltac:(unfold M in Hn; lia) e' He')).
        - intros k; apply vle_shift, vle_shift, vle_shift, (proj1 (G k)); lia.
        - apply vle_shift, (proj1 Gt); lia. }
    assert (Hb' : readback n (TEl c) (cat (cenv_shift sigma rho) n) (dscons (dsubst d r) d)
                    (comp_shift sigma (ceval b rho delta) n) = Some xb).
    { exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (cereg_shift sigma _ G k)) (proj1 Gb)
        (Nat.max_lub_l _ _ _ Hn) Hb). }
    assert (Le : env_le (cat (cenv_shift sigma rho) n) (venv sigma (cat rho (S n))))
      by (intros k; apply vle_shift, (proj1 (G k)); lia).
    rewrite (readback_le n n _ _ _ _ _ _ _ _ (le_n n) Le (seq_refl _) (proj1 Gb n (S n) ltac:(lia)) Hb').
    reflexivity. }
  assert (Le : forall m m', m <= m' -> env_le (venv sigma (cat rho m)) (venv sigma (cat rho m')))
    by (intros m m' Hm k; apply vle_shift, (proj1 (G k)); exact Hm).
  split.
  - intros m; exists (S (m + M)).
    assert (Hm : m <= S (m + M)) by lia.
    refine (rle_trans _ _ _ (vcom_el_le m (S (m + M)) _ _ c _ _ _ _ _ _ _ _ _ _ _ Hm
      (rle_refl _) (Le _ _ Hm) (seq_refl _) (proj1 Gt _ _ Hm) (proj1 Gb _ _ Hm)) _).
    rewrite (HK (m + M) ltac:(lia)).
    exact (reflect_le (m + M) (S (m + M)) _ _ _ _ _ _ ltac:(lia) (env_le_refl _) (seq_refl _)).
  - intros m; exists (S (m + M)); rewrite (HK (m + M) ltac:(lia)).
    exact (reflect_le m (m + M) _ _ _ _ _ _ ltac:(lia) (Le m (S (m + M)) ltac:(lia)) (seq_refl _)).
Qed.

Variables (l : nat) (A' : ty) (rho' : cenv) (r1 r1' : dim) (a' : cof) (t' b' : tm).
Hypotheses (G' : cereg rho') (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

(** The premises give the base's readback at the source. *)
Lemma crb_com_el_base : exists xb,
  crb (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb.
Proof.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  eapply (cper_crb_l _ _ _ _ _ (cereg_shift _ _ G)).
  apply (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
  exact (proj1 (proj2 (proj2 (proj2 (proj2 PS))))).
Qed.

(** The premises give the tube's readback on each face of the
    cofibration, read at the face's stage. *)
Lemma crb_com_el_tube e' : In e' F -> exists x,
  crb (TEl c) (cenv_shift (dup (face_mgu e')) E) (dcomp (dup (face_mgu e')) (dup d))
    (comp_shift (dup (face_mgu e')) (ceval t E (dup d))) x.
Proof.
  intros He; set (k := dup (face_mgu e')).
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (Hs : seq (dcomp k (dcomp dshift sigma)) (face_stage e' sigma)).
  { intros i; unfold k, face_stage, dcomp; rewrite !dsubst_comp; reflexivity. }
  assert (He' : ceenv (cenv_shift (face_stage e' sigma) rho) (cenv_shift k E)).
  { apply ceenv_sym; refine (ceenv_trans _ _ _ (ceenv_shift k _ _ (ceenv_shift_comp _ _ _ G)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _).
    exact (ceenv_shift_seq _ _ _ G Hs). }
  assert (Hd : seq (dscons (dvar 0) (dcomp (face_stage e' sigma) delta)) (dcomp k (dup d))).
  { intros [| i]; [reflexivity |]; unfold k, face_stage, d, dcomp, dup; cbn [dscons].
    rewrite !dsubst_comp; reflexivity. }
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 P))))) (face_stage e' sigma) (dvar 0)
    (face_stage_sat _ _ _ _ He)) as H.
  assert (Hc : comp_eq (ctube t rho delta (face_stage e' sigma) (dvar 0)) (comp_shift k (ceval t E (dup d)))).
  { apply comp_eq_sym; refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ He') (seq_sym _ _ Hd)). }
  eapply (cper_crb_l _ _ _ _ _ (cereg_shift _ _ GE)).
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ GE) He' Hd Hc (comp_eq_refl _)
    (creg_shift _ _ (creg_eval _ _ _ GE)) _ H).
  unfold ctube; apply creg_eval, cereg_shift, G'.
Qed.

(** Off the cofibration, along a direction not trivial, where the code
    line reads a neutral code, the composition reads, up to the fuel,
    the reflection at the decoding at the target of the neutral
    composition of the readbacks of its tube on the faces and of its
    base. *)
Theorem rcof_com_el_reflect e : dim_eqb (dsubst d r) (dsubst d r') = false -> decide [] (csubst d a) = false ->
  ccne (ceval c E (dup d)) dvar e ->
  exists xb (f : eqn -> tm) Ts,
    crb (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb /\
    (forall e', In e' F -> crb (TEl c) (cenv_shift (dup (face_mgu e')) E) (dcomp (dup (face_mgu e')) (dup d))
                            (comp_shift (dup (face_mgu e')) (ceval t E (dup d))) (f e')) /\
    rsys F (fun e' => Some (f e')) = Some Ts /\
    rcof (fun m => ceval (com (TEl c) r r' a t b) rho delta m sigma)
      (fun m => reflect m (TEl c) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com (TEl (unlift e)) (dsubst d r) (dsubst d r') (disj F) Ts xb)).
Proof.
  intros Hr Ha He.
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  destruct crb_com_el_base as (xb & Hb).
  (* the readbacks of the tube at the faces, at one fuel *)
  set (R := fun e' m => readback m (TEl c) (cat (cenv_shift (dup (face_mgu e')) E) m)
    (dcomp (dup (face_mgu e')) (dup d)) (comp_shift (dup (face_mgu e')) (ceval t E (dup d)) m)).
  destruct (ev_forall F (fun e' m => exists x, R e' m = Some x)) as (M & HM).
  { intros e' He'; destruct (crb_com_el_tube e' He') as (x & m1 & H1); exists m1; intros m' Hm'; exists x.
    pose proof (creg_shift (dup (face_mgu e')) _ (creg_eval t E (dup d) GE)) as Gt.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (cereg_shift (dup (face_mgu e')) _ GE k)) (proj1 Gt) Hm' H1). }
  set (f := fun e' => match R e' M with Some x => x | None => abort end).
  assert (Hf : forall e', In e' F -> crb (TEl c) (cenv_shift (dup (face_mgu e')) E)
    (dcomp (dup (face_mgu e')) (dup d)) (comp_shift (dup (face_mgu e')) (ceval t E (dup d))) (f e')).
  { intros e' He'; destruct (HM M (le_n _) e' He') as (x & Hx); exists M; unfold f; rewrite Hx; exact Hx. }
  destruct (rcof_vcom_el_ne e xb f Hb Hf) as (Ts & HTs & HN).
  exists xb, f, Ts; split; [exact Hb |]; split; [exact Hf |]; split; [exact HTs |].
  exact (rcof_trans _ _ _ (rcof_com_el_ne c r r' a t b rho delta sigma G e Hr Ha He) HN).
Qed.

End ElNe.
