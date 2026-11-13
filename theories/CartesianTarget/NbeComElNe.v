(** Composition at a decoding in C5's completeness model where the code
    line reads a neutral code: off the cofibration and along a direction
    not trivial, the readbacks of the composition's base and of its tube
    at the faces of its cofibration are defined, by the premises of the
    Kan predicate ([crb_com_el_base], [crb_com_el_tube]), so that the
    composition reads, up to the fuel, the reflection of the neutral
    composition of those readbacks at the decoding at the target
    ([rcof_com_el_reflect]), through [vcom_el] at the neutral
    (NbeComEl.v's [rcof_com_el_ne]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeComElNe.v
    (CartesianUniverses), whose header gives the sources. Departure: the
    tube of the stuck composition is read at the consistent clauses of
    its cofibration (NbeComStage.v's [stuck_clauses]), at [face_mgu C]
    and at the stage NbeStageCases.v's [face_stage] gives, where C4
    reads it on the faces of C1a's cofibration, and the neutral
    composition takes the cofibration's canonical form, as C5's
    [vcom_el] does.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeComEl.
From Loquat.CartesianTarget Require Import NbeKanIcomPrem NbeCperStat NbeStageCases.
Import ListNotations.

(** * The neutral composition at one fuel *)

(** At a neutral code, [vcom_el] reflects at the decoding at the target
    the neutral composition of the readbacks of its tube at the faces
    and of its base, when both are defined. *)
Lemma vcom_el_ne n e c rho d r r' a T w :
  vcom_el (S n) (RNf e) c rho d r r' a T w =
  match rsys (stuck_clauses a) (fun C => readback n (TEl c) (venv (face_mgu C) (venv dshift rho))
                                   (dcomp (face_mgu C) (dup d)) (vshift (face_mgu C) T)),
        readback n (TEl c) rho (dscons r d) w with
  | Some Ts, Some b => reflect n (TEl c) rho (dscons r' d) (com (TEl (unlift e)) r r' (ccanon a) Ts b)
  | _, _ => RBot
  end.
Proof. reflexivity. Qed.

(** * Readbacks from relations *)

(** A computation related to another reads back at its own closure. *)
Lemma cper_crb_l A rho delta c c' : cereg rho -> cper A rho delta c c' -> exists x, crb A rho delta c x.
Proof.
  intros G (l & R & T & H).
  destruct (cper_crb l A rho delta A rho delta c c' G G (ex_intro _ R T) (ex_intro _ l (ex_intro _ R (Logic.conj T H))))
    as (x & H1 & _).
  exists x; exact H1.
Qed.

(** * At a stage where the code line reads a neutral code *)

Section ElNe.

Variables (c : tm) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta sigma : stage).

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let F := stuck_clauses (csubst d a).

Hypothesis (G : cereg rho).

(** Where the base and the tube on each face read back, [vcom_el] at a
    neutral reads, up to the fuel, the reflection at the decoding at the
    target of the neutral composition of those readbacks. *)
Lemma rcof_vcom_el_ne e xb (f : list eqn -> tm) :
  crb (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb ->
  (forall C, In C F -> clause_ok C = true -> crb (TEl c) (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d))
                          (comp_shift (face_mgu C) (ceval t E (dup d))) (f C)) ->
  exists Ts, rsys F (fun C => Some (f C)) = Some Ts /\
    rcof (fun m => vcom_el m (RNf e) c (venv sigma (cat rho m)) d (dsubst d r) (dsubst d r')
      (csubst d a) (ceval t E (dup d) m) (comp_shift sigma (ceval b rho delta) m))
      (fun m => reflect m (TEl c) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com (TEl (unlift e)) (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
Proof.
  intros (mb & Hb) Ht.
  destruct (rsys_defined F (fun C => Some (f C))) as (Ts & HTs); [intros; discriminate |].
  exists Ts; split; [exact HTs |].
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (Gt : creg (ceval t E (dup d))) by exact (creg_eval t E (dup d) GE).
  assert (Gb : creg (comp_shift sigma (ceval b rho delta))) by exact (creg_shift sigma _ (creg_eval b rho delta G)).
  destruct (ev_forall F (fun C m => clause_ok C = true -> readback m (TEl c) (cat (cenv_shift (face_mgu C) E) m)
    (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) (ceval t E (dup d)) m) = Some (f C)))
    as (mt & Hmt).
  { intros C He'; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (Ht C He' Ok) as (m1 & H1); exists m1; intros m' Hm' _.
    pose proof (cereg_shift (face_mgu C) _ GE) as GE'.
    pose proof (creg_shift (face_mgu C) _ Gt) as Gt'.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (GE' k)) (proj1 Gt') Hm' H1). }
  set (M := Nat.max mb mt).
  (* From [M] on, [vcom_el] reflects the neutral composition. *)
  assert (HK : forall n, M <= n ->
    vcom_el (S n) (RNf e) c (venv sigma (cat rho (S n))) d (dsubst d r) (dsubst d r')
      (csubst d a) (ceval t E (dup d) (S n)) (comp_shift sigma (ceval b rho delta) (S n)) =
    reflect n (TEl c) (venv sigma (cat rho (S n))) (dscons (dsubst d r') d)
      (com (TEl (unlift e)) (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
  { intros n Hn; rewrite vcom_el_ne; fold F.
    rewrite (rsys_ext_ok F _ (fun C => Some (f C))), HTs.
    2:{ intros C He' Ok; refine (readback_le n n _ _ _ _ _ _ _ _ (le_n n) _ (seq_refl _) _
          (Hmt n ltac:(unfold M in Hn; lia) C He' Ok)).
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
Lemma crb_com_el_tube C : In C F -> clause_ok C = true -> exists x,
  crb (TEl c) (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d))
    (comp_shift (face_mgu C) (ceval t E (dup d))) x.
Proof.
  intros He Ok; set (k := face_mgu C).
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (Hs : seq (dcomp k (dcomp dshift sigma)) (face_stage C sigma)).
  { intros i; unfold k, face_stage, dcomp; rewrite !dsubst_comp; reflexivity. }
  assert (He' : ceenv (cenv_shift (face_stage C sigma) rho) (cenv_shift k E)).
  { apply ceenv_sym; refine (ceenv_trans _ _ _ (ceenv_shift k _ _ (ceenv_shift_comp _ _ _ G)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _).
    exact (ceenv_shift_seq _ _ _ G Hs). }
  assert (Hd : seq (dscons (face_mgu C 0) (dcomp (face_stage C sigma) delta)) (dcomp k (dup d))).
  { intros [| i]; [reflexivity |]; unfold k, face_stage, d, dcomp, dup; cbn [dscons].
    rewrite !dsubst_comp; reflexivity. }
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 P))))) (face_stage C sigma) (face_mgu C 0)
    (face_stage_sat _ _ _ _ He Ok)) as H.
  assert (Hc : comp_eq (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) (comp_shift k (ceval t E (dup d)))).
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
  exists xb (f : list eqn -> tm) Ts,
    crb (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb /\
    (forall C, In C F -> clause_ok C = true -> crb (TEl c) (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d))
                            (comp_shift (face_mgu C) (ceval t E (dup d))) (f C)) /\
    rsys F (fun C => Some (f C)) = Some Ts /\
    rcof (fun m => ceval (com (TEl c) r r' a t b) rho delta m sigma)
      (fun m => reflect m (TEl c) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com (TEl (unlift e)) (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
Proof.
  intros Hr Ha He.
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  destruct crb_com_el_base as (xb & Hb).
  (* the readbacks of the tube at the faces, at one fuel *)
  set (R := fun C m => readback m (TEl c) (cat (cenv_shift (face_mgu C) E) m)
    (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) (ceval t E (dup d)) m)).
  destruct (ev_forall F (fun C m => clause_ok C = true -> exists x, R C m = Some x)) as (M & HM).
  { intros C He'; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (crb_com_el_tube C He' Ok) as (x & m1 & H1); exists m1; intros m' Hm' _; exists x.
    pose proof (creg_shift (face_mgu C) _ (creg_eval t E (dup d) GE)) as Gt.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (cereg_shift (face_mgu C) _ GE k)) (proj1 Gt) Hm' H1). }
  set (f := fun C => match R C M with Some x => x | None => abort end).
  assert (Hf : forall C, In C F -> clause_ok C = true -> crb (TEl c) (cenv_shift (face_mgu C) E)
    (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) (ceval t E (dup d))) (f C)).
  { intros C He' Ok; destruct (HM M (le_n _) C He' Ok) as (x & Hx); exists M; unfold f; rewrite Hx; exact Hx. }
  destruct (rcof_vcom_el_ne e xb f Hb Hf) as (Ts & HTs & HN).
  exists xb, f, Ts; split; [exact Hb |]; split; [exact Hf |]; split; [exact HTs |].
  exact (rcof_trans _ _ _ (rcof_com_el_ne c r r' a t b rho delta sigma G e Hr Ha He) HN).
Qed.

End ElNe.
