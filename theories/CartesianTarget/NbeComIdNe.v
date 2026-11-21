(** The stuck composition at an identity type in C5's completeness
    model. Off the cofibration and along a direction not trivial, where
    the base at the stage and the tube at every consistent clause are
    not all pairs, a composition at [TId A a0 a1] reads, up to the
    fuel, the neutral composition of the readback of the identity type
    at the line, of the tube at the clauses and of the base
    ([rcof_com_id_reflect]); those readbacks are defined by the
    premises of the Kan predicate (NbeKanPremRb.v), and agree on both
    sides there. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComSumNe.v, its stuck
    composition at a sum; [vcom_id] reads the neutral at the identity
    type, with the underlying type and the endpoints read back at the
    line, which is the line's readback at the identity type.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeComId NbeKanPremRb.
From Loquat.CartesianTarget Require Import NbeModelInstance.
Import ListNotations.

(** A reading that reads back at an identity type reads something at
    the identity stage. *)
Lemma readback_id_def n A a0 a1 rho delta v x :
  readback n (TId A a0 a1) rho delta v = Some x -> v dvar <> RBot.
Proof.
  intros H E; destruct n as [| n]; [discriminate H |]; cbn [readback] in H.
  rewrite E in H; discriminate H.
Qed.

(** * At one stage *)

Section IdNe.

Variables (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta sigma : stage).

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let F := stuck_clauses (csubst d a).
Let W := comp_shift sigma (ceval b rho delta).
Let Tc := ceval t E (dup d).

Hypothesis (G : cereg rho).

(** Where the base and the tube at each consistent clause read back,
    the identity type reads back at the line, and the base and the tube
    there are not all pairs, [vcom_id] reads, up to the fuel, the
    neutral composition of those readbacks at the identity type. *)
Lemma rcof_vcom_id_ne xb (f : list eqn -> tm) T :
  crb (TId A a0 a1) (cenv_shift sigma rho) (dscons (dsubst d r) d) W xb ->
  (forall C, In C F -> clause_ok C = true ->
     crb (TId A a0 a1) (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d))
       (comp_shift (face_mgu C) Tc) (f C)) ->
  crbty (TId A a0 a1) E (dup d) T ->
  (forall cb, cidp W cb -> ~ (forall C, In C F -> clause_ok C = true ->
     exists m, is_ridpair (Tc m (dcomp dvar (face_mgu C))) = true)) ->
  exists Ts, rsys F (fun C => Some (f C)) = Some Ts /\
    rcof (fun m => vcom_id m A a0 a1 (cat (cenv_shift sigma rho) m) d (dsubst d r) (dsubst d r')
                     (csubst d a) (Tc m) (W m))
      (fun m => RNe (TId A a0 a1) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com T (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
Proof.
  intros (mb & Hb) Ht (mT & HT) Hp.
  destruct (rsys_defined F (fun C => Some (f C))) as (Ts & HTs); [intros; discriminate |].
  exists Ts; split; [exact HTs |].
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (Gt : creg Tc) by exact (creg_eval t E (dup d) GE).
  assert (Gb : creg W) by exact (creg_shift sigma _ (creg_eval b rho delta G)).
  assert (GS : cereg (cenv_shift sigma rho)) by exact (cereg_shift _ _ G).
  destruct (ev_forall F (fun C m => clause_ok C = true -> readback m (TId A a0 a1)
    (cat (cenv_shift (face_mgu C) E) m) (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc m)
    = Some (f C))) as (mt & Hmt).
  { intros C He'; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (Ht C He' Ok) as (m1 & H1); exists m1; intros m' Hm' _.
    pose proof (cereg_shift (face_mgu C) _ GE) as GE'.
    pose proof (creg_shift (face_mgu C) _ Gt) as Gt'.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (GE' k)) (proj1 Gt') Hm' H1). }
  set (M := Nat.max (Nat.max mb mt) mT).
  (* From [M] on, [vcom_id] reads the neutral composition. *)
  assert (HK : forall n, M <= n ->
    vcom_id (S n) A a0 a1 (cat (cenv_shift sigma rho) (S n)) d (dsubst d r) (dsubst d r') (csubst d a)
      (Tc (S n)) (W (S n)) =
    RNe (TId A a0 a1) (cat (cenv_shift sigma rho) (S n)) (dscons (dsubst d r') d)
      (com T (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
  { intros n Hn.
    assert (Hb' : readback n (TId A a0 a1) (cat (cenv_shift sigma rho) n) (dscons (dsubst d r) d) (W n) = Some xb)
      by exact (crb_up _ _ _ _ _ mb n (fun k => proj1 (GS k)) (proj1 Gb) ltac:(unfold M in Hn; lia) Hb).
    assert (Hb2 : readback n (TId A a0 a1) (cat (cenv_shift sigma rho) (S n)) (dscons (dsubst d r) d)
                    (W (S n)) = Some xb)
      by exact (readback_le n n _ _ _ _ _ _ _ _ (le_n n) (cat_le _ n (S n) GS ltac:(lia)) (seq_refl _)
                  (proj1 Gb n (S n) ltac:(lia)) Hb').
    assert (Le : forall m, m <= S n -> env_le (cat E m) (venv dshift (cat (cenv_shift sigma rho) (S n))))
      by (intros m Hm k; apply vle_shift, vle_shift, (proj1 (G k)); exact Hm).
    pose proof (readback_ty_le mT (S n) _ _ _ (dup d) (dup d) T ltac:(unfold M in Hn; lia)
      (Le mT ltac:(unfold M in Hn; lia)) (seq_refl _) HT) as HT'.
    cbn [readback_ty] in HT'.
    destruct (readback_ty n A _ _) as [TA |] eqn:EA; [| discriminate HT'].
    destruct (readback n A _ _ (eval n a0 _ _)) as [t0 |] eqn:E0; [| discriminate HT'].
    destruct (readback n A _ _ (eval n a1 _ _)) as [t1 |] eqn:E1; [| discriminate HT'].
    injection HT' as <-.
    rewrite vcom_id_stuck.
    - fold F; rewrite EA, E0, E1.
      rewrite (rsys_ext_ok F _ (fun C => Some (f C))), HTs, Hb2; [reflexivity |].
      intros C He' Ok; refine (readback_le n n _ _ _ _ _ _ _ _ (le_n n) _ (seq_refl _) _
          (Hmt n ltac:(unfold M in Hn; lia) C He' Ok)).
      + intros k; apply vle_shift, vle_shift, vle_shift, (proj1 (G k)); lia.
      + apply vle_shift, (proj1 Gt); lia.
    - exact (readback_id_def _ _ _ _ _ _ _ _ Hb2).
    - intros Hl; destruct (clauses_forall _ _ _) eqn:Ec; [exfalso | reflexivity].
      assert (Hw : exists cb p, W (S n) dvar = RIdPair cb p)
        by (destruct (W (S n) dvar); try discriminate Hl; eauto).
      destruct Hw as (cb & p & Ew); apply (Hp cb); [exists (S n), p; exact Ew |].
      intros C He' Ok; exists (S n); unfold clauses_forall in Ec; rewrite forallb_forall in Ec.
      specialize (Ec C He'); rewrite Ok in Ec; exact Ec. }
  assert (Le : forall m m', m <= m' -> env_le (cat (cenv_shift sigma rho) m) (cat (cenv_shift sigma rho) m'))
    by (intros m m' Hm; apply cat_le; [exact GS | exact Hm]).
  split.
  - intros m; exists (S (m + M)).
    assert (Hm : m <= S (m + M)) by lia.
    refine (rle_trans _ _ _ (vcom_id_le m (S (m + M)) A a0 a1 _ _ d d _ _ _ _ _ _ _ Hm
      (Le _ _ Hm) (seq_refl _) (proj1 Gt _ _ Hm) (proj1 Gb _ _ Hm)) _).
    rewrite (HK (m + M) ltac:(lia)); apply rle_refl.
  - intros m; exists (S (m + M)); rewrite (HK (m + M) ltac:(lia)).
    apply rle_ne; [apply Le; lia | apply seq_refl].
Qed.

Variables (l : nat) (A' : ty) (a0' a1' : tm) (rho' : cenv) (r1 r1' : dim) (a' : cof) (t' b' : tm).
Hypotheses (G' : cereg rho')
  (P : ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t t' b b').

(** Off the cofibration, along a direction not trivial, where the base
    at the stage and the tube at every consistent clause are not all
    pairs, the composition reads, up to the fuel, the neutral
    composition at the identity type of the readbacks of the identity
    type at the line, of its tube at the clauses and of its base. *)
Theorem rcof_com_id_reflect : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false ->
  (forall cb, cidp W cb -> ~ (forall C, In C F -> clause_ok C = true ->
     exists m, is_ridpair (Tc m (dcomp dvar (face_mgu C))) = true)) ->
  exists xb (f : list eqn -> tm) Ts T,
    crb (TId A a0 a1) (cenv_shift sigma rho) (dscons (dsubst d r) d) W xb /\
    (forall C, In C F -> clause_ok C = true ->
       crb (TId A a0 a1) (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d))
         (comp_shift (face_mgu C) Tc) (f C)) /\
    crbty (TId A a0 a1) E (dup d) T /\
    rsys F (fun C => Some (f C)) = Some Ts /\
    rcof (fun m => ceval (com (TId A a0 a1) r r' a t b) rho delta m sigma)
      (fun m => RNe (TId A a0 a1) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com T (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
Proof.
  intros Hr Ha Hp.
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  destruct (crb_prem_base l (TId A a0 a1) (TId A' a0' a1') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
    G G' P) as (xb & Hb).
  set (R := fun C m => readback m (TId A a0 a1) (cat (cenv_shift (face_mgu C) E) m)
    (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc m)).
  destruct (ev_forall F (fun C m => clause_ok C = true -> exists x, R C m = Some x)) as (M & HM).
  { intros C He'; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (crb_prem_tube l (TId A a0 a1) (TId A' a0' a1') r r1 r' r1' a a' t t' b b' rho rho' delta
      sigma G G' P C He' Ok) as (x & m1 & H1).
    exists m1; intros m' Hm' _; exists x.
    pose proof (creg_shift (face_mgu C) _ (creg_eval t E (dup d) GE)) as Gt.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (cereg_shift (face_mgu C) _ GE k)) (proj1 Gt) Hm' H1). }
  set (f := fun C => match R C M with Some x => x | None => abort end).
  assert (Hf : forall C, In C F -> clause_ok C = true -> crb (TId A a0 a1) (cenv_shift (face_mgu C) E)
    (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc) (f C)).
  { intros C He' Ok; destruct (HM M (le_n _) C He' Ok) as (x & Hx); exists M; unfold f; rewrite Hx; exact Hx. }
  destruct (crbty_prem_line l (TId A a0 a1) (TId A' a0' a1') r r1 r' r1' a a' t t' b b' rho rho' delta
    sigma G G' P) as (T & HT & _).
  destruct (rcof_vcom_id_ne xb f T Hb Hf HT Hp) as (Ts & HTs & HN).
  exists xb, f, Ts, T; split; [exact Hb |]; split; [exact Hf |]; split; [exact HT |].
  split; [exact HTs |].
  exact (rcof_trans _ _ _ (rcof_com_id_off A a0 a1 r r' a t b rho delta sigma G Hr Ha) HN).
Qed.

End IdNe.
