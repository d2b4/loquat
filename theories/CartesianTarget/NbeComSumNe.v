(** The stuck composition at a sum in C5's completeness model. Off the
    cofibration and along a direction not trivial, where the base at
    the stage and the tube at every consistent clause do not read
    injections into one part, a composition at [TSum A B] reads, up to
    the fuel, the neutral composition of the readbacks of the parts at
    the line, of the tube at the clauses and of the base
    ([rcof_com_sum_reflect]); those readbacks are defined by the
    premises of the Kan predicate (NbeKanPremRb.v), and the parts' agree
    on both sides ([crbty_sum_parts_eq]), as the base's and the tube's
    do there. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComElNe.v, its stuck
    composition at a decoding of a neutral code, which [vcom_el]
    reflects at the decoding; [vcom_sum] reads the neutral at the sum,
    with the parts read back at the line.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeComSum NbeKanPremRb.
From Loquat.CartesianTarget Require Import NbeRbSum NbeModelInstance.
Import ListNotations.

(** A reading that reads back at a sum reads something at the identity
    stage. *)
Lemma readback_sum_def n A B rho delta v x : readback n (TSum A B) rho delta v = Some x -> v dvar <> RBot.
Proof.
  intros H E; destruct n as [| n]; [discriminate H |]; cbn [readback] in H.
  rewrite E in H; discriminate H.
Qed.

Lemma crbty_unique_mono X rho delta T T' : cenv_mono rho -> crbty X rho delta T -> crbty X rho delta T' -> T = T'.
Proof.
  intros Mr (m & H) (m' & H').
  apply (readback_ty_le m (Nat.max m m') X _ (cat rho (Nat.max m m')) delta delta T ltac:(lia)
    ltac:(intros k; apply (Mr k m (Nat.max m m')); lia) (seq_refl _)) in H.
  apply (readback_ty_le m' (Nat.max m m') X _ (cat rho (Nat.max m m')) delta delta T' ltac:(lia)
    ltac:(intros k; apply (Mr k m' (Nat.max m m')); lia) (seq_refl _)) in H'.
  congruence.
Qed.

(** * At one stage *)

Section SumNe.

Variables (A B : ty) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta sigma : stage).

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let F := stuck_clauses (csubst d a).
Let W := comp_shift sigma (ceval b rho delta).
Let Tc := ceval t E (dup d).

Hypothesis (G : cereg rho).

(** Where the base and the tube at each consistent clause read back,
    the parts read back at the line, and the base and the tube there do
    not read injections into one part, [vcom_sum] reads, up to the
    fuel, the neutral composition of those readbacks at the sum. *)
Lemma rcof_vcom_sum_ne xb (f : list eqn -> tm) TA TB :
  crb (TSum A B) (cenv_shift sigma rho) (dscons (dsubst d r) d) W xb ->
  (forall C, In C F -> clause_ok C = true ->
     crb (TSum A B) (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc) (f C)) ->
  crbty A E (dup d) TA -> crbty B E (dup d) TB ->
  (forall bp, cpart bp W -> ~ (forall C, In C F -> clause_ok C = true ->
     exists m, is_rpart bp (Tc m (dcomp dvar (face_mgu C))) = true)) ->
  exists Ts, rsys F (fun C => Some (f C)) = Some Ts /\
    rcof (fun m => vcom_sum m A B (cat (cenv_shift sigma rho) m) d (dsubst d r) (dsubst d r')
                     (csubst d a) (Tc m) (W m))
      (fun m => RNe (TSum A B) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com (TSum TA TB) (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
Proof.
  intros (mb & Hb) Ht (ma & HA) (mB & HB) Hp.
  destruct (rsys_defined F (fun C => Some (f C))) as (Ts & HTs); [intros; discriminate |].
  exists Ts; split; [exact HTs |].
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (Gt : creg Tc) by exact (creg_eval t E (dup d) GE).
  assert (Gb : creg W) by exact (creg_shift sigma _ (creg_eval b rho delta G)).
  assert (GS : cereg (cenv_shift sigma rho)) by exact (cereg_shift _ _ G).
  destruct (ev_forall F (fun C m => clause_ok C = true -> readback m (TSum A B)
    (cat (cenv_shift (face_mgu C) E) m) (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc m)
    = Some (f C))) as (mt & Hmt).
  { intros C He'; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (Ht C He' Ok) as (m1 & H1); exists m1; intros m' Hm' _.
    pose proof (cereg_shift (face_mgu C) _ GE) as GE'.
    pose proof (creg_shift (face_mgu C) _ Gt) as Gt'.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (GE' k)) (proj1 Gt') Hm' H1). }
  set (M := Nat.max (Nat.max mb mt) (Nat.max ma mB)).
  (* From [M] on, [vcom_sum] reads the neutral composition. *)
  assert (HK : forall n, M <= n ->
    vcom_sum (S n) A B (cat (cenv_shift sigma rho) (S n)) d (dsubst d r) (dsubst d r') (csubst d a)
      (Tc (S n)) (W (S n)) =
    RNe (TSum A B) (cat (cenv_shift sigma rho) (S n)) (dscons (dsubst d r') d)
      (com (TSum TA TB) (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
  { intros n Hn.
    assert (Hb' : readback n (TSum A B) (cat (cenv_shift sigma rho) n) (dscons (dsubst d r) d) (W n) = Some xb)
      by exact (crb_up _ _ _ _ _ mb n (fun k => proj1 (GS k)) (proj1 Gb) ltac:(unfold M in Hn; lia) Hb).
    assert (Hb2 : readback n (TSum A B) (cat (cenv_shift sigma rho) (S n)) (dscons (dsubst d r) d)
                    (W (S n)) = Some xb)
      by exact (readback_le n n _ _ _ _ _ _ _ _ (le_n n) (cat_le _ n (S n) GS ltac:(lia)) (seq_refl _)
                  (proj1 Gb n (S n) ltac:(lia)) Hb').
    assert (Le : forall m, m <= S n -> env_le (cat E m) (venv dshift (cat (cenv_shift sigma rho) (S n))))
      by (intros m Hm k; apply vle_shift, vle_shift, (proj1 (G k)); exact Hm).
    rewrite vcom_sum_stuck.
    - fold F.
      rewrite (readback_ty_le ma n A _ _ (dup d) (dup d) TA ltac:(unfold M in Hn; lia)
        (Le ma ltac:(unfold M in Hn; lia)) (seq_refl _) HA).
      rewrite (readback_ty_le mB n B _ _ (dup d) (dup d) TB ltac:(unfold M in Hn; lia)
        (Le mB ltac:(unfold M in Hn; lia)) (seq_refl _) HB).
      rewrite (rsys_ext_ok F _ (fun C => Some (f C))), HTs, Hb2; [reflexivity |].
      intros C He' Ok; refine (readback_le n n _ _ _ _ _ _ _ _ (le_n n) _ (seq_refl _) _
          (Hmt n ltac:(unfold M in Hn; lia) C He' Ok)).
      + intros k; apply vle_shift, vle_shift, vle_shift, (proj1 (G k)); lia.
      + apply vle_shift, (proj1 Gt); lia.
    - exact (readback_sum_def _ _ _ _ _ _ _ Hb2).
    - intros Hl; destruct (clauses_forall _ _ _) eqn:Ec; [exfalso | reflexivity].
      apply (Hp true); [exists (S n); exact Hl |].
      intros C He' Ok; exists (S n); unfold clauses_forall in Ec; rewrite forallb_forall in Ec.
      specialize (Ec C He'); rewrite Ok in Ec; exact Ec.
    - intros Hl; destruct (clauses_forall _ _ _) eqn:Ec; [exfalso | reflexivity].
      apply (Hp false); [exists (S n); exact Hl |].
      intros C He' Ok; exists (S n); unfold clauses_forall in Ec; rewrite forallb_forall in Ec.
      specialize (Ec C He'); rewrite Ok in Ec; exact Ec. }
  assert (Le : forall m m', m <= m' -> env_le (cat (cenv_shift sigma rho) m) (cat (cenv_shift sigma rho) m'))
    by (intros m m' Hm; apply cat_le; [exact GS | exact Hm]).
  split.
  - intros m; exists (S (m + M)).
    assert (Hm : m <= S (m + M)) by lia.
    refine (rle_trans _ _ _ (vcom_sum_le m (S (m + M)) A B _ _ d d _ _ _ _ _ _ _ Hm
      (Le _ _ Hm) (seq_refl _) (proj1 Gt _ _ Hm) (proj1 Gb _ _ Hm)) _).
    rewrite (HK (m + M) ltac:(lia)); apply rle_refl.
  - intros m; exists (S (m + M)); rewrite (HK (m + M) ltac:(lia)).
    apply rle_ne; [apply Le; lia | apply seq_refl].
Qed.

Variables (l : nat) (A' B' : ty) (rho' : cenv) (r1 r1' : dim) (a' : cof) (t' b' : tm).
Hypotheses (G' : cereg rho')
  (P : ckan_prem l (TSum A B) (TSum A' B') rho rho' delta r r1 r' r1' a a' t t' b b').

Let E' := cenv_shift dshift (cenv_shift sigma rho').

(** The parts read back at the line. *)
Lemma crbty_com_sum_parts : exists TA TB, crbty A E (dup d) TA /\ crbty B E (dup d) TB.
Proof.
  destruct (crbty_prem_line l (TSum A B) (TSum A' B') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
    G G' P) as (T & (m & H) & _).
  destruct m as [| m]; [discriminate H |]; cbn [readback_ty] in H.
  destruct (readback_ty m A _ _) as [TA |] eqn:EA; [| discriminate H].
  destruct (readback_ty m B _ _) as [TB |] eqn:EB; [| discriminate H].
  exists TA, TB; split; exists (S m).
  - exact (readback_ty_le m (S m) _ _ _ _ _ _ ltac:(lia) (env_le_refl _) (seq_refl _) EA).
  - exact (readback_ty_le m (S m) _ _ _ _ _ _ ltac:(lia) (env_le_refl _) (seq_refl _) EB).
Qed.

(** The two sides' parts read back alike. *)
Lemma crbty_sum_parts_eq TA TB TA' TB' :
  crbty A E (dup d) TA -> crbty B E (dup d) TB -> crbty A' E' (dup d) TA' -> crbty B' E' (dup d) TB' ->
  TA = TA' /\ TB = TB'.
Proof.
  intros HA HB HA' HB'.
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (GE' : cereg E') by (apply cereg_shift, cereg_shift, G').
  destruct (crbty_prem_line l (TSum A B) (TSum A' B') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
    G G' P) as (T & H & H').
  rewrite <- (crbty_unique_mono _ _ _ _ _ (cereg_mono _ GE) (crbty_sum_of _ _ _ _ _ _ (cereg_mono _ GE) HA HB) H) in H'.
  pose proof (crbty_unique_mono _ _ _ _ _ (cereg_mono _ GE') (crbty_sum_of _ _ _ _ _ _ (cereg_mono _ GE') HA' HB') H')
    as Q.
  injection Q as -> ->; split; reflexivity.
Qed.

(** Off the cofibration, along a direction not trivial, where the base
    at the stage and the tube at every consistent clause do not read
    injections into one part, the composition reads, up to the fuel,
    the neutral composition at the sum of the readbacks of the parts at
    the line, of its tube at the clauses and of its base. *)
Theorem rcof_com_sum_reflect : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false ->
  (forall bp, cpart bp W -> ~ (forall C, In C F -> clause_ok C = true ->
     exists m, is_rpart bp (Tc m (dcomp dvar (face_mgu C))) = true)) ->
  exists xb (f : list eqn -> tm) Ts TA TB,
    crb (TSum A B) (cenv_shift sigma rho) (dscons (dsubst d r) d) W xb /\
    (forall C, In C F -> clause_ok C = true ->
       crb (TSum A B) (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc) (f C)) /\
    crbty A E (dup d) TA /\ crbty B E (dup d) TB /\
    rsys F (fun C => Some (f C)) = Some Ts /\
    rcof (fun m => ceval (com (TSum A B) r r' a t b) rho delta m sigma)
      (fun m => RNe (TSum A B) (cat (cenv_shift sigma rho) m) (dscons (dsubst d r') d)
         (com (TSum TA TB) (dsubst d r) (dsubst d r') (ccanon (csubst d a)) Ts xb)).
Proof.
  intros Hr Ha Hp.
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  destruct (crb_prem_base l (TSum A B) (TSum A' B') r r1 r' r1' a a' t t' b b' rho rho' delta sigma G G' P)
    as (xb & Hb).
  set (R := fun C m => readback m (TSum A B) (cat (cenv_shift (face_mgu C) E) m)
    (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc m)).
  destruct (ev_forall F (fun C m => clause_ok C = true -> exists x, R C m = Some x)) as (M & HM).
  { intros C He'; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (crb_prem_tube l (TSum A B) (TSum A' B') r r1 r' r1' a a' t t' b b' rho rho' delta sigma
      G G' P C He' Ok) as (x & m1 & H1).
    exists m1; intros m' Hm' _; exists x.
    pose proof (creg_shift (face_mgu C) _ (creg_eval t E (dup d) GE)) as Gt.
    exact (crb_up _ _ _ _ _ _ _ (fun k => proj1 (cereg_shift (face_mgu C) _ GE k)) (proj1 Gt) Hm' H1). }
  set (f := fun C => match R C M with Some x => x | None => abort end).
  assert (Hf : forall C, In C F -> clause_ok C = true -> crb (TSum A B) (cenv_shift (face_mgu C) E)
    (dcomp (face_mgu C) (dup d)) (comp_shift (face_mgu C) Tc) (f C)).
  { intros C He' Ok; destruct (HM M (le_n _) C He' Ok) as (x & Hx); exists M; unfold f; rewrite Hx; exact Hx. }
  destruct crbty_com_sum_parts as (TA & TB & HA & HB).
  destruct (rcof_vcom_sum_ne xb f TA TB Hb Hf HA HB Hp) as (Ts & HTs & HN).
  exists xb, f, Ts, TA, TB; split; [exact Hb |]; split; [exact Hf |]; split; [exact HA |].
  split; [exact HB |]; split; [exact HTs |].
  exact (rcof_trans _ _ _ (rcof_com_sum_off A B r r' a t b rho delta sigma G Hr Ha) HN).
Qed.

End SumNe.
