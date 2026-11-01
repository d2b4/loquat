(** Neutral pairs in C4's completeness model (C4's Norm, part
    (n3d7b3c3a), docs/plans/c4-norm.md): the head of a closure equal to
    a [Σ] type, reflection at [Σ] as its neutral reading, cofinality
    under the projections, the first and second projections of a
    computation that reads a neutral pair, each read at the pair's
    component closures, and the readings that are neutral pairs.

    Source: Written here, following C3's NbeNePair.v (CartesianCircle),
    whose [cneu_fst], [cneu_snd_at], [cneu_snd], [rsig], [rle_rsig] and
    [rle_snd_nsig] it restates, and C4's NbeNeApp.v. Departures:
    - C3's [cneu] at [Σ] reads its closure's parts from [cteq]'s
      clauses; C4's from the premises of [teq_sigma], by inversion
      ([teq_sigma_inv]).
    - Projections take fuel (Evaluation.v), so a projection of a
      neutral pair agrees with the reflection at its component one
      fuel down, up to the fuel ([rcof_vfst_ne], [rcof_vsnd_ne]), and
      [rle_snd_nsig] compares projections at two fuels.
    - The first projection that the second's closure holds is related
      to the expected one by every derivation from the domain's closure
      ([cneu_snd]), as an argument is in NbeNeApp.v's [cneu_pi_app].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflect, CartesianUniverses.Fuel,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel.
From Loquat.CartesianUniverses Require Export NbeReflect.

(** * Projections under cofinality *)

Lemma rcof_fst f g :
  (forall m m', m <= m' -> rle (f m) (f m')) -> (forall m m', m <= m' -> rle (g m) (g m')) ->
  rcof f g -> rcof (fun m => vfst m (f m)) (fun m => vfst m (g m)).
Proof.
  intros Mf Mg (H1 & H2); split; intros m.
  - destruct (H1 m) as (m' & H); exists (Nat.max m m').
    apply vfst_le; [lia |]; eapply rle_trans; [exact H | apply Mg; lia].
  - destruct (H2 m) as (m' & H); exists (Nat.max m m').
    apply vfst_le; [lia |]; eapply rle_trans; [exact H | apply Mf; lia].
Qed.

(** The second projection, at arguments each below the other at larger
    fuels. *)
Lemma rcof_snd f g x y :
  (forall m m', m <= m' -> rle (f m) (f m')) -> (forall m m', m <= m' -> rle (g m) (g m')) ->
  (forall m m', m <= m' -> vle (x m) (y m')) -> (forall m m', m <= m' -> vle (y m) (x m')) ->
  rcof f g -> rcof (fun m => vsnd m (f m) (x m)) (fun m => vsnd m (g m) (y m)).
Proof.
  intros Mf Mg Hx Hy (H1 & H2); split; intros m.
  - destruct (H1 m) as (m' & H); exists (Nat.max m m').
    apply vsnd_le; [lia | | apply Hx; lia]; eapply rle_trans; [exact H | apply Mg; lia].
  - destruct (H2 m) as (m' & H); exists (Nat.max m m').
    apply vsnd_le; [lia | | apply Hy; lia]; eapply rle_trans; [exact H | apply Mf; lia].
Qed.

(** * Reflection at [Σ] and its projections *)

(** Reflection at a [Σ] type is its neutral reading, up to the fuel. *)
Lemma rcof_reflect_sigma A B rho delta e : cenv_mono rho ->
  rcof (fun m => reflect m (TSigma A B) (cat rho m) delta e)
    (fun m => RNe (TSigma A B) (cat rho m) delta e).
Proof.
  intros M; split; intros m.
  - exists m; destruct m; [exact I | apply rle_refl].
  - exists (S m); apply rle_ne; [intros k; apply M; lia | apply seq_refl].
Qed.

Lemma vfst_ne n A B rho delta e :
  vfst (S n) (RNe (TSigma A B) rho delta e) = reflect n A rho delta (fst e).
Proof. reflexivity. Qed.

Lemma vsnd_ne n A B rho delta e x :
  vsnd (S n) (RNe (TSigma A B) rho delta e) x = reflect n B (econs x rho) delta (snd e).
Proof. reflexivity. Qed.

(** The first projection of a neutral pair is the neutral's first
    projection reflected at the domain, one fuel down. *)
Lemma rcof_vfst_ne A B rho delta e : cenv_mono rho ->
  rcof (fun m => vfst m (RNe (TSigma A B) (cat rho m) delta e))
    (fun m => reflect m A (cat rho m) delta (fst e)).
Proof.
  intros M; split; intros m.
  - exists m; destruct m as [| n]; [exact I |]; rewrite vfst_ne.
    apply reflect_le; [lia | apply env_le_refl | apply seq_refl].
  - exists (S m); rewrite vfst_ne; apply reflect_le; [lia | intros k; apply M; lia | apply seq_refl].
Qed.

(** The second projection of a neutral pair, at the first projection
    [x], is the neutral's second projection reflected at the family's
    instance at [x], one fuel down. *)
Lemma rcof_vsnd_ne A B rho delta e x : cenv_mono rho -> cmono x ->
  rcof (fun m => vsnd m (RNe (TSigma A B) (cat rho m) delta e) (x m))
    (fun m => reflect m B (cat (ccons x rho) m) delta (snd e)).
Proof.
  intros M Mx; split; intros m.
  - exists m; destruct m as [| n]; [exact I |]; rewrite vsnd_ne.
    apply reflect_le; [lia | | apply seq_refl].
    intros [| k]; [apply Mx | apply M]; lia.
  - exists (S m); rewrite vsnd_ne; apply reflect_le; [lia | | apply seq_refl].
    intros [| k]; [apply Mx | apply M]; lia.
Qed.

Section Pair.

Variables (l : nat) (U : nat -> crel).

(** * Closures equal to [Σ] *)

(** A closure equal to a [Σ] type at its head is a [Σ] type. *)
Lemma teq_sigma_head A B rho delta A2 rho2 delta2 R :
  teq_ l U (TSigma A B) rho delta A2 rho2 delta2 R -> lhead A2 rho2 delta2 ->
  exists A1 B1, A2 = TSigma A1 B1.
Proof.
  intros H Hl; inversion H; subst.
  - eexists; eexists; reflexivity.
  - unfold lhead in Hl; congruence.
  - match goal with
    | Hc : forall sigma, exists A1 delta1, ccode _ sigma A1 delta1 |- _ =>
        destruct (Hc dvar) as (A3 & delta3 & Hc0); destruct (Hl _ _ Hc0)
    end.
Qed.

(** A derivation between [Σ] types relates their domains, and their
    families' instances at related arguments. *)
Lemma teq_sigma_inv A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSigma A B) rho delta (TSigma A1 B1) rho1 delta1 R ->
  exists RA0 RB0, teq_ l U A rho delta A1 rho1 delta1 RA0 /\
    forall a a', RA0 a a' -> teq_ l U B (ccons a rho) delta B1 (ccons a' rho1) delta1 (RB0 a a').
Proof. intros D; inversion D; subst; eexists; eexists; split; eassumption. Qed.

(** * Projections of neutral pairs *)

Lemma cneu_fst A B rho delta c sigma e : creg c ->
  cneu l U (TSigma A B) rho delta c sigma e -> cneu l U A rho delta (cfst c) sigma (fst e).
Proof.
  intros (Mc & _) N.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TSigma A B) _ _) N)
    as (A2 & rho1 & delta1 & R1 & G1 & Hh & T & C).
  destruct (teq_sigma_head _ _ _ _ _ _ _ _ T Hh) as (A1 & B1 & ->).
  destruct (teq_sigma_inv _ _ _ _ _ _ _ _ _ T) as (RA0 & RB0 & TA & _).
  pose proof (cereg_mono _ G1) as M1.
  exists A1, rho1, delta1, RA0; split; [exact G1 | split; [exact TA |]].
  eapply rcof_trans; [| apply rcof_vfst_ne, M1].
  apply rcof_fst; [intros m m' Hl; apply Mc, Hl | intros m m' Hl; apply rle_ne;
    [intros k; apply M1, Hl | apply seq_refl] |].
  exact (rcof_trans _ _ _ C (rcof_reflect_sigma _ _ _ _ _ M1)).
Qed.

(** The second projection of a computation that reads, at [σ], a
    neutral pair at a closure whose family's instance at the shifted
    first projection is equal to [(B, a :: ρ, δ)] reads there the
    neutral's second projection. *)
Lemma cneu_snd_at B rho delta c sigma A1 B1 rho1 delta1 e a R1 :
  creg c -> cereg rho1 ->
  rcof (fun m => c m sigma) (fun m => RNe (TSigma A1 B1) (cat rho1 m) delta1 e) ->
  teq_ l U B (ccons a rho) delta B1 (ccons (comp_shift sigma (cfst c)) rho1) delta1 R1 ->
  cneu l U B (ccons a rho) delta (csnd c) sigma (snd e).
Proof.
  intros Rc G1 C T.
  pose proof (cereg_mono _ G1) as M1. pose proof (proj1 (creg_fst _ Rc)) as Mf.
  exists B1, (ccons (comp_shift sigma (cfst c)) rho1), delta1, R1.
  split; [apply cereg_ccons; [apply creg_shift, creg_fst, Rc | exact G1] |].
  split; [exact T |].
  eapply rcof_trans; [| apply (rcof_vsnd_ne A1 B1 _ _ _ (comp_shift sigma (cfst c)) M1)].
  - apply rcof_snd; [intros m m' Hl; apply (proj1 Rc), Hl
                    | intros m m' Hl; apply rle_ne; [intros k; apply M1, Hl | apply seq_refl]
                    | intros m m' Hl; apply vle_shift, Mf, Hl
                    | intros m m' Hl; apply vle_shift, Mf, Hl | exact C].
  - intros m m' Hl; apply vle_shift, Mf, Hl.
Qed.

(** The second projection of a computation that reads, at [σ], a
    neutral pair at a closure equal to [Σ] reads there the neutral's
    second projection at the family's instance at any [a] that every
    derivation from the domain's closure relates to the shifted first
    projection. *)
Lemma cneu_snd A B rho delta c sigma e a : creg c ->
  cneu l U (TSigma A B) rho delta c sigma e ->
  (forall Y rY dY RY, teq_ l U A rho delta Y rY dY RY -> cenv_mono rY ->
     RY a (comp_shift sigma (cfst c))) ->
  cneu l U B (ccons a rho) delta (csnd c) sigma (snd e).
Proof.
  intros Rc N Ha.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TSigma A B) _ _) N)
    as (A2 & rho1 & delta1 & R1 & G1 & Hh & T & C).
  destruct (teq_sigma_head _ _ _ _ _ _ _ _ T Hh) as (A1 & B1 & ->).
  destruct (teq_sigma_inv _ _ _ _ _ _ _ _ _ T) as (RA0 & RB0 & TA & TB).
  exact (cneu_snd_at _ _ _ _ _ A1 B1 rho1 delta1 _ _ _ Rc G1
           (rcof_trans _ _ _ C (rcof_reflect_sigma _ _ _ _ _ (cereg_mono _ G1)))
           (TB _ _ (Ha _ _ _ _ TA (cereg_mono _ G1)))).
Qed.

End Pair.

(** * Readings that are neutral pairs *)

(** A reading that is a neutral pair. *)
Definition rsig (a : rd) : Prop :=
  match a with RNe (TSigma _ _) _ _ _ => True | _ => False end.

Lemma rsig_dec a : {rsig a} + {~ rsig a}.
Proof.
  destruct a as [| A rho delta e | | | | | | |]; simpl; try (right; intros []).
  destruct A; simpl; first [left; exact I | right; intros []].
Qed.

(** Below a neutral pair, a defined reading is a neutral pair. *)
Lemma rle_rsig a b : rle a b -> a <> RBot -> rsig b -> rsig a.
Proof.
  intros H Hn Hs; destruct a as [t | A rho delta e | | | | | | |]; simpl in H;
    try (destruct b; simpl in H, Hs; contradiction).
  - subst b; contradiction.
  - destruct b as [| A' | | | | | | |]; try contradiction. destruct H as (<- & _); exact Hs.
Qed.

(** Below a reading that is not a neutral pair, the second projection
    does not read its first projection. *)
Lemma rle_snd_nsig n n' a b x y : n <= n' -> rle a b -> ~ rsig b ->
  rle (vsnd n a x) (vsnd n' b y).
Proof.
  intros Hl H Hs; destruct n as [| n]; [exact I |].
  destruct n' as [| n']; [lia |]; simpl.
  destruct a as [t | A rho delta e | | a1 a2 | | | | |]; simpl in H |- *; try exact I.
  - subst b; reflexivity.
  - destruct b as [| A' rho' delta' e' | | | | | | |]; try contradiction.
    destruct H as (<- & _). destruct A; simpl; try reflexivity. exfalso; apply Hs; exact I.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; exact (proj2 H).
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
Qed.

(** * Examples *)

(** With one unit of fuel, the first projection of a neutral pair is
    undefined: reflecting it at the domain takes another. *)
Example vfst_ne_one A B rho delta e : vfst 1 (RNe (TSigma A B) rho delta e) = RBot.
Proof. reflexivity. Qed.
