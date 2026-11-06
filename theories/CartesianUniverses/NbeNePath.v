(** Path applications of neutral readings in C4's completeness model
    (C4's Norm, part (n3d7b3c4b), docs/plans/c4-norm.md): reflection at
    a path type as its neutral reading, the head of a closure equal to
    a path type and the line of a derivation between path types, and
    the reading of a path application, at a dimension variable, of a
    computation that reads a neutral path, which is the neutral applied
    there, at the type's line, also along a line moved to an equal
    closure.

    Source: Written here, following C3's NbeNePath.v (CartesianCircle),
    whose [cneu_papp] and [cneu_line] it restates, and C4's NbeNePair.v.
    Departures:
    - C3's [cneu] at a path type reads its closure's line from [cteq]'s
      clauses; C4's from the premise of [teq_path] at the identity
      stage, by inversion ([teq_path_line]), moved to an equal closure
      by [teq_ext].
    - C3's endpoints of a neutral path ([end_at], [cend]) glue at the
      type's line, in NbePathEnds.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNeApp, CartesianUniverses.NbePerExt,
    CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbePerExt.
From Loquat.CartesianUniverses Require Export NbeNeApp.

(** * Reflection at a path type and its applications *)

(** Reflection at a path type is its neutral reading, up to the fuel. *)
Lemma rcof_reflect_path A a0 a1 rho delta e : cenv_mono rho ->
  rcof (fun m => reflect m (TPath A a0 a1) (cat rho m) delta e)
    (fun m => RNe (TPath A a0 a1) (cat rho m) delta e).
Proof.
  intros M; split; intros m.
  - exists m; destruct m; [exact I | apply rle_refl].
  - exists (S m); apply rle_ne; [intros k; apply M; lia | apply seq_refl].
Qed.

(** A neutral path applied at a dimension variable is the neutral
    applied there, reflected at the type's line. *)
Lemma vpapp_ne_var n A a0 a1 rho delta e j :
  vpapp (S n) (RNe (TPath A a0 a1) rho delta e) (dvar j) =
  reflect n A rho (dscons (dvar j) delta) (papp e (dvar j)).
Proof. reflexivity. Qed.

(** A neutral path's line at a stage that sends [r] to a variable. *)
Lemma rcof_cpapp_ne A1 b0 b1 rho1 delta1 e f tau r j : creg f -> cereg rho1 -> dsubst tau r = dvar j ->
  rcof (fun m => f m tau) (fun m => RNe (TPath A1 b0 b1) (cat rho1 m) delta1 e) ->
  rcof (fun m => cpapp f r m tau) (fun m => reflect m A1 (cat rho1 m) (dscons (dvar j) delta1) (papp e (dvar j))).
Proof.
  intros (Mf & _) G Ej (H1 & H2).
  pose proof (cereg_mono _ G) as Mr.
  unfold cpapp; rewrite Ej; split; intros m.
  - destruct (H1 m) as (m' & Hl); exists (S (Nat.max m m')).
    apply (rle_trans _ (vpapp (S (Nat.max m m'))
      (RNe (TPath A1 b0 b1) (cat rho1 (S (Nat.max m m'))) delta1 e) (dvar j))).
    + apply vpapp_le; [lia |].
      eapply rle_trans; [exact Hl |]; apply rle_ne; [intros k; apply Mr; lia | apply seq_refl].
    + rewrite vpapp_ne_var; apply reflect_le; [lia | intros k; apply Mr; lia | apply seq_refl].
  - destruct (H2 m) as (m' & Hl).
    assert (Hl' : rle (RNe (TPath A1 b0 b1) (cat rho1 m) delta1 e) (f (S (Nat.max m m')) tau))
      by (eapply rle_trans; [exact Hl | apply Mf; lia]).
    exists (S (Nat.max m m')).
    destruct (rle_ne_inv _ _ _ _ _ Hl') as (rho2 & delta2 & E2 & Hd).
    rewrite E2 in Hl' |- *; destruct Hl' as (_ & _ & _ & Hr); rewrite vpapp_ne_var.
    apply reflect_le; [lia | exact Hr | apply dscons_seq, Hd].
Qed.

Section Path.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).

(** * Closures equal to a path type *)

(** A closure equal to a path type at its head is a path type. *)
Lemma teq_path_head A a0 a1 rho delta A2 rho2 delta2 R :
  teq_ l U (TPath A a0 a1) rho delta A2 rho2 delta2 R -> lhead A2 rho2 delta2 ->
  exists A1 b0 b1, A2 = TPath A1 b0 b1.
Proof.
  intros H Hl; inversion H; subst.
  - do 3 eexists; reflexivity.
  - unfold lhead in Hl; congruence.
  - match goal with
    | Hc : ccodes _ |- _ =>
        destruct (proj1 Hc) as (A3 & delta3 & Hc0); destruct (Hl _ _ Hc0)
    end.
Qed.

(** A derivation between path types relates their lines at every stage
    and dimension. *)
Lemma teq_path_line A a0 a1 rho delta A1 b0 b1 rho1 delta1 R :
  teq_ l U (TPath A a0 a1) rho delta (TPath A1 b0 b1) rho1 delta1 R ->
  exists RA : stage -> dim -> crel, forall sigma r,
    teq_ l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
      A1 (cenv_shift sigma rho1) (dscons r (dcomp sigma delta1)) (RA sigma r).
Proof. intros D; inversion D; subst; eexists; eassumption. Qed.

(** * Path applications of neutral paths *)

(** A path application, at a dimension the stage [τ] sends to a
    variable, of a computation that reads at [τ] a neutral path reads
    there the neutral applied to that variable, at the type's line. *)
Lemma cneu_papp A rho delta f tau r j A1 b0 b1 rho1 delta1 e R1 :
  creg f -> cereg rho1 -> dsubst tau r = dvar j ->
  rcof (fun m => f m tau) (fun m => RNe (TPath A1 b0 b1) (cat rho1 m) delta1 e) ->
  teq_ l U A rho delta A1 rho1 (dscons (dvar j) delta1) R1 ->
  cneu l U A rho delta (cpapp f r) tau (papp e (dvar j)).
Proof.
  intros Rf G Ej Hr T.
  exists A1, rho1, (dscons (dvar j) delta1), R1; split; [exact G | split; [exact T |]].
  exact (rcof_cpapp_ne _ _ _ _ _ _ _ _ _ _ Rf G Ej Hr).
Qed.

(** A neutral path applied at a stage that sends [r] to a variable,
    with its type's line at an equal closure. *)
Lemma cneu_line A a0 a1 rho delta rho' delta' f s r j e :
  cereg rho -> cereg rho' -> creg f -> dsubst s r = dvar j -> ceenv rho rho' ->
  seq (dscons (dvar j) delta) delta' ->
  cneu l U (TPath A a0 a1) rho delta f s e -> cneu l U A rho' delta' (cpapp f r) s (papp e (dvar j)).
Proof.
  intros G G' Rf Ej Er Ed N.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TPath A a0 a1) _ _) N)
    as (A2 & rho1 & delta1 & R1 & G1 & Hh & T & C).
  destruct (teq_path_head _ _ _ _ _ _ _ _ _ T Hh) as (A1 & b0 & b1 & ->).
  destruct (teq_path_line _ _ _ _ _ _ _ _ _ _ _ T) as (RA & DA).
  assert (Gs : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
  assert (Gs1 : cereg (cenv_shift dvar rho1)) by (apply cereg_shift, G1).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA dvar (dvar j)) Gs Gs1) as (Mv & _).
  apply (cneu_papp _ _ _ _ _ r j A1 b0 b1 rho1 delta1 e (RA dvar (dvar j)) Rf G1 Ej
           (rcof_trans _ _ _ C (rcof_reflect_path _ _ _ _ _ _ (cereg_mono _ G1)))).
  apply Mv; [exact G' | exact G1 | | | apply ceenv_shift_dvar, G1 | apply dscons_seq, dcomp_id_l].
  - intros k; exact (comp_eq_trans _ _ _ (ceenv_shift_dvar _ G k) (Er k)).
  - intros [| n]; [exact (Ed 0) | exact (eq_trans (dcomp_id_l delta n) (Ed (S n)))].
Qed.

End Path.

(** * Examples *)

(** A neutral path at [bool] applied at the variable [0], with two units
    of fuel, is the neutral applied there. *)
Example vpapp_ne_bool rho delta e :
  vpapp 2 (RNe (TPath TBool ttrue tfalse) rho delta e) (dvar 0) = RNf (papp e (dvar 0)).
Proof. reflexivity. Qed.
