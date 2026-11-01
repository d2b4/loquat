(** Readback, eventual definedness and type readback in C4's
    completeness model at [Σ] (C4's Norm, part (n3d7b3c3b),
    docs/plans/c4-norm.md), from readback and definedness at its
    domain and readback at its family, and for type readback from
    reflection at the domain, at which the family reads the variable.

    Source: Written here, following C3's NbeNePair.v and NbeGlueSigma.v
    (CartesianCircle), whose [crb_pair], [crb_sigma] and [cdef_sigma]
    it restates. Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at [Σ], from the statements at its
      premises.
    - Projections take fuel (Evaluation.v), so a pair reads back at one
      fuel more than its projections ([crb_pair]).
    - Type readback, which C3 does not state at one type, reads the
      family at the variable reflected under the successor renaming,
      as NbeRbPi.v's [crbty_pi_of] does.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNePair, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerSym,
    CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbePerExt NbePerSym.
From Loquat.CartesianUniverses Require Export NbeNePair NbeRbPi.

(** * Readback and type readback of pairs *)

Lemma readback_sigma n A B rho delta v : readback (S n) (TSigma A B) rho delta v =
  match readback n A rho delta (fun sigma => vfst n (v sigma)),
        readback n B (econs (fun sigma => vfst n (v sigma)) rho) delta
          (fun sigma => vsnd n (v sigma) (vshift sigma (fun s => vfst n (v s)))) with
  | Some t, Some u => Some (pair t u)
  | _, _ => None
  end.
Proof. reflexivity. Qed.

(** A pair reads back to [pair t u] when its first projection reads
    back to [t] and its second, at the family's instance at the first,
    to [u]. *)
Lemma crb_pair A B rho delta c t u : cereg rho -> creg c ->
  crb A rho delta (cfst c) t -> crb B (ccons (cfst c) rho) delta (csnd c) u ->
  crb (TSigma A B) rho delta c (pair t u).
Proof.
  intros Gr (Mc & _) (m1 & E1) (m2 & E2).
  pose proof (cereg_mono _ Gr) as Mr.
  exists (S (Nat.max m1 m2)); rewrite readback_sigma.
  assert (Hf : forall m, m <= Nat.max m1 m2 ->
            vle (cfst c m) (fun s => vfst (Nat.max m1 m2) (c (S (Nat.max m1 m2)) s)))
    by (intros m Hl s; apply vfst_le; [exact Hl | apply Mc; lia]).
  rewrite (readback_le m1 (Nat.max m1 m2) A (cat rho m1) (cat rho (S (Nat.max m1 m2))) delta delta
             _ _ _ ltac:(lia) ltac:(intros k; apply Mr; lia) (seq_refl _) (Hf m1 ltac:(lia)) E1).
  set (k := Nat.max m1 m2) in Hf |- *.
  rewrite (readback_le m2 k B (cat (ccons (cfst c) rho) m2)
             (econs (fun s => vfst k (c (S k) s)) (cat rho (S k))) delta delta (csnd c m2)
             (fun s => vsnd k (c (S k) s) (vshift s (fun s0 => vfst k (c (S k) s0)))) _ ltac:(lia) ltac:(intros [| j]; [apply Hf; lia | apply Mr; lia]) (seq_refl _)
             ltac:(intros s; apply vsnd_le; [lia | apply Mc; lia | apply vle_shift, Hf; lia]) E2).
  reflexivity.
Qed.

(** A [Σ] type reads back from its domain's type readback and its
    family's, at the variable reflected under the successor renaming. *)
Lemma crbty_sigma_of A B rho delta TA TB : cereg rho -> crbty A rho delta TA ->
  crbty B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  crbty (TSigma A B) rho delta (TSigma TA TB).
Proof.
  intros Gr (kA & EA) (kB & EB). exists (S (Nat.max kA kB)); simpl.
  pose proof (cereg_mono _ Gr) as Mr.
  assert (Hr : env_le (cat (cenv_ren S (cenv_shift dvar rho)) kB) (renv S (cat rho (S (Nat.max kA kB)))))
    by (intros j s; apply rle_ren, (vle_shift_id (rho j) kB _ (Gr j)); lia).
  rewrite (readback_ty_le kA (Nat.max kA kB) _ (cat rho kA) (cat rho (S (Nat.max kA kB))) _ _ _ ltac:(lia)
             ltac:(intros j; apply Mr; lia) (seq_refl _) EA).
  set (x := fun sigma => reflect (Nat.max kA kB) A (venv sigma (renv S (cat rho (S (Nat.max kA kB)))))
                          (dcomp sigma delta) (var 0)).
  assert (Hx : env_le (cat (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
                          (cenv_ren S (cenv_shift dvar rho))) kB)
                 (econs x (renv S (cat rho (S (Nat.max kA kB)))))).
  { intros [| j]; [| apply Hr].
    exact (vle_vreflect kB (Nat.max kA kB) A _ _ _ _ (var 0) ltac:(lia) Hr (dcomp_id_l delta)). }
  rewrite (readback_ty_le kB (Nat.max kA kB) _ _ _ _ _ _ ltac:(lia) Hx (dcomp_id_l delta) EB).
  reflexivity.
Qed.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * Readback, definedness and type readback at [Σ] *)

Lemma crb_sigma A B rho delta A' B' rho' delta' (RA0 : crel) (RB0 : comp -> comp -> crel) R
  (P : comp -> comp -> Prop) : cereg rho -> cereg rho' ->
  releq R (fun c c' => creg c /\ creg c' /\ RA0 (cfst c) (cfst c') /\
    RB0 (cfst c) (cfst c') (csnd c) (csnd c') /\ P c c') ->
  crb_at A rho delta A' rho' delta' RA0 ->
  (forall a a', RA0 a a' ->
     crb_at B (ccons a rho) delta B' (ccons a' rho') delta' (RB0 a a')) ->
  crb_at (TSigma A B) rho delta (TSigma A' B') rho' delta' R.
Proof.
  intros Gr Gr' HR BA BB c c' Hc; apply HR in Hc as (Rc & Rc' & P1 & P2 & _).
  destruct (BA _ _ P1) as (t & Ht & Ht').
  destruct (BB _ _ P1 _ _ P2) as (u & Hu & Hu').
  exists (pair t u); split; apply crb_pair; assumption.
Qed.

Lemma cdef_sigma (RA0 : crel) (RB0 : comp -> comp -> crel) R (P : comp -> comp -> Prop) :
  releq R (fun c c' => creg c /\ creg c' /\ RA0 (cfst c) (cfst c') /\
    RB0 (cfst c) (cfst c') (csnd c) (csnd c') /\ P c c') ->
  cdef_at RA0 -> cdef_at R.
Proof.
  intros HR DA c c' Hc sigma; apply HR in Hc as (_ & _ & P1 & _).
  destruct (DA _ _ P1 sigma) as (m & Hm).
  exists m; intros E; apply Hm; unfold cfst; rewrite E; destruct m; reflexivity.
Qed.

Lemma crbty_sigma A B rho delta A' B' rho' delta' (RA : (nat -> nat) -> stage -> crel) :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  crbty_at A rho delta A' rho' delta' ->
  (forall xi sigma a a', RA xi sigma a a' ->
     crbty_at B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
       B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')) ->
  crbty_at (TSigma A B) rho delta (TSigma A' B') rho' delta'.
Proof.
  intros Gr Gr' DA FA (TA0 & HA & HA') TB.
  assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (cvar_rel l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ G1 G1' (DA S dvar) (FA S dvar)) as Hx.
  destruct (TB S dvar _ _ Hx) as (TB0 & HB & HB').
  exists (TSigma TA0 TB0); split; apply crbty_sigma_of; assumption.
Qed.

End Sigma.

(** * Examples *)

(** With one unit of fuel, a pair does not read back: reading back its
    projections takes another. *)
Example readback_sigma_one A B rho delta v : readback 1 (TSigma A B) rho delta v = None.
Proof. reflexivity. Qed.
