(** Readback, eventual definedness and type readback in C4's
    completeness model at [Π] (C4's Norm, part (n3d7b3c2a),
    docs/plans/c4-norm.md), from reflection at its domain and the same
    at its family, with a neutral, such as the variable [var 0],
    reflected at a closure, which is related to the neutral reflected
    at an equal closure.

    Source: Written here, following C3's NbeGluePi.v (CartesianCircle),
    whose [cvar_rel], [crb_lam], [crb_pi] and [cdef_pi] it restates.
    Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at [Π], from the statements at its
      premises, at the successor renaming and the identity stage.
    - C3's [cvar] is [creflect] at [var 0]; [cvar_rel] is the case at
      [var 0] of [creflect_rel], at any neutral.
    - Type readback, which C3 does not state at one type, reads the
      domain at the closure renamed by the identity ([crbty_ext]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNeApp, CartesianUniverses.NbePerShift,
    CartesianUniverses.NbePerSym, CartesianUniverses.NbePerTransitivity,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbeShiftLaws, CartesianUniverses.Fuel,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbePerExt NbePerShift NbePerSym
  NbePerTransitivity NbeShiftLaws.
From Loquat.CartesianUniverses Require Export NbeNeApp.

(** A neutral term stays one under a dimension substitution. *)
Lemma nterm_dsubst sigma e : nterm e -> nterm (tm_dsubst sigma e).
Proof.
  intros (H1 & H2); split.
  - intros [E | E]; destruct e; try discriminate; apply H1; auto.
  - intros [E | (r & E)]; destruct e; try discriminate; apply H2; [left | right]; eauto.
Qed.

(** * Reading from the identity stage *)

(** A regular computation read from the identity stage on, at a fuel,
    is below it at every larger fuel. *)
Lemma vle_shift_id c m m' : creg c -> m <= m' -> vle (vshift dvar (c m)) (c m').
Proof.
  intros (Mc & Hc) Hl s.
  eapply rle_trans; [apply (proj1 (rrel_req _ _ (Hc m _ _ (dcomp_id_r s)))) | apply Mc, Hl].
Qed.

Lemma vle_vreflect n n' A rho rho' delta delta' e : n <= n' -> env_le rho rho' -> seq delta delta' ->
  vle (vreflect n A rho delta e) (vreflect n' A rho' delta' e).
Proof.
  intros Hl Hr Hd s; apply reflect_le; [exact Hl | intros k s'; apply Hr |].
  apply dcomp_seq; [apply seq_refl | exact Hd].
Qed.

(** * Readback and type readback at [Π] *)

(** A function reads back to [lam u] when its application to the
    reflected variable, under the successor renaming, reads back to
    [u]. *)
Lemma crb_lam A B rho delta c u : cereg rho -> creg c ->
  crb B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
           (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta)
    (capp (cren S (comp_shift dvar c)) (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0)))
    u ->
  crb (TPi A B) rho delta c (lam u).
Proof.
  intros Gr Rc (k & E). exists (S k); simpl.
  assert (Hr : env_le (cat (cenv_ren S (cenv_shift dvar rho)) k) (renv S (cat rho (S k))))
    by (intros j s; apply rle_ren, (vle_shift_id (rho j) k (S k) (Gr j)); lia).
  assert (Hx : vle (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0) k)
                 (vreflect k A (renv S (cat rho (S k))) delta (var 0)))
    by (apply vle_vreflect; [lia | exact Hr | apply dcomp_id_l]).
  unshelve erewrite (readback_le k k _ _ _ _ _ _ _ _ (le_n k) _ (dcomp_id_l delta) _ E).
  - intros [| j]; [exact Hx | apply Hr].
  - intros s; apply vapp_le; [lia | | apply vle_shift, Hx].
    apply rle_ren, (vle_shift_id c k (S k) Rc); lia.
  - reflexivity.
Qed.

(** Type readback under pointwise equal environments and stages. *)
Lemma crbty_ext A rho rho1 delta delta1 T : ceenv rho rho1 -> seq delta delta1 ->
  crbty A rho delta T -> crbty A rho1 delta1 T.
Proof.
  intros Hr Hd (k & E); exists k.
  apply (readback_ty_le k k A (cat rho k) (cat rho1 k) delta delta1 T (le_n k));
    [intros j s; apply (proj1 (Hr j k s)) | exact Hd | exact E].
Qed.

(** A [Π] type reads back from its domain's type readback and its
    family's, at the variable reflected under the successor renaming. *)
Lemma crbty_pi_of A B rho delta TA TB : cereg rho -> crbty A rho delta TA ->
  crbty B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  crbty (TPi A B) rho delta (TPi TA TB).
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

Lemma ceenv_ren_id_shift rho : cereg rho -> ceenv (cenv_ren (fun n => n) (cenv_shift dvar rho)) rho.
Proof. intros G k; eapply comp_eq_trans; [apply ceenv_ren_id | apply comp_eq_shift_dvar, G]. Qed.

Section Pi.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * The fresh variable *)

(** A derivation's left closure is equal to itself, at its relation. *)
Lemma teq_refl_l A rho delta A' rho' delta' R : cenv_mono rho -> cenv_mono rho' ->
  teq_ l U A rho delta A' rho' delta' R -> teq_ l U A rho delta A rho delta R.
Proof.
  intros M M' D.
  exact (teq_trans l U U_creg U_per _ _ _ _ _ _ _ D M M' _ _ _ _
           (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D M M')) M).
Qed.

(** A neutral reflected at equal closures is related to itself: it
    reads, at each stage, the neutral moved by the stage at the
    shifted closures. *)
Lemma creflect_rel A rho delta A' rho' delta' R e : cereg rho -> cereg rho' -> nterm e ->
  teq_ l U A rho delta A' rho' delta' R -> crefl_at l U A rho delta R ->
  R (creflect A rho delta e) (creflect A' rho' delta' e).
Proof.
  intros Gr Gr' He D RA; apply RA; [apply creg_reflect, Gr | apply creg_reflect, Gr' |].
  pose proof (teq_refl_l _ _ _ _ _ _ _ (cereg_mono _ Gr) (cereg_mono _ Gr') D) as D0.
  intros sigma; left; exists (tm_dsubst sigma e).
  split; [apply nterm_dsubst, He |]. split.
  - destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D0 Gr Gr sigma) as (R1 & D1 & _).
    exists A, (cenv_shift sigma rho), (dcomp sigma delta), R1.
    split; [apply cereg_shift, Gr | split; [exact D1 | apply rcof_refl]].
  - destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D Gr Gr' sigma) as (R1 & D1 & _).
    exists A', (cenv_shift sigma rho'), (dcomp sigma delta'), R1.
    split; [apply cereg_shift, Gr' | split; [exact D1 | apply rcof_refl]].
Qed.

(** The variable reflected at equal closures is related to itself. *)
Lemma cvar_rel A rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  teq_ l U A rho delta A' rho' delta' R -> crefl_at l U A rho delta R ->
  R (creflect A rho delta (var 0)) (creflect A' rho' delta' (var 0)).
Proof.
  intros Gr Gr'; apply creflect_rel; [exact Gr | exact Gr' |].
  split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate].
Qed.

(** * Readback, definedness and type readback at [Π] *)

Lemma crb_pi A B rho delta A' B' rho' delta' (RA : (nat -> nat) -> stage -> crel)
  (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R : cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    forall xi sigma a a', RA xi sigma a a' ->
      RB xi sigma a a' (capp (cren xi (comp_shift sigma c)) a)
        (capp (cren xi (comp_shift sigma c')) a')) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     crb_at B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
       B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta') (RB xi sigma a a')) ->
  crb_at (TPi A B) rho delta (TPi A' B') rho' delta' R.
Proof.
  intros Gr Gr' DA HR FA BB c c' Hc; apply HR in Hc as (Rc & Rc' & P).
  assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (cvar_rel _ _ _ _ _ _ _ G1 G1' (DA S dvar) (FA S dvar)) as Hx.
  destruct (BB S dvar _ _ Hx _ _ (P S dvar _ _ Hx)) as (u & Hu & Hu').
  exists (lam u); split; apply crb_lam; assumption.
Qed.

Lemma cdef_pi A rho delta A' rho' delta' (RA : (nat -> nat) -> stage -> crel)
  (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R : cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    forall xi sigma a a', RA xi sigma a a' ->
      RB xi sigma a a' (capp (cren xi (comp_shift sigma c)) a)
        (capp (cren xi (comp_shift sigma c')) a')) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma a a', RA xi sigma a a' -> cdef_at (RB xi sigma a a')) ->
  cdef_at R.
Proof.
  intros Gr Gr' DA HR FA DB c c' Hc sigma; apply HR in Hc as (Rc & _ & P).
  assert (G1 : cereg (cenv_ren S (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1' : cereg (cenv_ren S (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (cvar_rel _ _ _ _ _ _ _ G1 G1' (DA S sigma) (FA S sigma)) as Hx.
  destruct (DB S sigma _ _ Hx _ _ (P S sigma _ _ Hx) dvar) as (m & Hm).
  exists m; intros E; apply Hm.
  pose proof (proj2 Rc m sigma (dcomp dvar sigma) (seq_sym _ _ (dcomp_id_l sigma))) as H.
  rewrite E in H; simpl in H.
  unfold capp, cren, comp_shift, vren, vshift; rewrite H; destruct m; reflexivity.
Qed.

Lemma crbty_pi A B rho delta A' B' rho' delta' (RA : (nat -> nat) -> stage -> crel) :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma, crbty_at A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                      A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     crbty_at B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
       B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta')) ->
  crbty_at (TPi A B) rho delta (TPi A' B') rho' delta'.
Proof.
  intros Gr Gr' DA FA TA TB.
  assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (cvar_rel _ _ _ _ _ _ _ G1 G1' (DA S dvar) (FA S dvar)) as Hx.
  destruct (TA (fun n => n) dvar) as (TA0 & HA & HA').
  destruct (TB S dvar _ _ Hx) as (TB0 & HB & HB').
  exists (TPi TA0 TB0); split; apply crbty_pi_of; try assumption.
  - exact (crbty_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l delta) HA).
  - exact (crbty_ext _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr') (dcomp_id_l delta') HA').
Qed.

End Pi.

(** * Examples *)

(** The fresh variable reflected at [bool] reads, at the identity stage
    and with one unit of fuel, as the variable. *)
Example cvar_bool rho delta : creflect TBool rho delta (var 0) 1 dvar = RNf (var 0).
Proof. reflexivity. Qed.
