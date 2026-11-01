(** Reflection in C4's completeness model at path types, from the
    endpoints (C4's Norm, part (n3d7b3c4c1), docs/plans/c4-norm.md):
    computations that at each stage read the same neutral path, or are
    related from that stage on, have related lines, given that their
    endpoints are related to the type's. Part (n3d7b3c4c2) gives the
    endpoints.

    Source: Written here, following C3's NbeGluePath.v
    (CartesianCircle), whose [crefl_path] it restates but for its
    endpoints, which C3 reads from [cend]. Departure: C3's statements
    at a type take every closure equal to it; C4's are at a derivation
    of [teq_] at a path type, from reflection at its line under every
    stage and dimension.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNePath, CartesianUniverses.NbeRbPath,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbePerShift, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeRbPi.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerExt NbePerSym NbePerShift NbeShiftLaws NbeRbPi.
From Loquat.CartesianUniverses Require Export NbeNePath NbeRbPath.

Section Path.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * Derivations at path types *)

(** A derivation between path types relates the lines and endpoints of
    related computations, at its premises. *)
Lemma teq_path_rel A a0 a1 rho delta A1 b0 b1 rho1 delta1 R :
  teq_ l U (TPath A a0 a1) rho delta (TPath A1 b0 b1) rho1 delta1 R ->
  exists (RA : stage -> dim -> crel) (RA0 RA1 : crel),
    (forall sigma r,
       teq_ l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
         A1 (cenv_shift sigma rho1) (dscons r (dcomp sigma delta1)) (RA sigma r)) /\
    teq_ l U A rho (dscons d0 delta) A1 rho1 (dscons d0 delta1) RA0 /\
    teq_ l U A rho (dscons d1 delta) A1 rho1 (dscons d1 delta1) RA1 /\
    forall c c', R c c' ->
      (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
      RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
      RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta).
Proof.
  intros D; inversion D; subst.
  match goal with H : releq R _ |- _ => rename H into HR end.
  do 3 eexists; split; [eassumption | split; [eassumption | split; [eassumption |]]].
  intros c c' Hc; apply HR in Hc; tauto.
Qed.

(** * The lines of reflected computations *)

(** A line at a stage that sends its dimension to an end [z] is the
    endpoint there: computations whose endpoints at [z] are related have
    related lines at such a stage. *)
Lemma line_end_rel A rho delta z RZ c c' sigma tau r :
  cereg rho -> creg c -> creg c' -> (forall s, dsubst s z = z) -> dsubst tau r = z ->
  teq_ l U A rho (dscons z delta) A rho (dscons z delta) RZ ->
  RZ (cpapp c z) (cpapp c' z) ->
  exists R', teq_ l U A (cenv_shift tau (cenv_shift sigma rho)) (dcomp tau (dscons r (dcomp sigma delta)))
               A (cenv_shift tau (cenv_shift sigma rho)) (dcomp tau (dscons r (dcomp sigma delta))) R' /\
    R' (comp_shift tau (cpapp (comp_shift sigma c) r)) (comp_shift tau (cpapp (comp_shift sigma c') r)).
Proof.
  intros Gr Rc Rc' Hz Er D P.
  pose proof (cereg_shift (dcomp tau sigma) _ Gr) as G1.
  pose proof (cereg_shift tau _ (cereg_shift sigma _ Gr)) as G2.
  destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D Gr Gr (dcomp tau sigma))
    as (R1 & D1 & Sh).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D1 G1 G1) as (Mv & X).
  assert (Es : seq (dcomp (dcomp tau sigma) (dscons z delta)) (dcomp tau (dscons r (dcomp sigma delta))))
    by (apply (seq_trans _ (dscons z (dcomp (dcomp tau sigma) delta)));
        [intros [| n]; [apply Hz | reflexivity] | apply seq_line, Er]).
  assert (Ee : ceenv (cenv_shift (dcomp tau sigma) rho) (cenv_shift tau (cenv_shift sigma rho)))
    by (apply ceenv_sym, ceenv_shift_comp, Gr).
  exists R1; split; [apply Mv; assumption |].
  (* The endpoint shifted to the stage is the line there. *)
  assert (Ec : forall x, creg x -> comp_eq (comp_shift (dcomp tau sigma) (cpapp x z))
                                           (comp_shift tau (cpapp (comp_shift sigma x) r))).
  { intros x Rx.
    pose proof (comp_eq_shift_papp (dcomp tau sigma) x z) as E1; rewrite Hz in E1.
    pose proof (comp_eq_shift_papp tau (comp_shift sigma x) r) as E2; rewrite Er in E2.
    exact (comp_eq_trans _ _ _ E1 (comp_eq_trans _ _ _
             (comp_eq_papp _ _ z (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Rx))) (comp_eq_sym _ _ E2))). }
  exact (X _ _ _ _ (Sh _ _ P) (Ec _ Rc) (Ec _ Rc')
           (creg_shift _ _ (creg_papp _ _ (creg_shift _ _ Rc)))
           (creg_shift _ _ (creg_papp _ _ (creg_shift _ _ Rc')))).
Qed.

(** Computations that at each stage read the same neutral path, or are
    related from that stage on, and whose endpoints are related, have
    related lines at every stage and dimension: where the stage sends
    the dimension to a variable, the lines read the neutral applied to
    it, and where it sends it to an end, they are the endpoints. *)
Lemma crefl_path_line A a0 a1 rho delta (RA : stage -> dim -> crel) (RA0 RA1 : crel) c c' :
  cereg rho -> creg c -> creg c' ->
  teq_ l U A rho (dscons d0 delta) A rho (dscons d0 delta) RA0 ->
  teq_ l U A rho (dscons d1 delta) A rho (dscons d1 delta) RA1 ->
  (forall sigma r, crefl_at l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r)) ->
  (forall sigma,
     (exists e, nterm e /\ cneu l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
                cneu l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e) \/
     exists R', teq_ l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
                  (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
                R' (comp_shift sigma c) (comp_shift sigma c')) ->
  RA0 (cpapp c d0) (cpapp c' d0) -> RA1 (cpapp c d1) (cpapp c' d1) ->
  forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r).
Proof.
  intros Gr Rc Rc' DA0 DA1 FA H P0 P1 sigma r.
  apply FA; [apply creg_papp, creg_shift, Rc | apply creg_papp, creg_shift, Rc' |].
  intros tau.
  destruct (H (dcomp tau sigma)) as [(e & _ & N & N') | (R2 & D2 & Q2)].
  - destruct (dsubst tau r) as [| | j] eqn:Er.
    + right; exact (line_end_rel _ _ _ _ _ _ _ _ _ _ Gr Rc Rc' (fun s => eq_refl) Er DA0 P0).
    + right; exact (line_end_rel _ _ _ _ _ _ _ _ _ _ Gr Rc Rc' (fun s => eq_refl) Er DA1 P1).
    + (* The lines read the neutral applied to the variable. *)
      left; exists (papp e (dvar j)).
      split; [split; [intros [He | He]; discriminate | intros [He | (? & He)]; discriminate] |].
      assert (Ee : ceenv (cenv_shift (dcomp tau sigma) rho) (cenv_shift tau (cenv_shift sigma rho)))
        by (apply ceenv_sym, ceenv_shift_comp, Gr).
      split.
      * exact (cneu_line l U U_creg U_ext A a0 a1 _ _ _ _ (comp_shift sigma c) tau r j e
                 (cereg_shift _ _ Gr) (cereg_shift _ _ (cereg_shift _ _ Gr)) (creg_shift _ _ Rc) Er Ee
                 (seq_line _ _ _ _ _ Er) N).
      * exact (cneu_line l U U_creg U_ext A a0 a1 _ _ _ _ (comp_shift sigma c') tau r j e
                 (cereg_shift _ _ Gr) (cereg_shift _ _ (cereg_shift _ _ Gr)) (creg_shift _ _ Rc') Er Ee
                 (seq_line _ _ _ _ _ Er) N').
  - (* The lines of related computations, at the identity stage after [τ ∘ σ]. *)
    right.
    destruct (teq_path_rel _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & ? & ? & DA2 & _ & _ & HP).
    pose proof (cereg_shift (dcomp tau sigma) _ Gr) as G1.
    pose proof (cereg_shift tau _ (cereg_shift sigma _ Gr)) as G2.
    pose proof (cereg_shift dvar _ G1) as G3.
    destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 dvar (dsubst tau r)) G3 G3) as (Mv & X).
    assert (Ee : ceenv (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho))
                   (cenv_shift tau (cenv_shift sigma rho)))
      by (intros k; exact (comp_eq_trans _ _ _ (ceenv_shift_dvar _ G1 k)
                             (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr) k))).
    assert (Es : seq (dscons (dsubst tau r) (dcomp dvar (dcomp (dcomp tau sigma) delta)))
                   (dcomp tau (dscons r (dcomp sigma delta))))
      by (apply (seq_trans _ (dscons (dsubst tau r) (dcomp (dcomp tau sigma) delta)));
          [apply dscons_seq, dcomp_id_l | apply seq_line, eq_refl]).
    exists (RA2 dvar (dsubst tau r)); split; [apply Mv; assumption |].
    assert (Ec : forall x, creg x ->
                   comp_eq (cpapp (comp_shift dvar (comp_shift (dcomp tau sigma) x)) (dsubst tau r))
                     (comp_shift tau (cpapp (comp_shift sigma x) r))).
    { intros y Ry.
      exact (comp_eq_trans _ _ _ (comp_eq_papp _ _ _ (comp_eq_trans _ _ _
               (comp_eq_shift_dvar _ (creg_shift _ _ Ry)) (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Ry))))
               (comp_eq_sym _ _ (comp_eq_shift_papp _ _ _))). }
    exact (X _ _ _ _ (proj1 (HP _ _ Q2) dvar (dsubst tau r)) (Ec _ Rc) (Ec _ Rc')
             (creg_shift _ _ (creg_papp _ _ (creg_shift _ _ Rc)))
             (creg_shift _ _ (creg_papp _ _ (creg_shift _ _ Rc')))).
Qed.

(** * Reflection at path types *)

(** Reflection at a path type, from reflection at its line under every
    stage and dimension, for computations whose endpoints are related
    to the type's. *)
Lemma crefl_path_ends A a0 a1 rho delta A' rho' delta' (RA : stage -> dim -> crel)
  (RA0 RA1 : crel) R :
  cereg rho -> cereg rho' ->
  teq_ l U A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
  teq_ l U A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  (forall sigma r, crefl_at l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r)) ->
  forall c c', creg c -> creg c' ->
  (forall sigma,
     (exists e, nterm e /\ cneu l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
                cneu l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e) \/
     exists R', teq_ l U (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
                  (TPath A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
                R' (comp_shift sigma c) (comp_shift sigma c')) ->
  RA0 (cpapp c d0) (ceval a0 rho delta) -> RA0 (cpapp c' d0) (ceval a0 rho delta) ->
  RA1 (cpapp c d1) (ceval a1 rho delta) -> RA1 (cpapp c' d1) (ceval a1 rho delta) ->
  R c c'.
Proof.
  intros Gr Gr' DA0 DA1 HR FA c c' Rc Rc' H E0 E0' E1 E1'.
  pose proof (cereg_mono _ Gr) as M; pose proof (cereg_mono _ Gr') as M'.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA0 M M') as (_ & Sy0 & Tr0).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA1 M M') as (_ & Sy1 & Tr1).
  apply HR; split; [exact Rc | split; [exact Rc' | split; [| tauto]]].
  exact (crefl_path_line _ _ _ _ _ _ _ _ _ _ Gr Rc Rc'
           (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M' DA0)
           (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ M M' DA1) FA H
           (Tr0 _ _ _ E0 (Sy0 _ _ E0')) (Tr1 _ _ _ E1 (Sy1 _ _ E1'))).
Qed.

End Path.

(** * Examples *)

(** Every stage fixes both ends, as [line_end_rel] asks of the end its
    stage sends the dimension to. *)
Example dsubst_ends s : dsubst s d0 = d0 /\ dsubst s d1 = d1.
Proof. split; reflexivity. Qed.
