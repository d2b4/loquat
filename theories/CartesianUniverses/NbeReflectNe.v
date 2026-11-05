(** Reflection and gluing in C4's completeness model at neutral codes
    (C4's Norm, parts (n3d7b3d2b1) and (n3d7b3d2c),
    docs/plans/c4-norm.md): at a derivation [teq_ne] between [TEl t]
    and [TEl t'], where [t] reads a neutral code at the identity stage,
    computations that at each stage read one neutral, or are related
    from that stage on, read one normal form at the stages where [t]
    reads a neutral code, and are related at a code's decoding where
    [t] reads a code; and a computation that at each stage agrees with
    one related to a fixed related computation reads its normal form
    where [t] reads a neutral code, and is glued at the decoding where
    [t] reads a code.

    Source: Written here, for C4, whose decodings C3 does not have. A
    derivation from [TEl t], where [t] reads a neutral code, to a
    closure at its head is a [teq_ne] ([teq_ne_inv]), so the neutral
    reflected there reads as a normal form; where [t] reads a code at
    a stage [σ], the code's closure is equal at every later stage to
    [TEl t] there ([teq_code_at], by [teq_shift] and NbeReflectUnfold.v's
    [teq_stages_of]), and reflection at the code's decoding applies.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeRbEl, CartesianUniverses.NbeReflectUnfold,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbeReflectU,
    CartesianUniverses.NbePerShift, CartesianUniverses.NbePerSym, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbeShiftCodes NbeReflectU NbePerShift NbePerSym.
From Loquat.CartesianUniverses Require Export NbeRbEl NbeReflectUnfold.

Section Ne.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * Derivations from a neutral code *)

(** A derivation from [TEl t], where [t] reads a neutral code at the
    identity stage, to a closure at its head is a [teq_ne]: the closure
    is a decoding of a neutral code, and related computations read one
    normal form at the identity stage. *)
Lemma teq_ne_inv t rho delta K rhoK deltaK R e : cenv_mono rho ->
  teq_ l U (TEl t) rho delta K rhoK deltaK R -> ccne (ceval t rho delta) dvar e -> lhead K rhoK deltaK ->
  (exists t2 e2, K = TEl t2 /\ ccne (ceval t2 rhoK deltaK) dvar e2) /\
  (forall x x', R x x' -> exists v, cnf x dvar v /\ cnf x' dvar v).
Proof.
  intros Hr D He Hl; inversion D; subst.
  all: try (unfold lhead in Hl; congruence).
  - destruct (proj1 H0) as (A1 & d1 & Hc).
    destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He Hc).
  - destruct (proj1 H0) as (A1 & d1 & Hc). destruct (Hl _ _ Hc).
  - destruct H0 as (e1 & e2 & _ & He2 & _).
    split; [exists t', e2; split; [reflexivity | exact He2] |].
    intros x x' P; apply H3 in P as (_ & _ & P). exact (proj1 (P dvar) (ex_intro _ e He)).
Qed.

(** A neutral read at [TEl t], where [t] reads a neutral code at the
    identity stage, is read as a normal form. *)
Lemma cneu_ne_nf t rho delta c sigma e e0 : cereg rho -> cmono c ->
  ccne (ceval t rho delta) dvar e0 -> cneu l U (TEl t) rho delta c sigma e -> cnf c sigma e.
Proof.
  intros Gr Mc He N.
  destruct (cneu_head l U _ _ _ _ _ _ (lhead_ne _ _ _ _ (cereg_mono _ Gr) He) N)
    as (A1 & rho1 & delta1 & R1 & G1 & Hh & D1 & Hc).
  destruct (teq_ne_inv _ _ _ _ _ _ _ _ (cereg_mono _ Gr) D1 He Hh) as ((t2 & e2 & -> & He2) & _).
  destruct (eval_ne_above t2 rho1 delta1 e2 G1 He2) as (m1 & E).
  destruct (proj2 Hc (S m1)) as (m' & L); rewrite reflect_el, (E _ (le_n _)) in L; simpl in L.
  exists m'; intros m'' Hm; pose proof (Mc _ _ Hm sigma) as L'; rewrite L in L'; simpl in L'.
  rewrite L'; reflexivity.
Qed.

(** Where [t] reads a code at [σ], the code's closure at each later
    stage [τ] is equal to [TEl t] at [τ ∘ σ]. *)
Lemma teq_code_at t rho delta t' rho' delta' R sigma A1 delta1 tau : cereg rho -> cereg rho' ->
  teq_ l U (TEl t) rho delta (TEl t') rho' delta' R -> ccode (ceval t rho delta) sigma A1 delta1 ->
  exists R0, teq_ l U A1 (cenv_shift tau (ccode_env (ceval t rho delta) sigma)) (dcomp tau delta1)
               (TEl t) (cenv_shift (dcomp tau sigma) rho) (dcomp (dcomp tau sigma) delta) R0.
Proof.
  intros Gr Gr' D Hc.
  pose proof (creg_eval t _ delta Gr) as Ct.
  destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D Gr Gr' sigma) as (Rs & Ds & _).
  destruct (ccode_stage_seq _ _ _ _ _ Ct (seq_sym _ _ (dcomp_id_l sigma)) Hc) as (d1 & Hc1 & S1).
  destruct (ccode_shift_r t rho delta sigma dvar _ _ Gr Hc1) as (d0 & Hc0 & S0).
  pose proof (teq_el_l_inv l U _ _ _ _ _ _ _ _ _ (cereg_mono _ (cereg_shift sigma _ Gr)) Hc0 Ds) as P.
  pose proof (cereg_code _ dvar (creg_eval t _ (dcomp sigma delta) (cereg_shift sigma _ Gr))) as G0.
  destruct (teq_stages_of l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ _
              (cereg_shift sigma _ Gr) G0 (cereg_shift sigma _ Gr') Ds P tau) as (R0 & D0).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D0
              (cereg_mono _ (cereg_shift tau _ (cereg_shift sigma _ Gr)))
              (cereg_mono _ (cereg_shift tau _ G0))) as (D1 & _).
  exists R0; refine (teq_mv l U U_creg U_ext _ _ _ _ _ _ _ _ _ _ _ D1 _ _ _ _ _ _ _ _).
  all: first [apply cereg_shift; first [exact G0 | exact Gr | apply cereg_shift, Gr | apply cereg_code, Ct]
    | apply ceenv_shift, (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_code_shift t rho delta sigma dvar Gr))),
        ceenv_code_seq, dcomp_id_l; exact Ct
    | exact (dcomp_seq _ _ _ _ (seq_refl tau) (seq_sym _ _ (seq_trans _ _ _ S1 S0)))
    | exact (ceenv_shift_comp tau sigma rho Gr)
    | exact (seq_sym _ _ (dcomp_assoc tau sigma delta))].
Qed.

(** * Reflection at a neutral code *)

(** At [teq_ne], from reflection at the decodings of the codes [t]
    reads. *)
Lemma crefl_ne t rho delta t' rho' delta' (Rs : stage -> crel) R : cereg rho -> cereg rho' ->
  teq_ l U (TEl t) rho delta (TEl t') rho' delta' R ->
  releq R (fun c c' => creg c /\ creg c' /\ forall sigma,
    ((exists e, ccne (ceval t rho delta) sigma e) -> exists x, cnf c sigma x /\ cnf c' sigma x) /\
    ((exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1) ->
       Rs sigma (comp_shift sigma c) (comp_shift sigma c'))) ->
  (forall sigma A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 ->
     crefl_at l U A1 (ccode_env (ceval t rho delta) sigma) delta1 (Rs sigma)) ->
  crefl_at l U (TEl t) rho delta R.
Proof.
  intros Gr Gr' D HR IH c c' Rc Rc' P; apply HR; split; [exact Rc | split; [exact Rc' |]].
  intros sigma; split.
  - intros (e0 & He0).
    pose proof (cereg_shift sigma _ Gr) as Gs.
    assert (Hs : ccne (ceval t (cenv_shift sigma rho) (dcomp sigma delta)) dvar e0).
    { apply (proj2 (ccne_shift t rho delta sigma dvar e0 Gr)).
      exact (ccne_seq _ _ _ _ (creg_eval t _ delta Gr) (seq_sym _ _ (dcomp_id_l sigma)) He0). }
    destruct (P sigma) as [(e & _ & N & N') | (R' & D' & H')].
    + exists e; split; [exact (cneu_ne_nf _ _ _ _ _ _ _ Gs (proj1 Rc) Hs N)
                       | exact (cneu_ne_nf _ _ _ _ _ _ _ Gs (proj1 Rc') Hs N')].
    + destruct (teq_ne_inv _ _ _ _ _ _ _ _ (cereg_mono _ Gs) D' Hs
                  (lhead_ne _ _ _ _ (cereg_mono _ Gs) Hs)) as (_ & H).
      destruct (H _ _ H') as (v & Hv & Hv').
      exists v; split; apply cnf_unshift; assumption.
  - intros (A1 & delta1 & Hc).
    apply (IH _ _ _ Hc); [apply creg_shift, Rc | apply creg_shift, Rc' |]; intros tau.
    destruct (teq_code_at _ _ _ _ _ _ _ _ _ _ tau Gr Gr' D Hc) as (R0 & D0).
    pose proof (cereg_shift tau _ (cereg_code _ sigma (creg_eval t _ delta Gr))) as G1.
    pose proof (cereg_shift (dcomp tau sigma) _ Gr) as G2.
    destruct (P (dcomp tau sigma)) as [(e & Ne & N & N') | (R' & D' & H')].
    + left; exists e; split; [exact Ne | split];
        [exact (cneu_conv l U U_creg U_per _ _ _ _ _ _ _ _ _ _ G1 G2 D0 N)
        | exact (cneu_conv l U U_creg U_per _ _ _ _ _ _ _ _ _ _ G1 G2 D0 N')].
    + right; exists R0.
      destruct (teq_self_conv l U U_creg U_per _ _ _ _ _ _ _ _ _ _ G1 G2 D0 D' H') as (D1 & P1).
      split; [exact D1 |].
      refine (teq_cext l U U_creg U_ext _ _ _ _ _ _ _ D1 G1 G1 _ _ _ _ P1 _ _ _ _).
      all: first [apply comp_eq_sym, comp_eq_shift_comp; assumption
                 | apply creg_shift, creg_shift; assumption].
Qed.

(** * Gluing at a neutral code *)

(** At [teq_ne], from gluing at the decodings of the codes [t] reads:
    where [t] reads a neutral code, a computation that agrees with one
    related to [d] reads [d]'s normal form. *)
Lemma cglue_ne t rho delta t' rho' delta' (Rs : stage -> crel) R : cereg rho -> cereg rho' ->
  teq_ l U (TEl t) rho delta (TEl t') rho' delta' R ->
  releq R (fun c c' => creg c /\ creg c' /\ forall sigma,
    ((exists e, ccne (ceval t rho delta) sigma e) -> exists x, cnf c sigma x /\ cnf c' sigma x) /\
    ((exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1) ->
       Rs sigma (comp_shift sigma c) (comp_shift sigma c'))) ->
  (forall sigma A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 ->
     cglue_at l U A1 (ccode_env (ceval t rho delta) sigma) delta1 (Rs sigma)) ->
  cglue_at l U (TEl t) rho delta R.
Proof.
  intros Gr Gr' D HR IH c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Pd).
  apply HR; split; [exact Rc | split; [exact Rd |]].
  intros sigma; split.
  - intros (e0 & He0).
    pose proof (cereg_shift sigma _ Gr) as Gs.
    assert (Hs : ccne (ceval t (cenv_shift sigma rho) (dcomp sigma delta)) dvar e0).
    { apply (proj2 (ccne_shift t rho delta sigma dvar e0 Gr)).
      exact (ccne_seq _ _ _ _ (creg_eval t _ delta Gr) (seq_sym _ _ (dcomp_id_l sigma)) He0). }
    destruct (proj1 (Pd sigma) (ex_intro _ e0 He0)) as (v & Hv & _).
    exists v; split; [| exact Hv].
    destruct (H sigma) as (x & R' & D' & Px & Ax).
    destruct (teq_ne_inv _ _ _ _ _ _ _ _ (cereg_mono _ Gs) D' Hs
                (lhead_ne _ _ _ _ (cereg_mono _ Gs) Hs)) as (_ & Q).
    destruct (Q _ _ Px) as (w & Hw & Hw').
    rewrite <- (cnf_unique _ _ _ _ (cnf_unshift _ _ _ Rd Hw') Hv).
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D' _ _ Px) as (Rx & _).
    destruct Ax as [Ax | (e & N & Nx)].
    + exact (cnf_below _ _ _ _ _ (proj1 Rc) (proj2 Ax) Hw).
    + rewrite (cnf_unique _ _ _ _ Hw (cneu_ne_nf _ _ _ _ _ _ _ Gs (proj1 Rx) Hs Nx)).
      exact (cneu_ne_nf _ _ _ _ _ _ _ Gs (proj1 Rc) Hs N).
  - intros (A1 & delta1 & Hc).
    apply (IH _ _ _ Hc); [apply creg_shift, Rc | exact (proj2 (Pd sigma) (ex_intro _ A1 (ex_intro _ delta1 Hc))) |].
    intros tau.
    destruct (teq_code_at _ _ _ _ _ _ _ _ _ _ tau Gr Gr' D Hc) as (R0 & D0).
    pose proof (cereg_shift tau _ (cereg_code _ sigma (creg_eval t _ delta Gr))) as G1.
    pose proof (cereg_shift (dcomp tau sigma) _ Gr) as G2.
    destruct (H (dcomp tau sigma)) as (x & R' & D' & Px & Ax).
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D' _ _ Px) as (Rx & _).
    destruct (teq_self_conv l U U_creg U_per _ _ _ _ _ _ _ _ _ _ G1 G2 D0 D' Px) as (D1 & P1).
    exists x, R0; split; [exact D1 | split].
    + refine (teq_cext l U U_creg U_ext _ _ _ _ _ _ _ D1 G1 G1 _ _ _ _ P1 _ _ _ _).
      all: first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_shift_comp; assumption
                 | exact Rx | apply creg_shift, creg_shift; assumption].
    + exact (cagree_conv l U U_creg U_per _ _ _ _ _ _ _ _ _ _ G1 G2 D0 Ax).
Qed.

End Ne.
