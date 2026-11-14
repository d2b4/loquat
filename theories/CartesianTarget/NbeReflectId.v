(** Reflection at identity types in C5's completeness model
    ([crefl_id]): two computations that at each stage read the same
    neutral at an identity type, or are related there, are related at
    the identity type. At each renaming and stage they are then the same
    neutral, which reads no head and so no pair, or the shifts of
    computations related at the shifted identity type, and the neutral
    clause holds by NbeIdClause.v. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following NbeReflectSum.v, its reflection at
    sums, after C4's NbeReflectSigma.v (CartesianUniverses), whose
    header gives the sources. Departure: C4 has no identity types.
    Reflection at an identity type is lazy, as at a sum, so a neutral
    there reads [RNe] and no pair; the clause of a pair's cofibration
    then holds of the shifted relation, moved to the stage it names.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeRegularRead NbeRenSumId NbeReflectSum.
From Loquat.CartesianTarget Require Export NbeIdClause.

Section Id.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c' : comp, U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * Neutrals at identity types *)

Lemma cneut_id_shift_at c sigma m A a0 a1 rho delta e : creg c ->
  c m sigma = RNe (TId A a0 a1) rho delta e -> cneut_id (comp_shift sigma c) e.
Proof.
  intros (_ & Hc) E.
  pose proof (rrel_req _ _ (Hc m _ _ (seq_sym _ _ (dcomp_id_l sigma)))) as Q; rewrite E in Q.
  destruct (req_ne_inv _ _ _ _ _ Q) as (rho' & delta' & Hd & _); exists m, A, a0, a1, rho', delta'; exact Hd.
Qed.

Lemma cneut_id_ren xi c e : cneut_id c e -> cneut_id (cren xi c) (tm_ren xi e).
Proof.
  intros (m & A & a0 & a1 & rho & delta & E); exists m, A, a0, a1, (fun n s => rd_ren xi (rho n s)), delta.
  unfold cren, vren; rewrite E; reflexivity.
Qed.

(** A computation that reads a neutral at an identity type reads it, at
    the identity stage, as a neutral. *)
Lemma cneu_id_cneut A a0 a1 rho delta c sigma e : creg c ->
  cneu l U (TId A a0 a1) rho delta c sigma e -> cneut_id (comp_shift sigma c) e.
Proof.
  intros Rc N.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TId A a0 a1) _ _) N)
    as (A1 & rho1 & delta1 & R1 & G1 & Hh & T1 & C1).
  destruct (teq_id_head l U _ _ _ _ _ _ _ _ _ T1 Hh) as (A2 & b0 & b1 & ->).
  pose proof (rcof_trans _ _ _ C1 (rcof_reflect_id _ _ _ _ _ _ (cereg_mono _ G1))) as C3.
  destruct (proj2 C3 0) as (m & L).
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho' & delta' & E & _).
  exact (cneut_id_shift_at _ _ _ _ _ _ _ _ _ Rc E).
Qed.

(** The relation of a derivation of a closure shifted by [σ] to itself,
    at a stage [s], is the relation of the premises at a stage [τ]
    that the two shifts make. *)
Lemma shifted_releq T T' rho delta rho' delta' sigma (RX RX2 : (nat -> nat) -> stage -> crel)
  xi s tau :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U T (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       T' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RX xi sigma)) ->
  (forall xi s,
     teq_ l U T (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta))
       T (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta))
       (RX2 xi s)) ->
  ceenv (cenv_shift s (cenv_shift sigma rho)) (cenv_shift tau rho) ->
  seq (dcomp s (dcomp sigma delta)) (dcomp tau delta) ->
  releq (RX2 xi s) (RX xi tau).
Proof.
  intros Gr Gr' DX DX2 Ee Sd.
  assert (G0 : cereg (cenv_ren xi (cenv_shift tau rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1 : cereg (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))))
    by (apply cereg_ren, cereg_shift, cereg_shift, Gr).
  assert (DX3 : teq_ l U T (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta)
                  T (cenv_ren xi (cenv_shift tau rho)) (dcomp tau delta) (RX2 xi s)).
  { refine (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DX2 xi s) G1 G1) _ _ _ _ G0 G0 _ _ _ _);
      first [apply ceenv_ren, Ee | exact Sd]. }
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DX3 (cereg_mono _ G0) l U _ _ _ _ (DX xi tau)
           (cereg_mono _ (cereg_ren _ _ (cereg_shift _ _ Gr'))) (fun j _ _ => releq_refl _)).
Qed.

(** * Reflection at identity types *)

Lemma crefl_id A a0 a1 rho delta A' a0' a1' rho' delta' (RA RP : (nat -> nat) -> stage -> crel) R :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma,
     teq_ l U (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta')
       (RP xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall xi sigma, id_at (RP xi sigma)
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    (forall d xi sigma cf, d = c \/ d = c' -> cidp (comp_shift sigma d) cf ->
      forall s r, sat s cf ->
      RA xi (dcomp s sigma) (cpapp (cidpath (cren xi (comp_shift (dcomp s sigma) d))) r)
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp s sigma) rho)) (dcomp (dcomp s sigma) delta))) /\
    forall d xi sigma tau m A1 b0 b1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TId A1 b0 b1) rho1 delta1 e ->
      RA xi (dcomp tau sigma) (ceval b0 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
        (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      RA xi (dcomp tau sigma) (ceval b1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
        (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
      forall e', nterm e' ->
      RA xi (dcomp tau sigma) (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e')) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  crefl_at l U (TId A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA DP HR FA c c' Rc Rc' H.
  apply HR; split; [exact Rc | split; [exact Rc' | split; [| split]]].
  - (* The clause [id_at] at each renaming and stage. *)
    intros xi sigma.
    assert (Rs : creg (cren xi (comp_shift sigma c))) by (apply creg_ren, creg_shift, Rc).
    assert (Rs' : creg (cren xi (comp_shift sigma c'))) by (apply creg_ren, creg_shift, Rc').
    destruct (H sigma) as [(e & _ & N & N') | (R2 & D2 & Q2)].
    + pose proof (cneut_id_ren xi _ _ (cneu_id_cneut _ _ _ _ _ _ _ _ Rc N)) as Ne.
      pose proof (cneut_id_ren xi _ _ (cneu_id_cneut _ _ _ _ _ _ _ _ Rc' N')) as Ne'.
      split; [exact (cstab_cneut _ _ (proj1 Rs) (cneut_id_cneut _ _ Ne)) |
              split; [exact (cstab_cneut _ _ (proj1 Rs') (cneut_id_cneut _ _ Ne')) |]].
      right; exists (tm_ren xi e); split; assumption.
    + destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & RP2 & DA2 & DP2 & HR2 & _ & _).
      apply HR2 in Q2; destruct Q2 as (_ & _ & S2 & _).
      assert (EP : releq (RP2 xi dvar) (RP xi sigma)).
      { apply (shifted_releq _ _ _ _ _ _ sigma RP RP2 xi dvar sigma Gr Gr' DP DP2);
          [apply ceenv_shift_dvar, cereg_shift, Gr | apply dcomp_id_l]. }
      pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
      pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr')) as Gx'.
      refine (id_at_ext _ _ _ _ _ (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DP xi sigma) Gx Gx'))
                (id_at_mono _ _ _ _ EP (S2 xi dvar)) _ _ Rs Rs');
        apply comp_eq_ren, comp_eq_shift_dvar, creg_shift; assumption.
  - (* The clause of a pair's cofibration. *)
    intros dd xi sigma cf Hdd Hcf s r Hs.
    assert (Rdd : creg dd) by (destruct Hdd as [-> | ->]; assumption).
    destruct (H sigma) as [(e0 & _ & N & N') | (R2 & D2 & Q2)].
    + assert (Nd : cneu l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) dd sigma e0)
        by (destruct Hdd as [-> | ->]; assumption).
      destruct (cidp_cneut _ (proj1 (creg_shift sigma _ Rdd)) cf e0 Hcf
                  (cneut_id_cneut _ _ (cneu_id_cneut _ _ _ _ _ _ _ _ Rdd Nd))).
    + destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & RP2 & DA2 & DP2 & HR2 & _ & _).
      apply HR2 in Q2; destruct Q2 as (_ & _ & _ & Cp & _).
      assert (Hdd' : comp_shift sigma dd = comp_shift sigma c \/ comp_shift sigma dd = comp_shift sigma c')
        by (destruct Hdd as [-> | ->]; tauto).
      assert (Hcf' : cidp (comp_shift dvar (comp_shift sigma dd)) cf)
        by (refine (cidp_ext _ _ _ _ Hcf); apply comp_eq_sym, comp_eq_shift_dvar, creg_shift, Rdd).
      pose proof (Cp _ xi dvar cf Hdd' Hcf' s r Hs) as P.
      assert (Ss : seq (dcomp (dcomp s dvar) sigma) (dcomp s sigma))
        by (apply dcomp_seq; [apply dcomp_id_r | apply seq_refl]).
      assert (EA : releq (RA2 xi (dcomp s dvar)) (RA xi (dcomp s sigma))).
      { apply (shifted_releq _ _ _ _ _ _ sigma RA RA2 xi (dcomp s dvar) (dcomp s sigma) Gr Gr' DA DA2).
        - eapply ceenv_trans; [exact (ceenv_shift_comp (dcomp s dvar) sigma rho Gr) |].
          apply ceenv_shift_seq; [exact Gr | exact Ss].
        - eapply seq_trans; [apply seq_sym, dcomp_assoc |].
          apply dcomp_seq; [exact Ss | apply seq_refl]. }
      apply (proj1 (EA _ _)) in P.
      pose proof (cereg_ren xi _ (cereg_shift (dcomp s sigma) _ Gr)) as Gx.
      pose proof (cereg_ren xi _ (cereg_shift (dcomp s sigma) _ Gr')) as Gx'.
      refine (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA xi (dcomp s sigma)) Gx Gx') _ _ _ _ P _ _ _ _).
      * apply comp_eq_papp, comp_eq_idpath, comp_eq_ren.
        eapply comp_eq_trans; [apply comp_eq_shift_comp, Rdd |].
        apply comp_eq_shift_seq; [exact Rdd | exact Ss].
      * apply comp_eq_eval;
          [| eapply seq_trans; [exact (seq_sym _ _ (dcomp_assoc (dcomp s dvar) sigma delta))
                               | apply dcomp_seq; [exact Ss | apply seq_refl]]].
        apply ceenv_ren; eapply ceenv_trans; [exact (ceenv_shift_comp (dcomp s dvar) sigma rho Gr) |].
        apply ceenv_shift_seq; [exact Gr | exact Ss].
      * apply creg_papp, creg_idpath, creg_ren, creg_shift, Rdd.
      * apply creg_eval, Gx.
  - (* The neutral clause. *)
    intros dd xi sigma tau m A1 b0 b1 rho1 delta1 e Hdd E.
    assert (Rdd : creg dd) by (destruct Hdd as [-> | ->]; assumption).
    destruct (H sigma) as [(e0 & _ & N & N') | (R2 & D2 & Q2)].
    + assert (Nd : cneu l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) dd sigma e0)
        by (destruct Hdd as [-> | ->]; assumption).
      exact (id_clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ Gr Gr' DA FA
               _ _ _ _ _ _ _ _ _ _ _ _ Rdd Nd E).
    + pose proof (cereg_mono _ (cereg_shift sigma _ Gr)) as Ms.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms) as (_ & Sy2 & Tr2).
      assert (Qd : R2 (comp_shift sigma dd) (comp_shift sigma dd))
        by (destruct Hdd as [-> | ->]; [exact (Tr2 _ _ _ Q2 (Sy2 _ _ Q2)) | exact (Tr2 _ _ _ (Sy2 _ _ Q2) Q2)]).
      exact (id_clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ _ Gr Gr' DA
               _ _ _ _ _ _ _ _ _ _ _ _ _ Rdd (creg_shift _ _ Rdd) D2 Qd (rcof_shift_id _ _ Rdd) E).
Qed.

End Id.

(** * Examples *)

(** Reflection at an identity type reads, with one unit of fuel, as the
    neutral at that closure. *)
Example reflect_id_one rho delta e :
  reflect 1 (TId TNat tzero tzero) rho delta e = RNe (TId TNat tzero tzero) rho delta e.
Proof. reflexivity. Qed.
