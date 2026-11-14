(** The neutral clause of [teq_id] in C5's completeness model: where a
    computation reads a neutral at an identity type, the ends the
    neutral's closure evaluates are related to the type's own at its
    underlying type, and so is reflection there, at every later stage,
    from a derivation to the neutral's closure or from the clause of a
    computation related to itself whose readings are cofinal with the
    neutral's. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following NbeSumRel.v, its neutral clause at
    sums, after C4's NbeSigmaClause.v (CartesianUniverses), whose header
    gives the sources. Departure: C4 has no identity types. The clause
    at an identity type asks of reflection at the underlying type what
    the clause at a sum asks at either part, and relates the ends as
    C4's clause at a path type does.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeRegularRead NbeCofSumId.
From Loquat.CartesianTarget Require Export NbeIdRel.

Section Id.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * The neutral clause *)

Section Clause.

Variables (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) (RA : (nat -> nat) -> stage -> crel).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DA : forall xi sigma,
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma).
Hypothesis FA : forall xi sigma,
  crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma).

(** The ends and reflection, related at a derivation of the underlying
    type at the identity stage, move to [RA ξ σ]. *)
Lemma id_clause_move A1 rho1 delta1 R1 xi sigma b0 b1 :
  cereg rho1 ->
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) A1 rho1 delta1 R1 ->
  R1 (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) (ceval b0 rho1 delta1) ->
  R1 (ceval a1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) (ceval b1 rho1 delta1) ->
  RA xi sigma (ceval b0 rho1 delta1)
    (ceval a0 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
  RA xi sigma (ceval b1 rho1 delta1)
    (ceval a1 (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)) /\
  forall e', nterm e' ->
  RA xi sigma (creflect A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) e')
    (creflect A1 rho1 delta1 e').
Proof.
  intros G1 D1 E0 E1.
  assert (G0 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  pose proof (cereg_mono _ G0) as M0.
  assert (M2 : cenv_mono (cenv_ren xi (cenv_shift sigma rho')))
    by (apply cereg_mono, cereg_ren, cereg_shift, Gr').
  pose proof (teq_irrel l U _ _ _ _ _ _ _ U_creg D1 M0 l U _ _ _ _ (DA xi sigma) M2
                (fun j _ _ => releq_refl _)) as Q.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA xi sigma) M0 M2) as (_ & Sy & _).
  split; [| split].
  - apply Sy, (proj1 (Q _ _)), E0.
  - apply Sy, (proj1 (Q _ _)), E1.
  - intros e' He; apply (proj1 (Q _ _)).
    apply (creflect_rel l U U_creg U_per U_ext U_shift); [exact G0 | exact G1 | exact He | exact D1 |].
    intros x x' Rx Rx' Hx.
    apply (teq_irrel l U _ _ _ _ _ _ _ U_creg (DA xi sigma) M0 l U _ _ _ _ D1 (cereg_mono _ G1)
             (fun j _ _ => releq_refl _)).
    exact (FA xi sigma x x' Rx Rx' Hx).
Qed.

(** From a derivation to the neutral's closure at its head, at every
    later stage. *)
Lemma id_clause_cneu d sigma tau e0 m A1 b0 b1 rho1 delta1 e xi :
  creg d -> cneu l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) d sigma e0 ->
  d m sigma = RNe (TId A1 b0 b1) rho1 delta1 e ->
  RA xi (dcomp tau sigma) (ceval b0 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
    (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
  RA xi (dcomp tau sigma) (ceval b1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))
    (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
  forall e', nterm e' ->
  RA xi (dcomp tau sigma)
    (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
    (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e').
Proof.
  intros Rd N E.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TId A a0 a1) _ _) N)
    as (A2' & rho2 & delta2 & R2 & G2 & Hh & T2 & C2).
  destruct (teq_id_head l U _ _ _ _ _ _ _ _ _ T2 Hh) as (A2 & c0 & c1 & ->).
  pose proof (rcof_trans _ _ _ C2 (rcof_reflect_id _ _ _ _ _ _ (cereg_mono _ G2))) as C3.
  destruct (proj1 C3 m) as (m' & Hl); rewrite E in Hl.
  destruct Hl as (Heq & Hd & <- & _); injection Heq as <- <- <-.
  pose proof (rcof_env _ _ C3) as Hc.
  destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ T2) as (RA2 & RP2 & DA2 & _ & _ & E0 & E1).
  assert (G0 : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1 : cereg (cenv_ren xi (cenv_shift tau (cenv_shift sigma rho))))
    by (apply cereg_ren, cereg_shift, cereg_shift, Gr).
  assert (G2' : cereg (cenv_ren xi (cenv_shift tau rho2))) by (apply cereg_ren, cereg_shift, G2).
  assert (Gc : cereg (cenv_ren xi (cenv_shift tau (cne_env d sigma))))
    by (apply cereg_ren, cereg_shift, cereg_cne, Rd).
  assert (Sd : seq (dcomp tau delta2) (dcomp tau delta1))
    by (apply dcomp_seq; [apply seq_refl | intros i; symmetry; apply Hd]).
  assert (ES : ceenv (cenv_ren xi (cenv_shift tau (cenv_shift sigma rho)))
                     (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
    by (apply ceenv_ren, ceenv_shift_comp, Gr).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 xi tau) G1 G2') as (Mv & X).
  destruct (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (DA2 xi tau) G1 G2') as (_ & Y).
  assert (DA3 : teq_ l U A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                  A1 (cenv_ren xi (cenv_shift tau rho2)) (dcomp tau delta1) (RA2 xi tau)).
  { apply Mv; first [exact G0 | exact G2' | exact ES | apply ceenv_refl | apply dcomp_assoc
                    | apply seq_sym, dcomp_assoc | exact Sd]. }
  assert (DA4 : teq_ l U A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                  A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) (RA2 xi tau)).
  { refine (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ DA3 G0 G2')
              _ _ G0 Gc (cenv_cof_refl _) _).
    apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym, Hc. }
  (* The ends, moved to the neutral's environment. *)
  assert (Me : forall t u,
    RA2 xi tau (ceval t (cenv_ren xi (cenv_shift tau (cenv_shift sigma rho))) (dcomp tau (dcomp sigma delta)))
      (ceval u (cenv_ren xi (cenv_shift tau rho2)) (dcomp tau delta2)) ->
    RA2 xi tau (ceval t (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta))
      (ceval u (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1))).
  { intros t u Q.
    refine (Y _ _ _ _ (X _ _ _ _ Q _ _ (creg_eval _ _ _ G0) (creg_eval _ _ _ G2'))
              (ccof_refl _) _ (creg_eval _ _ _ G0) (creg_eval _ _ _ Gc)).
    - apply comp_eq_eval; [exact ES | first [apply dcomp_assoc | apply seq_sym, dcomp_assoc]].
    - apply comp_eq_eval; [apply ceenv_refl | exact Sd].
    - apply ccof_eval_seq; [exact G2' | exact Gc | apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym, Hc
                           | apply seq_refl]. }
  exact (id_clause_move _ _ _ _ xi (dcomp tau sigma) _ _ Gc DA4 (Me _ _ (E0 xi tau)) (Me _ _ (E1 xi tau))).
Qed.

(** From the clause of a computation related to itself at a derivation
    of the shifted identity type to itself, whose readings at the
    identity stage are cofinal with the neutral's at its stage, at every
    later stage. *)
Lemma id_clause_rcof c x sigma tau R2 m A1 b0 b1 rho1 delta1 e xi :
  creg c -> creg x ->
  teq_ l U (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta)
    (TId A a0 a1) (cenv_shift sigma rho) (dcomp sigma delta) R2 ->
  R2 x x -> rcof (fun m => c m sigma) (fun m => x m dvar) ->
  c m sigma = RNe (TId A1 b0 b1) rho1 delta1 e ->
  RA xi (dcomp tau sigma) (ceval b0 (cenv_ren xi (cenv_shift tau (cne_env c sigma))) (dcomp tau delta1))
    (ceval a0 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
  RA xi (dcomp tau sigma) (ceval b1 (cenv_ren xi (cenv_shift tau (cne_env c sigma))) (dcomp tau delta1))
    (ceval a1 (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)) /\
  forall e', nterm e' ->
  RA xi (dcomp tau sigma)
    (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
    (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env c sigma))) (dcomp tau delta1) e').
Proof.
  intros Rc Rx D2 P Ac E.
  pose proof (cereg_shift sigma _ Gr) as Gs.
  destruct (teq_id_inv l U _ _ _ _ _ _ _ _ _ _ _ D2) as (RA2 & RP2 & DA2 & _ & HR & _ & _).
  apply HR in P; destruct P as (_ & _ & _ & _ & HC).
  destruct (proj1 Ac m) as (m' & L); rewrite E in L.
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho1' & delta1' & E' & Hd).
  destruct (HC x xi dvar tau m' A1 b0 b1 rho1' delta1' e (or_introl eq_refl) E') as (N0 & N1 & Nr).
  assert (G0 : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1 : cereg (cenv_ren xi (cenv_shift (dcomp tau dvar) (cenv_shift sigma rho))))
    by (apply cereg_ren, cereg_shift, Gs).
  assert (Gc : cereg (cenv_ren xi (cenv_shift tau (cne_env c sigma))))
    by (apply cereg_ren, cereg_shift, cereg_cne, Rc).
  assert (Gx : cereg (cenv_ren xi (cenv_shift tau (cne_env x dvar))))
    by (apply cereg_ren, cereg_shift, cereg_cne, Rx).
  assert (S0 : seq (dcomp (dcomp tau dvar) sigma) (dcomp tau sigma))
    by (apply dcomp_seq; [apply dcomp_id_r | apply seq_refl]).
  assert (E0 : ceenv (cenv_ren xi (cenv_shift (dcomp tau dvar) (cenv_shift sigma rho)))
                     (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))).
  { apply ceenv_ren; intros k; eapply comp_eq_trans; [apply ceenv_shift_comp, Gr |].
    apply comp_eq_shift_seq; [apply Gr | exact S0]. }
  assert (SD : seq (dcomp (dcomp tau dvar) (dcomp sigma delta)) (dcomp (dcomp tau sigma) delta))
    by (eapply seq_trans; [apply seq_sym, dcomp_assoc | apply dcomp_seq; [exact S0 | apply seq_refl]]).
  assert (Cx : cenv_cof (cenv_ren xi (cenv_shift tau (cne_env x dvar)))
                        (cenv_ren xi (cenv_shift tau (cne_env c sigma))))
    by (apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym, (rcof_env _ _ Ac)).
  assert (Hd' : seq (dcomp tau delta1') (dcomp tau delta1))
    by (apply dcomp_seq; [apply seq_refl | apply seq_sym, Hd]).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 xi (dcomp tau dvar)) G1 G1) as (Mv & X).
  destruct (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (DA2 xi (dcomp tau dvar)) G1 G1) as (_ & Y).
  assert (DA3 : teq_ l U A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                  A (cenv_ren xi (cenv_shift (dcomp tau dvar) (cenv_shift sigma rho)))
                  (dcomp (dcomp tau dvar) (dcomp sigma delta)) (RA2 xi (dcomp tau dvar)))
    by (apply Mv; first [exact G0 | exact G1 | exact E0 | exact SD | apply ceenv_refl
                        | apply seq_refl]).
  assert (M2 : cenv_mono (cenv_ren xi (cenv_shift (dcomp tau sigma) rho')))
    by (apply cereg_mono, cereg_ren, cereg_shift, Gr').
  pose proof (teq_irrel l U _ _ _ _ _ _ _ U_creg DA3 (cereg_mono _ G0) l U _ _ _ _ (DA xi (dcomp tau sigma)) M2
                (fun j _ _ => releq_refl _)) as Q.
  (* The ends, moved to the neutral's environment of [c]. *)
  assert (Me : forall t u,
    RA2 xi (dcomp tau dvar) (ceval u (cenv_ren xi (cenv_shift tau (cne_env x dvar))) (dcomp tau delta1'))
      (ceval t (cenv_ren xi (cenv_shift (dcomp tau dvar) (cenv_shift sigma rho)))
         (dcomp (dcomp tau dvar) (dcomp sigma delta))) ->
    RA xi (dcomp tau sigma) (ceval u (cenv_ren xi (cenv_shift tau (cne_env c sigma))) (dcomp tau delta1))
      (ceval t (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta))).
  { intros t u N; apply (proj1 (Q _ _)).
    refine (X _ _ _ _ (Y _ _ _ _ N (ccof_eval_seq _ _ _ _ _ Gx Gc Cx Hd') (ccof_refl _)
                         (creg_eval _ _ _ Gc) (creg_eval _ _ _ G1)) (comp_eq_refl _) _
              (creg_eval _ _ _ Gc) (creg_eval _ _ _ G0)).
    apply comp_eq_eval; [exact E0 | exact SD]. }
  split; [exact (Me _ _ N0) | split; [exact (Me _ _ N1) |]].
  intros e' He; apply (proj1 (Q _ _)).
  refine (X _ _ _ _ (Y _ _ _ _ (Nr e' He) (ccof_refl _)
           (ccof_reflect A1 _ _ _ _ e' Gx Gc Cx Hd')
           (creg_reflect _ _ _ _ G1) (creg_reflect _ _ _ _ Gc)) _ _ _ _).
  - apply creflect_ext; [exact E0 | exact SD].
  - apply comp_eq_refl.
  - apply creg_reflect, G0.
  - apply creg_reflect, Gc.
Qed.

End Clause.

End Id.
