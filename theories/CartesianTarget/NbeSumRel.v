(** Derivations at sums in C5's completeness model, read by inversion,
    and the neutral clause of [teq_sum]: where a computation reads a
    neutral at a sum, reflection at either part of the sum is related to
    reflection at the neutral's part, at every later stage, from a
    derivation to the neutral's
    closure or from the clause of a computation related to itself whose
    readings are cofinal with the neutral's. The two parts are handled
    at once, as [spart b A B]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSigmaRel.v and
    NbeSigmaClause.v (CartesianUniverses), their inversions at [Σ] and
    its neutral-pair clause, whose headers give the sources. Departure:
    C4 has no sums. The clause at a sum asks of reflection at each part
    what the clause at [Σ] asks of reflection at the family, with no
    argument to carry.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import NbePerCof NbeRegularRead.
From Loquat.CartesianTarget Require Export NbeSigmaClause.

(** A part of a sum: the left one for [true], the right one for
    [false]. *)
Definition spart {X : Type} (b : bool) (x y : X) : X := if b then x else y.

Section Sum.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * Derivations at sums *)

Lemma rcof_reflect_sum A B rho delta e : cenv_mono rho ->
  rcof (fun m => reflect m (TSum A B) (cat rho m) delta e)
    (fun m => RNe (TSum A B) (cat rho m) delta e).
Proof.
  intros M; split; intros m.
  - exists m; destruct m; [exact I | apply rle_refl].
  - exists (S m); apply rle_ne; [intros k; apply M; lia | apply seq_refl].
Qed.

(** A closure equal to a sum at its head is a sum. *)
Lemma teq_sum_head A B rho delta A2 rho2 delta2 R :
  teq_ l U (TSum A B) rho delta A2 rho2 delta2 R -> lhead A2 rho2 delta2 ->
  exists A1 B1, A2 = TSum A1 B1.
Proof.
  intros H Hl; inversion H; subst.
  - eexists; eexists; reflexivity.
  - unfold lhead in Hl; congruence.
  - match goal with
    | Hc : ccodes _ |- _ =>
        destruct (proj1 Hc) as (A3 & delta3 & Hc0); destruct (Hl _ _ Hc0)
    end.
Qed.

(** A derivation between sums relates their parts, under every renaming
    and stage, and its relation is the one [teq_sum] gives. *)
Lemma teq_sum_inv A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSum A B) rho delta (TSum A1 B1) rho1 delta1 R ->
  exists RA RB : (nat -> nat) -> stage -> crel,
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A1 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RA xi sigma)) /\
    (forall xi sigma,
       teq_ l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         B1 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RB xi sigma)) /\
    releq R (fun c c' => creg c /\ creg c' /\
      (forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
         (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
      forall d xi sigma tau m A2 B2 rho2 delta2 e, d = c \/ d = c' ->
        d m sigma = RNe (TSum A2 B2) rho2 delta2 e -> forall e', nterm e' ->
        RA xi (dcomp tau sigma)
          (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
          (creflect A2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e') /\
        RB xi (dcomp tau sigma)
          (creflect B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
          (creflect B2 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e')).
Proof. intros D; inversion D; subst; eexists; eexists; split; [| split]; eassumption. Qed.

(** Either part of a derivation between sums. *)
Lemma teq_sum_part b A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSum A B) rho delta (TSum A1 B1) rho1 delta1 R ->
  exists RX : (nat -> nat) -> stage -> crel,
    forall xi sigma,
      teq_ l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
        (spart b A1 B1) (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RX xi sigma).
Proof.
  intros D; destruct (teq_sum_inv _ _ _ _ _ _ _ _ _ D) as (RA & RB & DA & DB & _).
  destruct b; [exists RA | exists RB]; assumption.
Qed.

(** The clause of a derivation between sums, at either part. *)
Lemma teq_sum_clause b A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSum A B) rho delta (TSum A1 B1) rho1 delta1 R ->
  exists RX : (nat -> nat) -> stage -> crel,
    (forall xi sigma,
       teq_ l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         (spart b A1 B1) (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RX xi sigma)) /\
    forall c c', R c c' ->
      forall d xi sigma tau m A2 B2 rho2 delta2 e, d = c \/ d = c' ->
        d m sigma = RNe (TSum A2 B2) rho2 delta2 e -> forall e', nterm e' ->
        RX xi (dcomp tau sigma)
          (creflect (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
          (creflect (spart b A2 B2) (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta2) e').
Proof.
  intros D; destruct (teq_sum_inv _ _ _ _ _ _ _ _ _ D) as (RA & RB & DA & DB & HR).
  destruct b; [exists RA | exists RB]; (split; [assumption |]);
    intros c c' Hc d xi sigma tau m A2 B2 rho2 delta2 e Hd E e' He;
    apply HR in Hc; destruct Hc as (_ & _ & _ & Q);
    destruct (Q d xi sigma tau m A2 B2 rho2 delta2 e Hd E e' He); assumption.
Qed.

(** * The neutral clause *)

Section Clause.

Variables (A B : ty) (rho : cenv) (delta : stage) (A' B' : ty) (rho' : cenv) (delta' : stage)
  (RA RB : (nat -> nat) -> stage -> crel).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DX : forall b xi sigma,
  teq_ l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    (spart b A' B') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (spart b RA RB xi sigma).
Hypothesis FX : forall b xi sigma,
  crefl_at l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (spart b RA RB xi sigma).

(** From a derivation to the neutral's closure at its head. *)
Lemma sum_clause_cneu b d sigma tau e0 m A1 B1 rho1 delta1 e xi e' :
  creg d -> cneu l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) d sigma e0 ->
  d m sigma = RNe (TSum A1 B1) rho1 delta1 e -> nterm e' ->
  spart b RA RB xi (dcomp tau sigma)
    (creflect (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
    (creflect (spart b A1 B1) (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e').
Proof.
  intros Rd N E He.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TSum A B) _ _) N)
    as (A2' & rho2 & delta2 & R2 & G2 & Hh & T2 & C2).
  destruct (teq_sum_head _ _ _ _ _ _ _ _ T2 Hh) as (A2 & B2 & ->).
  pose proof (rcof_trans _ _ _ C2 (rcof_reflect_sum _ _ _ _ _ (cereg_mono _ G2))) as C3.
  destruct (proj1 C3 m) as (m' & Hl); rewrite E in Hl.
  destruct Hl as (Heq & Hd & <- & _); injection Heq as <- <-.
  pose proof (rcof_env _ _ C3) as Hc.
  destruct (teq_sum_part b _ _ _ _ _ _ _ _ _ T2) as (RX2 & DX2).
  assert (G0 : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (DX3 : teq_ l U (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                  (spart b A1 B1) (cenv_ren xi (cenv_shift tau rho2)) (dcomp tau delta1) (RX2 xi tau)).
  { refine (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DX2 xi tau) _ _) _ _ _ _ _ _ _ _ _ _);
      first [exact G0 | apply cereg_ren, cereg_shift, cereg_shift, Gr | apply cereg_ren, cereg_shift, G2
            | apply ceenv_ren, ceenv_shift_comp, Gr | apply ceenv_refl | apply dcomp_assoc
            | apply seq_sym, dcomp_assoc | idtac].
    apply dcomp_seq; [apply seq_refl | intros i; symmetry; apply Hd]. }
  assert (Gd : cereg (cenv_ren xi (cenv_shift tau (cne_env d sigma)))) by (apply cereg_ren, cereg_shift, cereg_cne, Rd).
  assert (DX4 : teq_ l U (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                  (spart b A1 B1) (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) (RX2 xi tau)).
  { refine (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ DX3 G0 (cereg_ren _ _ (cereg_shift _ _ G2)))
              _ _ G0 _ (cenv_cof_refl _) _).
    - exact Gd.
    - apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym, Hc. }
  pose proof (cereg_mono _ G0) as M0.
  assert (M1 : cenv_mono (cenv_ren xi (cenv_shift tau (cne_env d sigma)))) by (apply cereg_mono, Gd).
  assert (M2 : cenv_mono (cenv_ren xi (cenv_shift (dcomp tau sigma) rho')))
    by (apply cereg_mono, cereg_ren, cereg_shift, Gr').
  pose proof (DX b xi (dcomp tau sigma)) as D1.
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DX4 M0 l U _ _ _ _ D1 M2 (fun j _ _ => releq_refl _)).
  apply (creflect_rel l U U_creg U_per U_ext U_shift);
    [exact G0 | exact Gd | exact He | exact DX4 |].
  intros x x' Rx Rx' Hx.
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg D1 M0 l U _ _ _ _ DX4 M1 (fun j _ _ => releq_refl _)).
  exact (FX b xi (dcomp tau sigma) x x' Rx Rx' Hx).
Qed.

(** From the clause of a computation related to itself at a derivation
    of the shifted sum to itself, whose readings at the identity stage
    are cofinal with the neutral's at its stage. *)
Lemma sum_clause_rcof b c x sigma tau R2 m A1 B1 rho1 delta1 e xi e' :
  creg c -> creg x ->
  teq_ l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta)
    (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) R2 ->
  R2 x x -> rcof (fun m => c m sigma) (fun m => x m dvar) ->
  c m sigma = RNe (TSum A1 B1) rho1 delta1 e -> nterm e' ->
  spart b RA RB xi (dcomp tau sigma)
    (creflect (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
    (creflect (spart b A1 B1) (cenv_ren xi (cenv_shift tau (cne_env c sigma))) (dcomp tau delta1) e').
Proof.
  intros Rc Rx D2 P Ac E He.
  pose proof (cereg_shift sigma _ Gr) as Gs.
  destruct (teq_sum_clause b _ _ _ _ _ _ _ _ _ D2) as (RX2 & DX2 & HC).
  destruct (proj1 Ac m) as (m' & L); rewrite E in L.
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho1' & delta1' & E' & Hd).
  pose proof (HC _ _ P x xi dvar tau m' A1 B1 rho1' delta1' e (or_introl eq_refl) E' e' He) as Q.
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
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DX2 xi (dcomp tau dvar)) G1 G1) as (Mv & X).
  destruct (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (DX2 xi (dcomp tau dvar)) G1 G1) as (_ & Y).
  assert (DX3 : teq_ l U (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                  (spart b A B) (cenv_ren xi (cenv_shift (dcomp tau dvar) (cenv_shift sigma rho)))
                  (dcomp (dcomp tau dvar) (dcomp sigma delta)) (RX2 xi (dcomp tau dvar)))
    by (apply Mv; first [exact G0 | exact G1 | exact E0 | exact SD | apply ceenv_refl
                        | apply seq_refl]).
  assert (M2 : cenv_mono (cenv_ren xi (cenv_shift (dcomp tau sigma) rho')))
    by (apply cereg_mono, cereg_ren, cereg_shift, Gr').
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DX3 (cereg_mono _ G0) l U _ _ _ _ (DX b xi (dcomp tau sigma)) M2
           (fun j _ _ => releq_refl _)).
  (* The neutral's environment moved to the cofinal one of [c]. *)
  refine (X _ _ _ _ (Y _ _ _ _ Q (ccof_refl _)
           (ccof_reflect (spart b A1 B1) _ _ _ _ e' Gx Gc
              (cenv_cof_ren _ _ _ (cenv_cof_shift _ _ _ (cenv_cof_sym _ _ (rcof_env _ _ Ac))))
              (dcomp_seq _ _ _ _ (seq_refl _) (seq_sym _ _ Hd)))
           (creg_reflect _ _ _ _ G1) (creg_reflect _ _ _ _ Gc)) _ _ _ _).
  - apply creflect_ext; [exact E0 | exact SD].
  - apply comp_eq_refl.
  - apply creg_reflect, G0.
  - apply creg_reflect, Gc.
Qed.

End Clause.

End Sum.
