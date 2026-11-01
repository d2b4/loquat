(** The conjunct of [teq_sigma] on second projections at related first
    projections ([csnd_at]) in C4's completeness model (C4's Norm,
    parts (n3d7b3c4c2b1) and (n3d7b3c4c2b2a), docs/plans/c4-norm.md):
    a derivation of [Σ] to itself relates a computation's second
    projections at an argument and at its own first projection
    ([teq_sigma_snd_at_self]), and so does the shifted [Σ] type at a
    computation that reads a neutral pair ([snd_at_cneu]) or that is
    related to itself ([snd_at_rel]), from the conjunct at the identity
    stage ([snd_at_close]).

    Source: Written here, following NbeReflectPi.v's [crefl_pi] cases
    and [teq_pi_self]; C3's relation at Σ asks no conjunct on second
    projections at related first projections (decision of 2026-11-01
    on what [cagree] asks), so these lemmas have no counterpart in C3.
    Moved from NbeSigmaClause.v by the fix of the coherence defect
    recorded on 2026-11-01.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSigmaClause, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbeShiftLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerExt NbeShiftLaws.
From Loquat.CartesianUniverses Require Export NbeSigmaClause.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).

(** * The conjunct at the identity stage *)

(** The conjunct of a derivation of [Σ] to itself, with conjuncts [DB]
    and [HS] as [teq_sigma_snd_at] gives them, at the identity stage
    and an argument [a] related to itself and to the first projection
    of [ξ x]: the second projections of [ξ x] at [a] and at its first
    projection, moved to equal computations, are related by a
    derivation at the family's instance at [a], moved to an equal
    closure. *)
Lemma snd_at_close B rho delta R RA RB x xi a rho0 delta0 y y' :
  (forall xi sigma a a', RA xi sigma a a' ->
     teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
       B (ccons a' (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  (forall c c', R c c' ->
     forall d xi sigma a, d = c \/ d = c' ->
       RA xi sigma a (cfst (cren xi (comp_shift sigma d))) ->
       RB xi sigma a (cfst (cren xi (comp_shift sigma d)))
         (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d)))) ->
  R x x -> RA xi dvar a a -> RA xi dvar a (cfst (cren xi (comp_shift dvar x))) ->
  cereg (ccons a (cenv_ren xi (cenv_shift dvar rho))) -> cereg rho0 ->
  ceenv (ccons a (cenv_ren xi (cenv_shift dvar rho))) rho0 -> seq (dcomp dvar delta) delta0 ->
  comp_eq (csnd_at (cren xi (comp_shift dvar x)) a) y ->
  comp_eq (csnd (cren xi (comp_shift dvar x))) y' -> creg y -> creg y' ->
  exists R', teq_ l U B rho0 delta0 B rho0 delta0 R' /\ R' y y'.
Proof.
  intros DB HS P Haa Hax G G0 E S Ey Ey' Ry Ry'.
  pose proof (HS _ _ P x xi dvar a (or_introl eq_refl) Hax) as Q.
  pose proof (cereg_mono _ G) as M.
  pose proof (proj1 (teq_irrel l U _ _ _ _ _ _ _ U_creg (DB _ _ _ _ Hax) M l U _ _ _ _ (DB _ _ _ _ Haa) M
                       (fun j _ _ => releq_refl _) _ _) Q) as Q'.
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB _ _ _ _ Haa) G G) as (Mv & X).
  exists (RB xi dvar a a); split; [apply Mv; assumption | exact (X _ _ _ _ Q' Ey Ey' Ry Ry')].
Qed.

(** * At a closure *)

(** A derivation at [Σ] from a closure to itself gives one at the
    family's instance at an argument [a] related to itself and to the
    first projection of a computation [x] related to itself, whose
    relation relates [x]'s second projections at [a] and at its own
    first projection. *)
Lemma teq_sigma_snd_at_self A B rho delta R x a : cereg rho -> creg x ->
  teq_ l U (TSigma A B) rho delta (TSigma A B) rho delta R -> R x x ->
  (forall Y rY dY RY, teq_ l U A rho delta Y rY dY RY -> cenv_mono rY -> RY a a) ->
  (forall Y rY dY RY, teq_ l U A rho delta Y rY dY RY -> cenv_mono rY -> RY a (cfst x)) ->
  exists R', teq_ l U B (ccons a rho) delta B (ccons a rho) delta R' /\ R' (csnd_at x a) (csnd x).
Proof.
  intros Gr Rx D P Haa Hax.
  destruct (teq_sigma_snd_at l U _ _ _ _ _ _ _ _ _ D) as (RA3 & RB3 & DA3 & DB3 & HS).
  assert (RX : creg (cren (fun n => n) (comp_shift dvar x))) by (apply creg_ren, creg_shift, Rx).
  assert (EX : comp_eq (cren (fun n => n) (comp_shift dvar x)) x)
    by (intros m s; eapply req_trans; [apply rd_ren_id | apply (comp_eq_shift_dvar _ Rx)]).
  pose proof (ceenv_ren_id_shift _ Gr) as E0.
  assert (G1 : cereg (cenv_ren (fun n => n) (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  pose proof (cereg_mono _ G1) as M1.
  assert (DA4 : teq_ l U A rho delta A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
                  (RA3 (fun n => n) dvar)).
  { apply (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA3 (fun n => n) dvar) G1 G1));
      first [exact Gr | exact G1 | exact E0 | apply dcomp_id_l | apply ceenv_refl | apply seq_refl]. }
  pose proof (Haa _ _ _ _ DA4 M1) as Haa3.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ DA4 _ _ Haa3) as (Ra & _).
  pose proof (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DA4 Gr G1) _ _ _ _ (Hax _ _ _ _ DA4 M1)
                (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_fst _ _ EX)) Ra (creg_fst _ RX)) as Ha3.
  refine (snd_at_close _ _ _ _ _ _ _ _ _ _ _ _ _ DB3 HS P Haa3 Ha3 _ _ _ _ _ _ _ _).
  - apply cereg_ccons; assumption.
  - apply cereg_ccons; assumption.
  - apply ceenv_ccons; [apply comp_eq_refl | exact E0].
  - apply dcomp_id_l.
  - apply comp_eq_snd_at; [exact EX | apply comp_eq_refl].
  - apply comp_eq_snd, EX.
  - apply creg_snd_at; [exact Rx | exact Ra].
  - apply creg_snd, Rx.
Qed.

(** * At the shifted [Σ] type *)

Section Clause.

Variables (A B : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv) (delta' : stage)
  (RA : (nat -> nat) -> stage -> crel).

Hypothesis Gr : cereg rho.
Hypothesis DA : forall xi sigma,
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma).

(** A computation that reads, at [τ ∘ σ], a neutral pair at a closure
    equal to the shifted [Σ]: renamed by [ξ] after [σ], its second
    projection at [b] reads at [τ] the renamed neutral's second
    projection, at the family's instance at any [a] with [τ a] related
    to [τ b]. *)
Lemma snd_at_cneu sigma tau d e xi a b :
  creg d -> creg b -> RA xi (dcomp tau sigma) (comp_shift tau a) (comp_shift tau b) ->
  cneu l U (TSigma A B) (cenv_shift (dcomp tau sigma) rho) (dcomp (dcomp tau sigma) delta) d
    (dcomp tau sigma) e ->
  cneu l U B (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
    (dcomp (dcomp tau sigma) delta) (csnd_at (cren xi (comp_shift sigma d)) b) tau (snd (tm_ren xi e)).
Proof.
  intros Rd Rb Hab N.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TSigma A B) _ _) N)
    as (A2' & rho1 & delta1 & R1 & G1 & Hh & T1 & C1).
  destruct (teq_sigma_head l U _ _ _ _ _ _ _ _ T1 Hh) as (A1 & B1 & ->).
  pose proof (rcof_trans _ _ _ C1 (rcof_reflect_sigma _ _ _ _ _ (cereg_mono _ G1))) as C.
  pose proof (cereg_shift (dcomp tau sigma) _ Gr) as Gs.
  destruct (teq_sigma_fam l U _ _ _ _ _ _ _ _ _ T1) as (RA2 & RB2 & DA2 & DB2).
  pose proof (clause_arg l U U_creg U_ext A rho delta A' rho' delta' RA Gr DA _ _ _ _ _ _ _ _ Hab DA2 G1) as Hb2.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi (dcomp tau sigma)) _ _ Hab) as (Ra & Rb').
  assert (DB3 : teq_ l U B (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                  (dcomp (dcomp tau sigma) delta)
                  B1 (ccons (comp_shift tau b) (cenv_ren xi rho1)) delta1
                  (RB2 xi dvar (comp_shift tau a) (comp_shift tau b))).
  { apply (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 xi dvar _ _ Hb2)
             (cereg_ccons _ _ Ra (cereg_ren _ _ (cereg_shift _ _ Gs)))
             (cereg_ccons _ _ Rb' (cereg_ren _ _ (cereg_shift _ _ G1)))));
      first [apply cereg_ccons; [exact Ra | apply cereg_ren, Gs]
            | apply cereg_ccons; [exact Rb' | apply cereg_ren, G1]
            | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar; assumption]
            | apply dcomp_id_l]. }
  exact (cneu_csnd_at l U B _ _ (cren xi (comp_shift sigma d)) b tau A1 B1 (cenv_ren xi rho1) delta1
           (tm_ren xi e) _ _ (creg_ren _ _ (creg_shift _ _ Rd)) Rb (cereg_ren _ _ G1) (rcof_ren xi _ _ C) DB3).
Qed.

(** A computation related to itself, at [τ ∘ σ], by a derivation of the
    shifted [Σ] type to itself: renamed by [ξ] after [σ], its second
    projections at [a] and at its first projection are related at [τ]
    by a derivation at the family's instance at [τ a], when [τ a] is
    related to itself and to [τ] of that first projection. *)
Lemma snd_at_rel sigma tau d R2 xi a :
  creg d -> creg a ->
  teq_ l U (TSigma A B) (cenv_shift (dcomp tau sigma) rho) (dcomp (dcomp tau sigma) delta)
    (TSigma A B) (cenv_shift (dcomp tau sigma) rho) (dcomp (dcomp tau sigma) delta) R2 ->
  R2 (comp_shift (dcomp tau sigma) d) (comp_shift (dcomp tau sigma) d) ->
  RA xi (dcomp tau sigma) (comp_shift tau a) (comp_shift tau a) ->
  RA xi (dcomp tau sigma) (comp_shift tau a) (comp_shift tau (cfst (cren xi (comp_shift sigma d)))) ->
  exists R', teq_ l U B (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
      (dcomp (dcomp tau sigma) delta)
      B (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
      (dcomp (dcomp tau sigma) delta) R' /\
    R' (comp_shift tau (csnd_at (cren xi (comp_shift sigma d)) a))
       (comp_shift tau (csnd (cren xi (comp_shift sigma d)))).
Proof.
  intros Rd Ra D2 P Haa Hab.
  pose proof (cereg_shift (dcomp tau sigma) _ Gr) as Gs.
  destruct (teq_sigma_snd_at l U _ _ _ _ _ _ _ _ _ D2) as (RA2 & RB2 & DA2 & DB2 & HS).
  pose proof (clause_arg l U U_creg U_ext A rho delta A' rho' delta' RA Gr DA _ _ _ _ _ _ _ _ Haa DA2 Gs) as Haa2.
  pose proof (clause_arg l U U_creg U_ext A rho delta A' rho' delta' RA Gr DA _ _ _ _ _ _ _ _ Hab DA2 Gs) as Hab2.
  assert (RD : creg (cren xi (comp_shift sigma d))) by (apply creg_ren, creg_shift, Rd).
  assert (RX : creg (cren xi (comp_shift dvar (comp_shift (dcomp tau sigma) d))))
    by (apply creg_ren, creg_shift, creg_shift, Rd).
  assert (EX : comp_eq (comp_shift tau (cren xi (comp_shift sigma d)))
                 (cren xi (comp_shift dvar (comp_shift (dcomp tau sigma) d)))).
  { apply comp_eq_ren, comp_eq_sym.
    exact (comp_eq_trans _ _ _ (comp_eq_shift_dvar _ (creg_shift _ _ Rd))
             (comp_eq_sym _ _ (comp_eq_shift_comp tau sigma d Rd))). }
  assert (Ra0 : creg (comp_shift tau a)) by (apply creg_shift, Ra).
  assert (G1 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho)))))
    by (apply cereg_ccons; [exact Ra0 | apply cereg_ren, cereg_shift, Gs]).
  assert (G1' : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho))))
    by (apply cereg_ren, cereg_shift, Gs).
  assert (Ha2 : RA2 xi dvar (comp_shift tau a) (cfst (cren xi (comp_shift dvar (comp_shift (dcomp tau sigma) d))))).
  { refine (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 xi dvar) G1' G1') _ _ _ _ Hab2
              (comp_eq_refl _) _ Ra0 (creg_fst _ RX)).
    exact (comp_eq_trans _ _ _ (comp_eq_shift_fst _ _) (comp_eq_fst _ _ EX)). }
  assert (G0 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
    by (apply cereg_ccons; [exact Ra0 | apply cereg_ren, Gs]).
  refine (snd_at_close _ _ _ _ _ _ _ _ _ _ _ _ _ DB2 HS P Haa2 Ha2 G1 G0 _ _ _ _ _ _).
  - apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar, Gs].
  - apply dcomp_id_l.
  - apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_shift_snd_at; [exact RD | exact Ra] |].
    apply comp_eq_snd_at; [exact EX | apply comp_eq_refl].
  - apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_shift_snd, RD |].
    apply comp_eq_snd, EX.
  - apply creg_shift, creg_snd_at; [exact RD | exact Ra].
  - apply creg_shift, creg_snd, RD.
Qed.


End Clause.

End Sigma.

(** * Examples *)

(** A computation related to itself at [Σ] has its second projection
    at its own first projection related to its second projection, when
    that first projection is related to itself at every derivation
    from the domain. *)
Example teq_sigma_snd_at_fst l U A B rho delta R x :
  (forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c') -> (forall j, j < l -> cext (U j)) ->
  cereg rho -> creg x -> teq_ l U (TSigma A B) rho delta (TSigma A B) rho delta R -> R x x ->
  (forall Y rY dY RY, teq_ l U A rho delta Y rY dY RY -> cenv_mono rY -> RY (cfst x) (cfst x)) ->
  exists R', teq_ l U B (ccons (cfst x) rho) delta B (ccons (cfst x) rho) delta R' /\
    R' (csnd_at x (cfst x)) (csnd x).
Proof. intros Uc Ue Gr Rx D P H; exact (teq_sigma_snd_at_self l U Uc Ue _ _ _ _ _ x _ Gr Rx D P H H). Qed.
