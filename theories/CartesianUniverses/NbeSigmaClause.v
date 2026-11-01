(** The neutral-pair clause of [teq_sigma] in C4's completeness model
    (C4's Norm, part (n3d7b3c3c1), docs/plans/c4-norm.md): a neutral
    reflected at equal closures is related to itself, and the clause
    holds of a computation that reads a neutral pair at a stage, read
    from a derivation to the neutral's closure or from the clause of a
    computation related to itself whose readings are cofinal with the
    neutral pair's at that stage; and the conjunct of [teq_sigma] on
    second projections at related first projections ([csnd_at]) holds
    at a stage where a computation reads a neutral pair, or is related
    to itself (part (n3d7b3c4c2b1)), and relates, at a derivation of
    [Σ] to itself, a computation's second projections at an argument
    and at its own first projection ([teq_sigma_snd_at_self], part
    (n3d7b3c4c2b2a)).

    Source: Written here, following C3's NbeNePair.v (CartesianCircle),
    whose [clause_cneu] and [clause_rcof] it restates, and NbeRbPi.v's
    [cvar_rel]. Departures:
    - C3's clause asks the families of neutral pairs to be equal to the
      type's; C4's asks their reflections of each neutral to be
      related, which reflection at the family gives from a derivation
      to the neutral's closure ([creflect_rel], [cvar_rel] at any
      neutral).
    - Reading a neutral pair's closure moves its environment to a
      cofinal one ([teq_cof]), so the relation at the universes is
      asked to respect cofinality.
    - [snd_at_cneu], [snd_at_rel] and [teq_sigma_snd_at_self] have no
      counterpart in C3, whose relation at Σ asks no conjunct on
      second projections at related first projections (decision of
      2026-11-01 on what [cagree] asks); they follow [crefl_pi]'s
      cases and [teq_pi_self] (NbeReflectPi.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSigmaRel, CartesianUniverses.NbeReflectPi,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerShift,
    CartesianUniverses.NbePerSym, CartesianUniverses.NbePerCof,
    CartesianUniverses.NbeExtReadings.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerExt NbePerShift NbePerSym NbePerCof
  NbeExtReadings.
From Loquat.CartesianUniverses Require Export NbeSigmaRel NbeReflectPi.

(** A neutral term stays one under a dimension substitution. *)
Lemma nterm_dsubst sigma e : nterm e -> nterm (tm_dsubst sigma e).
Proof.
  intros (H1 & H2); split.
  - intros [E | E]; destruct e; try discriminate; apply H1; auto.
  - intros [E | (r & E)]; destruct e; try discriminate; apply H2; [left | right]; eauto.
Qed.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * Reflection of a neutral at equal closures *)

(** A neutral reflected at equal closures is related to itself, as
    NbeRbPi.v's [cvar_rel] states at the variable. *)
Lemma creflect_rel A rho delta A' rho' delta' R e : cereg rho -> cereg rho' -> nterm e ->
  teq_ l U A rho delta A' rho' delta' R -> crefl_at l U A rho delta R ->
  R (creflect A rho delta e) (creflect A' rho' delta' e).
Proof.
  intros Gr Gr' He D RA; apply RA; [apply creg_reflect, Gr | apply creg_reflect, Gr' |].
  pose proof (teq_refl_l l U U_creg U_per _ _ _ _ _ _ _ (cereg_mono _ Gr) (cereg_mono _ Gr') D) as D0.
  intros sigma; left; exists (tm_dsubst sigma e).
  split; [apply nterm_dsubst, He |]. split.
  - destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D0 Gr Gr sigma) as (R1 & D1 & _).
    exists A, (cenv_shift sigma rho), (dcomp sigma delta), R1.
    split; [apply cereg_shift, Gr | split; [exact D1 | apply rcof_refl]].
  - destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D Gr Gr' sigma) as (R1 & D1 & _).
    exists A', (cenv_shift sigma rho'), (dcomp sigma delta'), R1.
    split; [apply cereg_shift, Gr' | split; [exact D1 | apply rcof_refl]].
Qed.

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
  pose proof (HS _ _ P x (fun n => n) dvar a (or_introl eq_refl) Ha3) as Q.
  assert (Gc : cereg (ccons a (cenv_ren (fun n => n) (cenv_shift dvar rho)))) by (apply cereg_ccons; assumption).
  pose proof (cereg_mono _ Gc) as Mc.
  pose proof (proj1 (teq_irrel l U _ _ _ _ _ _ _ U_creg (DB3 _ _ _ _ Ha3) Mc l U _ _ _ _ (DB3 _ _ _ _ Haa3) Mc
                       (fun j _ _ => releq_refl _) _ _) Q) as Q'.
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB3 _ _ _ _ Haa3) Gc Gc) as (Mv & XB).
  exists (RB3 (fun n => n) dvar a a); split.
  - apply Mv; first [apply cereg_ccons; [exact Ra | exact Gr] | apply dcomp_id_l
                    | apply ceenv_ccons; [apply comp_eq_refl | exact E0]].
  - refine (XB _ _ _ _ Q' _ _ _ _).
    + apply comp_eq_snd_at; [exact EX | apply comp_eq_refl].
    + apply comp_eq_snd, EX.
    + apply creg_snd_at; [exact Rx | exact Ra].
    + apply creg_snd, Rx.
Qed.

(** * The neutral-pair clause *)

Section Clause.

Variables (A B : ty) (rho : cenv) (delta : stage) (A' B' : ty) (rho' : cenv) (delta' : stage)
  (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DA : forall xi sigma,
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma).
Hypothesis DB : forall xi sigma a a', RA xi sigma a a' ->
  teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
    B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta') (RB xi sigma a a').
Hypothesis FB : forall xi sigma a a', RA xi sigma a a' ->
  crefl_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a').

(** An argument related at the premise at [σ] is related by the
    premise of any derivation from the shifted [Σ] type, at the
    identity stage. *)
Lemma clause_arg xi sigma a a' X rX dX RX :
  RA xi sigma a a' ->
  (forall xi s, teq_ l U A (cenv_ren xi (cenv_shift s (cenv_shift sigma rho))) (dcomp s (dcomp sigma delta))
                  X (cenv_ren xi (cenv_shift s rX)) (dcomp s dX) (RX xi s)) ->
  cereg rX -> RX xi dvar a a'.
Proof.
  intros Ha DX GX.
  assert (G0 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (G1 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho))))
    by (apply cereg_ren, cereg_shift, cereg_shift, Gr).
  assert (DX' : teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                  X (cenv_ren xi (cenv_shift dvar rX)) (dcomp dvar dX) (RX xi dvar)).
  { apply (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DX xi dvar) G1 (cereg_ren _ _ (cereg_shift _ _ GX))));
      first [exact G0 | apply cereg_ren, cereg_shift, GX | apply ceenv_ren, ceenv_shift_dvar, cereg_shift, Gr
            | apply dcomp_id_l | apply ceenv_refl | apply seq_refl]. }
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg (DA xi sigma) (cereg_mono _ G0) l U _ _ _ _ DX'
           (cereg_mono _ (cereg_ren _ _ (cereg_shift _ _ GX))) (fun j _ _ => releq_refl _)), Ha.
Qed.

(** From a derivation to the neutral's closure at its head. *)
Lemma clause_cneu d sigma e0 m A1 B1 rho1 delta1 e xi a a' e' :
  creg d -> cneu l U (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta) d sigma e0 ->
  d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
  RA xi sigma a a' -> nterm e' ->
  RB xi sigma a a' (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
    (creflect B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 e').
Proof.
  intros Rd N E Ha He.
  destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TSigma A B) _ _) N)
    as (A2' & rho2 & delta2 & R2 & G2 & Hh & T2 & C2).
  destruct (teq_sigma_head l U _ _ _ _ _ _ _ _ T2 Hh) as (A2 & B2 & ->).
  pose proof (rcof_trans _ _ _ C2 (rcof_reflect_sigma _ _ _ _ _ (cereg_mono _ G2))) as C3.
  destruct (proj1 C3 m) as (m' & Hl); rewrite E in Hl.
  destruct Hl as (Heq & Hd & <- & _); injection Heq as <- <-.
  pose proof (rcof_env _ _ C3) as Hc.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Ra').
  destruct (teq_sigma_fam l U _ _ _ _ _ _ _ _ _ T2) as (RA2 & RB2 & DA2 & DB2).
  pose proof (clause_arg _ _ _ _ _ _ _ _ Ha DA2 G2) as Ha2.
  assert (G0 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho))))
    by (apply cereg_ccons; [exact Ra | apply cereg_ren, cereg_shift, Gr]).
  assert (DB3 : teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
                  B1 (ccons a' (cenv_ren xi rho2)) delta1 (RB2 xi dvar a a')).
  { refine (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 xi dvar a a' Ha2) _ _) _ _ _ _ _ _ _ _ _ _);
      first [exact G0 | apply cereg_ccons; [assumption | apply cereg_ren; first [apply cereg_shift | idtac]];
             first [apply cereg_shift; assumption | assumption]
            | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar;
                                    first [apply cereg_shift, Gr | exact G2]]
            | apply dcomp_id_l | idtac].
    intros i; rewrite (dcomp_id_l delta2 i); symmetry; apply Hd. }
  assert (DB4 : teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
                  B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 (RB2 xi dvar a a')).
  { refine (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ DB3 G0
                     (cereg_ccons _ _ Ra' (cereg_ren _ _ G2))) _ _ G0 _ (cenv_cof_refl _) _).
    - apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rd].
    - apply cenv_cof_ccons; [exact Ra' | exact Ra' | apply cereg_ren, G2 | apply cereg_ren, cereg_cne, Rd
                            | apply ccof_refl | apply cenv_cof_ren, cenv_cof_sym, Hc]. }
  pose proof (cereg_mono _ G0) as M0.
  pose proof (DB xi sigma a a' Ha) as D1.
  assert (M1 : cenv_mono (ccons a' (cenv_ren xi (cne_env d sigma))))
    by (apply cereg_mono, cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rd]).
  assert (M2 : cenv_mono (ccons a' (cenv_ren xi (cenv_shift sigma rho'))))
    by (apply cereg_mono, cereg_ccons; [exact Ra' | apply cereg_ren, cereg_shift, Gr']).
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DB4 M0 l U _ _ _ _ D1 M2 (fun j _ _ => releq_refl _)).
  apply creflect_rel; [exact G0 | apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rd]
                      | exact He | exact DB4 |].
  intros x x' Rx Rx' Hx.
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg D1 M0 l U _ _ _ _ DB4 M1 (fun j _ _ => releq_refl _)).
  exact (FB _ _ _ _ Ha x x' Rx Rx' Hx).
Qed.

(** From the clause of a computation related to itself at a derivation
    of the shifted [Σ] type to itself, whose readings at the identity
    stage are cofinal with the neutral pair's at its stage. *)
Lemma clause_rcof c x sigma R2 m A1 B1 rho1 delta1 e xi a a' e' :
  creg c -> creg x ->
  teq_ l U (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta)
    (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta) R2 ->
  R2 x x -> rcof (fun m => c m sigma) (fun m => x m dvar) ->
  c m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
  RA xi sigma a a' -> nterm e' ->
  RB xi sigma a a' (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
    (creflect B1 (ccons a' (cenv_ren xi (cne_env c sigma))) delta1 e').
Proof.
  intros Rc Rx D2 P Ac E Ha He.
  pose proof (cereg_shift sigma _ Gr) as Gs.
  destruct (teq_sigma_clause l U _ _ _ _ _ _ _ _ _ D2) as (RA2 & RB2 & DA2 & DB2 & HC).
  pose proof (clause_arg _ _ _ _ _ _ _ _ Ha DA2 Gs) as Ha2.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Ra').
  destruct (proj1 Ac m) as (m' & L); rewrite E in L.
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho1' & delta1' & E' & Hd).
  pose proof (HC _ _ P x xi dvar m' A1 B1 rho1' delta1' e (or_introl eq_refl) E' a a' Ha2 e' He) as Q.
  assert (G0 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho))))
    by (apply cereg_ccons; [exact Ra | apply cereg_ren, Gs]).
  assert (G1 : cereg (ccons a (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho)))))
    by (apply cereg_ccons; [exact Ra | apply cereg_ren, cereg_shift, Gs]).
  assert (G1' : cereg (ccons a' (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho)))))
    by (apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_shift, Gs]).
  assert (Gc : cereg (ccons a' (cenv_ren xi (cne_env c sigma))))
    by (apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rc]).
  assert (Gx : cereg (ccons a' (cenv_ren xi (cne_env x dvar))))
    by (apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rx]).
  assert (E0 : ceenv (ccons a (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho))))
                 (ccons a (cenv_ren xi (cenv_shift sigma rho))))
    by (apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar, Gs]).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 xi dvar a a' Ha2) G1 G1') as (Mv & X).
  destruct (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (DB2 xi dvar a a' Ha2) G1 G1') as (_ & Y).
  assert (DB3 : teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
                  B (ccons a' (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho))))
                  (dcomp dvar (dcomp sigma delta)) (RB2 xi dvar a a'))
    by (apply Mv; first [exact G0 | exact G1' | exact E0 | apply dcomp_id_l | apply ceenv_refl
                        | apply seq_refl]).
  assert (M2 : cenv_mono (ccons a' (cenv_ren xi (cenv_shift sigma rho'))))
    by (apply cereg_mono, cereg_ccons; [exact Ra' | apply cereg_ren, cereg_shift, Gr']).
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DB3 (cereg_mono _ G0) l U _ _ _ _ (DB xi sigma a a' Ha) M2
           (fun j _ _ => releq_refl _)).
  (* The neutral's environment moved to the cofinal one of [c]. *)
  refine (X _ _ _ _ (Y _ _ _ _ Q (ccof_refl _)
           (ccof_reflect B1 _ _ _ _ e' Gx Gc
              (cenv_cof_ccons _ _ _ _ Ra' Ra' (cereg_ren _ _ (cereg_cne _ _ Rx))
                 (cereg_ren _ _ (cereg_cne _ _ Rc)) (ccof_refl _)
                 (cenv_cof_ren _ _ _ (cenv_cof_sym _ _ (rcof_env _ _ Ac))))
              (seq_sym _ _ Hd))
           (creg_reflect _ _ _ _ G1) (creg_reflect _ _ _ _ Gc)) _ _ _ _).
  - apply creflect_ext; [exact E0 | apply dcomp_id_l].
  - apply comp_eq_refl.
  - apply creg_reflect, G0.
  - apply creg_reflect, Gc.
Qed.

(** * Second projections at related first projections *)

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
  pose proof (clause_arg _ _ _ _ _ _ _ _ Hab DA2 G1) as Hb2.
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
  pose proof (clause_arg _ _ _ _ _ _ _ _ Haa DA2 Gs) as Haa2.
  pose proof (clause_arg _ _ _ _ _ _ _ _ Hab DA2 Gs) as Hab2.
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
  pose proof (HS _ _ P _ xi dvar _ (or_introl eq_refl) Ha2) as Q.
  pose proof (cereg_mono _ G1) as M1.
  pose proof (proj1 (teq_irrel l U _ _ _ _ _ _ _ U_creg (DB2 _ _ _ _ Ha2) M1 l U _ _ _ _ (DB2 _ _ _ _ Haa2) M1
                       (fun j _ _ => releq_refl _) _ _) Q) as Q'.
  assert (G0 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
    by (apply cereg_ccons; [exact Ra0 | apply cereg_ren, Gs]).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 _ _ _ _ Haa2) G1 G1) as (Mv & X).
  exists (RB2 xi dvar (comp_shift tau a) (comp_shift tau a)); split.
  - apply Mv; first [exact G0 | apply dcomp_id_l
                    | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar, Gs]].
  - refine (X _ _ _ _ Q' _ _ _ _).
    + apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_shift_snd_at; [exact RD | exact Ra] |].
      apply comp_eq_snd_at; [exact EX | apply comp_eq_refl].
    + apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_shift_snd, RD |].
      apply comp_eq_snd, EX.
    + apply creg_shift, creg_snd_at; [exact RD | exact Ra].
    + apply creg_shift, creg_snd, RD.
Qed.

End Clause.

End Sigma.

(** * Examples *)

(** The projections of a neutral are neutrals that reflection does not
    read as canonical forms, as the clause at [Σ] asks of the neutrals
    it reflects. *)
Example nterm_fst_snd e : nterm (fst e) /\ nterm (snd e).
Proof.
  split; split; first [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate].
Qed.
