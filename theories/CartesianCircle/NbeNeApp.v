(** Applications in C3's completeness model: [cper] and [cteq] at [Π]
    read at the identity stage, an application shifted by a stage, and
    the reading of an application of a computation that reads a neutral
    function, which is the neutral applied to the argument's readback,
    at the family's instance at the argument.

    Source: Written here, following C2's NbeNeApp.v (CartesianGlue),
    with the circle among the readings and types and C3's depth of
    [fuel_mono], and through it C1c's NbeNeApp.v (CartesianPiSigma).
    C1c's file follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), whose reflection at function types reflects
    [e ↓a] at the family's instance at [a]; here the application of a
    neutral reads back its argument with the fuel it is given
    (Evaluation.v's [vapp]), so the reading is the neutral only up to
    the cofinal order.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeGlueSigma, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeGlueSigma.

(** * Readback *)

Lemma readback_le n m A rho rho' delta delta' v v' x :
  n <= m -> env_le rho rho' -> seq delta delta' -> vle v v' ->
  readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x.
Proof. intros Hl; apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n m Hl)))))))). Qed.

Lemma crb_unique A rho delta c t t' : cereg rho -> creg c ->
  crb A rho delta c t -> crb A rho delta c t' -> t = t'.
Proof.
  intros Gr Rc (m & E) (m' & E').
  exact (readback_comp_unique _ _ _ _ _ _ _ _ (cenv_mono_reg _ Gr) (proj1 Rc) E E').
Qed.

(** * [Π] read at the identity stage *)

Lemma cteq_pi_dom A B rho delta A1 B1 rho1 delta1 xi : cereg rho -> cereg rho1 ->
  cteq (TPi A B) rho delta (TPi A1 B1) rho1 delta1 ->
  cteq A (cenv_ren xi rho) delta A1 (cenv_ren xi rho1) delta1.
Proof.
  intros G G1 (T1 & _).
  refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (T1 xi dvar)); cregs;
    first [apply ceenv_ren, ceenv_shift_id; assumption | apply dcomp_id_l].
Qed.

Lemma cteq_pi_cod A B rho delta A1 B1 rho1 delta1 xi b b' : cereg rho -> cereg rho1 ->
  cteq (TPi A B) rho delta (TPi A1 B1) rho1 delta1 ->
  cper A (cenv_ren xi rho) delta b b' ->
  cteq B (ccons b (cenv_ren xi rho)) delta B1 (ccons b' (cenv_ren xi rho1)) delta1.
Proof.
  intros G G1 (_ & T2) Hb. destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
  assert (Hb0 : cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) b b')
    by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb); cregs;
        first [apply ceenv_ren, ceenv_sym, ceenv_shift_id; assumption
              | apply seq_sym, dcomp_id_l | apply comp_eq_refl]).
  refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (T2 xi dvar b b' Hb0)); cregs;
    first [apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_id; assumption]
          | apply dcomp_id_l].
Qed.

Lemma cper_pi_app A B rho delta f g xi b b' : cereg rho ->
  cper (TPi A B) rho delta f g -> cper A (cenv_ren xi rho) delta b b' ->
  cper B (ccons b (cenv_ren xi rho)) delta (capp (cren xi f) b) (capp (cren xi g) b').
Proof.
  intros G (Rf & Rg & P) Hb. destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
  assert (Hb0 : cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) b b')
    by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb); cregs;
        first [apply ceenv_ren, ceenv_sym, ceenv_shift_id; assumption
              | apply seq_sym, dcomp_id_l | apply comp_eq_refl]).
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (P xi dvar b b' Hb0)); cregs;
    first [apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_id; assumption]
          | apply dcomp_id_l
          | apply comp_eq_app; [apply comp_eq_ren, comp_eq_shift_id; assumption | apply comp_eq_refl]
          | apply creg_app; [apply creg_ren; assumption | assumption]].
Qed.

(** * Shifting an application and its argument *)

Lemma ceenv_ren_shift xi tau sigma rho : cereg rho ->
  ceenv (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))
    (cenv_shift tau (cenv_ren xi (cenv_shift sigma rho))).
Proof. intros G k; exact (comp_eq_ren xi _ _ (comp_eq_sym _ _ (comp_eq_shift_comp tau sigma _ (G k)))). Qed.

Lemma comp_eq_shift_app tau f x : creg x ->
  comp_eq (comp_shift tau (capp f x)) (capp (comp_shift tau f) (comp_shift tau x)).
Proof.
  intros (_ & Hx) m s.
  assert (V : forall s', req (x m (dcomp s' (dcomp s tau))) (x m (dcomp (dcomp s' s) tau)))
    by (intros s'; apply rrel_req, Hx, seq_sym, dcomp_assoc).
  split; apply (proj1 (proj2 (proj2 (fuel_mono m m (le_n m))))); try apply rle_refl;
    intros s'; apply V.
Qed.

Lemma comp_eq_app_shift xi tau sigma c a : creg c -> creg a ->
  comp_eq (capp (cren xi (comp_shift (dcomp tau sigma) c)) (comp_shift tau a))
    (comp_shift tau (capp (cren xi (comp_shift sigma c)) a)).
Proof.
  intros Rc Ra; apply comp_eq_sym.
  eapply comp_eq_trans; [apply comp_eq_shift_app, Ra |].
  apply comp_eq_app; [| apply comp_eq_refl].
  exact (comp_eq_ren xi _ _ (comp_eq_shift_comp tau sigma c Rc)).
Qed.

(** An argument at a closure of [Π]'s domain, shifted by [τ], is one at
    the closure shifted by the composite stage. *)
Lemma cper_arg_shift A rho delta xi sigma tau a a' : cereg rho ->
  cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
  cper A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
    (comp_shift tau a) (comp_shift tau a').
Proof.
  intros Gr Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cper_shift _ _ _ _ _ tau (cereg_ren _ _ (cereg_shift _ _ Gr)) Ha)); cregs;
    first [apply ceenv_sym, ceenv_ren_shift, Gr | apply seq_sym, dcomp_assoc
          | apply comp_eq_refl | apply creg_shift; assumption].
Qed.

(** * Applications of neutral functions *)

Lemma rcof_ren xi f g : rcof f g -> rcof (fun m => rd_ren xi (f m)) (fun m => rd_ren xi (g m)).
Proof.
  intros (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists m'; apply rle_ren, H.
Qed.

(** Application preserves cofinality, for monotone readings and
    arguments each below the other at larger fuels. *)
Lemma rcof_app xi f g b b' :
  (forall m m', m <= m' -> rle (f m) (f m')) -> (forall m m', m <= m' -> rle (g m) (g m')) ->
  (forall m m', m <= m' -> vle (b m) (b' m')) -> (forall m m', m <= m' -> vle (b' m) (b m')) ->
  rcof f g ->
  rcof (fun m => vapp m (rd_ren xi (f m)) (b m)) (fun m => vapp m (rd_ren xi (g m)) (b' m)).
Proof.
  intros Mf Mg Hb Hb' (H1 & H2); split; intros m.
  - destruct (H1 m) as (m' & H); exists (Nat.max m m').
    apply (proj1 (proj2 (proj2 (fuel_mono m (Nat.max m m') (Nat.le_max_l _ _))))).
    + apply rle_ren; eapply rle_trans; [exact H | apply Mg, Nat.le_max_r].
    + apply Hb, Nat.le_max_l.
  - destruct (H2 m) as (m' & H); exists (Nat.max m m').
    apply (proj1 (proj2 (proj2 (fuel_mono m (Nat.max m m') (Nat.le_max_l _ _))))).
    + apply rle_ren; eapply rle_trans; [exact H | apply Mf, Nat.le_max_r].
    + apply Hb', Nat.le_max_l.
Qed.

(** An application of a computation that reads, at a stage, a neutral
    function reads there the application of the neutral to the
    argument's readback, at the family's instance at the argument. *)
Lemma cneu_app B rho delta f x tau A1 B1 rho1 delta1 e u :
  creg f -> creg x -> cereg rho1 ->
  rcof (fun m => f m tau) (fun m => RNe (TPi A1 B1) (cat rho1 m) delta1 e) ->
  crb A1 rho1 delta1 (comp_shift tau x) u ->
  cteq B rho delta B1 (ccons (comp_shift tau x) rho1) delta1 ->
  cneu B rho delta (capp f x) tau (app e u).
Proof.
  intros (Mf & _) Rx G (H1 & H2) (k & E) T.
  pose proof (cenv_mono_reg _ G) as Mr. pose proof (proj1 Rx) as Mx.
  exists B1, (ccons (comp_shift tau x) rho1), delta1.
  split; [apply cereg_ccons; [apply creg_shift, Rx | exact G] |]. split; [exact T |].
  split; intros m.
  - destruct (H1 m) as (m' & Hl). exists (S (Nat.max m (Nat.max m' k))).
    assert (L1 : m <= S (Nat.max m (Nat.max m' k))) by lia.
    assert (L2 : m' <= S (Nat.max m (Nat.max m' k))) by lia.
    assert (L3 : k <= Nat.max m (Nat.max m' k)) by lia.
    apply (rle_trans _ (vapp (S (Nat.max m (Nat.max m' k)))
      (RNe (TPi A1 B1) (cat rho1 (S (Nat.max m (Nat.max m' k)))) delta1 e)
      (vshift tau (x (S (Nat.max m (Nat.max m' k))))))).
    + apply (proj1 (proj2 (proj2 (fuel_mono m _ L1)))).
      * eapply rle_trans; [exact Hl |]; simpl.
        refine (conj eq_refl (conj (fun _ => eq_refl) (conj eq_refl _))).
        intros j s; apply Mr, L2.
      * apply vle_shift, Mx, L1.
    + simpl.
      unshelve erewrite (readback_le k _ _ _ _ _ _ _ _ _ L3 _ (seq_refl _) _ E).
      * intros j; apply Mr; lia.
      * apply vle_shift, Mx; lia.
      * apply rle_reflect; [intros [| j]; apply vle_refl | apply seq_refl].
  - destruct (H2 (Nat.max m k)) as (m' & Hl).
    assert (Hl' : rle (RNe (TPi A1 B1) (cat rho1 (Nat.max m k)) delta1 e)
                    (f (S (Nat.max m' (Nat.max m k))) tau))
      by (eapply rle_trans; [exact Hl | apply Mf; lia]).
    exists (S (Nat.max m' (Nat.max m k))); unfold capp.
    destruct (f (S (Nat.max m' (Nat.max m k))) tau) as [| A2 rho2 delta2 e2 | | | | | |];
      simpl in Hl'; try contradiction.
    destruct Hl' as (<- & Hd & <- & Hr); simpl.
    unshelve erewrite (readback_le k (Nat.max m' (Nat.max m k)) _ _ _ _ _ _ _ _ ltac:(lia) _ Hd _ E).
    + intros j s; apply (rle_trans _ (rho1 j (Nat.max m k) s)); [apply Mr; lia | apply Hr].
    + apply vle_shift, Mx; lia.
    + apply rle_reflect; [| exact Hd].
      intros [| j]; [apply vle_shift, Mx; lia |].
      intros s; apply (rle_trans _ (rho1 j (Nat.max m k) s)); [apply Mr; lia | apply Hr].
Qed.

Lemma cneu_pi_app A B rho delta f tau A1 B1 rho1 delta1 e xi b b' u :
  cereg rho -> cereg rho1 -> creg f -> creg b' ->
  rcof (fun m => f m tau) (fun m => RNe (TPi A1 B1) (cat rho1 m) delta1 e) ->
  cteq (TPi A B) rho delta (TPi A1 B1) rho1 delta1 ->
  cper A (cenv_ren xi rho) delta b (comp_shift tau b') ->
  crb A1 (cenv_ren xi rho1) delta1 (comp_shift tau b') u ->
  cneu B (ccons b (cenv_ren xi rho)) delta (capp (cren xi f) b') tau (app (tm_ren xi e) u).
Proof.
  intros G G1 Rf Rb R T Hb U.
  apply (cneu_app _ _ _ _ _ _ A1 B1 (cenv_ren xi rho1) delta1);
    [apply creg_ren, Rf | exact Rb | apply cereg_ren, G1 | exact (rcof_ren xi _ _ R) | exact U
    | exact (cteq_pi_cod _ _ _ _ _ _ _ _ xi _ _ G G1 T Hb)].
Qed.
