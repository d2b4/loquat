(** Applications in C4's completeness model (C4's Norm, part
    (n3d7b3c1), docs/plans/c4-norm.md): cofinality under renaming and
    of applications, an application shifted by a stage, a derivation of
    [teq_] at [Π] read at the identity stage, and the reading of an
    application of a computation that reads a neutral function, which
    is the neutral applied to the argument's readback, at the family's
    instance at the argument.

    Source: Written here, following C3's NbeNeApp.v (CartesianCircle),
    whose [rcof_app] it restates.
    Departures:
    - C3's [cteq] and [cper] at [Π] are a fixpoint on the type; C4's
      relation is the index of a derivation of [teq_], so the domain's
      relation at the identity stage is any relation of a derivation at
      the domain's closure ([teq_irrel]), and the family's is the index
      of a derivation there.
    - C3's [crb_unique] is NbeAgree.v's.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflect, CartesianUniverses.NbePerExt,
    CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbePerExt.
From Loquat.CartesianUniverses Require Export NbeReflect.

(** * Cofinality under renaming *)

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
    apply vapp_le; [lia | | apply Hb; lia].
    apply rle_ren; eapply rle_trans; [exact H | apply Mg; lia].
  - destruct (H2 m) as (m' & H); exists (Nat.max m m').
    apply vapp_le; [lia | | apply Hb'; lia].
    apply rle_ren; eapply rle_trans; [exact H | apply Mf; lia].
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
  split; apply vapp_le; try apply le_n; try apply rle_refl; intros s'; apply V.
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

(** * Applications of neutral functions *)

(** A neutral function applied reads back its argument at the domain
    and reflects the application at the family's instance. *)
Lemma vapp_ne n A B rho delta e a : vapp (S n) (RNe (TPi A B) rho delta e) a =
  match readback n A rho delta a with
  | Some u => reflect n B (econs a rho) delta (app e u)
  | None => RBot
  end.
Proof. reflexivity. Qed.

(** An application of a computation that reads, at a stage, a neutral
    function reads there the application of the neutral to the argument's
    readback, reflected at the family's instance at the argument. *)
Lemma rcof_capp_ne f x tau A1 B1 rho1 delta1 e u :
  creg f -> creg x -> cereg rho1 ->
  rcof (fun m => f m tau) (fun m => RNe (TPi A1 B1) (cat rho1 m) delta1 e) ->
  crb A1 rho1 delta1 (comp_shift tau x) u ->
  rcof (fun m => capp f x m tau) (fun m => reflect m B1 (cat (ccons (comp_shift tau x) rho1) m) delta1 (app e u)).
Proof.
  intros (Mf & _) Rx G (H1 & H2) (k & E).
  pose proof (cereg_mono _ G) as Mr. pose proof (proj1 Rx) as Mx.
  split; intros m.
  - destruct (H1 m) as (m' & Hl). exists (S (Nat.max m (Nat.max m' k))).
    assert (L1 : m <= S (Nat.max m (Nat.max m' k))) by lia.
    assert (L2 : m' <= S (Nat.max m (Nat.max m' k))) by lia.
    assert (L3 : k <= Nat.max m (Nat.max m' k)) by lia.
    apply (rle_trans _ (vapp (S (Nat.max m (Nat.max m' k)))
      (RNe (TPi A1 B1) (cat rho1 (S (Nat.max m (Nat.max m' k)))) delta1 e)
      (vshift tau (x (S (Nat.max m (Nat.max m' k))))))).
    + apply vapp_le; [exact L1 | | apply vle_shift, Mx, L1].
      eapply rle_trans; [exact Hl |]; apply rle_ne; [intros j s; apply Mr, L2 | apply seq_refl].
    + rewrite vapp_ne.
      unshelve erewrite (readback_le k _ _ _ _ _ _ _ _ _ L3 _ (seq_refl _) _ E).
      * intros j; apply Mr; lia.
      * apply vle_shift, Mx; lia.
      * apply reflect_le; [lia | intros [| j]; apply vle_refl | apply seq_refl].
  - destruct (H2 (Nat.max m k)) as (m' & Hl).
    assert (Hl' : rle (RNe (TPi A1 B1) (cat rho1 (Nat.max m k)) delta1 e)
                    (f (S (Nat.max m' (Nat.max m k))) tau))
      by (eapply rle_trans; [exact Hl | apply Mf; lia]).
    exists (S (Nat.max m' (Nat.max m k))); unfold capp.
    destruct (rle_ne_inv _ _ _ _ _ Hl') as (rho2 & delta2 & E2 & Hd).
    rewrite E2 in Hl' |- *; destruct Hl' as (_ & _ & _ & Hr); rewrite vapp_ne.
    unshelve erewrite (readback_le k (Nat.max m' (Nat.max m k)) _ _ _ _ _ _ _ _ ltac:(lia) _ Hd _ E).
    + intros j s; apply (rle_trans _ (rho1 j (Nat.max m k) s)); [apply Mr; lia | apply Hr].
    + apply vle_shift, Mx; lia.
    + apply reflect_le; [lia | | exact Hd].
      intros [| j]; [apply vle_shift, Mx; lia |].
      intros s; apply (rle_trans _ (rho1 j (Nat.max m k) s)); [apply Mr; lia | apply Hr].
Qed.

Section App.

Variables (l : nat) (U : nat -> crel).

(** The same as a neutral reading at a closure equal to the instance. *)
Lemma cneu_app B rho delta f x tau A1 B1 rho1 delta1 e u R1 :
  creg f -> creg x -> cereg rho1 ->
  rcof (fun m => f m tau) (fun m => RNe (TPi A1 B1) (cat rho1 m) delta1 e) ->
  crb A1 rho1 delta1 (comp_shift tau x) u ->
  teq_ l U B rho delta B1 (ccons (comp_shift tau x) rho1) delta1 R1 ->
  cneu l U B rho delta (capp f x) tau (app e u).
Proof.
  intros Rf Rx G H Hu T.
  exists B1, (ccons (comp_shift tau x) rho1), delta1, R1.
  split; [apply cereg_ccons; [apply creg_shift, Rx | exact G] |]. split; [exact T |].
  exact (rcof_capp_ne _ _ _ _ _ _ _ _ _ Rf Rx G H Hu).
Qed.

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).

(** * [Π] read at the identity stage *)

(** A derivation at [Π] relates, at the identity stage, the domains
    under every renaming, and the family's instances at related
    arguments, at which related functions apply to related results. *)

Lemma teq_pi_id A B rho delta A1 B1 rho1 delta1 R xi : cereg rho -> cereg rho1 ->
  teq_ l U (TPi A B) rho delta (TPi A1 B1) rho1 delta1 R ->
  exists RA, teq_ l U A (cenv_ren xi rho) delta A1 (cenv_ren xi rho1) delta1 RA /\
    forall b b', RA b b' -> exists RB,
      teq_ l U B (ccons b (cenv_ren xi rho)) delta B1 (ccons b' (cenv_ren xi rho1)) delta1 RB /\
      forall f g, R f g -> RB (capp (cren xi f) b) (capp (cren xi g) b').
Proof.
  intros Gr Gr1 D; inversion D as [| | | ? ? ? ? ? ? ? ? RA RB ? HA HB HR | | | | | | | | ]; subst.
  assert (GA : cereg (cenv_ren xi (cenv_shift dvar rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (GA1 : cereg (cenv_ren xi (cenv_shift dvar rho1))) by (apply cereg_ren, cereg_shift, Gr1).
  exists (RA xi dvar); split.
  { apply (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (HA xi dvar) GA GA1));
      first [apply cereg_ren; assumption | apply ceenv_ren, ceenv_shift_dvar; assumption
            | apply dcomp_id_l]. }
  intros b b' Hb.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (HA xi dvar) _ _ Hb) as (Rb & Rb').
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (HB xi dvar b b' Hb) (cereg_ccons _ _ Rb GA)
              (cereg_ccons _ _ Rb' GA1)) as (E & X).
  exists (RB xi dvar b b'); split.
  { apply E; first [apply cereg_ccons; [assumption | apply cereg_ren; assumption]
      | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar; assumption]
      | apply dcomp_id_l]. }
  intros f g Hfg; apply HR in Hfg as (Rf & Rg & P).
  apply (X _ _ _ _ (P xi dvar b b' Hb));
    first [apply comp_eq_app; [apply comp_eq_ren, comp_eq_shift_dvar; assumption | apply comp_eq_refl]
          | apply creg_app; [apply creg_ren; assumption | assumption]].
Qed.

(** The family's instances at arguments related by any derivation at
    the domain's closure. *)
Lemma teq_pi_cod A B rho delta A1 B1 rho1 delta1 R xi Y rY dY RY b b' :
  cereg rho -> cereg rho1 -> cenv_mono rY ->
  teq_ l U (TPi A B) rho delta (TPi A1 B1) rho1 delta1 R ->
  teq_ l U A (cenv_ren xi rho) delta Y rY dY RY -> RY b b' ->
  exists RB, teq_ l U B (ccons b (cenv_ren xi rho)) delta B1 (ccons b' (cenv_ren xi rho1)) delta1 RB /\
    forall f g, R f g -> RB (capp (cren xi f) b) (capp (cren xi g) b').
Proof.
  intros Gr Gr1 MY D DY Hb.
  destruct (teq_pi_id _ _ _ _ _ _ _ _ _ xi Gr Gr1 D) as (RA & DA & H).
  apply H, (teq_irrel l U _ _ _ _ _ _ _ U_creg DA (cereg_mono _ (cereg_ren _ _ Gr)) l U _ _ _ _ DY MY
              (fun j _ _ => releq_refl _)), Hb.
Qed.

(** An application, renamed by [ξ], of a computation that reads at [τ]
    a neutral function at a closure equal to a [Π] type reads there the
    renamed neutral applied to the argument's readback, at the family's
    instance at the argument. *)
Lemma cneu_pi_app A B rho delta f tau A1 B1 rho1 delta1 e R xi Y rY dY RY b b' u :
  cereg rho -> cereg rho1 -> creg f -> creg b' -> cenv_mono rY ->
  rcof (fun m => f m tau) (fun m => RNe (TPi A1 B1) (cat rho1 m) delta1 e) ->
  teq_ l U (TPi A B) rho delta (TPi A1 B1) rho1 delta1 R ->
  teq_ l U A (cenv_ren xi rho) delta Y rY dY RY -> RY b (comp_shift tau b') ->
  crb A1 (cenv_ren xi rho1) delta1 (comp_shift tau b') u ->
  cneu l U B (ccons b (cenv_ren xi rho)) delta (capp (cren xi f) b') tau (app (tm_ren xi e) u).
Proof.
  intros Gr Gr1 Rf Rb MY Hf D DY Hb Hu.
  destruct (teq_pi_cod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr1 MY D DY Hb) as (RB & DB & _).
  exact (cneu_app _ _ _ _ _ _ A1 B1 (cenv_ren xi rho1) delta1 _ _ RB (creg_ren _ _ Rf) Rb
           (cereg_ren _ _ Gr1) (rcof_ren xi _ _ Hf) Hu DB).
Qed.

End App.

(** * Examples *)

(** With one unit of fuel, an application of a neutral function is
    undefined: reading back its argument takes another. *)
Example vapp_ne_one A B rho delta e a : vapp 1 (RNe (TPi A B) rho delta e) a = RBot.
Proof. reflexivity. Qed.
