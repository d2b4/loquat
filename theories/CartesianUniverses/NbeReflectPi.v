(** Reflection and gluing in C4's completeness model at [Π] (C4's
    Norm, part (n3d7b3c2b), docs/plans/c4-norm.md), from reflection or
    gluing at its family and readback at every derivation from its
    domain's closures; the applications of neutral functions are read
    in NbeNeApp.v.

    Source: Written here, following C3's NbeGluePi.v (CartesianCircle),
    whose [crefl_pi] and [cglue_pi] it restates. Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at [Π], from the statements at its
      premises, apart from readback at the domain, which a neutral's
      closure, equal to the domain by another derivation, needs at
      every derivation from the domain's closures (decision of
      2026-11-01 on readback at a neutral's domain).
    - C3's [cper_arg_shift] moves an argument to a later stage at one
      closure; here the shifted argument is related by every
      derivation at the shifted domain ([teq_arg_shift]), by
      [teq_shift] and [teq_irrel].
    - C3's [crefl_at] asks, at a later stage, for related shifts at
      the type; C4's asks for a derivation at the shifted closure to
      itself, which a related pair's derivation at [Π] gives at the
      argument related to itself ([teq_pi_self]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeRbPi, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbePerShift, CartesianUniverses.NbePerSym, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerExt NbePerShift NbePerSym.
From Loquat.CartesianUniverses Require Export NbeRbPi.

Section Pi.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * Closures equal to [Π] *)

(** A closure equal to a [Π] type at its head is a [Π] type. *)
Lemma teq_pi_head A B rho delta A2 rho2 delta2 R :
  teq_ l U (TPi A B) rho delta A2 rho2 delta2 R -> lhead A2 rho2 delta2 ->
  exists A1 B1, A2 = TPi A1 B1.
Proof.
  intros H Hl; inversion H; subst.
  - eexists; eexists; reflexivity.
  - unfold lhead in Hl; congruence.
  - destruct (proj1 H1) as (A3 & delta3 & Hc); destruct (Hl _ _ Hc).
Qed.

(** Reflection at a [Π] type is its neutral reading, up to the fuel. *)
Lemma rcof_reflect_pi A B rho delta e : cenv_mono rho ->
  rcof (fun m => reflect m (TPi A B) (cat rho m) delta e) (fun m => RNe (TPi A B) (cat rho m) delta e).
Proof.
  intros M; split; intros m.
  - exists m; destruct m; [exact I | apply rle_refl].
  - exists (S m); apply rle_ne; [intros k; apply M; lia | apply seq_refl].
Qed.

(** * Neutral readings and agreement under equal closures *)

Lemma cneu_ext A rho delta rho1 delta1 c sigma e : cereg rho -> cereg rho1 ->
  ceenv rho rho1 -> seq delta delta1 ->
  cneu l U A rho delta c sigma e -> cneu l U A rho1 delta1 c sigma e.
Proof.
  intros G G1 E Hd (A2 & rho2 & delta2 & R2 & G2 & D & H).
  exists A2, rho2, delta2, R2; split; [exact G2 | split; [| exact H]].
  apply (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D G G2));
    first [exact G1 | exact G2 | exact E | exact Hd | apply ceenv_refl | apply seq_refl].
Qed.

Lemma cagree_ext A rho delta rho1 delta1 c sigma x : cereg rho -> cereg rho1 ->
  ceenv rho rho1 -> seq delta delta1 ->
  cagree l U A rho delta c sigma x -> cagree l U A rho1 delta1 c sigma x.
Proof.
  intros G G1 E Hd [H | (e & N & N')]; [left; exact H | right; exists e].
  split; apply (cneu_ext _ _ _ _ _ _ _ _ G G1 E Hd); assumption.
Qed.

(** * Arguments at a later stage *)

(** An argument related at a premise of [teq_pi], shifted by [τ], is
    related by every derivation at the domain's closure at the
    composite stage. *)
Lemma teq_arg_shift A rho delta A' rho' delta' (RA : (nat -> nat) -> stage -> crel) xi sigma tau a a' :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  RA xi sigma a a' ->
  forall Y rY dY RY,
    teq_ l U A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) Y rY dY RY ->
    cenv_mono rY -> RY (comp_shift tau a) (comp_shift tau a').
Proof.
  intros Gr Gr' DA Ha Y rY dY RY DY MY.
  assert (Gx : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (Gx' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, Gr').
  assert (Gs : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, cereg_shift, Gr).
  destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ (DA xi sigma) Gx Gx' tau) as (Rs & Ds & Hs).
  assert (Ds' : teq_ l U A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta)
                  A' (cenv_shift tau (cenv_ren xi (cenv_shift sigma rho'))) (dcomp tau (dcomp sigma delta')) Rs).
  { apply (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ Ds (cereg_shift _ _ Gx) (cereg_shift _ _ Gx')));
      first [exact Gs | apply cereg_shift, Gx' | apply ceenv_sym, ceenv_ren_shift, Gr
            | apply seq_sym, dcomp_assoc | apply ceenv_refl | apply seq_refl]. }
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg Ds' (cereg_mono _ Gs) l U _ _ _ _ DY MY
           (fun j _ _ => releq_refl _)), Hs, Ha.
Qed.

(** A derivation at [Π] from a closure to itself gives one at the
    family's instance at an argument related to itself, whose relation
    relates the applications of related functions to that argument and
    to one related to it. *)
Lemma teq_pi_self A B rho delta R xi b b' f g : cereg rho ->
  teq_ l U (TPi A B) rho delta (TPi A B) rho delta R ->
  (forall Y rY dY RY, teq_ l U A (cenv_ren xi rho) delta Y rY dY RY -> cenv_mono rY -> RY b b) ->
  (forall Y rY dY RY, teq_ l U A (cenv_ren xi rho) delta Y rY dY RY -> cenv_mono rY -> RY b b') ->
  R f g ->
  exists RB, teq_ l U B (ccons b (cenv_ren xi rho)) delta B (ccons b (cenv_ren xi rho)) delta RB /\
    RB (capp (cren xi f) b) (capp (cren xi g) b').
Proof.
  intros Gr D Hbb Hb Hfg.
  destruct (teq_pi_id l U U_creg U_ext _ _ _ _ _ _ _ _ _ xi Gr Gr D) as (RA0 & DA0 & HB).
  pose proof (cereg_mono _ (cereg_ren xi _ Gr)) as MA.
  pose proof (Hbb _ _ _ _ DA0 MA) as Hb0.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ DA0 _ _ Hb0) as (Rb & _).
  pose proof (cereg_mono _ (cereg_ccons _ _ Rb (cereg_ren xi _ Gr))) as Mb.
  destruct (HB b b Hb0) as (RB1 & DB1 & _).
  destruct (HB b b' (Hb _ _ _ _ DA0 MA)) as (RB2 & DB2 & P2).
  exists RB1; split; [exact DB1 |].
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DB2 Mb l U _ _ _ _ DB1 Mb (fun j _ _ => releq_refl _)), P2, Hfg.
Qed.

(** * Reflection at [Π] *)

Lemma crefl_pi A B rho delta A' rho' delta' (RA : (nat -> nat) -> stage -> crel)
  (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R : cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    forall xi sigma a a', RA xi sigma a a' ->
      RB xi sigma a a' (capp (cren xi (comp_shift sigma c)) a)
        (capp (cren xi (comp_shift sigma c')) a')) ->
  (forall xi sigma Y rY dY RY,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Y rY dY RY -> cereg rY ->
     crb_at A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Y rY dY RY) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     crefl_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  crefl_at l U (TPi A B) rho delta R.
Proof.
  intros Gr Gr' DA HR BA FB c c' Rc Rc' H.
  apply HR; split; [exact Rc | split; [exact Rc' |]].
  intros xi sigma a a' Ha.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Ra').
  assert (Gx : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (Gx' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA xi sigma) (cereg_mono _ Gx)
                       (cereg_mono _ Gx'))) as (Sy & Tr).
  pose proof (Tr _ _ _ Ha (Sy _ _ Ha)) as Haa.
  apply (FB xi sigma a a' Ha);
    [apply creg_app; [apply creg_ren, creg_shift, Rc | exact Ra]
    | apply creg_app; [apply creg_ren, creg_shift, Rc' | exact Ra'] |].
  intros tau.
  assert (Gs : cereg (cenv_shift (dcomp tau sigma) rho)) by (apply cereg_shift, Gr).
  assert (Gs' : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, Gs).
  assert (G0 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
    by (apply cereg_ccons; [apply creg_shift, Ra | exact Gs']).
  assert (G0' : cereg (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (apply cereg_shift, cereg_ccons; [exact Ra | exact Gx]).
  assert (E : ceenv (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (intros [| k]; [apply comp_eq_refl | apply (ceenv_ren_shift xi tau sigma rho Gr)]).
  pose proof (dcomp_assoc tau sigma delta) as Hd.
  pose proof (teq_arg_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Ha) as Hat.
  pose proof (teq_arg_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Haa) as Haat.
  destruct (H (dcomp tau sigma)) as [(e & _ & N & N') | (R2 & D2 & P2)].
  - (* Both read the same neutral function: the applications read the
       same neutral, the argument read back alike on both sides. *)
    left.
    destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TPi A B) _ _) N) as (A1' & rho1 & delta1 & R1 & G1 & Hh1 & T1 & C1).
    destruct (teq_pi_head _ _ _ _ _ _ _ _ T1 Hh1) as (A1 & B1 & ->).
    destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TPi A B) _ _) N') as (A2' & rho2 & delta2 & R2 & G2 & Hh2 & T2 & C2).
    destruct (teq_pi_head _ _ _ _ _ _ _ _ T2 Hh2) as (A2 & B2 & ->).
    destruct (teq_pi_id l U U_creg U_ext _ _ _ _ _ _ _ _ _ xi Gs G1 T1) as (RA1 & DA1 & _).
    destruct (teq_pi_id l U U_creg U_ext _ _ _ _ _ _ _ _ _ xi Gs G2 T2) as (RA2 & DA2 & _).
    destruct (BA _ _ _ _ _ _ DA1 (cereg_ren _ _ G1) _ _ (Haat _ _ _ _ DA1 (cereg_mono _ (cereg_ren _ _ G1))))
      as (t1 & Ht1 & Ht1').
    destruct (BA _ _ _ _ _ _ DA2 (cereg_ren _ _ G2) _ _ (Hat _ _ _ _ DA2 (cereg_mono _ (cereg_ren _ _ G2))))
      as (t2 & Ht2 & Ht2').
    rewrite <- (crb_unique _ _ _ _ _ _ (cereg_mono _ Gs') (proj1 (creg_shift _ _ Ra)) Ht1 Ht2) in Ht2'.
    exists (app (tm_ren xi e) t1).
    split; [split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate] |].
    split; refine (cneu_ext _ _ _ _ _ _ _ _ G0 G0' E Hd _).
    + exact (cneu_pi_app l U U_creg U_ext _ _ _ _ (comp_shift sigma c) tau A1 B1 rho1 delta1 e _ xi _ _ _ _
               (comp_shift tau a) a t1 Gs G1 (creg_shift _ _ Rc) Ra (cereg_mono _ (cereg_ren _ _ G1))
               (rcof_trans _ _ _ C1 (rcof_reflect_pi _ _ _ _ _ (cereg_mono _ G1))) T1 DA1
               (Haat _ _ _ _ DA1 (cereg_mono _ (cereg_ren _ _ G1))) Ht1').
    + exact (cneu_pi_app l U U_creg U_ext _ _ _ _ (comp_shift sigma c') tau A2 B2 rho2 delta2 e _ xi _ _ _ _
               (comp_shift tau a) a' t1 Gs G2 (creg_shift _ _ Rc') Ra' (cereg_mono _ (cereg_ren _ _ G2))
               (rcof_trans _ _ _ C2 (rcof_reflect_pi _ _ _ _ _ (cereg_mono _ G2))) T2 DA2
               (Hat _ _ _ _ DA2 (cereg_mono _ (cereg_ren _ _ G2))) Ht2').
  - right.
    destruct (teq_pi_self _ _ _ _ _ xi (comp_shift tau a) (comp_shift tau a') _ _ Gs D2 Haat Hat P2)
      as (RB2 & DB2 & PB2).
    destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DB2 G0 G0) as (Mv & X).
    exists RB2; split; [apply Mv; first [exact G0' | exact E | exact Hd] |].
    refine (X _ _ _ _ PB2 _ _ _ _).
    + apply comp_eq_app_shift; assumption.
    + apply comp_eq_app_shift; assumption.
    + apply creg_shift, creg_app; [apply creg_ren, creg_shift, Rc | exact Ra].
    + apply creg_shift, creg_app; [apply creg_ren, creg_shift, Rc' | exact Ra'].
Qed.

(** * Gluing at [Π] *)

Lemma cglue_pi A B rho delta A' B' rho' delta' (RA : (nat -> nat) -> stage -> crel)
  (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R : cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
       B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta') (RB xi sigma a a')) ->
  releq R (fun c c' => creg c /\ creg c' /\
    forall xi sigma a a', RA xi sigma a a' ->
      RB xi sigma a a' (capp (cren xi (comp_shift sigma c)) a)
        (capp (cren xi (comp_shift sigma c')) a')) ->
  (forall xi sigma Y rY dY RY,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Y rY dY RY -> cereg rY ->
     crb_at A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) Y rY dY RY) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     cglue_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  cglue_at l U (TPi A B) rho delta R.
Proof.
  intros Gr Gr' DA DB HR BA GB c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Pd).
  apply HR; split; [exact Rc | split; [exact Rd |]].
  intros xi sigma a a' Ha.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Ra').
  assert (Gx : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (Gx' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA xi sigma) (cereg_mono _ Gx)
                       (cereg_mono _ Gx'))) as (Sy & Tr).
  pose proof (Tr _ _ _ Ha (Sy _ _ Ha)) as Haa.
  pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB xi sigma a a' Ha)
                       (cereg_mono _ (cereg_ccons _ _ Ra Gx)) (cereg_mono _ (cereg_ccons _ _ Ra' Gx'))))
    as (SyB & TrB).
  pose proof (Pd xi sigma a a' Ha) as Pda.
  apply (GB xi sigma a a' Ha);
    [apply creg_app; [apply creg_ren, creg_shift, Rc | exact Ra] | exact (TrB _ _ _ (SyB _ _ Pda) Pda) |].
  intros tau.
  assert (Gs : cereg (cenv_shift (dcomp tau sigma) rho)) by (apply cereg_shift, Gr).
  assert (Gs' : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, Gs).
  assert (G0 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
    by (apply cereg_ccons; [apply creg_shift, Ra | exact Gs']).
  assert (G0' : cereg (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (apply cereg_shift, cereg_ccons; [exact Ra | exact Gx]).
  assert (E : ceenv (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
    by (intros [| k]; [apply comp_eq_refl | apply (ceenv_ren_shift xi tau sigma rho Gr)]).
  pose proof (dcomp_assoc tau sigma delta) as Hd0.
  pose proof (teq_arg_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Ha) as Hat.
  pose proof (teq_arg_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Haa) as Haat.
  destruct (H (dcomp tau sigma)) as (x & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  destruct (teq_pi_self _ _ _ _ _ xi (comp_shift tau a) (comp_shift tau a') _ _ Gs D2 Haat Hat Px)
    as (RB2 & DB2 & PB2).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DB2 G0 G0) as (Mv & X).
  exists (capp (cren xi x) (comp_shift tau a)), RB2; split; [apply Mv; first [exact G0' | exact E | exact Hd0] |].
  split.
  { refine (X _ _ _ _ PB2 _ _ _ _).
    - apply comp_eq_refl.
    - apply comp_eq_app_shift; assumption.
    - apply creg_app; [apply creg_ren, Rx | apply creg_shift, Ra].
    - apply creg_shift, creg_app; [apply creg_ren, creg_shift, Rd | exact Ra']. }
  refine (cagree_ext _ _ _ _ _ _ _ _ G0 G0' E Hd0 _).
  destruct Ax as [Ax | (e & N & Nx)].
  - left; apply rcof_app; [intros m m' Hl; apply (proj1 Rc), Hl
                          | intros m m' Hl; apply (proj1 Rx), Hl | | | exact Ax].
    + intros m m' Hl s; eapply rle_trans; [apply (proj1 Ra), Hl |].
      apply (proj1 (rrel_req _ _ (proj2 Ra m' _ _ (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_r s)) (seq_refl _))))).
    + intros m m' Hl s; eapply rle_trans; [apply (proj1 Ra), Hl |].
      apply (proj1 (rrel_req _ _ (proj2 Ra m' _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl _))))).
  - right.
    destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TPi A B) _ _) N) as (A1' & rho1 & delta1 & R1 & G1 & Hh1 & T1 & C1).
    destruct (teq_pi_head _ _ _ _ _ _ _ _ T1 Hh1) as (A1 & B1 & ->).
    destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TPi A B) _ _) Nx) as (A2' & rho2 & delta2 & R3 & G2 & Hh2 & T2 & C2).
    destruct (teq_pi_head _ _ _ _ _ _ _ _ T2 Hh2) as (A2 & B2 & ->).
    destruct (teq_pi_id l U U_creg U_ext _ _ _ _ _ _ _ _ _ xi Gs G1 T1) as (RA1 & DA1 & _).
    destruct (teq_pi_id l U U_creg U_ext _ _ _ _ _ _ _ _ _ xi Gs G2 T2) as (RA2 & DA2 & _).
    pose proof (cereg_mono _ (cereg_ren xi _ G1)) as M1.
    pose proof (cereg_mono _ (cereg_ren xi _ G2)) as M2.
    (* The argument shifted by [τ], read again from the identity stage. *)
    assert (Hb : RA2 (comp_shift tau a) (comp_shift dvar (comp_shift tau a))).
    { apply (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DA2 Gs' (cereg_ren _ _ G2)) _ _ _ _ (Haat _ _ _ _ DA2 M2));
        first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_shift_dvar, creg_shift, Ra
              | apply creg_shift, creg_shift, Ra | apply creg_shift, Ra]. }
    destruct (BA _ _ _ _ _ _ DA1 (cereg_ren _ _ G1) _ _ (Haat _ _ _ _ DA1 M1)) as (t1 & Ht1 & Ht1').
    destruct (BA _ _ _ _ _ _ DA2 (cereg_ren _ _ G2) _ _ Hb) as (t2 & Ht2 & Ht2').
    rewrite <- (crb_unique _ _ _ _ _ _ (cereg_mono _ Gs') (proj1 (creg_shift _ _ Ra)) Ht1 Ht2) in Ht2'.
    exists (app (tm_ren xi e) t1); split.
    + exact (cneu_pi_app l U U_creg U_ext _ _ _ _ (comp_shift sigma c) tau A1 B1 rho1 delta1 e _ xi _ _ _ _
               (comp_shift tau a) a t1 Gs G1 (creg_shift _ _ Rc) Ra M1
               (rcof_trans _ _ _ C1 (rcof_reflect_pi _ _ _ _ _ (cereg_mono _ G1))) T1 DA1
               (Haat _ _ _ _ DA1 M1) Ht1').
    + exact (cneu_pi_app l U U_creg U_ext _ _ _ _ x dvar A2 B2 rho2 delta2 e _ xi _ _ _ _
               (comp_shift tau a) (comp_shift tau a) t1 Gs G2 Rx (creg_shift _ _ Ra) M2
               (rcof_trans _ _ _ C2 (rcof_reflect_pi _ _ _ _ _ (cereg_mono _ G2))) T2 DA2 Hb Ht2').
Qed.

End Pi.

(** * Examples *)

(** Reflection at a [Π] type reads, with one unit of fuel, as the
    neutral function at that closure. *)
Example reflect_pi_one rho delta e :
  reflect 1 (TPi TBool TBool) rho delta e = RNe (TPi TBool TBool) rho delta e.
Proof. reflexivity. Qed.
