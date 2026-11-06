(** Monotonicity of C4's evaluation, its composition at a decoding,
    [unglue], application, [if], [s1ind], reflection, the projections,
    readback and readback of codes in the fuel and in the environment,
    with stages equal pointwise, and its corollary: a normal form found
    with some fuel is found with every larger fuel, so any two fuels
    that suffice give the same normal form; and the search of the fuels
    for one that suffices.
    Each component is stated once, for later files ([eval_le],
    [readback_le] and the others below).

    Source: Written here, following C3's Fuel.v (CartesianCircle), and
    through it C2's and C1c's, with the cases of the universes, after
    Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §3.2 (p. 21):
    there evaluation is partial and defined by its graph, so a result is
    unique by determinism of the graph; here the fuel of Evaluation.v
    stands for the graph, and uniqueness is monotonicity. The proof is
    by induction on the smaller fuel, for all the functions at once.
    The search is Stdlib's [ConstructiveEpsilon]. C3's departures stay.
    Departures for the universes: reflection and the projections, which
    C3 states in FuelOrder.v, are by fuel and join the induction, and
    so does [vcom_el], which reads a code's decoding at its stage, so
    that, as for [s1ind] on a stuck composition, stages equal pointwise
    give equal terms ([ty_dsubst_ext]). The environment of a context
    reflects its variables, so it too grows with the fuel
    ([env_le_env]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.FuelOrder,
    CartesianUniverses.Evaluation, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia ConstructiveEpsilon.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Import SyntaxLaws.
From Loquat.CartesianUniverses Require Export FuelOrder Evaluation.

(** * Monotonicity *)

(** A system found from some readings is found from readings that
    find at least as much. *)
Lemma rbsys_mono (rb rb' : eqn -> option tm) es s :
  (forall e x, rb e = Some x -> rb' e = Some x) -> rbsys rb es = Some s -> rbsys rb' es = Some s.
Proof.
  intros H; revert s; induction es as [| e es IH]; intros s E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

Lemma rbsys_ty_mono (rb rb' : eqn -> option ty) es S' :
  (forall e x, rb e = Some x -> rb' e = Some x) -> rbsys_ty rb es = Some S' ->
  rbsys_ty rb' es = Some S'.
Proof.
  intros H; revert S'; induction es as [| e es IH]; intros S' E; simpl in E |- *; [exact E |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys_ty rb es) eqn:E2; [| discriminate].
  rewrite (H _ _ E1), (IH _ eq_refl); exact E.
Qed.

(** Closes an [rle] goal between equal readings. *)
Ltac rle_ok := first [reflexivity | apply rle_refl | exact I].

Theorem fuel_mono n : forall m, n <= m ->
  (forall t rho rho' delta delta', env_le rho rho' -> seq delta delta' ->
     vle (eval n t rho delta) (eval m t rho' delta')) /\
  (forall ca ca' c rho rho' d d' r r' a T T' w w', rle ca ca' -> env_le rho rho' ->
     seq d d' -> vle T T' -> vle w w' ->
     rle (vcom_el n ca c rho d r r' a T w) (vcom_el m ca' c rho' d' r r' a T' w')) /\
  (forall a rho rho' delta delta' wf wf' g g', env_le rho rho' -> seq delta delta' ->
     vle wf wf' -> vle g g' ->
     vle (vunglue_at n a rho delta wf g) (vunglue_at m a rho' delta' wf' g')) /\
  (forall f f' a a', rle f f' -> vle a a' -> rle (vapp n f a) (vapp m f' a')) /\
  (forall p p' r, rle p p' -> rle (vpapp n p r) (vpapp m p' r)) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', env_le rho rho' ->
     seq delta delta' -> vle b b' -> vle w1 w1' -> vle w2 w2' ->
     rle (vif n C rho delta b w1 w2) (vif m C rho' delta' b' w1' w2')) /\
  (forall C rho rho' delta delta' wb wb' wl wl' x x', env_le rho rho' ->
     seq delta delta' -> vle wb wb' -> vle wl wl' -> vle x x' ->
     rle (vs1ind n C rho delta wb wl x) (vs1ind m C rho' delta' wb' wl' x')) /\
  (forall A rho rho' delta delta' e, env_le rho rho' -> seq delta delta' ->
     rle (reflect n A rho delta e) (reflect m A rho' delta' e)) /\
  (forall a b, rle a b -> rle (vfst n a) (vfst m b)) /\
  (forall a b x y, rle a b -> vle x y -> rle (vsnd n a x) (vsnd m b y)) /\
  (forall a b, rle a b -> rle (vunglue n a) (vunglue m b)) /\
  (forall A rho rho' delta delta' v v' x, env_le rho rho' -> seq delta delta' ->
     vle v v' ->
     readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x) /\
  (forall A rho rho' delta delta' X, env_le rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X) /\
  (forall l A rho rho' delta delta' x, env_le rho rho' -> seq delta delta' ->
     readback_code n l A rho delta = Some x -> readback_code m l A rho' delta' = Some x).
Proof.
  induction n as [| n IH]; intros m Hm.
  { repeat split; intros; simpl in *; try discriminate; try exact I; intros s; exact I. }

  destruct m as [| m]; [lia |].
  destruct (IH m ltac:(lia))
    as (Hev & Hce & Hun & Hap & Hpa & Hif & Hs1 & Hre & Hfs & Hsn & Hug & Hrb & Hrt & Hrc).
  (* The variable [0] reflected at every stage. *)
  assert (Hvr : forall A rho rho' delta delta', env_le rho rho' -> seq delta delta' ->
    vle (fun sigma => reflect n A (venv sigma rho) (dcomp sigma delta) (var 0))
        (fun sigma => reflect m A (venv sigma rho') (dcomp sigma delta') (var 0))).
  { intros A rho rho' delta delta' Hr Hd sigma; apply Hre;
      [apply env_le_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split; [| split; [| split; [| split]]]]]]]]]]]].
  - intros t rho rho' delta delta' Hr Hd;
    destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                  | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                  | a];
    simpl; intros sigma; pose proof (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd) as Hsd.
    + apply Hr.
    + rle_ok.
    + rle_ok.
    + apply Hif; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption
                 | apply vle_shift, Hev; assumption | apply vle_shift, Hev; assumption].
    + simpl; repeat split; [exact Hsd | apply env_le_venv, Hr].
    + apply Hap; [apply Hev; assumption | apply vle_shift, Hev; assumption].
    + split; apply Hev; assumption.
    + apply Hfs, Hev; assumption.
    + apply Hsn; [apply Hev; assumption |].
      apply vle_shift; intros s; apply Hfs, Hev; assumption.
    + intros r; apply Hev; [apply env_le_venv, Hr | apply dscons_seq, Hsd].
    + rewrite (dsubst_ext _ _ r Hd); apply Hpa, Hev; assumption.
    + assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma delta')))
        by exact (dup_ext _ _ Hsd).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu] |].
        apply rle_stuck; [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu] |].
        apply Hev; assumption.
      * apply Hev; assumption.
      * apply Hev; assumption.
      * apply Hev; assumption.
      * rewrite (csubst_ext _ _ c Hu); destruct (decide _ _); apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu] |].
        simpl; repeat split; intros s;
          [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu] | apply Hev; assumption].
      * apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu] |].
        apply Hce; [apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu]
                   | apply env_le_venv, Hr | exact Hsd
                   | apply Hev; [apply env_le_venv, env_le_venv, Hr | exact Hu]
                   | apply vle_shift, Hev; assumption].
    + rle_ok.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; [assumption | assumption | apply Hev; assumption | apply Hev; assumption].
    + rle_ok.
    + rewrite (dsubst_ext _ _ r Hd); rle_ok.
    + apply Hs1; [apply env_le_venv, Hr | exact Hsd | apply vle_shift, Hev; assumption
                 | apply vle_shift, Hev; assumption | apply vle_shift, Hev; assumption].
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + apply vle_code; assumption.
    + rewrite (csubst_ext _ _ c Hsd); destruct (decide _ _); [apply Hev; assumption | apply vle_code; assumption].
    + apply rle_lift, Hev; assumption.
  - intros ca ca' c rho rho' d d' r r' a T T' w w' Hca Hr Hd HT Hw;
      destruct ca as [e | | | | | | | A rho0 d0 |]; simpl in Hca |- *.
    + subst ca'.
      destruct (rsys _ _) eqn:E0; [| exact I].
      destruct (readback n (TEl c) rho _ w) eqn:E1; [| exact I].
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) Hw E1).
      erewrite (rsys_le _ _ _ _ (fun e' y => Hrb _ _ _ _ _ _ _ y
        (env_le_venv _ _ _ (env_le_venv _ _ _ Hr))
        (dcomp_seq _ _ _ _ (seq_refl _) (dup_ext _ _ Hd)) (vle_shift _ _ _ HT)) E0).
      apply Hre; [exact Hr | exact (dscons_seq _ _ _ Hd)].
    + destruct ca'; try contradiction; rle_ok.
    + destruct ca'; try contradiction; rle_ok.
    + destruct ca'; try contradiction; rle_ok.
    + destruct ca'; try contradiction; rle_ok.
    + destruct ca'; try contradiction; rle_ok.
    + destruct ca'; try contradiction; rle_ok.
    + destruct ca' as [| | | | | | | A' rho0' d0' |]; try contradiction.
      destruct Hca as (<- & Hd0 & Hr0).
      rewrite (ty_dsubst_ext A _ _ Hd0).
      apply Hev; [| apply seq_refl].
      apply env_le_econs; [exact Hw |]; apply env_le_econs; [apply vle_vtube, HT |].
      intros k; apply vle_vtube, Hev; [exact Hr0 | apply seq_refl].
    + exact I.
  - intros a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq sigma _ _ _ (seq_refl sigma) Hd)).
    destruct (decide _ _); [| apply Hug, Hg].
    apply Hap; [apply Hfs, Hwf | apply vle_shift, Hg].
  - intros f f' a a' Hf Ha; destruct f; simpl in Hf |- *.
    + subst; rle_ok.
    + destruct f'; try contradiction; destruct Hf as (<- & Hd & <- & Hf).
      destruct t; try rle_ok.
      destruct (readback n t1 r s a) eqn:E; [| exact I].
      rewrite (Hrb _ _ _ _ _ _ _ _ Hf Hd Ha E).
      apply Hre; [apply env_le_econs |]; assumption.
    + destruct f'; try contradiction; destruct Hf as (<- & Hd & Hf).
      apply Hev; [apply env_le_econs |]; assumption.
    + destruct f'; try contradiction; rle_ok.
    + destruct f'; try contradiction; rle_ok.
    + destruct f'; try contradiction; rle_ok.
    + destruct f'; try contradiction; rle_ok.
    + destruct f'; try contradiction; rle_ok.
    + exact I.
  - intros p p' r Hp; destruct p; simpl in Hp |- *.
    + subst; rle_ok.
    + destruct p'; try contradiction; destruct Hp as (<- & Hd & <- & Hp).
      destruct t; try rle_ok.
      destruct r; [apply Hev; assumption | apply Hev; assumption |].
      apply Hre; [exact Hp | apply dscons_seq; exact Hd].
    + destruct p'; try contradiction; rle_ok.
    + destruct p'; try contradiction; rle_ok.
    + destruct p'; try contradiction; apply Hp.
    + destruct p'; try contradiction; rle_ok.
    + destruct p'; try contradiction; rle_ok.
    + destruct p'; try contradiction; rle_ok.
    + exact I.
  - intros C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    assert (Hneu : forall e,
      rle (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                 readback n C (econs vtrue rho) delta w1,
                 readback n C (econs vfalse rho) delta w2 with
           | Some C', Some v1, Some v2 => reflect n C (econs b rho) delta (tif C' e v1 v2)
           | _, _, _ => RBot end)
          (match readback_ty m C (econs vvar0 (renv S rho')) delta',
                 readback m C (econs vtrue rho') delta' w1',
                 readback m C (econs vfalse rho') delta' w2' with
           | Some C', Some v1, Some v2 => reflect m C (econs b' rho') delta' (tif C' e v1 v2)
           | _, _, _ => RBot end)).
    { intros e.
      destruct (readback_ty n C _ delta) eqn:E1; [| exact I].
      destruct (readback n C (econs vtrue rho) delta w1) eqn:E2; [| exact I].
      destruct (readback n C (econs vfalse rho) delta w2) eqn:E3; [| exact I].
      rewrite (Hrt _ _ _ _ _ _
        (env_le_econs _ _ _ _ (vle_refl _) (env_le_renv _ _ _ Hr)) Hd E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_le_econs _ _ _ _ (vle_refl _) Hr) Hd Hw1 E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_le_econs _ _ _ _ (vle_refl _) Hr) Hd Hw2 E3).
      apply Hre; [apply env_le_econs |]; assumption. }
    pose proof (Hb dvar) as Hb0; destruct (b dvar) as [e | | | | | | | |]; simpl in Hb0.
    + rewrite Hb0; destruct e; try exact (Hneu _); [apply Hw1 | apply Hw2].
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + destruct (b' dvar); try contradiction; rle_ok.
    + exact I.
  - intros C rho rho' delta delta' wb wb' wl wl' x x' Hr Hd Hwb Hwl Hx; simpl.
    assert (Hneu : forall e,
      rle (match readback_ty n C (econs vvar0 (renv S rho)) delta,
                 readback n C (econs vbase rho) delta wb,
                 readback n C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
                   (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) with
           | Some C', Some b', Some l' => reflect n C (econs x rho) delta (s1ind C' b' l' e)
           | _, _, _ => RBot end)
          (match readback_ty m C (econs vvar0 (renv S rho')) delta',
                 readback m C (econs vbase rho') delta' wb',
                 readback m C (econs vloop0 (venv dshift rho'))
                   (dcomp dshift delta')
                   (fun sigma => vpapp m (wl' (dcomp sigma dshift)) (sigma 0)) with
           | Some C', Some b', Some l' => reflect m C (econs x' rho') delta' (s1ind C' b' l' e)
           | _, _, _ => RBot end)).
    { intros e.
      destruct (readback_ty n C _ delta) eqn:E1; [| exact I].
      destruct (readback n C (econs vbase rho) delta wb) eqn:E2; [| exact I].
      destruct (readback n C (econs vloop0 _) _ _) eqn:E3; [| exact I].
      rewrite (Hrt _ _ _ _ _ _
        (env_le_econs _ _ _ _ (vle_refl _) (env_le_renv _ _ _ Hr)) Hd E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ (env_le_econs _ _ _ _ (vle_refl _) Hr) Hd Hwb E2).
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ _ _ E3);
        [apply env_le_econs; [apply vle_refl | apply env_le_venv, Hr] | | |].
      - apply dcomp_seq; [apply seq_refl | exact Hd].
      - intros sigma; apply Hpa, Hwl.
      - apply Hre; [apply env_le_econs |]; assumption. }
    pose proof (Hx dvar) as Hx0; destruct (x dvar) as [e | | | | | | r r' a t u | |];
      simpl in Hx0.
    + rewrite Hx0; destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa, Hwl.
    + destruct (x' dvar); try contradiction; rle_ok.
    + destruct (x' dvar); try contradiction; rle_ok.
    + destruct (x' dvar); try contradiction; rle_ok.
    + destruct (x' dvar); try contradiction; rle_ok.
    + destruct (x' dvar); try contradiction; rle_ok.
    + destruct (x' dvar) as [| | | | | | r2 r2' a2 t2 u2 | |]; try contradiction.
      destruct Hx0 as (<- & <- & <- & Ht & Hu).
      rewrite (ty_dsubst_ext C _ _ Hd).
      apply Hev; [| apply seq_refl].
      repeat apply env_le_econs; try assumption.
      intros sigma; simpl; intros s; apply Ht.
    + destruct (x' dvar); try contradiction; rle_ok.
    + exact I.
  - intros A rho rho' delta delta' e Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl.
    + rle_ok.
    + apply rle_ne; assumption.
    + apply rle_ne; assumption.
    + apply rle_ne; assumption.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
        [apply Hre; assumption | apply rle_ne; assumption].
    + rle_ok.
    + rle_ok.
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |]; simpl in Hc.
      * rewrite Hc; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction; rle_ok.
      * destruct (eval m c rho' delta' dvar); try contradiction.
        destruct Hc as (<- & Hd0 & Hr0); apply Hre; [exact Hr0 | exact Hd0].
      * exact I.
  - intros a b H; destruct a; simpl in H |- *.
    + subst; rle_ok.
    + destruct b; try contradiction; destruct H as (<- & Hd & <- & H).
      destruct t; try rle_ok; apply Hre; assumption.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; destruct H; assumption.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + exact I.
  - intros a b x y H Hx; destruct a; simpl in H |- *.
    + subst; rle_ok.
    + destruct b; try contradiction; destruct H as (<- & Hd & <- & H).
      destruct t; try rle_ok; apply Hre; [apply env_le_econs |]; assumption.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; destruct H; assumption.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + exact I.
  - intros a b H; destruct a; simpl in H |- *.
    + subst; rle_ok.
    + destruct b; try contradiction; destruct H as (<- & Hd & <- & H).
      destruct t; try rle_ok; rewrite (csubst_ext _ _ c Hd); apply Hre; assumption.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; exact H.
    + destruct b; try contradiction; rle_ok.
    + destruct b; try contradiction; rle_ok.
    + exact I.
  - intros A rho rho' delta delta' v v' x Hr Hd Hv E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E |- *.
    + exact (rnfo_le _ _ _ (Hv dvar) E).
    + destruct (readback n B _ delta _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ Hd _ E1); [| | reflexivity].
      * apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
        apply env_le_renv, Hr.
      * intros sigma; apply Hap; [apply rle_ren, Hv |].
        apply vle_shift, Hvr; [apply env_le_renv, Hr | exact Hd].
    + destruct (readback n A rho delta _) eqn:E1; [| discriminate].
      destruct (readback n B _ delta _) eqn:E2; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd _ E1); [intros sigma; apply Hfs, Hv |].
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ Hd _ E2); [| | reflexivity].
      * apply env_le_econs; [intros sigma; apply Hfs, Hv | exact Hr].
      * intros sigma; apply Hsn; [apply Hv |].
        apply vle_shift; intros s; apply Hfs, Hv.
    + destruct (readback n A _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      unshelve erewrite (Hrb _ _ _ _ _ _ _ _ _ _ _ E1); [apply env_le_venv, Hr | | | reflexivity].
      * intros [| i]; [reflexivity | apply dcomp_seq; [apply seq_refl | exact Hd]].
      * intros sigma; apply Hpa, Hv.
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrb _ _ _ _ _ _ _ _ Hr Hd Hv E) |].
      destruct (rbsys _ _) eqn:E0; [| discriminate].
      destruct (readback n B _ _ _) eqn:E1; [| discriminate]; injection E as <-.
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hun _ _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) Hv) E1).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (env_le_venv _ _ _ Hr)
        (dcomp_seq _ _ _ _ (seq_refl _) Hd) (vle_shift _ _ _ Hv)) E0).
      reflexivity.
    + pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | r r' a t u | |];
        simpl in Hv0; try (destruct (v' dvar); try contradiction; exact E).
      * rewrite Hv0; exact E.
      * destruct (v' dvar) as [| | | | | | r2 r2' a2 t2 u2 | |]; try contradiction.
        destruct Hv0 as (<- & <- & <- & Ht & Hu).
        destruct (rsys _ _) eqn:E0; [| discriminate].
        destruct (readback n TS1 rho delta u) eqn:E1; [| discriminate].
        rewrite (Hrb _ _ _ _ _ _ _ _ Hr Hd Hu E1).
        assert (Ht' : vle t t2) by exact Ht.
        rewrite (rsys_le _ _
          (fun e => readback m TS1 rho' delta' (vshift (dup (face_mgu e)) t2)) _
          (fun e y => Hrb _ _ _ _ _ _ _ y Hr Hd (vle_shift _ _ _ Ht')) E0).
        exact E.
      * discriminate.
    + pose proof (Hv dvar) as Hv0; destruct (v dvar) as [t | | | | | | | A rho0 d0 |];
        simpl in Hv0; try (destruct (v' dvar); try contradiction; exact E).
      * rewrite Hv0; exact E.
      * destruct (v' dvar); try contradiction.
        destruct Hv0 as (<- & Hd0 & Hr0); exact (Hrc _ _ _ _ _ _ _ Hr0 Hd0 E).
      * discriminate.
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |];
        simpl in Hc; try (destruct (eval m c rho' delta' dvar); try contradiction; exact E).
      * rewrite Hc; exact (rnfo_le _ _ _ (Hv dvar) E).
      * destruct (eval m c rho' delta' dvar); try contradiction.
        destruct Hc as (<- & Hd0 & Hr0); exact (Hrb _ _ _ _ _ _ _ _ Hr0 Hd0 Hv E).
      * discriminate.
  - intros A rho rho' delta delta' X Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c]; simpl in E |- *.
    + exact E.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrt _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_ty n A rho delta) eqn:E1; [| discriminate].
      destruct (readback_ty n B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrt _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_ty n A _ _) eqn:E1; [| discriminate].
      destruct (readback n A rho _ (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho _ (eval n a1 rho delta)) eqn:E3; [| discriminate].
      assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                     (dscons (dvar 0) (dcomp dshift delta')))
        by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
      rewrite (Hrt _ _ _ _ _ _ (env_le_venv _ _ _ Hr) Hs E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
    + rewrite (csubst_ext _ _ a Hd) in E; destruct (decide _ _);
        [exact (Hrt _ _ _ _ _ _ Hr Hd E) |].
      destruct (rbsys_ty _ _) eqn:E0; [| discriminate].
      destruct (rbsys _ _) eqn:E2; [| discriminate].
      destruct (readback_ty n B _ _) eqn:E1; [| discriminate].
      pose proof (fun e => env_le_venv (face_mgu e) _ _ Hr) as Hr'.
      pose proof (fun e => dcomp_seq _ (face_mgu e) _ _ (seq_refl _) Hd) as Hd'.
      rewrite (Hrt _ _ _ _ _ _ Hr Hd E1).
      rewrite (rbsys_ty_mono _ _ _ _ (fun e x => Hrt _ _ _ _ _ x (Hr' e) (Hd' e)) E0).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (Hr' e) (Hd' e)
        (Hev _ _ _ _ _ (Hr' e) (Hd' e))) E2).
      exact E.
    + exact E.
    + exact E.
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n c rho delta dvar) as [| | | | | | | A rho0 d0 |];
        simpl in Hc; try (destruct (eval m c rho' delta' dvar); try contradiction; exact E).
      * rewrite Hc; exact E.
      * destruct (eval m c rho' delta' dvar); try contradiction.
        destruct Hc as (<- & Hd0 & Hr0); exact (Hrt _ _ _ _ _ _ Hr0 Hd0 E).
      * discriminate.
  - intros l A rho rho' delta delta' x Hr Hd E;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c]; simpl in E |- *.
    + exact E.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback_code n l B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrc _ _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_code n l A rho delta) eqn:E1; [| discriminate].
      destruct (readback_code n l B _ delta) eqn:E2; [| discriminate].
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      unshelve erewrite (Hrc _ _ _ _ _ _ _ _ Hd E2); [| exact E].
      apply env_le_econs; [apply Hvr; [apply env_le_renv, Hr | exact Hd] |].
      apply env_le_renv, Hr.
    + destruct (readback_code n l A _ _) eqn:E1; [| discriminate].
      destruct (readback n A rho _ (eval n a0 rho delta)) eqn:E2; [| discriminate].
      destruct (readback n A rho _ (eval n a1 rho delta)) eqn:E3; [| discriminate].
      assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                     (dscons (dvar 0) (dcomp dshift delta')))
        by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
      rewrite (Hrc _ _ _ _ _ _ _ (env_le_venv _ _ _ Hr) Hs E1).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E2).
      rewrite (Hrb _ _ _ _ _ _ _ _ Hr (dscons_seq _ _ _ Hd) (Hev _ _ _ _ _ Hr Hd) E3).
      exact E.
    + rewrite (csubst_ext _ _ c Hd) in E; destruct (decide _ _);
        [exact (Hrc _ _ _ _ _ _ _ Hr Hd E) |].
      destruct (rbsys (fun e => readback_code _ _ _ _ _) _) eqn:E0; [| discriminate].
      destruct (rbsys (fun e => readback _ _ _ _ _) _) eqn:E2; [| discriminate].
      destruct (readback_code n l B rho delta) eqn:E1; [| discriminate].
      pose proof (fun e => env_le_venv (face_mgu e) _ _ Hr) as Hr'.
      pose proof (fun e => dcomp_seq _ (face_mgu e) _ _ (seq_refl _) Hd) as Hd'.
      rewrite (Hrc _ _ _ _ _ _ _ Hr Hd E1).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrc _ _ _ _ _ _ x (Hr' e) (Hd' e)) E0).
      rewrite (rbsys_mono _ _ _ _ (fun e x => Hrb _ _ _ _ _ _ _ x (Hr' e) (Hd' e)
        (Hev _ _ _ _ _ (Hr' e) (Hd' e))) E2).
      exact E.
    + exact E.
    + exact E.
    + exact (Hrb _ _ _ _ _ _ _ _ Hr Hd (Hev _ _ _ _ _ Hr Hd) E).
Qed.


(** * Components

    The components of [fuel_mono], stated once, so that a conjunct
    added to it changes this file only. *)

Corollary eval_le n m t rho rho' delta sigma : n <= m -> env_le rho rho' ->
  rle (eval n t rho delta sigma) (eval m t rho' delta sigma).
Proof. intros Hl Hr; apply (proj1 (fuel_mono n m Hl)); [exact Hr | apply seq_refl]. Qed.

Corollary vcom_el_le n m ca ca' c rho rho' d d' r r' a T T' w w' : n <= m ->
  rle ca ca' -> env_le rho rho' -> seq d d' -> vle T T' -> vle w w' ->
  rle (vcom_el n ca c rho d r r' a T w) (vcom_el m ca' c rho' d' r r' a T' w').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & H & _); apply H. Qed.

Corollary vunglue_at_le n m a rho rho' delta delta' wf wf' g g' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle wf wf' -> vle g g' ->
  vle (vunglue_at n a rho delta wf g) (vunglue_at m a rho' delta' wf' g').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & H & _); apply H. Qed.

Corollary vapp_le n m f f' a a' : n <= m -> rle f f' -> vle a a' ->
  rle (vapp n f a) (vapp m f' a').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & H & _); apply H. Qed.

Corollary vpapp_le n m p p' r : n <= m -> rle p p' -> rle (vpapp n p r) (vpapp m p' r).
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & H & _); apply H. Qed.

Corollary vif_le n m C rho rho' delta delta' b b' w1 w1' w2 w2' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle b b' -> vle w1 w1' -> vle w2 w2' ->
  rle (vif n C rho delta b w1 w2) (vif m C rho' delta' b' w1' w2').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary vs1ind_le n m C rho rho' delta delta' wb wb' wl wl' x x' : n <= m ->
  env_le rho rho' -> seq delta delta' -> vle wb wb' -> vle wl wl' -> vle x x' ->
  rle (vs1ind n C rho delta wb wl x) (vs1ind m C rho' delta' wb' wl' x').
Proof. intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & H & _); apply H. Qed.

Corollary reflect_le n m A rho rho' delta delta' e : n <= m ->
  env_le rho rho' -> seq delta delta' ->
  rle (reflect n A rho delta e) (reflect m A rho' delta' e).
Proof.
  intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary vfst_le n m a b : n <= m -> rle a b -> rle (vfst n a) (vfst m b).
Proof.
  intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary vsnd_le n m a b x y : n <= m -> rle a b -> vle x y ->
  rle (vsnd n a x) (vsnd m b y).
Proof.
  intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _);
    apply H.
Qed.

Corollary vunglue_le n m a b : n <= m -> rle a b -> rle (vunglue n a) (vunglue m b).
Proof.
  intros Hl; destruct (fuel_mono n m Hl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _);
    apply H.
Qed.

Corollary readback_le n m A rho rho' delta delta' v v' x :
  n <= m -> env_le rho rho' -> seq delta delta' -> vle v v' ->
  readback n A rho delta v = Some x -> readback m A rho' delta' v' = Some x.
Proof.
  intros Hl; destruct (fuel_mono n m Hl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary readback_ty_le n m A rho rho' delta delta' X :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X.
Proof.
  intros Hl; destruct (fuel_mono n m Hl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); apply H.
Qed.

Corollary readback_code_le n m l A rho rho' delta delta' x :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_code n l A rho delta = Some x -> readback_code m l A rho' delta' = Some x.
Proof.
  intros Hl; destruct (fuel_mono n m Hl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); apply H.
Qed.

Corollary vreflect_le n m A rho rho' delta delta' e : n <= m ->
  env_le rho rho' -> seq delta delta' ->
  vle (vreflect n A rho delta e) (vreflect m A rho' delta' e).
Proof.
  intros Hl Hr Hd sigma; apply reflect_le;
    [exact Hl | apply env_le_venv, Hr | apply dcomp_seq; [apply seq_refl | exact Hd]].
Qed.

(** The environment of a context reflects its variables, so it grows
    with the fuel. *)
Lemma env_le_env n m Gamma xi : n <= m -> env_le (env n Gamma xi) (env m Gamma xi).
Proof.
  intros Hl; revert xi; induction Gamma as [| A Gamma IH]; intros xi; simpl.
  - apply env_le_refl.
  - apply env_le_econs; [apply vreflect_le; [exact Hl | apply IH | apply seq_refl] | apply IH].
Qed.

(** * The normalization function *)

Corollary norm_mono n m Gamma A t x :
  n <= m -> norm n Gamma A t = Some x -> norm m Gamma A t = Some x.
Proof.
  intros Hm; unfold norm; apply readback_le;
    [exact Hm | apply env_le_env, Hm | apply seq_refl |].
  intros sigma; apply eval_le; [exact Hm | apply env_le_env, Hm].
Qed.

Corollary normty_mono n m Gamma A X :
  n <= m -> normty n Gamma A = Some X -> normty m Gamma A = Some X.
Proof.
  intros Hm; unfold normty; apply readback_ty_le;
    [exact Hm | apply env_le_env, Hm | apply seq_refl].
Qed.

(** Two fuels that suffice give the same normal form. *)
Corollary norm_fuel_irrel n m Gamma A t x y :
  norm n Gamma A t = Some x -> norm m Gamma A t = Some y -> x = y.
Proof.
  intros Ex Ey; destruct (Nat.le_ge_cases n m) as [H | H].
  - rewrite (norm_mono _ _ _ _ _ _ H Ex) in Ey; congruence.
  - rewrite (norm_mono _ _ _ _ _ _ H Ey) in Ex; congruence.
Qed.

Corollary normty_fuel_irrel n m Gamma A X Y :
  normty n Gamma A = Some X -> normty m Gamma A = Some Y -> X = Y.
Proof.
  intros Ex Ey; destruct (Nat.le_ge_cases n m) as [H | H].
  - rewrite (normty_mono _ _ _ _ _ H Ex) in Ey; congruence.
  - rewrite (normty_mono _ _ _ _ _ H Ey) in Ex; congruence.
Qed.

(** * Search *)

(** A value found at some fuel is found by searching the fuels in
    order (Stdlib's [ConstructiveEpsilon]). *)
Definition fuel_search {X} (f : nat -> option X) :
  (exists n v, f n = Some v) -> {v | exists n, f n = Some v}.
Proof.
  intros Ex.
  assert (Hd : forall n, {f n <> None} + {~ f n <> None}).
  { intros n; destruct (f n); [left; discriminate | right; tauto]. }
  destruct (constructive_indefinite_ground_description_nat _ Hd) as [n Hn].
  { destruct Ex as (n & v & E); exists n; rewrite E; discriminate. }
  destruct (f n) as [v |] eqn:E; [exact (exist _ v (ex_intro _ n E)) |].
  exfalso; exact (Hn eq_refl).
Defined. (* computes: a search, run by reduction *)
