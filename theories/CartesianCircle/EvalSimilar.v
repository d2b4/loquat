(** C3's evaluation under renaming of term variables and substitution
    of dimensions: the value of a term renamed by [ξ] and substituted by
    [τ] is similar (Similarity.v) to the term's value under the
    environment read through [ξ] and the stage composed with [τ];
    [unglue], application, path application, [if] and [s1ind] preserve
    similarity, and
    readback of similar values, at a type renamed and substituted
    alike, is equal.

    Source: Written here, following C2's EvalSimilar.v (CartesianCircle),
    with the cases of the circle: a stuck composition in the circle
    holds its tube and base as values, similar by the induction on the
    fuel, and [s1ind] on it evaluates [s1ind_com] in an environment
    that extends the similar ones by four values, so under the renaming
    [ξ] lifted four times. Through C2's it follows C1c's EvalSimilar.v
    (CartesianPiSigma) and C1b's
    EvalSubst.v (CartesianPaths), whose [eval_dsubst_all] and
    [eval_ren_all] C1c's restates for its closures and fuel, up to similarity rather than C1b's pointwise
    equality, and C1c's EvalRen.v, whose induction on the fuel, for all
    the functions at once, it follows. Neither renaming nor substitution
    of dimensions changes the shape of a term, so both sides use the
    same fuel.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.Similarity, CartesianCircle.Induction,
    CartesianCircle.ComGlueLaws, CartesianCircle.SyntaxLaws,
    CartesianCircle.ContextLaws, CartesianCircle.RenLaws, CartesianCircle.Evaluation,
    CartesianInterval.Faces, CartesianInterval.Decision,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianCircle Require Export Similarity.
From Loquat.CartesianCircle Require Import Evaluation Induction ComGlueLaws SyntaxLaws ContextLaws
  RenLaws.

(** * The theorem *)

(** [simpl] unfolds [rsim] at a known reading into an equation. *)
Local Ltac sim_refl := first [apply rsim_refl | reflexivity].

Theorem eval_sim n :
  (forall t xi tau rho rho' delta delta', env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
     vsim (eval n (tm_ren xi (tm_dsubst tau t)) rho delta) (eval n t rho' delta')) /\
  (forall xi tau a rho rho' delta delta' wf wf' g g', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim wf wf' -> vsim g g' ->
     vsim (vunglue_at n (csubst tau a) rho delta wf g) (vunglue_at n a rho' delta' wf' g')) /\
  (forall f f' a a', rsim f f' -> vsim a a' -> rsim (vapp n f a) (vapp n f' a')) /\
  (forall p p' r, rsim p p' -> rsim (vpapp n p r) (vpapp n p' r)) /\
  (forall C xi tau rho rho' delta delta' b b' w1 w1' w2 w2', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim b b' -> vsim w1 w1' -> vsim w2 w2' ->
     rsim (vif n (ty_ren (up_ren xi) (ty_dsubst tau C)) rho delta b w1 w2)
       (vif n C rho' delta' b' w1' w2')) /\
  (forall C xi tau rho rho' delta delta' wb wb' wl wl' x x', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim wb wb' -> vsim wl wl' -> vsim x x' ->
     rsim (vs1ind n (ty_ren (up_ren xi) (ty_dsubst tau C)) rho delta wb wl x)
       (vs1ind n C rho' delta' wb' wl' x')) /\
  (forall A xi tau rho rho' delta delta' v v', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim v v' ->
     readback n (ty_ren xi (ty_dsubst tau A)) rho delta v = readback n A rho' delta' v') /\
  (forall A xi tau rho rho' delta delta', env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
     readback_ty n (ty_ren xi (ty_dsubst tau A)) rho delta = readback_ty n A rho' delta').
Proof.
  induction n as [| n IH].
  { repeat split; intros; try intros ?; simpl; reflexivity. }
  destruct IH as (Hev & Hun & Hap & Hpa & Hif & Hs1 & Hrb & Hrt).
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - intros t xi tau rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u | a t b | a f g
                  | | r | C b l x];
      intros sigma; simpl; pose proof (seq_sim_comp sigma _ _ _ Hd) as Hsd.
    + exact (Hr k sigma).
    + reflexivity.
    + reflexivity.
    + apply Hif; [apply env_sim_venv, Hr | exact Hsd | ..];
        intros s; apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + exists xi, tau; split; [reflexivity | split; [exact Hsd | apply env_sim_venv, Hr]].
    + apply Hap; [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
      intros s; apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + split; apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + apply rsim_fst, (Hev _ xi tau _ _ _ _ Hr Hd).
    + apply rsim_snd; [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
      intros s; apply rsim_fst, (Hev _ xi tau _ _ _ _ Hr Hd).
    + intros s.
      apply (Hev _ xi (dup tau) _ _ _ _ (env_sim_venv _ _ _ _ Hr) (seq_sim_cons _ _ _ _ Hsd)).
    + rewrite (dsubst_sim _ _ _ r Hd); apply Hpa, (Hev _ xi tau _ _ _ _ Hr Hd).
    + destruct A as [| A B | A B | A a0 a1 | c T f B |]; simpl.
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_sim _ _ _ a Hsd).
        pose proof (env_sim_venv _ dshift _ _ (env_sim_venv _ sigma _ _ Hr)) as Hr'.
        pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hsd)) as Hu.
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        apply rsim_stuck; [| apply (Hev _ xi tau _ _ _ _ Hr Hd)].
        intros s; apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta))
                           (dup (dcomp sigma delta')) Hr' Hu).
      * rewrite <- tm_ren_com_pi, <- tm_dsubst_com_pi; apply (Hev _ xi tau _ _ _ _ Hr Hd).
      * rewrite <- tm_ren_com_sigma, <- tm_dsubst_com_sigma; apply (Hev _ xi tau _ _ _ _ Hr Hd).
      * rewrite <- tm_ren_com_path, <- tm_dsubst_com_path; apply (Hev _ xi tau _ _ _ _ Hr Hd).
      * pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hsd)) as Hu.
        rewrite (csubst_sim (dup (dcomp sigma delta)) (dup (dcomp sigma delta')) _ c Hu);
        destruct (decide _ _);
          [apply (Hev (com T r r' a t b) xi tau _ _ _ _ Hr Hd) |].
        rewrite <- tm_ren_com_glue, <- tm_dsubst_com_glue; apply (Hev _ xi tau _ _ _ _ Hr Hd).
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_sim _ _ _ a Hsd).
        pose proof (env_sim_venv _ dshift _ _ (env_sim_venv _ sigma _ _ Hr)) as Hr'.
        pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hsd)) as Hu.
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        repeat split; intros s;
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu)
          | apply (Hev _ xi tau _ _ _ _ Hr Hd)].
    + reflexivity.
    + rewrite (csubst_sim _ _ _ a Hsd); destruct (decide _ _);
        apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + rewrite (csubst_sim _ _ _ a Hsd); destruct (decide _ _);
        [| simpl]; apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + exact (Hun xi tau a _ _ _ _ _ _ _ _ Hr Hd (Hev _ xi tau _ _ _ _ Hr Hd)
               (Hev _ xi tau _ _ _ _ Hr Hd) sigma).
    + reflexivity.
    + rewrite (dsubst_sim _ _ _ r Hd); apply rsim_refl.
    + apply Hs1; [apply env_sim_venv, Hr | exact Hsd | ..]; intros s;
        [apply (Hev b xi tau _ _ _ _ Hr Hd) | apply (Hev (plam l) xi tau _ _ _ _ Hr Hd)
        | apply (Hev x xi tau _ _ _ _ Hr Hd)].
  - intros xi tau a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma; simpl.
    rewrite (csubst_sim _ _ _ a (seq_sim_comp sigma _ _ _ Hd)).
    destruct (decide _ _); [| apply rsim_unglue, Hg].
    apply Hap; [apply rsim_fst, Hwf | intros s; apply Hg].
  - intros f f' a a' Hf Ha;
      destruct f as [t | A rho delta e | t rho delta | a1 a2 | g | c | q q' c t u |]; simpl in Hf |- *.
    + rewrite Hf; sim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ Hf) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
      destruct A' as [| A B | A B | A a0 a1 | c T f B |]; simpl; try sim_refl.
      rewrite (Hrb A xi tau rho rho' delta delta' a a' Hr Hd Ha).
      destruct (readback n A rho' delta' a'); [| sim_refl].
      apply rsim_reflect; [apply env_sim_econs; assumption | exact Hd].
    + destruct f' as [| | t' rho' delta' | | | | |]; try contradiction.
      destruct Hf as (xi & tau & -> & Hd & Hr).
      exact (Hev t' (up_ren xi) tau (econs a rho) (econs a' rho') delta delta'
               (env_sim_econs _ _ _ _ _ Ha Hr) Hd dvar).
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + rewrite Hf; sim_refl.
  - intros p p' r Hp;
      destruct p as [t | A rho delta e | t rho delta | a1 a2 | g | c | q q' c t u |]; simpl in Hp |- *.
    + rewrite Hp; sim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ Hp) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
      destruct A' as [| A B | A B | A a0 a1 | c T f B |]; simpl; try sim_refl.
      destruct r; try apply (Hev _ xi tau _ _ _ _ Hr Hd).
      apply rsim_reflect; [exact Hr | apply seq_sim_cons, Hd].
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; apply Hp.
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; sim_refl.
    + rewrite Hp; sim_refl.
  - intros C xi tau rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    rewrite (Hrt C (up_ren xi) tau _ _ delta delta'
               (env_sim_econs _ _ _ _ _ (vsim_refl vvar0) (env_sim_renv _ S _ _ Hr)) Hd).
    rewrite (Hrb C (up_ren xi) tau _ _ delta delta' w1 w1'
               (env_sim_econs _ _ _ _ _ (vsim_refl vtrue) Hr) Hd Hw1).
    rewrite (Hrb C (up_ren xi) tau _ _ delta delta' w2 w2'
               (env_sim_econs _ _ _ _ _ (vsim_refl vfalse) Hr) Hd Hw2).
    pose proof (Hb dvar) as Hb0.
    destruct (b dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | g | c | q q' c t u |];
      simpl in Hb0;
      try (destruct (b' dvar); try contradiction; sim_refl).
    + rewrite Hb0; destruct e; try solve [apply Hw1 | apply Hw2];
        destruct (readback_ty n C (econs vvar0 (renv S rho')) delta'),
          (readback n C (econs vtrue rho') delta' w1'),
          (readback n C (econs vfalse rho') delta' w2'); try sim_refl;
        (apply rsim_reflect; [apply env_sim_econs; assumption | exact Hd]).
    + rewrite Hb0; sim_refl.
  - intros C xi tau rho rho' delta delta' wb wb' wl wl' x x' Hr Hd Hwb Hwl Hx; simpl.
    rewrite (Hrt C (up_ren xi) tau _ _ delta delta'
               (env_sim_econs _ _ _ _ _ (vsim_refl vvar0) (env_sim_renv _ S _ _ Hr)) Hd).
    rewrite (Hrb C (up_ren xi) tau _ _ delta delta' wb wb'
               (env_sim_econs _ _ _ _ _ (vsim_refl vbase) Hr) Hd Hwb).
    rewrite (Hrb C (up_ren xi) tau _ _ (dcomp dshift delta) (dcomp dshift delta')
               (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0))
               (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0))
               (env_sim_econs _ _ _ _ _ (vsim_refl vloop0) (env_sim_venv _ _ _ _ Hr))
               (seq_sim_comp _ _ _ _ Hd) (fun s => Hpa _ _ _ (Hwl _))).
    pose proof (Hx dvar) as Hx0.
    destruct (x dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | g | c | q q' c t u |];
      simpl in Hx0; try (destruct (x' dvar); try contradiction; sim_refl).
    + rewrite Hx0.
      assert (Hneu : forall e', rsim
        (match readback_ty n C (econs vvar0 (renv S rho')) delta',
               readback n C (econs vbase rho') delta' wb',
               readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
                 (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) with
         | Some C', Some b', Some l' =>
             rreflect (ty_ren (up_ren xi) (ty_dsubst tau C)) (econs x rho) delta (s1ind C' b' l' e')
         | _, _, _ => RBot end)
        (match readback_ty n C (econs vvar0 (renv S rho')) delta',
               readback n C (econs vbase rho') delta' wb',
               readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
                 (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) with
         | Some C', Some b', Some l' => rreflect C (econs x' rho') delta' (s1ind C' b' l' e')
         | _, _, _ => RBot end)).
      { intros e'; destruct (readback_ty n C (econs vvar0 (renv S rho')) delta'),
          (readback n C (econs vbase rho') delta' wb'),
          (readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
             (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0))); try sim_refl.
        apply rsim_reflect; [apply env_sim_econs; assumption | exact Hd]. }
      destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa, Hwl.
    + destruct (x' dvar) as [| | | | | | q2 q2' c2 t2 u2 |]; try contradiction.
      destruct Hx0 as (<- & <- & <- & Ht & Hu).
      pose proof (Hev (s1ind_com (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta' C)) (var 2)
                         (papp (var 3) (dvar 0)) q q' c (papp (var 1) (dvar 0)) (var 0))
                    (up_ren (up_ren (up_ren (up_ren xi)))) dvar
                    (econs u (econs (vtube t) (econs wb (econs wl rho))))
                    (econs u2 (econs (vtube t2) (econs wb' (econs wl' rho')))) dvar dvar)
        as H.
      rewrite tm_dsubst_id, tm_ren_s1ind_com in H; cbn [tm_ren up_ren] in H.
      replace (ty_ren (up_ren (fun k => S (S (S (S k)))))
                 (ty_dsubst delta (ty_ren (up_ren xi) (ty_dsubst tau C))))
        with (ty_ren (up_ren (up_ren (up_ren (up_ren (up_ren xi)))))
                (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta' C))).
      * apply H; [| intros i; reflexivity].
        repeat apply env_sim_econs; try assumption; apply vsim_tube; exact Ht.
      * rewrite ty_dsubst_ren, ty_dsubst_comp, !ty_ren_up_comp,
          (ty_dsubst_ext C (fun n => dsubst delta (tau n)) delta' Hd).
        apply ty_ren_ext; intros [| k]; reflexivity.
    + rewrite Hx0; reflexivity.
  - intros A xi tau rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1 | a T f B |]; simpl.
    + apply rnfo_sim, Hv.
    + pose proof (env_sim_renv _ S _ _ Hr) as HrS.
      rewrite (Hrb B (up_ren xi) tau
                 (econs (vreflect (ty_ren xi (ty_dsubst tau A)) (renv S rho) delta (var 0))
                    (renv S rho))
                 (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho')) delta delta'
                 (fun sigma => vapp n (rd_ren S (v sigma))
                    (vshift sigma (vreflect (ty_ren xi (ty_dsubst tau A)) (renv S rho) delta
                                     (var 0))))
                 (fun sigma => vapp n (rd_ren S (v' sigma))
                    (vshift sigma (vreflect A (renv S rho') delta' (var 0)))));
        [reflexivity | apply env_sim_econs; [apply vsim_reflect |]; assumption | exact Hd |].
      intros s; apply Hap; [apply rsim_ren, Hv |].
      intros s'; apply (vsim_reflect xi tau A _ _ _ _ (var 0) HrS Hd).
    + rewrite (Hrb A xi tau rho rho' delta delta' (fun s => vfst (v s)) (fun s => vfst (v' s))
                 Hr Hd (fun s => rsim_fst _ _ (Hv s))).
      rewrite (Hrb B (up_ren xi) tau (econs (fun s => vfst (v s)) rho)
                 (econs (fun s => vfst (v' s)) rho') delta delta'
                 (fun s => vsnd (v s) (vshift s (fun s => vfst (v s))))
                 (fun s => vsnd (v' s) (vshift s (fun s => vfst (v' s))))
                 (env_sim_econs _ _ _ _ _ (fun s => rsim_fst _ _ (Hv s)) Hr) Hd
                 (fun s => rsim_snd _ _ _ _ (Hv s) (fun s' => rsim_fst _ _ (Hv _)))).
      reflexivity.
    + rewrite (Hrb A xi (dup tau) (venv dshift rho) (venv dshift rho')
                 (dscons (dvar 0) (dcomp dshift delta)) (dscons (dvar 0) (dcomp dshift delta'))
                 (fun s => vpapp n (v (dcomp s dshift)) (s 0))
                 (fun s => vpapp n (v' (dcomp s dshift)) (s 0)) (env_sim_venv _ _ _ _ Hr)
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) (fun s => Hpa _ _ _ (Hv _))).
      reflexivity.
    + rewrite (csubst_sim _ _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (Hrb B xi tau rho rho' delta delta' _ _ Hr Hd
                 (Hun xi tau a _ _ _ _ _ _ _ _ Hr Hd (Hev f xi tau _ _ _ _ Hr Hd) Hv)).
      rewrite (rbsys_ext _ (fun e => readback n T (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')
                                      (vshift (face_mgu e) v'))); [reflexivity |].
      intros e; apply Hrb; [apply env_sim_venv, Hr | apply seq_sim_comp, Hd | intros s; apply Hv].
    + pose proof (Hv dvar) as Hv0.
      destruct (v dvar) as [t | A rho1 delta1 e | t rho1 delta1 | a1 a2 | g | c | q q' c t u |];
        simpl in Hv0; try (destruct (v' dvar); try contradiction; reflexivity).
      * rewrite Hv0; reflexivity.
      * destruct (v' dvar) as [| | | | | | q2 q2' c2 t2 u2 |]; try contradiction.
        destruct Hv0 as (<- & <- & <- & Ht & Hu).
        pose proof (Hrb TS1 xi tau rho rho' delta delta' u u2 Hr Hd Hu) as E; cbn in E; rewrite E.
        rewrite (rsys_ext _ _ (fun e => readback n TS1 rho' delta' (vshift (dup (face_mgu e)) t2)));
          [reflexivity |].
        intros e _; exact (Hrb TS1 xi tau rho rho' delta delta' _ _ Hr Hd (fun s => Ht _)).
      * rewrite Hv0; reflexivity.
  - intros A xi tau rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B |]; simpl.
    + reflexivity.
    + pose proof (env_sim_renv _ S _ _ Hr) as HrS.
      rewrite (Hrt A xi tau rho rho' delta delta' Hr Hd),
        (Hrt B (up_ren xi) tau _ (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho'))
           delta delta' (env_sim_econs _ _ _ _ _ (vsim_reflect _ _ _ _ _ _ _ _ HrS Hd) HrS) Hd).
      reflexivity.
    + pose proof (env_sim_renv _ S _ _ Hr) as HrS.
      rewrite (Hrt A xi tau rho rho' delta delta' Hr Hd),
        (Hrt B (up_ren xi) tau _ (econs (vreflect A (renv S rho') delta' (var 0)) (renv S rho'))
           delta delta' (env_sim_econs _ _ _ _ _ (vsim_reflect _ _ _ _ _ _ _ _ HrS Hd) HrS) Hd).
      reflexivity.
    + rewrite (Hrt A xi (dup tau) (venv dshift rho) (venv dshift rho') _ _
                 (env_sim_venv _ _ _ _ Hr) (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd))),
        (Hrb A xi (dup tau) rho rho' (dscons d0 delta) (dscons d0 delta') _ _ Hr
           (seq_sim_cons _ _ _ _ Hd) (Hev a0 xi tau _ _ _ _ Hr Hd)),
        (Hrb A xi (dup tau) rho rho' (dscons d1 delta) (dscons d1 delta') _ _ Hr
           (seq_sim_cons _ _ _ _ Hd) (Hev a1 xi tau _ _ _ _ Hr Hd)).
      reflexivity.
    + rewrite (csubst_sim _ _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
      rewrite (Hrt B xi tau rho rho' delta delta' Hr Hd).
      assert (He : forall e, env_sim xi (venv (face_mgu e) rho) (venv (face_mgu e) rho'))
        by (intros e; apply env_sim_venv, Hr).
      pose proof (fun e => seq_sim_comp (face_mgu e) _ _ _ Hd) as Hs.
      rewrite (rbsys_ty_ext _ (fun e => readback_ty n T (venv (face_mgu e) rho')
                                         (dcomp (face_mgu e) delta')));
        [| intros e; apply Hrt; [apply He | apply Hs]].
      rewrite (rbsys_ext _ (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')
                                      (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta'))));
        [reflexivity |].
      intros e; rewrite <- ty_ren_equiv, <- ty_dsubst_equiv.
      apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]].
    + reflexivity.
Qed.

(** * Corollaries *)

Corollary eval_ren_sim n t xi rho delta :
  vsim (eval n (tm_ren xi t) rho delta) (eval n t (fun k => rho (xi k)) delta).
Proof.
  rewrite <- (tm_dsubst_id t) at 1.
  apply (proj1 (eval_sim n)); [intros k; apply vsim_refl | intros i; reflexivity].
Qed.

Corollary eval_dsubst_sim n t tau rho delta :
  vsim (eval n (tm_dsubst tau t) rho delta) (eval n t rho (dcomp delta tau)).
Proof.
  rewrite <- (tm_ren_id (tm_dsubst tau t)).
  apply (proj1 (eval_sim n)); [apply env_sim_refl | intros i; reflexivity].
Qed.

(** Similar values read back alike. *)
Corollary readback_sim n A rho delta v v' :
  vsim v v' -> readback n A rho delta v = readback n A rho delta v'.
Proof.
  intros Hv.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim n))))))) A (fun k => k) dvar
                rho rho delta delta v v' (env_sim_refl rho) (fun i => eq_refl) Hv) as H.
  rewrite ty_dsubst_id, ty_ren_id in H; exact H.
Qed.

Corollary readback_ty_ren n A xi rho delta :
  readback_ty n (ty_ren xi A) rho delta = readback_ty n A (fun k => rho (xi k)) delta.
Proof.
  rewrite <- (ty_dsubst_id A) at 1.
  apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim n))))))));
    [intros k; apply vsim_refl | intros i; reflexivity].
Qed.

Corollary readback_ty_dsubst n A tau rho delta :
  readback_ty n (ty_dsubst tau A) rho delta = readback_ty n A rho (dcomp delta tau).
Proof.
  rewrite <- (ty_ren_id (ty_dsubst tau A)).
  apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim n))))))));
    [apply env_sim_refl | intros i; reflexivity].
Qed.
