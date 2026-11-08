(** C5's evaluation under renaming of term variables and substitution
    of dimensions: the value of a term renamed by [ξ] and substituted by
    [τ] is similar (Similarity.v) to the term's value under the
    environment read through [ξ] and the stage composed with [τ]; the
    compositions at a decoding, a sum and an identity type, [natrec],
    [emptyrec], [sumrec], [idJ], [unglue], application, path
    application, [if], [s1ind], reflection and the projections preserve
    similarity, and readback of similar values, and of codes, at a type
    renamed and substituted alike, is equal.

    Source: Written here, following C4's EvalSimilar.v
    (CartesianUniverses), with the cases of C5's new types and
    eliminators, and through it C2's, C1c's and C1b's EvalSubst.v
    (CartesianPaths), by induction on the fuel. Neither renaming nor
    substitution of dimensions changes the shape of a term, so both
    sides use the same fuel. The composition of payloads at a sum and
    an identity type holds a type [part_ty], renamed past its two new
    variables.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export Similarity.
From Loquat.CartesianTarget Require Import RenLaws TypingLaws.

(** * Types under a composition's new variables *)

Lemma part_ty_sim d d' xi tau X : seq (dcomp d tau) d' ->
  part_ty d (ty_ren xi (ty_dsubst (dup tau) X)) = ty_ren (up_ren (up_ren xi)) (part_ty d' X).
Proof.
  intros Hd; unfold part_ty.
  rewrite ty_dsubst_ren, ty_dsubst_comp,
    (ty_dsubst_ext X (fun k => dsubst (dup d) (dup tau k)) (dup d') (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd))),
    !ty_ren_comp; reflexivity.
Qed.

Lemma part_tm_sim d d' xi tau t : seq (dcomp d tau) d' ->
  part_tm d (tm_ren xi (tm_dsubst (dup tau) t)) = tm_ren (up_ren (up_ren xi)) (part_tm d' t).
Proof.
  intros Hd; unfold part_tm.
  rewrite tm_dsubst_ren, tm_dsubst_comp,
    (tm_dsubst_ext t (fun k => dsubst (dup d) (dup tau k)) (dup d') (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd))),
    !tm_ren_comp; reflexivity.
Qed.

Lemma ty_dshift_sim xi tau A :
  ty_dshift (ty_ren xi (ty_dsubst tau A)) = ty_ren xi (ty_dsubst (dup tau) (ty_dshift A)).
Proof.
  rewrite <- ty_ren_dshift; unfold ty_dshift; rewrite !ty_dsubst_comp.
  apply (f_equal (ty_ren xi)), ty_dsubst_ext; intros i; reflexivity.
Qed.

Lemma ty_sim_dsubst delta delta' xi tau X : seq (dcomp delta tau) delta' ->
  ty_dsubst delta (ty_ren xi (ty_dsubst tau X)) = ty_ren xi (ty_dsubst delta' X).
Proof. intros Hd; rewrite ty_dsubst_ren, ty_dsubst_comp, (ty_dsubst_ext X (fun k => dsubst delta (tau k)) _ Hd); reflexivity. Qed.

Lemma tm_sim_dsubst delta delta' xi tau t : seq (dcomp delta tau) delta' ->
  tm_dsubst delta (tm_ren xi (tm_dsubst tau t)) = tm_ren xi (tm_dsubst delta' t).
Proof. intros Hd; rewrite tm_dsubst_ren, tm_dsubst_comp, (tm_dsubst_ext t (fun k => dsubst delta (tau k)) _ Hd); reflexivity. Qed.

(** * The theorem *)

(** [simpl] unfolds [rsim] at a known reading into an equation. *)
Local Ltac sim_refl := first [apply rsim_refl | reflexivity].

Theorem eval_sim n :
  (forall t xi tau rho rho' delta delta', env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
     vsim (eval n (tm_ren xi (tm_dsubst tau t)) rho delta) (eval n t rho' delta')) /\
  (forall ca ca' c xi tau rho rho' d d' r r' a T T' w w', rsim ca ca' -> env_sim xi rho rho' ->
     seq (dcomp d tau) d' -> vsim T T' -> vsim w w' ->
     rsim (vcom_el n ca (tm_ren xi (tm_dsubst (dup tau) c)) rho d r r' a T w)
       (vcom_el n ca' c rho' d' r r' a T' w')) /\
  (forall A B xi tau rho rho' d d' r r' a T T' w w', env_sim xi rho rho' ->
     seq (dcomp d tau) d' -> vsim T T' -> vsim w w' ->
     rsim (vcom_sum n (ty_ren xi (ty_dsubst (dup tau) A)) (ty_ren xi (ty_dsubst (dup tau) B))
             rho d r r' a T w)
       (vcom_sum n A B rho' d' r r' a T' w')) /\
  (forall A a0 a1 xi tau rho rho' d d' r r' a T T' w w', env_sim xi rho rho' ->
     seq (dcomp d tau) d' -> vsim T T' -> vsim w w' ->
     rsim (vcom_id n (ty_ren xi (ty_dsubst (dup tau) A)) (tm_ren xi (tm_dsubst (dup tau) a0))
             (tm_ren xi (tm_dsubst (dup tau) a1)) rho d r r' a T w)
       (vcom_id n A a0 a1 rho' d' r r' a T' w')) /\
  (forall C s xi tau rho rho' delta delta' wz wz' x x', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim wz wz' -> vsim x x' ->
     rsim (vnatrec n (ty_ren (up_ren xi) (ty_dsubst tau C))
             (tm_ren (up_ren (up_ren xi)) (tm_dsubst tau s)) rho delta wz x)
       (vnatrec n C s rho' delta' wz' x')) /\
  (forall C xi tau rho rho' delta delta' x x', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim x x' ->
     rsim (vemptyrec n (ty_ren (up_ren xi) (ty_dsubst tau C)) rho delta x)
       (vemptyrec n C rho' delta' x')) /\
  (forall C l r xi tau rho rho' delta delta' x x', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim x x' ->
     rsim (vsumrec n (ty_ren (up_ren xi) (ty_dsubst tau C)) (tm_ren (up_ren xi) (tm_dsubst tau l))
             (tm_ren (up_ren xi) (tm_dsubst tau r)) rho delta x)
       (vsumrec n C l r rho' delta' x')) /\
  (forall A C c xi tau rho rho' delta delta' x x', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim x x' ->
     rsim (vidJ n (ty_ren xi (ty_dsubst tau A)) (ty_ren (up_ren xi) (ty_dsubst tau C))
             (tm_ren xi (tm_dsubst tau c)) rho delta x)
       (vidJ n A C c rho' delta' x')) /\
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
  (forall A xi tau rho rho' delta delta' e, env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' ->
     rsim (reflect n (ty_ren xi (ty_dsubst tau A)) rho delta e) (reflect n A rho' delta' e)) /\
  (forall a b, rsim a b -> rsim (vfst n a) (vfst n b)) /\
  (forall a b x y, rsim a b -> vsim x y -> rsim (vsnd n a x) (vsnd n b y)) /\
  (forall a b, rsim a b -> rsim (vunglue n a) (vunglue n b)) /\
  (forall A xi tau rho rho' delta delta' v v', env_sim xi rho rho' ->
     seq (dcomp delta tau) delta' -> vsim v v' ->
     readback n (ty_ren xi (ty_dsubst tau A)) rho delta v = readback n A rho' delta' v') /\
  (forall A xi tau rho rho' delta delta', env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
     readback_ty n (ty_ren xi (ty_dsubst tau A)) rho delta = readback_ty n A rho' delta') /\
  (forall l A xi tau rho rho' delta delta', env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
     readback_code n l (ty_ren xi (ty_dsubst tau A)) rho delta = readback_code n l A rho' delta').
Proof.
  induction n as [| n IH].
  { repeat split; intros; try intros ?; simpl; reflexivity. }
  destruct IH as (Hev & Hce & Hcs & Hci & Hnr & Hem & Hsr & Hid & Hun & Hap & Hpa & Hif & Hs1
                  & Hre & Hfs & Hsn & Hug & Hrb & Hrt & Hrc).
  (* A term renamed, evaluated at the identity stage. *)
  assert (Hev0 : forall t xi rho rho', env_sim xi rho rho' ->
    vsim (eval n (tm_ren xi t) rho dvar) (eval n t rho' dvar)).
  { intros t xi rho rho' H0; pose proof (Hev t xi dvar rho rho' dvar dvar H0 (fun i => eq_refl)) as H;
      rewrite tm_dsubst_id in H; exact H. }
  (* The variable [0] reflected at every stage, past a binder. *)
  assert (Hvr : forall A xi tau rho rho' delta delta', env_sim xi rho rho' ->
    seq (dcomp delta tau) delta' ->
    vsim (fun sigma => reflect n (ty_ren xi (ty_dsubst tau A)) (venv sigma (renv S rho))
                         (dcomp sigma delta) (var 0))
         (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))).
  { intros A xi tau rho rho' delta delta' Hr Hd s; apply Hre;
      [apply env_sim_venv, env_sim_renv, Hr | apply seq_sim_comp, Hd]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]]]]]]]]].
  - intros t xi tau rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                    | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                    | a | | t | C z s t | C t | | t | t | C l r t | a p | A C c p | l | l | l
                    | a b | a a0 a1];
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
    + apply Hfs, (Hev _ xi tau _ _ _ _ Hr Hd).
    + apply Hsn; [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
      intros s; apply Hfs, (Hev _ xi tau _ _ _ _ Hr Hd).
    + intros s.
      apply (Hev _ xi (dup tau) _ _ _ _ (env_sim_venv _ _ _ _ Hr) (seq_sim_cons _ _ _ _ Hsd)).
    + rewrite (dsubst_sim _ _ _ r Hd); apply Hpa, (Hev _ xi tau _ _ _ _ Hr Hd).
    + pose proof (env_sim_venv _ dshift _ _ (env_sim_venv _ sigma _ _ Hr)) as Hr'.
      pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hsd)) as Hu.
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1]; simpl.
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_conj_sim _ _ _ a Hsd).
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
      * rewrite (csubst_conj_sim (dup (dcomp sigma delta)) (dup (dcomp sigma delta')) _ c Hu);
        destruct (decide _ _);
          [apply (Hev (com T r r' a t b) xi tau _ _ _ _ Hr Hd) |].
        rewrite <- tm_ren_com_glue, <- tm_dsubst_com_glue; apply (Hev _ xi tau _ _ _ _ Hr Hd).
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_conj_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        repeat split; intros s;
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu)
          | apply (Hev _ xi tau _ _ _ _ Hr Hd)].
      * rewrite <- tm_ren_com_u, <- tm_dsubst_com_u; apply (Hev _ xi tau _ _ _ _ Hr Hd).
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_conj_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        apply Hce; [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta))
                             (dup (dcomp sigma delta')) Hr' Hu)
                   | apply env_sim_venv, Hr | exact Hsd | intros s
                   | intros s; apply (Hev _ xi tau _ _ _ _ Hr Hd)].
        apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                 Hr' Hu).
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_conj_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        apply rsim_stuck_nat; [intros s; apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta')) Hr' Hu) | apply (Hev _ xi tau _ _ _ _ Hr Hd)].
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_conj_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        apply rsim_stuck_empty; [intros s; apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta')) Hr' Hu) | apply (Hev _ xi tau _ _ _ _ Hr Hd)].
      * reflexivity.
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_conj_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        apply Hcs; [apply env_sim_venv, Hr | exact Hsd | intros s; apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta')) Hr' Hu)
                   | intros s; apply (Hev _ xi tau _ _ _ _ Hr Hd)].
      * rewrite (dsubst_sim _ _ _ r Hsd), (dsubst_sim _ _ _ r' Hsd), (csubst_conj_sim _ _ _ a Hsd).
        destruct (dim_eqb _ _); [apply (Hev _ xi tau _ _ _ _ Hr Hd) |].
        destruct (decide _ _);
          [apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta'))
                    Hr' Hu) |].
        apply Hci; [apply env_sim_venv, Hr | exact Hsd | intros s; apply (Hev _ xi (dup tau) _ _ (dup (dcomp sigma delta)) (dup (dcomp sigma delta')) Hr' Hu)
                   | intros s; apply (Hev _ xi tau _ _ _ _ Hr Hd)].
    + reflexivity.
    + rewrite (csubst_conj_sim _ _ _ a Hsd); destruct (decide _ _);
        apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + rewrite (csubst_conj_sim _ _ _ a Hsd); destruct (decide _ _);
        [| simpl]; apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + exact (Hun xi tau a _ _ _ _ _ _ _ _ Hr Hd (Hev _ xi tau _ _ _ _ Hr Hd)
               (Hev _ xi tau _ _ _ _ Hr Hd) sigma).
    + reflexivity.
    + rewrite (dsubst_sim _ _ _ r Hd); apply rsim_refl.
    + apply Hs1; [apply env_sim_venv, Hr | exact Hsd | ..]; intros s;
        [apply (Hev b xi tau _ _ _ _ Hr Hd) | apply (Hev (plam l) xi tau _ _ _ _ Hr Hd)
        | apply (Hev x xi tau _ _ _ _ Hr Hd)].
    + exact (vsim_code xi tau (TU j) _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau TBool _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau TS1 _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau (TPi (TEl a) (TEl b)) _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau (TSigma (TEl a) (TEl b)) _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau (TPath (TEl a) a0 a1) _ _ _ _ Hr Hd sigma).
    + rewrite (csubst_conj_sim _ _ _ c Hsd); destruct (decide _ _);
        [apply (Hev _ xi tau _ _ _ _ Hr Hd) | exact (vsim_code xi tau (TGlue c (TEl t) f (TEl b)) _ _ _ _ Hr Hd sigma)].
    + apply rsim_lift, (Hev _ xi tau _ _ _ _ Hr Hd).
    + reflexivity.
    + apply rsim_succ, (Hev _ xi tau _ _ _ _ Hr Hd).
    + apply Hnr; [apply env_sim_venv, Hr | exact Hsd | intros s0; apply (Hev _ xi tau _ _ _ _ Hr Hd)
                 | intros s0; apply (Hev _ xi tau _ _ _ _ Hr Hd)].
    + apply Hem; [apply env_sim_venv, Hr | exact Hsd | intros s0; apply (Hev _ xi tau _ _ _ _ Hr Hd)].
    + reflexivity.
    + apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + apply (Hev _ xi tau _ _ _ _ Hr Hd).
    + apply Hsr; [apply env_sim_venv, Hr | exact Hsd | intros s0; apply (Hev _ xi tau _ _ _ _ Hr Hd)].
    + rewrite (csubst_conj_sim _ _ _ a Hsd); split; [reflexivity | apply (Hev _ xi tau _ _ _ _ Hr Hd)].
    + apply Hid; [apply env_sim_venv, Hr | exact Hsd | intros s0; apply (Hev _ xi tau _ _ _ _ Hr Hd)].
    + exact (vsim_code xi tau TNat _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau TEmpty _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau TUnit _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau (TSum (TEl a) (TEl b)) _ _ _ _ Hr Hd sigma).
    + exact (vsim_code xi tau (TId (TEl a) a0 a1) _ _ _ _ Hr Hd sigma).
  - intros ca ca' c xi tau rho rho' d d' r r' a T T' w w' Hca Hr Hd HT Hw;
      destruct ca as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | g | b | q q' c1 t1 u1
                     | A1 rho1 delta1 | a0 | a0 | c0 a0 |];
      simpl in Hca |- *.
    + subst ca'; simpl.
      pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd)) as Hu.
      apply (opt_match2 rsim eq_refl);
        [ apply rsys_ext; intros C _;
          exact (Hrb (TEl c) xi (dup tau) _ _ _ _ _ _
                   (env_sim_venv _ _ _ _ (env_sim_venv _ _ _ _ Hr))
                   (seq_sim_comp _ _ _ _ Hu) (fun s => HT _))
        | exact (Hrb (TEl c) xi (dup tau) _ _ _ _ _ _ Hr (seq_sim_cons r _ _ _ Hd) Hw)
        | intros Ts b0; exact (Hre (TEl c) xi (dup tau) _ _ _ _ _ Hr (seq_sim_cons r' _ _ _ Hd))].
    + destruct ca'; try contradiction; sim_refl.
    + destruct ca'; try contradiction; sim_refl.
    + destruct ca'; try contradiction; sim_refl.
    + destruct ca'; try contradiction; sim_refl.
    + destruct ca'; try contradiction; sim_refl.
    + destruct ca'; try contradiction; sim_refl.
    + destruct (rsim_code_inv _ _ _ _ Hca)
        as (A2 & rho2 & delta2 & xi1 & tau1 & -> & -> & Hr1 & Hd1).
      rewrite ty_dsubst_ren, ty_dsubst_comp,
        (ty_dsubst_ext A2 (fun k => dsubst delta1 (tau1 k)) delta2 Hd1), ty_abs_ren.
      pose proof (ty_parts_ren nil xi1 (ty_dsubst delta2 A2)) as EP; cbn [upc] in EP; rewrite EP.
      pose proof (Hev (com (ty_abs nil 2 (ty_dsubst delta2 A2)) r r' a (papp (var 1) (dvar 0)) (var 0))
                    (fun k => k) dvar
                    (econs w (econs (vtube T) (fun j => vtube (eval n (nth j
                       (map (tm_ren xi1) (ty_parts nil (ty_dsubst delta2 A2))) abort) rho1 dvar))))
                    (econs w' (econs (vtube T') (fun j => vtube (eval n (nth j
                       (ty_parts nil (ty_dsubst delta2 A2)) abort) rho2 dvar)))) dvar dvar) as H.
      rewrite tm_dsubst_id, tm_ren_id in H.
      refine (H _ (fun i => eq_refl) dvar).
      intros [| [| k]]; cbn [econs]; [exact Hw | apply vsim_tube, HT | apply vsim_tube].
      rewrite (map_nth (tm_ren xi1) _ abort k).
      pose proof (Hev (nth k (ty_parts nil (ty_dsubst delta2 A2)) abort) xi1 dvar rho1 rho2 dvar dvar Hr1
                    (fun i => eq_refl)) as H'.
      rewrite tm_dsubst_id in H'; exact H'.
    + destruct ca'; try contradiction; sim_refl.
    + destruct ca'; try contradiction; sim_refl.
    + destruct ca'; try contradiction; sim_refl.
    + subst ca'; sim_refl.
  - intros A B xi tau rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (env_sim_venv _ dshift _ _ Hr) as Hrs.
    pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd)) as Hu.
    pose proof (Hw dvar) as Hw0.
    rewrite (clauses_forall_sim _ T T' is_rinl HT is_rinl_sim),
      (clauses_forall_sim _ T T' is_rinr HT is_rinr_sim),
      (part_ty_sim _ _ xi tau A Hd), (part_ty_sim _ _ xi tau B Hd).
    destruct (w dvar) as [e | A0 rho1 d1 e | t0 rho1 d1 | a1 a2 | g | b | q q' c1 t1 u1
                         | A1 rho1 d1 | a0 | a0 | c0 a0 |];
      simpl in Hw0; try (destruct (w' dvar); try contradiction);
      try discriminate;
      try match goal with
          | |- context [clauses_forall ?Cs T' is_rinl] => destruct (clauses_forall Cs T' is_rinl)
          | |- context [clauses_forall ?Cs T' is_rinr] => destruct (clauses_forall Cs T' is_rinr)
          end;
      try reflexivity;
      try (apply (opt_match4 rsim eq_refl);
           [ apply Hrt; assumption | apply Hrt; assumption
           | apply rsys_ext; intros C _;
             exact (Hrb (TSum A B) xi (dup tau) _ _ _ _ _ _
                      (env_sim_venv _ _ _ _ Hrs) (seq_sim_comp _ _ _ _ Hu) (fun s => HT _))
           | exact (Hrb (TSum A B) xi (dup tau) _ _ _ _ _ _ Hr (seq_sim_cons r _ _ _ Hd) Hw)
           | intros A' B' Ts b0; split; [reflexivity |]; exists xi, (dup tau); split;
               [reflexivity | split; [apply seq_sim_cons, Hd | apply Hr]]]).
    + simpl; refine (Hev0 (com (part_ty d' A) r r' a (papp (var 1) (dvar 0)) (var 0))
                       (up_ren (up_ren xi)) _ _ _ dvar).
      apply env_sim_econs; [apply vsim_out, Hw |]; apply env_sim_econs; [| exact Hr].
      apply vsim_tube, vsim_out, HT.
    + simpl; refine (Hev0 (com (part_ty d' B) r r' a (papp (var 1) (dvar 0)) (var 0))
                       (up_ren (up_ren xi)) _ _ _ dvar).
      apply env_sim_econs; [apply vsim_out, Hw |]; apply env_sim_econs; [| exact Hr].
      apply vsim_tube, vsim_out, HT.
  - intros A a0 a1 xi tau rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (env_sim_venv _ dshift _ _ Hr) as Hrs.
    pose proof (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd)) as Hu.
    pose proof (Hw dvar) as Hw0.
    rewrite (clauses_forall_sim _ T T' is_ridpair HT is_ridpair_sim),
      (part_ty_sim _ _ xi tau A Hd), (part_tm_sim _ _ xi tau a0 Hd), (part_tm_sim _ _ xi tau a1 Hd).
    destruct (w dvar) as [e | A0 rho1 d1 e | t0 rho1 d1 | b1 b2 | g | b | q q' c1 t1 u1
                         | A1 rho1 d1 | b0 | b0 | cb p |];
      simpl in Hw0; try (destruct (w' dvar); try contradiction);
      try discriminate;
      try match goal with
          | |- context [clauses_forall ?Cs T' is_ridpair] => destruct (clauses_forall Cs T' is_ridpair)
          end;
      try reflexivity;
      try (apply (opt_match5 rsim eq_refl);
           [ apply Hrt; assumption
           | exact (Hrb A xi (dup tau) _ _ _ _ _ _ Hrs Hu (Hev a0 xi (dup tau) _ _ _ _ Hrs Hu))
           | exact (Hrb A xi (dup tau) _ _ _ _ _ _ Hrs Hu (Hev a1 xi (dup tau) _ _ _ _ Hrs Hu))
           | apply rsys_ext; intros C _;
             exact (Hrb (TId A a0 a1) xi (dup tau) _ _ _ _ _ _
                      (env_sim_venv _ _ _ _ Hrs) (seq_sim_comp _ _ _ _ Hu) (fun s => HT _))
           | exact (Hrb (TId A a0 a1) xi (dup tau) _ _ _ _ _ _ Hr (seq_sim_cons r _ _ _ Hd) Hw)
           | intros A' x0 x1 Ts x2; split; [reflexivity |]; exists xi, (dup tau); split;
               [reflexivity | split; [apply seq_sim_cons, Hd | apply Hr]]]).
    destruct Hw0 as (<- & _).
    rewrite (vidcof_sim r r' _ T T' _ HT).
    simpl; split; [reflexivity |].
    rewrite <- ty_ren_dshift.
    refine (Hev0 (com (TPath (ty_dshift (part_ty d' A)) (part_tm d' a0) (part_tm d' a1)) r r' a
                    (papp (var 1) (dvar 0)) (var 0))
              (up_ren (up_ren xi)) _ _ _ dvar).
    apply env_sim_econs; [apply vsim_idpath, Hw |]; apply env_sim_econs; [| exact Hr].
    apply vsim_tube, vsim_idpath, HT.
  - intros C s xi tau rho rho' delta delta' wz wz' x x' Hr Hd Hwz Hx; simpl.
    pose proof (env_sim_renv _ S _ _ Hr) as Hrs.
    pose proof (env_sim_renv _ S _ _ Hrs) as Hrss.
    pose proof (Hx dvar) as Hx0.
    destruct (x dvar) as [e | | | | | | | | | | |]; simpl in Hx0;
      try (destruct (x' dvar); try contradiction; sim_refl).
    + rewrite Hx0; destruct e;
        try solve [apply (opt_match3 rsim eq_refl);
          [ apply (Hrt C (up_ren xi) tau); [apply env_sim_econs; [apply vsim_refl | exact Hrs] | exact Hd]
          | apply (Hrb C (up_ren xi) tau); [apply env_sim_econs; [apply vsim_refl | exact Hr] | exact Hd | exact Hwz]
          | apply (Hrb C (up_ren xi) tau);
              [ apply env_sim_econs; [apply vsim_refl | exact Hrss] | exact Hd
              | apply (Hev s (up_ren (up_ren xi)) tau); [| exact Hd];
                apply env_sim_econs; [| apply env_sim_econs; [apply vsim_refl | exact Hrss]];
                intros s0; apply (Hre C (up_ren xi) tau);
                  [apply env_sim_venv, env_sim_econs; [apply vsim_refl | exact Hrss]
                  | apply seq_sim_comp, Hd]]
          | intros C' z' s'; apply Hre; [apply env_sim_econs; assumption | exact Hd]]];
        [apply Hwz |].
      refine (Hev s (up_ren (up_ren xi)) tau _ _ delta delta' _ Hd dvar).
      apply env_sim_econs; [| apply env_sim_econs; [apply vsim_pred, Hx | exact Hr]].
      intros sg; apply Hnr;
        [apply env_sim_venv, Hr | apply seq_sim_comp, Hd | intros s0; apply Hwz
        | intros s0; apply vsim_pred, Hx].
    + rewrite Hx0; sim_refl.
  - intros C xi tau rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0.
    destruct (x dvar) as [e | | | | | | | | | | |]; simpl in Hx0;
      try (destruct (x' dvar); try contradiction; sim_refl).
    + rewrite Hx0; apply (opt_match1 rsim eq_refl);
        [ apply (Hrt C (up_ren xi) tau);
            [apply env_sim_econs; [apply vsim_refl | apply env_sim_renv, Hr] | exact Hd]
        | intros C'; apply Hre; [apply env_sim_econs; assumption | exact Hd]].
    + rewrite Hx0; sim_refl.
  - intros C l r xi tau rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0.
    pose proof (env_sim_renv _ S _ _ Hr) as Hrs.
    destruct (x dvar) as [e | A0 rho1 d1 e | t0 rho1 d1 | a1 a2 | g | b | q q' c1 t1 u1
                         | A1 rho1 d1 | a0 | a0 | c0 a0 |]; simpl in Hx0;
      try (destruct (x' dvar); try contradiction; sim_refl).
    + rewrite Hx0; sim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ Hx0)
        as (A2 & rho2 & d2 & xi0 & tau0 & E & -> & Hr1 & Hd1); rewrite E.
      destruct A2 as [| A B | A B | A a0 a1 | c T f B | | k | c | | | | A B | A a0 a1];
        simpl; try sim_refl.
      apply (opt_match3 rsim eq_refl).
      * apply (Hrt C (up_ren xi) tau);
          [apply env_sim_econs; [exact (Hvr (TSum A B) xi0 tau0 _ _ _ _ Hr1 Hd1) | exact Hrs] | exact Hd].
      * apply (Hrb C (up_ren xi) tau);
          [ apply env_sim_econs; [intros s; exact (Hvr A xi0 tau0 _ _ _ _ Hr1 Hd1 s) | exact Hrs]
          | exact Hd
          | apply (Hev l (up_ren xi) tau);
              [apply env_sim_econs; [exact (Hvr A xi0 tau0 _ _ _ _ Hr1 Hd1) | exact Hrs] | exact Hd]].
      * apply (Hrb C (up_ren xi) tau);
          [ apply env_sim_econs; [intros s; exact (Hvr B xi0 tau0 _ _ _ _ Hr1 Hd1 s) | exact Hrs]
          | exact Hd
          | apply (Hev r (up_ren xi) tau);
              [apply env_sim_econs; [exact (Hvr B xi0 tau0 _ _ _ _ Hr1 Hd1) | exact Hrs] | exact Hd]].
      * intros C' l' r'; apply Hre; [apply env_sim_econs; assumption | exact Hd].
    + destruct (x' dvar); try contradiction.
      refine (Hev l (up_ren xi) tau _ _ delta delta' _ Hd dvar).
      apply env_sim_econs; [apply vsim_out, Hx | exact Hr].
    + destruct (x' dvar); try contradiction.
      refine (Hev r (up_ren xi) tau _ _ delta delta' _ Hd dvar).
      apply env_sim_econs; [apply vsim_out, Hx | exact Hr].
    + rewrite Hx0; sim_refl.
  - intros A C c xi tau rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar) as Hx0.
    pose proof (env_sim_renv _ S _ _ Hr) as Hrs.
    assert (EA : ty_ren S (ty_dsubst delta (ty_ren xi (ty_dsubst tau A)))
                 = ty_ren (up_ren xi) (ty_ren S (ty_dsubst delta' A)))
      by (rewrite (ty_sim_dsubst _ _ _ _ _ Hd), !ty_ren_comp; reflexivity).
    destruct (x dvar) as [e | A0 rho1 d1 e | t0 rho1 d1 | a1 a2 | g | b | q q' c1 t1 u1
                         | A1 rho1 d1 | a0 | a0 | c0 p0 |]; simpl in Hx0;
      try (destruct (x' dvar); try contradiction; sim_refl).
    + rewrite Hx0; sim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ Hx0)
        as (A2 & rho2 & d2 & xi0 & tau0 & E & -> & Hr1 & Hd1); rewrite E.
      destruct A2 as [| A2 B | A2 B | A2 u0 u1 | c1 T f B | | k | c1 | | | | A2 B | A2 u0 u1];
        simpl; try sim_refl.
      pose proof (fun t => Hev t xi0 tau0 _ _ _ _ Hr1 Hd1) as Hev1.
      apply (opt_match3 rsim eq_refl).
      * apply Hrt; assumption.
      * apply (Hrt C (up_ren xi) tau); [| exact Hd].
        apply env_sim_econs; [| exact Hrs].
        intros s.
        assert (Es : singleton (ty_ren S (ty_dsubst delta (ty_ren xi (ty_dsubst tau A)))) (var 0)
                     = ty_ren (up_ren xi) (ty_dsubst dvar (singleton (ty_ren S (ty_dsubst delta' A)) (var 0))))
          by (rewrite ty_dsubst_id, ty_ren_singleton, EA; reflexivity).
        rewrite Es; apply Hre;
          [ apply env_sim_venv, env_sim_econs; [intros s0; apply rsim_ren, Hev1 | exact Hrs]
          | apply seq_sim_comp; intros i; reflexivity].
      * apply (Hrb C (up_ren xi) tau);
          [ apply env_sim_econs; [| exact Hr]
          | exact Hd | apply (Hev c xi tau _ _ _ _ Hr Hd)].
        refine (Hev0 (pair (var 0) (trefl (var 0))) (up_ren xi) _ _ _).
        apply env_sim_econs; [apply Hev1 | exact Hr].
      * intros A' C' c'; apply Hre; [| exact Hd].
        apply env_sim_econs; [| exact Hr].
        intros s; simpl; split; [apply Hev1 | apply Hx].
    + destruct (x' dvar) as [| | | | | | | | | | c2 p2 |]; try contradiction.
      destruct Hx0 as (<- & _).
      assert (EC : ty_ren (up_ren S) (ty_dsubst delta (ty_ren (up_ren xi) (ty_dsubst tau C)))
                   = ty_ren (up_ren (up_ren xi)) (ty_ren (up_ren S) (ty_dsubst delta' C)))
        by (rewrite (ty_sim_dsubst _ _ _ _ _ Hd), !ty_ren_up_comp; reflexivity).
      assert (Ec : tm_ren S (tm_dsubst delta (tm_ren xi (tm_dsubst tau c)))
                   = tm_ren (up_ren xi) (tm_ren S (tm_dsubst delta' c)))
        by (rewrite (tm_sim_dsubst _ _ _ _ _ Hd), !tm_ren_comp; reflexivity).
      rewrite EA, EC, Ec.
      assert (Ej : idJ_pair (ty_ren (up_ren xi) (ty_ren S (ty_dsubst delta' A)))
                     (ty_ren (up_ren (up_ren xi)) (ty_ren (up_ren S) (ty_dsubst delta' C)))
                     (tm_ren (up_ren xi) (tm_ren S (tm_dsubst delta' c))) c0 (var 0)
                   = tm_ren (up_ren xi) (idJ_pair (ty_ren S (ty_dsubst delta' A))
                       (ty_ren (up_ren S) (ty_dsubst delta' C)) (tm_ren S (tm_dsubst delta' c)) c0 (var 0)))
        by (rewrite tm_ren_idJ_pair; reflexivity).
      rewrite Ej; apply (Hev0 _ (up_ren xi));
        apply env_sim_econs; [apply vsim_idpath, Hx | exact Hr].
    + rewrite Hx0; sim_refl.
  - intros xi tau a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma; simpl.
    rewrite (csubst_conj_sim _ _ _ a (seq_sim_comp sigma _ _ _ Hd)).
    destruct (decide _ _); [| apply Hug, Hg].
    apply Hap; [apply Hfs, Hwf | intros s; apply Hg].
  - intros f f' a a' Hf Ha;
      destruct f as [t | A rho delta e | t rho delta | a1 a2 | g | c | q q' c t u | A rho delta | a0 | a0 | c0 a0 |];
      simpl in Hf |- *.
    + rewrite Hf; sim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ Hf) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
      destruct A' as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1]; simpl; try sim_refl.
      rewrite (Hrb A xi tau rho rho' delta delta' a a' Hr Hd Ha).
      destruct (readback n A rho' delta' a'); [| sim_refl].
      apply Hre; [apply env_sim_econs; assumption | exact Hd].
    + destruct f' as [| | t' rho' delta' | | | | | | | | |]; try contradiction.
      destruct Hf as (xi & tau & -> & Hd & Hr).
      exact (Hev t' (up_ren xi) tau (econs a rho) (econs a' rho') delta delta'
               (env_sim_econs _ _ _ _ _ Ha Hr) Hd dvar).
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + destruct f'; try contradiction; sim_refl.
    + rewrite Hf; sim_refl.
  - intros p p' r Hp;
      destruct p as [t | A rho delta e | t rho delta | a1 a2 | g | c | q q' c t u | A rho delta | a0 | a0 | c0 a0 |];
      simpl in Hp |- *.
    + rewrite Hp; sim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ Hp) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
      destruct A' as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1]; simpl; try sim_refl.
      destruct r; try apply (Hev _ xi tau _ _ _ _ Hr Hd).
      apply Hre; [exact Hr | apply seq_sim_cons, Hd].
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; apply Hp.
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; sim_refl.
    + destruct p'; try contradiction; sim_refl.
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
    destruct (b dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | g | c | q q' c t u | A1 rho1 delta1 | a0 | a0 | c0 a0 |];
      simpl in Hb0;
      try (destruct (b' dvar); try contradiction; sim_refl).
    + rewrite Hb0; destruct e; try solve [apply Hw1 | apply Hw2];
        destruct (readback_ty n C (econs vvar0 (renv S rho')) delta'),
          (readback n C (econs vtrue rho') delta' w1'),
          (readback n C (econs vfalse rho') delta' w2'); try sim_refl;
        (apply Hre; [apply env_sim_econs; assumption | exact Hd]).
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
    destruct (x dvar) as [e | A rho1 delta1 e | t rho1 delta1 | a1 a2 | g | c | q q' c t u | A1 rho1 delta1 | a0 | a0 | c0 a0 |];
      simpl in Hx0; try (destruct (x' dvar); try contradiction; sim_refl).
    + rewrite Hx0.
      assert (Hneu : forall e', rsim
        (match readback_ty n C (econs vvar0 (renv S rho')) delta',
               readback n C (econs vbase rho') delta' wb',
               readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
                 (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) with
         | Some C', Some b', Some l' =>
             reflect n (ty_ren (up_ren xi) (ty_dsubst tau C)) (econs x rho) delta (s1ind C' b' l' e')
         | _, _, _ => RBot end)
        (match readback_ty n C (econs vvar0 (renv S rho')) delta',
               readback n C (econs vbase rho') delta' wb',
               readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
                 (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)) with
         | Some C', Some b', Some l' => reflect n C (econs x' rho') delta' (s1ind C' b' l' e')
         | _, _, _ => RBot end)).
      { intros e'; destruct (readback_ty n C (econs vvar0 (renv S rho')) delta'),
          (readback n C (econs vbase rho') delta' wb'),
          (readback n C (econs vloop0 (venv dshift rho')) (dcomp dshift delta')
             (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0))); try sim_refl.
        apply Hre; [apply env_sim_econs; assumption | exact Hd]. }
      destruct e; try exact (Hneu _); [apply Hwb |].
      destruct d; try exact (Hneu _); apply Hpa, Hwl.
    + destruct (x' dvar) as [| | | | | | q2 q2' c2 t2 u2 | | | | |]; try contradiction.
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
  - intros A xi tau rho rho' delta delta' e Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl; try reflexivity;
      try (split; [reflexivity |]; exists xi, tau; split; [reflexivity | split; [exact Hd | apply Hr]]).
    + rewrite (csubst_conj_sim _ _ _ a Hd); destruct (decide _ _); [apply Hre; assumption |].
      split; [reflexivity |]; exists xi, tau; split; [reflexivity | split; [exact Hd | apply Hr]].
    + pose proof (Hev c xi tau rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n (tm_ren xi (tm_dsubst tau c)) rho delta dvar);
        destruct (eval n c rho' delta' dvar); simpl in Hc;
        try contradiction; try discriminate; try reflexivity.
      destruct Hc as (xi1 & tau1 & -> & Hd1 & Hr1); apply Hre; assumption.
  - intros a b H;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta | a0 | a0 | c0 a0 |];
      simpl in H.
    + subst; apply rsim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ H) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
      destruct A'; simpl; try reflexivity; apply Hre; assumption.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; apply H.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + subst; reflexivity.
  - intros a b x y H Hx;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta | a0 | a0 | c0 a0 |];
      simpl in H.
    + subst; apply rsim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ H) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
      destruct A'; simpl; try reflexivity.
      apply Hre; [apply env_sim_econs |]; assumption.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; apply H.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + subst; reflexivity.
  - intros a b H;
      destruct a as [t | A rho delta e | t rho delta | a1 a2 | f | c | r r' c t u | A rho delta | a0 | a0 | c0 a0 |];
      simpl in H.
    + subst; apply rsim_refl.
    + destruct (rsim_ne_inv _ _ _ _ _ H) as (A' & rho' & delta' & xi & tau & -> & -> & Hr & Hd).
      destruct A'; simpl; try reflexivity.
      rewrite (csubst_conj_sim _ _ _ c Hd); apply Hre; assumption.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; apply H.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + destruct b; try contradiction; reflexivity.
    + subst; reflexivity.
  - intros A xi tau rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl.
    + apply rnfo_sim, Hv.
    + erewrite (Hrb B (up_ren xi) tau _ _ delta delta' _ _
                  (env_sim_econs _ _ _ _ _ (Hvr A xi tau rho rho' delta delta' Hr Hd)
                     (env_sim_renv _ S _ _ Hr)) Hd); [reflexivity |].
      intros s; apply Hap; [apply rsim_ren, Hv |].
      intros s'; apply (Hvr A xi tau rho rho' delta delta' Hr Hd).
    + rewrite (Hrb A xi tau rho rho' delta delta' (fun s => vfst n (v s)) (fun s => vfst n (v' s))
                 Hr Hd (fun s => Hfs _ _ (Hv s))).
      rewrite (Hrb B (up_ren xi) tau (econs (fun s => vfst n (v s)) rho)
                 (econs (fun s => vfst n (v' s)) rho') delta delta'
                 (fun s => vsnd n (v s) (vshift s (fun s => vfst n (v s))))
                 (fun s => vsnd n (v' s) (vshift s (fun s => vfst n (v' s))))
                 (env_sim_econs _ _ _ _ _ (fun s => Hfs _ _ (Hv s)) Hr) Hd
                 (fun s => Hsn _ _ _ _ (Hv s) (fun s' => Hfs _ _ (Hv _)))).
      reflexivity.
    + rewrite (Hrb A xi (dup tau) (venv dshift rho) (venv dshift rho')
                 (dscons (dvar 0) (dcomp dshift delta)) (dscons (dvar 0) (dcomp dshift delta'))
                 (fun s => vpapp n (v (dcomp s dshift)) (s 0))
                 (fun s => vpapp n (v' (dcomp s dshift)) (s 0)) (env_sim_venv _ _ _ _ Hr)
                 (seq_sim_cons _ _ _ _ (seq_sim_comp _ _ _ _ Hd)) (fun s => Hpa _ _ _ (Hv _))).
      reflexivity.
    + rewrite (csubst_conj_sim _ _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (Hrb B xi tau rho rho' delta delta' _ _ Hr Hd
                 (Hun xi tau a _ _ _ _ _ _ _ _ Hr Hd (Hev f xi tau _ _ _ _ Hr Hd) Hv)).
      rewrite (rbsys_ext _ (fun e => readback n T (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')
                                      (vshift (face_mgu e) v'))); [reflexivity |].
      intros e; apply Hrb; [apply env_sim_venv, Hr | apply seq_sim_comp, Hd | intros s; apply Hv].
    + pose proof (Hv dvar) as Hv0.
      destruct (v dvar) as [| | | | | | q1 q1' c1 t1 u1 | | | | |];
        destruct (v' dvar) as [| | | | | | q2 q2' c2 t2 u2 | | | | |]; simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * injection Hv0 as ->; reflexivity.
      * destruct Hv0 as (<- & <- & <- & Ht & Hu).
        pose proof (Hrb TS1 xi tau rho rho' delta delta' u1 u2 Hr Hd Hu) as E; cbn in E; rewrite E.
        rewrite (rsys_ext _ _ (fun C => readback n TS1 rho' delta' (vshift (face_mgu C) t2)));
          [reflexivity |].
        intros C _; exact (Hrb TS1 xi tau rho rho' delta delta' _ _ Hr Hd (fun s => Ht _)).
    + pose proof (Hv dvar) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * injection Hv0 as ->; reflexivity.
      * destruct Hv0 as (xi1 & tau1 & -> & Hd1 & Hr1); apply Hrc; assumption.
    + pose proof (Hev c xi tau rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n (tm_ren xi (tm_dsubst tau c)) rho delta dvar);
        destruct (eval n c rho' delta' dvar); simpl in Hc;
        try contradiction; try discriminate; try reflexivity.
      * apply rnfo_sim, Hv.
      * destruct Hc as (xi1 & tau1 & -> & Hd1 & Hr1); apply Hrb; assumption.
    + apply rnfo_sim, Hv.
    + apply rnfo_sim, Hv.
    + pose proof (Hv dvar) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; reflexivity.
    + pose proof (Hv dvar) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * destruct Hv0 as (<- & _); reflexivity.
      * rewrite (Hrb A xi tau _ _ _ _ _ _ Hr Hd (vsim_out _ _ Hv)); reflexivity.
      * rewrite (Hrb B xi tau _ _ _ _ _ _ Hr Hd (vsim_out _ _ Hv)); reflexivity.
    + pose proof (Hv dvar) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * destruct Hv0 as (<- & _); reflexivity.
      * destruct Hv0 as (<- & _).
        pose proof (Hrb (TPath (ty_dshift A) a0 a1) xi tau _ _ _ _ _ _ Hr Hd (vsim_idpath _ _ Hv)) as E.
        simpl in E; rewrite (ty_dshift_sim xi tau A), E; reflexivity.
  - intros A xi tau rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl.
    + reflexivity.
    + rewrite (Hrt A xi tau rho rho' delta delta' Hr Hd),
        (Hrt B (up_ren xi) tau _ _ delta delta'
           (env_sim_econs _ _ _ _ _ (Hvr A xi tau rho rho' delta delta' Hr Hd)
              (env_sim_renv _ S _ _ Hr)) Hd).
      reflexivity.
    + rewrite (Hrt A xi tau rho rho' delta delta' Hr Hd),
        (Hrt B (up_ren xi) tau _ _ delta delta'
           (env_sim_econs _ _ _ _ _ (Hvr A xi tau rho rho' delta delta' Hr Hd)
              (env_sim_renv _ S _ _ Hr)) Hd).
      reflexivity.
    + rewrite (Hrt A xi (dup tau) (venv dshift rho) (venv dshift rho') _ _
                 (env_sim_venv _ _ _ _ Hr) (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd))),
        (Hrb A xi (dup tau) rho rho' (dscons d0 delta) (dscons d0 delta') _ _ Hr
           (seq_sim_cons _ _ _ _ Hd) (Hev a0 xi tau _ _ _ _ Hr Hd)),
        (Hrb A xi (dup tau) rho rho' (dscons d1 delta) (dscons d1 delta') _ _ Hr
           (seq_sim_cons _ _ _ _ Hd) (Hev a1 xi tau _ _ _ _ Hr Hd)).
      reflexivity.
    + rewrite (csubst_conj_sim _ _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
      rewrite (Hrt B xi tau rho rho' delta delta' Hr Hd).
      assert (He : forall e, env_sim xi (venv (face_mgu e) rho) (venv (face_mgu e) rho'))
        by (intros e; apply env_sim_venv, Hr).
      pose proof (fun e => seq_sim_comp (face_mgu e) _ _ _ Hd) as Hs.
      rewrite (rbsys_ty_ext _ (fun e => readback_ty n T (venv (face_mgu e) rho')
                                         (dcomp (face_mgu e) delta')));
        [| intros e; apply Hrt; [apply He | apply Hs]].
      rewrite (rbsys_ext (fun e => readback _ _ _ _ _) (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')
                                      (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta'))));
        [reflexivity |].
      intros e; rewrite <- ty_ren_equiv, <- ty_dsubst_equiv.
      apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]].
    + reflexivity.
    + reflexivity.
    + pose proof (Hev c xi tau rho rho' delta delta' Hr Hd dvar) as Hc.
      destruct (eval n (tm_ren xi (tm_dsubst tau c)) rho delta dvar);
        destruct (eval n c rho' delta' dvar); simpl in Hc;
        try contradiction; try discriminate; try reflexivity.
      * injection Hc as ->; reflexivity.
      * destruct Hc as (xi1 & tau1 & -> & Hd1 & Hr1); apply Hrt; assumption.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + rewrite (Hrt A xi tau _ _ _ _ Hr Hd), (Hrt B xi tau _ _ _ _ Hr Hd); reflexivity.
    + rewrite (Hrt A xi tau _ _ _ _ Hr Hd),
        (Hrb A xi tau _ _ _ _ _ _ Hr Hd (Hev a0 xi tau _ _ _ _ Hr Hd)),
        (Hrb A xi tau _ _ _ _ _ _ Hr Hd (Hev a1 xi tau _ _ _ _ Hr Hd)).
      reflexivity.
  - intros l A xi tau rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c | | | | A B | A a0 a1]; simpl.
    + reflexivity.
    + rewrite (Hrc l A xi tau rho rho' delta delta' Hr Hd),
        (Hrc l B (up_ren xi) tau _ _ delta delta'
           (env_sim_econs _ _ _ _ _ (Hvr A xi tau rho rho' delta delta' Hr Hd)
              (env_sim_renv _ S _ _ Hr)) Hd).
      reflexivity.
    + rewrite (Hrc l A xi tau rho rho' delta delta' Hr Hd),
        (Hrc l B (up_ren xi) tau _ _ delta delta'
           (env_sim_econs _ _ _ _ _ (Hvr A xi tau rho rho' delta delta' Hr Hd)
              (env_sim_renv _ S _ _ Hr)) Hd).
      reflexivity.
    + rewrite (Hrc l A xi (dup tau) (venv dshift rho) (venv dshift rho') _ _
                 (env_sim_venv _ _ _ _ Hr) (seq_sim_cons (dvar 0) _ _ _ (seq_sim_comp dshift _ _ _ Hd))),
        (Hrb A xi (dup tau) rho rho' (dscons d0 delta) (dscons d0 delta') _ _ Hr
           (seq_sim_cons _ _ _ _ Hd) (Hev a0 xi tau _ _ _ _ Hr Hd)),
        (Hrb A xi (dup tau) rho rho' (dscons d1 delta) (dscons d1 delta') _ _ Hr
           (seq_sim_cons _ _ _ _ Hd) (Hev a1 xi tau _ _ _ _ Hr Hd)).
      reflexivity.
    + rewrite (Hrc l B xi tau rho rho' delta delta' Hr Hd), (csubst_conj_sim _ _ _ c Hd).
      destruct (decide _ _); [rewrite (Hrc l T xi tau rho rho' delta delta' Hr Hd); reflexivity |].
      assert (He : forall e, env_sim xi (venv (face_mgu e) rho) (venv (face_mgu e) rho'))
        by (intros e; apply env_sim_venv, Hr).
      pose proof (fun e => seq_sim_comp (face_mgu e) _ _ _ Hd) as Hs.
      rewrite (rbsys_ext (fun e => readback_code _ _ _ _ _) (fun e => readback_code n l T (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')));
        [| intros e; apply Hrc; [apply He | apply Hs]].
      rewrite (rbsys_ext (fun e => readback _ _ _ _ _) (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')
                                      (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta'))));
        [reflexivity |].
      intros e; rewrite <- ty_ren_equiv, <- ty_dsubst_equiv.
      apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]].
    + reflexivity.
    + reflexivity.
    + exact (Hrb (TU l) xi tau _ _ _ _ _ _ Hr Hd (Hev c xi tau _ _ _ _ Hr Hd)).
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + rewrite (Hrc l A xi tau _ _ _ _ Hr Hd), (Hrc l B xi tau _ _ _ _ Hr Hd); reflexivity.
    + rewrite (Hrc l A xi tau _ _ _ _ Hr Hd),
        (Hrb A xi tau _ _ _ _ _ _ Hr Hd (Hev a0 xi tau _ _ _ _ Hr Hd)),
        (Hrb A xi tau _ _ _ _ _ _ Hr Hd (Hev a1 xi tau _ _ _ _ Hr Hd)).
      reflexivity.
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
  intros Hv; destruct (eval_sim n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrb & _).
  pose proof (Hrb A (fun k => k) dvar rho rho delta delta v v' (env_sim_refl rho)
                (fun i => eq_refl) Hv) as H.
  rewrite ty_dsubst_id, ty_ren_id in H; exact H.
Qed.

Corollary readback_ty_ren n A xi rho delta :
  readback_ty n (ty_ren xi A) rho delta = readback_ty n A (fun k => rho (xi k)) delta.
Proof.
  rewrite <- (ty_dsubst_id A) at 1.
  destruct (eval_sim n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrt & _).
  apply Hrt; [intros k; apply vsim_refl | intros i; reflexivity].
Qed.

Corollary readback_ty_dsubst n A tau rho delta :
  readback_ty n (ty_dsubst tau A) rho delta = readback_ty n A rho (dcomp delta tau).
Proof.
  rewrite <- (ty_ren_id (ty_dsubst tau A)).
  destruct (eval_sim n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrt & _).
  apply Hrt; [apply env_sim_refl | intros i; reflexivity].
Qed.

(** * Reflection and projections *)

Corollary vsim_reflect n xi tau A rho rho' delta delta' e :
  env_sim xi rho rho' -> seq (dcomp delta tau) delta' ->
  vsim (vreflect n (ty_ren xi (ty_dsubst tau A)) rho delta e) (vreflect n A rho' delta' e).
Proof.
  intros Hr Hd sigma; unfold vreflect.
  destruct (eval_sim n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hre & _).
  apply Hre; [apply env_sim_venv, Hr | apply seq_sim_comp, Hd].
Qed.

Corollary rsim_fst n a b : rsim a b -> rsim (vfst n a) (vfst n b).
Proof. apply (eval_sim n). Qed.

Corollary rsim_snd n a b x y : rsim a b -> vsim x y -> rsim (vsnd n a x) (vsnd n b y).
Proof. apply (eval_sim n). Qed.

Corollary rsim_unglue n a b : rsim a b -> rsim (vunglue n a) (vunglue n b).
Proof. apply (eval_sim n). Qed.
