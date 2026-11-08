(** C5's evaluation, its compositions at a decoding, a sum and an
    identity type, [natrec], [emptyrec], [sumrec], [idJ], [unglue],
    application, path application, [if], [s1ind], reflection, the
    projections, readback and readback of codes at one fuel preserve
    the relations of StageLaws.v: values that read pointwise equal
    stages alike evaluate to such values, and read back alike; and the
    environment of a context reads equal stages alike.

    Source: Written here, following C4's EvalStageExt.v
    (CartesianUniverses), with the cases of C5's new types and
    eliminators.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export StageLaws.
From Loquat.CartesianTarget Require Import SyntaxLaws Equivalences.

(** * Evaluation reads equal stages alike *)

Theorem eval_vrel n :
  (forall t rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     vrel (eval n t rho delta) (eval n t rho' delta')) /\
  (forall ca ca' c rho rho' d d' r r' a T T' w w', rrel ca ca' -> erel rho rho' ->
     seq d d' -> vrel T T' -> vrel w w' ->
     rrel (vcom_el n ca c rho d r r' a T w) (vcom_el n ca' c rho' d' r r' a T' w')) /\
  (forall A B rho rho' d d' r r' a T T' w w', erel rho rho' -> seq d d' ->
     vrel T T' -> vrel w w' ->
     rrel (vcom_sum n A B rho d r r' a T w) (vcom_sum n A B rho' d' r r' a T' w')) /\
  (forall A a0 a1 rho rho' d d' r r' a T T' w w', erel rho rho' -> seq d d' ->
     vrel T T' -> vrel w w' ->
     rrel (vcom_id n A a0 a1 rho d r r' a T w) (vcom_id n A a0 a1 rho' d' r r' a T' w')) /\
  (forall C s rho rho' delta delta' wz wz' x x', erel rho rho' -> seq delta delta' ->
     vrel wz wz' -> vrel x x' ->
     rrel (vnatrec n C s rho delta wz x) (vnatrec n C s rho' delta' wz' x')) /\
  (forall C rho rho' delta delta' x x', erel rho rho' -> seq delta delta' -> vrel x x' ->
     rrel (vemptyrec n C rho delta x) (vemptyrec n C rho' delta' x')) /\
  (forall C l r rho rho' delta delta' x x', erel rho rho' -> seq delta delta' -> vrel x x' ->
     rrel (vsumrec n C l r rho delta x) (vsumrec n C l r rho' delta' x')) /\
  (forall A C c rho rho' delta delta' x x', erel rho rho' -> seq delta delta' -> vrel x x' ->
     rrel (vidJ n A C c rho delta x) (vidJ n A C c rho' delta' x')) /\
  (forall a rho rho' delta delta' wf wf' g g', erel rho rho' -> seq delta delta' ->
     vrel wf wf' -> vrel g g' ->
     vrel (vunglue_at n a rho delta wf g) (vunglue_at n a rho' delta' wf' g')) /\
  (forall f f' a a', rrel f f' -> vrel a a' -> rrel (vapp n f a) (vapp n f' a')) /\
  (forall p p' r, rrel p p' -> rrel (vpapp n p r) (vpapp n p' r)) /\
  (forall C rho rho' delta delta' b b' w1 w1' w2 w2', erel rho rho' -> seq delta delta' ->
     vrel b b' -> vrel w1 w1' -> vrel w2 w2' ->
     rrel (vif n C rho delta b w1 w2) (vif n C rho' delta' b' w1' w2')) /\
  (forall C rho rho' delta delta' wb wb' wl wl' x x', erel rho rho' -> seq delta delta' ->
     vrel wb wb' -> vrel wl wl' -> vrel x x' ->
     rrel (vs1ind n C rho delta wb wl x) (vs1ind n C rho' delta' wb' wl' x')) /\
  (forall A rho rho' delta delta' e, erel rho rho' -> seq delta delta' ->
     rrel (reflect n A rho delta e) (reflect n A rho' delta' e)) /\
  (forall a b, rrel a b -> rrel (vfst n a) (vfst n b)) /\
  (forall a b x y, rrel a b -> vrel x y -> rrel (vsnd n a x) (vsnd n b y)) /\
  (forall a b, rrel a b -> rrel (vunglue n a) (vunglue n b)) /\
  (forall A rho rho' delta delta' v v', erel rho rho' -> seq delta delta' -> vrel v v' ->
     readback n A rho delta v = readback n A rho' delta' v') /\
  (forall A rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     readback_ty n A rho delta = readback_ty n A rho' delta') /\
  (forall l A rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     readback_code n l A rho delta = readback_code n l A rho' delta').
Proof.
  induction n as [| n IH].
  { repeat split; intros; simpl; try reflexivity; intros ? ? _; reflexivity. }
  destruct IH as (Hev & Hce & Hcs & Hci & Hnr & Hem & Hsr & Hid & Hun & Hap & Hpa & Hif & Hs1
                  & Hre & Hfs & Hsn & Hug & Hrb & Hrt & Hrc).
  (* The variable [0] reflected at every stage, past a binder. *)
  assert (Hvr : forall A rho rho' delta delta', erel rho rho' -> seq delta delta' ->
    vrel (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
         (fun sigma => reflect n A (venv sigma (renv S rho')) (dcomp sigma delta') (var 0))).
  { intros A rho rho' delta delta' Hr Hd s s' Hs; apply Hre;
      [apply erel_venv; [apply erel_renv, Hr | exact Hs] | apply dcomp_seq; assumption]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]]]]]]]]].
  - intros t rho rho' delta delta' Hr Hd;
      destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                    | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                    | a | | t | C z s t | C t | | t | t | C l r t | a p | A C c p | l | l | l
                    | a b | a a0 a1];
      intros sigma sigma' Hs; simpl; pose proof (dcomp_seq _ _ _ _ Hs Hd) as Hsd.
    + apply Hr, Hs.
    + reflexivity.
    + reflexivity.
    + apply Hif; [apply erel_venv; assumption | exact Hsd | ..];
        apply vrel_shift; [apply Hev; assumption | exact Hs | apply Hev; assumption
                          | exact Hs | apply Hev; assumption | exact Hs].
    + repeat split; [exact Hsd |]; apply erel_venv; assumption.
    + apply Hap; [apply Hev; assumption |].
      apply vrel_shift; [apply Hev; assumption | exact Hs].
    + split; apply Hev; assumption.
    + apply Hfs, Hev; assumption.
    + apply Hsn; [apply Hev; assumption |].
      apply vrel_shift; [intros s s' Hs'; apply Hfs, Hev; assumption | exact Hs].
    + intros x; apply Hev; [apply erel_venv; assumption | apply dscons_seq, Hsd | apply seq_refl].
    + rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ _ Hs); apply Hpa, Hev; assumption.
    + assert (Hu : seq (dup (dcomp sigma delta)) (dup (dcomp sigma' delta')))
        by exact (dup_ext _ _ Hsd).
      assert (Hr' : erel (venv dshift (venv sigma rho)) (venv dshift (venv sigma' rho')))
        by (apply erel_venv; [apply erel_venv; assumption | apply seq_refl]).
      destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
        apply rrel_stuck; [apply Hev; assumption | apply Hev; assumption].
      * apply Hev; assumption.
      * apply Hev; assumption.
      * apply Hev; assumption.
      * rewrite (csubst_ext _ _ c Hu); destruct (decide _ _); apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
        simpl; repeat split;
          [apply Hev; assumption | apply vrel_shift; [apply Hev; assumption | exact Hs]].
      * apply Hev; assumption.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
        apply Hce; [apply Hev; [exact Hr' | exact Hu | apply seq_refl]
                   | apply erel_venv; assumption | exact Hsd | apply Hev; assumption
                   | apply vrel_shift; [apply Hev; assumption | exact Hs]].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
        apply rrel_stuck_nat; [apply Hev; assumption | apply Hev; assumption].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
        apply rrel_stuck_empty; [apply Hev; assumption | apply Hev; assumption].
      * reflexivity.
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
        apply Hcs; [apply erel_venv; assumption | exact Hsd | apply Hev; assumption
                   | apply vrel_shift; [apply Hev; assumption | exact Hs]].
      * rewrite (dsubst_ext _ _ r Hsd), (dsubst_ext _ _ r' Hsd), (csubst_ext _ _ a Hsd).
        destruct (dim_eqb _ _); [apply Hev; assumption |].
        destruct (decide _ _); [apply Hev; [exact Hr' | exact Hu | apply seq_refl] |].
        apply Hci; [apply erel_venv; assumption | exact Hsd | apply Hev; assumption
                   | apply vrel_shift; [apply Hev; assumption | exact Hs]].
    + reflexivity.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); apply Hev; assumption.
    + rewrite (csubst_ext _ _ a Hsd); destruct (decide _ _); simpl; apply Hev; assumption.
    + apply Hun; try assumption; apply Hev; assumption.
    + reflexivity.
    + rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ _ Hs); destruct (dsubst _ _); reflexivity.
    + apply Hs1; [apply erel_venv; assumption | exact Hsd | ..];
        apply vrel_shift; [apply Hev; assumption | exact Hs | apply Hev; assumption
                          | exact Hs | apply Hev; assumption | exact Hs].
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + rewrite (csubst_ext _ _ c Hsd); destruct (decide _ _); [apply Hev; assumption | apply vrel_code; assumption].
    + apply rrel_lift, Hev; assumption.
    + reflexivity.
    + apply rrel_succ, Hev; assumption.
    + apply Hnr; [apply erel_venv; assumption | exact Hsd | ..];
        apply vrel_shift; [apply Hev; assumption | exact Hs | apply Hev; assumption | exact Hs].
    + apply Hem; [apply erel_venv; assumption | exact Hsd |];
        apply vrel_shift; [apply Hev; assumption | exact Hs].
    + reflexivity.
    + apply Hev; assumption.
    + apply Hev; assumption.
    + apply Hsr; [apply erel_venv; assumption | exact Hsd |];
        apply vrel_shift; [apply Hev; assumption | exact Hs].
    + rewrite (csubst_ext _ _ a Hsd); split; [reflexivity | apply Hev; assumption].
    + apply Hid; [apply erel_venv; assumption | exact Hsd |];
        apply vrel_shift; [apply Hev; assumption | exact Hs].
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
    + apply vrel_code; assumption.
  - intros ca ca' c rho rho' d d' r r' a T T' w w' Hca Hr Hd HT Hw;
      destruct ca; destruct ca'; simpl in Hca; try contradiction; try discriminate;
      simpl; try reflexivity.
    + injection Hca as ->.
      apply (opt_match2 rrel eq_refl).
      * apply rsys_ext; intros C _; apply Hrb;
          [apply erel_venv; [apply erel_venv; [exact Hr | apply seq_refl] | apply seq_refl]
          | apply dcomp_seq; [apply seq_refl | exact (dup_ext _ _ Hd)]
          | apply vrel_shift; [exact HT | apply seq_refl]].
      * apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw].
      * intros Ts b; apply Hre; [exact Hr | apply dscons_seq, Hd].
    + destruct Hca as (<- & Hd0 & Hr0).
      rewrite (ty_dsubst_ext t _ _ Hd0).
      apply Hev; [| apply seq_refl | apply seq_refl].
      repeat apply erel_econs; try assumption; [apply vrel_tube; assumption |].
      intros k; apply vrel_tube, Hev; [exact Hr0 | apply seq_refl].
  - intros A B rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (erel_venv _ _ dshift _ Hr (seq_refl _)) as Hrs.
    pose proof (dup_ext _ _ Hd) as Hu.
    pose proof (Hw dvar dvar (seq_refl _)) as Hw0.
    rewrite (part_ty_ext _ _ A Hd), (part_ty_ext _ _ B Hd),
      (clauses_forall_rrel _ T T' is_rinl HT is_rinl_rrel),
      (clauses_forall_rrel _ T T' is_rinr HT is_rinr_rrel).
    destruct (w dvar); destruct (w' dvar); simpl in Hw0; try contradiction; try discriminate;
      try reflexivity;
      try match goal with
          | |- context [clauses_forall ?Cs T' is_rinl] => destruct (clauses_forall Cs T' is_rinl)
          | |- context [clauses_forall ?Cs T' is_rinr] => destruct (clauses_forall Cs T' is_rinr)
          end;
      try (apply (opt_match4 rrel eq_refl);
           [ apply Hrt; assumption | apply Hrt; assumption
           | apply rsys_ext; intros C _; apply Hrb;
               [apply erel_venv; [exact Hrs | apply seq_refl]
               | apply dcomp_seq; [apply seq_refl | exact Hu]
               | apply vrel_shift; [exact HT | apply seq_refl]]
           | apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw]
           | intros A' B' Ts b0; apply rrel_ne; [exact Hr | apply dscons_seq, Hd]]).
    + simpl; apply Hev; [| apply seq_refl | apply seq_refl].
      apply erel_econs; [apply vrel_out, Hw |]; apply erel_econs; [| exact Hr].
      apply vrel_tube, vrel_out, HT.
    + simpl; apply Hev; [| apply seq_refl | apply seq_refl].
      apply erel_econs; [apply vrel_out, Hw |]; apply erel_econs; [| exact Hr].
      apply vrel_tube, vrel_out, HT.
  - intros A a0 a1 rho rho' d d' r r' a T T' w w' Hr Hd HT Hw; simpl.
    pose proof (erel_venv _ _ dshift _ Hr (seq_refl _)) as Hrs.
    pose proof (dup_ext _ _ Hd) as Hu.
    pose proof (Hw dvar dvar (seq_refl _)) as Hw0.
    rewrite (part_ty_ext _ _ A Hd), (part_tm_ext _ _ a0 Hd), (part_tm_ext _ _ a1 Hd),
      (clauses_forall_rrel _ T T' is_ridpair HT is_ridpair_rrel).
    destruct (w dvar); destruct (w' dvar); simpl in Hw0; try contradiction; try discriminate;
      try reflexivity;
      try match goal with
          | |- context [clauses_forall ?Cs T' is_ridpair] =>
              destruct (clauses_forall Cs T' is_ridpair)
          end;
      try (apply (opt_match5 rrel eq_refl);
           [ apply Hrt; assumption
           | apply Hrb; [exact Hrs | exact Hu | apply Hev; assumption]
           | apply Hrb; [exact Hrs | exact Hu | apply Hev; assumption]
           | apply rsys_ext; intros C _; apply Hrb;
               [apply erel_venv; [exact Hrs | apply seq_refl]
               | apply dcomp_seq; [apply seq_refl | exact Hu]
               | apply vrel_shift; [exact HT | apply seq_refl]]
           | apply Hrb; [exact Hr | apply dscons_seq, Hd | exact Hw]
           | intros A' u0 u1 Ts b0; apply rrel_ne; [exact Hr | apply dscons_seq, Hd]]).
    destruct Hw0 as (<- & _).
    rewrite (vidcof_rrel r r' _ T T' _ HT).
    simpl; split; [reflexivity |].
    apply Hev; [| apply seq_refl | apply seq_refl].
    apply erel_econs; [apply vrel_idpath, Hw |]; apply erel_econs; [| exact Hr].
    apply vrel_tube, vrel_idpath, HT.
  - intros C s rho rho' delta delta' wz wz' x x' Hr Hd Hwz Hx; simpl.
    pose proof (erel_renv S _ _ Hr) as Hrs.
    pose proof (erel_renv S _ _ Hrs) as Hrss.
    pose proof (Hx dvar dvar (seq_refl _)) as Hx0.
    destruct (x dvar); destruct (x' dvar); simpl in Hx0; try contradiction; try discriminate;
      try reflexivity.
    injection Hx0 as ->.
    destruct t;
      try solve [apply (opt_match3 rrel eq_refl);
        [ apply Hrt; [apply erel_econs; [apply vrel_nf | exact Hrs] | exact Hd]
        | apply Hrb; [apply erel_econs; [apply vrel_nf | exact Hr] | exact Hd | exact Hwz]
        | apply Hrb;
            [apply erel_econs; [apply vrel_nf | exact Hrss] | exact Hd |
             apply Hev; [| exact Hd]; apply erel_econs; [| apply erel_econs; [apply vrel_nf | exact Hrss]];
             intros s0 s0' Hs0; apply Hre;
               [apply erel_venv; [apply erel_econs; [apply vrel_nf | exact Hrss] | exact Hs0]
               | apply dcomp_seq; assumption]]
        | intros C' z' s'; apply Hre; [apply erel_econs; assumption | exact Hd]]];
      [apply Hwz, seq_refl |].
    apply Hev; [| exact Hd | apply seq_refl].
    apply erel_econs; [| apply erel_econs; [apply vrel_pred, Hx | exact Hr]].
    intros s0 s0' Hs0; apply Hnr;
      [apply erel_venv; [exact Hr | exact Hs0] | apply dcomp_seq; [exact Hs0 | exact Hd]
      | apply vrel_shift; [exact Hwz | exact Hs0] | apply vrel_shift; [apply vrel_pred, Hx | exact Hs0]].
  - intros C rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar dvar (seq_refl _)) as Hx0.
    destruct (x dvar); destruct (x' dvar); simpl in Hx0; try contradiction; try discriminate;
      try reflexivity.
    injection Hx0 as ->; apply (opt_match1 rrel eq_refl);
      [ apply Hrt; [apply erel_econs; [apply vrel_nf | apply erel_renv, Hr] | exact Hd]
      | intros C'; apply Hre; [apply erel_econs; assumption | exact Hd]].
  - intros C l r rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar dvar (seq_refl _)) as Hx0.
    pose proof (erel_renv S _ _ Hr) as Hrs.
    destruct (x dvar) as [ | A0 rho1 d1 e | | | | | | | | | | ];
      destruct (x' dvar) as [ | A2 rho2 d2 e2 | | | | | | | | | | ]; simpl in Hx0;
      try contradiction; try discriminate; try reflexivity.
    + destruct Hx0 as (<- & Hd1 & <- & Hr1).
      destruct A0 as [| A B | A B | A a0 a1 | c T f B | | k | c | | | | A B | A a0 a1];
        simpl; try reflexivity.
      apply (opt_match3 rrel eq_refl).
      * apply Hrt; [apply erel_econs; [apply (Hvr _ _ _ _ _ Hr1 Hd1) | exact Hrs] | exact Hd].
      * apply Hrb;
          [ apply erel_econs; [intros s s' Hs; exact (Hvr A _ _ _ _ Hr1 Hd1 s s' Hs) | exact Hrs]
          | exact Hd
          | apply Hev; [apply erel_econs; [apply (Hvr _ _ _ _ _ Hr1 Hd1) | exact Hrs] | exact Hd]].
      * apply Hrb;
          [ apply erel_econs; [intros s s' Hs; exact (Hvr B _ _ _ _ Hr1 Hd1 s s' Hs) | exact Hrs]
          | exact Hd
          | apply Hev; [apply erel_econs; [apply (Hvr _ _ _ _ _ Hr1 Hd1) | exact Hrs] | exact Hd]].
      * intros C' l' r'; apply Hre; [apply erel_econs; assumption | exact Hd].
    + apply Hev; [apply erel_econs; [apply vrel_out, Hx | exact Hr] | exact Hd | apply seq_refl].
    + apply Hev; [apply erel_econs; [apply vrel_out, Hx | exact Hr] | exact Hd | apply seq_refl].
  - intros A C c rho rho' delta delta' x x' Hr Hd Hx; simpl.
    pose proof (Hx dvar dvar (seq_refl _)) as Hx0.
    pose proof (erel_renv S _ _ Hr) as Hrs.
    rewrite (ty_dsubst_ext A _ _ Hd), (ty_dsubst_ext C _ _ Hd), (tm_dsubst_ext c _ _ Hd).
    destruct (x dvar) as [ | A0 rho1 d1 e | | | | | | | | | a0 p0 | ];
      destruct (x' dvar) as [ | A2 rho2 d2 e2 | | | | | | | | | a2 p2 | ]; simpl in Hx0;
      try contradiction; try discriminate; try reflexivity.
    + destruct Hx0 as (<- & Hd1 & <- & Hr1).
      destruct A0 as [| A0 B | A0 B | A0 u0 u1 | c0 T f B | | k | c0 | | | | A0 B | A0 u0 u1];
        simpl; try reflexivity.
      pose proof (fun t => Hev t _ _ _ _ Hr1 Hd1) as Hev1.
      apply (opt_match3 rrel eq_refl).
      * apply Hrt; assumption.
      * apply Hrt; [| exact Hd].
        apply erel_econs; [| exact Hrs].
        intros s s' Hs; apply Hre;
          [ apply erel_venv; [apply erel_econs; [apply vrel_ren, Hev1 | exact Hrs] | exact Hs]
          | apply dcomp_seq; [exact Hs | apply seq_refl]].
      * apply Hrb;
          [ apply erel_econs; [| exact Hr]; apply Hev;
              [apply erel_econs; [apply Hev1 | exact Hr] | apply seq_refl]
          | exact Hd | apply Hev; assumption].
      * intros A' C' c'; apply Hre; [| exact Hd].
        apply erel_econs; [| exact Hr].
        intros s s' Hs; simpl; split; [apply Hev1, Hs | apply Hx, Hs].
    + destruct Hx0 as (<- & _); apply Hev; [apply erel_econs; [apply vrel_idpath, Hx | exact Hr] | apply seq_refl | apply seq_refl].
  - intros a rho rho' delta delta' wf wf' g g' Hr Hd Hwf Hg sigma sigma' Hs; simpl.
    rewrite (csubst_ext _ _ a (dcomp_seq _ _ _ _ Hs Hd)).
    destruct (decide _ _); [| apply Hug, Hg, Hs].
    apply Hap; [apply Hfs, Hwf, Hs | apply vrel_shift; assumption].
  - intros f f' a a' Hf Ha; destruct f; destruct f'; simpl in Hf; try contradiction;
      try discriminate; simpl; try reflexivity.
    + destruct Hf as (<- & Hd & <- & Hr); destruct t; simpl; try reflexivity.
      rewrite (Hrb _ _ _ _ _ _ _ Hr Hd Ha); destruct (readback n _ _ _ a'); [| reflexivity].
      apply Hre; [apply erel_econs |]; assumption.
    + destruct Hf as (<- & Hd & Hr).
      apply Hev; [apply erel_econs; assumption | exact Hd | apply seq_refl].
  - intros p p' r Hp; destruct p; destruct p'; simpl in Hp; try contradiction;
      try discriminate; simpl; try reflexivity.
    + destruct Hp as (<- & Hd & <- & Hr); destruct t; simpl; try reflexivity.
      destruct r; [apply Hev; [exact Hr | exact Hd | apply seq_refl] .. |].
      apply Hre; [exact Hr | apply dscons_seq, Hd].
    + apply Hp.
  - intros C rho rho' delta delta' b b' w1 w1' w2 w2' Hr Hd Hb Hw1 Hw2; simpl.
    pose proof (Hb dvar dvar (seq_refl _)) as Hb0.
    destruct (b dvar); destruct (b' dvar); simpl in Hb0; try contradiction; try discriminate;
      try reflexivity.
    injection Hb0 as ->.
    destruct t;
      try solve [apply (opt_match3 rrel eq_refl);
        [ apply Hrt; [apply erel_econs; [apply vrel_nf | apply erel_renv, Hr] | exact Hd]
        | apply Hrb; [apply erel_econs; [apply vrel_nf | exact Hr] | exact Hd | exact Hw1]
        | apply Hrb; [apply erel_econs; [apply vrel_nf | exact Hr] | exact Hd | exact Hw2]
        | intros C' v1 v2; apply Hre; [apply erel_econs; assumption | exact Hd]]];
      [apply Hw1, seq_refl | apply Hw2, seq_refl].
  - intros C rho rho' delta delta' wb wb' wl wl' x x' Hr Hd Hwb Hwl Hx; simpl.
    assert (Hl : vrel (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0))
                   (fun sigma => vpapp n (wl' (dcomp sigma dshift)) (sigma 0)))
      by (intros s s' Hs; rewrite (Hs 0); apply Hpa, Hwl, dcomp_seq; [exact Hs | apply seq_refl]).
    pose proof (Hx dvar dvar (seq_refl _)) as Hx0.
    destruct (x dvar); destruct (x' dvar); simpl in Hx0; try contradiction; try discriminate;
      try reflexivity.
    + injection Hx0 as ->.
      let neu := apply (opt_match3 rrel eq_refl);
        [ apply Hrt; [apply erel_econs; [apply vrel_nf | apply erel_renv, Hr] | exact Hd]
        | apply Hrb; [apply erel_econs; [apply vrel_nf | exact Hr] | exact Hd | exact Hwb]
        | apply Hrb;
            [apply erel_econs; [apply vrel_loop0 | apply erel_venv; [exact Hr | apply seq_refl]]
            | apply dcomp_seq; [apply seq_refl | exact Hd] | exact Hl]
        | intros C' b' l'; apply Hre; [apply erel_econs; assumption | exact Hd]] in
      destruct t; try solve [neu]; [apply Hwb, seq_refl |];
      destruct d; try solve [neu]; apply Hpa, Hwl, seq_refl.
    + destruct Hx0 as (<- & <- & <- & Ht & Hu).
      rewrite (ty_dsubst_ext C _ _ Hd).
      apply Hev; [| apply seq_refl | apply seq_refl].
      repeat apply erel_econs; try assumption; apply vrel_tube; assumption.
  - intros A rho rho' delta delta' e Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl;
      try reflexivity; try (apply rrel_ne; assumption).
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
        [apply Hre; assumption | apply rrel_ne; assumption].
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar dvar (seq_refl _)) as Hc.
      destruct (eval n c rho delta dvar); destruct (eval n c rho' delta' dvar); simpl in Hc;
        try contradiction; try discriminate; try reflexivity.
      destruct Hc as (<- & Hd0 & Hr0); apply Hre; [exact Hr0 | exact Hd0].
  - intros a b H; destruct a; destruct b; simpl in H; try contradiction; try discriminate;
      simpl; try reflexivity.
    + destruct H as (<- & Hd & <- & H); destruct t; simpl; try reflexivity.
      apply Hre; assumption.
    + destruct H; assumption.
  - intros a b x y H Hx; destruct a; destruct b; simpl in H; try contradiction;
      try discriminate; simpl; try reflexivity.
    + destruct H as (<- & Hd & <- & H); destruct t; simpl; try reflexivity.
      apply Hre; [apply erel_econs |]; assumption.
    + destruct H; assumption.
  - intros a b H; destruct a; destruct b; simpl in H; try contradiction; try discriminate;
      simpl; try reflexivity.
    + destruct H as (<- & Hd & <- & H); destruct t; simpl; try reflexivity.
      rewrite (csubst_ext _ _ c Hd); apply Hre; assumption.
    + exact H.
  - intros A rho rho' delta delta' v v' Hr Hd Hv;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl.
    + apply rnfo_rrel, Hv, seq_refl.
    + pose proof (Hvr A rho rho' delta delta' Hr Hd) as Hx.
      erewrite (Hrb B _ _ _ _ _ _ (erel_econs _ _ _ _ Hx (erel_renv _ _ _ Hr)) Hd);
        [reflexivity |].
      intros s s' Hs; apply Hap; [apply rrel_ren, Hv, Hs | apply vrel_shift; assumption].
    + assert (Hf : vrel (fun s => vfst n (v s)) (fun s => vfst n (v' s)))
        by (intros s s' Hs; apply Hfs, Hv, Hs).
      rewrite (Hrb A _ _ _ _ _ _ Hr Hd Hf).
      erewrite (Hrb B _ _ _ _ _ _ (erel_econs _ _ _ _ Hf Hr) Hd); [reflexivity |].
      intros s s' Hs; apply Hsn; [apply Hv, Hs | apply vrel_shift; assumption].
    + erewrite (Hrb A _ _ _ _ _ _ (erel_venv _ _ _ _ Hr (seq_refl dshift))
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))); [reflexivity |].
      intros s s' Hs; rewrite (Hs 0); apply Hpa, Hv, dcomp_seq; [exact Hs | apply seq_refl].
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrb; assumption |].
      rewrite (Hrb B _ _ _ _ _ _ Hr Hd (Hun a _ _ _ _ _ _ _ _ Hr Hd (Hev f _ _ _ _ Hr Hd) Hv)).
      rewrite (rbsys_ext _ (fun e => readback n T (venv (face_mgu e) rho') (dcomp (face_mgu e) delta')
                                      (vshift (face_mgu e) v'))); [reflexivity |].
      intros e; apply Hrb; [exact (erel_venv _ _ _ _ Hr (seq_refl _))
        | apply dcomp_seq; [apply seq_refl | exact Hd] | apply vrel_shift; [exact Hv | apply seq_refl]].
    + pose proof (Hv dvar dvar (seq_refl _)) as Hv0.
      destruct (v dvar) as [| | | | | | q1 q1' c1 t1 u1 | | | | |];
        destruct (v' dvar) as [| | | | | | q2 q2' c2 t2 u2 | | | | |]; simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * injection Hv0 as ->; reflexivity.
      * destruct Hv0 as (<- & <- & <- & Ht & Hu).
        rewrite (Hrb TS1 _ _ _ _ _ _ Hr Hd Hu).
        rewrite (rsys_ext _ _ (fun C => readback n TS1 rho' delta' (vshift (face_mgu C) t2)));
          [reflexivity |].
        intros C _; apply Hrb; [exact Hr | exact Hd | apply vrel_shift; [exact Ht | apply seq_refl]].
    + pose proof (Hv dvar dvar (seq_refl _)) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * injection Hv0 as ->; reflexivity.
      * destruct Hv0 as (<- & Hd0 & Hr0); apply Hrc; assumption.
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar dvar (seq_refl _)) as Hc.
      destruct (eval n c rho delta dvar); destruct (eval n c rho' delta' dvar); simpl in Hc;
        try contradiction; try discriminate; try reflexivity.
      * apply rnfo_rrel, Hv, seq_refl.
      * destruct Hc as (<- & Hd0 & Hr0); apply Hrb; assumption.
    + apply rnfo_rrel, Hv, seq_refl.
    + apply rnfo_rrel, Hv, seq_refl.
    + pose proof (Hv dvar dvar (seq_refl _)) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; reflexivity.
    + pose proof (Hv dvar dvar (seq_refl _)) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * destruct Hv0 as (_ & _ & <- & _); reflexivity.
      * rewrite (Hrb A _ _ _ _ _ _ Hr Hd (vrel_out _ _ Hv)); reflexivity.
      * rewrite (Hrb B _ _ _ _ _ _ Hr Hd (vrel_out _ _ Hv)); reflexivity.
    + pose proof (Hv dvar dvar (seq_refl _)) as Hv0.
      destruct (v dvar); destruct (v' dvar); simpl in Hv0;
        try contradiction; try discriminate; try reflexivity.
      * destruct Hv0 as (_ & _ & <- & _); reflexivity.
      * destruct Hv0 as (<- & _).
        rewrite (Hrb (TPath (ty_dshift A) a0 a1) _ _ _ _ _ _ Hr Hd (vrel_idpath _ _ Hv)); reflexivity.
  - intros A rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1]; simpl.
    + reflexivity.
    + pose proof (erel_econs _ _ _ _ (Hvr A rho rho' delta delta' Hr Hd) (erel_renv S _ _ Hr))
        as Hx.
      rewrite (Hrt A _ _ _ _ Hr Hd), (Hrt B _ _ _ _ Hx Hd); reflexivity.
    + pose proof (erel_econs _ _ _ _ (Hvr A rho rho' delta delta' Hr Hd) (erel_renv S _ _ Hr))
        as Hx.
      rewrite (Hrt A _ _ _ _ Hr Hd), (Hrt B _ _ _ _ Hx Hd); reflexivity.
    + rewrite (Hrt A _ _ _ _ (erel_venv _ _ _ _ Hr (seq_refl dshift))
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))).
      rewrite (Hrb A _ _ _ _ _ _ Hr (dscons_seq d0 _ _ Hd) (Hev a0 _ _ _ _ Hr Hd)).
      rewrite (Hrb A _ _ _ _ _ _ Hr (dscons_seq d1 _ _ Hd) (Hev a1 _ _ _ _ Hr Hd)).
      reflexivity.
    + rewrite (csubst_ext _ _ a Hd); destruct (decide _ _); [apply Hrt; assumption |].
      rewrite (Hrt B _ _ _ _ Hr Hd).
      pose proof (fun e => erel_venv _ _ (face_mgu e) _ Hr (seq_refl _)) as He.
      assert (Hs : forall e, seq (dcomp (face_mgu e) delta) (dcomp (face_mgu e) delta'))
        by (intros e; apply dcomp_seq; [apply seq_refl | exact Hd]).
      rewrite (rbsys_ty_ext _ (fun e => readback_ty n T (venv (face_mgu e) rho')
                                         (dcomp (face_mgu e) delta')));
        [| intros e; apply Hrt; [apply He | apply Hs]].
      rewrite (rbsys_ext (fun e => readback _ _ _ _ _) (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')
                                      (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta'))));
        [reflexivity |].
      intros e; apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]].
    + reflexivity.
    + reflexivity.
    + pose proof (Hev c rho rho' delta delta' Hr Hd dvar dvar (seq_refl _)) as Hc.
      destruct (eval n c rho delta dvar); destruct (eval n c rho' delta' dvar); simpl in Hc;
        try contradiction; try discriminate; try reflexivity.
      * injection Hc as ->; reflexivity.
      * destruct Hc as (<- & Hd0 & Hr0); apply Hrt; assumption.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + rewrite (Hrt A _ _ _ _ Hr Hd), (Hrt B _ _ _ _ Hr Hd); reflexivity.
    + rewrite (Hrt A _ _ _ _ Hr Hd).
      rewrite (Hrb A _ _ _ _ _ _ Hr Hd (Hev a0 _ _ _ _ Hr Hd)).
      rewrite (Hrb A _ _ _ _ _ _ Hr Hd (Hev a1 _ _ _ _ Hr Hd)).
      reflexivity.
  - intros l A rho rho' delta delta' Hr Hd;
      destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c | | | | A B | A a0 a1]; simpl.
    + reflexivity.
    + pose proof (erel_econs _ _ _ _ (Hvr A rho rho' delta delta' Hr Hd) (erel_renv S _ _ Hr))
        as Hx.
      rewrite (Hrc l A _ _ _ _ Hr Hd), (Hrc l B _ _ _ _ Hx Hd); reflexivity.
    + pose proof (erel_econs _ _ _ _ (Hvr A rho rho' delta delta' Hr Hd) (erel_renv S _ _ Hr))
        as Hx.
      rewrite (Hrc l A _ _ _ _ Hr Hd), (Hrc l B _ _ _ _ Hx Hd); reflexivity.
    + rewrite (Hrc l A _ _ _ _ (erel_venv _ _ _ _ Hr (seq_refl dshift))
                 (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd))).
      rewrite (Hrb A _ _ _ _ _ _ Hr (dscons_seq d0 _ _ Hd) (Hev a0 _ _ _ _ Hr Hd)).
      rewrite (Hrb A _ _ _ _ _ _ Hr (dscons_seq d1 _ _ Hd) (Hev a1 _ _ _ _ Hr Hd)).
      reflexivity.
    + rewrite (Hrc l B _ _ _ _ Hr Hd), (csubst_ext _ _ c Hd).
      destruct (decide _ _); [rewrite (Hrc l T _ _ _ _ Hr Hd); reflexivity |].
      pose proof (fun e => erel_venv _ _ (face_mgu e) _ Hr (seq_refl _)) as He.
      assert (Hs : forall e, seq (dcomp (face_mgu e) delta) (dcomp (face_mgu e) delta'))
        by (intros e; apply dcomp_seq; [apply seq_refl | exact Hd]).
      rewrite (rbsys_ext (fun e => readback_code _ _ _ _ _) (fun e => readback_code n l T (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')));
        [| intros e; apply Hrc; [apply He | apply Hs]].
      rewrite (rbsys_ext (fun e => readback _ _ _ _ _) (fun e => readback n (equiv T B) (venv (face_mgu e) rho')
                                      (dcomp (face_mgu e) delta')
                                      (eval n f (venv (face_mgu e) rho') (dcomp (face_mgu e) delta'))));
        [reflexivity |].
      intros e; apply Hrb; [apply He | apply Hs | apply Hev; [apply He | apply Hs]].
    + reflexivity.
    + reflexivity.
    + apply Hrb; [exact Hr | exact Hd | apply Hev; assumption].
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + rewrite (Hrc l A _ _ _ _ Hr Hd), (Hrc l B _ _ _ _ Hr Hd); reflexivity.
    + rewrite (Hrc l A _ _ _ _ Hr Hd).
      rewrite (Hrb A _ _ _ _ _ _ Hr Hd (Hev a0 _ _ _ _ Hr Hd)).
      rewrite (Hrb A _ _ _ _ _ _ Hr Hd (Hev a1 _ _ _ _ Hr Hd)).
      reflexivity.
Qed.

(** * Components *)

Corollary reflect_vrel n A rho rho' delta delta' e :
  erel rho rho' -> seq delta delta' ->
  vrel (vreflect n A rho delta e) (vreflect n A rho' delta' e).
Proof.
  intros H Hd sigma sigma' Hs; unfold vreflect; rewrite (tm_dsubst_ext e _ _ Hs).
  destruct (eval_vrel n) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hre & _).
  apply Hre; [apply erel_venv | apply dcomp_seq]; assumption.
Qed.

(** The environment of a context reads equal stages alike. *)
Corollary env_erel n Gamma : forall xi, erel (env n Gamma xi) (env n Gamma xi).
Proof.
  induction Gamma as [| A Gamma IH]; intros xi; simpl; [intros k; apply vrel_nf |].
  apply erel_econs; [apply reflect_vrel; [apply IH | apply seq_refl] | apply IH].
Qed.
