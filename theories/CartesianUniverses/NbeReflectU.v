(** The statements of NbeReflect.v at a universe, C4's Norm, part
    (n3d7b3b3) (docs/plans/c4-norm.md): reflection, gluing, readback,
    eventual definedness and type readback at [TU j] and a relation
    equivalent to the relation at [TU j] below the level, under the
    hypothesis that this relation is [urel j (teq j)], as [uels_lt]
    (NbePerLevels.v) gives at the level's universes. Reflection at a
    universe reads a neutral as a neutral code, which reads back as
    itself; a pair related from a stage on is, at that stage, read as
    at its shift read at the identity stage, a pointwise equal stage
    ([ucase_seq]); and a computation that agrees at a stage with one
    read at the identity stage reads its codes with cofinally
    equivalent environments ([ucase_cof]) and reads back alike
    ([urb_cof]).
    Part (n3d8e2) adds the natural codes ([unat]) of reflected and
    glued computations, from NbeUnatStages.v, and part (n3d8h1c3)
    their Kan clauses at the decodings ([ukel], NbeKanClause.v), which
    glue along the stages (NbeKanStages.v's [ukel_stages]): each stage
    reads a neutral code or agrees with a related computation, which
    has the clause.

    Source: Written here. C3 has no universes; the statements are
    C3's NbeGlue.v's at a closure and a relation (NbeReflect.v), and
    the relation at a universe is C4's [urel] (NbePer.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1Agree,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeCofLevels,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbeUnatStages,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbePerTrans, CartesianUniverses.NbePerLevels, CartesianUniverses.NbeKanStages, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerLaws NbeCofLevels NbeShiftCodes NbeRenLaws
  NbePerTrans NbePerLevels NbeCofReadings NbeUnatStages NbeKanStages.
From Loquat.CartesianUniverses Require Export NbeS1Agree.

(** * The cases of [univ_rel] *)

(** At the stages [σ] and [σ'], [c] and [c'] read the same neutral
    code, or codes whose decodings are equal at the level [j] under the
    renaming [ξ] of their environments: [univ_rel (teq j)] at one
    stage. *)
Definition ucase (j : nat) (c : comp) (sigma : stage) (c' : comp) (sigma' : stage) (xi : nat -> nat)
  : Prop :=
  (exists e, ccne c sigma e /\ ccne c' sigma' e) \/
  (exists A delta1 A' delta1' R, ccode c sigma A delta1 /\ ccode c' sigma' A' delta1' /\
     teq j A (cenv_ren xi (ccode_env c sigma)) delta1 A' (cenv_ren xi (ccode_env c' sigma')) delta1' R).

(** The cases at pointwise equal stages. *)
Lemma ucase_seq j c sigma c' sigma' xi s1 s1' : creg c -> creg c' -> seq sigma s1 -> seq sigma' s1' ->
  ucase j c sigma c' sigma' xi -> ucase j c s1 c' s1' xi.
Proof.
  intros Rc Rc' S S' [(e & He & He') | (A & d1 & A' & d1' & R & Hc & Hc' & D)].
  - left; exists e; split; [exact (ccne_seq _ _ _ _ Rc S He) | exact (ccne_seq _ _ _ _ Rc' S' He')].
  - destruct (ccode_stage_seq _ _ _ _ _ Rc S Hc) as (d2 & Hd & Sd).
    destruct (ccode_stage_seq _ _ _ _ _ Rc' S' Hc') as (d2' & Hd' & Sd').
    right; exists A, d2, A', d2', R; split; [exact Hd | split; [exact Hd' |]].
    apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_ren _ _ (cereg_code _ _ Rc))
                    (cereg_ren _ _ (cereg_code _ _ Rc'))));
      [apply cereg_ren, cereg_code, Rc | apply cereg_ren, cereg_code, Rc'
      | apply ceenv_ren, ceenv_code_seq; assumption | exact Sd
      | apply ceenv_ren, ceenv_code_seq; assumption | exact Sd'].
Qed.

(** The cases of a computation whose readings at [σ] are cofinal with
    those of [x] at [τ]. *)
Lemma ucase_cof j c sigma x tau c' sigma' xi : creg c -> creg x -> creg c' ->
  rcof (fun m => c m sigma) (fun m => x m tau) ->
  ucase j x tau c' sigma' xi -> ucase j c sigma c' sigma' xi.
Proof.
  intros Rc Rx Rc' Q [(e & (m & E) & He') | (A & d1 & A' & d1' & R & (m & r & E) & Hc' & D)].
  - left; exists e; split; [| exact He'].
    destruct (proj2 Q m) as (m' & L); rewrite E in L; simpl in L; exists m'; exact L.
  - destruct (proj2 Q m) as (m' & L); rewrite E in L.
    destruct (rle_code_inv _ _ _ _ L) as (r' & d2 & E' & Sd).
    right; exists A, d2, A', d1', R; split; [exists m', r'; exact E' | split; [exact Hc' |]].
    pose proof (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_ren _ _ (cereg_code _ _ Rx))
                         (cereg_ren _ _ (cereg_code _ _ Rc'))) _ d2 _ d1'
                  (cereg_ren _ _ (cereg_code _ _ Rx)) (cereg_ren _ _ (cereg_code _ _ Rc'))
                  (ceenv_refl _) Sd (ceenv_refl _) (seq_refl _)) as D2.
    apply (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D2 (cereg_ren _ _ (cereg_code _ _ Rx))
                    (cereg_ren _ _ (cereg_code _ _ Rc'))));
      [apply cereg_ren, cereg_code, Rc | apply cereg_ren, cereg_code, Rc'
      | apply cenv_cof_ren, (rcof_cenv (fun m => x m tau) (fun m => c m sigma)), rcof_sym, Q
      | split; apply cenv_le_refl].
Qed.

(** Computations that read the same neutral code at two stages read
    cofinally there. *)
Lemma rcof_ccne c sigma x tau e : cmono c -> cmono x -> ccne c sigma e -> ccne x tau e ->
  rcof (fun m => c m sigma) (fun m => x m tau).
Proof.
  intros Mc Mx (m1 & E1) (m2 & E2).
  assert (F : forall d s m0, cmono d -> d m0 s = RNf e -> forall m, rle (d m s) (RNf e)).
  { intros d s m0 Md E m; pose proof (Md _ _ (Nat.le_max_r m m0) s) as L; rewrite E in L; simpl in L.
    rewrite <- L; exact (Md _ _ (Nat.le_max_l m m0) s). }
  split; intros m; [exists m2; rewrite E2 | exists m1; rewrite E1]; eapply F; eassumption.
Qed.

(** * Readback at a universe *)

Lemma urb_ccne j c e : cmono c -> ccne c dvar e -> urb j c (pushlift e).
Proof.
  intros M (m & E); exists (S m); simpl.
  pose proof (M _ _ (Nat.le_succ_diag_r m) dvar) as L; rewrite E in L; simpl in L; rewrite L; reflexivity.
Qed.

Lemma ccne_at xi sigma c e : creg c -> ccne c sigma e -> ccne (cren xi (comp_shift sigma c)) dvar (tm_ren xi e).
Proof.
  intros R H; apply ccne_ren; exact (ccne_seq _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma)) H).
Qed.

(** Readback at a universe reads only the identity stage. *)
Lemma urb_at j c d t : cmono d -> (forall m, exists m', rle (c m dvar) (d m' dvar)) -> urb j c t -> urb j d t.
Proof.
  intros Md Hcd (m & H); destruct (Hcd m) as (m' & L); exists (Nat.max m m').
  assert (E : forall n v, readback n (TU j) (fun _ => vbot) dvar v =
                          readback n (TU j) (fun _ => vbot) dvar (fun _ => v dvar))
    by (intros [| n] v; reflexivity).
  rewrite E in H |- *.
  apply (readback_le m (Nat.max m m') (TU j) (fun _ => vbot) (fun _ => vbot) dvar dvar
           (fun _ => c m dvar) (fun _ => d (Nat.max m m') dvar) t);
    [lia | apply env_le_refl | apply seq_refl | | exact H].
  intros s; eapply rle_trans; [apply L | apply Md; lia].
Qed.

(** A computation whose readings at [σ] are above those of [x] at [τ]
    reads back at a universe as [x] does, at their stages. *)
Lemma urb_cof j xi c sigma x tau t : creg c -> creg x ->
  (forall m, exists m', rle (x m tau) (c m' sigma)) ->
  urb j (cren xi (comp_shift tau x)) t -> urb j (cren xi (comp_shift sigma c)) t.
Proof.
  intros Rc Rx Q; apply urb_at; [apply cmono_at, Rc |]; intros m.
  destruct (Q m) as (m' & L); exists m'; apply rle_ren.
  eapply rle_trans; [exact (creg_rle x m _ _ Rx (dcomp_id_l tau)) |].
  eapply rle_trans; [exact L | exact (creg_rle c m' _ _ Rc (seq_sym _ _ (dcomp_id_l sigma)))].
Qed.

Lemma comp_eq_shift_id sigma c : creg c -> comp_eq (comp_shift dvar (comp_shift sigma c)) (comp_shift sigma c).
Proof.
  intros R; exact (comp_eq_trans _ _ _ (comp_eq_shift_comp _ _ _ R) (comp_eq_shift_seq _ _ _ R (dcomp_id_l sigma))).
Qed.

Section Univ.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_urel : forall j, j < l -> releq (U j) (urel j (teq j)).

(** A closure equal to a universe at its head is that universe. *)
Lemma teq_univ_head j rho delta A1 rho1 delta1 R :
  teq_ l U (TU j) rho delta A1 rho1 delta1 R -> lhead A1 rho1 delta1 ->
  A1 = TU j /\ j < l /\ releq R (U j).
Proof.
  intros H Hl; inversion H; subst.
  - split; [reflexivity | split; assumption].
  - unfold lhead in Hl; congruence.
  - destruct (proj1 H1) as (A2 & delta2 & Hc); destruct (Hl _ _ Hc).
Qed.

Lemma teq_univ_urel j rho delta rho1 delta1 R c c' :
  teq_ l U (TU j) rho delta (TU j) rho1 delta1 R -> R c c' -> urel j (teq j) c c'.
Proof.
  intros D H; destruct (teq_univ_head _ _ _ _ _ _ _ D I) as (_ & Hj & E).
  exact (proj1 (U_urel j Hj c c') (proj1 (E c c') H)).
Qed.

(** Reflection at a universe reads a neutral as a neutral code. *)
Lemma cneu_univ j rho delta c sigma e : cmono c -> cneu l U (TU j) rho delta c sigma e -> ccne c sigma e.
Proof.
  intros M N; destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TU j) rho delta) N)
    as (A1 & rho1 & delta1 & R1 & _ & Hh & D & _ & L).
  destruct (teq_univ_head _ _ _ _ _ _ _ D Hh) as (-> & _).
  destruct (L 1) as (m0 & H); simpl in H; exists m0; exact H.
Qed.

(** * The statements at a universe *)

Lemma crefl_univ j rho delta R : j < l -> releq R (U j) -> crefl_at l U (TU j) rho delta R.
Proof.
  intros Hj HR c c' Rc Rc' H; apply HR, (U_urel j Hj).
  assert (P : forall xi sigma, ucase j c sigma c' sigma xi /\
    exists t, urb j (cren xi (comp_shift sigma c)) t /\ urb j (cren xi (comp_shift sigma c')) t).
  { intros xi sigma; destruct (H sigma) as [(e & _ & N & N') | (R' & D & HR')].
    - pose proof (cneu_univ _ _ _ _ _ _ (proj1 Rc) N) as C.
      pose proof (cneu_univ _ _ _ _ _ _ (proj1 Rc') N') as C'.
      split; [left; exists e; split; assumption |].
      exists (pushlift (tm_ren xi e)); split; apply urb_ccne;
        first [apply cmono_at; assumption | apply ccne_at; assumption].
    - destruct (teq_univ_urel _ _ _ _ _ _ _ _ D HR') as ((_ & _ & Hu) & Hb & _).
      split; [exact (ucase_seq _ _ _ _ _ _ _ _ Rc Rc' (dcomp_id_l sigma) (dcomp_id_l sigma) (Hu xi dvar)) |].
      destruct (Hb xi dvar) as (t & Ht & Ht'); exists t; split.
      + exact (urb_eq _ _ _ _ (cmono_at _ _ _ Rc) (comp_eq_ren _ _ _ (comp_eq_shift_id _ _ Rc)) Ht).
      + exact (urb_eq _ _ _ _ (cmono_at _ _ _ Rc') (comp_eq_ren _ _ _ (comp_eq_shift_id _ _ Rc')) Ht'). }
  (* The shifts of [c] and [c'] at a stage where they read codes are
     related, so their codes are natural. *)
  assert (N : forall d, creg d -> (forall sigma, (exists e, cneu l U (TU j) (cenv_shift sigma rho)
             (dcomp sigma delta) d sigma e) \/ urel j (teq j) (comp_shift sigma c) (comp_shift sigma c') /\
             (d = c \/ d = c')) -> unat (teq j) d).
  { intros d Rd Hd; apply (unat_stages _ _ Rd); intros sigma A d1 K.
    destruct (Hd sigma) as [(e & Ne) | ((_ & _ & Nc & Nc' & _) & [-> | ->])]; [| exact Nc | exact Nc'].
    destruct (ccne_ccode _ _ _ _ _ (proj1 Rd) (cneu_univ _ _ _ _ _ _ (proj1 Rd) Ne) K). }
  split; [split; [exact Rc | split; [exact Rc' |]] | split; [| split; [| split]]];
    [intros xi sigma; apply (P xi sigma) .. | | |].
  3:{ (* Each side reads at each stage a neutral code, or agrees with its
         shift there, which is Kan where the clause glues. *)
      split; apply ukel_stages; first [exact Rc | exact Rc' | intros sigma];
        destruct (H sigma) as [(e & _ & Ne & Ne') | (R' & D & HR')];
        first [left; exists e; first [exact (cneu_univ _ _ _ _ _ _ (proj1 Rc) Ne)
                                     | exact (cneu_univ _ _ _ _ _ _ (proj1 Rc') Ne')] | right].
      - exists (comp_shift sigma c); split; [apply creg_shift, Rc | split; [| exact (rcof_shift_id _ _ Rc)]].
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (teq_univ_urel _ _ _ _ _ _ _ _ D HR')))))).
      - exists (comp_shift sigma c'); split; [apply creg_shift, Rc' | split; [| exact (rcof_shift_id _ _ Rc')]].
        exact (proj2 (proj2 (proj2 (proj2 (proj2 (teq_univ_urel _ _ _ _ _ _ _ _ D HR')))))). }
  - apply (N _ Rc); intros sigma; destruct (H sigma) as [(e & _ & Ne & _) | (R' & D & HR')];
      [left; exists e; exact Ne | right; split; [exact (teq_univ_urel _ _ _ _ _ _ _ _ D HR') | left; reflexivity]].
  - apply (N _ Rc'); intros sigma; destruct (H sigma) as [(e & _ & _ & Ne) | (R' & D & HR')];
      [left; exists e; exact Ne | right; split; [exact (teq_univ_urel _ _ _ _ _ _ _ _ D HR') | right; reflexivity]].
Qed.

Lemma cglue_univ j rho delta R : j < l -> releq R (U j) -> cglue_at l U (TU j) rho delta R.
Proof.
  intros Hj HR c d Rc Hd H; apply HR, (U_urel j Hj); apply HR, (U_urel j Hj) in Hd.
  destruct Hd as ((Rd & _) & _ & Nd & _ & Kd).
  assert (P : forall xi sigma, ucase j c sigma d sigma xi /\
    exists t, urb j (cren xi (comp_shift sigma c)) t /\ urb j (cren xi (comp_shift sigma d)) t).
  { intros xi sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    destruct (teq_univ_urel _ _ _ _ _ _ _ _ D Hx) as ((Rx & _ & Hu) & Hb & _).
    assert (Q : rcof (fun m => c m sigma) (fun m => x m dvar)).
    { destruct Ax as [Q | (e & N & Nx)]; [exact Q |].
      exact (rcof_ccne _ _ _ _ _ (proj1 Rc) (proj1 Rx) (cneu_univ _ _ _ _ _ _ (proj1 Rc) N)
               (cneu_univ _ _ _ _ _ _ (proj1 Rx) Nx)). }
    split.
    - apply (ucase_seq _ _ _ _ _ _ _ _ Rc Rd (seq_refl sigma) (dcomp_id_l sigma)).
      exact (ucase_cof _ _ _ _ _ _ _ _ Rc Rx Rd Q (Hu xi dvar)).
    - destruct (Hb xi dvar) as (t & Ht & Ht'); exists t; split.
      + exact (urb_cof _ _ _ _ _ _ _ Rc Rx (proj2 Q) Ht).
      + exact (urb_eq _ _ _ _ (cmono_at _ _ _ Rd) (comp_eq_ren _ _ _ (comp_eq_shift_id _ _ Rd)) Ht'). }
  split; [split; [exact Rc | split; [exact Rd |]] | split; [| split; [| split; [exact Nd |]]]];
    [intros xi sigma; apply (P xi sigma) .. | |].
  2:{ (* [c] reads at each stage a neutral code, or agrees with a
         computation related to a shift of [d], which is Kan where the
         clause glues. *)
      split; [apply ukel_stages; [exact Rc |] | exact (proj2 Kd)]; intros sigma.
      destruct (H sigma) as (x & R' & D & Hx & Ax).
      destruct (teq_univ_urel _ _ _ _ _ _ _ _ D Hx) as (U1 & _ & _ & _ & Kx).
      destruct Ax as [(L1 & L2) | (e & N & _)];
        [right; exists x; split; [exact (proj1 U1) | split; [exact (proj1 Kx) | split; assumption]]
        | left; exists e; exact (cneu_univ _ _ _ _ _ _ (proj1 Rc) N)]. }
  apply (unat_glue j c d Rc Rd Nd).
  - intros sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    destruct (teq_univ_urel _ _ _ _ _ _ _ _ D Hx) as (U1 & _).
    exists x; split; [exact (proj1 U1) | split; [exact U1 |]].
    destruct Ax as [Q | (e & N & Nx)]; [left; exact Q | right; exists e].
    split; [exact (cneu_univ _ _ _ _ _ _ (proj1 Rc) N) | exact (cneu_univ _ _ _ _ _ _ (proj1 (proj1 U1)) Nx)].
  - apply (cheads_glue _ Rc); intros sigma; destruct (H sigma) as (x & R' & D & Hx & Ax).
    destruct (teq_univ_urel _ _ _ _ _ _ _ _ D Hx) as (_ & _ & (_ & _ & _ & Hh) & _).
    exists x; split; [exact Hh |].
    destruct Ax as [Q | (e & N & _)]; [left; exact Q | right; exists e; exact (cneu_univ _ _ _ _ _ _ (proj1 Rc) N)].
Qed.

Lemma cdef_univ j R : j < l -> releq R (U j) -> cdef_at R.
Proof.
  intros Hj HR c c' Hc sigma; apply HR, (U_urel j Hj) in Hc; destruct Hc as ((_ & _ & Hu) & _); destruct (Hu (fun n => n) sigma) as [(e & (m & E) & _) | (A & d1 & _ & _ & _ & (m & r & E) & _)];
    exists m; rewrite E; discriminate.
Qed.

Lemma crb_univ j rho delta rho' delta' R : j < l -> releq R (U j) ->
  crb_at (TU j) rho delta (TU j) rho' delta' R.
Proof.
  intros Hj HR c c' Hc; apply HR, (U_urel j Hj) in Hc; destruct Hc as ((Rc & Rc' & _) & Hb & _).
  destruct (Hb (fun n => n) dvar) as (t & Ht & Ht').
  assert (F : forall rho1 delta1 d, creg d -> urb j (cren (fun n => n) (comp_shift dvar d)) t ->
                crb (TU j) rho1 delta1 d t).
  { intros rho1 delta1 d Rd B.
    assert (E : comp_eq (cren (fun n => n) (comp_shift dvar d)) d).
    { intros m s; eapply req_trans; [apply rd_ren_id |].
      apply rrel_req, (proj2 Rd), dcomp_id_r. }
    destruct (urb_eq _ _ _ _ (proj1 Rd) E B) as (m & Hm); exists m.
    destruct m; [discriminate | exact Hm]. }
  exists t; split; [exact (F _ _ _ Rc Ht) | exact (F _ _ _ Rc' Ht')].
Qed.

End Univ.

Lemma crbty_univ j rho delta rho' delta' : crbty_at (TU j) rho delta (TU j) rho' delta'.
Proof. exists (TU j); split; exists 1; reflexivity. Qed.

(** * Examples *)

(** A computation reading the neutral code [e] at every stage and fuel
    reads back as [e], with its lifts pushed in, at any universe. *)
Example urb_ne_const j e : urb j (fun _ _ => RNf e) (pushlift e).
Proof. apply urb_ccne; [intros m m' _ s; apply rle_refl | exists 0; reflexivity]. Qed.
