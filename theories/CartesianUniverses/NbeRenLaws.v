(** Toward the law of C4's completeness model under renamings
    (NbePerRen.v): renaming of computations commutes with evaluation,
    the projections, path application and ungluing, up to pointwise
    equality; renaming keeps the codes a computation reads and renames
    its neutral codes and normal forms; and the relations at [bool], the
    circle and the universes hold of the renamings of related
    computations. Part (n3d5c3) of C4's Norm (docs/plans/c4-norm.md).
    Part (n3d8e2) adds [unat] under renamings ([unat_ren]), and part
    (n3d8g7c5b2b2a) the Kan clause of NbeKanClause.v ([ukan_ren]), and
    part (n3d8h1b) the clause at the decodings ([ukel_ren]).

    Source: Written here, following C3's NbePerRen.v and NbeS1Order.v
    (CartesianCircle), whose laws of computations under renaming and
    [cs1_ren] are restated here, with pointwise equality in place of
    similarity. Departures: the codes, which C3 does not have; and the
    relation at a universe asks its decodings related under every
    renaming of their environments (the decision of 2026-10-31 on the
    law under renamings), so it holds of renamings by composing them.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeShiftCodes, CartesianUniverses.EvalRen,
    CartesianUniverses.RenLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianUniverses Require Import EvalRen RenLaws.
From Loquat.CartesianUniverses Require Export NbeShiftCodes.

(** * Computations under a renaming *)

Lemma comp_eq_ren_comp xi zeta c :
  comp_eq (cren xi (cren zeta c)) (cren (fun n => xi (zeta n)) c).
Proof. intros m s; apply rd_ren_comp. Qed.

Lemma ceenv_ren_comp xi zeta rho :
  ceenv (cenv_ren xi (cenv_ren zeta rho)) (cenv_ren (fun n => xi (zeta n)) rho).
Proof. intros k; apply comp_eq_ren_comp. Qed.

Lemma comp_eq_ren_eval xi t rho delta :
  comp_eq (cren xi (ceval t rho delta)) (ceval t (cenv_ren xi rho) delta).
Proof. intros m s; apply eval_vren. Qed.

Lemma comp_eq_ren_fst xi c : comp_eq (cren xi (cfst c)) (cfst (cren xi c)).
Proof. intros m s; apply fst_ren. Qed.

Lemma comp_eq_ren_snd xi c : comp_eq (cren xi (csnd c)) (csnd (cren xi c)).
Proof.
  intros m s; eapply req_trans; [apply snd_ren | apply req_snd; [apply req_refl |]].
  intros s'; apply fst_ren.
Qed.

Lemma comp_eq_ren_papp xi c r : comp_eq (cren xi (cpapp c r)) (cpapp (cren xi c) r).
Proof.
  intros m s; destruct (eval_rd_ren m) as (_ & _ & _ & _ & H & _); apply H, req_refl.
Qed.

Lemma comp_eq_ren_unglue xi a f rho delta c :
  comp_eq (cren xi (cunglue a rho delta (ceval f rho delta) c))
    (cunglue a (cenv_ren xi rho) delta (ceval f (cenv_ren xi rho) delta) (cren xi c)).
Proof.
  eapply comp_eq_trans.
  2: apply comp_eq_unglue; [apply seq_refl | apply comp_eq_ren_eval | apply comp_eq_refl].
  intros m s; destruct (eval_rd_ren m) as (_ & _ & H & _).
  apply H; [intros k s'; apply req_refl | apply seq_refl | |]; intros s'; apply req_refl.
Qed.

(** * Readings under a renaming *)

(** Renaming keeps the codes a computation reads, and renames their
    environments. *)
Lemma ccode_ren xi c sigma A delta : ccode (cren xi c) sigma A delta <-> ccode c sigma A delta.
Proof.
  split; intros (m & r & H); exists m; unfold cren, vren in *.
  - destruct (c m sigma); try discriminate H; injection H as -> _ ->; eexists; reflexivity.
  - rewrite H; eexists; reflexivity.
Qed.

Lemma ceenv_code_ren xi c sigma :
  ceenv (ccode_env (cren xi c) sigma) (cenv_ren xi (ccode_env c sigma)).
Proof. intros k m s; cbv [ccode_env cenv_ren cren vren]; destruct (c m sigma); apply req_refl. Qed.

Lemma ccne_ren xi c sigma e : ccne c sigma e -> ccne (cren xi c) sigma (tm_ren xi e).
Proof. intros (m & H); exists m; unfold cren, vren; rewrite H; reflexivity. Qed.

Lemma ccne_ren_inv xi c sigma e : ccne (cren xi c) sigma e ->
  exists e0, ccne c sigma e0 /\ e = tm_ren xi e0.
Proof.
  intros (m & H); unfold cren, vren in H.
  destruct (c m sigma) eqn:E; try discriminate H.
  injection H as <-; exists t; split; [exists m; exact E | reflexivity].
Qed.

Lemma cnf_ren xi c sigma t : cnf c sigma t -> cnf (cren xi c) sigma (tm_ren xi t).
Proof.
  intros (m & H); exists m; intros m' Hm; unfold cren, vren; rewrite rnfo_ren, (H m' Hm); reflexivity.
Qed.

(** A closure at its head stays at its head under a renaming of its
    environment. *)
Lemma lhead_ren xi A rho delta : lhead A rho delta -> lhead A (cenv_ren xi rho) delta.
Proof.
  destruct A; cbn [lhead]; try tauto.
  intros Hl A1 d1 Hc.
  destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_eval xi t rho delta)) Hc) as (d2 & Hc2 & _).
  exact (Hl _ _ (proj1 (ccode_ren _ _ _ _ _) Hc2)).
Qed.

(** * The relation at [bool] *)

(** Renaming fixes [true] and [false], so it keeps stability. *)
Lemma cstable_ren xi c : cstable c -> cstable (cren xi c).
Proof.
  intros S sigma s t Ht (m & Hm).
  assert (Et : tm_ren xi t = t) by (destruct Ht as [-> | ->]; reflexivity).
  assert (H0 : cnf c sigma t).
  { exists m; intros m' Hl; specialize (Hm m' Hl); unfold cren, vren in Hm; rewrite rnfo_ren in Hm.
    destruct (rnfo (c m' sigma)) as [t0 |]; [| discriminate]; f_equal.
    injection Hm; destruct Ht as [-> | ->]; destruct t0; try discriminate; reflexivity. }
  rewrite <- Et; exact (cnf_ren xi _ _ _ (S sigma s t Ht H0)).
Qed.

Lemma bool_rel_ren xi c c' : bool_rel c c' -> bool_rel (cren xi c) (cren xi c').
Proof.
  intros (Cc & Cc' & (Nc & Sc) & (Nc' & Sc') & H).
  assert (N : forall d, (forall m sigma, rnfs (d m sigma)) -> forall m sigma, rnfs (cren xi d m sigma))
    by (intros d Nd m sigma; unfold cren, vren; destruct (Nd m sigma) as [-> | (t & ->)];
        [left | right; eexists]; reflexivity).
  split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]].
  split; [split; [apply N, Nc | apply cstable_ren, Sc] |].
  split; [split; [apply N, Nc' | apply cstable_ren, Sc'] |].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists (tm_ren xi t); split; apply cnf_ren; assumption.
Qed.

(** * The relation at the circle *)

Lemma crnf_ren xi c t : crnf c t -> crnf (cren xi c) (tm_ren xi t).
Proof. intros (m0 & E); exists m0; intros m L; cbv [cren vren]; rewrite (E m L); reflexivity. Qed.

Lemma chcom_ren xi c r r' a : chcom c r r' a -> chcom (cren xi c) r r' a.
Proof.
  intros (m0 & E); exists m0; intros m L; destruct (E m L) as (t & u & E').
  cbv [cren vren]; rewrite E'; simpl; eauto.
Qed.

Lemma comp_eq_tube_base_ren xi c sigma :
  comp_eq (cren xi (comp_shift sigma (chtube c))) (comp_shift sigma (chtube (cren xi c))) /\
  comp_eq (cren xi (comp_shift sigma (chbase c))) (comp_shift sigma (chbase (cren xi c))).
Proof.
  split; intros m s; cbv [cren vren comp_shift vshift chtube chbase]; destruct (c m dvar);
    apply req_refl.
Qed.

Lemma cs1stab_ren xi c t : cs1stab c t -> cs1stab (cren xi c) (tm_ren xi t).
Proof.
  intros S Ht s.
  assert (Ht0 : s1canon t) by (destruct Ht as [E | (r & E)]; destruct t; try discriminate;
    [left; reflexivity | right; eexists; reflexivity]).
  pose proof (crnf_ren xi _ _ (S Ht0 s)) as E.
  destruct Ht0 as [-> | (r & ->)]; [exact E |].
  cbn [s1act tm_ren] in E |- *; destruct (dsubst s r); exact E.
Qed.

Lemma s1stuck_ren xi c r r' a : s1stuck c r r' a -> s1stuck (cren xi c) r r' a.
Proof.
  intros U s E N; destruct (U s E N) as (a1 & C & Ha); exists a1; split; [| exact Ha].
  exact (chcom_ren xi _ _ _ _ C).
Qed.

(** The pairs that the coherence of a renaming relates are pointwise
    equal to the renamings of those of the computation. *)
Lemma s1coh_ren xi c r r' a e e' : s1coh (cren xi c) r r' a e e' ->
  exists f f', s1coh c r r' a f f' /\ comp_eq (cren xi f) e /\ comp_eq (cren xi f') e'.
Proof.
  intros K; destruct K as [s E | s E Ha | s s' x E Ha Ha' | s s' E Ha].
  - eexists _, _; split; [apply (s1coh_diag _ _ _ _ s E) |].
    split; [apply comp_eq_refl | apply (comp_eq_tube_base_ren xi c s)].
  - eexists _, _; split; [apply (s1coh_tube _ _ _ _ s E Ha) |].
    split; [apply comp_eq_refl | apply (comp_eq_tube_base_ren xi c _)].
  - eexists _, _; split; [apply (s1coh_htube _ _ _ _ s s' x E Ha Ha') |].
    split; [apply (comp_eq_tube_base_ren xi (comp_shift s c) _) | apply (comp_eq_tube_base_ren xi c _)].
  - eexists _, _; split; [apply (s1coh_hbase _ _ _ _ s s' E Ha) |].
    split; [apply (comp_eq_tube_base_ren xi (comp_shift s c) _) | apply (comp_eq_tube_base_ren xi c _)].
Qed.

Lemma s1per_ren xi c c' : s1per c c' -> s1per (cren xi c) (cren xi c').
Proof.
  induction 1 as [c c' t Hc Hc' S S' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Uc _ IHk' Uc'].
  - apply (s1per_nf _ _ (tm_ren xi t)); first [apply crnf_ren | apply cs1stab_ren]; assumption.
  - apply (s1per_hcom _ _ r r' a a'); [apply chcom_ren, Hc | apply chcom_ren, Hc' | exact Ha | | | |
      | | apply s1stuck_ren, Uc | | apply s1stuck_ren, Uc'];
      [intros; eapply (s1per_ext _ _ (IHt _ _ H)) | intros; eapply (s1per_ext _ _ (IHb _))
      | intros; eapply (s1per_ext _ _ (IHl _ H)) | intros; eapply (s1per_ext _ _ (IHr _ H)) | |];
      try apply comp_eq_tube_base_ren;
      intros e e' K; destruct (s1coh_ren _ _ _ _ _ _ _ K) as (f & f' & K1 & F & F');
      [exact (s1per_ext _ _ (IHk _ _ K1) _ _ F F') | exact (s1per_ext _ _ (IHk' _ _ K1) _ _ F F')].
Qed.

Lemma s1_rel_ren xi c c' : s1_rel c c' -> s1_rel (cren xi c) (cren xi c').
Proof.
  intros (Cc & Cc' & H); split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]].
  intros sigma; exact (s1per_ren xi _ _ (H sigma)).
Qed.

(** * The relations at the universes *)

(** The codes of a renamed computation are those it reads, with their
    environments renamed, which persist and are natural at the composite
    renaming. *)
Lemma unat_ren l xi c : creg c -> unat (teq l) c -> unat (teq l) (cren xi c).
Proof.
  intros C (P & N & Q); split; [| split].
  - intros sigma A1 d1 K s; destruct (P _ _ _ (proj1 (ccode_ren _ _ _ _ _) K) s) as [(A2 & d2 & K2) | (e & He)];
      [left; exists A2, d2; apply ccode_ren, K2 | right; exists (tm_ren xi e); apply ccne_ren, He].
  - intros xi' sigma s A1 d1 A2 d2 K1 K2.
    destruct (N (fun n => xi' (xi n)) _ _ _ _ _ _ (proj1 (ccode_ren _ _ _ _ _) K1)
                (proj1 (ccode_ren _ _ _ _ _) K2)) as (R & D); exists R.
    apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D ltac:(reg) ltac:(reg))); [reg | reg | | apply seq_refl
      | | apply seq_refl]; (eapply ceenv_trans; [apply ceenv_sym, ceenv_ren_comp |]); apply ceenv_ren.
    + apply ceenv_sym, ceenv_code_ren.
    + apply (ceenv_shift s _ _ (ceenv_sym _ _ (ceenv_code_ren xi c sigma))).
  - intros xi' sigma s A1 d1 e K1 Ke.
    destruct (ccne_ren_inv _ _ _ _ Ke) as (e0 & Ke0 & _).
    destruct (Q (fun n => xi' (xi n)) _ _ _ _ _ (proj1 (ccode_ren _ _ _ _ _) K1) Ke0) as (R & D); exists R.
    apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (fun _ => creg_ren _ _ (creg_shift _ _ C)) ltac:(reg)));
      [exact (fun _ => creg_ren _ _ (creg_shift _ _ (creg_ren _ _ C))) | reg | | apply seq_refl | | apply seq_refl].
    + intros k; apply comp_eq_sym, (comp_eq_ren_comp xi' xi (comp_shift (dcomp s sigma) c)).
    + eapply ceenv_trans; [apply ceenv_sym, ceenv_ren_comp |]; apply ceenv_ren.
      apply (ceenv_shift s _ _ (ceenv_sym _ _ (ceenv_code_ren xi c sigma))).
Qed.

(** The Kan clause of a computation holds at its renaming, whose
    renamings at every later stage are its own by the composite
    renaming. *)
Lemma ukan_ren E xi0 c : ukan E c -> ukan E (cren xi0 c).
Proof.
  intros K xi s t rho delta G H; apply (K (fun n => xi (xi0 n)) s t rho delta G).
  exact (csame_trans _ _ _ H (csame_eq _ _ (comp_eq_ren_comp xi xi0 (comp_shift s c)))).
Qed.

Lemma ukel_ren E xi0 c : creg c -> ukel E c -> ukel E (cren xi0 c).
Proof.
  intros C K xi s; apply (ucl_ext _ _ _ (creg_ren _ _ (creg_shift _ _ C))
    (creg_ren _ _ (creg_shift _ _ (creg_ren _ _ C)))
    (comp_eq_sym _ _ (comp_eq_ren_comp xi xi0 (comp_shift s c))) (K (fun n => xi (xi0 n)) s)).
Qed.

(** The relation at a universe holds of the renamings of related
    computations: the decodings of the renamed codes are related at the
    composite renaming. *)
Lemma univ_rel_ren l xi c c' : univ_rel (teq l) c c' -> univ_rel (teq l) (cren xi c) (cren xi c').
Proof.
  intros (Cc & Cc' & H).
  split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]]; intros xi' sigma.
  destruct (H (fun n => xi' (xi n)) sigma) as [(e & He & He') | (A & d & A' & d' & R & Hc & Hc' & D)].
  - left; exists (tm_ren xi e); split; apply ccne_ren; assumption.
  - right; exists A, d, A', d', R.
    split; [apply ccode_ren, Hc | split; [apply ccode_ren, Hc' |]].
    assert (E : forall c0, creg c0 -> ceenv (cenv_ren (fun n => xi' (xi n)) (ccode_env c0 sigma))
                                        (cenv_ren xi' (ccode_env (cren xi c0) sigma)))
      by (intros c0 C0; eapply ceenv_trans; [apply ceenv_sym, ceenv_ren_comp |];
          apply ceenv_ren, ceenv_sym, ceenv_code_ren).
    apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D ltac:(reg) ltac:(reg))); [reg | reg | | apply seq_refl
      | | apply seq_refl]; apply E; assumption.
Qed.

(** The relations at the universes hold of the renamings of related
    computations, at every level: the decodings of the renamed codes
    are related, and the codes read back alike, at the composite
    renaming. *)
Lemma uels_ren l j xi c c' : uels l j c c' -> uels l j (cren xi c) (cren xi c').
Proof.
  intros H; destruct (Nat.lt_ge_cases j l) as [Hj | Hj]; [| destruct (uels_ge _ _ _ _ Hj H)].
  apply (uels_lt _ _ Hj); apply (uels_lt _ _ Hj) in H; destruct H as ((Cc & Cc' & H) & B & Nc & Nc' & K); split.
  2:{ split; [| split; [apply unat_ren; assumption | split; [apply unat_ren; assumption |]]].
      2:{ intros S; split; apply ukan_ren; [exact (proj1 (K S)) | exact (proj2 (K S))]. }
      intros xi' sigma; destruct (B (fun n => xi' (xi n)) sigma) as (t & Ht & Ht'); exists t; split;
        [refine (urb_eq _ _ _ _ (cmono_at xi' sigma _ (creg_ren xi _ Cc))
                   (comp_eq_sym _ _ (comp_eq_ren_comp xi' xi (comp_shift sigma c))) Ht)
        | refine (urb_eq _ _ _ _ (cmono_at xi' sigma _ (creg_ren xi _ Cc'))
                   (comp_eq_sym _ _ (comp_eq_ren_comp xi' xi (comp_shift sigma c'))) Ht')]. }
  exact (univ_rel_ren j xi c c' (conj Cc (conj Cc' H))).
Qed.

(** * Examples *)

(** The relation at [bool] holds of related computations renamed by two
    renamings in turn. *)
Example bool_rel_ren_twice xi zeta c c' :
  bool_rel c c' -> bool_rel (cren xi (cren zeta c)) (cren xi (cren zeta c')).
Proof. intros H; apply bool_rel_ren, bool_rel_ren, H. Qed.
