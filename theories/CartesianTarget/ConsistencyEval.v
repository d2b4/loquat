(** The invariant of C5's evaluator below a bound, for C5's consistency
    (part (c3b) of docs/plans/c5-cons.md): the step of evaluation from
    the statements of ConsistencyEvalStmt.v at a fuel [n] ([nb_at n])
    to its statement at [n + 1] ([nb_eval_step]), and, by induction on
    the fuel with the steps of the other functions, the statements at
    every fuel ([nb_all]). A term below [k] through its stage, under an
    environment below [k], has a value below [k]: each subterm is below
    [k] through the same stage, and through a stage from [k] to [k']
    composed with it below [k'] ([tm_nb_dcomp]); a path abstraction's
    body, a composition's type and tube, and a code line one higher
    under the binder of their direction ([tm_nb_dcomp_up]); a stuck
    composition's parts are below [k] by ConsistencyStuck.v, and a
    composition at a type former that unfolds into derived syntax
    (ComLaws.v, ComU.v, ComGlueLaws.v) is below [k] because those
    unfoldings commute with dimension substitution.

    Source: Written here, following C5's EvalStageExt.v, whose case of
    evaluation and whose induction on the fuel it takes.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import Evaluation TypingLaws ConsistencyBound
  ConsistencyReadings ConsistencyStuck ConsistencyEvalSyntax ConsistencyEvalStmt
  ConsistencyEvalSmall ConsistencyEvalElim ConsistencyEvalCom ConsistencyEvalReadback
  ConsistencyEvalReadbackTy.

(** * Bounds through a composed stage *)

(** A dimension or cofibration below [k] through a stage is below [k']
    through that stage followed by one from [k] to [k']. *)
Lemma dim_nb_dcomp k k' s delta r :
  dim_nb k (dsubst delta r) -> stage_nb k k' s -> dim_nb k' (dsubst (dcomp s delta) r).
Proof. intros h hs; rewrite dsubst_dcomp; exact (dim_nb_subst k k' _ s h hs). Qed.

Lemma cof_nb_dcomp k k' s delta a :
  cof_nb k (csubst delta a) -> stage_nb k k' s -> cof_nb k' (csubst (dcomp s delta) a).
Proof. intros h hs; unfold dcomp; rewrite <- csubst_comp; exact (cof_nb_subst k k' _ s h hs). Qed.

(** A type or term under the binder of a direction, one higher than [k]
    through a stage lifted past the binder, is one higher than [k']
    through the lift of that stage followed by one from [k] to [k']. *)
Lemma ty_nb_dcomp_up k k' s delta A :
  ty_nb (S k) (ty_dsubst (dup delta) A) -> stage_nb k k' s ->
  ty_nb (S k') (ty_dsubst (dup (dcomp s delta)) A).
Proof.
  intros h hs; rewrite <- (ty_dsubst_ext A _ _ (dcomp_dup_dup_seq s delta)).
  unfold dcomp at 1; rewrite <- ty_dsubst_comp;
    exact (ty_nb_subst (S k) (S k') _ _ h (stage_nb_dup k k' s hs)).
Qed.

Lemma tm_nb_dcomp_up k k' s delta t :
  tm_nb (S k) (tm_dsubst (dup delta) t) -> stage_nb k k' s ->
  tm_nb (S k') (tm_dsubst (dup (dcomp s delta)) t).
Proof.
  intros h hs; rewrite <- (tm_dsubst_ext t _ _ (dcomp_dup_dup_seq s delta)).
  unfold dcomp at 1; rewrite <- tm_dsubst_comp;
    exact (tm_nb_subst (S k) (S k') _ _ h (stage_nb_dup k k' s hs)).
Qed.

(** The parts of a composition below [k]: its type and tube one higher. *)
Lemma tm_nb_com_inv k A r r' a t b :
  tm_nb k (com A r r' a t b) ->
  ty_nb (S k) A /\ dim_nb k r /\ dim_nb k r' /\ cof_nb k a /\ tm_nb (S k) t /\ tm_nb k b.
Proof.
  rewrite ty_nb_dup, tm_nb_dup; unfold tm_nb, cof_nb, dim_nb, gnb; simpl; intros h.
  injection h; intros; repeat split; assumption.
Qed.

(** Split a bound on a constructor's application into bounds on its parts. *)
Ltac nb_inj h := unfold tm_nb, ty_nb, cof_nb, dim_nb, gnb in h; simpl in h; injection h;
  repeat match goal with |- _ = _ -> _ => intro end.

(** * The step of evaluation *)

Theorem nb_eval_step n : nb_at n -> nb_eval (S n).
Proof.
  intros H; nb_destruct H; intros t rho delta k hr ht k' s hs.
  pose proof (enb_venv k k' rho s hr hs) as hr'.
  assert (Hv : forall u, tm_nb k (tm_dsubst delta u) -> vnb k (eval n u rho delta))
    by (intros u hu; exact (Hev u rho delta k hr hu)).
  assert (Hvs : forall v, vnb k v -> vnb k' (vshift s v))
    by (intros v hv; exact (vnb_shift k k' v s hv hs)).
  destruct t as [j | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                | a | | t | C z s0 t | C t | | t | t | C l r t | a p | A C c p | l | l | l
                | a b | a a0 a1]; cbn [eval].
  - apply hr, hs.
  - reflexivity.
  - reflexivity.
  - nb_inj ht; apply Hif; [apply (ty_nb_dcomp k); [assumption | exact hs] | exact hr' | ..];
      apply Hvs, Hv; assumption.
  - nb_inj ht; split; [apply (tm_nb_dcomp k); [assumption | exact hs] | intros j; apply hr'].
  - nb_inj ht; apply Hap; [apply (Hv t); [assumption | exact hs] | apply Hvs, Hv; assumption].
  - nb_inj ht; split; apply (Hv _); [assumption | exact hs | assumption | exact hs].
  - nb_inj ht; apply Hfs, (Hv t); [assumption | exact hs].
  - nb_inj ht; apply Hsn; [apply (Hv t); [assumption | exact hs] |].
    apply Hvs; intros k'' s'' hs''; apply Hfs, (Hv t); assumption.
  - nb_inj ht; intros k'' rd hk hrd; apply vnb_at, Hev; [exact (enb_mono k' k'' _ hk hr') |].
    apply tm_nb_inst; [| exact hrd]; apply (tm_nb_dcomp_up k);
      [apply tm_nb_under_inv; assumption | exact (stage_nb_mono k k k' k'' s (le_n k) hk hs)].
  - nb_inj ht; apply Hpa; [apply (Hv t); [assumption | exact hs] |].
    apply (dim_nb_subst k); [assumption | exact hs].
  - pose proof (tm_nb_com_inv k _ _ _ _ _ _ ht) as (hA & hr0 & hr1 & ha & htt & hb).
    pose proof (dim_nb_dcomp k k' s delta r hr0 hs) as hd0.
    pose proof (dim_nb_dcomp k k' s delta r' hr1 hs) as hd1.
    pose proof (cof_nb_dcomp k k' s delta a ha hs) as hac.
    pose proof (Hev t _ _ (S k') (enb_venv k' (S k') _ dshift hr' (stage_nb_dshift k'))
                  (tm_nb_dcomp_up k k' s delta t htt hs)) as hT.
    pose proof (Hv b hb k' s hs) as hw.
    assert (hd : stage_nb (S k') k' (dscons (dsubst (dcomp s delta) r') dvar))
      by (apply stage_nb_dscons; [exact hd1 | apply stage_nb_dvar, le_n]).
    destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1]; cbv beta iota.
    + destruct (Unify.dim_eqb _ _); [exact hw |]; destruct (decide _ _); [apply hT, hd |].
      apply rnb_stuck; assumption.
    + apply (Hv _); [| exact hs]; nb_inj ht;
        unfold tm_nb, gnb; rewrite !tm_dsubst_com_pi; congruence.
    + apply (Hv _); [| exact hs]; nb_inj ht;
        unfold tm_nb, gnb; rewrite !tm_dsubst_com_sigma; congruence.
    + apply (Hv _); [| exact hs]; nb_inj ht;
        unfold tm_nb, gnb; rewrite !tm_dsubst_com_path; congruence.
    + nb_inj ht; destruct (decide _ _); apply (Hv _); try exact hs; unfold tm_nb, gnb;
        [simpl | rewrite !tm_dsubst_com_glue]; congruence.
    + destruct (Unify.dim_eqb _ _); [exact hw |]; destruct (decide _ _); [apply hT, hd |].
      split; [exact hd0 | split; [exact hd1 | split; [exact hac |]]].
      split; [exact hT | exact (Hvs _ (Hv b hb))].
    + apply (Hv _); [| exact hs]; nb_inj ht;
        unfold tm_nb, gnb; rewrite !tm_dsubst_com_u; congruence.
    + destruct (Unify.dim_eqb _ _); [exact hw |]; destruct (decide _ _); [apply hT, hd |].
      assert (hc : tm_nb (S k') (tm_dsubst (dup (dcomp s delta)) c)).
      { apply (tm_nb_dcomp_up k); [| exact hs]; nb_inj ht; apply tm_nb_under_inv; assumption. }
      apply Hce; try assumption; [| apply Hvs, Hv; exact hb].
      apply vnb_at, Hev; [| exact hc].
      exact (enb_venv k' (S k') _ dshift hr' (stage_nb_dshift k')).
    + destruct (Unify.dim_eqb _ _); [exact hw |]; destruct (decide _ _); [apply hT, hd |].
      apply rnb_stuck_nat; assumption.
    + destruct (Unify.dim_eqb _ _); [exact hw |]; destruct (decide _ _); [apply hT, hd |].
      apply rnb_stuck_empty; assumption.
    + reflexivity.
    + destruct (Unify.dim_eqb _ _); [exact hw |]; destruct (decide _ _); [apply hT, hd |].
      apply Hcs; try assumption;
        [exact (ty_nb_dcomp_up k k' s delta (TSum A B) hA hs) | apply Hvs, Hv; exact hb].
    + destruct (Unify.dim_eqb _ _); [exact hw |]; destruct (decide _ _); [apply hT, hd |].
      apply Hci; try assumption;
        [exact (ty_nb_dcomp_up k k' s delta (TId A a0 a1) hA hs) | apply Hvs, Hv; exact hb].
  - reflexivity.
  - nb_inj ht; destruct (decide _ _); apply (Hv _); [assumption | exact hs | assumption | exact hs].
  - nb_inj ht; destruct (decide _ _); simpl;
      apply (Hv _); [assumption | exact hs | assumption | exact hs].
  - nb_inj ht; refine (Hua a rho delta _ _ k _ hr _ _ k' s hs);
      [assumption | apply Hv; assumption ..].
  - reflexivity.
  - nb_inj ht; apply rnb_loop, (dim_nb_subst k); [assumption | exact hs].
  - nb_inj ht; apply Hs1; [apply (ty_nb_dcomp k); [assumption | exact hs] | exact hr' | ..];
      apply Hvs, Hv; [assumption | | assumption].
    unfold tm_nb, gnb; simpl; congruence.
  - refine (vnb_code k _ rho delta _ hr k' s hs); reflexivity.
  - refine (vnb_code k _ rho delta _ hr k' s hs); reflexivity.
  - refine (vnb_code k _ rho delta _ hr k' s hs); reflexivity.
  - refine (vnb_code k _ rho delta _ hr k' s hs); nb_inj ht; unfold ty_nb, gnb; simpl; congruence.
  - refine (vnb_code k _ rho delta _ hr k' s hs); nb_inj ht; unfold ty_nb, gnb; simpl; congruence.
  - refine (vnb_code k _ rho delta _ hr k' s hs); nb_inj ht; unfold ty_nb, gnb; simpl; congruence.
  - nb_inj ht; destruct (decide _ _); [apply (Hv t); [assumption | exact hs] |].
    refine (vnb_code k _ rho delta _ hr k' s hs); unfold ty_nb, gnb; simpl; congruence.
  - nb_inj ht; apply rnb_lift, (Hv a); [assumption | exact hs].
  - reflexivity.
  - nb_inj ht; apply rnb_succ, (Hv t); [assumption | exact hs].
  - nb_inj ht; apply Hnr; [apply (ty_nb_dcomp k); [assumption | exact hs]
                          | apply (tm_nb_dcomp k); [assumption | exact hs] | exact hr' | ..];
      apply Hvs, Hv; assumption.
  - nb_inj ht; apply Hem; [apply (ty_nb_dcomp k); [assumption | exact hs] | exact hr' |];
      apply Hvs, Hv; assumption.
  - reflexivity.
  - nb_inj ht; apply (Hv t); [assumption | exact hs].
  - nb_inj ht; apply (Hv t); [assumption | exact hs].
  - nb_inj ht; apply Hsr; [apply (ty_nb_dcomp k); [assumption | exact hs]
                          | apply (tm_nb_dcomp k); [assumption | exact hs]
                          | apply (tm_nb_dcomp k); [assumption | exact hs] | exact hr' |];
      apply Hvs, Hv; assumption.
  - nb_inj ht; split; [apply (cof_nb_dcomp k); [assumption | exact hs] |].
    apply (Hv p); [assumption | exact hs].
  - nb_inj ht; apply Hid; [apply (ty_nb_dcomp k); [assumption | exact hs]
                          | apply (ty_nb_dcomp k); [assumption | exact hs]
                          | apply (tm_nb_dcomp k); [assumption | exact hs] | exact hr' |];
      apply Hvs, Hv; assumption.
  - refine (vnb_code k _ rho delta _ hr k' s hs); reflexivity.
  - refine (vnb_code k _ rho delta _ hr k' s hs); reflexivity.
  - refine (vnb_code k _ rho delta _ hr k' s hs); reflexivity.
  - refine (vnb_code k _ rho delta _ hr k' s hs); nb_inj ht; unfold ty_nb, gnb; simpl; congruence.
  - refine (vnb_code k _ rho delta _ hr k' s hs); nb_inj ht; unfold ty_nb, gnb; simpl; congruence.
Qed.

(** * Every fuel *)

Theorem nb_all n : nb_at n.
Proof.
  induction n as [| n IH]; [exact nb_at_0 |].
  repeat split;
    [exact (nb_eval_step n IH) | exact (nb_com_el_step n IH) | exact (nb_com_sum_step n IH)
    | exact (nb_com_id_step n IH) | exact (nb_natrec_step n IH) | exact (nb_emptyrec_step n IH)
    | exact (nb_sumrec_step n IH) | exact (nb_idJ_step n IH) | exact (nb_unglue_at_step n IH)
    | exact (nb_app_step n IH) | exact (nb_papp_step n IH) | exact (nb_if_step n IH)
    | exact (nb_s1ind_step n IH) | exact (nb_reflect_step n IH) | exact (nb_fst_step n IH)
    | exact (nb_snd_step n IH) | exact (nb_unglue_step n IH) | exact (nb_readback_step n IH)
    | exact (nb_readback_ty_step n IH) | exact (nb_readback_code_step n IH)].
Qed.
