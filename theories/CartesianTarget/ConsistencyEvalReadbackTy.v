(** Steps of the invariant of C5's evaluator below a bound, for C5's
    consistency (part (c3b) of docs/plans/c5-cons.md): from the
    statements of ConsistencyEvalStmt.v at a fuel [n] ([nb_at n]), those
    of the readback of types and of codes at [n + 1]
    ([nb_readback_ty_step], [nb_readback_code_step]). A type or code
    below [k] through its stage reads back to one below [k]: its parts
    under the reflected variable at a binder, one higher under the
    fresh name at a path type, with its endpoints by readback, and at a
    Glue type its part and its equivalence at each face's unifier as
    systems ([rbsys_ty_nb], ConsistencyEvalReadback.v's [rbsys_nb]).

    Source: Written here, following C5's EvalStageExt.v, whose cases of
    these functions it takes.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import ComGlueLaws Evaluation ConsistencyBound
  ConsistencyClauses ConsistencyReadings ConsistencyEvalSyntax ConsistencyEvalStmt
  ConsistencyEvalSmall ConsistencyEvalElim ConsistencyEvalCom ConsistencyEvalReadback.

(** * Glue types *)

(** A system of types read back at each face of a list below [k], each
    branch below [k], is below [k]. *)
Lemma rbsys_ty_nb k es rb S' :
  (forall e, In e es -> clause_nb k e) ->
  (forall e T, In e es -> rb e = Some T -> ty_nb k T) ->
  rbsys_ty rb es = Some S' -> ty_nb k S'.
Proof.
  revert S'; induction es as [| e es IH]; intros S' he hf E; simpl in E.
  { injection E as <-; reflexivity. }
  destruct (rb e) as [T |] eqn:ET; [| discriminate].
  destruct (rbsys_ty rb es) as [S1 |] eqn:Es; [| discriminate]; injection E as <-.
  pose proof (cof_nb_conj k e (he e (or_introl eq_refl))) as hc.
  pose proof (hf e T (or_introl eq_refl) ET) as hT.
  assert (hS : ty_nb k S1).
  { apply (IH S1); [intros e' h; apply he; right; exact h | intros e' T' h; apply hf; right; exact h
                   | reflexivity]. }
  unfold ty_nb, cof_nb, gnb in *; simpl; rewrite hc, hT, hS; reflexivity.
Qed.

(** The type of equivalences between types below [k] is. *)
Lemma ty_nb_equiv k T B : ty_nb k T -> ty_nb k B -> ty_nb k (equiv T B).
Proof. unfold ty_nb, gnb; intros hT hB; rewrite ty_dsubst_equiv, hT, hB; reflexivity. Qed.

(** The equivalence of a Glue type read back at each face's unifier is
    below [k]. *)
Lemma glue_equiv_nb n k a T f B rho delta s :
  nb_at n -> ty_nb k (ty_dsubst delta T) -> ty_nb k (ty_dsubst delta B) ->
  tm_nb k (tm_dsubst delta f) -> cof_nb k (csubst delta a) -> enb k rho ->
  rbsys (fun e => readback n (equiv T B) (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)
                    (eval n f (venv (face_mgu e) rho) (dcomp (face_mgu e) delta)))
    (faces (csubst delta a)) = Some s -> tm_nb k s.
Proof.
  intros H hT hB hf ha hr Es; nb_destruct H.
  refine (rbsys_nb k _ _ s (faces_nb k _ ha) _ Es).
  intros e t hin Et; pose proof (face_mgu_nb k e (faces_nb k _ ha e hin)) as hm.
  assert (hE : ty_nb k (ty_dsubst delta (equiv T B))) by (rewrite ty_dsubst_equiv; apply ty_nb_equiv; assumption).
  exact (Hrb _ _ _ _ k t (ty_nb_dcomp k k _ delta _ hE hm) (enb_venv k k rho _ hr hm)
    (Hev f _ _ k (enb_venv k k rho _ hr hm) (tm_nb_dcomp k k _ delta f hf hm)) Et).
Qed.

(** The variable of a binder, reflected at its type below [k], is
    below [k]. *)
Lemma vnb_reflect_var n k A rho delta :
  nb_reflect n -> ty_nb k (ty_dsubst delta A) -> enb k rho ->
  vnb k (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (tm_dsubst sigma (var 0))).
Proof.
  intros Hre hA hr k' s hs; apply Hre; [exact (ty_nb_dcomp k k' s delta A hA hs)
                                       | exact (enb_venv k k' _ s (enb_renv k S rho hr) hs) | reflexivity].
Qed.

(** * The steps *)

Theorem nb_readback_ty_step n : nb_at n -> nb_readback_ty (S n).
Proof.
  intros H; pose proof H as H'; nb_destruct H; intros A rho delta k A' hA hr e; simpl in e.
  destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1];
    try (injection e as <-; reflexivity).
  - nb_parts hA.
    destruct (readback_ty n A _ _) as [A1 |] eqn:E1; [| discriminate].
    destruct (readback_ty n B _ _) as [B1 |] eqn:E2; [| discriminate]; injection e as <-.
    pose proof (Hrt A rho delta k A1 ltac:(assumption) hr E1) as h1.
    pose proof (Hrt B _ delta k B1 ltac:(assumption)
      (enb_econs k _ _ (vnb_reflect_var n k A rho delta Hre ltac:(assumption) hr) (enb_renv k S rho hr)) E2) as h2.
    unfold ty_nb, gnb in *; simpl; rewrite h1, h2; reflexivity.
  - nb_parts hA.
    destruct (readback_ty n A _ _) as [A1 |] eqn:E1; [| discriminate].
    destruct (readback_ty n B _ _) as [B1 |] eqn:E2; [| discriminate]; injection e as <-.
    pose proof (Hrt A rho delta k A1 ltac:(assumption) hr E1) as h1.
    pose proof (Hrt B _ delta k B1 ltac:(assumption)
      (enb_econs k _ _ (vnb_reflect_var n k A rho delta Hre ltac:(assumption) hr) (enb_renv k S rho hr)) E2) as h2.
    unfold ty_nb, gnb in *; simpl; rewrite h1, h2; reflexivity.
  - unfold ty_nb, gnb in hA; simpl in hA; injection hA as h1 h2 h3.
    destruct (readback_ty n A _ _) as [A1 |] eqn:E1; [| discriminate].
    destruct (readback n A rho (dscons d0 delta) _) as [t0 |] eqn:E2; [| discriminate].
    destruct (readback n A rho (dscons d1 delta) _) as [t1 |] eqn:E3; [| discriminate]; injection e as <-.
    pose proof (ty_nb_under_inv k _ h1) as hA1.
    apply ty_nb_path_ty.
    + exact (Hrt A _ _ (S k) A1 hA1 (enb_venv k (S k) rho dshift hr (stage_nb_dshift k)) E1).
    + exact (Hrb A rho _ _ k t0 (ty_nb_inst k A delta d0 hA1 eq_refl) hr (Hev a0 rho delta k hr h2) E2).
    + exact (Hrb A rho _ _ k t1 (ty_nb_inst k A delta d1 hA1 eq_refl) hr (Hev a1 rho delta k hr h3) E3).
  - nb_parts hA.
    destruct (decide _ _); [exact (Hrt T rho delta k A' ltac:(assumption) hr e) |].
    assert (ha : cof_nb k (csubst delta a)) by assumption.
    destruct (rbsys_ty _ _) as [T1 |] eqn:E1; [| discriminate].
    destruct (rbsys _ _) as [f1 |] eqn:E2; [| discriminate].
    destruct (readback_ty n B _ _) as [B1 |] eqn:E3; [| discriminate]; injection e as <-.
    assert (h1 : ty_nb k T1).
    { refine (rbsys_ty_nb k _ _ T1 (faces_nb k _ ha) _ E1).
      intros e' T' hin ET; pose proof (face_mgu_nb k e' (faces_nb k _ ha e' hin)) as hm.
      exact (Hrt T _ _ k T' (ty_nb_dcomp k k _ delta T ltac:(assumption) hm) (enb_venv k k rho _ hr hm) ET). }
    pose proof (glue_equiv_nb n k a T f B rho delta f1 H' ltac:(assumption) ltac:(assumption)
      ltac:(assumption) ha hr E2) as h2.
    pose proof (Hrt B rho delta k B1 ltac:(assumption) hr E3) as h3.
    pose proof (cof_nb_ccanon k _ ha) as hc.
    unfold ty_nb, tm_nb, cof_nb, gnb in *; simpl; rewrite hc, h1, h2, h3; reflexivity.
  - nb_parts hA.
    pose proof (vnb_at k _ (Hev c rho delta k hr ltac:(assumption))) as hc.
    destruct (eval n c rho delta dvar) as [u | | | | | | | A1 rho1 delta1 | | | |]; try discriminate;
      try (injection e as <-; reflexivity).
    + injection e as <-; pose proof (tm_nb_unlift u k hc) as hu.
      unfold ty_nb, tm_nb, gnb in *; simpl; rewrite hu; reflexivity.
    + exact (Hrt A1 rho1 delta1 k A' (proj1 hc) (proj2 hc) e).
  - nb_parts hA.
    destruct (readback_ty n A _ _) as [A1 |] eqn:E1; [| discriminate].
    destruct (readback_ty n B _ _) as [B1 |] eqn:E2; [| discriminate]; injection e as <-.
    pose proof (Hrt A rho delta k A1 ltac:(assumption) hr E1) as h1.
    pose proof (Hrt B rho delta k B1 ltac:(assumption) hr E2) as h2.
    unfold ty_nb, gnb in *; simpl; rewrite h1, h2; reflexivity.
  - nb_parts hA.
    destruct (readback_ty n A _ _) as [A1 |] eqn:E1; [| discriminate].
    destruct (readback n A rho delta (eval n a0 rho delta)) as [t0 |] eqn:E2; [| discriminate].
    destruct (readback n A rho delta (eval n a1 rho delta)) as [t1 |] eqn:E3; [| discriminate].
    injection e as <-.
    pose proof (Hrt A rho delta k A1 ltac:(assumption) hr E1) as h1.
    pose proof (Hrb A rho delta _ k t0 ltac:(assumption) hr (Hev a0 rho delta k hr ltac:(assumption)) E2) as h2.
    pose proof (Hrb A rho delta _ k t1 ltac:(assumption) hr (Hev a1 rho delta k hr ltac:(assumption)) E3) as h3.
    unfold ty_nb, tm_nb, gnb in *; simpl; rewrite h1, h2, h3; reflexivity.
Qed.

Theorem nb_readback_code_step n : nb_at n -> nb_readback_code (S n).
Proof.
  intros H; pose proof H as H'; nb_destruct H; intros l A rho delta k t hA hr Ee; simpl in Ee.
  destruct A as [| A B | A B | A a0 a1 | a T f B | | j | c | | | | A B | A a0 a1];
    try (injection Ee as <-; reflexivity).
  - nb_parts hA.
    destruct (readback_code n l A _ _) as [a |] eqn:E1; [| discriminate].
    destruct (readback_code n l B _ _) as [b |] eqn:E2; [| discriminate]; injection Ee as <-.
    pose proof (Hrc l A rho delta k a ltac:(assumption) hr E1) as h1.
    pose proof (Hrc l B _ delta k b ltac:(assumption)
      (enb_econs k _ _ (vnb_reflect_var n k A rho delta Hre ltac:(assumption) hr) (enb_renv k S rho hr)) E2) as h2.
    unfold tm_nb, gnb in *; simpl; rewrite h1, h2; reflexivity.
  - nb_parts hA.
    destruct (readback_code n l A _ _) as [a |] eqn:E1; [| discriminate].
    destruct (readback_code n l B _ _) as [b |] eqn:E2; [| discriminate]; injection Ee as <-.
    pose proof (Hrc l A rho delta k a ltac:(assumption) hr E1) as h1.
    pose proof (Hrc l B _ delta k b ltac:(assumption)
      (enb_econs k _ _ (vnb_reflect_var n k A rho delta Hre ltac:(assumption) hr) (enb_renv k S rho hr)) E2) as h2.
    unfold tm_nb, gnb in *; simpl; rewrite h1, h2; reflexivity.
  - unfold ty_nb, gnb in hA; simpl in hA; injection hA as h1 h2 h3.
    destruct (readback_code n l A _ _) as [a |] eqn:E1; [| discriminate].
    destruct (readback n A rho (dscons d0 delta) _) as [t0 |] eqn:E2; [| discriminate].
    destruct (readback n A rho (dscons d1 delta) _) as [t1 |] eqn:E3; [| discriminate]; injection Ee as <-.
    pose proof (ty_nb_under_inv k _ h1) as hA1.
    pose proof (Hrc l A _ _ (S k) a hA1 (enb_venv k (S k) rho dshift hr (stage_nb_dshift k)) E1) as ha.
    pose proof (Hrb A rho _ _ k t0 (ty_nb_inst k A delta d0 hA1 eq_refl) hr (Hev a0 rho delta k hr h2) E2)
      as ht0.
    pose proof (Hrb A rho _ _ k t1 (ty_nb_inst k A delta d1 hA1 eq_refl) hr (Hev a1 rho delta k hr h3) E3)
      as ht1.
    unfold tm_nb, gnb in *; simpl; rewrite (tm_nb_under k a ha), ht0, ht1; reflexivity.
  - nb_parts hA.
    destruct (decide _ _); [exact (Hrc l T rho delta k t ltac:(assumption) hr Ee) |].
    assert (ha : cof_nb k (csubst delta a)) by assumption.
    destruct (rbsys (fun e => readback_code n l T _ _) _) as [t1 |] eqn:E1; [| discriminate].
    destruct (rbsys (fun e => readback n _ _ _ _) _) as [f1 |] eqn:E2; [| discriminate].
    destruct (readback_code n l B _ _) as [b |] eqn:E3; [| discriminate]; injection Ee as <-.
    assert (h1 : tm_nb k t1).
    { refine (rbsys_nb k _ _ t1 (faces_nb k _ ha) _ E1).
      intros e' t' hin Et; pose proof (face_mgu_nb k e' (faces_nb k _ ha e' hin)) as hm.
      exact (Hrc l T _ _ k t' (ty_nb_dcomp k k _ delta T ltac:(assumption) hm) (enb_venv k k rho _ hr hm) Et). }
    pose proof (glue_equiv_nb n k a T f B rho delta f1 H' ltac:(assumption) ltac:(assumption)
      ltac:(assumption) ha hr E2) as h2.
    pose proof (Hrc l B rho delta k b ltac:(assumption) hr E3) as h3.
    pose proof (cof_nb_ccanon k _ ha) as hc.
    unfold tm_nb, cof_nb, gnb in *; simpl; rewrite hc, h1, h2, h3; reflexivity.
  - nb_parts hA.
    exact (Hrb (TU l) rho delta _ k t eq_refl hr (Hev c rho delta k hr ltac:(assumption)) Ee).
  - nb_parts hA.
    destruct (readback_code n l A _ _) as [a |] eqn:E1; [| discriminate].
    destruct (readback_code n l B _ _) as [b |] eqn:E2; [| discriminate]; injection Ee as <-.
    pose proof (Hrc l A rho delta k a ltac:(assumption) hr E1) as h1.
    pose proof (Hrc l B rho delta k b ltac:(assumption) hr E2) as h2.
    unfold tm_nb, gnb in *; simpl; rewrite h1, h2; reflexivity.
  - nb_parts hA.
    destruct (readback_code n l A _ _) as [a |] eqn:E1; [| discriminate].
    destruct (readback n A rho delta (eval n a0 rho delta)) as [t0 |] eqn:E2; [| discriminate].
    destruct (readback n A rho delta (eval n a1 rho delta)) as [t1 |] eqn:E3; [| discriminate].
    injection Ee as <-.
    pose proof (Hrc l A rho delta k a ltac:(assumption) hr E1) as h1.
    pose proof (Hrb A rho delta _ k t0 ltac:(assumption) hr (Hev a0 rho delta k hr ltac:(assumption)) E2) as h2.
    pose proof (Hrb A rho delta _ k t1 ltac:(assumption) hr (Hev a1 rho delta k hr ltac:(assumption)) E3) as h3.
    unfold tm_nb, gnb in *; simpl; rewrite h1, h2, h3; reflexivity.
Qed.
