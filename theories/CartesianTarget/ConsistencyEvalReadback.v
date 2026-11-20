(** Steps of the invariant of C5's evaluator below a bound, for C5's
    consistency (part (c3b) of docs/plans/c5-cons.md): from the
    statements of ConsistencyEvalStmt.v at a fuel [n] ([nb_at n]), that
    of readback at [n + 1] ([nb_readback_step]). Readback at a type
    below [k] through its stage of a value below [k] writes a term
    below [k]: at a Π or Σ type under the reflected variable or the
    first projection, at a path type one higher under its fresh name,
    at a Glue type at each face's unifier ([rbsys_nb]) and at the
    unglued value, at the circle a stuck composition's tube at each
    clause's unifier one higher (ConsistencyStuck.v's [rsys_nb]), and at
    a universe a code's type by [readback_code].

    Source: Written here, following C5's EvalStageExt.v, whose cases of
    readback it takes.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import SyntaxLaws Evaluation ConsistencyBound
  ConsistencyClauses ConsistencyReadings ConsistencyStuck ConsistencyEvalSyntax ConsistencyEvalStmt
  ConsistencyEvalSmall ConsistencyEvalElim ConsistencyEvalCom.

(** * Systems read back at faces *)

(** A system read back at each face of a list below [k], each branch
    below [k], is below [k]. *)
Lemma rbsys_nb k es rb s :
  (forall e, In e es -> clause_nb k e) ->
  (forall e t, In e es -> rb e = Some t -> tm_nb k t) ->
  rbsys rb es = Some s -> tm_nb k s.
Proof.
  revert s; induction es as [| e es IH]; intros s he hf E; simpl in E.
  { injection E as <-; reflexivity. }
  destruct (rb e) as [t |] eqn:Et; [| discriminate].
  destruct (rbsys rb es) as [s' |] eqn:Es; [| discriminate]; injection E as <-.
  apply tm_nb_tsplit; [apply cof_nb_conj, he; left; reflexivity | exact (hf e t (or_introl eq_refl) Et)
                      | apply cof_nb_dnf; intros e' h; apply he; right; exact h |].
  apply (IH s'); [intros e' h; apply he; right; exact h | intros e' t' h; apply hf; right; exact h
                 | reflexivity].
Qed.

(** * The step of readback *)

Theorem nb_readback_step n : nb_at n -> nb_readback (S n).
Proof.
  intros H; nb_destruct H; intros A rho delta v k t hA hr hv e; simpl in e.
  pose proof (vnb_at k v hv) as hv0.
  destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1].
  - exact (rnfo_nb k _ t hv0 e).
  - (* Π: under the reflected variable. *)
    nb_parts hA.
    destruct (readback n B _ _ _) as [u |] eqn:Eu; [| discriminate]; injection e as <-.
    assert (hx : vnb k (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta)
                                       (tm_dsubst sigma (var 0)))).
    { intros k' s hs; apply Hre; [exact (ty_nb_dcomp k k' s delta A ltac:(assumption) hs)
                                 | exact (enb_venv k k' _ s (enb_renv k S rho hr) hs) | reflexivity]. }
    assert (hu : tm_nb k u).
    { refine (Hrb B _ delta _ k u ltac:(assumption) (enb_econs k _ _ hx (enb_renv k S rho hr)) _ Eu).
      intros k' s hs; apply Hap; [exact (rnb_ren S _ k' (hv k' s hs)) | exact (vnb_shift k k' _ s hx hs)]. }
    unfold tm_nb, gnb in *; simpl; rewrite hu; reflexivity.
  - (* Σ: at the first projection. *)
    nb_parts hA.
    destruct (readback n A _ _ _) as [u1 |] eqn:E1; [| discriminate].
    destruct (readback n B _ _ _) as [u2 |] eqn:E2; [| discriminate]; injection e as <-.
    assert (ha : vnb k (fun sigma => vfst n (v sigma))) by (intros k' s hs; apply Hfs, hv, hs).
    pose proof (Hrb A rho delta _ k u1 ltac:(assumption) hr ha E1) as h1.
    assert (h2 : tm_nb k u2).
    { refine (Hrb B _ delta _ k u2 ltac:(assumption) (enb_econs k _ _ ha hr) _ E2).
      intros k' s hs; apply Hsn; [apply hv, hs | exact (vnb_shift k k' _ s ha hs)]. }
    unfold tm_nb, gnb in *; simpl; rewrite h1, h2; reflexivity.
  - (* Paths: one higher under the fresh name. *)
    unfold ty_nb, gnb in hA; simpl in hA; injection hA as h1 h2 h3.
    destruct (readback n A _ _ _) as [u |] eqn:Eu; [| discriminate]; injection e as <-.
    assert (hu : tm_nb (S k) u).
    { refine (Hrb A _ _ _ (S k) u (ty_nb_under_inv k _ h1) (enb_venv k (S k) rho dshift hr (stage_nb_dshift k))
        _ Eu).
      intros k' s hs; apply Hpa; [apply hv, (stage_nb_comp k (S k) k' dshift s (stage_nb_dshift k) hs) |].
      apply hs; lia. }
    unfold tm_nb, gnb; simpl; rewrite (tm_nb_under k u hu); reflexivity.
  - (* Glue: the part where the cofibration holds, else at each face and
       the unglued value. *)
    nb_parts hA.
    destruct (decide _ _); [exact (Hrb T rho delta v k t ltac:(assumption) hr hv e) |].
    destruct (rbsys _ _) as [s |] eqn:Es; [| discriminate].
    destruct (readback n B _ _ _) as [u |] eqn:Eu; [| discriminate]; injection e as <-.
    assert (ha : cof_nb k (csubst delta a)) by assumption.
    assert (hs : tm_nb k s).
    { refine (rbsys_nb k _ _ s (faces_nb k _ ha) _ Es).
      intros e' t' hin Et; pose proof (face_mgu_nb k e' (faces_nb k _ ha e' hin)) as hm.
      exact (Hrb T _ _ _ k t' (ty_nb_dcomp k k _ delta T ltac:(assumption) hm) (enb_venv k k rho _ hr hm)
        (vnb_shift k k v _ hv hm) Et). }
    assert (hu : tm_nb k u).
    { refine (Hrb B rho delta _ k u ltac:(assumption) hr _ Eu).
      exact (Hua a rho delta _ v k ha hr (Hev f rho delta k hr ltac:(assumption)) hv). }
    pose proof (cof_nb_ccanon k _ ha) as hc.
    unfold tm_nb, cof_nb, gnb in *; simpl; rewrite hc, hs, hu; reflexivity.
  - (* The circle: a stuck composition's tube one higher. *)
    destruct (v dvar) as [u | | | | | | r r' c tt uu | | | | |]; try discriminate;
      try (injection e as <-; first [exact hv0 | reflexivity]).
    destruct hv0 as (hr1 & hr2 & hc & htt & huu).
    destruct (rsys _ _) as [Ts |] eqn:Es; [| discriminate].
    destruct (readback n TS1 rho delta uu) as [b |] eqn:Eb; [| discriminate]; injection e as <-.
    apply tm_nb_com; try assumption; try reflexivity; [apply cof_nb_ccanon, hc | |].
    + refine (rsys_nb (S k) _ _ Ts (stuck_clauses_nb k c hc) _ Es).
      intros C t' hin _ Et; pose proof (face_mgu_nb (S k) C (stuck_clauses_nb k c hc C hin)) as hm.
      exact (Hrb TS1 rho delta _ (S k) t' eq_refl (enb_mono k (S k) rho (le_S _ _ (le_n k)) hr)
        (vnb_shift (S k) (S k) tt _ htt hm) Et).
    + exact (Hrb TS1 rho delta uu k b eq_refl hr huu Eb).
  - (* A universe: a code's type, or a neutral code. *)
    destruct (v dvar) as [u | | | | | | | A' rho' delta' | | | |]; try discriminate;
      try (injection e as <-; reflexivity).
    + injection e as <-; exact (tm_nb_pushlift u k hv0).
    + exact (Hrc l A' rho' delta' k t (proj1 hv0) (proj2 hv0) e).
  - (* A decoding: at the code's type. *)
    nb_parts hA.
    pose proof (vnb_at k _ (Hev c rho delta k hr ltac:(assumption))) as hc.
    destruct (eval n c rho delta dvar) as [| | | | | | | A' rho' delta' | | | |]; try discriminate;
      try (injection e as <-; reflexivity).
    + exact (rnfo_nb k _ t hv0 e).
    + exact (Hrb A' rho' delta' v k t (proj1 hc) (proj2 hc) hv e).
  - exact (rnfo_nb k _ t hv0 e).
  - exact (rnfo_nb k _ t hv0 e).
  - destruct (v dvar); try discriminate; injection e as <-; reflexivity.
  - (* Sums: at the injection's argument, or a neutral. *)
    nb_parts hA.
    destruct (v dvar) as [| A' rho' delta' e' | | | | | | | | | |]; try discriminate;
      try (injection e as <-; first [exact (proj2 (proj2 hv0)) | reflexivity]).
    + destruct (readback n A _ _ _) as [u |] eqn:Eu; [| discriminate]; injection e as <-.
      pose proof (Hrb A rho delta _ k u ltac:(assumption) hr (vnb_out k v hv) Eu) as hu.
      unfold tm_nb, gnb in *; simpl; rewrite hu; reflexivity.
    + destruct (readback n B _ _ _) as [u |] eqn:Eu; [| discriminate]; injection e as <-.
      pose proof (Hrb B rho delta _ k u ltac:(assumption) hr (vnb_out k v hv) Eu) as hu.
      unfold tm_nb, gnb in *; simpl; rewrite hu; reflexivity.
  - (* Identity types: the pair's path, or a neutral. *)
    nb_parts hA.
    destruct (v dvar) as [| A' rho' delta' e' | | | | | | | | | c' x' |]; try discriminate;
      try (injection e as <-; first [exact (proj2 (proj2 hv0)) | reflexivity]).
    destruct (readback n _ _ _ _) as [p |] eqn:Ep; [| discriminate]; injection e as <-.
    assert (hP : ty_nb k (ty_dsubst delta (TPath (ty_dshift A) a0 a1))).
    { simpl; apply ty_nb_path_ty; [| assumption | assumption].
      unfold ty_dshift; rewrite ty_dsubst_comp.
      rewrite (ty_dsubst_ext A _ (fun i => dsubst dshift (delta i))) by (intros i; reflexivity).
      rewrite <- (ty_dsubst_comp A dshift delta).
      apply (ty_nb_subst k (S k) _ dshift); [assumption | exact (stage_nb_dshift k)]. }
    pose proof (Hrb _ rho delta _ k p hP hr (vnb_idpath k v hv) Ep) as hp.
    pose proof (cof_nb_cread k c' (proj1 hv0)) as hc.
    unfold tm_nb, cof_nb, gnb in *; simpl; rewrite hc, hp; reflexivity.
Qed.
