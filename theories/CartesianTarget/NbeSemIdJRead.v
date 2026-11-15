(** The identity types' eliminator in C5's completeness model at a
    stage where its scrutinee reads a pair: the data that the guarded
    judgment of NbeSemGuardWk.v ([cgsem_idJ_under_cong]) takes there.
    The read cofibration is a value at the stage, so the guarded
    judgment is taken at the stage's context ([map (csubst δ) φ],
    [dctx δ Γ]), with the substitutions moved into it
    ([csub_per_dsubst]). There the substitutions lifted under the two
    read paths are guarded substitutions ([cgsub_read]): related by the
    paths' relation ([cper_id_path]), each guarded by the read path's
    constancy where the cofibration holds (NbeIdPairRead.v's
    [cper_idpath_const]). And the guarded judgment's type at the left
    one is the motive's instance at the scrutinee
    ([cteq_read_motive]): the motive, curried over the identity type's
    two components through their pair ([csem_curry_pair],
    [csem_motive_curry]), is taken at the read pair and at the
    scrutinee, related by η (NbeIdPairRead.v's [cper_id_eta]).
    A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemIdJPair.v
    ([idJ_pair_stage]), which takes the guarded judgment at a constant
    pair, and NbeSemSumrecBranch.v ([sumrec_inj]) for the motive's
    instance through η. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Typing NbeSemGuardUp EvalSimilar NbeIdPairRead NbeSemIdJPair NbeIdPart
  NbeKanFill NbeKanLine NbeSemId NbeSemSigma NbeValidSubst NbeSemEquiv.

(** * Substitution laws *)

(** The path type between a type's ends, and the constant path, under
    a substitution of dimensions and of terms. *)
Lemma ty_dsubst_tpath_shift delta A a0 a1 :
  ty_dsubst delta (TPath (ty_dshift A) a0 a1)
  = TPath (ty_dshift (ty_dsubst delta A)) (tm_dsubst delta a0) (tm_dsubst delta a1).
Proof. cbn [ty_dsubst]; rewrite ty_dsubst_up_shift; reflexivity. Qed.

Lemma tm_dsubst_plam_const delta a0 : tm_dsubst delta (plam (tm_dshift a0)) = plam (tm_dshift (tm_dsubst delta a0)).
Proof. cbn [tm_dsubst]; rewrite tm_dsubst_up_shift; reflexivity. Qed.

Lemma ty_subst_tpath_shift tau A a0 a1 :
  ty_subst tau (TPath (ty_dshift A) a0 a1) = TPath (ty_dshift (ty_subst tau A)) (tm_subst tau a0) (tm_subst tau a1).
Proof. cbn [ty_subst]; rewrite ty_subst_dshift; reflexivity. Qed.

Lemma tm_subst_plam_const tau a0 : tm_subst tau (plam (tm_dshift a0)) = plam (tm_dshift (tm_subst tau a0)).
Proof. cbn [tm_subst]; rewrite tm_subst_dshift; reflexivity. Qed.

(** A type and a term under [δ] and the substitution moved by it, at
    a stage [D], are the type and term at the stage [D] after [δ]. *)
Lemma cper_dc_ty B delta tau rho D D' c c' : cereg rho -> seq (dcomp D delta) D' ->
  cper (ty_subst (fun n => tm_dsubst delta (tau n)) (ty_dsubst delta B)) rho D c c'
  <-> cper (ty_subst tau B) rho D' c c'.
Proof. intros G Q; rewrite <- ty_dsubst_subst; exact (cper_ty_dsubst_seq _ _ _ _ _ _ _ G Q). Qed.

Lemma csim_dc_tm k delta tau rho D :
  csim (ceval (tm_subst (fun n => tm_dsubst delta (tau n)) (tm_dsubst delta k)) rho D)
    (ceval (tm_subst tau k) rho (dcomp D delta)).
Proof. rewrite <- tm_dsubst_subst; intros m; apply eval_dsubst_sim. Qed.

(** * The guarded substitutions *)

(** The substitution lifted under the path of a computation that reads
    a pair is guarded where a cofibration equivalent to the read one
    holds. *)
Lemma cguard_read phi Gamma A a0 a1 delta tau rho x cf0 cf :
  csem_ctx (map (csubst delta) phi) (dctx delta Gamma) -> csat delta phi -> cereg rho ->
  csub_per Gamma delta tau rho tau rho ->
  cper (ty_subst tau (TId A a0 a1)) rho delta x x -> cidp x cf0 -> NbeIdHead.cof_iff cf0 cf ->
  cguard (dctx delta Gamma) (ty_dsubst delta (TPath (ty_dshift A) a0 a1)) cf
    (tm_dsubst delta (plam (tm_dshift a0))) dvar (up (fun n => tm_dsubst delta (tau n))) (ccons (cidpath x) rho).
Proof.
  intros HG Hs G E P X Ecf.
  pose proof (cper_reg _ _ _ _ _ P) as (Rx & _).
  apply cguard_up with (phi := map (csubst delta) phi).
  - exact HG.
  - apply csat_map_csubst, (csat_seq delta); [apply seq_sym, dcomp_id_l | exact Hs].
  - exact G.
  - apply creg_idpath, Rx.
  - apply (csub_per_dsubst _ delta); [exact G | exact G | apply seq_sym, dcomp_id_l | exact E].
  - intros sigma Ha.
    assert (Gs : cereg (cenv_shift sigma rho)) by apply cereg_shift, G.
    assert (Q : seq (dcomp (dcomp sigma dvar) delta) (dcomp sigma delta)) by (intros n; reflexivity).
    apply (proj2 (cper_dc_ty _ _ _ _ _ _ _ _ Gs Q)).
    refine (cper_r_sim _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (csim_dc_tm _ _ _ _ _) _).
    refine (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs)
      (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ Q)) _).
    rewrite ty_subst_tpath_shift, tm_subst_plam_const.
    apply (cper_idpath_const _ _ _ _ _ _ cf0 G P X), Ecf, (Ha cf (or_introl eq_refl)).
Qed.

(** Where the left scrutinee reads a pair, the substitutions lifted
    under the two read paths are guarded substitutions at the stage's
    context, guarded by the read cofibration. *)
Lemma cgsub_read phi Gamma A a0 a1 delta tau rho tau' rho' x x' cf :
  csem_ctx phi Gamma -> csem_ctx (map (csubst delta) phi) (dctx delta Gamma) -> csat delta phi ->
  cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau (TId A a0 a1)) rho delta x x' -> cper (ty_subst tau' (TId A a0 a1)) rho' delta x' x' ->
  cidp x cf ->
  cgsub (dctx delta Gamma) (TPath (ty_dshift (ty_dsubst delta A)) (tm_dsubst delta a0) (tm_dsubst delta a1)) cf
    (plam (tm_dshift (tm_dsubst delta a0))) dvar
    (up (fun n => tm_dsubst delta (tau n))) (ccons (cidpath x) rho)
    (up (fun n => tm_dsubst delta (tau' n))) (ccons (cidpath x') rho').
Proof.
  intros HG0 HG Hs G G' E P P' X.
  rewrite <- ty_dsubst_tpath_shift, <- tm_dsubst_plam_const.
  pose proof (csem_ctx_csctx _ _ _ HG0 Hs) as HC.
  destruct (cper_id_path _ _ _ _ _ _ _ _ G P X) as ((cf1 & X' & Ecf) & Pp).
  split; [| split].
  - apply (csub_per_up _ _ _ _ _ _ _ _ _ G G');
      [apply (csub_per_dsubst _ delta); [exact G | exact G' | apply seq_sym, dcomp_id_l | exact E] |].
    apply (proj2 (cper_dc_ty _ _ _ _ _ _ _ _ G (dcomp_id_l _))).
    rewrite ty_subst_tpath_shift; exact Pp.
  - exact (cguard_read _ _ _ _ _ _ _ _ _ _ cf HG Hs G (csub_per_refl_l _ _ _ _ _ _ HC G G' E)
      (cper_refl _ _ _ _ _ G P) X (fun s => iff_refl _)).
  - exact (cguard_read _ _ _ _ _ _ _ _ _ _ cf HG Hs G' (csub_per_refl_r _ _ _ _ _ _ HC G G' E) P' X' Ecf).
Qed.

(** * The motive's instance *)

(** The motive curried over the identity type's two components: a
    point and an element of the identity type from it. *)
Definition idj_curry : nat -> tm := scons (pair (var 1) (var 0)) (fun k => var (S (S k))).

(** The pair of the two components, an element of the singleton type
    weakened past them. *)
Lemma csem_curry_pair phi Gamma A a1 :
  csem_has_ty phi Gamma a1 A ->
  csem_has_ty phi (TId (ty_ren S A) (var 0) (tm_ren S a1) :: A :: Gamma) (pair (var 1) (var 0))
    (ty_subst (fun k => var (S (S k))) (singleton A a1)).
Proof.
  intros H1.
  pose proof (csem_ty_wf_l _ _ _ _ (proj1 H1)) as HA.
  assert (HB : csem_wf_ty phi (A :: Gamma) (TId (ty_ren S A) (var 0) (tm_ren S a1))).
  { apply csem_wf_id; [exact (csem_ty_wk _ _ _ _ _ HA HA) | apply csem_var | exact (csem_tm_wk _ _ _ _ _ _ HA H1)];
      [exact (csem_ctx_cons _ _ _ (proj1 HA) HA) | constructor]. }
  set (B := TId (ty_ren S A) (var 0) (tm_ren S a1)) in *.
  set (A2 := ty_ren S (ty_ren S A)).
  assert (HA1 : csem_wf_ty phi (B :: A :: Gamma) A2) by exact (csem_ty_wk _ _ _ _ _ HB (csem_ty_wk _ _ _ _ _ HA HA)).
  assert (E1 : ty_subst (fun k => var (S (S k))) (singleton A a1)
               = TSigma A2 (TId (ty_ren S A2) (var 0) (tm_ren S (tm_ren S (tm_ren S a1))))).
  { unfold singleton, A2; cbn [ty_subst tm_subst up scons];
      rewrite !ty_subst_ren, !tm_subst_ren, ?ty_subst_var_ren, ?tm_subst_var_ren, ?ty_ren_comp, ?tm_ren_comp.
    rewrite <- (ty_subst_var_ren (fun n => S (S (S n)))), <- (tm_subst_var_ren (fun n => S (S (S n)))).
    reflexivity. }
  assert (HB2 : csem_wf_ty phi (A2 :: B :: A :: Gamma) (TId (ty_ren S A2) (var 0) (tm_ren S (tm_ren S (tm_ren S a1))))).
  { apply csem_wf_id; [exact (csem_ty_wk _ _ _ _ _ HA1 HA1) | apply csem_var | ].
    - exact (csem_ctx_cons _ _ _ (proj1 HA1) HA1).
    - constructor.
    - apply (csem_tm_wk _ _ _ _ _ _ HA1), (csem_tm_wk _ _ _ _ _ _ HB), (csem_tm_wk _ _ _ _ _ _ HA H1). }
  rewrite E1; apply csem_pair; [exact HA1 | exact HB2 | |].
  - apply csem_var; [exact (proj1 HA1) | repeat constructor].
  - replace (ty_subst1 (var 1) _) with (ty_ren S B); [apply csem_var; [exact (proj1 HA1) | constructor] |].
    unfold B, ty_subst1; cbn [ty_subst ty_ren tm_ren tm_subst scons];
      fold (ty_subst1 (var 1) (ty_ren S A2)); rewrite ty_subst1_shift; f_equal.
    fold (tm_subst1 (var 1) (tm_ren S (tm_ren S (tm_ren S a1)))); rewrite tm_subst1_shift; reflexivity.
Qed.

Lemma csem_motive_curry phi Gamma A a1 C C' :
  csem_has_ty phi Gamma a1 A -> csem_ty_eq phi (singleton A a1 :: Gamma) C C' ->
  csem_ty_eq phi (TId (ty_ren S A) (var 0) (tm_ren S a1) :: A :: Gamma) (ty_subst idj_curry C) (ty_subst idj_curry C').
Proof.
  intros H1 HC; pose proof (csem_curry_pair _ _ _ _ H1) as Hp.
  assert (S2 : csem_subst phi (TId (ty_ren S A) (var 0) (tm_ren S a1) :: A :: Gamma) (fun k => var (S (S k))) Gamma)
    by (split; [exact (proj1 (proj1 Hp)) | intros delta tau rho tau' rho' Hs G G' E; exact (proj1 (proj1 E))]).
  exact (csem_ty_subst _ _ _ _ _ _ (csem_subst_cons _ _ _ _ (singleton A a1) _ S2 Hp) HC).
Qed.

(** The curried motive at a substitution, and the guarded judgment's
    type under the lifted substitution as an instance of it. *)
Lemma ty_subst_curry sigma C :
  ty_subst sigma (ty_subst idj_curry C) = ty_subst (scons (pair (sigma 1) (sigma 0)) (fun k => sigma (S (S k)))) C.
Proof. unfold idj_curry; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; reflexivity. Qed.

Lemma ty_subst_up_idJ_type tau a0 cf C :
  ty_subst (up tau) (ty_subst1 (pair (tm_ren S a0) (idpair cf (var 0))) (ty_ren (up_ren S) C))
  = ty_subst (scons (idpair cf (var 0)) (fun k => tm_ren S (scons (tm_subst tau a0) tau k))) (ty_subst idj_curry C).
Proof.
  rewrite ty_subst_curry; unfold ty_subst1; rewrite ty_subst_ren, !ty_subst_comp; apply ty_subst_ext;
    intros [| n]; cbn [tm_subst scons up_ren up tm_ren]; [| reflexivity].
  rewrite tm_subst_ren, tm_ren_subst; reflexivity.
Qed.

(** The guarded judgment's type at the read pair is the motive's
    instance at the scrutinee: η relates the pair to the scrutinee. *)
Lemma cteq_read_motive phi Gamma A a0 a1 C u delta tau rho x cf :
  csem_has_ty (map (csubst delta) phi) (dctx delta Gamma) (tm_dsubst delta a0) (ty_dsubst delta A) ->
  csem_has_ty (map (csubst delta) phi) (dctx delta Gamma) (tm_dsubst delta a1) (ty_dsubst delta A) ->
  csem_ty_eq (map (csubst delta) phi) (dctx delta (singleton A a1 :: Gamma)) (ty_dsubst delta C) (ty_dsubst delta C) ->
  csat delta phi -> cereg rho -> csub_per Gamma delta tau rho tau rho ->
  cper (ty_subst tau (TId A a0 a1)) rho delta x (ceval (tm_subst tau u) rho delta) -> cidp x cf ->
  exists l, cteq l
    (ty_subst (up (fun n => tm_dsubst delta (tau n)))
       (ty_subst1 (pair (tm_ren S (tm_dsubst delta a0)) (idpair cf (var 0))) (ty_ren (up_ren S) (ty_dsubst delta C))))
    (ccons (cidpath x) rho) dvar (ty_subst tau (ty_subst1 (pair a0 u) C)) rho delta.
Proof.
  intros H0 H1 HC Hs G E P X.
  cbn [map] in HC; rewrite TypingLaws.ty_dsubst_singleton in HC.
  destruct (proj2 (csem_motive_curry _ _ _ _ _ _ H1 HC)) as (l & HL); exists l.
  rewrite ty_subst_up_idJ_type.
  set (tD := fun n => tm_dsubst delta (tau n)).
  set (s0 := scons (tm_subst tD (tm_dsubst delta a0)) tD).
  assert (Hsd : csat dvar (map (csubst delta) phi))
    by (apply csat_map_csubst, (csat_seq delta); [apply seq_sym, dcomp_id_l | exact Hs]).
  assert (ED : csub_per (dctx delta Gamma) dvar tD rho tD rho)
    by (apply (csub_per_dsubst _ delta); [exact G | exact G | apply seq_sym, dcomp_id_l | exact E]).
  pose proof (cper_reg _ _ _ _ _ P) as (Rx & _).
  assert (Gw : cereg (ccons (cidpath x) rho)) by (apply cereg_ccons; [apply creg_idpath, Rx | exact G]).
  assert (E0 : csub_per (ty_dsubst delta A :: dctx delta Gamma) dvar s0 rho s0 rho)
    by (split; [exact ED | exact (proj2 H0 _ _ _ _ _ Hsd G G ED)]).
  (* The curried motive at the read pair, and at [a0] and the scrutinee. *)
  assert (Hcs : csub_per (TId (ty_ren S (ty_dsubst delta A)) (var 0) (tm_ren S (tm_dsubst delta a1))
                            :: ty_dsubst delta A :: dctx delta Gamma) dvar
      (scons (idpair cf (var 0)) (fun k => tm_ren S (s0 k))) (ccons (cidpath x) rho)
      (scons (tm_subst tD (tm_dsubst delta u)) s0) rho).
  { split; [exact (csub_per_wk_l _ _ _ _ _ _ _ G G (creg_idpath _ Rx) E0) |].
    change (cper (ty_subst (fun k => tm_ren S (s0 k))
                    (TId (ty_ren S (ty_dsubst delta A)) (var 0) (tm_ren S (tm_dsubst delta a1))))
      (ccons (cidpath x) rho) dvar (ceval (idpair cf (var 0)) (ccons (cidpath x) rho) dvar)
      (ceval (tm_subst tD (tm_dsubst delta u)) rho dvar)).
    rewrite <- ty_ren_subst; apply (proj2 (cper_ty_ren _ _ _ _ _ _ Gw)).
    replace (ty_subst s0 _) with (ty_subst tD (ty_dsubst delta (TId A a0 a1)))
      by (cbn [ty_subst ty_dsubst tm_subst]; rewrite ty_subst_ren, tm_subst_ren; reflexivity).
    apply (proj2 (cper_dc_ty _ _ _ _ _ _ _ _ G (dcomp_id_l _))).
    refine (cper_r_sim _ _ _ _ _ _ G (creg_eval _ _ _ G) (csim_dc_tm _ _ _ _ _) _).
    refine (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G)
      (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (dcomp_id_l _))) _).
    exact (cper_trans _ _ _ _ _ _ G (cper_id_eta _ _ _ _ _ _ cf G (cper_refl _ _ _ _ _ G P) X) P). }
  pose proof (HL _ _ _ _ _ Hsd Gw G Hcs) as T.
  assert (EY : ty_subst (scons (tm_subst tD (tm_dsubst delta u)) s0) (ty_subst idj_curry (ty_dsubst delta C))
               = ty_dsubst delta (ty_subst tau (ty_subst1 (pair a0 u) C))).
  { rewrite ty_subst_curry, ty_subst_subst1_scons, ty_dsubst_subst; apply ty_subst_ext; intros [| n];
      cbn [scons s0 tm_subst tm_dsubst]; [| reflexivity].
    rewrite !tm_dsubst_subst; reflexivity. }
  rewrite EY, <- (ty_dsubst_id (ty_subst (scons (idpair cf (var 0)) _) _)) in T.
  apply (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ Gw G)) in T.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gw G Gw G (ceenv_refl _) (dcomp_id_l _) (ceenv_refl _) (dcomp_id_l _) T).
Qed.

(** * Examples *)

(** The curried motive at a variable and its reflexivity is the motive
    at their pair, the type of [J]'s base. *)
Example ty_subst_curry_refl C :
  ty_subst (scons (trefl (var 0)) (scons (var 0) var)) (ty_subst idj_curry C)
  = ty_subst1 (pair (var 0) (trefl (var 0))) C.
Proof. rewrite ty_subst_curry; unfold ty_subst1; apply ty_subst_ext; intros [| n]; reflexivity. Qed.
