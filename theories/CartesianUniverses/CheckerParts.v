(** The parts of the head of a closure for C4's checker, related to
    the parts of types. Unfolding a closure ([cwhd], CheckerHead.v)
    commutes with renaming its environment, so a closure related to a
    type at every renaming ([crel_ty], CheckerCtx.v) is related to every
    type equal to that type, and when that type equals a Π or Σ type the
    closure unfolds to one whose domain is related to the type's domain
    and whose family, at the variable reflected at that domain, is
    related to its family in the context extended by the domain, at
    every fuel at which it unfolds to one. So the
    checker can extend its context by the domain it reads off an
    inferred type. When that type equals a path type, the closure
    unfolds to a path type whose line is related to the type's line at
    every stage and dimension, and whose ends are related to its ends.
    Parts (e3d1b) and (e3d1c) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, from NbeKanPiLaws.v's
    [cteq_pi_fam] and [cteq_pi_parts], NbeKanSigmaLaws.v's
    [cteq_sigma_parts] and NbeSemPath.v's [cteq_path_line] and
    [cteq_path_end].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbeSemComplete NbePerLeft GluingPiParts NbeKanPiLaws
  ReadingOrder NbeRegularRead NbeRenLaws NbePathEnds NbeSemPath CheckerCtx CheckerHead.
Import ListNotations.

(** * Unfolding under renaming *)

Lemma cereg_cwhd m A rho delta : cereg rho -> let '(_, r, _) := cwhd m A rho delta in cereg r.
Proof.
  intros Gr; induction A; cbn [cwhd]; try exact Gr.
  - destruct (decide [] (csubst delta c)); [exact IHA1 | exact Gr].
  - destruct (ceval t rho delta m dvar); try exact Gr; apply cereg_code, creg_eval, Gr.
Qed.

(** Unfolding a closure whose environment is renamed gives the same
    type, at the renamed environment and an equal stage. *)
Theorem cwhd_ren m A rho delta xi : cereg rho ->
  let '(A1, r1, q1) := cwhd m A rho delta in
  let '(A2, r2, q2) := cwhd m A (cenv_ren xi rho) delta in
  A2 = A1 /\ ceenv r2 (cenv_ren xi r1) /\ seq q2 q1.
Proof.
  intros Gr; induction A; cbn [cwhd];
    try (split; [reflexivity | split; [intros k; apply comp_eq_refl | apply seq_refl]]).
  - destruct (decide [] (csubst delta c));
      [exact IHA1 | split; [reflexivity | split; [intros k; apply comp_eq_refl | apply seq_refl]]].
  - assert (Ec : comp_eq (ceval t (cenv_ren xi rho) delta) (cren xi (ceval t rho delta))).
    { apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_eval_ren, Gr |].
      apply comp_eq_eval; [apply ceenv_ren, ceenv_shift_dvar, Gr | apply dcomp_id_l]. }
    pose proof (Ec m dvar) as H; change (cren xi (ceval t rho delta) m dvar)
      with (rd_ren xi (ceval t rho delta m dvar)) in H.
    destruct (ceval t rho delta m dvar) as [| | | | | | | X1 y1 z1 |] eqn:E1;
      destruct (ceval t (cenv_ren xi rho) delta m dvar) as [| | | | | | | X2 y2 z2 |] eqn:E2;
      cbn [rd_ren] in H;
      try (destruct (rle_code_r _ _ _ _ (proj2 H)) as (? & ? & HE & _); discriminate HE);
      try (destruct (rle_code_r _ _ _ _ (proj1 H)) as (? & ? & HE & _); discriminate HE);
      try (split; [reflexivity | split; [intros k; apply comp_eq_refl | apply seq_refl]]).
    destruct (rle_code_r _ _ _ _ (proj1 H)) as (? & ? & HE & Hd & _); injection HE as -> _ ->.
    split; [reflexivity | split; [| intros i; apply Hd]].
    eapply ceenv_trans; [apply ceenv_code, Ec |].
    intros k m' s; unfold ccode_env, cenv_ren, cren, vren, rd_cenv; cbn.
    destruct (ceval t rho delta m' dvar); apply req_refl.
Qed.

(** * Types related to closures *)

(** Equal types are equal at the environment of the context, under
    every renaming. *)
Lemma cteq_ctx_eq Gamma X T : ty_eq [] Gamma X T ->
  exists l, forall zeta, cteq l X (cenv_ctx Gamma zeta) dvar T (cenv_ctx Gamma zeta) dvar.
Proof.
  intros H; destruct (csem_ty_eq_of _ _ _ _ H) as (HG & l & Hl); exists l; intros zeta.
  pose proof (csctx_cctx _ _ (csem_ctx_csctx _ _ _ HG (Instances.sat_nil dvar))) as HC.
  pose proof (cereg_cenv_ctx Gamma zeta) as G.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) G G
    (csub_per_cenv _ _ _ _ G G (fun k => k) (cenv_per_env _ HC zeta))) as D.
  change (fun k => var k) with var in D; rewrite !ty_subst_id in D; exact D.
Qed.

(** A closure related to a type is related to every type equal to it. *)
Theorem crel_ty_conv Gamma T X C : crel_ty Gamma T C -> ty_eq [] Gamma X T -> crel_ty Gamma X C.
Proof.
  destruct C as [[A rho] delta]; intros (Gr & l & HT) E.
  destruct (cteq_ctx_eq _ _ _ E) as (l' & HX); split; [exact Gr |]; exists (max l' l); intros zeta.
  pose proof (cereg_mono _ (cereg_cenv_ctx Gamma zeta)) as M.
  pose proof (cereg_mono _ (cereg_ren zeta _ Gr)) as M'.
  destruct (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l l' l) (HX zeta)) as (R1 & D1).
  destruct (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r l' l) (HT zeta)) as (R2 & D2).
  exists R1; exact (teq_trans_lvl _ _ _ _ _ _ _ _ D1 M M _ _ _ _ D2 M').
Qed.

(** A closure related to a type equal to one at its head is related to
    that type once unfolded, at every fuel. *)
Theorem crel_cwhd Gamma T Z A rho delta m : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma Z T ->
  (forall rho0 delta0, lhead Z rho0 delta0) ->
  let '(A', rho', delta') := cwhd m A rho delta in crel_ty Gamma Z (A', rho', delta').
Proof.
  intros HC E HZ; destruct (crel_ty_conv _ _ _ _ HC E) as (Gr & l & HP).
  pose proof (cereg_cwhd m A rho delta Gr) as Gr'.
  destruct (cwhd m A rho delta) as [[A' rho'] delta'] eqn:Ew.
  split; [exact Gr' |]; exists l; intros zeta; destruct (HP zeta) as (R & D).
  pose proof (cwhd_teq _ Z _ _ _ m _ _ _ (cereg_ren _ _ Gr) (HZ _ _) D) as Dm.
  pose proof (cwhd_ren m A rho delta zeta Gr) as Hr; rewrite Ew in Hr.
  pose proof (cereg_cwhd m A (cenv_ren zeta rho) delta (cereg_ren _ _ Gr)) as Gz.
  destruct (cwhd m A (cenv_ren zeta rho) delta) as [[A2 r2] q2]; destruct Hr as (-> & Er & Eq).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) Gz (cereg_cenv_ctx _ _) (cereg_ren _ _ Gr')
    (fun k => comp_eq_refl _) (seq_refl _) Er Eq (ex_intro _ R Dm)).
Qed.

(** Equal Π types have equal domains. *)
Lemma cteq_pi_dom l A B rho delta A1 B1 rho1 delta1 : cereg rho -> cereg rho1 ->
  cteq l (TPi A B) rho delta (TPi A1 B1) rho1 delta1 -> cteq l A rho delta A1 rho1 delta1.
Proof.
  intros G G1 C; pose proof (proj1 (cteq_pi_fam _ _ _ _ _ _ _ _ _ (fun n => n) dvar G G1 C)) as D.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G)) (cereg_ren _ _ (cereg_shift _ _ G1))
    G G1 (ceenv_ren_id_shift _ G) (dcomp_id_l _) (ceenv_ren_id_shift _ G1) (dcomp_id_l _) D).
Qed.

(** * The parts of a Π or Σ type *)

Section Former.

(** A type former with a domain and a family, at its head, to which a
    closure equal to one unfolds, and whose equal types have equal
    domains and families equal at related computations. *)
Variable K : ty -> ty -> ty.
Hypothesis HK : forall A B rho delta, lhead (K A B) rho delta.
Hypothesis Hw : forall l A B rho0 delta0 R C rho delta, cereg rho ->
  teq l (K A B) rho0 delta0 C rho delta R ->
  exists m A' B' rho' delta', cwhd m C rho delta = (K A' B', rho', delta') /\
    teq l (K A B) rho0 delta0 (K A' B') rho' delta' R.
Hypothesis Hp : forall l A B rho delta A1 B1 rho1 delta1, cereg rho -> cereg rho1 ->
  cteq l (K A B) rho delta (K A1 B1) rho1 delta1 ->
  cteq l A rho delta A1 rho1 delta1 /\
  forall a a', cper A rho delta a a' -> cteq l B (ccons a rho) delta B1 (ccons a' rho1) delta1.

(** A closure related to a type equal to [K X Y], unfolded at a fuel
    to some [K A' B']: its domain is related to [X], and its family, at
    the variable reflected at that domain, to [Y]. *)
Theorem crel_former_at Gamma T X Y A rho delta m A' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (K X Y) T -> cwhd m A rho delta = (K A' B', rho', delta') ->
  crel_ty Gamma X (A', rho', delta') /\
  crel_ty (X :: Gamma) Y (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta').
Proof.
  intros HC E Ew.
  pose proof (crel_cwhd _ _ _ _ _ _ m HC E (HK X Y)) as Hc; rewrite Ew in Hc; destruct Hc as (Gr' & l & Hz).
  split.
  - split; [exact Gr' |]; exists l; intros zeta.
    exact (proj1 (Hp _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) (cereg_ren _ _ Gr') (Hz zeta))).
  - split; [exact (cereg_ccons _ _ (creg_reflect _ _ _ _ (cereg_ren _ _ Gr')) (cereg_ren _ _ Gr')) |].
    exists l; intros zeta.
    set (E0 := cenv_ctx Gamma (fun k => zeta (S k))); set (E1 := cenv_ren (fun k => zeta (S k)) rho').
    pose proof (cereg_cenv_ctx Gamma (fun k => zeta (S k))) as GE.
    pose proof (cereg_ren (fun k => zeta (S k)) _ Gr') as GE1.
    pose proof (Hz (fun k => zeta (S k))) as Hpi.
    pose proof (proj1 (Hp _ _ _ _ _ _ _ _ _ GE GE1 Hpi)) as Hd.
    assert (Ha : cper X E0 dvar (creflect X E0 dvar (var (zeta 0))) (creflect A' E1 delta' (var (zeta 0))))
      by exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ GE GE1 (nterm_var _) (cteq_cper _ _ _ _ _ _ _ GE GE1 Hd)).
    pose proof (proj2 (Hp _ _ _ _ _ _ _ _ _ GE GE1 Hpi) _ _ Ha) as Hf.
    assert (Ex : ceenv (ccons (creflect X E0 dvar (var (zeta 0))) E0) (cenv_ctx (X :: Gamma) zeta))
      by (intros [| k] m' s'; apply req_refl).
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ex (seq_refl _) _ (seq_refl _) Hf).
    + exact (cereg_ccons _ _ (creg_reflect _ _ _ _ GE) GE).
    + exact (cereg_ccons _ _ (creg_reflect _ _ _ _ GE1) GE1).
    + apply cereg_cenv_ctx.
    + apply cereg_ren, cereg_ccons; [apply creg_reflect |]; apply cereg_ren, Gr'.
    + intros [| k].
      * apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_ren_reflect |].
        apply creflect_ext; [apply ceenv_ren_comp | apply seq_refl].
      * exact (comp_eq_sym _ _ (ceenv_ren_comp zeta S rho' k)).
Qed.

(** Such a closure unfolds, at some fuel, to some [K A' B']. *)
Theorem crel_former Gamma T X Y A rho delta : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (K X Y) T ->
  exists m A' B' rho' delta', cwhd m A rho delta = (K A' B', rho', delta') /\
    crel_ty Gamma X (A', rho', delta') /\
    crel_ty (X :: Gamma) Y (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta').
Proof.
  intros HC E; destruct (crel_ty_id _ _ _ _ _ (crel_ty_conv _ _ _ _ HC E)) as (Gr & l0 & R0 & D0).
  destruct (Hw _ _ _ _ _ _ _ _ _ Gr D0) as (m & A' & B' & rho' & delta' & Ew & _).
  exists m, A', B', rho', delta'; split; [exact Ew | exact (crel_former_at _ _ _ _ _ _ _ _ _ _ _ _ HC E Ew)].
Qed.

End Former.

(** Equal Π types have equal domains, and families equal at related
    computations. *)
Lemma cteq_pi_dom_parts l A B rho delta A1 B1 rho1 delta1 : cereg rho -> cereg rho1 ->
  cteq l (TPi A B) rho delta (TPi A1 B1) rho1 delta1 ->
  cteq l A rho delta A1 rho1 delta1 /\
  forall a a', cper A rho delta a a' -> cteq l B (ccons a rho) delta B1 (ccons a' rho1) delta1.
Proof.
  intros G G1 C; exact (conj (cteq_pi_dom _ _ _ _ _ _ _ _ _ G G1 C) (cteq_pi_parts _ _ _ _ _ _ _ _ _ G G1 C)).
Qed.

Theorem crel_pi Gamma T X Y A rho delta : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TPi X Y) T ->
  exists m A' B' rho' delta', cwhd m A rho delta = (TPi A' B', rho', delta') /\
    crel_ty Gamma X (A', rho', delta') /\
    crel_ty (X :: Gamma) Y (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta').
Proof. apply crel_former; [intros; exact I | exact cwhd_pi | exact cteq_pi_dom_parts]. Qed.

Theorem crel_sigma Gamma T X Y A rho delta : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TSigma X Y) T ->
  exists m A' B' rho' delta', cwhd m A rho delta = (TSigma A' B', rho', delta') /\
    crel_ty Gamma X (A', rho', delta') /\
    crel_ty (X :: Gamma) Y (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta').
Proof.
  apply crel_former; [intros; exact I | exact cwhd_sigma | exact cteq_sigma_parts].
Qed.

(** At every fuel at which the closure unfolds to a Π or Σ type. *)
Theorem crel_pi_at Gamma T X Y A rho delta m A' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TPi X Y) T -> cwhd m A rho delta = (TPi A' B', rho', delta') ->
  crel_ty Gamma X (A', rho', delta') /\
  crel_ty (X :: Gamma) Y (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta').
Proof. apply crel_former_at; [intros; exact I | exact cteq_pi_dom_parts]. Qed.

Theorem crel_sigma_at Gamma T X Y A rho delta m A' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TSigma X Y) T -> cwhd m A rho delta = (TSigma A' B', rho', delta') ->
  crel_ty Gamma X (A', rho', delta') /\
  crel_ty (X :: Gamma) Y (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta').
Proof. apply crel_former_at; [intros; exact I | exact cteq_sigma_parts]. Qed.

(** * The parts of a path type *)

(** A closure related to a type equal to a path type unfolds to a path
    type whose line is related to the type's line at every stage and
    dimension, and whose ends are related to its ends. *)
Theorem crel_path Gamma T X x0 x1 A rho delta : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TPath X x0 x1) T ->
  exists m A' b0 b1 rho' delta', cwhd m A rho delta = (TPath A' b0 b1, rho', delta') /\ cereg rho' /\
    exists l, forall zeta,
      (forall sigma s, cteq l X (cenv_shift sigma (cenv_ctx Gamma zeta)) (dscons s (dcomp sigma dvar))
        A' (cenv_shift sigma (cenv_ren zeta rho')) (dscons s (dcomp sigma delta'))) /\
      forall b, cper X (cenv_ctx Gamma zeta) (dscons (dend b) dvar) (ceval (tend b x0 x1) (cenv_ctx Gamma zeta) dvar)
        (ceval (tend b b0 b1) (cenv_ren zeta rho') delta').
Proof.
  intros HC E; destruct (crel_ty_id _ _ _ _ _ (crel_ty_conv _ _ _ _ HC E)) as (Gr & l0 & R0 & D0).
  destruct (cwhd_path _ _ _ _ _ _ _ _ _ _ Gr D0) as (m & A' & b0 & b1 & rho' & delta' & Ew & _).
  pose proof (crel_cwhd _ _ _ _ _ _ m HC E (fun _ _ => I)) as Hc; rewrite Ew in Hc; destruct Hc as (Gr' & l & Hz).
  exists m, A', b0, b1, rho', delta'; split; [exact Ew | split; [exact Gr' |]]; exists l; intros zeta.
  pose proof (cereg_cenv_ctx Gamma zeta) as GL; pose proof (cereg_ren zeta _ Gr') as GR.
  split.
  - intros sigma s; apply (cteq_path_line _ _ x0 x1 _ _ _ b0 b1); [apply cereg_shift, GL | apply cereg_shift, GR |].
    exact (cteq_shift _ _ _ _ _ _ _ sigma GL GR (Hz zeta)).
  - intros b; exact (cteq_path_end b _ _ _ _ _ _ _ _ _ _ _ GL GR (Hz zeta)).
Qed.


(** * Examples *)

(** The booleans, read at the closures of a valid context, are related
    to every type equal to them. *)
Example crel_bool_conv Gamma T : wf_ctx [] Gamma -> ty_eq [] Gamma T TBool ->
  crel_ty Gamma T (TBool, senv (ctx_clo Gamma) (fun k => k), dvar).
Proof.
  intros HG E; apply crel_ty_conv with TBool; [| exact E].
  exact (crel_ty_wf _ _ _ (W_bool _ _ HG) (crel_ctx_clo _ HG)).
Qed.

(** A valid path type, read at the closures of a valid context,
    unfolds to itself, so its line is related to its own line at the
    identity stage and the first dimension, under every renaming. *)
Example crel_path_wf Gamma X x0 x1 : wf_ctx [] Gamma -> wf_ty [] Gamma (TPath X x0 x1) ->
  exists l, forall zeta, cteq l X (cenv_shift dvar (cenv_ctx Gamma zeta)) (dscons (dvar 0) (dcomp dvar dvar))
    X (cenv_shift dvar (cenv_ren zeta (senv (ctx_clo Gamma) (fun k => k)))) (dscons (dvar 0) (dcomp dvar dvar)).
Proof.
  intros HG HT.
  destruct (crel_path _ _ X x0 x1 _ _ _ (crel_ty_wf _ _ _ HT (crel_ctx_clo _ HG)) (TE_refl _ _ _ HT))
    as (m & A' & b0 & b1 & rho' & delta' & Ew & _ & l & H).
  cbn [cwhd] in Ew; injection Ew as <- <- <- <- <-.
  exists l; intros zeta; exact (proj1 (H zeta) dvar (dvar 0)).
Qed.
