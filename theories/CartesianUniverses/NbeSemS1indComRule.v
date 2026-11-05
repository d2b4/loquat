(** The rule [E_s1ind_com] of C4's Typing.v in the completeness
    model: from the premises of [T_s1ind] and those of [T_com] at the
    circle, each valid at every substitution of dimensions, the
    [s1ind] of a composition in the circle is semantically equal to
    the rule's right side [s1ind_com] ([csem_s1ind_com_rule]), and so
    at every substitution of dimensions ([cv_s1ind_com_rule]). At a
    stage along a trivial direction or where the cofibration holds,
    both sides are related by NbeSemS1indRhs.v's [cv_s1ind_com_refl]
    or [cv_s1ind_com_tube] under the cofibration added ([s1c_le],
    [s1c_at]), and so at the later such stages of any stage
    ([s1c_later]). At any other stage the scrutinee reads a stuck
    composition (NbeKanS1Read.v's [s1_chcom]), and NbeS1indGlue.v's
    [cper_s1ind_hcom] glues the [s1ind] to the right side's
    evaluation, with [s1c_later] at the trivial stages and
    NbeS1indTermStuck.v's [s1t_stuck] at the stuck ones
    ([s1c_stuck]).

    Source: Written here, following C3's NbeSemS1indComRule.v (CartesianCircle),
    unchanged but for C4's relations: a right side related to itself by
    [cper_trans] alone, and a scrutinee moved by [chcom_ext]
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemS1indRhs,
    CartesianUniverses.NbeSemMotive, CartesianUniverses.NbeS1indGlue,
    CartesianUniverses.NbeS1indTermStuck, CartesianUniverses.NbeKanS1Read,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.NbeKanFill,
    CartesianUniverses.NbeSemPathLam, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeSemEquiv,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeSemS1, CartesianUniverses.NbeCtx,
    CartesianUniverses.ComLaws, CartesianUniverses.SubstLaws,
    CartesianUniverses.Induction, CartesianUniverses.ContextLaws,
    CartesianUniverses.DimStability, CartesianInterval.Stability,
    CartesianInterval.Entailment, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, CartesianInterval.Semantics,
    CartesianInterval.SyntaxDec, CartesianInterval.Valuations, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment Instances InstanceLaws Semantics SyntaxDec
  Valuations.
From Loquat.CartesianUniverses Require Export NbeSemS1indRhs.
From Loquat.CartesianUniverses Require Import NbeSemMotive NbeS1indGlue NbeS1indTermStuck NbeKanS1Read NbeExtReadings NbeKanFill
  NbeSemPathLam NbeNeApp NbeCperStat NbeSemEquiv NbeSemDsubst NbeSemPath NbeSemS1 NbeCtx ComLaws SubstLaws Induction ContextLaws DimStability.

(** A judgment valid at every substitution of dimensions holds. *)
Lemma cv_csem phi Gamma t u A : cv_eq phi Gamma t u A -> csem_tm_eq phi Gamma t u A.
Proof.
  intros H; specialize (H dvar).
  rewrite Stages.map_csubst_id, dctx_id, !tm_dsubst_id, ty_dsubst_id in H; exact H.
Qed.

(** * The rule *)

Section Rule.

(** The premises of [T_s1ind], and those of [T_com] at the circle as
    NbeFundMotive.v's [ccom_coh] states them. *)
Variables (phi : list cof) (Gamma : list ty) (C : ty) (b l : tm) (r r' : dim) (a : cof) (t u : tm).
Hypotheses (HC : cv_ty phi (TS1 :: Gamma) C) (Hb : cv_has phi Gamma b (ty_subst1 tbase C))
  (Hl : cv_has (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (H0 : cv_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C))
  (H1 : cv_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C)).
Hypotheses (KS : cv_ty (cshift_ctx phi) (dshift_ctx Gamma) TS1)
  (Ht : cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TS1)
  (Hu : cv_has phi Gamma u (ty_dsubst1 r TS1))
  (Htu : cv_eq (a :: phi) Gamma (tm_dsubst1 r t) u (ty_dsubst1 r TS1)).

Let HG : csem_ctx phi Gamma. Proof. exact (proj1 (proj1 (csv_id _ _ _ _ (ckv_csv _ _ _ _ (proj1 HC))))). Qed.

Local Notation X := (com TS1 r r' a t u).
Local Notation lhs := (s1ind C b l (com TS1 r r' a t u)).
Local Notation rhs := (s1ind_com C b l r r' a t u).
Local Notation T := (ty_subst1 (com TS1 r r' a t u) C).

(** Under a cofibration added that makes the direction trivial or
    entails the composition's, by NbeSemS1indRhs.v's rules. *)
Lemma s1c_le c : Entailment.entails (c :: phi) (ceq r r') \/ Entailment.entails (c :: phi) a ->
  cv_eq (c :: phi) Gamma lhs rhs T.
Proof.
  intros Hc; pose proof (Stability.cof_le_tl phi c) as Le; pose proof (Stability.cof_le_shift _ _ Le) as Ls.
  pose proof (cv_eq_le _ _ _ _ _ _ (Stability.cof_le_mid (cshift_ctx phi) (cshift c) (cshift a)) Ht) as Ht'.
  pose proof (cv_eq_le _ _ _ _ _ _ (Stability.cof_le_mid phi c a) Htu) as Htu'.
  pose proof (cv_ty_le _ _ _ _ Le HC) as HC'; pose proof (cv_ty_le _ _ _ _ Ls KS) as KS'.
  pose proof (cv_eq_le _ _ _ _ _ _ Le Hb) as Hb'; pose proof (cv_eq_le _ _ _ _ _ _ Ls Hl) as Hl'.
  pose proof (cv_eq_le _ _ _ _ _ _ Le H0) as H0'; pose proof (cv_eq_le _ _ _ _ _ _ Le H1) as H1'.
  pose proof (cv_eq_le _ _ _ _ _ _ Le Hu) as Hu'.
  destruct Hc as [Hr | Ha];
    [exact (cv_s1ind_com_refl _ _ _ _ _ _ _ _ _ _ HC' Hb' Hl' H0' H1' KS' Ht' Hu' Htu' Hr) |
     exact (cv_s1ind_com_tube _ _ _ _ _ _ _ _ _ _ HC' Hb' Hl' H0' H1' KS' Ht' Hu' Htu' Ha)].
Qed.

(** At a stage along a trivial direction or where the cofibration
    holds. *)
Lemma s1c_at d tau rho tau' rho' : Instances.sat d phi -> cereg rho -> cereg rho' ->
  csub_per Gamma d tau rho tau' rho' -> dsubst d r = dsubst d r' \/ Semantics.sat d a ->
  cper (ty_subst tau T) rho d (ceval (tm_subst tau lhs) rho d) (ceval (tm_subst tau' rhs) rho' d).
Proof.
  intros Hs G G' E [Q | Q].
  - refine (proj2 (cv_csem _ _ _ _ _ (s1c_le (ceq r r') (or_introl (Entailment.E_hyp _ _ (in_eq _ _)))))
      _ _ _ _ _ _ G G' E).
    apply Instances.sat_cons; [exact Hs |]; cbn [csubst]; rewrite Q; apply Entailment.E_refl.
  - refine (proj2 (cv_csem _ _ _ _ _ (s1c_le a (or_intror (Entailment.E_hyp _ _ (in_eq _ _)))))
      _ _ _ _ _ _ G G' E).
    exact (Instances.sat_cons _ _ _ Hs (InstanceLaws.sat_entails_nil _ _ Q)).
Qed.

(** At the later such stages of any stage, in the form of
    [cper_s1ind_hcom]'s premise. *)
Lemma s1c_later delta tau rho tau' rho' : Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> forall s,
  dsubst s (dsubst (dcomp dvar delta) r) = dsubst s (dsubst (dcomp dvar delta) r') \/
    Semantics.sat s (csubst (dcomp dvar delta) a) ->
  cper (ty_subst tau T) (cenv_shift s rho) (dcomp s delta)
    (comp_shift s (comp_shift dvar (ceval (tm_subst tau lhs) rho delta)))
    (comp_shift s (ceval (tm_subst tau' rhs) rho' delta)).
Proof.
  intros Hs G G' E s Q.
  assert (Q' : dsubst (dcomp s delta) r = dsubst (dcomp s delta) r' \/ Semantics.sat (dcomp s delta) a).
  { rewrite !dsubst_dcomp, !dsubst_id in Q; rewrite !dsubst_dcomp.
    destruct Q as [Q | Q]; [left; exact Q | right; rewrite Semantics.sat_csubst_dcomp in Q; exact Q]. }
  pose proof (s1c_at (dcomp s delta) tau (cenv_shift s rho) tau' (cenv_shift s rho')
    (Instances.sat_comp _ _ _ Hs) (cereg_shift _ _ G) (cereg_shift _ _ G')
    (csem_shift _ _ _ _ _ _ _ s HG Hs G G' E) Q') as P.
  pose proof (creg_eval (tm_subst tau lhs) _ delta G) as R; pose proof (creg_eval (tm_subst tau' rhs) _ delta G') as R'.
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _) (seq_refl _) _ _
    (creg_shift _ _ (creg_shift _ _ R)) (creg_shift _ _ R') P).
  - refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) _).
    refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_comp _ _ _ R) (comp_eq_shift_seq _ _ _ R _))).
    intros n; reflexivity.
  - exact (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G')).
Qed.

(** At a stage off the trivial direction and the cofibration, by
    [cper_s1ind_hcom]. *)
Lemma s1c_stuck delta tau rho tau' rho' : Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
  cper (ty_subst tau T) rho delta (ceval (tm_subst tau lhs) rho delta) (ceval (tm_subst tau' rhs) rho' delta).
Proof.
  intros Hs G G' E Q Qa.
  pose proof (cv_csem _ _ _ _ _ (cv_has_s1ind_com _ _ _ _ _ _ r' _ _ _ HC Hb Hl H0 H1 KS Ht Hu Htu)) as HR.
  pose proof (proj2 HR _ _ _ _ _ Hs G G' E) as PR.
  pose proof (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G PR) PR) as HD.
  assert (Ed : forall z, dsubst (dcomp dvar delta) z = dsubst delta z)
    by (intros z; rewrite dsubst_dcomp, dsubst_id; reflexivity).
  assert (Ea : csubst (dcomp dvar delta) a = csubst delta a)
    by (apply Syntax.csubst_ext; intros n; exact (Ed (dvar n))).
  pose proof (creg_eval (tm_subst tau X) _ delta G) as RX.
  (* The scrutinee reads a stuck composition at every later stage off the
     trivial ones. *)
  assert (St : s1stuck (comp_shift dvar (ceval (tm_subst tau X) rho delta)) (dsubst (dcomp dvar delta) r)
    (dsubst (dcomp dvar delta) r') (csubst (dcomp dvar delta) a)).
  { intros s Qs Qas; rewrite !Ed in Qs |- *; rewrite Ea in Qas |- *; exists (csubst (dcomp s delta) a); split.
    - apply (chcom_ext _ _ _ _ _ (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_comp _ _ _ RX)
        (comp_eq_shift_seq _ _ _ RX (fun n => eq_refl))))).
      rewrite <- !dsubst_dcomp; cbn [tm_subst]; apply s1_chcom.
      + rewrite !dsubst_dcomp; exact Qs.
      + intros H; apply Qas; rewrite <- Ea, Semantics.sat_csubst_dcomp; exact H.
    - intros sg; rewrite Syntax.csubst_comp; reflexivity. }
  assert (ET : ty_subst tau T = ty_subst (scons (tm_subst tau X) tau) C)
    by (rewrite ty_subst_subst1, ty_subst1_up; reflexivity).
  pose proof (cv_csem _ _ _ _ _ Hl) as Hl'.
  assert (Hp : csem_tm_eq phi Gamma (plam l) (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
  { apply csem_plam_cong; [| exact Hl'].
    pose proof (csem_ty_wf_l _ _ _ _ (csv_id _ _ _ _ (ckv_csv _ _ _ _ (proj1 HC)))) as HCw.
    apply csem_plam; [exact Hl' | |];
      (apply s1b_end; [exact HCw | | apply cv_csem; assumption]); [left | right]; reflexivity. }
  pose proof (cv_csem _ _ _ _ _ (cv_com _ _ _ _ r' _ _ _ KS Ht Hu Htu)) as Hx.
  assert (P : cper (ty_subst tau T) rho delta (comp_shift dvar (ceval (tm_subst tau lhs) rho delta))
    (ceval (tm_subst tau' rhs) rho' delta)).
  { cbn [tm_subst]; refine (cper_s1ind_hcom _ _ _ G _ _ _ _ rho delta dvar _ _ _ G _ St HD
      (s1c_later delta tau rho tau' rho' Hs G G' E) _).
    intros s a1 Qs Qas H1' _; rewrite ET.
    exact (s1t_stuck phi Gamma C b l r r' a t u (ckv_csv _ _ _ _ (proj1 HC)) (ckanv_of_ckv _ _ _ _ (proj1 HC))
      (cv_csem _ _ _ _ _ Hb) Hp Hx delta tau rho tau' rho' Hs G G' E s a1 Qs Qas H1'). }
  pose proof (creg_eval (tm_subst tau lhs) _ delta G) as R; destruct (cper_reg _ _ _ _ _ P) as (_ & R').
  exact (cper_move _ _ _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_refl _) (comp_eq_shift_dvar _ R) (comp_eq_refl _) R R' P).
Qed.

(** [E_s1ind_com]. *)
Theorem csem_s1ind_com_rule : csem_tm_eq phi Gamma lhs rhs T.
Proof.
  pose proof (cv_csem _ _ _ _ _ (cv_has_s1ind_com _ _ _ _ _ _ r' _ _ _ HC Hb Hl H0 H1 KS Ht Hu Htu)) as HR.
  split; [exact (proj1 HR) |]; intros delta tau rho tau' rho' Hs G G' E.
  destruct (SyntaxDec.dim_dec (dsubst delta r) (dsubst delta r')) as [Q | Q];
    [exact (s1c_at _ _ _ _ _ Hs G G' E (or_introl Q)) |].
  destruct (Valuations.sat_dec delta a) as [Qa | Qa]; [exact (s1c_at _ _ _ _ _ Hs G G' E (or_intror Qa)) |].
  exact (s1c_stuck _ _ _ _ _ Hs G G' E Q Qa).
Qed.


End Rule.

(** [E_s1ind_com] at every substitution of dimensions. *)
Theorem cv_s1ind_com_rule phi Gamma C b l r r' a t u :
  cv_ty phi (TS1 :: Gamma) C -> cv_has phi Gamma b (ty_subst1 tbase C) ->
  cv_has (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  cv_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  cv_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  cv_ty (cshift_ctx phi) (dshift_ctx Gamma) TS1 ->
  cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TS1 ->
  cv_has phi Gamma u (ty_dsubst1 r TS1) ->
  cv_eq (a :: phi) Gamma (tm_dsubst1 r t) u (ty_dsubst1 r TS1) ->
  cv_eq phi Gamma (s1ind C b l (com TS1 r r' a t u)) (s1ind_com C b l r r' a t u)
    (ty_subst1 (com TS1 r r' a t u) C).
Proof.
  intros HC Hb Hl H0 H1 KS Ht Hu Htu zeta.
  pose proof (cv_ty_dsubst zeta _ _ _ HC) as HC'; pose proof (cv_eq_dsubst zeta _ _ _ _ _ Hb) as Hb'.
  pose proof (cv_eq_dsubst (dup zeta) _ _ _ _ _ Hl) as Hl'; pose proof (cv_eq_dsubst zeta _ _ _ _ _ H0) as H0'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ H1) as H1'; pose proof (cv_ty_dsubst (dup zeta) _ _ _ KS) as KS'.
  pose proof (cv_eq_dsubst (dup zeta) _ _ _ _ _ Ht) as Ht'; pose proof (cv_eq_dsubst zeta _ _ _ _ _ Hu) as Hu'.
  pose proof (cv_eq_dsubst zeta _ _ _ _ _ Htu) as Htu'.
  clear HC Hb Hl H0 H1 KS Ht Hu Htu; rewrite tm_dsubst_s1ind_com; dnorm.
  rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in Hl', KS', Ht'.
  exact (csem_s1ind_com_rule _ _ _ _ _ _ _ _ _ _ HC' Hb' Hl' H0' H1' KS' Ht' Hu' Htu').
Qed.
