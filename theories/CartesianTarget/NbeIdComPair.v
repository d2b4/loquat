(** A composition at an identity type against pairs, in C5's
    completeness model. Under the premises of the Kan predicate at
    [TId A a0 a1] against [TId A' a0' a1'], where the right side's tube
    and base are pairs [idpair ct t0] and [idpair cb b0], the left
    side's base and tube read pairs too ([lip_hw], [lip_hf]); the path
    of the left composition is related to the composition at the path
    type under its paths (NbeIdOutPart.v's [cper_id_out_path]), which
    the Kan predicate at the path types relates to the composition at
    the right path type of [t0] and [b0] renamed past the paths
    ([lip_payload]), similar to that composition itself ([lip_csim]).
    The left composition's pair has its cofibration hold where
    [com_id]'s cofibration does ([lip_end]): along a trivial direction
    the base's, which the base premise ties to [cb], and otherwise the
    tube's at the target on the cofibration, which the tube premise
    ties to [ct], the two agreeing on the cofibration along a trivial
    direction by the premise that the tube there is the base. So the
    composition at the identity type is related to [com_id]'s pair
    ([lip_id]), as NbeKanIdPair.v's [id_kan_pair] relates two
    compositions. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumComInj.v, a composition
    at a sum against injections, with a pair's path in place of an
    injection's payload, and NbeKanIdPair.v for the pairs'
    cofibrations and the relation at the identity type. C4 has no
    identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeCofSumId NbeKanSelf NbeKanSumInj NbeIdStab NbeIdOutPart NbeIdLeftPath
  NbeComId NbeIdGlue NbeKanPathLaws NbeSemS1indNe NbeKanIdPair NbeIdPrem NbeSemId NbeSumPrem KanEquations
  NbeSimClo.

(** * Pairs *)

(** A pair's value reads a pair whose cofibration is the pair's at the
    stage. *)
Lemma idpair_cidp0 c p E d : cidp (ceval (idpair c p) E d) (csubst (dcomp dvar d) c).
Proof. eexists 1, _; reflexivity. Qed.

(** A pair's value reads, at every stage, a pair whose cofibration holds
    at the identity stage exactly where the pair's cofibration holds at
    that stage. *)
Lemma idpair_end c p E d tau : cereg E ->
  (exists cf, cidp (comp_shift tau (ceval (idpair c p) E d)) cf /\ Semantics.sat dvar cf) <->
  Semantics.sat (dcomp tau d) c.
Proof.
  intros G; split.
  - intros (cf & X & S); rewrite (idpair_cf _ _ _ _ _ _ G X), idpair_sat_iff in S.
    refine (proj1 (CartesianInterval_Conj.Semantics.sat_ext _ _ _ _) S).
    apply (dcomp_seq _ _ _ _ (dcomp_id_l tau) (seq_refl d)).
  - intros S; eexists; split; [apply idpair_cidp |].
    apply idpair_sat_iff; refine (proj1 (CartesianInterval_Conj.Semantics.sat_ext _ _ _ _) S).
    apply (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_l tau)) (seq_refl d)).
Qed.

(** Likewise at the stage itself. *)
Lemma idpair_end0 c p E d : cereg E ->
  (exists cf, cidp (ceval (idpair c p) E d) cf /\ Semantics.sat dvar cf) <-> Semantics.sat d c.
Proof.
  intros G; assert (S0 : Semantics.sat dvar (csubst (dcomp dvar d) c) <-> Semantics.sat d c).
  { rewrite CartesianInterval_Conj.Semantics.sat_csubst; apply CartesianInterval_Conj.Semantics.sat_ext.
    intros n; unfold dcomp; rewrite !dsubst_id; reflexivity. }
  assert (M : cmono (ceval (idpair c p) E d)) by apply (creg_eval _ _ _ G).
  rewrite <- S0; split.
  - intros (cf & X & S); rewrite (cidp_unique _ M _ _ X (idpair_cidp0 c p E d)) in S; exact S.
  - intros S; exists (csubst (dcomp dvar d) c); split; [apply idpair_cidp0 | exact S].
Qed.

(** * A composition at an identity type against pairs *)

Section Lip.

Variables (l : nat) (A A' : ty) (a0 a1 a0' a1' : tm) (rho rho' : cenv) (delta : stage)
  (r r1 r' r1' : dim) (a a' : cof) (t b : tm) (ct cb : cof) (t0 b0 : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TId A a0 a1) (TId A' a0' a1') rho rho' delta r r1 r' r1' a a' t (idpair ct t0)
     b (idpair cb b0)).

Let Y := TPath (ty_dshift A) a0 a1.
Let Y' := TPath (ty_dshift A') a0' a1'.
Let D1 := dscons (dsubst delta r') delta.
Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let R := ceval (com Y' r1 r1' a' t0 b0) rho' delta.
Let Q := ceval (com_id A' a0' a1' r1 r1' a' ct t0 cb b0) rho' delta.
Let Ep := id_env b t rho delta.
Let Ep' := id_env (idpair cb b0) (idpair ct t0) rho' delta.

Hypotheses
  (K : forall sigma, ckan_at l (id_line (dcomp sigma delta) A a0 a1) (id_line (dcomp sigma delta) A a0 a1)
    (id_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (id_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar)
  (K1 : ckan_at l (id_line delta A a0 a1) (id_line delta A' a0' a1') Ep Ep' dvar).

(** The left side's base and tube read pairs, as the right side's do. *)
Lemma lip_hw : exists cb1, cidp (ceval b rho delta) cb1.
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  destruct (proj1 (cper_id_path_r _ _ _ _ _ _ _ _ G PB (idpair_cidp0 cb b0 rho' delta))) as (cb1 & X & _).
  exists cb1; exact X.
Qed.

Lemma lip_hf sigma x : Semantics.sat (dcomp sigma delta) a -> exists cf, cidp (ctube t rho delta sigma x) cf.
Proof.
  intros Hs; destruct P as (_ & _ & _ & _ & _ & PT & _).
  destruct (proj1 (cper_id_path_r _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (PT sigma x Hs) (idpair_cidp0 _ _ _ _)))
    as (cf & X & _).
  exists cf; exact X.
Qed.

(** The left side's premises with itself. *)
Let Pll := ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P).
(** The composition at the right path type under [Ep'], at the identity
    stage, is the composition at the right path type renamed past the
    paths. *)
Lemma lip_csim : csim (ceval (com (id_line delta A' a0' a1') (dsubst delta r1) (dsubst delta r1') (csubst delta a')
    (tm_ren (fun k => S (S k)) (tm_dsubst (dup delta) t0)) (tm_ren (fun k => S (S k)) (tm_dsubst delta b0))) Ep' dvar) R.
Proof.
  rewrite id_line_part.
  change (csim (ceval (tm_ren (fun k => S (S k)) (tm_dsubst delta (com Y' r1 r1' a' t0 b0))) Ep' dvar) R).
  apply csim_eval; intros m; exists (fun k => S (S k)), delta.
  split; [reflexivity | split; [apply dcomp_id_l | intros k; apply vsim_refl]].
Qed.

(** The path of the composition at the identity type is related to the
    composition at the right path type. *)
Lemma lip_payload : cper Y rho D1 (cidpath L) R.
Proof.
  assert (GE : cereg Ep) by (apply cereg_id_env, G).
  assert (GE' : cereg Ep') by (apply cereg_id_env, G').
  destruct lip_hw as (cb1 & Hw).
  pose proof (cper_id_out_path l A A a0 a1 a0 a1 rho rho delta r r r' r' a a t t b b cb1 G G Pll Hw lip_hf K) as O1.
  pose proof P as (P1 & P2 & P3 & _ & PB & PT & _).
  assert (E5 : cper (id_line delta A a0 a1) Ep (dscons (dsubst dvar (dsubst delta r)) dvar)
     (ceval (var 0) Ep dvar) (ceval (tm_ren (fun k => S (S k)) (tm_dsubst delta b0)) Ep' dvar)).
  { destruct (cper_id_path _ _ _ _ _ _ _ _ G PB Hw) as (_ & H).
    apply (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_eval_idpath _ _ _ _ G')) in H.
    assert (G0 : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
    pose proof (proj2 (id_cper_iff _ _ _ _ _ _ _ dvar _ _ _ (creg_id_b b rho delta G) (creg_id_t t rho delta G) G)
      (cper_eenv _ _ _ _ _ _ _ G G0 (ceenv_sym _ _ (ceenv_shift_dvar _ G))
        (seq_sym _ _ (seq_dvar_cons _ delta)) H)) as H1.
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _)) in H1.
    rewrite dsubst_id.
    apply (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE))) in H1.
    refine (cper_csim _ _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (creg_eval _ _ _ GE') (csim_refl _) _ H1).
    apply csim_eval; intros m; exists (fun k => S (S k)), delta.
    split; [reflexivity | split; [apply dcomp_id_l | intros k; apply vsim_refl]]. }
  assert (E6 : forall sigma x, Semantics.sat (dcomp sigma dvar) (csubst delta a) ->
    cper (id_line delta A a0 a1) (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar))
      (ctube (papp (var 1) (dvar 0)) Ep dvar sigma x)
      (ctube (tm_ren (fun k => S (S k)) (tm_dsubst (dup delta) t0)) Ep' dvar sigma x)).
  { intros sigma x Hs; apply (proj1 (sp_sat delta sigma a)) in Hs.
    assert (GS : cereg (cenv_shift sigma Ep)) by (apply cereg_shift, GE).
    assert (GS' : cereg (cenv_shift sigma Ep')) by (apply cereg_shift, GE').
    destruct (lip_hf sigma x Hs) as (cf & Hc).
    destruct (cper_id_path _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (PT sigma x Hs) Hc) as (_ & H).
    unfold ctube at 2 in H.
    apply (cper_r_ccof _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G'))
      (ccof_eval_idpath _ _ _ _ (cereg_shift _ _ G'))) in H.
    apply (proj2 (id_cper_iff _ _ _ _ _ _ _ _ _ _ _ (creg_id_b b rho delta G) (creg_id_t t rho delta G) G)) in H.
    apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (id_tube_cof _ _ _ _ _ _ G)) in H.
    refine (cper_csim _ _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (creg_eval _ _ _ GS') (csim_refl _) _ H).
    unfold ctube; apply csim_eval; intros m; exists (fun k => S (S k)), (dup delta).
    split; [reflexivity | split; [apply seq_part | intros k; apply vsim_refl]]. }
  pose proof (ip_tube_base l A A a0 a1 a0 a1 rho rho delta r r r' r' a a t t b b G Pll lip_hf) as E7.
  pose proof (ip_line l A A' a0 a1 a0' a1' rho rho' delta r r1 r' r1' a a' t (idpair ct t0) b (idpair cb b0)
    G G' P) as E4.
  assert (E3 : forall sigma, Semantics.sat (dcomp sigma dvar) (csubst delta a) <->
    Semantics.sat (dcomp sigma dvar) (csubst delta a')) by (intros sigma; rewrite !sp_sat; exact (P3 sigma)).
  assert (E1 : dsubst dvar (dsubst delta r) = dsubst dvar (dsubst delta r1)) by (rewrite !dsubst_id; exact P1).
  assert (E2 : dsubst dvar (dsubst delta r') = dsubst dvar (dsubst delta r1')) by (rewrite !dsubst_id; exact P2).
  pose proof (proj1 (K1 _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7)) as C.
  rewrite dsubst_id in C.
  apply (cper_eenv _ _ _ _ _ _ _ GE (cereg_shift _ _ GE) (ceenv_sym _ _ (ceenv_shift_dvar _ GE))
    (seq_sym _ _ (seq_dvar_cons _ _))) in C.
  apply (id_cper_iff _ _ _ _ _ _ _ dvar _ _ _ (creg_id_b b rho delta G) (creg_id_t t rho delta G) G) in C.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) (seq_dvar_cons _ _)) in C.
  destruct (cper_reg _ _ _ _ _ O1) as (_ & R0).
  exact (cper_trans _ _ _ _ _ _ G O1 (cper_csim_r _ _ _ _ _ _ _ G R0 (creg_eval _ _ _ G') (csim_refl _) lip_csim C)).
Qed.

(** The left composition's pair has its cofibration hold where
    [com_id]'s cofibration does. *)
Lemma lip_end tau : id_end r r' a t b rho delta tau <->
  Semantics.sat (dcomp tau delta) (cor (cand a' (csubst1 r1' ct)) (cand (ceq r1 r1') cb)).
Proof.
  pose proof P as (Er & Er' & Ea & _ & PB & PT & PTB).
  assert (Gt : cereg (cenv_shift tau rho)) by apply cereg_shift, G.
  assert (E1 : dsubst (dcomp tau delta) r1 = dsubst (dcomp tau delta) r) by (rewrite !dsubst_dcomp, Er; reflexivity).
  assert (E2 : dsubst (dcomp tau delta) r1' = dsubst (dcomp tau delta) r') by (rewrite !dsubst_dcomp, Er'; reflexivity).
  (* the base's pair against [cb] *)
  assert (Eb : (exists cf, cidp (comp_shift tau (ceval b rho delta)) cf /\ Semantics.sat dvar cf) <->
    Semantics.sat (dcomp tau delta) cb).
  { rewrite (cper_id_end _ _ _ _ _ _ _ Gt (cper_shift _ _ _ _ _ tau G PB)); exact (idpair_end _ _ _ _ _ G'). }
  (* the tube's pair against [ct] *)
  assert (Et : forall x, Semantics.sat (dcomp tau delta) a ->
    (exists cf, cidp (ctube t rho delta tau x) cf /\ Semantics.sat dvar cf) <->
    Semantics.sat (dscons x (dcomp tau delta)) ct).
  { intros x Ha; rewrite (cper_id_end _ _ _ _ _ _ _ Gt (PT tau x Ha)); unfold ctube.
    exact (idpair_end0 _ _ _ _ (cereg_shift _ _ G')). }
  (* along a trivial direction, the tube's pair against the base's *)
  assert (Etb : Semantics.sat (dcomp tau delta) a ->
    (exists cf, cidp (ctube t rho delta tau (dsubst (dcomp tau delta) r)) cf /\ Semantics.sat dvar cf) <->
    (exists cf, cidp (comp_shift tau (ceval b rho delta)) cf /\ Semantics.sat dvar cf)).
  { intros Ha; exact (cper_id_end _ _ _ _ _ _ _ Gt (PTB tau Ha)). }
  unfold id_end; cbn [Semantics.sat]; rewrite CartesianInterval_Conj.Semantics.sat_csubst1, E1, E2.
  split.
  - intros [(E & Hb) | (E & Ha & Ht)].
    + right; split; [exact E | apply Eb, Hb].
    + left; split; [apply Ea, Ha | apply (Et _ Ha), Ht].
  - intros [(Ha & Hc) | (E & Hc)].
    + apply Ea in Ha; apply (Et _ Ha) in Hc.
      destruct (CartesianInterval.Unify.dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r')) eqn:Hr.
      * apply CartesianInterval.Unify.dim_eqb_spec in Hr; left; split; [exact Hr |].
        apply (Etb Ha); rewrite Hr; exact Hc.
      * right; split; [intros Hr'; apply CartesianInterval.Unify.dim_eqb_spec in Hr'; rewrite Hr' in Hr; discriminate Hr |].
        split; [exact Ha | exact Hc].
    + left; split; [exact E | apply Eb, Hc].
Qed.

(** At every stage both read pairs, their cofibrations holding at the
    same stages. *)
Lemma lip_cofs sigma : exists cf cf', cidp (comp_shift sigma L) cf /\ cidp (comp_shift sigma Q) cf' /\
  cof_iff cf cf'.
Proof.
  destruct (id_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G P lip_hw lip_hf) as (cf & X).
  exists cf, (csubst (dcomp (dcomp dvar sigma) delta) (cor (cand a' (csubst1 r1' ct)) (cand (ceq r1 r1') cb))).
  split; [exact X | split; [apply idpair_cidp |]].
  intros s; rewrite (id_end_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P sigma s cf X), idpair_sat_iff.
  apply lip_end.
Qed.

(** The paths are related at the path type, renamed and shifted, at
    every renaming and stage. *)
Lemma lip_paths xi sigma : cper Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)
  (cidpath (cren xi (comp_shift sigma L))) (cidpath (cren xi (comp_shift sigma Q))).
Proof.
  assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (B : cper Y rho D1 (cidpath L) (cidpath Q))
    by exact (cper_r_ccof _ _ _ _ _ _ G (creg_idpath _ (creg_eval _ _ _ G'))
      (ccof_sym _ _ (ccof_eval_idpath _ _ _ _ G')) lip_payload).
  assert (CY : cteq l Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)
                 Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)).
  { destruct (pair_cl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as (R0 & D0).
    destruct (teq_id_inv _ _ _ _ _ _ _ _ _ _ _ _ _ D0) as (RA & RP & DA & DP & _).
    exists (RP xi sigma); exact (DP xi sigma). }
  pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G GE CY B) as PK.
  exact (cper_ext _ _ _ _ _ _ _ GE (comp_eq_sym _ _ (cidpath_ren xi (comp_shift sigma L)))
    (comp_eq_sym _ _ (cidpath_ren xi (comp_shift sigma Q)))
    (creg_idpath _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))))
    (creg_idpath _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G')))) PK).
Qed.

(** So the composition at the identity type is related to [com_id]'s
    pair. *)
Theorem lip_id : cper (TId A a0 a1) rho D1 L Q.
Proof.
  apply (cper_id_intro l A a0 a1 rho D1 L Q G (pair_cl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P)
    (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - (* at each renaming and stage, both read pairs, keeping their heads,
       with cofibrations holding alike and related paths *)
    intros xi sigma.
    destruct (lip_cofs sigma) as (cf & cf' & X & X' & E).
    split; [apply cstab_ren, (cstab_com_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P) |].
    split; [apply cstab_ren, idpair_cstab, G' |].
    left; exists cf, cf'; split; [apply cidp_ren, X | split; [apply cidp_ren, X' |]].
    split; [exact E | exact (lip_paths xi sigma)].
  - (* the path where the pair's cofibration holds, for [com_id]'s pair
       through the left's *)
    intros d xi sigma cf Hd X s r0 Hs.
    destruct Hd as [-> | ->]; [exact (id_left_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P xi sigma cf X s r0 Hs) |].
    assert (GE : cereg (cenv_ren xi (cenv_shift (dcomp s sigma) rho))) by (apply cereg_ren, cereg_shift, G).
    destruct (lip_cofs sigma) as (cf0 & cf1 & X0 & X1 & E).
    rewrite (cidp_unique _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G'))) _ _ X X1) in Hs.
    pose proof (id_left_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P xi sigma cf0 X0 s r0 (proj2 (E s) Hs)) as HL.
    pose proof (cper_path_at _ _ _ _ _ _ _ r0 GE (lip_paths xi (dcomp s sigma))) as HP.
    apply (proj1 (cper_dshift _ _ _ r0 _ _ GE)) in HP.
    exact (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE HP) HL).
  - (* neither reads a neutral *)
    intros d xi sigma tau m A2 a02 a12 rho2 delta2 e Hd He; exfalso.
    destruct Hd as [-> | ->].
    + destruct (lip_cofs sigma) as (cf & _ & X & _).
      exact (cidp_cneut _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G))) _ e X
        (NbeReflectSum.cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G) He)).
    + exact (cidp_cneut _ (proj1 (creg_shift sigma _ (creg_eval _ _ _ G'))) _ e (idpair_cidp _ _ _ _ _)
        (NbeReflectSum.cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G') He)).
Qed.

End Lip.

(** * Examples *)

(** The pair of the cofibration [0 = 0] with the constant path at
    [true] reads a pair whose cofibration is [0 = 0] at the stage. *)
Example idpair_cidp_true E d :
  cidp (ceval (idpair (ceq d0 d0) (plam ttrue)) E d) (csubst (dcomp dvar d) (ceq d0 d0)).
Proof. exact (idpair_cidp0 _ _ _ _). Qed.
