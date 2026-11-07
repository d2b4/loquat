(** The case of pairs in C4's checker, under no cofibration hypotheses
    or absurd ones. Under none, a pair is checked against a closure by
    reading the closure back: when its normal type is a Σ type, the
    types related to it are Σ types, and a search over fuels finds
    one at which the closure unfolds to a Σ closure (CheckerFormer.v's
    [read_sigma]); the first component is checked against its domain,
    and the second against its family at the first component's value in
    the context's environment, which is related to the family's
    instance at the first component ([crel_sigma_fst]). When the normal
    type is not a Σ type, no type related to it is a Σ type, and the
    pair has none of them (TermInversion.v). Under absurd hypotheses
    every type is equal to every other, and the components are checked
    at the booleans. Part (e3d3b3b) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerIntro.v
    (CartesianCircle), its [check_pair], whose Σ head is read off the
    syntax by [whd] and whose second component is checked at the
    family's syntactic instance, here at a closure; and CheckerLam.v,
    whose case of [λ] reads its Π head the same way.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import SubstOrder NbeRenLaws NbeSemComplete NbeSemMotive GluingParts
  Presupposition TermInversion CheckerCtx CheckerHead CheckerParts CheckerCtxCof CheckerCases CheckerSyn
  CheckerBool CheckerFormer.
Import ListNotations.

(** * The family at the first component *)

(** A closure related to a type equal to [Σ X Y], unfolded at a fuel to
    a Σ closure: its family, at the value of a term of [X] in the
    environment of the context's closures, is related to [Y]'s instance
    at that term. *)
Theorem crel_sigma_fst Gamma D T X Y A rho delta m A' B' rho' delta' u : crel_ctx Gamma D ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TSigma X Y) T ->
  cwhd m A rho delta = (TSigma A' B', rho', delta') -> has_ty [] Gamma u X ->
  crel_ty Gamma (ty_subst1 u Y) (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta').
Proof.
  intros HD HC E Ew Hu.
  pose proof (crel_cwhd _ _ _ _ _ _ m HC E (fun _ _ => I)) as Hc; rewrite Ew in Hc; destruct Hc as (Gr' & l & Hz).
  pose proof (cereg_senv_reg _ (crel_ctx_reg _ _ HD)) as GD.
  destruct (wf_sigma_inv _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as [_ WY].
  pose proof (cereg_ccons _ _ (creg_eval u _ dvar (GD (fun k => k))) Gr') as GI.
  split; [exact GI |].
  pose proof (proj1 (csem_of_wf _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E)))) as HG.
  destruct (csem_motive _ _ _ _ _ (csem_of_wf _ _ WY)) as (lM & M); exists (max lM l); intros zeta.
  set (E0 := cenv_ctx Gamma zeta); pose proof (cereg_cenv_ctx Gamma zeta) as G0.
  pose proof (cereg_ren zeta _ Gr') as G1; pose proof (crel_has _ _ _ _ Hu HD zeta) as Ha.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG (Instances.sat_nil dvar)) G0 (GD zeta)
    (csub_senv _ _ HD zeta)) as El.
  pose proof (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G0 G1 (Hz zeta)) _ _ Ha) as Hf.
  assert (Ha0 : cper (ty_subst var X) E0 dvar (ceval u E0 dvar) (ceval u E0 dvar))
    by (rewrite ty_subst_id; exact (cper_refl _ _ _ _ _ G0 Ha)).
  pose proof (M _ _ _ _ _ _ _ (Instances.sat_nil dvar) G0 G0 El Ha0) as Mo.
  rewrite <- ty_subst1_up, !ty_subst_up_var in Mo.
  assert (Ee : ceenv (ccons (ceval u (senv D zeta) dvar) (cenv_ren zeta rho'))
    (cenv_ren zeta (ccons (ceval u (senv D (fun k => k)) dvar) rho'))).
  { intros [| k]; [| apply comp_eq_refl]; apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_ren_eval |].
    exact (comp_eq_eval _ _ _ _ _ (senv_ren _ _ HD zeta (fun k => k)) (seq_refl _)). }
  pose proof (cereg_ccons _ _ (creg_eval u E0 dvar G0) G0) as Ga.
  pose proof (cereg_ccons _ _ (creg_eval u _ dvar (GD zeta)) G1) as Ga'.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 Ga' G0 (cereg_ren _ _ GI) (fun k => comp_eq_refl _) (seq_refl _) Ee
    (seq_refl _) _).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G0 Ga Ga'
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) (cteq_sym _ _ _ _ _ _ _ Ga G0 Mo))
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) Hf)).
Qed.

(** The same under no hypotheses, for the checker: the domain is
    related to [X], and the family at each term of [X] to [Y]'s
    instance at it. *)
Theorem pair_parts D A rho delta Gamma T m A' B' rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X Y, ty_eq [] Gamma T (TSigma X Y)) ->
  cwhd m A rho delta = (TSigma A' B', rho', delta') ->
  exists X Y, ty_eq [] Gamma T (TSigma X Y) /\ ty_of [] Gamma (A', rho', delta') X /\
    forall u, has_ty [] Gamma u X ->
      ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') (ty_subst1 u Y).
Proof.
  intros (HG & HD) (WT & HT) (X & Y & E) Ew; exists X, Y; split; [exact E |].
  pose proof (crel_ty_of_cof_nil _ _ _ HT) as HC.
  destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
  split; [split; [exact WX |] |].
  - exact (crel_ty_cof_nil _ _ _ (proj1 (crel_sigma_at _ _ _ _ _ _ _ _ _ _ _ _ HC (TE_sym _ _ _ _ E) Ew))).
  - intros u Hu; split; [exact (wf_ty_subst1 _ _ _ _ _ HG WY Hu) |].
    exact (crel_ty_cof_nil _ _ _
      (crel_sigma_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_of_cof_nil _ _ HD) HC (TE_sym _ _ _ _ E) Ew Hu)).
Qed.

(** * Pairs *)

(** Under no hypotheses, by the closure's reading and its Σ head. *)
Definition check_pair_nil u v : checks [] u -> checks [] v -> checks [] (pair u v).
Proof.
  intros cu cv D [[A rho] delta] Ex.
  destruct (read_sigma _ _ _ _ Ex) as [[[[[A' B'] rho'] delta'] [Ew Hs]] | Hn];
    [| right; intros Gamma T HG HT (X0 & (A0 & B0 & -> & _) & E)%has_ty_inv; exact (Hn _ _ HG HT _ _ E)].
  assert (Ex1 : exists Gamma X, ctx_of [] D Gamma /\ ty_of [] Gamma (A', rho', delta') X).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & _ & _ & H1 & _).
    exists Gamma, X; exact (conj HG H1). }
  destruct (cu _ _ Ex1) as [Hu | Nu];
    [| right; intros Gamma T HG HT Hp; destruct Ew as (m & Ew);
       destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & Y & E & H1 & _);
       exact (Nu _ _ HG H1 (proj1 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp E))))].
  assert (Ex2 : exists Gamma Z, ctx_of [] D Gamma /\
    ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') Z).
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & Y & _ & H1 & H2).
    exists Gamma, (ty_subst1 u Y); exact (conj HG (H2 _ (Hu _ _ HG H1))). }
  destruct (cv _ _ Ex2) as [Hv | Nv]; [left | right]; intros Gamma T HG HT; destruct Ew as (m & Ew);
    destruct (pair_parts _ _ _ _ _ _ _ _ _ _ _ HG HT (Hs _ _ HG HT) Ew) as (X & Y & E & H1 & H2);
    pose proof (Hu _ _ HG H1) as Hu'.
  - destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
    exact (T_conv _ _ _ _ _ (T_pair _ _ _ _ _ _ WX WY Hu' (Hv _ _ HG (H2 _ Hu'))) (TE_sym _ _ _ _ E)).
  - intros Hp; exact (Nv _ _ HG (H2 _ Hu') (proj2 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp E)))).
Defined. (* computes: a decider, run by reduction *)

(** Under absurd hypotheses, at the booleans and the booleans. *)
Definition check_pair_absurd phi u v : entails phi cbot -> checks phi u -> checks phi v -> checks phi (pair u v).
Proof.
  intros Hb cu cv D C Ex.
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  pose (WS := fun Gamma (HG : ctx_of phi D Gamma) =>
    W_sigma _ _ _ _ (WB _ HG) (W_bool _ _ (C_cons _ _ _ (proj1 HG) (WB _ HG)))).
  assert (Ex0 : exists Gamma, ctx_of phi D Gamma) by (destruct Ex as (Gamma & _ & HG & _); exists Gamma; exact HG).
  destruct (cu _ _ (ex_ty_of_syn _ _ _ Ex0 WB)) as [Hu | Nu];
    [| right; intros Gamma T HG (WT & _) Hp; apply (Nu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)));
       exact (proj1 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp (TE_absurd _ _ _ _ Hb WT (WS _ HG)))))].
  destruct (cv _ _ (ex_ty_of_syn _ _ _ Ex0 WB)) as [Hv | Nv]; [left | right]; intros Gamma T HG (WT & _).
  - pose proof (T_pair _ _ _ _ _ _ (WB _ HG) (W_bool _ _ (C_cons _ _ _ (proj1 HG) (WB _ HG)))
      (Hu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG))) (Hv _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)))) as Hp.
    exact (T_conv _ _ _ _ _ Hp (TE_absurd _ _ _ _ Hb (WS _ HG) WT)).
  - intros Hp; apply (Nv _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG))).
    exact (proj2 (pair_inv_cof _ _ _ _ _ _ (T_conv _ _ _ _ _ Hp (TE_absurd _ _ _ _ Hb WT (WS _ HG))))).
Defined. (* computes: a decider, run by reduction *)

(** A pair checked under no hypotheses or absurd ones. *)
Definition check_pair phi u v : phi = [] \/ entails phi cbot -> checks phi u -> checks phi v ->
  checks phi (pair u v).
Proof.
  intros Hf cu cv; destruct (entails_dec phi cbot) as [Hb | Nb]; [exact (check_pair_absurd _ _ _ Hb cu cv) |].
  destruct phi as [| c phi']; [exact (check_pair_nil _ _ cu cv) |].
  exfalso; destruct Hf as [E | Hb]; [discriminate | exact (Nb Hb)].
Defined. (* computes: a decider, run by reduction *)
