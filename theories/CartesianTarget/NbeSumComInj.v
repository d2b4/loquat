(** A composition at a sum against an injection, in C5's completeness
    model. Under the premises of the Kan predicate at [TSum A B] against
    [TSum A' B'], where the right side's tube and base are injections
    [sinj bp t0] and [sinj bp b0] into the part [bp], the left side's
    base and tube read injections into [bp] too ([lit_hw], [lit_hf]);
    the payload of the left composition is related to the composition
    at the left part under its payloads (NbeSumOutPart.v's
    [cper_sum_out_part]), which the Kan predicate at the parts relates
    to the composition at the right part of [t0] and [b0] renamed past
    the payloads ([lit_payload]), similar to that composition itself
    ([lit_csim]); so the composition at the sum is related to the
    injection of the composition at the part ([lit_sum]), as
    NbeKanSumInj.v's [sum_kan_inj] relates two compositions. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSumInj.v, the payloads
    of two compositions at sums related through the composition at the
    part, and NbeSumPrem.v, the premises at the part. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeModelInstance NbeKanSelf NbeKanSumInj NbeSumOutPart NbeSumPrem
  NbeSumStab NbeSumHead NbeSemSum NbeSimClo NbeCofSumId NbeSemDsubst NbeSemSumrecBranch.

(** * Injections *)

Lemma ccof_eval_sinj bp t rho delta : cereg rho ->
  ccof (ceval (sinj bp t) rho delta) (cinj bp (ceval t rho delta)).
Proof. intros G; destruct bp; [apply ccof_eval_inl, G | apply ccof_eval_inr, G]. Qed.

Lemma ccof_out_sinj bp t rho delta : cereg rho ->
  ccof (cout (ceval (sinj bp t) rho delta)) (ceval t rho delta).
Proof. intros G; pose proof (ccof_out _ _ (ccof_eval_sinj bp t rho delta G)) as H; destruct bp; exact H. Qed.

Lemma cpart_sinj bp t rho delta : cpart bp (ceval (sinj bp t) rho delta).
Proof. apply cpart_iff; exists 1; destruct bp; reflexivity. Qed.

(** * A composition at a sum against an injection *)

Section Lit.

Variables (l : nat) (bp : bool) (A B A' B' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t0 b b0 : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TSum A B) (TSum A' B') rho rho' delta r r1 r' r1' a a' t (sinj bp t0) b (sinj bp b0)).

Let Y := spart bp A B.
Let Y' := spart bp A' B'.
Let D1 := dscons (dsubst delta r') delta.
Let L := ceval (com (TSum A B) r r' a t b) rho delta.
Let R := ceval (com Y' r1 r1' a' t0 b0) rho' delta.
Let Ep := part_env b t rho delta.
Let Ep' := part_env (sinj bp b0) (sinj bp t0) rho' delta.

Hypotheses
  (K : forall sigma, ckan_at l (part_ty (dcomp sigma delta) Y) (part_ty (dcomp sigma delta) Y)
    (part_env b t (cenv_shift sigma rho) (dcomp sigma delta))
    (part_env b t (cenv_shift sigma rho) (dcomp sigma delta)) dvar)
  (K1 : ckan_at l (part_ty delta Y) (part_ty delta Y') Ep Ep' dvar).

(** The left side's base and tube read injections into [bp], as the
    right side's do. *)
Lemma lit_hw : cpart bp (ceval b rho delta).
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  exact (proj1 (cper_sum_part bp _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G PB) (cpart_sinj _ _ _ _))).
Qed.

Lemma lit_hf sigma x : Semantics.sat (dcomp sigma delta) a -> cpart bp (ctube t rho delta sigma x).
Proof.
  intros Hs; destruct P as (_ & _ & _ & _ & _ & PT & _).
  exact (proj1 (cper_sum_part bp _ _ _ _ _ _ (cereg_shift _ _ G) (cper_sym _ _ _ _ _ (cereg_shift _ _ G)
    (PT sigma x Hs)) (cpart_sinj _ _ _ _))).
Qed.

(** The left side's premises with itself. *)
Let Pll := ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P).

(** The composition at the part under [Ep'], at the identity stage, is
    the composition at the part renamed past the payloads. *)
Lemma lit_csim : csim (ceval (tm_ren (fun k => S (S k)) (tm_dsubst delta (com Y' r1 r1' a' t0 b0))) Ep' dvar) R.
Proof.
  apply csim_eval; intros m; exists (fun k => S (S k)), delta.
  split; [reflexivity | split; [apply dcomp_id_l | intros k; apply vsim_refl]].
Qed.

(** The payload of the composition at the sum is related to the
    composition at the part. *)
Lemma lit_payload : cper Y rho D1 (cout L) R.
Proof.
  assert (GE : cereg Ep) by (apply cereg_part_env, G).
  assert (GE' : cereg Ep') by (apply cereg_part_env, G').
  pose proof (cper_sum_out_part l bp A B A B rho rho delta r r r' r' a a t t b b G G Pll lit_hw lit_hf K) as O1.
  pose proof P as (P1 & P2 & P3 & _ & PB & PT & _).
  assert (E5 : cper (part_ty delta Y) Ep (dscons (dsubst dvar (dsubst delta r)) dvar)
     (ceval (var 0) Ep dvar) (ceval (tm_ren (fun k => S (S k)) (tm_dsubst delta b0)) Ep' dvar)).
  { destruct (cper_sum_part bp _ _ _ _ _ _ G PB lit_hw) as (_ & H).
    apply (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_out_sinj _ _ _ _ G')) in H.
    assert (G0 : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
    pose proof (proj2 (part_cper_iff _ _ _ _ _ dvar _ _ _ (creg_part_b b rho delta G) (creg_part_t t rho delta G) G)
      (cper_eenv _ _ _ _ _ _ _ G G0 (ceenv_sym _ _ (ceenv_shift_dvar _ G))
        (seq_sym _ _ (seq_dvar_cons _ delta)) H)) as H1.
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _)) in H1.
    rewrite dsubst_id.
    apply (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE))) in H1.
    refine (cper_csim _ _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (creg_eval _ _ _ GE') (csim_refl _) _ H1).
    apply csim_eval; intros m; exists (fun k => S (S k)), delta.
    split; [reflexivity | split; [apply dcomp_id_l | intros k; apply vsim_refl]]. }
  assert (E6 : forall sigma x, Semantics.sat (dcomp sigma dvar) (csubst delta a) ->
    cper (part_ty delta Y) (cenv_shift sigma Ep) (dscons x (dcomp sigma dvar))
      (ctube (papp (var 1) (dvar 0)) Ep dvar sigma x)
      (ctube (tm_ren (fun k => S (S k)) (tm_dsubst (dup delta) t0)) Ep' dvar sigma x)).
  { intros sigma x Hs; apply (proj1 (sp_sat delta sigma a)) in Hs.
    assert (GS : cereg (cenv_shift sigma Ep)) by (apply cereg_shift, GE).
    assert (GS' : cereg (cenv_shift sigma Ep')) by (apply cereg_shift, GE').
    destruct (cper_sum_part bp _ _ _ _ _ _ (cereg_shift _ _ G) (PT sigma x Hs) (lit_hf sigma x Hs)) as (_ & H).
    unfold ctube at 2 in H.
    apply (cper_r_ccof _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G'))
      (ccof_out_sinj _ _ _ _ (cereg_shift _ _ G'))) in H.
    apply (proj2 (part_cper_iff _ _ _ _ _ _ _ _ _ (creg_part_b b rho delta G) (creg_part_t t rho delta G) G)) in H.
    apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (part_tube_cof _ _ _ _ _ _ G)) in H.
    refine (cper_csim _ _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (creg_eval _ _ _ GS') (csim_refl _) _ H).
    unfold ctube; apply csim_eval; intros m; exists (fun k => S (S k)), (dup delta).
    split; [reflexivity | split; [apply seq_part | intros k; apply vsim_refl]]. }
  pose proof (sp_tube_base l bp A B A B rho rho delta r r r' r' a a t t b b G Pll lit_hf) as E7.
  pose proof (sp_line l bp A B A' B' rho rho' delta r r1 r' r1' a a' t (sinj bp t0) b (sinj bp b0) G G' P) as E4.
  assert (E3 : forall sigma, Semantics.sat (dcomp sigma dvar) (csubst delta a) <->
    Semantics.sat (dcomp sigma dvar) (csubst delta a')) by (intros sigma; rewrite !sp_sat; exact (P3 sigma)).
  assert (E1 : dsubst dvar (dsubst delta r) = dsubst dvar (dsubst delta r1)) by (rewrite !dsubst_id; exact P1).
  assert (E2 : dsubst dvar (dsubst delta r') = dsubst dvar (dsubst delta r1')) by (rewrite !dsubst_id; exact P2).
  pose proof (proj1 (K1 _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7)) as C.
  rewrite dsubst_id in C.
  apply (cper_eenv _ _ _ _ _ _ _ GE (cereg_shift _ _ GE) (ceenv_sym _ _ (ceenv_shift_dvar _ GE))
    (seq_sym _ _ (seq_dvar_cons _ _))) in C.
  apply (part_cper_iff _ _ _ _ _ dvar _ _ _ (creg_part_b b rho delta G) (creg_part_t t rho delta G) G) in C.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) (seq_dvar_cons _ _)) in C.
  destruct (cper_reg _ _ _ _ _ O1) as (_ & R0).
  exact (cper_trans _ _ _ _ _ _ G O1 (cper_csim_r _ _ _ _ _ _ _ G R0 (creg_eval _ _ _ G') (csim_refl _) lit_csim C)).
Qed.

(** So the composition at the sum is related to the injection of the
    composition at the part. *)
Theorem lit_sum : cper (TSum A B) rho D1 L (cinj bp R).
Proof.
  assert (CL : cteq l (TSum A B) rho D1 (TSum A B) rho D1)
    by exact (cteq_refl _ _ _ _ _ _ _ G G'
      (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P)).
  assert (RR : creg R) by apply creg_eval, G'.
  apply (cper_sum_intro l A B rho D1 L (cinj bp R) G CL (creg_eval _ _ _ G) (creg_inj bp R RR)).
  - intros xi sigma.
    assert (GE : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
    assert (CY : cteq l Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)
                   Y (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma D1)).
    { destruct CL as (R0 & D0); destruct (teq_sum_part _ _ bp _ _ _ _ _ _ _ _ _ D0) as (RX & DX).
      exists (RX xi sigma); exact (DX xi sigma). }
    pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G GE CY lit_payload) as PK.
    apply (cper_ext _ _ _ _ _ _ _ GE (comp_eq_sym _ _ (cout_ren xi (comp_shift sigma L)))
      (comp_eq_refl _)
      (creg_out _ (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))))
      (creg_ren _ _ (creg_shift _ _ RR))) in PK.
    pose proof (cpart_ren bp xi _ (inj_reads _ bp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G P lit_hw lit_hf)) as H1.
    assert (S : forall x, cstab (cren xi (comp_shift sigma (cinj bp x)))).
    { intros x s; destruct bp; (split; [| split]);
        [intros _; exists 0; reflexivity | intros (m & H); discriminate H | intros cf (m & p & H); discriminate H
        | intros (m & H); discriminate H | intros _; exists 0; reflexivity | intros cf (m & p & H); discriminate H]. }
    split; [apply cstab_ren, (cstab_com_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P) | split; [apply S |]].
    unfold Y in PK; destruct bp; [left | right; left];
      (split; [exact H1 | split; [exists 0; reflexivity | exact PK]]).
  - intros d xi sigma tau m A2 B2 rho2 delta2 e Hd He e' Ne; exfalso.
    destruct Hd as [-> | ->].
    + exact (cpart_cneut bp _ e (proj1 (creg_shift sigma _ (creg_eval _ _ _ G)))
        (inj_reads _ bp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G P lit_hw lit_hf)
        (cneut_shift_at _ _ _ _ _ _ _ (creg_eval _ _ _ G) He)).
    + destruct bp; discriminate He.
Qed.

End Lit.

(** * Examples *)

(** An injection reads an injection into its part. *)
Example cpart_tinl t rho delta : cpart true (ceval (tinl t) rho delta).
Proof. exact (cpart_sinj true t rho delta). Qed.
