(** The Kan clause at the lift of a code in C4's completeness model
    (C4's Norm, part (n3d8h3d2), docs/plans/c4-norm.md). [clift a] is no
    canonical code: where [a] reads a code of [A], it reads one of
    [ty_lift A] (NbeLiftReadings.v). So the clause at [clift a], at the
    level above, follows from [a]'s clause, which the relation at [TU l]
    holds ([urel], NbePer.v), and needs no induction on the type.

    The abstraction of [ty_lift A] is that of [A] ([ty_abs_lift]), under
    an environment whose slots hold the lifted parts; both environments
    relate the same values, by NbePerLift.v's [teq_lift_l]. A composition
    under the lifted environment is compared with the right side through
    one under the plain environment, with its base and tube in the first
    two slots: [a]'s clause relates that composition to every right side,
    both the lifted composition and the right side's own, so symmetry and
    transitivity relate those two. A right side equal at the level above
    is equal at [l], by NbeKanLineEl.v's [ckan_at_lower].

    Source: Written here, after NbeKanCodePi.v's [ucl_code] and
    NbeElPrem.v's [el_tube_cof]; C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCodePath,
    CartesianUniverses.NbeKanLineEl, CartesianUniverses.NbeSemClift,
    CartesianUniverses.NbeKanSame, CartesianUniverses.NbeAbsSlots,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeSlotCof, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeElPrem, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanCodePath.
From Loquat.CartesianUniverses Require Import NbeKanLineEl NbeSemClift NbeKanSame NbeAbsSlots NbeSemDsubst
  NbeSemPath NbeSlotCof NbeRenLaws NbeShiftLaws NbeElPrem.
Import ListNotations.

(** * The abstraction of a lift *)

Lemma ty_parts_lift_length A : forall ctx, length (ty_parts ctx (ty_lift A)) = length (ty_parts ctx A).
Proof.
  induction A as [| B1 IH1 B2 IH2 | B1 IH1 B2 IH2 | B1 IH1 b0 b1 | a T IH1 f B IH2 | | j | t]; intros ctx;
    cbn [ty_lift ty_parts]; rewrite ?length_app; cbn [length]; rewrite ?IH1, ?IH2; reflexivity.
Qed.

Lemma ty_abs_lift A : forall ctx j, ty_abs ctx j (ty_lift A) = ty_abs ctx j A.
Proof.
  induction A as [| B1 IH1 B2 IH2 | B1 IH1 B2 IH2 | B1 IH1 b0 b1 | a T IH1 f B IH2 | | j | t]; intros ctx k;
    cbn [ty_lift ty_abs]; rewrite ?IH1, ?IH2, ?ty_parts_lift_length; reflexivity.
Qed.

(** * The two environments of the abstraction *)

Section Lifted.

Variables (l : nat) (A : ty) (R : cenv).
Hypotheses (GR : cereg R)
  (HS : forall sigma x, tself l A (cenv_shift (dscons x sigma) R) (dscons x sigma)).

Let X := ty_abs [] 2 A.

Section Envs.

Variables (u v u0 v0 : comp).
Hypotheses (Ru : creg u) (Rv : creg v) (Ru0 : creg u0) (Rv0 : creg v0).

Let E0 := abs_env u0 v0 (ty_parts [] A) R.
Let E1 := abs_env u v (ty_parts [] (ty_lift A)) R.

Let G0 : cereg E0.
Proof. exact (cereg_abs_env _ _ _ _ Ru0 Rv0 GR). Qed.

Let G1 : cereg E1.
Proof. exact (cereg_abs_env _ _ _ _ Ru Rv GR). Qed.

(** At every point of the line, the abstraction under the plain
    environment is equal to itself under the lifted one. *)
Lemma teq_abs_lift sigma x : exists R0,
  teq l X (cenv_shift sigma E0) (dscons x (dcomp sigma dvar)) X (cenv_shift sigma E1) (dscons x (dcomp sigma dvar)) R0.
Proof.
  destruct (HS sigma x) as (R0 & D); exists R0.
  assert (G : cereg (cenv_shift (dscons x sigma) R)) by (apply cereg_shift, GR).
  assert (GS0 : cereg (cenv_shift sigma E0)) by (apply cereg_shift, G0).
  assert (GS1 : cereg (cenv_shift sigma E1)) by (apply cereg_shift, G1).
  pose proof (teq_abs _ _ _ _ _ _ _ _ (teq_lift_l _ _ _ _ _ _ _ _ D G G) G G _ _ GS1
    (cabs_com_el (ty_lift A) R u v GR Ru Rv sigma x)) as D1.
  rewrite ty_abs_lift in D1.
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D1 (cereg_mono _ GS1) (cereg_mono _ G))) as D2.
  pose proof (teq_abs _ _ _ _ _ _ _ _ D2 G GS1 _ _ GS0 (cabs_com_el A R u0 v0 GR Ru0 Rv0 sigma x)) as D3.
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D3 GS0 GS1) _ _ _ _ GS0 GS1 (ceenv_refl _)
    (seq_sym _ _ (seq_cons_id sigma x)) (ceenv_refl _) (seq_sym _ _ (seq_cons_id sigma x))).
Qed.

Lemma cper_abs_lift sigma x c c' :
  cper X (cenv_shift sigma E0) (dscons x (dcomp sigma dvar)) c c' <->
  cper X (cenv_shift sigma E1) (dscons x (dcomp sigma dvar)) c c'.
Proof.
  destruct (teq_abs_lift sigma x) as (R0 & D).
  assert (GS0 : cereg (cenv_shift sigma E0)) by (apply cereg_shift, G0).
  assert (GS1 : cereg (cenv_shift sigma E1)) by (apply cereg_shift, G1).
  rewrite (cper_iff _ _ _ _ _ _ _ _ c c' GS0 GS1 D).
  rewrite (cper_iff _ _ _ _ _ _ _ _ c c' GS1 GS0 (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ GS0) (cereg_mono _ GS1)))).
  reflexivity.
Qed.

Lemma cper_abs_lift0 y c c' : cper X E0 (dscons y dvar) c c' <-> cper X E1 (dscons y dvar) c c'.
Proof.
  assert (GS0 : cereg (cenv_shift dvar E0)) by (apply cereg_shift, G0).
  assert (GS1 : cereg (cenv_shift dvar E1)) by (apply cereg_shift, G1).
  split; intros H.
  - apply (cper_eenv _ _ _ _ _ _ _ GS1 G1 (ceenv_shift_dvar _ G1) (seq_dvar_cons _ _)), cper_abs_lift.
    exact (cper_eenv _ _ _ _ _ _ _ G0 GS0 (ceenv_sym _ _ (ceenv_shift_dvar _ G0)) (seq_sym _ _ (seq_dvar_cons _ _)) H).
  - apply (cper_eenv _ _ _ _ _ _ _ GS0 G0 (ceenv_shift_dvar _ G0) (seq_dvar_cons _ _)), cper_abs_lift.
    exact (cper_eenv _ _ _ _ _ _ _ G1 GS1 (ceenv_sym _ _ (ceenv_shift_dvar _ G1)) (seq_sym _ _ (seq_dvar_cons _ _)) H).
Qed.

End Envs.

(** * The predicate *)

(** The composition under the lifted environment is related to every
    right side's, through the composition under the plain environment
    that holds its base and tube. *)
Theorem ckan_at_abs_lift u v A' rho' : creg u -> creg v -> cereg rho' ->
  (forall u0 v0 A0 rho0, creg u0 -> creg v0 -> cereg rho0 ->
     ckan_at l X A0 (abs_env u0 v0 (ty_parts [] A) R) rho0 dvar) ->
  ckan_at l X A' (abs_env u v (ty_parts [] (ty_lift A)) R) rho' dvar.
Proof.
  intros Ru Rv G' P r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  set (E1 := abs_env u v (ty_parts [] (ty_lift A)) R) in *.
  assert (G1 : cereg E1) by exact (cereg_abs_env _ _ _ _ Ru Rv GR).
  assert (GD : cereg (cenv_shift dshift E1)) by (apply cereg_shift, G1).
  set (u3 := ceval b E1 dvar).
  set (v3 := cvtube (ceval t (cenv_shift dshift E1) (dup dvar))).
  assert (Ru3 : creg u3) by exact (creg_eval _ _ _ G1).
  assert (Rv3 : creg v3) by exact (creg_cvtube _ (creg_eval _ _ _ GD)).
  set (E0 := abs_env u3 v3 (ty_parts [] A) R).
  assert (G0 : cereg E0) by exact (cereg_abs_env _ _ _ _ Ru3 Rv3 GR).
  set (t3 := papp (var 1) (dvar 0)).
  assert (Is : forall sigma x c c', cper X (cenv_shift sigma E0) (dscons x (dcomp sigma dvar)) c c' <->
                 cper X (cenv_shift sigma E1) (dscons x (dcomp sigma dvar)) c c')
    by exact (cper_abs_lift u v u3 v3 Ru Rv Ru3 Rv3).
  assert (I0 : forall y c c', cper X E0 (dscons y dvar) c c' <-> cper X E1 (dscons y dvar) c c')
    by exact (cper_abs_lift0 u v u3 v3 Ru Rv Ru3 Rv3).
  (* The tube under the plain environment, read at a point. *)
  assert (Tc : forall sigma x, ccof (ctube t E1 dvar sigma x) (ctube t3 E0 dvar sigma x)).
  { intros sigma x.
    assert (GS : cereg (cenv_shift sigma E0)) by (apply cereg_shift, G0).
    apply ccof_sym; unfold ctube, t3.
    apply (ccof_trans _ _ _ (ccof_eval_papp _ _ _ _ GS)); cbn [dsubst dscons].
    apply (ccof_trans _ (cpapp (comp_shift sigma v3) x)).
    { apply ccof_papp; [apply creg_eval, GS | apply creg_shift, Rv3 | apply (ccof_var 1 _ _ GS)]. }
    apply (ccof_trans _ _ _ (ccof_papp_vtube _ _ _ (creg_eval _ _ _ GD))).
    apply ccof_comp_eq, (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GD)), comp_eq_eval.
    - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G1) (ceenv_shift_seq _ _ _ G1 (dshift_seq x sigma))).
    - exact (seq_sim_cons _ _ _ _ (seq_refl _)). }
  assert (Rt : forall sigma x, creg (ctube t3 E0 dvar sigma x))
    by (intros sigma x; exact (creg_eval _ _ _ (cereg_shift _ _ G0))).
  assert (Rv0 : creg (ceval (var 0) E0 dvar)) by exact (creg_eval _ _ _ G0).
  assert (C0 : ccof u3 (ceval (var 0) E0 dvar)) by exact (ccof_sym _ _ (ccof_var 0 E0 dvar G0)).
  (* The premises at the plain environment. *)
  assert (T0 : forall sigma x c, cper X (cenv_shift sigma E1) (dscons x (dcomp sigma dvar))
                 (ctube t E1 dvar sigma x) c ->
                 cper X (cenv_shift sigma E0) (dscons x (dcomp sigma dvar)) (ctube t3 E0 dvar sigma x) c)
    by (intros sigma x c H; exact (cper_l_ccof _ _ _ _ _ _ (cereg_shift _ _ G0) (Rt sigma x) (Tc sigma x) (proj2 (Is _ _ _ _) H))).
  assert (TB : forall sigma, Semantics.sat (dcomp sigma dvar) a ->
     cper X (cenv_shift sigma E0) (dscons (dsubst (dcomp sigma dvar) r) (dcomp sigma dvar))
       (ctube t3 E0 dvar sigma (dsubst (dcomp sigma dvar) r))
       (comp_shift sigma (ceval (var 0) E0 dvar))).
  { intros sigma Hs.
    refine (cper_r_ccof _ _ _ _ _ _ (cereg_shift _ _ G0) (creg_shift _ _ Rv0) (ccof_shift _ _ _ C0) _).
    exact (T0 _ _ _ (Htb sigma Hs)). }
  assert (Line : forall sigma x, cteq l X (cenv_shift sigma E0) (dscons x (dcomp sigma dvar))
                   X (cenv_shift sigma E1) (dscons x (dcomp sigma dvar)))
    by exact (teq_abs_lift u v u3 v3 Ru Rv Ru3 Rv3).
  assert (Line' : forall sigma x, cteq l X (cenv_shift sigma E0) (dscons x (dcomp sigma dvar))
                    A' (cenv_shift sigma rho') (dscons x (dcomp sigma dvar))).
  { intros sigma x; destruct (Line sigma x) as (R0 & D0), (HA sigma x) as (R1 & D1); exists R0.
    exact (teq_trans_lvl _ _ _ _ _ _ _ _ D0 (cereg_mono _ (cereg_shift _ _ G0)) (cereg_mono _ (cereg_shift _ _ G1))
      _ _ _ _ D1 (cereg_mono _ (cereg_shift _ _ G'))). }
  destruct (P u3 v3 X E1 Ru3 Rv3 G1 r r r' r' a a t3 t (var 0) b eq_refl eq_refl (fun _ => iff_refl _) Line
              (cper_l_ccof _ _ _ _ _ _ G0 Rv0 C0 (proj2 (I0 _ _ _) (cper_refl _ _ _ _ _ G1 Hb)))
              (fun sigma x Hs => T0 _ _ _ (cper_refl _ _ _ _ _ (cereg_shift _ _ G1) (Ht sigma x Hs))) TB)
    as (K1 & _ & _).
  destruct (P u3 v3 A' rho' Ru3 Rv3 G' r r1 r' r1' a a' t3 t' (var 0) b' Er Er' Ea Line'
              (cper_l_ccof _ _ _ _ _ _ G0 Rv0 C0 (proj2 (I0 _ _ _) Hb))
              (fun sigma x Hs => T0 _ _ _ (Ht sigma x Hs)) TB)
    as (K2 & K3 & K4).
  assert (M : forall c, cper X E0 (dscons (dsubst dvar r') dvar) (ceval (com X r r' a t3 (var 0)) E0 dvar) c ->
                cper X E1 (dscons (dsubst dvar r') dvar) (ceval (com X r r' a t b) E1 dvar) c).
  { intros c H; apply I0; exact (cper_trans _ _ _ _ _ _ G0 (cper_sym _ _ _ _ _ G0 K1) H). }
  split; [exact (M _ K2) | split; [intros Hs; exact (M _ (K3 Hs)) | intros Hr; exact (M _ (K4 Hr))]].
Qed.

End Lifted.

(** The predicate at the abstraction of a lift, at any level where the
    right side is equal: lowered to [l], where the code's clause holds. *)
Corollary ckan_at_lift_any k l A R u v A' rho' : cereg R -> creg u -> creg v -> cereg rho' ->
  (forall sigma x, tself l A (cenv_shift (dscons x sigma) R) (dscons x sigma)) ->
  (forall u0 v0 A0 rho0, creg u0 -> creg v0 -> cereg rho0 ->
     ckan_at l (ty_abs [] 2 A) A0 (abs_env u0 v0 (ty_parts [] A) R) rho0 dvar) ->
  ckan_at k (ty_abs [] 2 (ty_lift A)) A' (abs_env u v (ty_parts [] (ty_lift A)) R) rho' dvar.
Proof.
  intros GR Ru Rv G' HS P; rewrite ty_abs_lift.
  assert (G1 : cereg (abs_env u v (ty_parts [] (ty_lift A)) R)) by exact (cereg_abs_env _ _ _ _ Ru Rv GR).
  apply (ckan_at_lower k l _ _ _ _ _ G1 G').
  - intros sigma x; destruct (teq_abs_lift l A R GR HS u v u v Ru Rv Ru Rv sigma x) as (R0 & D).
    exact (tself_r _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_abs_env _ _ _ _ Ru Rv GR)) (cereg_shift _ _ G1) D).
  - exact (ckan_at_abs_lift l A R GR HS u v A' rho' Ru Rv G' P).
Qed.

(** * The clause *)

Section Clause.

Variables (l : nat) (t : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho) (N : unat (teq l) (ceval t rho delta)) (K : ukel (teq l) (ceval t rho delta)).

Let c := ceval t rho delta.
Let Cc : creg c.
Proof. exact (creg_eval _ _ _ G). Qed.

(** Where [t] reads a code at the identity stage, its decoding is equal
    to itself at every point: the code persists there, as a code or a
    neutral code, and [unat] relates it to what it reads there. *)
Lemma tself_code A0 d : ccode c dvar A0 d -> forall sigma x,
  tself l (ty_dsubst d A0) (cenv_shift (dscons x sigma) (ccode_env c dvar)) (dscons x sigma).
Proof.
  intros Hc sigma x; set (tau := dscons x sigma).
  assert (GR : cereg (ccode_env c dvar)) by exact (cereg_code _ _ Cc).
  assert (GS : cereg (cenv_shift tau (ccode_env c dvar))) by (apply cereg_shift, GR).
  assert (GI : cereg (cenv_ren (fun n => n) (cenv_shift tau (ccode_env c dvar)))) by (apply cereg_ren, GS).
  assert (Hself : tself l A0 (cenv_ren (fun n => n) (cenv_shift tau (ccode_env c dvar))) (dcomp tau d)).
  { destruct N as (N1 & N2 & N3 & _).
    destruct (N1 _ _ _ Hc tau) as [(A3 & d3 & Hc3) | (e & He)].
    - destruct (N2 (fun n => n) _ _ _ _ _ _ Hc Hc3) as (R0 & D).
      refine (tself_r _ _ _ _ _ _ _ _ _ GI D).
      apply cereg_ren, cereg_code, Cc.
    - destruct (N3 (fun n => n) _ _ _ _ _ Hc He) as (R0 & D).
      refine (tself_r _ _ _ _ _ _ _ _ _ GI D).
      exact (fun _ => creg_ren _ _ (creg_shift _ _ Cc)). }
  destruct Hself as (R0 & D); exists R0.
  pose proof (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D GI GI) _ _ _ _ GS GS (ceenv_ren_id _) (seq_refl _) (ceenv_ren_id _) (seq_refl _)) as D1.
  exact (teq_dsubst_l _ _ _ _ _ _ _ _ _ GS GS (teq_dsubst_r _ _ _ _ _ _ _ _ _ GS GS D1)).
Qed.

Theorem ucl_clift : ucl (teq (S l)) (ceval (clift t) rho delta).
Proof.
  intros A1 d1 Hc A2 r2 d2 Hs u v A' r' Ru Rv G'.
  destruct (ccode_lift_l t rho delta G _ _ _ Hc) as (A0 & d & -> & Hc0 & Q).
  assert (GR : cereg (ccode_env c dvar)) by exact (cereg_code _ _ Cc).
  assert (GL : cereg (ccode_env (ceval (clift t) rho delta) dvar)) by exact (cereg_code _ _ (creg_eval _ _ _ G)).
  assert (Hs2 : clsame (ty_lift A0) (ccode_env c dvar) d A2 r2 d2).
  { refine (clsame_trans _ _ _ _ _ _ _ _ _ (clsame_cof _ _ _ _ _ GR GL _ (seq_sym _ _ Q)) Hs).
    exact (cenv_cof_sym _ _ (cenv_cof_lift t rho delta G dvar)). }
  apply (proj1 (ckan_rel_abs_same _ _ _ _ _ _ _ Hs2 u v _ _ Ru Rv G')).
  rewrite ty_dsubst_lift.
  apply (proj1 (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv GR) G')).
  apply (ckan_at_lift_any _ l); [exact GR | exact Ru | exact Rv | exact G' | exact (tself_code _ _ Hc0) |].
  intros u0 v0 A3 rho3 Ru0 Rv0 G3.
  apply (proj2 (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru0 Rv0 GR) G3)).
  exact (ucl_of_ukel _ c c Cc Cc (comp_eq_refl _) K _ _ Hc0 _ _ _
    (clsame_eq _ _ _ _ _ GR GR (ceenv_refl _) (seq_refl _)) u0 v0 A3 rho3 Ru0 Rv0 G3).
Qed.

End Clause.

(** The clause at the lift, from the clause and the naturality of the
    code lifted, at every renaming and stage. *)
Theorem ukel_clift l t rho delta : cereg rho -> unat (teq l) (ceval t rho delta) -> ukel (teq l) (ceval t rho delta) ->
  ukel (teq (S l)) (ceval (clift t) rho delta).
Proof.
  intros G N K xi s.
  pose proof (cereg_ren xi _ (cereg_shift s _ G)) as G1.
  pose proof (creg_eval t _ delta G) as Ct.
  assert (Q : comp_eq (cren xi (comp_shift s (ceval t rho delta))) (ceval t (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)))
    by exact (comp_eq_eval_kripke _ _ _ _ _ G).
  pose proof (creg_ren xi _ (creg_shift s _ Ct)) as Cs.
  refine (ucl_ext _ _ _ (creg_eval _ _ _ G1) (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G)))
    (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G)) _).
  apply (ucl_clift l t _ _ G1).
  - exact (unat_cext l (fun i Hi => proj2 (uels_laws l i Hi)) _ _ Cs (creg_eval _ _ _ G1) Q (unat_ren _ _ _ (creg_shift _ _ Ct) (unat_shift _ _ _ Ct N))).
  - exact (ukel_cext _ _ _ Cs (creg_eval _ _ _ G1) Q (ukel_ren _ _ _ (creg_shift _ _ Ct) (ukel_shift _ _ _ Ct K))).
Qed.

(** The clause at [clift a], from [a]'s judgment at [TU l]. *)
Theorem csem_kan_clift phi Gamma l a : csem_tm_eq phi Gamma a a (TU l) -> csem_kan phi Gamma (S l) (clift a).
Proof.
  intros Ha delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Ha)) Hs) G G' E) as E0.
  destruct (proj1 (cper_univ_iff _ _ _ _ _) (proj2 Ha _ _ _ _ _ Hs G G E0)) as (_ & _ & N & _ & K & _).
  exact (ukel_clift _ _ _ _ G N K).
Qed.

(** * Examples *)

(** The clause at the lift of the code of [bool], from its judgment. *)
Example csem_kan_clift_bool phi Gamma l : csem_tm_eq phi Gamma (cbool l) (cbool l) (TU l) ->
  csem_kan phi Gamma (S l) (clift (cbool l)).
Proof. apply csem_kan_clift. Qed.
