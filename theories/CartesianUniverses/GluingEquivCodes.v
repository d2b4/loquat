(** The type of equivalences between two codes and the identity equivalence of a code at one closure, in
    C4's gluing family: the glued substitutions of a context holding [TU j] at given codes
    ([genv_one_code], [genv_two_codes]); the type glued at level [j] ([gty_one_equiv], from GluingEquivTy.v's
    [gsem_W_equiv] at those substitutions, lowered by [gty_one_lower]) and related to the closure's from the
    ties of the codes ([gty_rel_equiv]); and, given the Kan predicate at the level below, the identity
    equivalence glued ([gl_id_equiv], from GluingIdEquiv.v's [gsem_id_equiv]) and tied to its value
    ([gtie_id_equiv]). Part (n4e6d3a) of C4's Norm (docs/plans/c4-norm.md), for a composition in a universe.

    Source: Written here, following GluingIsEquivPoint.v's [gty_one_is_equiv] and C4's NbeSemIdEquiv.v's
    [cper_id_equiv], the same equivalence in the completeness model. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Import GluingKan GluingCodeLine GluingCoeFunTy GluingEnvExtend GluingEnvModel GluingEquivTy GluingIdEquiv GluingPathConst GluingTeq GluingTieUnglue GluingUniv NbeKanCoeEquivPair NbeSemComplete NbeSemIdEquiv Presupposition.
Import ListNotations.

(** A universe's level is a bound on a type related to itself at it. *)
Lemma gty_one_lower j l A E D Gamma T : cereg E -> cteq j A E D A E D ->
  gty_one l A E D Gamma T -> gty_one j A E D Gamma T.
Proof.
  intros G (R & T0) (P & Q & Dg & He).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ T0 G G) as (P1 & Q1 & D1).
  exists P1, Q1; split; [exact D1 |].
  pose proof (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l j l) D1) as D2.
  pose proof (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_r j l) Dg) as D3.
  exact (proj1 (proj1 (glu_irrel _ _ _ _ _ _ _ _ D3 D2 G) _ _) He).
Qed.

(** The type of equivalences between decodings, against the closure's, from the ties of its parts. *)
Lemma gty_rel_equiv j X Y E D Gamma a b : cereg E ->
  gtie Gamma (TU j) a (ceval X E D) -> gtie Gamma (TU j) b (ceval Y E D) ->
  gty_rel Gamma (equiv (TEl a) (TEl b)) (equiv (TEl X) (TEl Y)) E D.
Proof.
  intros G Ha Hb tau xi Theta Hxi HT; exists j; rewrite ty_dsubst_equiv, ty_ren_equiv; cbn [ty_dsubst ty_ren].
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  pose proof (cereg_ren xi _ (cereg_shift tau _ G)) as Gx.
  apply cteq_stage; [exact Gx |]; rewrite ty_dsubst_equiv; cbn [ty_dsubst].
  exact (cteq_equiv_el _ _ _ _ _ _ _ _ GT Gx (gtie_stage _ _ _ _ _ _ _ _ _ G Hxi HT Ha) (gtie_stage _ _ _ _ _ _ _ _ _ G Hxi HT Hb)).
Qed.

(** * One code *)

Section One.
Variables (l j : nat) (X : tm) (E : cenv) (D : stage) (Delta : list ty) (x0 : tm).
Hypotheses (G : cereg E) (HD : wf_ctx [] Delta) (Tx : gtie Delta (TU j) x0 (ceval X E D))
  (Gx : forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) x0 (ceval X E D)).

Let RX : creg (ceval X E D) := creg_eval _ _ _ G.
Let G1 : cereg (ccons (ceval X E D) E) := cereg_ccons _ _ RX G.
Let Px rho delta : cper (TU j) rho delta (ceval X E D) (ceval X E D) := gtie_self_univ _ _ _ _ _ _ HD RX Tx.
Let HG1 : wf_ctx [] [TU j] := C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)).
Let W0 : wf_ty [] [TU j] (TEl (var 0)) := W_El _ _ _ _ (T_var _ _ _ _ HG1 (in_here _ _)).

(** The glued substitution of the code. *)
Lemma genv_one_code : genv [] [TU j] Delta (scons x0 var) (ccons (ceval X E D) E) D.
Proof.
  exact (genv_cons _ _ _ _ _ _ (TU j) x0 _ l (genv_nil_at _ _ D HD G) (W_U _ _ _ (C_nil _)) (Px _ _) Tx (Gx _ G)).
Qed.

Let Pv : cper (TU j) (ccons (ceval X E D) E) D (ceval (var 0) (ccons (ceval X E D) E) D) (ceval X E D) :=
  cper_l_ccof _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_var 0 _ _ G1)) (Px _ _).

(** The generic identity equivalence's value against the closure's. *)
Let Pid : cper (equiv (TEl (var 0)) (TEl (var 0))) (ccons (ceval X E D) E) D
    (ceval (id_equiv (TEl (var 0))) (ccons (ceval X E D) E) D) (ceval (id_equiv (TEl X)) E D) :=
  cper_id_equiv j (var 0) X _ _ D G1 G Pv.

(** The identity equivalence is tied to its value. *)
Theorem gtie_id_equiv : gtie Delta (equiv (TEl x0) (TEl x0)) (id_equiv (TEl x0)) (ceval (id_equiv (TEl X)) E D).
Proof.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ (id_equiv_typed _ _ _ W0) genv_one_code) as Y.
  rewrite ty_dsubst_equiv, ty_subst_equiv in Y; unfold id_equiv in Y.
  cbn [ty_dsubst tm_dsubst ty_subst tm_subst scons id_fun tm_ren] in Y.
  rewrite tm_dsubst_id_is_equiv, tm_subst_id_is_equiv in Y.
  assert (Y0 : gtie Delta (TU j) x0 (ceval (var 0) (ccons (ceval X E D) E) D))
    by exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_var 0 _ _ G1)) Tx).
  exact (gtie_along _ _ _ _ _ _ _ _ G1 (gty_rel_equiv j (var 0) (var 0) _ D _ _ _ G1 Y0 Y0) Pid Y).
Qed.

(** And, given the Kan predicate at the level below, glued. *)
Theorem gl_id_equiv : (forall A rho delta, cereg rho -> gkanv j A rho delta) ->
  exists k, gl k (equiv (TEl X) (TEl X)) E D Delta (equiv (TEl x0) (TEl x0)) (id_equiv (TEl x0)) (ceval (id_equiv (TEl X)) E D).
Proof.
  intros GK.
  pose proof (gsem_W_El [] [TU j] (var 0) j (T_var _ _ _ _ HG1 (in_here _ _)) (gsem_var _ _ _ _ (in_here _ _))) as IA.
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_equiv _ _ _ _ W0 W0 IA IA) (gsem_id_equiv j [] [TU j] 0 GK (in_here _ _) HG1)
    _ _ _ _ genv_one_code) as (k & Gb).
  rewrite ty_dsubst_equiv, ty_subst_equiv in Gb; unfold id_equiv in Gb.
  cbn [ty_dsubst tm_dsubst ty_subst tm_subst scons id_fun tm_ren] in Gb.
  rewrite tm_dsubst_id_is_equiv, tm_subst_id_is_equiv in Gb.
  pose proof (cteq_equiv_el j (var 0) X (var 0) X _ _ D G1 G Pv Pv) as C.
  exists (max k j); exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G1 G C (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 G C) Pid) Gb).
Qed.

End One.

(** * Two codes *)

Section Codes.
Variables (l j : nat) (X Y : tm) (E : cenv) (D : stage) (Delta : list ty) (x0 y0 : tm).
Hypotheses (G : cereg E) (HD : wf_ctx [] Delta)
  (Tx : gtie Delta (TU j) x0 (ceval X E D)) (Ty : gtie Delta (TU j) y0 (ceval Y E D))
  (Gx : forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) x0 (ceval X E D))
  (Gy : forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) y0 (ceval Y E D)).

Let RX : creg (ceval X E D) := creg_eval _ _ _ G.
Let RY : creg (ceval Y E D) := creg_eval _ _ _ G.
Let G1 : cereg (ccons (ceval X E D) E) := cereg_ccons _ _ RX G.
Let G2 : cereg (ccons (ceval Y E D) (ccons (ceval X E D) E)) := cereg_ccons _ _ RY G1.
Let Px rho delta : cper (TU j) rho delta (ceval X E D) (ceval X E D) := gtie_self_univ _ _ _ _ _ _ HD RX Tx.
Let Py rho delta : cper (TU j) rho delta (ceval Y E D) (ceval Y E D) := gtie_self_univ _ _ _ _ _ _ HD RY Ty.

(** The glued substitution of the two codes. *)
Lemma genv_two_codes : genv [] [TU j; TU j] Delta (scons y0 (scons x0 var)) (ccons (ceval Y E D) (ccons (ceval X E D) E)) D.
Proof.
  exact (genv_cons _ _ _ _ _ _ (TU j) y0 _ l (genv_one_code _ _ _ _ _ _ _ G HD Tx Gx) (W_U _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)))) (Py _ _) Ty (Gy _ G1)).
Qed.

Let HG2 : wf_ctx [] [TU j; TU j] := C_cons _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _))) (W_U _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)))).
Let Tv1 : has_ty [] [TU j; TU j] (var 1) (TU j) := T_var _ _ _ _ HG2 (in_there _ _ _ _ (in_here _ _)).
Let Tv0 : has_ty [] [TU j; TU j] (var 0) (TU j) := T_var _ _ _ _ HG2 (in_here _ _).

(** The type of equivalences between them is glued at level [j]. *)
Theorem gty_one_equiv : gty_one j (equiv (TEl X) (TEl Y)) E D Delta (equiv (TEl x0) (TEl y0)).
Proof.
  destruct (gsem_W_equiv [] [TU j; TU j] (TEl (var 1)) (TEl (var 0)) (W_El _ _ _ _ Tv1) (W_El _ _ _ _ Tv0)
    (gsem_W_El _ _ _ _ Tv1 (gsem_var _ _ _ _ (in_there _ _ _ _ (in_here _ _))))
    (gsem_W_El _ _ _ _ Tv0 (gsem_var _ _ _ _ (in_here _ _)))) as (k & Ik).
  pose proof (gty_at _ _ _ _ _ _ G2 (Ik _ _ _ _ genv_two_codes)) as Gt.
  rewrite ty_dsubst_equiv, ty_subst_equiv in Gt; cbn [ty_dsubst tm_dsubst ty_subst tm_subst] in Gt.
  assert (C : cteq j (equiv (TEl (var 1)) (TEl (var 0))) (ccons (ceval Y E D) (ccons (ceval X E D) E)) D (equiv (TEl X) (TEl Y)) E D).
  { apply cteq_equiv_el; [exact G2 | exact G | |].
    - exact (cper_l_ccof _ _ _ _ _ _ G2 (creg_eval _ _ _ G2) (ccof_sym _ _ (ccof_var 1 _ _ G2)) (Px _ _)).
    - exact (cper_l_ccof _ _ _ _ _ _ G2 (creg_eval _ _ _ G2) (ccof_sym _ _ (ccof_var 0 _ _ G2)) (Py _ _)). }
  exact (gty_one_model _ _ _ _ _ _ _ _ _ G2 G C (gty_one_lower _ _ _ _ _ _ _ G2 (cteq_refl _ _ _ _ _ _ _ G2 G C) Gt)).
Qed.
End Codes.

(** * Examples *)

(** The type of a code's identity equivalence is glued, at one code taken twice. *)
Example gty_one_equiv_self l j X E D Delta x0 : cereg E -> wf_ctx [] Delta -> gtie Delta (TU j) x0 (ceval X E D) ->
  (forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) x0 (ceval X E D)) ->
  gty_one j (equiv (TEl X) (TEl X)) E D Delta (equiv (TEl x0) (TEl x0)).
Proof. intros G HD T I; exact (gty_one_equiv _ _ _ _ _ _ _ _ _ G HD T T I I). Qed.
