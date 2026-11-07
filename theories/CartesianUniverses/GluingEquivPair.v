(** A function and a proof between two codes, at one closure, in C4's gluing family: the glued substitution
    of a context holding the codes and the function ([genv_code_fun]), with the type of proofs at it against
    the closure's ([cteq_is_equiv_generic]) and glued ([gty_one_is_equiv_given]); and that of a context holding
    the proof too ([genv_code_pair]), at which the pair of the function and the proof is glued at the type of
    equivalences ([gl_equiv_pair], from GluingSigmaRules.v's [gsem_T_pair]) and tied to its value
    ([gtie_equiv_pair]). Part (n4e6d3b) of C4's Norm (docs/plans/c4-norm.md), for a composition in a universe.

    Source: Written here, following GluingEquivCodes.v's [gl_id_equiv] and [gtie_id_equiv]. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia List.
From Loquat.CartesianUniverses Require Import FuelOrder GluingCodeLine GluingEquivCodes GluingEquivTy GluingKan GluingEnvExtend GluingEnvModel GluingPiSigma GluingSigmaRules GluingTieUnglue GluingUniv NbeIsEquivEq NbeKanCoeEquivPair NbeKanCoeFun Presupposition.
Import ListNotations.

(** Pairs of cofinally equivalent components are cofinally equivalent: a pair's evaluation holds its components'. *)
Lemma cle_eval_pair u v u' v' E D E' D' : cereg E -> cereg E' ->
  ccof (ceval u E D) (ceval u' E' D') -> ccof (ceval v E D) (ceval v' E' D') ->
  cle (ceval (pair u v) E D) (ceval (pair u' v') E' D').
Proof.
  intros G G' Hu Hv [| m]; [exists 0; intros sigma; exact I |].
  destruct (proj1 Hu (S m)) as (m1 & H1); destruct (proj1 Hv (S m)) as (m2 & H2).
  exists (S (max m1 m2)); intros sigma; split.
  - eapply rle_trans; [apply (eval_le m (S m)); [lia | apply env_le_refl] |].
    eapply rle_trans; [apply H1 |]; apply eval_le; [lia | apply cat_le; [exact G' | lia]].
  - eapply rle_trans; [apply (eval_le m (S m)); [lia | apply env_le_refl] |].
    eapply rle_trans; [apply H2 |]; apply eval_le; [lia | apply cat_le; [exact G' | lia]].
Qed.

Lemma ccof_eval_pair u v u' v' E D E' D' : cereg E -> cereg E' ->
  ccof (ceval u E D) (ceval u' E' D') -> ccof (ceval v E D) (ceval v' E' D') ->
  ccof (ceval (pair u v) E D) (ceval (pair u' v') E' D').
Proof.
  intros G G' Hu Hv; split; apply cle_eval_pair; try assumption; apply ccof_sym; assumption.
Qed.

Section Fun.
Variables (l j k : nat) (X Y F : tm) (E : cenv) (D : stage) (Delta : list ty) (x0 y0 f0 : tm).
Hypotheses (G : cereg E) (HD : wf_ctx [] Delta)
  (Tx : gtie Delta (TU j) x0 (ceval X E D)) (Ty : gtie Delta (TU j) y0 (ceval Y E D))
  (Gx : forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) x0 (ceval X E D))
  (Gy : forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) y0 (ceval Y E D))
  (Pf : cper (TPi (TEl X) (ty_ren S (TEl Y))) E D (ceval F E D) (ceval F E D))
  (Tf : gtie Delta (TPi (TEl x0) (ty_ren S (TEl y0))) f0 (ceval F E D))
  (Gf : gl k (TPi (TEl X) (ty_ren S (TEl Y))) E D Delta (TPi (TEl x0) (ty_ren S (TEl y0))) f0 (ceval F E D)).

Local Notation cX := (ceval X E D).
Local Notation cY := (ceval Y E D).
Local Notation cF := (ceval F E D).

Let G1 : cereg (ccons cX E) := cereg_ccons _ _ (creg_eval _ _ _ G) G.
Let G2 : cereg (ccons cY (ccons cX E)) := cereg_ccons _ _ (creg_eval _ _ _ G) G1.
Let G3 : cereg (ccons cF (ccons cY (ccons cX E))) := cereg_ccons _ _ (creg_eval _ _ _ G) G2.
Let Px rho delta : cper (TU j) rho delta cX cX := gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) Tx.
Let Py rho delta : cper (TU j) rho delta cY cY := gtie_self_univ _ _ _ _ _ _ HD (creg_eval _ _ _ G) Ty.

Let HG2 : wf_ctx [] [TU j; TU j] := C_cons _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _))) (W_U _ _ _ (C_cons _ _ _ (C_nil _) (W_U _ _ _ (C_nil _)))).
Let Wv1 : wf_ty [] [TU j; TU j] (TEl (var 1)) := W_El _ _ _ _ (T_var _ _ _ _ HG2 (in_there _ _ _ _ (in_here _ _))).
Let Wv0 : wf_ty [] [TU j; TU j] (TEl (var 0)) := W_El _ _ _ _ (T_var _ _ _ _ HG2 (in_here _ _)).

(** The function type, at any closure reading the two codes. *)
Lemma cteq_fun_codes E' v w : cereg E' ->
  cper (TU j) E D cX (ceval v E' D) -> cper (TU j) E D cY (ceval w E' D) ->
  cteq j (TPi (TEl X) (ty_ren S (TEl Y))) E D (TPi (TEl v) (ty_ren S (TEl w))) E' D.
Proof.
  intros G' Hv Hw; apply cteq_fun_reached; [exact G | exact G' | |]; apply kreach_cteq_el; assumption.
Qed.

Let Cfun2 : cteq j (TPi (TEl X) (ty_ren S (TEl Y))) E D (TPi (TEl (var 1)) (ty_ren S (TEl (var 0)))) (ccons cY (ccons cX E)) D.
Proof.
  apply cteq_fun_codes; [exact G2 | |].
  - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G2) (ccof_sym _ _ (ccof_var 1 _ _ G2)) (Px _ _)).
  - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G2) (ccof_sym _ _ (ccof_var 0 _ _ G2)) (Py _ _)).
Qed.

(** The glued substitution of the two codes and the function. *)
Lemma genv_code_fun : genv [] [TPi (TEl (var 1)) (ty_ren S (TEl (var 0))); TU j; TU j] Delta
    (scons f0 (scons y0 (scons x0 var))) (ccons cF (ccons cY (ccons cX E))) D.
Proof.
  destruct (wf_sigma_inv _ _ _ _ (equiv_wf _ _ _ _ Wv1 Wv0)) as (WP & _).
  refine (genv_cons _ _ _ _ _ _ _ f0 cF (max k j) (genv_two_codes _ _ _ _ _ _ _ _ _ G HD Tx Ty Gx Gy) WP (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G2 Cfun2) Pf) Tf _).
  exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G2 Cfun2 (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G2 Cfun2) Pf) Gf).
Qed.

(** The family at the generic function, against the closure's. *)
Lemma cteq_is_equiv_generic : cteq j (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0)) (ccons cF (ccons cY (ccons cX E))) D
    (is_equiv (TEl X) (TEl Y) F) E D.
Proof.
  apply cteq_is_equiv; [exact G3 | exact G | apply kreach_cteq_el; [exact G3 | exact G |] | apply kreach_cteq_el; [exact G3 | exact G |] |].
  - exact (cper_l_ccof _ _ _ _ _ _ G3 (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 2 _ _ G3)) (Px _ _)).
  - exact (cper_l_ccof _ _ _ _ _ _ G3 (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 1 _ _ G3)) (Py _ _)).
  - assert (C : cteq j (TPi (TEl X) (ty_ren S (TEl Y))) E D (TPi (TEl (var 2)) (ty_ren S (TEl (var 1))))
        (ccons cF (ccons cY (ccons cX E))) D).
    { apply cteq_fun_codes; [exact G3 | |].
      - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 2 _ _ G3)) (Px _ _)).
      - exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 1 _ _ G3)) (Py _ _)). }
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G G3 C) Pf) as P.
    exact (cper_l_ccof _ _ _ _ _ _ G3 (creg_eval _ _ _ G3) (ccof_sym _ _ (ccof_var 0 _ _ G3)) P).
Qed.

(** The type of proofs that the function is an equivalence is glued. *)
Theorem gty_one_is_equiv_given : gty_one j (is_equiv (TEl X) (TEl Y) F) E D Delta (is_equiv (TEl x0) (TEl y0) f0).
Proof.
  destruct (gsem_equiv_fam [] [TU j; TU j] (TEl (var 1)) (TEl (var 0)) Wv1 Wv0
    (gsem_W_El _ _ _ _ (T_var _ _ _ _ HG2 (in_there _ _ _ _ (in_here _ _))) (gsem_var _ _ _ _ (in_there _ _ _ _ (in_here _ _))))
    (gsem_W_El _ _ _ _ (T_var _ _ _ _ HG2 (in_here _ _)) (gsem_var _ _ _ _ (in_here _ _)))) as (k1 & Ik).
  pose proof (gty_at _ _ _ _ _ _ G3 (Ik _ _ _ _ genv_code_fun)) as Gt.
  rewrite ty_dsubst_is_equiv, ty_subst_is_equiv in Gt; cbn [ty_dsubst tm_dsubst ty_subst tm_subst ty_ren tm_ren] in Gt.
  pose proof (gty_one_lower _ _ _ _ _ _ _ G3 (cteq_refl _ _ _ _ _ _ _ G3 G cteq_is_equiv_generic) Gt) as Gl.
  exact (gty_one_model _ _ _ _ _ _ _ _ _ G3 G cteq_is_equiv_generic Gl).
Qed.

(** * The pair *)

Variables (k2 : nat) (Pr p0 : tm).
Hypotheses (Pp : cper (is_equiv (TEl X) (TEl Y) F) E D (ceval Pr E D) (ceval Pr E D))
  (Tp : gtie Delta (is_equiv (TEl x0) (TEl y0) f0) p0 (ceval Pr E D))
  (Gp : gl k2 (is_equiv (TEl X) (TEl Y) F) E D Delta (is_equiv (TEl x0) (TEl y0) f0) p0 (ceval Pr E D)).

Local Notation cP := (ceval Pr E D).
Local Notation E4 := (ccons cP (ccons cF (ccons cY (ccons cX E)))).
Local Notation Gamma3 := [TPi (TEl (var 1)) (ty_ren S (TEl (var 0))); TU j; TU j].
Local Notation Gamma4 := (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0) :: Gamma3).

Let G4 : cereg E4 := cereg_ccons _ _ (creg_eval _ _ _ G) G3.

(** The glued substitution of the two codes, the function and the proof. *)
Lemma genv_code_pair : genv [] Gamma4 Delta (scons p0 (scons f0 (scons y0 (scons x0 var)))) E4 D.
Proof.
  destruct (wf_sigma_inv _ _ _ _ (equiv_wf _ _ _ _ Wv1 Wv0)) as (_ & WI).
  pose proof (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G3 G cteq_is_equiv_generic) Pp) as Pq.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G3 (cteq_sym _ _ _ _ _ _ _ G3 G cteq_is_equiv_generic) Pq Gp) as Gm.
  refine (genv_cons _ _ _ _ _ _ (is_equiv (TEl (var 2)) (TEl (var 1)) (var 0)) p0 cP _ genv_code_fun WI Pq _ _);
    rewrite ty_dsubst_is_equiv, ty_subst_is_equiv; cbn [ty_dsubst tm_dsubst ty_subst tm_subst scons]; [exact Tp | exact Gm].
Qed.

Let HG4 : wf_ctx [] Gamma4.
Proof.
  destruct (wf_sigma_inv _ _ _ _ (equiv_wf _ _ _ _ Wv1 Wv0)) as (_ & WI).
  exact (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ WI) WI).
Qed.

Let Tv3 : has_ty [] Gamma4 (var 3) (TU j) := T_var _ _ _ _ HG4 (in_there _ _ _ _ (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _)))).
Let Tv2 : has_ty [] Gamma4 (var 2) (TU j) := T_var _ _ _ _ HG4 (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _))).
Let Wv3 : wf_ty [] Gamma4 (TEl (var 3)) := W_El _ _ _ _ Tv3.
Let Wv2 : wf_ty [] Gamma4 (TEl (var 2)) := W_El _ _ _ _ Tv2.
Let I3 : gsem_ty [] Gamma4 (TEl (var 3)) := gsem_W_El _ _ _ _ Tv3 (gsem_var _ _ _ _ (in_there _ _ _ _ (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _))))).
Let I2 : gsem_ty [] Gamma4 (TEl (var 2)) := gsem_W_El _ _ _ _ Tv2 (gsem_var _ _ _ _ (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _)))).

(** The generic pair is typed and judged at the type of equivalences. *)
Let Tpair : has_ty [] Gamma4 (pair (var 1) (var 0)) (equiv (TEl (var 3)) (TEl (var 2))).
Proof.
  destruct (wf_sigma_inv _ _ _ _ (equiv_wf _ _ _ _ Wv3 Wv2)) as (WA & WB).
  exact (T_pair _ _ _ _ _ _ WA WB (T_var _ _ _ _ HG4 (in_there _ _ _ _ (in_here _ _))) (T_var _ _ _ _ HG4 (in_here _ _))).
Qed.

Let Ipair : gsem_tm [] Gamma4 (pair (var 1) (var 0)) (equiv (TEl (var 3)) (TEl (var 2))).
Proof.
  destruct (wf_sigma_inv _ _ _ _ (equiv_wf _ _ _ _ Wv3 Wv2)) as (WA & WB).
  destruct (wf_pi_inv _ _ _ _ WA) as (_ & WB0).
  exact (gsem_T_pair _ _ _ _ _ _ WA WB (T_var _ _ _ _ HG4 (in_there _ _ _ _ (in_here _ _))) (T_var _ _ _ _ HG4 (in_here _ _))
    (gsem_W_pi _ _ _ _ WA I3 (gsem_ty_wk _ _ _ _ Wv2 I2)) (gsem_equiv_fam _ _ _ _ Wv3 Wv2 I3 I2)
    (gsem_var _ _ _ _ (in_there _ _ _ _ (in_here _ _))) (gsem_var _ _ _ _ (in_here _ _))).
Qed.

(** The generic pair's value against the closure's. *)
Let Ppair : cper (equiv (TEl (var 3)) (TEl (var 2))) E4 D (ceval (pair (var 1) (var 0)) E4 D) (ceval (pair F Pr) E D).
Proof.
  exact (cper_r_ccof _ _ _ _ _ _ G4 (creg_eval _ _ _ G)
    (ccof_eval_pair _ _ _ _ _ _ _ _ G4 G (ccof_var 1 _ _ G4) (ccof_var 0 _ _ G4))
    (genv_tm_cper _ _ _ _ _ _ _ _ Tpair genv_code_pair)).
Qed.

(** The pair is tied to its value. *)
Theorem gtie_equiv_pair : gtie Delta (equiv (TEl x0) (TEl y0)) (pair f0 p0) (ceval (pair F Pr) E D).
Proof.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Tpair genv_code_pair) as T0.
  rewrite ty_dsubst_equiv, ty_subst_equiv in T0; cbn [ty_dsubst tm_dsubst ty_subst tm_subst scons] in T0.
  assert (Y3 : gtie Delta (TU j) x0 (ceval (var 3) E4 D))
    by exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G4) (ccof_sym _ _ (ccof_var 3 _ _ G4)) Tx).
  assert (Y2 : gtie Delta (TU j) y0 (ceval (var 2) E4 D))
    by exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G4) (ccof_sym _ _ (ccof_var 2 _ _ G4)) Ty).
  exact (gtie_along _ _ _ _ _ _ _ _ G4 (gty_rel_equiv j (var 3) (var 2) _ D _ _ _ G4 Y3 Y2) Ppair T0).
Qed.

(** And glued. *)
Theorem gl_equiv_pair : exists k3,
  gl k3 (equiv (TEl X) (TEl Y)) E D Delta (equiv (TEl x0) (TEl y0)) (pair f0 p0) (ceval (pair F Pr) E D).
Proof.
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_equiv _ _ _ _ Wv3 Wv2 I3 I2) Ipair _ _ _ _ genv_code_pair) as (k3 & Gb).
  rewrite ty_dsubst_equiv, ty_subst_equiv in Gb; cbn [ty_dsubst tm_dsubst ty_subst tm_subst scons] in Gb.
  pose proof (cper_l_ccof _ _ _ _ _ _ G4 (creg_eval _ _ _ G4) (ccof_sym _ _ (ccof_var 3 _ D G4)) (Px E4 D)) as P3.
  pose proof (cper_l_ccof _ _ _ _ _ _ G4 (creg_eval _ _ _ G4) (ccof_sym _ _ (ccof_var 2 _ D G4)) (Py E4 D)) as P2.
  pose proof (cteq_equiv_el j (var 3) X (var 2) Y _ _ D G4 G P3 P2) as C.
  exists (max k3 j); exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G4 G C (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G4 G C) Ppair) Gb).
Qed.

End Fun.

(** * Examples *)

(** At one code taken twice, the pair of a function and a proof is tied to its value. *)
Example gtie_equiv_pair_self l j k k2 X F Pr E D Delta x0 f0 p0 : cereg E -> wf_ctx [] Delta -> gtie Delta (TU j) x0 (ceval X E D) ->
  (forall rho, cereg rho -> gl l (TU j) rho D Delta (TU j) x0 (ceval X E D)) ->
  cper (TPi (TEl X) (ty_ren S (TEl X))) E D (ceval F E D) (ceval F E D) ->
  gtie Delta (TPi (TEl x0) (ty_ren S (TEl x0))) f0 (ceval F E D) ->
  gl k (TPi (TEl X) (ty_ren S (TEl X))) E D Delta (TPi (TEl x0) (ty_ren S (TEl x0))) f0 (ceval F E D) ->
  cper (is_equiv (TEl X) (TEl X) F) E D (ceval Pr E D) (ceval Pr E D) ->
  gtie Delta (is_equiv (TEl x0) (TEl x0) f0) p0 (ceval Pr E D) ->
  gl k2 (is_equiv (TEl X) (TEl X) F) E D Delta (is_equiv (TEl x0) (TEl x0) f0) p0 (ceval Pr E D) ->
  gtie Delta (equiv (TEl x0) (TEl x0)) (pair f0 p0) (ceval (pair F Pr) E D).
Proof.
  intros G HD T I Pf Tf Gf Pp Tp Gp.
  exact (gtie_equiv_pair _ _ _ _ _ _ _ _ _ _ _ _ G HD T T I I Pf Tf Gf _ _ _ Pp Tp Gp).
Qed.
