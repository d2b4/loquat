(** A Σ line's composition in C4's gluing family, its first components: a first
    projection moved to a closure's computation ([gl_sigma_fst]), the parts of the line's
    generic instance ([gsig_line_parts]), and the premises of the composition of the first
    components along the line's first part ([gsig_fst_prem]). Part (n4e4d1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtSigma.v (CartesianCircle), whose
    [glued_fst_eval], [tube_fst] and the premises of the first composition in
    [glued_com_at_sigma] these are. Departures: the line's parts are its generic
    instance's, by the clause at Σ, as GluingKanPiLine.v's at Π, and each first projection
    also has its tie to its computation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingKanAt.
From Loquat.CartesianUniverses Require Import NbeRbPi Presupposition.
Import ListNotations.

(** * A first projection at a closure *)

Lemma gl_sigma_fst l A B E D Gamma X L u c d : cereg E -> creg c ->
  gty_one l (TSigma A B) E D Gamma X -> gl l (TSigma A B) E D Gamma X u c ->
  gty l A E D Gamma L -> cteq l A E D A E D -> cper A E D (cfst c) d ->
  gl l A E D Gamma L (fst u) d.
Proof.
  intros GE Rc (P & Q & Dg & Hp) Gu Hl C Pc.
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ Dg) as (PA & EA & PB & EB & HA & HB & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & S1 & S2 & _ & Hf).
  pose proof (gl_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GE Rc HA HB Hf Gu) as F.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_ren (fun n => n) _ (cereg_shift dvar _ GE)) GE (ceenv_ren_id_shift _ GE) (dcomp_id_l _)
    (creg_fst _ Rc) (comp_eq_refl _) F) as R.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE C Pc (gl_at_type _ _ _ _ _ _ _ _ _ _ GE Hl R)) as M.
  rewrite Nat.max_id in M; exact M.
Qed.

(** * The line's parts *)

Section Line.
Variables (l : nat) (A1 B1 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSigma A1 B1) rho delta Delta A' r r' a t b T B).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Theorem gsig_line_parts : exists L1 L2 PA EA PB EB,
  (forall xi s, glu l A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s)) /\
  (forall xi s x, cper A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) x x ->
     glu l B1 (ccons x (cenv_ren xi (cenv_shift s Eg))) (dcomp s Dg) (PB xi s x) (EB xi s x)) /\
  ty_eq [] (dshift_ctx Delta) A' (TSigma L1 L2) /\ gfam A1 Eg Dg PA EA PB (dshift_ctx Delta) L1 L2.
Proof.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P & E & D & Hp).
  rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & L1 & L2 & Q & Hf).
  exists L1, L2, PA, EA, PB, EB; split; [exact DA | split; [exact DB | split; [exact Q | exact Hf]]].
Qed.

Variables (L1 L2 : ty) (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
  (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm).
Hypotheses (DA : forall xi s, glu l A1 (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TSigma L1 L2))
  (Hf : gfam A1 Eg Dg PA EA PB (dshift_ctx Delta) L1 L2).

Local Notation q := (dsubst delta r).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).

Let self := gp_self l (TSigma A1 B1) rho delta Delta A' r r' a t b T B H.
Let GS s : cereg (Es s) := cereg_shift s _ G.

Lemma gs_wf s : wf_ctx [] (dctx s Delta).
Proof.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Hb0 & _).
  exact (proj1 judg_dsubst _ _ (has_ty_wf_ctx _ _ _ _ Hb0) s).
Qed.

(** The clause's closure and stage at a point of the line, as the context's. *)
Lemma gs_env s x : ceenv (cenv_ren (fun n => n) (cenv_shift (dscons x s) Eg)) (Es s).
Proof. exact (ceenv_trans _ _ _ (line_env rho G _ s x) (ceenv_shift _ _ _ (ceenv_ren_id_shift _ G))). Qed.

Lemma gs_seq s x : seq (dcomp (dscons x s) Dg) (Dp s x).
Proof. exact (fun i => eq_trans (line_seq delta s x i) (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_id_l delta)) i)). Qed.

Lemma gs_line s x : gty_one l A1 (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) L1).
Proof.
  assert (Hr : ren_ok (fun n => n) (dctx (dscons x s) (dshift_ctx Delta)) (dctx s Delta))
    by (rewrite dctx_dscons_dshift; apply ren_ok_id).
  pose proof (proj1 (proj2 Hf _ _ _ Hr (gs_wf s))) as Hp; rewrite ty_ren_id in Hp.
  exact (gty_one_ext _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ (cereg_shift _ _ G))) (GS s) (gs_env s x) (gs_seq s x)
    (ex_intro _ _ (ex_intro _ _ (conj (DA _ _) Hp)))).
Qed.

Lemma gs_gty s x : gty l A1 (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) L1).
Proof. exact (gty_of_stages _ _ _ _ _ _ G gs_line s x). Qed.

Lemma gs_fst s x u c d : creg c ->
  gl l (TSigma A1 B1) (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  cper A1 (Es s) (Dp s x) (cfst c) d ->
  gl l A1 (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) L1) (fst u) d.
Proof.
  intros Rc Gu Pc.
  exact (gl_sigma_fst _ _ _ _ _ _ _ _ _ _ _ (GS s) Rc (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H s x) Gu (gs_gty s x)
    (sigma_line_fst l A1 B1 A1 B1 rho rho delta G G self s x) Pc).
Qed.

Lemma gs_fst_tie s x u c d : creg c -> ccof (cfst c) d -> creg d ->
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') u c ->
  gtie (dctx s Delta) (ty_dsubst (dscons x s) L1) (fst u) d.
Proof.
  intros Rc Cd Rd Tu.
  pose proof (ty_eq_dsubst (dscons x s) _ _ _ QL) as Q; rewrite dctx_dscons_dshift in Q; cbn [ty_dsubst] in Q.
  exact (gtie_ccof _ _ _ _ _ Rd Cd (gtie_fst _ _ _ _ _ _ Q Rc Tu)).
Qed.

Theorem gsig_fst_prem : ckan_at l A1 A1 rho rho delta ->
  gcom_prem l A1 rho delta Delta L1 r r' a (fst t) (fst b) (fst T) (fst B).
Proof.
  intros K.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Mb & Mt & Mtb).
  assert (Mo : ckan_prem l A1 A1 rho rho delta r r r' r' a a (fst T) (fst T) (fst B) (fst B)).
  { refine (conj eq_refl (conj eq_refl (conj (fun _ => iff_refl _) (conj _ (conj _ (conj _ _)))))).
    - exact (sigma_line_fst l A1 B1 A1 B1 rho rho delta G G self).
    - exact (sigma_base_fst A1 B1 r B B rho rho delta G G Mb).
    - exact (sigma_tube_fst A1 B1 a T T rho rho delta G G Mt).
    - exact (sigma_adj_fst A1 B1 r a T B rho delta G Mtb). }
  pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL)) as Kan.
  assert (RB : creg (ceval B rho delta)) by apply creg_eval, G.
  assert (RfB : creg (ceval (fst B) rho delta)) by apply creg_eval, G.
  assert (CB : ccof (cfst (ceval B rho delta)) (ceval (fst B) rho delta)) by exact (ccof_sym _ _ (ccof_eval_fst _ _ _ G)).
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hf) gs_line Kan _ _ _ _ Mo K).
  - intros s x Ha; cbn [tm_dsubst].
    assert (Rc : creg (ctube T rho delta s x)) by apply creg_eval, GS.
    assert (Rd : creg (ctube (fst T) rho delta s x)) by apply creg_eval, GS.
    refine (gl_one_of_gl _ _ _ _ _ _ _ _ (GS s) Rd (gs_fst s x _ _ _ Rc (gp_tube_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H s x Ha) _)).
    exact (cper_sigma_fst _ _ _ _ _ _ _ _ (GS s) (creg_fst _ Rc) Rd (ccof_refl _) (ccof_sym _ _ (ccof_eval_fst _ _ _ (GS s))) (Mt s x Ha)).
  - intros s x Ha; cbn [tm_dsubst].
    assert (Rc : creg (ctube T rho delta s x)) by apply creg_eval, GS.
    exact (gs_fst_tie s x _ _ _ Rc (ccof_sym _ _ (ccof_eval_fst _ _ _ (GS s))) (creg_eval _ _ _ (GS s)) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Ha)).
  - assert (Sq : seq (Dp dvar q) (dscons q delta)) by exact (dscons_seq _ _ _ (dcomp_id_l _)).
    assert (P0 : cper A1 (Es dvar) (Dp dvar q) (cfst (ceval B rho delta)) (ceval (fst B) rho delta)).
    { refine (cper_eenv _ _ _ _ _ _ _ G (GS dvar) (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ Sq) _).
      exact (cper_sigma_fst _ _ _ _ _ _ _ _ G (creg_fst _ RB) RfB (ccof_refl _) CB Mb). }
    pose proof (gs_fst dvar q b _ _ RB (gp_base_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H) P0) as R.
    rewrite dctx_id in R.
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GS dvar) G (ceenv_shift_dvar _ G) Sq RfB (comp_eq_refl _) R).
  - assert (Tf : gtie (dctx dvar Delta) (ty_dsubst (dscons q dvar) A') b (ceval B rho delta))
      by (rewrite dctx_id; exact (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
    pose proof (gs_fst_tie dvar q _ _ _ RB CB RfB Tf) as R; rewrite dctx_id in R; exact R.
Qed.

End Line.

(** * Examples *)

Example gsig_fst_prem_bool l rho delta Delta A' r r' a t b T B L1 L2 PA EA PB :
  cereg rho -> gcom_prem l (TSigma TBool TBool) rho delta Delta A' r r' a t b T B ->
  (forall xi s, glu l TBool (cenv_ren xi (cenv_shift s (cenv_shift dshift rho))) (dcomp s (dscons (dvar 0) (dcomp dshift delta))) (PA xi s) (EA xi s)) ->
  ty_eq [] (dshift_ctx Delta) A' (TSigma L1 L2) ->
  gfam TBool (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta)) PA EA PB (dshift_ctx Delta) L1 L2 ->
  ckan_at l TBool TBool rho rho delta ->
  gcom_prem l TBool rho delta Delta L1 r r' a (fst t) (fst b) (fst T) (fst B).
Proof. intros G H DA QL Hf; exact (gsig_fst_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H _ _ _ _ _ DA QL Hf). Qed.
