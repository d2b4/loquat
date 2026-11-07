(** The rule of composition in C4's gluing family (Gluing.v), given the Kan predicate at the line:
    an instance of a composition of the rule [T_com] holds the premises [gcom_prem] (GluingKan.v),
    read from the glued judgments of its line, its tube and its base, and from the model
    ([gsem_com_prem]); so the composition is glued where the predicate holds at each instance
    ([gsem_com_of_kan]). Part (n4e6a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeSemCom.v, the premises in the completeness model, and
    C3's GluingComGlueRule.v (CartesianCircle), [glued_com_rule_glue_of], which reads a rule's
    premises so at a Glue line.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingPathParts.
From Loquat.CartesianUniverses Require Import GluingGlueAt Presupposition GluingIcomFiberPoint.
Import ListNotations.

(** * A level from the line *)

Lemma gl_lower l m A rho delta Gamma T T' u c : cereg rho -> cper A rho delta c c ->
  gty l A rho delta Gamma T -> gl m A rho delta Gamma T' u c -> gl l A rho delta Gamma T u c.
Proof.
  intros Gr Pc Hy H0 s; pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr Hy H0) as H.
  destruct (Hy s) as (P & E & D & _); destruct (H s) as (P1 & E1 & D1 & He).
  exists P, E; split; [exact D |].
  exact (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ Gr) (cper_shift _ _ _ _ _ s Gr Pc) D
    (ex_intro _ P1 (ex_intro _ E1 (conj D1 He)))).
Qed.

(** * The premises at an instance *)

Section Prem.
Variables (l : nat) (phi : list cof) (Gamma : list ty) (A : ty) (r r' : dim) (a : cof) (t b : tm)
  (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
Hypotheses (Hc : has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (IA : forall Delta tau rho delta, genv (cshift_ctx phi) (dshift_ctx Gamma) Delta tau rho delta ->
     gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A)))
  (CA : csem_ty_lvl (cshift_ctx phi) (dshift_ctx Gamma) l A A)
  (It : gsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A)
  (Ib : gsem_tm phi Gamma b (ty_dsubst1 r A))
  (Hg : genv phi Gamma Delta tau rho delta).

Local Notation A' := (ty_subst (dlift tau) (ty_dsubst (dup delta) A)).
Local Notation ti := (tm_subst (dlift tau) (tm_dsubst (dup delta) t)).
Local Notation bi := (tm_subst tau (tm_dsubst delta b)).
Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').

Let G : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
Let Kk : kan_ok phi Gamma A r r' a t b := com_inv _ _ _ _ _ _ _ _ _ Hc.
Let WA : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A := proj1 Kk.
Let Ht : has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A := proj1 (proj2 Kk).
Let Hb : has_ty phi Gamma b (ty_dsubst1 r A) := proj1 (proj2 (proj2 Kk)).
Let Htb : tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) := proj2 (proj2 (proj2 Kk)).

Let GS s : cereg (cenv_shift s rho) := cereg_shift s _ G.
Let GR s : cereg (cenv_ren (fun k => k) (cenv_shift s rho)) := cereg_ren _ _ (GS s).

(** The genv at a later stage and a point of the line. *)
Let Hl s x := genv_line x _ _ _ _ _ _ (genv_stage s _ _ _ _ _ _ Hg).

Let Ty s x : ty_subst (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n))) (ty_dsubst (dscons x (dcomp s delta)) A) = ty_dsubst (dscons x s) A'.
Proof. rewrite <- ty_line_later, ty_ren_id; reflexivity. Qed.

Let Tm s x u : tm_subst (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n))) (tm_dsubst (dscons x (dcomp s delta)) u)
  = tm_dsubst (dscons x s) (tm_subst (dlift tau) (tm_dsubst (dup delta) u)).
Proof. rewrite <- tm_line_later, tm_ren_id; reflexivity. Qed.

(** The line. *)
Let Line s x : gty l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A').
Proof.
  pose proof (IA _ _ _ _ (Hl s x)) as H; rewrite Ty in H.
  intros s1; destruct (H s1) as (P & E & D & Hp).
  exists P, E; split; [| exact Hp].
  exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ (GR s)) (cereg_shift _ _ (GS s)) (ceenv_shift _ _ _ (ceenv_ren_id _)) (seq_refl _) D).
Qed.

Let Line1 s x : gty_one l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A') :=
  gty_at _ _ _ _ _ _ (GS s) (Line s x).

(** The stage at a point where the tube's cofibration holds. *)
Let Hon s x (Hs : Semantics.sat (dcomp s delta) a) :
  genv (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (dctx s Delta) (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n)))
    (cenv_ren (fun k => k) (cenv_shift s rho)) (dscons x (dcomp s delta)).
Proof.
  apply genv_cof; [exact (Hl s x) |].
  unfold cshift; rewrite csubst_comp; rewrite <- (proj2 (decide_csubst _ _) Hs); f_equal.
Qed.

Let Ev s x u : comp_eq (ceval u (cenv_ren (fun k => k) (cenv_shift s rho)) (dscons x (dcomp s delta))) (ctube u rho delta s x).
Proof. exact (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)). Qed.

Let Pt s x (Hs : Semantics.sat (dcomp s delta) a) :
  cper A (cenv_shift s rho) (dscons x (dcomp s delta)) (ctube t rho delta s x) (ctube t rho delta s x).
Proof.
  pose proof (creg_eval t _ (dscons x (dcomp s delta)) (GS s)) as Rc.
  exact (cper_move _ _ _ _ _ _ _ _ _ (GR s) (GS s) (ceenv_ren_id _) (seq_refl _) (Ev s x t) (Ev s x t) Rc Rc
    (genv_tm_cper _ _ _ _ _ _ _ _ Ht (Hon s x Hs))).
Qed.

(** The tube where its cofibration holds. *)
Let Tube s x (Hs : Semantics.sat (dcomp s delta) a) :
  gl_one l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A')
    (tm_dsubst (dscons x s) ti) (ctube t rho delta s x).
Proof.
  destruct (It _ _ _ _ (Hon s x Hs)) as (k & X & Gx).
  pose proof (creg_eval t _ (dscons x (dcomp s delta)) (GS s)) as Rc.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GR s) (GS s) (ceenv_ren_id _) (seq_refl _) Rc (Ev s x t) Gx) as G1.
  rewrite Tm in G1.
  exact (gl_id _ _ _ _ _ _ _ _ (GS s) Rc (gl_lower _ _ _ _ _ _ _ _ _ _ (GS s) (Pt s x Hs) (Line s x) G1)).
Qed.

Let TubeTie s x (Hs : Semantics.sat (dcomp s delta) a) :
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) ti) (ctube t rho delta s x).
Proof.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Ht (Hon s x Hs)) as H.
  rewrite Ty, Tm in H.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GS s)) (Ev s x t) H).
Qed.

(** The base. *)
Let Hz := genv_line r1 _ _ _ _ _ _ Hg.

Let Base : gl l A rho (dscons r1 delta) Delta (ty_dsubst1 r1 A') bi (ceval b rho delta).
Proof.
  destruct (Ib _ _ _ _ Hg) as (k & X & Gx).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA) Hz) as (k1 & C).
  pose proof (proj1 (cper_ty1 _ _ _ _ _ _ G) (genv_tm_cper _ _ _ _ _ _ _ _ Hb Hg)) as P.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_sym _ _ _ _ _ _ _ G G (cteq_point_ty1 _ _ _ _ _ G C)) P Gx) as G1.
  pose proof (IA _ _ _ _ Hz) as Y; rewrite <- ty_line_inst in Y.
  exact (gl_lower _ _ _ _ _ _ _ _ _ _ G P Y G1).
Qed.

Let BaseTie : gtie Delta (ty_dsubst1 r1 A') bi (ceval b rho delta).
Proof.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Hb Hg) as H.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
Qed.

(** The model. *)
Let Hid : forall X, ty_subst (dlift var) X = X.
Proof. intros X; rewrite (ty_subst_ext X (dlift var) var) by (intros n; reflexivity); apply ty_subst_id. Qed.

Let Hmd : forall u, tm_subst (dlift var) u = u.
Proof. intros u; rewrite (tm_subst_ext u (dlift var) var) by (intros n; reflexivity); apply tm_subst_id. Qed.

Let Model : ckan_prem l A A rho rho delta r r r' r' a a t t b b.
Proof.
  pose proof Hg as (Hs & _ & _ & _ & Hp & _).
  pose proof (csem_com_prem phi Gamma l A A r r r' r' a a t t b b delta var rho var rho CA (Entailment.E_refl _ _) (Entailment.E_refl _ _)
    (Entailment.entails_head _ _) (Entailment.entails_head _ _) (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Ht))
    (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Hb)) (csem_tm_eq_of _ _ _ _ _ Htb) Hs G G Hp) as M.
  rewrite Hid, Hmd, tm_subst_id in M; exact M.
Qed.

(** The composition in the model. *)
Let Pc : cper (ty_dsubst1 r' A) rho delta (ceval (com A r r' a t b) rho delta) (ceval (com A r r' a t b) rho delta) :=
  genv_tm_cper _ _ _ _ _ _ _ _ Hc Hg.

Let Hweak c0 : has_ty (c0 :: phi) Gamma (com A r r' a t b) (ty_dsubst1 r' A) := has_ty_cof_weaken _ c0 _ _ _ Hc.

Let ComTube (Hs : Semantics.sat delta a) :
  cper A rho (dscons r2 delta) (ceval (com A r r' a t b) rho delta) (ceval t rho (dscons r2 delta)).
Proof.
  pose proof (genv_cof a _ _ _ _ _ _ Hg (proj2 (decide_csubst _ _) Hs)) as Ha.
  pose proof (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ (E_com_tube _ _ _ _ _ _ _ _ (Hweak a) (Entailment.entails_head _ _)) Ha) as P.
  apply (proj1 (cper_r_dsubst _ _ _ _ _ _ _ _ (dscons r2 delta) G G (creg_eval _ _ _ G) (seq_sym _ _ (seq_dsubst1 delta r')))) in P.
  exact (proj1 (cper_ty1 _ _ _ _ _ _ G) P).
Qed.

Let ComBase (Hr : dsubst delta r = dsubst delta r') :
  cper A rho (dscons r2 delta) (ceval (com A r r' a t b) rho delta) (ceval b rho delta).
Proof.
  assert (Hd : decide [] (csubst delta (ceq r r')) = true).
  { apply decide_complete; cbn [csubst]; rewrite Hr; apply Entailment.E_refl. }
  pose proof (genv_cof _ _ _ _ _ _ _ Hg Hd) as Ha.
  pose proof (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ (E_com_refl _ _ _ _ _ _ _ _ (Hweak _) (Entailment.entails_head _ _)) Ha) as P.
  exact (proj1 (cper_ty1 _ _ _ _ _ _ G) P).
Qed.

(** The line's generic instance, related to its closure. *)
Let Rel : gty_rel (dshift_ctx Delta) A' A (cenv_shift dshift rho) (dup delta).
Proof.
  pose proof (genv_ty_rel _ _ _ _ _ _ _ WA (Hl dshift (dvar 0))) as H.
  rewrite Ty, ty_dsubst_dscons_shift, dctx_dshift in H.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (GR dshift) (GS dshift) (ceenv_ren_id _) (seq_refl _) H).
Qed.

Let HK : kan_ok [] Delta A' r1 r2 (csubst delta a) ti bi.
Proof.
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Hc) as T1; cbn [tm_dsubst tm_subst] in T1.
  exact (com_inv _ _ _ _ _ _ _ _ _ T1).
Qed.

Theorem gsem_com_prem : gcom_prem l A rho delta Delta A' r r' a ti bi t b.
Proof.
  constructor;
    [exact Line1 | exact HK | exact Tube | exact TubeTie | exact Base | exact BaseTie | exact Model
    | exact (proj1 (cper_ty1 _ _ _ _ _ _ G) Pc) | exact ComTube | exact ComBase | exact Rel].
Qed.

End Prem.

(** * The rule *)

(** The composition of the rule [T_com] is glued where the Kan predicate holds at each instance of
    its line, at a level of the line. *)
Theorem gsem_com_at l phi Gamma A r r' a t b :
  has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
  (forall Delta tau rho delta, genv (cshift_ctx phi) (dshift_ctx Gamma) Delta tau rho delta ->
     gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A))) ->
  csem_ty_lvl (cshift_ctx phi) (dshift_ctx Gamma) l A A ->
  gsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  gsem_tm phi Gamma b (ty_dsubst1 r A) ->
  (forall Delta tau rho delta, genv phi Gamma Delta tau rho delta -> gkan l A rho delta) ->
  gsem_tm phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros Hc IA CA It Ib K.
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & G & _).
  pose proof (K _ _ _ _ Hg _ _ _ _ _ _ _ _ _ (gsem_com_prem _ _ _ _ _ _ _ _ _ _ _ _ _ Hc IA CA It Ib Hg)) as Gc.
  pose proof (genv_line (dsubst delta r') _ _ _ _ _ _ Hg) as Hz; pose proof Hz as (Hs & _ & _ & _ & Hp & _).
  pose proof (CA _ _ _ _ _ Hs G G Hp) as C; rewrite ty_subst_id in C.
  pose proof (proj1 (cper_ty1 _ _ _ _ _ _ G) (genv_tm_cper _ _ _ _ _ _ _ _ Hc Hg)) as P.
  cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
  destruct (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_point_ty1 _ _ _ _ _ G C) (proj2 (cper_ty1 _ _ _ _ _ _ G) P) Gc)
    as (P1 & E1 & D1 & He).
  exists P1, E1; exact (conj D1 He).
Qed.

(** At any level of the line, when the predicate holds at every level. *)
Theorem gsem_com_of_kan phi Gamma A r r' a t b :
  has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
  gsem_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  gsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  gsem_tm phi Gamma b (ty_dsubst1 r A) ->
  (forall l Delta tau rho delta, genv phi Gamma Delta tau rho delta -> gkan l A rho delta) ->
  gsem_tm phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros Hc (l0 & IA) It Ib K.
  pose proof (proj1 (com_inv _ _ _ _ _ _ _ _ _ Hc)) as WA.
  destruct (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WA)) as (_ & k & CA).
  refine (gsem_com_at (max l0 k) _ _ _ _ _ _ _ _ Hc _ (csem_ty_lvl_cumu _ _ _ _ _ _ (Nat.le_max_r l0 k) CA) It Ib (K _)).
  intros Delta tau rho delta Hg s; destruct (IA _ _ _ _ Hg s) as (P & E & D & Hp).
  exists P, E; exact (conj (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l l0 k) D) Hp).
Qed.

(** * Examples *)

(** A composition along a line of booleans. *)
Example gsem_com_bool phi Gamma r r' a t b :
  has_ty phi Gamma (com TBool r r' a t b) TBool ->
  gsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool -> gsem_tm phi Gamma b TBool ->
  gsem_tm phi Gamma (com TBool r r' a t b) TBool.
Proof.
  intros Hc It Ib.
  apply (gsem_com_of_kan phi Gamma TBool r r' a t b Hc (gsem_W_bool _ _) It Ib).
  intros l Delta tau rho delta (_ & _ & _ & G & _); exact (gkan_bool _ _ _ G).
Qed.
