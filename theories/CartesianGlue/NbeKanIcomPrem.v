(** The premises of composition at two Glue lines in C2's completeness
    model, and the moves its incoherent composition needs: the premises
    of [ckan_at] at one right side hold at every later stage, as do
    those at two Glue lines with the lines of [B] equal, the
    cofibrations agreeing and the equivalences related where they
    hold; a line at the identity stage reads at the stage itself; and
    an [unglue], a type or a term at the instance of a line at [r]
    reads at the stage that reads [r].

    Source: Written here, following C2's OpenWeakGlue.v
    ([ocomp_icom_glue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([icom], p. 449).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKanGlueUng, CartesianGlue.NbeSemPath,
    CartesianGlue.NbeKanFill, CartesianGlue.NbeSimClo,
    CartesianGlue.NbeGlueEval, CartesianGlue.NbeSubst,
    CartesianGlue.NbePerShiftGlue, CartesianGlue.NbeLineStage, CartesianGlue.ComGlue,
    CartesianInterval.InstanceLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianGlue Require Export NbeKanGlueUng.
From Loquat.CartesianGlue Require Import NbeSemPath NbeKanFill NbeSimClo NbeGlueEval NbeSubst
  NbePerShiftGlue NbeLineStage ComGlue.
Import ListNotations.

(** * The premises of composition at every later stage *)

(** The premises of [ckan_at A A'] at one right side. *)
Definition ckan_prem (A A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm) : Prop :=
  dsubst delta r = dsubst delta r1 /\ dsubst delta r' = dsubst delta r1' /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a') /\
  (forall sigma x, cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) /\
  cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) /\
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

(** A stage after a later one is a later one. *)
Lemma sat_later_iff sigma s delta a :
  Semantics.sat (dcomp sigma (dcomp s delta)) a <-> Semantics.sat (dcomp (dcomp sigma s) delta) a.
Proof. apply Semantics.sat_ext; intros n; symmetry; apply dcomp_assoc. Qed.

Lemma seq_later_cons x sigma s delta :
  seq (dscons x (dcomp (dcomp sigma s) delta)) (dscons x (dcomp sigma (dcomp s delta))).
Proof. apply dscons_seq, dcomp_assoc. Qed.

Lemma seq_shift_cons s delta r :
  seq (dcomp s (dscons (dsubst delta r) delta)) (dscons (dsubst (dcomp s delta) r) (dcomp s delta)).
Proof. intros [| n]; [cbn; symmetry; apply dsubst_dcomp | reflexivity]. Qed.

(** A tube at a stage after a later one is the tube at the composite. *)
Lemma comp_eq_ctube_later t rho delta sigma s x : cereg rho ->
  comp_eq (ctube t rho delta (dcomp sigma s) x) (ctube t (cenv_shift s rho) (dcomp s delta) sigma x).
Proof.
  intros G; unfold ctube; apply comp_eq_eval;
    [apply ceenv_sym, ceenv_shift_comp, G | apply seq_later_cons].
Qed.

(** The premises hold at every later stage where they hold. *)
Lemma ckan_prem_shift A A' rho rho' delta r r1 r' r1' a a' t t' b b' s :
  cereg rho -> cereg rho' ->
  ckan_prem A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ckan_prem A A' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) r r1 r' r1' a a' t t' b b'.
Proof.
  intros G G' (Er & Er' & Ea & HA & Hb & Ht & Htb).
  assert (GS : forall E sigma, cereg E -> cereg (cenv_shift sigma (cenv_shift s E)))
    by (intros; do 2 apply cereg_shift; assumption).
  split; [rewrite !dsubst_dcomp, Er; reflexivity |].
  split; [rewrite !dsubst_dcomp, Er'; reflexivity |].
  split; [intros sigma; rewrite !sat_later_iff; apply Ea |].
  split.
  { intros sigma x.
    refine (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
      (cereg_shift _ _ G') (GS _ _ G') (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))
      (seq_later_cons _ _ _ _) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G'))
      (seq_later_cons _ _ _ _)) (HA (dcomp sigma s) x)). }
  split.
  { pose proof (cper_shift _ _ _ _ _ s G Hb) as P.
    apply (cper_ext_iff _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
      (seq_shift_cons _ _ _)) in P.
    apply (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G))
      (comp_eq_eval_shift _ _ _ _ G)) in P.
    exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ (cereg_shift _ _ G'))
      (comp_eq_eval_shift _ _ _ _ G') P). }
  split.
  { intros sigma x Hs; apply sat_later_iff in Hs.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _)
      (comp_eq_ctube_later _ _ _ _ _ _ G) (comp_eq_ctube_later _ _ _ _ _ _ G')
      (creg_eval _ _ _ (GS _ _ G)) (creg_eval _ _ _ (GS _ _ G')) (Ht (dcomp sigma s) x Hs)). }
  intros sigma Hs; apply sat_later_iff in Hs.
  pose proof (Htb (dcomp sigma s) Hs) as P.
  rewrite (dsubst_seq _ _ r (dcomp_assoc sigma s delta)) in P.
  refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _)
    (comp_eq_ctube_later _ _ _ _ _ _ G) _ (creg_eval _ _ _ (GS _ _ G))
    (creg_shift _ _ (creg_eval _ _ _ (cereg_shift _ _ G))) P).
  eapply comp_eq_trans; [apply comp_eq_eval_shift, G |].
  eapply comp_eq_trans; [apply comp_eq_eval2, G |].
  apply comp_eq_sym, comp_eq_eval_shift, cereg_shift, G.
Qed.

(** * The premises at two Glue lines *)

(** The premises of composition at two Glue lines, with the lines of
    [B] equal, the cofibrations agreeing and the equivalences related
    where they hold, at every point of the line. *)
Definition ic_hyps (a : cof) (T : ty) (f : tm) (B : ty) (a' : cof) (T' : ty) (f' : tm) (B' : ty)
  (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim) (c c' : cof) (t t' b b' : tm) : Prop :=
  ckan_prem (TGlue a T f B) (TGlue a' T' f' B') rho rho' delta r r1 r' r1' c c' t t' b b' /\
  (forall sigma x, cteq B (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     B' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) /\
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a)
     = decide [] (csubst (dscons x (dcomp sigma delta)) a')) /\
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a) = true ->
     cper (equiv T B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ceval f (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
       (ceval f' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))).

Lemma ic_hyps_shift a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' s :
  cereg rho -> cereg rho' ->
  ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  ic_hyps a T f B a' T' f' B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)
    r r1 r' r1' c c' t t' b b'.
Proof.
  intros G G' (P & HB & Da & HE).
  assert (GS : forall E sigma, cereg E -> cereg (cenv_shift sigma (cenv_shift s E)))
    by (intros; do 2 apply cereg_shift; assumption).
  assert (Ec : forall sigma x e, csubst (dscons x (dcomp sigma (dcomp s delta))) e
                 = csubst (dscons x (dcomp (dcomp sigma s) delta)) e)
    by (intros; apply csubst_ext; intros n; symmetry; apply seq_later_cons).
  split; [exact (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' P) |].
  split.
  { intros sigma x.
    refine (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
      (cereg_shift _ _ G') (GS _ _ G') (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))
      (seq_later_cons _ _ _ _) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G'))
      (seq_later_cons _ _ _ _)) (HB (dcomp sigma s) x)). }
  split; [intros sigma x; rewrite !Ec; apply Da |].
  intros sigma x Hs; rewrite Ec in Hs.
  refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (GS _ _ G)
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_later_cons _ _ _ _) _ _
    (creg_eval _ _ _ (GS _ _ G)) (creg_eval _ _ _ (GS _ _ G')) (HE (dcomp sigma s) x Hs));
    apply comp_eq_eval; first [apply ceenv_sym, ceenv_shift_comp; assumption | apply seq_later_cons].
Qed.

(** * Moving between a line at the identity and a stage *)

Lemma seq_dvar_cons x delta : seq (dscons x (dcomp dvar delta)) (dscons x delta).
Proof. apply dscons_seq, dcomp_id_l. Qed.

Lemma cteq_line_dvar A A' rho rho' delta x : cereg rho -> cereg rho' ->
  cteq A (cenv_shift dvar rho) (dscons x (dcomp dvar delta))
    A' (cenv_shift dvar rho') (dscons x (dcomp dvar delta)) ->
  cteq A rho (dscons x delta) A' rho' (dscons x delta).
Proof.
  intros G G'; exact (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G
    (cereg_shift _ _ G') G' (ceenv_shift_id _ G) (seq_dvar_cons _ _) (ceenv_shift_id _ G')
    (seq_dvar_cons _ _))).
Qed.

Lemma comp_eq_line_dvar t rho delta x : cereg rho ->
  comp_eq (ceval t (cenv_shift dvar rho) (dscons x (dcomp dvar delta))) (ceval t rho (dscons x delta)).
Proof. intros G; apply comp_eq_eval; [apply ceenv_shift_id, G | apply seq_dvar_cons]. Qed.

Lemma cper_line_dvar X t t' rho rho' delta x : cereg rho -> cereg rho' ->
  cper X (cenv_shift dvar rho) (dscons x (dcomp dvar delta))
    (ceval t (cenv_shift dvar rho) (dscons x (dcomp dvar delta)))
    (ceval t' (cenv_shift dvar rho') (dscons x (dcomp dvar delta))) ->
  cper X rho (dscons x delta) (ceval t rho (dscons x delta)) (ceval t' rho' (dscons x delta)).
Proof.
  intros G G' P.
  exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) (seq_dvar_cons _ _)
    (comp_eq_line_dvar _ _ _ _ G) (comp_eq_line_dvar _ _ _ _ G')
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.

Lemma csubst_line_dvar e x delta : csubst (dscons x (dcomp dvar delta)) e = csubst (dscons x delta) e.
Proof. apply csubst_ext, seq_dvar_cons. Qed.

(** * The [unglue] of an instance of a Glue type *)

(** An [unglue] along the instance of a Glue line at [r] reads as the
    [unglue] along the line at the stage that reads [r]. *)
Lemma csim_unglue1 a f b r rho delta :
  csim (cunglue (csubst1 r a) rho delta (ceval (tm_dsubst1 r f) rho delta) (ceval b rho delta))
    (cunglue a rho (dcomp delta (dscons r dvar)) (ceval f rho (dcomp delta (dscons r dvar)))
       (ceval b rho delta)).
Proof.
  exact (cclo_sim_unglue _ TBool _ TBool _ _ _ TBool _ TBool _ _ _ _
    (cclo_sim_dsubst_r (TGlue a TBool f TBool) (dscons r dvar) rho delta) (csim_refl _)).
Qed.

Lemma comp_eq_unglue1 a f b r rho delta :
  comp_eq (cunglue a rho (dcomp delta (dscons r dvar)) (ceval f rho (dcomp delta (dscons r dvar)))
       (ceval b rho delta))
    (cung a f rho (dscons (dsubst delta r) delta) (ceval b rho delta)).
Proof. apply comp_eq_unglue_eval; [apply ceenv_refl | apply seq_sym, seq_dsubst1]. Qed.

Lemma cper_l_unglue1 X E0 D0 a f b r rho delta d : cereg E0 -> cereg rho ->
  cper X E0 D0 (cung a f rho (dscons (dsubst delta r) delta) (ceval b rho delta)) d ->
  cper X E0 D0 (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta) d.
Proof.
  intros G0 G P.
  assert (R : forall m, creg (cunglue m rho delta (ceval (tm_dsubst1 r f) rho delta) (ceval b rho delta)))
    by (intros; apply creg_unglue; apply creg_eval, G).
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G)) _).
  refine (cper_l_sim _ _ _ _ _ _ G0 (R _) (csim_unglue1 _ _ _ _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G0 (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_unglue1 _ _ _ _ _ _)) P).
Qed.

Lemma cper_r_unglue1 X E0 D0 a f b r rho delta d : cereg E0 -> cereg rho ->
  cper X E0 D0 d (cung a f rho (dscons (dsubst delta r) delta) (ceval b rho delta)) ->
  cper X E0 D0 d (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta).
Proof.
  intros G0 G P.
  assert (R : forall m, creg (cunglue m rho delta (ceval (tm_dsubst1 r f) rho delta) (ceval b rho delta)))
    by (intros; apply creg_unglue; apply creg_eval, G).
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G)) _).
  refine (cper_r_sim _ _ _ _ _ _ G0 (R _) (csim_unglue1 _ _ _ _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ G0 (creg_unglue _ _ _ _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_unglue1 _ _ _ _ _ _)) P).
Qed.

(** * Moving between an instance at [r] and the stage that reads [r] *)

Lemma entails_nil_sat k e : entails [] (csubst k e) -> Semantics.sat k e.
Proof. intros He; apply decide_csubst, decide_complete, He. Qed.

Lemma cper_ty1 X r E D c c' : cereg E ->
  cper (ty_dsubst1 r X) E D c c' <-> cper X E (dscons (dsubst D r) D) c c'.
Proof. intros G; exact (cper_ty_dsubst_seq _ _ _ _ _ _ _ G (seq_sym _ _ (seq_dsubst1 D r))). Qed.

Lemma cteq_ty1 X X' r E E' D : cereg E -> cereg E' ->
  cteq X E (dscons (dsubst D r) D) X' E' (dscons (dsubst D r) D) ->
  cteq (ty_dsubst1 r X) E D (ty_dsubst1 r X') E' D.
Proof.
  intros G G'; exact (proj2 (cteq_ty_dsubst_seq _ _ _ _ _ _ _ G G' (seq_sym _ _ (seq_dsubst1 D r)))).
Qed.

Lemma cper_l_tm1 X E0 D0 t r rho0 D d : cereg E0 -> cereg rho0 -> creg d ->
  cper X E0 D0 (ceval t rho0 (dscons (dsubst D r) D)) d ->
  cper X E0 D0 (ceval (tm_dsubst1 r t) rho0 D) d.
Proof.
  intros G0 G Rd; exact (proj2 (cper_l_dsubst _ _ _ _ _ _ _ _ _ G0 G Rd (seq_sym _ _ (seq_dsubst1 D r)))).
Qed.

Lemma cper_r_tm1 X E0 D0 t r rho0 D d : cereg E0 -> cereg rho0 -> creg d ->
  cper X E0 D0 d (ceval t rho0 (dscons (dsubst D r) D)) ->
  cper X E0 D0 d (ceval (tm_dsubst1 r t) rho0 D).
Proof.
  intros G0 G Rd; exact (proj2 (cper_r_dsubst _ _ _ _ _ _ _ _ _ G0 G Rd (seq_sym _ _ (seq_dsubst1 D r)))).
Qed.
