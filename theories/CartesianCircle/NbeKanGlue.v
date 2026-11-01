(** The Kan predicate of C3's completeness model at two Glue types off
    their cofibrations along the line. Composition there is evaluated
    stage by stage: as composition in [T] at the stages where [∀z.α]
    holds, as the aligned composition [com_glue] elsewhere. So each
    side's composition is glued to the other side's [com_glue]: at a
    stage where [∀z.α] holds by the aligned composition on its
    cofibration (NbeKanAlign.v) and the Kan predicate of [T], elsewhere
    by the two aligned compositions related as incoherent compositions
    (NbeKanIcom.v). The two compositions are then related through the
    two [com_glue]s, and the boundary conclusions come from the
    incoherent composition related to the other tube.

    Source: Written here, following C2's NbeKanGlue.v (CartesianGlue),
    unchanged but for [csubst_cshift], restated from C2's
    ModelComPath.v; C2's file follows C2's OpenKanGlue.v ([kan_comp_glue]),
    for the definitions of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (the aligned composition at Glue types,
    p. 449), read in the completeness model by gluing (NbeSplit.v's
    [cper_split]).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanAlign, CartesianCircle.NbeKanExt,
    CartesianCircle.NbeKanIcomTube, CartesianCircle.NbeKanIcomAlign,
    CartesianCircle.NbeSplit, CartesianCircle.NbeLineInstance,
    CartesianCircle.NbeLineStage, CartesianCircle.NbeSubst,
    CartesianCircle.NbePerShift, CartesianCircle.NbePerShiftGlue,
    CartesianCircle.NbeSemUnglue, CartesianCircle.ComGlue,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export NbeKanAlign.
From Loquat.CartesianCircle Require Import NbeKanExt NbeKanIcomTube NbeKanIcomAlign NbeSplit
  NbeLineInstance NbeLineStage NbeSubst NbePerShift NbePerShiftGlue NbeSemUnglue ComGlue.
Import ListNotations.

(** Substituting in a shifted cofibration (C2's ModelComPath.v). *)
Lemma csubst_cshift tau a : csubst tau (cshift a) = csubst (fun n => tau (S n)) a.
Proof. unfold cshift; rewrite csubst_comp; apply csubst_ext; reflexivity. Qed.

(** * Composition at a Glue type, stage by stage *)

(** At a stage, composition at a Glue type reads, up to the fuel,
    composition in [T] where [∀z.α] holds there, and [com_glue]
    elsewhere. *)
Lemma rcof_com_glue a T f B r r' c t b rho delta sigma : cereg rho ->
  rcof (fun m => ceval (com (TGlue a T f B) r r' c t b) rho delta m sigma)
    (fun m => comp_shift sigma (ceval (if decide [] (csubst (dcomp sigma delta) (call a))
       then com T r r' c t b else com_glue a T f B r r' c t b) rho delta) m dvar).
Proof.
  intros G; apply rcof_branch; [exact G |]; intros n; unfold ceval.
  change (eval (S n) (com (TGlue a T f B) r r' c t b) (cat rho (S n)) delta sigma)
    with (if decide [] (csubst (dcomp sigma delta) (call a))
          then eval n (com T r r' c t b) (cat rho (S n)) delta sigma
          else eval n (com_glue a T f B r r' c t b) (cat rho (S n)) delta sigma).
  destruct (decide _ _); reflexivity.
Qed.

(** * One composition data *)

Section Glue.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).

Let W := tsplit (cshift c) t (cshift (call a)) (fill T r c t b).
Let W' := tsplit (cshift c') t' (cshift (call a')) (fill T' r1 c' t' b').
Let X := ty_dsubst1 r' (TGlue a T f B).
Let L := com (TGlue a T f B) r r' c t b.
Let R := com (TGlue a' T' f' B') r1 r1' c' t' b'.
Let gL := com_glue a T f B r r' c t b.
Let gR := com_glue a' T' f' B' r1 r1' c' t' b'.

Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KT : forall s, Semantics.sat (dcomp s delta) (call a) ->
     forall sigma y, ckan_at (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta))))
  (KTs : forall s, Semantics.sat (dcomp s delta) (call a) ->
     ckan_at T T' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (Kic : ic_kan a T f B a' T' f' B' rho rho' delta r r1 r' r1'
     (cor c (call a)) (cor c' (call a')) W W' b b')
  (Kics : forall s, Semantics.sat (dcomp s delta) (call a) ->
     ic_kan a T f B a' T' f' B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) r r1 r' r1'
       (cor c (call a)) (cor c' (call a')) W W' b b').

Lemma gk_hyps :
  ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a')) W W' b b'.
Proof. exact (ica_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KT). Qed.

Lemma gk_line : cteq X rho delta X rho delta.
Proof. exact (ict_line1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H). Qed.

(** The two aligned compositions, as incoherent compositions. *)
Lemma gk_rel : cper X rho delta (ceval gL rho delta) (ceval gR rho' delta).
Proof. exact (cper_icom_kan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' gk_hyps Kic). Qed.

(** The line at every later stage. *)
Lemma gk_line_s s : cteq X (cenv_shift s rho) (dcomp s delta) X (cenv_shift s rho) (dcomp s delta).
Proof.
  exact (ict_line1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H)).
Qed.

(** Where [∀z.α] holds at a later stage, the aligned composition there
    is related to the composition in [T]. *)
Lemma gk_on s : Semantics.sat (dcomp s delta) (call a) ->
  cper X (cenv_shift s rho) (dcomp s delta) (ceval gL (cenv_shift s rho) (dcomp s delta))
    (ceval (com T r r' c t b) (cenv_shift s rho) (dcomp s delta)).
Proof.
  intros Hs.
  exact (cper_com_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G)
    (cereg_shift _ _ G') (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H)
    (ckan_fill_later _ _ _ _ _ _ s G G' KT) (KTs s Hs) (ckan_call_later _ _ _ _ _ _ s G G' KTs)
    (Kics s Hs) Hs).
Qed.

(** There the two compositions in [T] are related at the Glue line. *)
Lemma gk_T s : Semantics.sat (dcomp s delta) (call a) ->
  cper X (cenv_shift s rho) (dcomp s delta) (ceval (com T r r' c t b) (cenv_shift s rho) (dcomp s delta))
    (ceval (com T' r1 r1' c' t' b') (cenv_shift s rho') (dcomp s delta)).
Proof.
  intros Hs.
  pose proof (ica_prem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H s Hs)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (KTs s Hs _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (P & _).
  apply (cper_ty1 _ _ _ _ _ _ (cereg_shift _ _ G)).
  apply (proj2 (cper_glue_on _ _ _ _ _ _ _ _ (proj2 (decide_csubst _ _) (sat_call_point _ _ _ Hs)))).
  exact P.
Qed.

(** The left composition glued to the right [com_glue]. *)
Lemma gk_left : cper X rho delta (ceval L rho delta) (ceval gR rho' delta).
Proof.
  pose proof gk_rel as P.
  apply (cglue X rho delta _ _ G gk_line (creg_eval _ _ _ G)).
  - exact (cper_trans _ _ _ _ _ _ _ _ _ gk_line (cper_sym _ _ _ _ _ _ _ _ gk_line P) P).
  - intros sigma; pose proof (cper_shift X _ _ _ _ sigma G P) as Ps.
    exists (comp_shift sigma (ceval (if decide [] (csubst (dcomp sigma delta) (call a))
      then com T r r' c t b else gL) rho delta)).
    split; [| left; exact (rcof_com_glue _ _ _ _ _ _ _ _ _ _ _ sigma G)].
    destruct (decide [] (csubst (dcomp sigma delta) (call a))) eqn:Hd; [| exact Ps].
    apply decide_csubst in Hd.
    refine (cper_trans _ _ _ _ _ _ _ _ _ (gk_line_s sigma) _ Ps).
    apply (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))).
    apply (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))).
    exact (cper_sym _ _ _ _ _ _ _ _ (gk_line_s sigma) (gk_on sigma Hd)).
Qed.

(** The right composition glued to the left [com_glue]. *)
Lemma gk_right : cper X rho delta (ceval R rho' delta) (ceval gL rho delta).
Proof.
  pose proof gk_rel as P.
  apply (cglue X rho delta _ _ G gk_line (creg_eval _ _ _ G')).
  - exact (cper_trans _ _ _ _ _ _ _ _ _ gk_line P (cper_sym _ _ _ _ _ _ _ _ gk_line P)).
  - intros sigma; pose proof (cper_shift X _ _ _ _ sigma G P) as Ps.
    exists (comp_shift sigma (ceval (if decide [] (csubst (dcomp sigma delta) (call a'))
      then com T' r1 r1' c' t' b' else gR) rho' delta)).
    split; [| left; exact (rcof_com_glue _ _ _ _ _ _ _ _ _ _ _ sigma G')].
    destruct (decide [] (csubst (dcomp sigma delta) (call a'))) eqn:Hd;
      [| exact (cper_sym _ _ _ _ _ _ _ _ (gk_line_s sigma) Ps)].
    apply decide_csubst, (ica_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H sigma) in Hd.
    apply (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G'))).
    apply (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G))).
    exact (cper_sym _ _ _ _ _ _ _ _ (gk_line_s sigma)
      (cper_trans _ _ _ _ _ _ _ _ _ (gk_line_s sigma) (gk_on sigma Hd) (gk_T sigma Hd))).
Qed.

Lemma gk_left_l : cper X rho delta (ceval L rho delta) (ceval gL rho delta).
Proof. exact (cper_trans _ _ _ _ _ _ _ _ _ gk_line gk_left (cper_sym _ _ _ _ _ _ _ _ gk_line gk_rel)). Qed.

(** So the two compositions are related. *)
Theorem gk_com : cper X rho delta (ceval L rho delta) (ceval R rho' delta).
Proof. exact (cper_trans _ _ _ _ _ _ _ _ _ gk_line gk_left_l (cper_sym _ _ _ _ _ _ _ _ gk_line gk_right)). Qed.

(** Where [β] holds, the left composition is related to the other tube
    at [r']. *)
Theorem gk_tube : Semantics.sat delta c ->
  cper X rho delta (ceval L rho delta) (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Hc; pose proof H as ((_ & Er' & Ec & _) & _).
  assert (Hc' : Semantics.sat delta c').
  { apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), (Ec dvar),
      (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Hc. }
  pose proof (cper_trans _ _ _ _ _ _ _ _ _ gk_line gk_left_l
    (cper_icom_tube_kan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' gk_hyps Kic
       (or_introl (or_introl Hc)))) as P.
  apply (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
    (ccof_split_l _ _ _ _ _ _ G' (sat_entails_nil delta (cor c' (call a')) (or_introl Hc')))) in P.
  apply (proj1 (cper_r_dsubst _ _ _ _ _ _ _ _ (dscons (dsubst delta r1') delta) G G'
    (creg_eval _ _ _ G) (seq_sym _ _ (seq_dsubst1 delta r1')))) in P.
  rewrite Er'.
  refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_split_l _ _ _ _ _ _ G' _) P).
  rewrite csubst_cshift; exact (sat_entails_nil _ _ Hc').
Qed.

(** Along a trivial direction, the left composition is related to the
    other base. *)
Theorem gk_base : dsubst delta r = dsubst delta r' ->
  cper X rho delta (ceval L rho delta) (ceval b' rho' delta).
Proof.
  intros Hr.
  refine (cper_trans _ _ _ _ _ _ _ _ _ gk_line gk_left_l (cper_trans _ _ _ _ _ _ _ _ _ gk_line
    (cper_icom_tube_kan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' gk_hyps Kic (or_intror Hr))
    (ict_base_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' gk_hyps Hr))).
Qed.

End Glue.

(** * The case at two Glue types *)

(** Two Glue lines are Kan, given the lines of [B] equal, the
    cofibrations agreeing and the equivalences related at every point
    of the line, the Kan predicate of [T] where [∀z.α] holds, and the
    premises of the incoherent composition that the fibers and the
    line of [B] give, for the aligned composition's widened tube, at
    every stage where [∀z.α] holds and at the stage itself. *)
Theorem ckan_at_glue_glue a T f B a' T' f' B' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, cteq B (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     B' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) ->
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a)
     = decide [] (csubst (dscons x (dcomp sigma delta)) a')) ->
  (forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a) = true ->
     cper (equiv T B) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ceval f (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
       (ceval f' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)))) ->
  (forall s, Semantics.sat (dcomp s delta) (call a) ->
     forall sigma y, ckan_at (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta)))) ->
  (forall s, Semantics.sat (dcomp s delta) (call a) ->
     ckan_at T T' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)) ->
  (forall r r1 r' r1' c c' t t' b b',
     ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
     ic_kan a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a'))
       (tsplit (cshift c) t (cshift (call a)) (fill T r c t b))
       (tsplit (cshift c') t' (cshift (call a')) (fill T' r1 c' t' b')) b b') ->
  (forall s, Semantics.sat (dcomp s delta) (call a) -> forall r r1 r' r1' c c' t t' b b',
     ic_hyps a T f B a' T' f' B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)
       r r1 r' r1' c c' t t' b b' ->
     ic_kan a T f B a' T' f' B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)
       r r1 r' r1' (cor c (call a)) (cor c' (call a'))
       (tsplit (cshift c) t (cshift (call a)) (fill T r c t b))
       (tsplit (cshift c') t' (cshift (call a')) (fill T' r1 c' t' b')) b b') ->
  ckan_at (TGlue a T f B) (TGlue a' T' f' B') rho rho' delta.
Proof.
  intros G G' HB Da HE KT KTs Kic Kics r r1 r' r1' c c' t t' b b' Er Er' Ec HA Hb Ht Htb.
  assert (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
    by exact (conj (conj Er (conj Er' (conj Ec (conj HA (conj Hb (conj Ht Htb))))))
                (conj HB (conj Da HE))).
  pose proof (fun s Hs => Kics s Hs _ _ _ _ _ _ _ _ _ _
    (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H)) as Ks.
  pose proof (Kic _ _ _ _ _ _ _ _ _ _ H) as K0.
  split; [| split].
  - exact (proj1 (cper_ty1 _ _ _ _ _ _ G)
      (gk_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KT KTs K0 Ks)).
  - intros Hc; exact (proj1 (cper_ty1 _ _ _ _ _ _ G)
      (gk_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KT KTs K0 Ks Hc)).
  - intros Hr; exact (proj1 (cper_ty1 _ _ _ _ _ _ G)
      (gk_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KT KTs K0 Ks Hr)).
Qed.
