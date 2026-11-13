(** A composition at a sum keeps the heads it reads, in C5's
    completeness model. Where the base of a composition at [TSum A B]
    and its tube on the cofibration are related at the sum, as the Kan
    predicate's premises give them ([ckan_prem]), every stage of the
    composition is [cstab] ([cstab_com_sum]): an injection into a part
    read at a stage is read at every later stage ([stab_part_later]),
    and no identity pair is read ([stab_no_idp]). At each stage the
    composition reads its base along a trivial direction, its tube at
    the target on the cofibration, and otherwise the injection of the
    composition at the part, which reads one only where the base and
    the tube at every clause do (NbeComSum.v); the heads of the base
    and the tube persist since they are related at the sum
    (NbeSumHead.v's [cper_sum_cstab]), and the tube's at a stage that
    stays off the cofibration by NbeKanSumLaws.v's [tube_part_later]. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSumLaws.v, the heads of
    a tube persisting across later stages ([tube_part_later]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeSumOutPart NbeComSum NbeSumHead NbeKanIcomPrem NbeStageCases NbeCperStat NbeShiftSumId.

(** * Heads of a composition at a sum *)

(** The composition at a sum reads an injection into a part only where
    its base and its tube at every clause do, and never an identity
    pair. *)
Lemma vcom_sum_part_inv bp n A B rho d r r' a T w :
  is_rpart bp (vcom_sum n A B rho d r r' a T w) = true ->
  exists n', n = S n' /\ is_rpart bp (w dvar) = true /\ clauses_forall (stuck_clauses a) T (is_rpart bp) = true.
Proof.
  destruct n as [| n]; [destruct bp; discriminate |]; intros H; exists n; split; [reflexivity |].
  cbn [vcom_sum] in H.
  destruct bp; cbn [is_rpart spart] in *; destruct (w dvar); try discriminate;
    repeat match type of H with context [if ?c then _ else _] => destruct c eqn:?; try discriminate end;
    repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    auto.
Qed.

Lemma vcom_sum_ridpair n A B rho d r r' a T w :
  is_ridpair (vcom_sum n A B rho d r r' a T w) = false.
Proof.
  destruct n as [| n]; [reflexivity |]; cbn [vcom_sum].
  destruct (w dvar); try reflexivity;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

(** A clause of the tube reading an injection is the tube at the
    clause's stage reading it. *)
Lemma tube_clause_rpart_inv bp t rho delta sigma C n : cereg rho ->
  is_rpart bp (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) n
                 (dcomp dvar (face_mgu C))) = true ->
  cpart bp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)).
Proof.
  intros G H; apply cpart_iff; exists (S n).
  rewrite (is_rpart_rrel bp _ _ ((proj2 (creg_eval t _ (dup (dcomp sigma delta))
    (cereg_shift _ _ (cereg_shift _ _ G)))) n _ _ (dcomp_id_l _))) in H.
  refine (rle_rpart _ _ _ (proj2 (com_tube_le n t rho delta sigma (face_mgu C) G)) _).
  refine (rle_rpart _ _ _ _ H); unfold ceval.
  apply (proj1 (fuel_mono n n (le_n n))); [| apply seq_refl].
  exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho n (S n) G (le_S _ _ (le_n n))))).
Qed.

(** A computation related at a sum reads no identity pair. *)
Lemma cper_sum_no_idp A0 B0 E D c c' m : cereg E -> cper (TSum A0 B0) E D c c' -> is_ridpair (c m dvar) = false.
Proof.
  intros G0 H; destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc').
  destruct (cper_sum_elim _ _ _ _ _ _ G0 H) as (S & _).
  pose proof (comp_eq_ren_id_dvar c Rc) as Ec.
  assert (Mu : cmono (cren (fun n => n) (comp_shift dvar c))) by apply creg_ren, creg_shift, Rc.
  assert (Mu' : cmono (cren (fun n => n) (comp_shift dvar c'))) by apply creg_ren, creg_shift, Rc'.
  destruct (sum_at_heads _ _ _ _ Mu Mu' (S (fun n => n) dvar)) as (_ & _ & I).
  destruct (c m dvar) eqn:Q; try reflexivity; exfalso.
  pose proof (proj2 (Ec m dvar)) as L; rewrite Q in L.
  destruct (cren (fun n => n) (comp_shift dvar c) m dvar) eqn:Q'; try contradiction.
  apply (I c1); exists m, r0; exact Q'.
Qed.

(** Injections read are read by cofinal readings, and a shift reads
    one where the computation does at its stage. *)
Lemma rcof_rpart bp f g : rcof f g -> (exists m, is_rpart bp (f m) = true) -> exists m, is_rpart bp (g m) = true.
Proof. intros (F & _) (m & H); destruct (F m) as (m' & L); exists m'; exact (rle_rpart _ _ _ L H). Qed.

Lemma cpart_stage bp c sigma : creg c -> cpart bp (comp_shift sigma c) <-> exists m, is_rpart bp (c m sigma) = true.
Proof.
  intros Rc; rewrite cpart_iff; split; intros (m & H); exists m;
    [refine (eq_trans (eq_sym (is_rpart_rrel bp _ _ ((proj2 Rc) m _ _ (dcomp_id_l sigma)))) H)
    | refine (eq_trans (is_rpart_rrel bp _ _ ((proj2 Rc) m _ _ (dcomp_id_l sigma))) H)].
Qed.

(** * The heads of a composition at a sum persist *)

Section Stab.

Variables (l : nat) (A B X' : ty) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
(** The premises of the Kan predicate at the sum. *)
Hypotheses (G : cereg rho)
  (P : ckan_prem l (TSum A B) X' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := ceval (com (TSum A B) r r' a t b) rho delta.
Let Wc := ceval b rho delta.

(** The base and the tube on the cofibration keep their heads and read
    no identity pair, and the tube at the source has the base's heads. *)
Lemma stab_base sigma : cstab (comp_shift sigma Wc) /\ forall m, is_ridpair (comp_shift sigma Wc m dvar) = false.
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  pose proof (cper_shift _ _ _ _ _ sigma G PB) as H.
  split; [exact (cper_sum_cstab _ _ _ _ _ _ (cereg_shift _ _ G) H) |].
  intros m; exact (cper_sum_no_idp _ _ _ _ _ _ m (cereg_shift _ _ G) H).
Qed.

Lemma stab_tube sigma x : Semantics.sat (dcomp sigma delta) a ->
  cstab (ctube t rho delta sigma x) /\ forall m, is_ridpair (ctube t rho delta sigma x m dvar) = false.
Proof.
  intros Hs; destruct P as (_ & _ & _ & _ & _ & PT & _).
  pose proof (PT sigma x Hs) as H.
  split; [exact (cper_sum_cstab _ _ _ _ _ _ (cereg_shift _ _ G) H) |].
  intros m; exact (cper_sum_no_idp _ _ _ _ _ _ m (cereg_shift _ _ G) H).
Qed.

Lemma stab_tube_base bp sigma : Semantics.sat (dcomp sigma delta) a ->
  cpart bp (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) -> cpart bp (comp_shift sigma Wc).
Proof.
  intros Hs Hp; destruct P as (_ & _ & _ & _ & _ & _ & PTB).
  exact (proj1 (cper_sum_part bp _ _ _ _ _ _ (cereg_shift _ _ G) (PTB sigma Hs) Hp)).
Qed.

(** On the cofibration and along a direction not trivial, the
    composition reads its tube at the target. *)
Lemma stab_read_tube sigma :
  dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
  decide nil (csubst (dcomp sigma delta) a) = true ->
  rcof (fun m => L m sigma) (fun m => ctube t rho delta sigma (dsubst (dcomp sigma delta) r') m dvar).
Proof.
  intros Hr Ha.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  set (y := dsubst (dcomp sigma delta) r'); set (E := cenv_shift dshift (cenv_shift sigma rho)).
  assert (GE : cereg E) by (apply cereg_shift, Gs).
  assert (Q : comp_eq (comp_shift (dscons y dvar) (ceval t E (dup (dcomp sigma delta))))
                (ctube t rho delta sigma y)).
  { apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
    - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ Gs) (ceenv_shift_seq _ _ _ Gs (dshift_seq y dvar))).
    - exact (seq_sim_cons y _ _ _ (dcomp_id_l _)). }
  refine (rcof_trans _ _ _ (rcof_com_sum_tube A B r r' a t b rho delta sigma G Hr Ha) _).
  refine (rcof_trans _ (fun m => ceval t E (dup (dcomp sigma delta)) m (dcomp dvar (dscons y dvar))) _ _ _).
  - pose proof (creg_eval t E (dup (dcomp sigma delta)) GE) as (_ & Rt).
    split; intros m; exists m;
      [exact (proj1 (rrel_req _ _ (Rt m _ _ (seq_sym _ _ (dcomp_id_l _)))))
      | exact (proj1 (rrel_req _ _ (Rt m _ _ (dcomp_id_l _))))].
  - apply rcof_req; intros m; exact (Q m dvar).
Qed.

(** The composition reads an injection at a stage where, in the case
    the stage falls in, the part it reads there does. *)
Lemma stab_finish bp tau :
  (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r') = true -> cpart bp (comp_shift tau Wc)) ->
  (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r') = false ->
   decide nil (csubst (dcomp tau delta) a) = true ->
   cpart bp (ctube t rho delta tau (dsubst (dcomp tau delta) r'))) ->
  (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r') = false ->
   decide nil (csubst (dcomp tau delta) a) = false ->
   cpart bp (comp_shift tau Wc) /\
   forall C, In C (stuck_clauses (csubst (dcomp tau delta) a)) -> clause_ok C = true ->
     cpart bp (ctube t rho delta (face_stage C tau) (face_mgu C 0))) ->
  exists m, is_rpart bp (L m tau) = true.
Proof.
  intros H1 H2 H3.
  destruct (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r')) eqn:Hr.
  - apply (rcof_rpart bp _ _ (rcof_sym _ _ (rcof_com_sum_base A B r r' a t b rho delta tau G Hr))).
    apply cpart_iff, H1; reflexivity.
  - destruct (decide nil (csubst (dcomp tau delta) a)) eqn:Ha.
    + apply (rcof_rpart bp _ _ (rcof_sym _ _ (stab_read_tube tau Hr Ha))).
      apply cpart_iff, H2; reflexivity.
    + destruct (H3 eq_refl eq_refl) as (Hw & HC).
      refine (rcof_rpart bp _ _ (rcof_sym _ _ (rcof_com_sum_part A B r r' a t b rho delta tau G bp Hr Ha Hw _)) _).
      * intros C HIn Ok; exact (tube_clause_rpart bp t rho delta tau C G (HC C HIn Ok)).
      * exists 0; destruct bp; reflexivity.
Qed.

(** An injection read at a stage is read at every later stage: along
    a trivial direction from the base, on the cofibration from the tube
    at the target, and otherwise from the base and the tube at the
    clauses, at the later stage by cases on it. *)
Lemma stab_part_later bp sigma s : (exists m, is_rpart bp (L m sigma) = true) ->
  exists m, is_rpart bp (L m (dcomp s sigma)) = true.
Proof.
  intros H0.
  assert (RW : creg Wc) by apply creg_eval, G.
  assert (BP : cpart bp (comp_shift sigma Wc) -> cpart bp (comp_shift (dcomp s sigma) Wc)).
  { intros Hp; destruct (stab_base sigma) as (Sb & _); destruct (Sb s) as (Sl & Sr & _).
    assert (Hq : cpart bp (comp_shift s (comp_shift sigma Wc))) by (destruct bp; [apply Sl, Hp | apply Sr, Hp]).
    exact (cpart_ext _ _ _ (comp_eq_shift_comp s sigma Wc RW) Hq). }
  assert (Er : forall x, dsubst (dcomp (dcomp s sigma) delta) x = dsubst s (dsubst (dcomp sigma delta) x))
    by (intros x; apply dsubst_dcomp2).
  assert (Hr' : dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = true ->
     dim_eqb (dsubst (dcomp (dcomp s sigma) delta) r) (dsubst (dcomp (dcomp s sigma) delta) r') = true).
  { intros E; apply dim_eqb_spec in E; apply dim_eqb_spec; rewrite !Er, E; reflexivity. }
  assert (Ha' : decide nil (csubst (dcomp sigma delta) a) = true ->
     Semantics.sat (dcomp (dcomp s sigma) delta) a).
  { intros E; apply (proj1 (sat_later_iff s sigma delta a)), decide_csat, decide_dcomp, E. }
  pose proof (fun tau x Hs => proj1 (stab_tube tau x Hs)) as St.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - (* the base *)
    assert (Hp : cpart bp (comp_shift sigma Wc))
      by exact (proj2 (cpart_iff _ _) (rcof_rpart bp _ _ (rcof_com_sum_base A B r r' a t b rho delta sigma G Hr) H0)).
    apply stab_finish; [intros _; exact (BP Hp) | intros F; rewrite (Hr' eq_refl) in F; discriminate
      | intros F; rewrite (Hr' eq_refl) in F; discriminate].
  - destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + (* the tube at the target *)
      set (y := dsubst (dcomp sigma delta) r').
      assert (Ht : cpart bp (ctube t rho delta sigma y))
        by exact (proj2 (cpart_iff _ _) (rcof_rpart bp _ _ (stab_read_tube sigma Hr Ha) H0)).
      pose proof (Ha' eq_refl) as Hs'.
      assert (Ht' : cpart bp (ctube t rho delta (dcomp s sigma) (dsubst (dcomp (dcomp s sigma) delta) r'))).
      { destruct (St sigma y (proj1 (decide_csat _ _) Ha) s) as (Sl & Sr & _).
        assert (Hq : cpart bp (comp_shift s (ctube t rho delta sigma y))) by (destruct bp; [apply Sl, Ht | apply Sr, Ht]).
        refine (cpart_rrel _ _ _ _ Hq); intros m.
        eapply rrel_trans; [apply ctube_stage, G |].
        rewrite Er, dsubst_dcomp, dsubst_id.
        exact (ctube_seq t rho delta _ _ _ m G (dcomp_seq _ _ _ _ (dcomp_id_l s) (seq_refl sigma)) _ _ (seq_refl dvar)). }
      apply stab_finish.
      * intros Hr2; apply (stab_tube_base bp _ Hs'); apply dim_eqb_spec in Hr2; rewrite Hr2; exact Ht'.
      * intros _ _; exact Ht'.
      * intros _ F; apply (proj2 (decide_csat _ _)) in Hs'; rewrite Hs' in F; discriminate.
    + destruct (rcof_rpart bp _ _ (rcof_com_sum_off A B r r' a t b rho delta sigma G Hr Ha) H0) as (m & Hm).
      destruct (vcom_sum_part_inv _ _ _ _ _ _ _ _ _ _ _ Hm) as (n & _ & Hw & HC).
      assert (Hp : cpart bp (comp_shift sigma Wc)) by (apply cpart_iff; exists m; exact Hw).
      assert (Na : ~ Semantics.sat (dcomp sigma delta) a)
        by (intros S; apply (proj2 (decide_csat _ _)) in S; rewrite S in Ha; discriminate).
      assert (HC' : forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
        cpart bp (ctube t rho delta (face_stage C sigma) (face_mgu C 0))).
      { intros C HIn Ok; unfold clauses_forall in HC; rewrite forallb_forall in HC.
        pose proof (HC C HIn) as HC1; rewrite Ok in HC1.
        exact (tube_clause_rpart_inv bp t rho delta sigma C m G HC1). }
      apply stab_finish.
      * intros _; exact (BP Hp).
      * intros _ Ha2; exact (tube_part_later a t rho delta G St bp sigma Na HC' s _ (proj1 (decide_csat _ _) Ha2)).
      * intros _ _; split; [exact (BP Hp) |].
        intros C HIn Ok; exact (tube_clauses_later a t rho delta G St bp sigma Na HC' s C HIn Ok).
Qed.

(** No identity pair is read, since none of the readings it is cofinal
    with is one. *)
Lemma stab_no_idp sigma m : is_ridpair (L m sigma) = false.
Proof.
  destruct (is_ridpair (L m sigma)) eqn:Q; [exfalso | reflexivity].
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - destruct (rcof_com_sum_base A B r r' a t b rho delta sigma G Hr) as (F & _).
    destruct (F m) as (m' & Le).
    pose proof (is_ridpair_le rle_order _ _ Le Q) as Q'; cbv beta in Q'.
    change (comp_shift sigma (ceval b rho delta) m' dvar) with (comp_shift sigma Wc m' dvar) in Q'.
    rewrite (proj2 (stab_base sigma) m') in Q'; discriminate.
  - destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + destruct (stab_read_tube sigma Hr Ha) as (F & _); destruct (F m) as (m' & Le).
      pose proof (is_ridpair_le rle_order _ _ Le Q) as Q'; cbv beta in Q'.
      rewrite (proj2 (stab_tube sigma _ (proj1 (decide_csat _ _) Ha)) m') in Q'; discriminate.
    + destruct (rcof_com_sum_off A B r r' a t b rho delta sigma G Hr Ha) as (F & _).
      destruct (F m) as (m' & Le).
      pose proof (is_ridpair_le rle_order _ _ Le Q) as Q'; cbv beta in Q'.
      rewrite vcom_sum_ridpair in Q'; discriminate.
Qed.

(** So the composition keeps its heads at every stage. *)
Theorem cstab_com_sum sigma : cstab (comp_shift sigma L).
Proof.
  assert (RL : creg L) by apply creg_eval, G.
  assert (K : forall bp s, cpart bp (comp_shift sigma L) -> cpart bp (comp_shift s (comp_shift sigma L))).
  { intros bp s Hp; apply (cpart_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s sigma L RL))).
    apply (cpart_stage _ _ _ RL), stab_part_later, (cpart_stage _ _ _ RL), Hp. }
  intros s; split; [exact (K true s) | split; [exact (K false s) |]].
  intros cf (m & p & E).
  pose proof (stab_no_idp (dcomp dvar sigma) m) as N.
  change (comp_shift sigma L m dvar) with (L m (dcomp dvar sigma)) in E.
  rewrite E in N; discriminate.
Qed.

End Stab.
