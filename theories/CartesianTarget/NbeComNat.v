(** Kan composition at the natural numbers in C5's completeness model,
    on computations. At each stage a composition at [nat] reads its
    base along a trivial direction, its tube at the target where its
    cofibration holds, and otherwise [rcom_nat] of the normal forms of
    its base and of its tube at the consistent clauses of its
    cofibration: a numeral's constructor where all of them have it,
    recursively, and a neutral [com] below. So the stuck reading has at
    most the constructors its base and every branch share
    ([rcom_nat_shape]), and at least those ([rcom_nat_keep]); a later
    stage that satisfies the cofibration factors through the unifier of
    one of its clauses, so the composition keeps its shape at every
    later stage ([com_nat_numeric]), and two compositions with related
    bases and tubes read the same normal forms ([nat_rel_com]). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComRead.v and NbeComBool.v
    at [bool], whose stuck composition reads a boolean where its base
    and its tube agree on one; at [nat] they agree on a numeral's
    constructors up to some depth, and C5's [nat_rel] asks only that
    later stages keep them ([nsame]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeStageCases.
From Loquat.CartesianTarget Require Export NbeComRead.
Import ListNotations.

(** * Shapes of numerals *)

Lemma nsame_refl u : nsame u u.
Proof.
  induction u; cbn [nsame]; try exact I; [reflexivity |].
  exists u; split; [reflexivity | exact IHu].
Qed.

Lemma nsame_trans u v w : nsame u v -> nsame v w -> nsame u w.
Proof.
  revert v w; induction u; intros v w H1 H2; cbn [nsame] in *; try exact I.
  - subst v; exact H2.
  - destruct H1 as (v' & -> & H1); destruct H2 as (w' & -> & H2).
    exists w'; split; [reflexivity | exact (IHu _ _ H1 H2)].
Qed.

(** * The stuck reading at [nat] *)

Lemma rcom_stuck_nsame A r r' a f b x y : rcom_stuck A r r' a f b = Some x -> nsame x y.
Proof. unfold rcom_stuck; destruct (rsys _ _); intros E; [injection E as <-; exact I | discriminate]. Qed.

Lemma sys_forall_some Cs f p : sys_forall Cs f p = true ->
  forall C, In C Cs -> clause_ok C = true -> exists y, f C = Some y /\ p y = true.
Proof.
  unfold sys_forall; rewrite forallb_forall; intros H C HC Ok; specialize (H C HC); rewrite Ok in H.
  destruct (f C) as [y |]; [eauto | discriminate].
Qed.

Lemma sys_forall_intro Cs f p :
  (forall C, In C Cs -> clause_ok C = true -> exists y, f C = Some y /\ p y = true) ->
  sys_forall Cs f p = true.
Proof.
  intros H; unfold sys_forall; apply forallb_forall; intros C HC.
  destruct (clause_ok C) eqn:Ok; [| reflexivity].
  destruct (H C HC Ok) as (y & -> & Hy); exact Hy.
Qed.

Lemma rsys_some_defined Cs f T : rsys Cs f = Some T ->
  forall C, In C Cs -> clause_ok C = true -> f C <> None.
Proof.
  revert T; induction Cs as [| C0 Cs IH]; intros T; cbn [rsys]; [intros _ _ [] |].
  destruct (clause_ok C0) eqn:Ok0; [destruct (f C0) eqn:E0 |]; destruct (rsys Cs f) eqn:E1;
    intros E; try discriminate;
    intros C [<- | HC] Ok; try congruence; exact (IH _ eq_refl C HC Ok).
Qed.

(** A composition at [nat] that reads something has every branch at a
    consistent clause. *)
Lemma rcom_nat_defined r r' a f b x : rcom_nat r r' a f b = Some x ->
  forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None.
Proof.
  assert (S : forall p, sys_forall (stuck_clauses a) f p = true ->
            forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None)
    by (intros p H C HC Ok; destruct (sys_forall_some _ _ _ H C HC Ok) as (y & E & _); congruence).
  assert (R : forall A b0 x0, rcom_stuck A r r' a f b0 = Some x0 ->
            forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None).
  { intros A b0 x0; unfold rcom_stuck; destruct (rsys _ f) eqn:E;
      [intros _; exact (rsys_some_defined _ _ _ E) | discriminate]. }
  destruct b; cbn [rcom_nat]; intros E; try exact (R _ _ _ E).
  - destruct (sys_forall _ f is_zero) eqn:Z; [exact (S _ Z) | exact (R _ _ _ E)].
  - destruct (sys_forall _ f is_succb) eqn:Z; [exact (S _ Z) | exact (R _ _ _ E)].
Qed.

(** It reads something when its branches at the consistent clauses
    do. *)
Lemma rcom_nat_some r r' a b : forall f,
  (forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C <> None) ->
  exists x, rcom_nat r r' a f b = Some x.
Proof.
  induction b; intros f H;
    assert (R : forall A b0, exists x, rcom_stuck A r r' a f b0 = Some x)
      by (intros A b0; unfold rcom_stuck; destruct (rsys_defined _ _ H) as (T & ->); eexists; reflexivity);
    cbn [rcom_nat]; try apply R.
  - destruct (sys_forall _ f is_zero); [eexists; reflexivity | apply R].
  - destruct (sys_forall _ f is_succb); [| apply R].
    destruct (IHb (fun C => option_map npred (f C))) as (u & ->); [| eexists; reflexivity].
    intros C HC Ok; specialize (H C HC Ok); destruct (f C); [discriminate | contradiction].
Qed.

(** It reads alike from branches that agree at the consistent
    clauses. *)
Lemma rcom_nat_ext_ok r r' a b : forall f g,
  (forall C, In C (stuck_clauses a) -> clause_ok C = true -> f C = g C) ->
  rcom_nat r r' a f b = rcom_nat r r' a g b.
Proof.
  induction b; intros f g H;
    assert (R : forall A b0, rcom_stuck A r r' a f b0 = rcom_stuck A r r' a g b0)
      by (intros A b0; unfold rcom_stuck; rewrite (rsys_ext_ok _ _ _ H); reflexivity);
    cbn [rcom_nat]; try apply R.
  - rewrite (sys_forall_ext_ok _ _ _ _ H), R; reflexivity.
  - rewrite (sys_forall_ext_ok _ _ _ _ H), R.
    rewrite (IHb (fun C => option_map npred (f C)) (fun C => option_map npred (g C))); [reflexivity |].
    intros C HC Ok; rewrite (H C HC Ok); reflexivity.
Qed.

(** It reads cofibrations with one canonical form alike. *)
Lemma rcom_nat_canon r r' a a' b : ccanon a = ccanon a' ->
  forall f, rcom_nat r r' a f b = rcom_nat r r' a' f b.
Proof.
  intros E; induction b; intros f; cbn [rcom_nat]; unfold rcom_stuck; rewrite ?E; try reflexivity.
  rewrite IHb; reflexivity.
Qed.

(** The constructors of what it reads are those of its base and of
    every branch. *)
Lemma rcom_nat_shape r r' a b : forall f x, rcom_nat r r' a f b = Some x ->
  nsame x b /\
  forall C y, In C (stuck_clauses a) -> clause_ok C = true -> f C = Some y -> nsame x y.
Proof.
  induction b; intros f x E; cbn [rcom_nat] in E;
    try (split; [| intros C y _ _ _]; eapply rcom_stuck_nsame; exact E).
  - destruct (sys_forall _ f is_zero) eqn:Z;
      [| split; [| intros C y _ _ _]; eapply rcom_stuck_nsame; exact E].
    injection E as <-; split; [reflexivity |]; intros C y HC Ok Ey.
    destruct (sys_forall_some _ _ _ Z C HC Ok) as (y' & Ey' & Hz); rewrite Ey in Ey'.
    injection Ey' as <-; destruct y; try discriminate; reflexivity.
  - destruct (sys_forall _ f is_succb) eqn:Z;
      [| split; [| intros C y _ _ _]; eapply rcom_stuck_nsame; exact E].
    destruct (rcom_nat r r' a (fun C => option_map npred (f C)) b) as [u |] eqn:Eu; [| discriminate].
    injection E as <-; destruct (IHb _ _ Eu) as (H1 & H2).
    split; [exists b; split; [reflexivity | exact H1] |]; intros C y HC Ok Ey.
    destruct (sys_forall_some _ _ _ Z C HC Ok) as (y' & Ey' & Hz); rewrite Ey in Ey'.
    injection Ey' as <-; destruct y as [] eqn:Hy; try discriminate.
    lazymatch goal with |- nsame _ (tsucc ?y0) =>
      exists y0; split; [reflexivity | apply (H2 C y0 HC Ok); rewrite Ey; reflexivity] end.
Qed.

(** Where its base and every branch have the constructors of [x], so
    does what it reads. *)
Lemma rcom_nat_keep r r' a x : forall f b x', nsame x b ->
  (forall C y, In C (stuck_clauses a) -> clause_ok C = true -> f C = Some y -> nsame x y) ->
  rcom_nat r r' a f b = Some x' -> nsame x x'.
Proof.
  induction x; intros f b x' Hb Hf E; cbn [nsame]; try exact I;
    pose proof (rcom_nat_defined _ _ _ _ _ _ E) as D.
  - cbn [nsame] in Hb; subst b; cbn [rcom_nat] in E.
    rewrite (sys_forall_intro _ f is_zero) in E; [injection E as <-; reflexivity |].
    intros C HC Ok; destruct (f C) as [y |] eqn:Ey; [| exfalso; exact (D C HC Ok Ey)].
    pose proof (Hf C y HC Ok Ey) as Hy; cbn [nsame] in Hy; subst y.
    exists tzero; split; reflexivity.
  - destruct Hb as (b' & -> & Hb); cbn [rcom_nat] in E.
    rewrite (sys_forall_intro _ f is_succb) in E.
    + destruct (rcom_nat r r' a (fun C => option_map npred (f C)) b') as [u |] eqn:Eu;
        [| discriminate].
      injection E as <-; exists u; split; [reflexivity |].
      refine (IHx _ _ _ Hb _ Eu).
      intros C y HC Ok Ey; destruct (f C) as [z |] eqn:Ez; [| discriminate].
      cbn [option_map] in Ey; injection Ey as <-.
      destruct (Hf C z HC Ok Ez) as (z' & -> & Hz); exact Hz.
    + intros C HC Ok; destruct (f C) as [y |] eqn:Ey; [| exfalso; exact (D C HC Ok Ey)].
      exists y; split; [reflexivity |].
      destruct (Hf C y HC Ok Ey) as (y' & -> & _); reflexivity.
Qed.

(** * The stuck composition *)

Lemma eval_com_nat n r r' a t b rho delta sigma :
  eval (S n) (com TNat r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else rstuck_nat (dsubst d r) (dsubst d r') (csubst d a) T (eval n b rho delta sigma).
Proof. reflexivity. Qed.

Lemma rstuck_nat_nf r r' a t b : rstuck_nat r r' a t b = RBot \/ exists x, rstuck_nat r r' a t b = RNf x.
Proof.
  unfold rstuck_nat; destruct (rnfo b); [| left; reflexivity].
  destruct (rcom_nat _ _ _ _ _); [right; eexists | left]; reflexivity.
Qed.

Lemma rstuck_nat_read R R' A T bv xb f : rnfo bv = Some xb ->
  (forall C, In C (stuck_clauses A) -> clause_ok C = true -> rnfo (T (face_mgu C)) = f C) ->
  rstuck_nat R R' A T bv = opt_rd (rcom_nat R R' A f xb).
Proof. intros Hb Hf; unfold rstuck_nat; rewrite Hb; f_equal; apply rcom_nat_ext_ok, Hf. Qed.

(** * One composition *)

Section OneSide.

Variables (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (Hb : nat_rel (ceval b rho delta) (ceval b rho delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

Local Notation c := (ceval (com TNat r r' a t b) rho delta).
Local Notation cb := (ceval b rho delta).

Lemma com_nat_at_refl sigma n : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  c (S n) sigma = eval n b (cat rho (S n)) delta sigma.
Proof.
  intros E; unfold ceval; rewrite eval_com_nat; cbv zeta.
  rewrite E, (proj2 (dim_eqb_spec _ _) eq_refl); reflexivity.
Qed.

Lemma com_nat_at_tube sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
                    (dscons (dsubst (dcomp sigma delta) r') dvar).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_nat; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  rewrite (proj2 (decide_csat _ _) Ea); reflexivity.
Qed.

Lemma com_nat_at_stuck sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = rstuck_nat (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
    (eval n b (cat rho (S n)) delta sigma).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_nat; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  destruct (decide [] _) eqn:D; [apply decide_csat in D; contradiction |].
  reflexivity.
Qed.

Lemma com_nat_read_refl sigma x : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  cnf c sigma x <-> cnf cb sigma x.
Proof.
  intros E; transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  symmetry; apply evnf_sandwich; intros n; rewrite com_nat_at_refl by exact E;
    [apply (base_le _ _ _ G) | unfold ceval; apply eval_le; [lia | apply env_le_refl]].
Qed.

Lemma com_nat_read_tube sigma x : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  cnf c sigma x <-> cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) dvar x.
Proof.
  intros Er Ea; set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
  transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  transitivity (evnf (fun n => ctube t rho delta (dcomp (fun i => k (S i)) sigma) (k 0) n dvar) x).
  { symmetry; apply evnf_sandwich; intros n; rewrite com_nat_at_tube by assumption;
      [apply (proj1 (com_tube_le n t rho delta sigma k G))
      | apply (proj2 (com_tube_le n t rho delta sigma k G))]. }
  split; apply evnf_ext; intros n; apply rnfo_rrel, ctube_seq; try exact G; try apply seq_refl.
  - apply dcomp_id_l.
  - apply seq_sym, dcomp_id_l.
Qed.

Lemma com_nat_rnfs m sigma : rnfs (c m sigma).
Proof.
  destruct m as [| n]; [left; reflexivity |].
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - rewrite com_nat_at_refl by exact Er.
    apply (rnfs_le (cb (S n) sigma)); [unfold ceval; apply eval_le; [lia | apply env_le_refl] |].
    exact (proj1 (proj1 (proj2 (proj2 Hb))) _ _).
  - set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
    rewrite com_nat_at_tube by assumption.
    apply (rnfs_le _ _ (proj2 (com_tube_le n t rho delta sigma k G))).
    assert (Ea' : Semantics.sat (dcomp (dcomp (fun i => k (S i)) sigma) delta) a).
    { refine (proj1 (sat_ext _ _ _ _) Ea); intros i; symmetry.
      apply (dcomp_seq _ _ _ _ (dcomp_id_l sigma) (seq_refl delta)). }
    exact (proj1 (proj1 (proj2 (proj2 (Ht _ (k 0) Ea')))) _ _).
  - rewrite com_nat_at_stuck by assumption.
    destruct (rstuck_nat_nf (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
      (csubst (dcomp sigma delta) a)
      (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
      (eval n b (cat rho (S n)) delta sigma)) as [-> | (x & ->)];
      [left | right; eexists]; reflexivity.
Qed.

Lemma nat_base_nf sigma : exists x, cnf cb sigma x.
Proof. destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (x & H & _); eauto. Qed.

Lemma nat_tube_nf sigma y : Semantics.sat (dcomp sigma delta) a ->
  exists x, cnf (ctube t rho delta sigma y) dvar x.
Proof. intros Ea; destruct (proj2 (proj2 (proj2 (proj2 (Ht sigma y Ea)))) dvar) as (x & H & _); eauto. Qed.

(** Where it is stuck, it reads [rcom_nat] of the normal forms of its
    base and of its tube at the consistent clauses. *)
Lemma com_nat_stuck sigma : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  exists f xb X, cnf cb sigma xb /\
    (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
       exists y, f C = Some y /\ cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y) /\
    rcom_nat (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
      (csubst (dcomp sigma delta) a) f xb = Some X /\
    cnf c sigma X.
Proof.
  intros Er Ea; destruct (nat_base_nf sigma) as (xb & mb & Hbm).
  destruct (ev_forall (stuck_clauses (csubst (dcomp sigma delta) a)) (fun C n =>
    clause_ok C = true -> exists y,
    cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\
    rnfo (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
            (face_mgu C)) = Some y)) as (m0 & H0).
  { intros C HC; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (nat_tube_nf (face_stage C sigma) (face_mgu C 0) (face_stage_sat _ _ _ _ HC Ok))
      as (y & m1 & H1).
    exists m1; intros n Hn _; exists y; split; [exists m1; exact H1 |].
    apply (rnfo_le _ _ (proj1 (com_tube_le n t rho delta sigma (face_mgu C) G)) y), H1; lia. }
  pose (M := Nat.max m0 mb).
  assert (HM : m0 <= M /\ mb <= M) by (unfold M; lia); clearbody M.
  set (f := fun C => rnfo (eval M t (venv dshift (venv sigma (cat rho (S M))))
                             (dup (dcomp sigma delta)) (face_mgu C))).
  assert (Hf : forall n, M <= n -> forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) ->
    clause_ok C = true ->
    rnfo (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)) (face_mgu C))
      = f C).
  { intros n Hn C HC Ok; destruct (H0 n ltac:(lia) C HC Ok) as (y1 & C1 & E1).
    destruct (H0 M ltac:(lia) C HC Ok) as (y2 & C2 & E2).
    unfold f; rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity. }
  assert (Eb : forall n, M <= n -> rnfo (eval n b (cat rho (S n)) delta sigma) = Some xb)
    by (intros n Hn; apply (rnfo_le _ _ (base_le _ _ _ G n sigma) xb), Hbm; lia).
  destruct (rcom_nat_some (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a) xb f) as (X & EX).
  { intros C HC Ok; destruct (H0 M ltac:(lia) C HC Ok) as (y & _ & E); unfold f; rewrite E; discriminate. }
  exists f, xb, X; split; [exists mb; exact Hbm |]; split; [| split; [exact EX |]].
  - intros C HC Ok; destruct (H0 M ltac:(lia) C HC Ok) as (y & Cy & E).
    exists y; split; [exact E | exact Cy].
  - exists (S M); intros [| n] Hn; [lia |].
    rewrite com_nat_at_stuck by assumption.
    rewrite (rstuck_nat_read _ _ _ _ _ xb f (Eb n ltac:(lia)) (Hf n ltac:(lia))), EX; reflexivity.
Qed.

(** The tube keeps its shape at later stages. *)
Lemma nat_tube_numeric sigma y s x : Semantics.sat (dcomp sigma delta) a ->
  cnf (ctube t rho delta sigma y) dvar x ->
  exists x', cnf (ctube t rho delta (dcomp s sigma) (dsubst s y)) dvar x' /\ nsame x x'.
Proof.
  intros Ea H; destruct (Ht sigma y Ea) as (R & _ & (_ & St) & _).
  destruct (St dvar s x H) as (x' & H1 & Hx); exists x'; split; [| exact Hx].
  apply (evnf_ext (fun m => ctube t rho delta sigma y m s));
    [| exact (cnf_seq _ _ _ _ R (dcomp_id_r s) H1)].
  intros n; apply rnfo_rrel, ctube_stage, G.
Qed.

(** Where the cofibration holds, the tube at the source reads what the
    base reads. *)
Lemma nat_tube_base sigma x : Semantics.sat (dcomp sigma delta) a ->
  cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) dvar x -> cnf cb sigma x.
Proof.
  intros Ea H; destruct (Htb sigma Ea) as (_ & _ & _ & _ & N).
  destruct (N dvar) as (y & H1 & H2); rewrite (cnf_unique _ _ _ _ H H1).
  exact (cnf_unshift _ _ _ (proj1 Hb) H2).
Qed.

(** Where it is stuck, the tube at every later stage that satisfies the
    cofibration has the constructors that the tube has at every
    consistent clause. *)
Lemma com_nat_hit sigma x : ~ Semantics.sat (dcomp sigma delta) a ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     exists y, cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\ nsame x y) ->
  forall s y, Semantics.sat (dcomp (dcomp s sigma) delta) a ->
  exists y', cnf (ctube t rho delta (dcomp s sigma) y) dvar y' /\ nsame x y'.
Proof.
  intros Ea Hf s y Hs.
  assert (Hs1 : Semantics.sat s (csubst (dcomp sigma delta) a)).
  { apply sat_csubst; refine (proj1 (sat_ext _ _ _ _) Hs); intros i.
    apply (dcomp_assoc_seq _ _ _ _ (seq_refl s)). }
  assert (D : decide [] (csubst (dcomp sigma delta) a) = false)
    by (destruct (decide _ _) eqn:D; [apply decide_csat in D; contradiction | reflexivity]).
  destruct (clauses_hit _ s y D Hs1) as (C & HC & Ok & Hsc).
  destruct (Hf C HC Ok) as (yc & Hyc & Nc).
  destruct (nat_tube_numeric (face_stage C sigma) (face_mgu C 0) (dscons y s) yc
    (face_stage_sat _ _ _ _ HC Ok) Hyc) as (y' & H2 & N2).
  exists y'; split; [| exact (nsame_trans _ _ _ Nc N2)].
  assert (Ey : dsubst (dscons y s) (face_mgu C 0) = y)
    by exact (face_mgu_factor C (dscons y s) (dvar 0) Ok Hsc).
  rewrite Ey in H2.
  apply (evnf_ext (fun m => ctube t rho delta (dcomp (dscons y s) (face_stage C sigma)) y m dvar));
    [| exact H2].
  intros n; apply rnfo_rrel, ctube_seq; [exact G | | apply seq_refl].
  intros i; unfold face_stage, dcomp.
  rewrite dsubst_comp; apply dsubst_ext; intros j.
  exact (face_mgu_factor C (dscons y s) (dvar (S j)) Ok Hsc).
Qed.

(** So a composition at [nat] behaves as a natural number. *)
Lemma com_nat_numeric : cnumeric c.
Proof.
  split; [exact com_nat_rnfs |]; intros sigma s x H.
  assert (Sd : seq (dcomp (dcomp s sigma) delta) (dcomp s (dcomp sigma delta)))
    by (apply dcomp_assoc_seq, seq_refl).
  assert (Ds : forall q, dsubst (dcomp (dcomp s sigma) delta) q
                         = dsubst s (dsubst (dcomp sigma delta) q))
    by (intros q; rewrite (dsubst_seq _ _ q Sd); apply dsubst_dcomp).
  assert (Ss : Semantics.sat (dcomp sigma delta) a ->
               Semantics.sat (dcomp (dcomp s sigma) delta) a).
  { intros Ha; apply (sat_mono _ s) in Ha; refine (proj1 (sat_ext _ _ _ _) Ha).
    intros i; symmetry; apply Sd. }
  pose proof (proj2 (proj1 (proj2 (proj2 Hb)))) as Nb.
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - assert (Er' : dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r')
      by (rewrite !Ds, Er; reflexivity).
    apply (com_nat_read_refl _ _ Er) in H.
    destruct (Nb sigma s x H) as (x' & H' & N).
    exists x'; split; [apply (com_nat_read_refl _ _ Er'), H' | exact N].
  - apply (com_nat_read_tube _ _ Er Ea) in H.
    destruct (nat_tube_numeric _ _ s _ Ea H) as (x' & H1 & N); rewrite <- Ds in H1.
    exists x'; split; [| exact N].
    destruct (stage_cases r r' a (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + apply (com_nat_read_refl _ _ Er'), (nat_tube_base _ _ (Ss Ea)); rewrite Er'; exact H1.
    + apply (com_nat_read_tube _ _ Er' Ea'), H1.
    + exfalso; exact (Ea' (Ss Ea)).
  - destruct (com_nat_stuck _ Er Ea) as (f & xb & X & Hxb & Hf & EX & HX).
    rewrite <- (cnf_unique _ _ _ _ H HX) in EX; clear X HX.
    destruct (rcom_nat_shape _ _ _ _ _ _ EX) as (Nxb & Nf).
    assert (Hfx : forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
      exists y, cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\ nsame x y)
      by (intros C HC Ok; destruct (Hf C HC Ok) as (y & Ey & Cy);
          exists y; split; [exact Cy | exact (Nf C y HC Ok Ey)]).
    pose proof (com_nat_hit _ _ Ea Hfx) as Hit.
    destruct (Nb sigma s xb Hxb) as (xb' & Hxb' & Nb').
    destruct (stage_cases r r' a (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + exists xb'; split; [apply (com_nat_read_refl _ _ Er'), Hxb' | exact (nsame_trans _ _ _ Nxb Nb')].
    + destruct (Hit s (dsubst (dcomp (dcomp s sigma) delta) r') Ea') as (y' & Hy' & Ny').
      exists y'; split; [apply (com_nat_read_tube _ _ Er' Ea'), Hy' | exact Ny'].
    + destruct (com_nat_stuck _ Er' Ea') as (f' & xb2 & X' & Hxb2 & Hf' & EX' & HX').
      exists X'; split; [exact HX' |].
      rewrite (cnf_unique _ _ _ _ Hxb2 Hxb') in EX'.
      refine (rcom_nat_keep _ _ _ x f' xb' X' (nsame_trans _ _ _ Nxb Nb') _ EX').
      intros C y HC Ok Ey; destruct (Hf' C HC Ok) as (y2 & Ey2 & Cy2); rewrite Ey in Ey2.
      injection Ey2 as <-.
      destruct (Hit (dcomp (fun i => face_mgu C (S i)) s) (face_mgu C 0)) as (y3 & Cy3 & N3).
      { refine (proj1 (sat_ext _ _ _ _) (face_stage_sat a delta (dcomp s sigma) C HC Ok)); intros i.
        apply (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl _)))
                 (seq_refl delta)). }
      enough (E : y = y3) by (rewrite E; exact N3).
      apply (cnf_unique _ _ _ _ Cy2).
      apply (evnf_ext (fun m => ctube t rho delta
               (dcomp (dcomp (fun i => face_mgu C (S i)) s) sigma) (face_mgu C 0) m dvar));
        [| exact Cy3].
      intros n; apply rnfo_rrel, ctube_seq; [exact G | | apply seq_refl].
      apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

End OneSide.

(** * Two compositions *)

(** Compositions at [nat] along one direction and under one
    cofibration, whose bases are related, whose tubes are related where
    the cofibration holds, and whose tubes agree there with their bases
    at the source, are related at [nat]. *)
Theorem nat_rel_com r r' a t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  nat_rel (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b' rho' delta))) ->
  nat_rel (ceval (com TNat r r' a t b) rho delta) (ceval (com TNat r r' a t' b') rho' delta).
Proof.
  intros G G' Hb Ht Htb Htb'.
  destruct nat_rel_per as (Sy & Tr).
  pose proof (Tr _ _ _ Hb (Sy _ _ Hb)) as Hbl.
  pose proof (Tr _ _ _ (Sy _ _ Hb) Hb) as Hbr.
  assert (Htl : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    nat_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Ht sigma x Ha) (Sy _ _ (Ht sigma x Ha)))).
  assert (Htr : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    nat_rel (ctube t' rho' delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Sy _ _ (Ht sigma x Ha)) (Ht sigma x Ha))).
  split; [apply creg_eval, G |]; split; [apply creg_eval, G' |].
  split; [exact (com_nat_numeric _ _ _ _ _ _ _ G Hbl Htl Htb) |].
  split; [exact (com_nat_numeric _ _ _ _ _ _ _ G' Hbr Htr Htb') |].
  intros sigma.
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (x & H & H').
    exists x; split; [apply (com_nat_read_refl _ _ _ _ _ _ _ G _ _ Er), H
                     | apply (com_nat_read_refl _ _ _ _ _ _ _ G' _ _ Er), H'].
  - destruct (proj2 (proj2 (proj2 (proj2 (Ht sigma (dsubst (dcomp sigma delta) r') Ea)))) dvar)
      as (x & H & H').
    exists x; split; [apply (com_nat_read_tube _ _ _ _ _ _ _ G _ _ Er Ea), H
                     | apply (com_nat_read_tube _ _ _ _ _ _ _ G' _ _ Er Ea), H'].
  - destruct (com_nat_stuck _ _ _ _ _ _ _ G Hbl Htl sigma Er Ea) as (f & xb & X & Hxb & Hf & EX & HX).
    destruct (com_nat_stuck _ _ _ _ _ _ _ G' Hbr Htr sigma Er Ea)
      as (f' & xb' & X' & Hxb' & Hf' & EX' & HX').
    exists X; split; [exact HX |].
    enough (E : X' = X) by (rewrite <- E; exact HX').
    destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (z & Z1 & Z2).
    rewrite (cnf_unique _ _ _ _ Hxb Z1) in EX; rewrite (cnf_unique _ _ _ _ Hxb' Z2) in EX'.
    rewrite (rcom_nat_ext_ok _ _ _ _ f' f) in EX'; [congruence |].
    intros C HC Ok; destruct (Hf C HC Ok) as (y & Ey & Cy), (Hf' C HC Ok) as (y' & Ey' & Cy').
    destruct (proj2 (proj2 (proj2 (proj2
      (Ht (face_stage C sigma) (face_mgu C 0) (face_stage_sat _ _ _ _ HC Ok))))) dvar) as (z1 & Z3 & Z4).
    rewrite Ey, Ey', (cnf_unique _ _ _ _ Cy Z3), (cnf_unique _ _ _ _ Cy' Z4); reflexivity.
Qed.
