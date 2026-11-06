(** The Kan predicate with a decoding of a code on the left in C4's
    completeness model (C4's Norm, part (n3d8g6c4d2),
    docs/plans/c4-norm.md). A composition at [TEl c] is related to the
    right side's by NbeCperStat.v's [cper_glue], one stage at a time.
    Along a direction trivial at a stage it reads its base, and on its
    cofibration its tube at the target (NbeComEl.v), each related to
    the right side's composition there by the right side's Kan
    predicate with itself, whose premises are read off those against
    [TEl c] (NbeKanSelf.v). Elsewhere the code line reads at the
    identity stage a code or a neutral code (NbeElPoints.v's
    [teq_el_code_ne]): at a code, NbeKanEl.v's [el_code_stage] relates
    the two compositions through the Kan predicate at the abstraction
    of the code's decoding. The stages where the code line is neutral
    are a hypothesis, for part (n3d8g6d), as are the Kan predicates at
    the abstractions and of the right side with itself
    ([ckan_at_el_l]). Since part (n3d8h1c1) the latter is asked only
    where the code line reads a neutral code, and the former wherever
    it reads a code, as the clause at the decodings gives it: there the
    predicate at the abstraction relates the right side's composition
    to itself, its tube and its base (NbeKanEl.v's [el_code_rr]), as
    the base and tube stages and the composition itself ask
    ([el_rr], [el_rr0]). Since part (n3d8h1c2a) only those relations
    are asked where it reads a neutral code ([ckan_rr]), which the
    right side's own predicate gives ([el_kr]).

    Source: Written here, after C4's NbeKanGlue.v, which glues
    composition at Glue types stage by stage; C3 (CartesianCircle)
    has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanEl, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeKan, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeComEl, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeKanExt, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanEl.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKan NbeKanIcomPrem NbeComEl NbeShiftLaws
  NbeSemDsubst NbeCperStat NbeKanExt.
Import ListNotations.

(** A reading of a computation's values cofinal with another's. *)
Lemma rcof_req (f g : nat -> rd) : (forall m, req (f m) (g m)) -> rcof f g.
Proof. intros H; split; intros m; exists m; apply H. Qed.

(** * The left side, stage by stage *)

Section KanElLeft.

Variables (l : nat) (c : tm) (A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := com (TEl c) r r' a t b.
Let R := com A' r1 r1' a' t' b'.
Let D1 := dscons (dsubst delta r') delta.

(** The code line at a stage. *)
Let line sigma := ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)).

(** The right side's composition related to itself, its tube and its
    base at every later stage where the code line reads a neutral code,
    the Kan predicate at the abstractions where it reads a code, and
    the stages off the cofibration and along a direction not trivial
    where it reads a neutral code. *)
Hypotheses
  (KR : forall sigma e, ccne (line sigma) dvar e ->
     ckan_rr (TEl c) A' (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta)
       r r1 r' r1' a a' t' b')
  (KA : forall sigma A1 delta1, ccode (line sigma) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar)
  (KN : forall sigma e,
     dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
     decide [] (csubst (dcomp sigma delta) a) = false -> ccne (line sigma) dvar e ->
     exists x,
       cper (TEl c) (cenv_shift sigma rho) (dcomp sigma D1) x (comp_shift sigma (ceval R rho' delta)) /\
       cagree l (uels l) (TEl c) (cenv_shift sigma rho) (dcomp sigma D1) (ceval L rho delta) sigma x).

(** At every stage, the right side's composition is related to itself,
    its tube and its base: by the Kan predicate at the abstraction where
    the code line reads a code, and by its own where it reads a
    neutral code. *)
Lemma el_rr sigma : ckan_rr (TEl c) A' (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta)
  r r1 r' r1' a a' t' b'.
Proof.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  destruct (el_line0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PS) as (R0 & D0).
  destruct (teq_el_code_ne _ _ _ _ _ _ _ _ _ D0) as [(A1 & delta1 & Hc) | (e & He)].
  - exact (el_code_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P sigma A1 delta1 Hc (KA sigma A1 delta1 Hc)).
  - exact (KR sigma e He).
Qed.

(** The same at the composition's own stage. *)
Lemma el_rr0 : ckan_rr (TEl c) A' rho rho' delta r r1 r' r1' a a' t' b'.
Proof.
  pose proof (el_rr dvar) as (K1 & K2 & K3).
  assert (Q : seq (dcomp dvar delta) delta) by apply dcomp_id_l.
  assert (Gd : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
  rewrite !(dsubst_seq _ _ _ Q) in K1, K2, K3.
  assert (M : forall u v u' v', comp_eq u u' -> comp_eq v v' -> creg u' -> creg v' ->
    cper (TEl c) (cenv_shift dvar rho) (dscons (dsubst delta r') (dcomp dvar delta)) u v ->
    cper (TEl c) rho (dscons (dsubst delta r') delta) u' v')
    by (intros u v u' v' Eu Ev Ru Rv; exact (cper_move _ _ _ _ _ _ _ _ _ Gd G (ceenv_shift_dvar _ G)
          (dscons_seq _ _ _ Q) Eu Ev Ru Rv)).
  assert (ER : comp_eq (ceval R (cenv_shift dvar rho') (dcomp dvar delta)) (ceval R rho' delta))
    by exact (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') Q).
  assert (RR : creg (ceval R rho' delta)) by (apply creg_eval, G').
  unfold ckan_rr; split; [| split].
  - exact (M _ _ _ _ ER ER RR RR K1).
  - intros Ha; refine (M _ _ _ _ ER (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') (dscons_seq _ _ _ Q)) RR
      (creg_eval _ _ _ G') (K2 (proj1 (Semantics.sat_ext _ _ _ (seq_sym _ _ Q)) Ha))).
  - intros Hr; refine (M _ _ _ _ ER (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') Q) RR
      (creg_eval _ _ _ G') (K3 _)); rewrite !(dsubst_seq _ _ _ Q); exact Hr.
Qed.

(** A relation to the right side's composition at a later stage, read
    as the shift of the composition. *)
Lemma el_move sigma x : creg x ->
  cper (TEl c) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)) x
    (ceval R (cenv_shift sigma rho') (dcomp sigma delta)) ->
  cper (TEl c) (cenv_shift sigma rho) (dcomp sigma D1) x (comp_shift sigma (ceval R rho' delta)).
Proof.
  intros Gx; apply (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
    (seq_sym _ _ (seq_shift_cons _ _ _)) (comp_eq_refl _) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G'))
    Gx (creg_shift _ _ (creg_eval _ _ _ G'))).
Qed.

(** At every stage, the composition reads a computation related to
    the right side's there, as [cper_glue] asks. *)
Lemma el_stage sigma : exists x,
  cper (TEl c) (cenv_shift sigma rho) (dcomp sigma D1) x (comp_shift sigma (ceval R rho' delta)) /\
  cagree l (uels l) (TEl c) (cenv_shift sigma rho) (dcomp sigma D1) (ceval L rho delta) sigma x.
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - (* the base *)
    exists (comp_shift sigma (ceval b rho delta)); split;
      [| left; exact (rcof_com_el_base c r r' a t b rho delta sigma G Hr)].
    apply el_move; [apply creg_shift, creg_eval, G |].
    pose proof (rr_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs PS (el_rr sigma)) as H.
    apply (cper_l_eq _ _ _ _ _ _ Gs (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
    exact (H (proj1 (dim_eqb_spec _ _) Hr)).
  - destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Ha.
    + (* the tube at the target *)
      exists (ceval t (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta))).
      split.
      * apply el_move; [apply creg_eval, Gs |].
        apply (rr_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' PS (el_rr sigma)).
        apply decide_csubst in Ha; exact Ha.
      * left; refine (rcof_trans _ _ _ (rcof_com_el_tube c r r' a t b rho delta sigma G Hr Ha) _).
        set (y := dsubst (dcomp sigma delta) r'); set (E := cenv_shift dshift (cenv_shift sigma rho)).
        assert (GE : cereg E) by (apply cereg_shift, Gs).
        assert (Q : comp_eq (comp_shift (dscons y dvar) (ceval t E (dup (dcomp sigma delta))))
                      (ceval t (cenv_shift sigma rho) (dscons y (dcomp sigma delta)))).
        { apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
          - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ Gs)
              (ceenv_shift_seq _ _ _ Gs (dshift_seq y dvar))).
          - exact (seq_sim_cons y _ _ _ (dcomp_id_l _)). }
        refine (rcof_trans _
          (fun m => ceval t E (dup (dcomp sigma delta)) m (dcomp dvar (dscons y dvar))) _ _ _).
        -- pose proof (creg_eval t E (dup (dcomp sigma delta)) GE) as (_ & Rt).
           split; intros m; exists m;
             [exact (proj1 (rrel_req _ _ (Rt m _ _ (seq_sym _ _ (dcomp_id_l _)))))
             | exact (proj1 (rrel_req _ _ (Rt m _ _ (dcomp_id_l _))))].
        -- apply rcof_req; intros m; exact (Q m dvar).
    + (* a code or a neutral code *)
      destruct (el_line0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PS) as (R0 & D0).
      destruct (teq_el_code_ne _ _ _ _ _ _ _ _ _ D0) as [(A1 & delta1 & Hc) | (e & He)];
        [| exact (KN sigma e Hr Ha He)].
      exact (el_code_stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P sigma A1 delta1 Hr Ha Hc
        (KA sigma A1 delta1 Hc)).
Qed.

(** So the two compositions are related, ... *)
Theorem el_com : cper (TEl c) rho D1 (ceval L rho delta) (ceval R rho' delta).
Proof.
  apply (cper_glue l (TEl c) rho D1 _ _ G
    (cteq_refl _ _ _ _ _ _ _ G G' (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P))
    (creg_eval _ _ _ G) (proj1 el_rr0) el_stage).
Qed.

(** ... the composition is related to the other tube where the
    cofibration holds, ... *)
Theorem el_tube : Semantics.sat delta a -> cper (TEl c) rho D1 (ceval L rho delta) (ceval t' rho' D1).
Proof.
  intros Ha; exact (cper_trans _ _ _ _ _ _ G el_com
    (proj1 (proj2 el_rr0) Ha)).
Qed.

(** ... and to the other base along a trivial direction. *)
Theorem el_base : dsubst delta r = dsubst delta r' ->
  cper (TEl c) rho D1 (ceval L rho delta) (ceval b' rho' delta).
Proof.
  intros Hr; exact (cper_trans _ _ _ _ _ _ G el_com
    (proj2 (proj2 el_rr0) Hr)).
Qed.

End KanElLeft.

(** * The case with a decoding on the left *)

(** A line with a decoding of a code on the left is Kan, given, for
    every composition data, the right side's composition related to
    itself, its tube and its base at every later stage where the code
    line reads a neutral code, the Kan predicate at the abstraction of
    the decoding where it reads a code, and the composition related to
    the right side's where it reads a neutral code, off the cofibration
    along a direction not trivial. *)
Theorem ckan_at_el_l l c A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma e,
     ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     ckan_rr (TEl c) A' (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta)
       r r1 r' r1' a a' t' b') ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma e,
     dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
     decide [] (csubst (dcomp sigma delta) a) = false ->
     ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     exists x, cper (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta)) x
         (comp_shift sigma (ceval (com A' r1 r1' a' t' b') rho' delta)) /\
       cagree l (uels l) (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta))
         (ceval (com (TEl c) r r' a t b) rho delta) sigma x) ->
  ckan_at l (TEl c) A' rho rho' delta.
Proof.
  intros G G' KR KA KN r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b')
    by exact (conj Er (conj Er' (conj Ea (conj HA (conj Hb (conj Ht Htb)))))).
  pose proof (KR _ _ _ _ _ _ _ _ _ _ P) as KR0.
  pose proof (KA _ _ _ _ _ _ _ _ _ _ P) as KA0; pose proof (KN _ _ _ _ _ _ _ _ _ _ P) as KN0.
  split; [| split].
  - exact (el_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P KR0 KA0 KN0).
  - exact (el_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P KR0 KA0 KN0).
  - exact (el_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P KR0 KA0 KN0).
Qed.

(** The right side's Kan predicate with itself at a stage gives its
    composition there related to itself, its tube and its base, as
    [ckan_at_el_l] asks. *)
Lemma el_kr l c A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma e, ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     ckan_at l A' A' (cenv_shift sigma rho') (cenv_shift sigma rho') (dcomp sigma delta)) ->
  forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  forall sigma e,
  ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
  ckan_rr (TEl c) A' (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta)
    r r1 r' r1' a a' t' b'.
Proof.
  intros G G' KR r r1 r' r1' a a' t t' b b' P sigma e He.
  exact (rr_kan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) (KR sigma e He)).
Qed.
