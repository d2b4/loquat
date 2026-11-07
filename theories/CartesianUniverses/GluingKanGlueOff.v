(** A composition at a Glue line off its cofibration in C4's gluing family (Gluing.v): where
    [∀z.α] fails at the composition's stage, the line is moved to the code's cofibration, the
    composition along it to [com_glue] by [E_com_glue], and its value along the model to the value
    of [com_glue] (NbeKanGlue.v's [gk_left_l]), where GluingComGlueAt.v's [gl_com_glue_at] glues it
    ([gkan_glue_off]). Part (n4e5f2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtGlue.v (CartesianCircle), [glued_com_at_glue].
    Departures: a line's instance is glued to its closure, so the composition's value is moved
    along the model instead of being split stage by stage; and the Kan predicates of the parts are
    the hypotheses [gglue_parts_kan], which C3 reads from its predicate at every substitution in
    [T] and in [B].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingComGlueAt.
From Loquat.CartesianUniverses Require Import GluingKanFiber NbeKanSelf NbeKanExt Presupposition.
Import ListNotations.

(** * The model's premises at a later stage *)

Lemma ic_kan_later l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' s : cereg rho -> cereg rho' ->
  ic_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b' ->
  ic_kan l a T f B a' T' f' B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) r r1 r' r1' c c' t t' b b'.
Proof.
  intros G G' (K1 & _ & K3 & K4 & K5 & K6).
  assert (GS : forall s1 E, cereg E -> cereg (cenv_shift s1 E)) by (intros; apply cereg_shift; assumption).
  assert (Ee : forall s1 E, cereg E -> ceenv (cenv_shift (dcomp s1 s) E) (cenv_shift s1 (cenv_shift s E)))
    by (intros s1 E GE; exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ GE))).
  assert (Eu : forall s1 sigma E, cereg E ->
    ceenv (cenv_shift sigma (cenv_shift (dcomp s1 s) E)) (cenv_shift sigma (cenv_shift s1 (cenv_shift s E))))
    by (intros s1 sigma E GE; exact (ceenv_shift sigma _ _ (Ee s1 E GE))).
  assert (Sq : forall s1, seq (dcomp (dcomp s1 s) delta) (dcomp s1 (dcomp s delta))) by (intros; apply dcomp_assoc).
  assert (Su : forall s1 sigma, seq (dcomp sigma (dcomp (dcomp s1 s) delta)) (dcomp sigma (dcomp s1 (dcomp s delta))))
    by (intros s1 sigma; exact (dcomp_seq _ _ _ _ (seq_refl _) (Sq s1))).
  assert (Mv : forall s1 e, Semantics.sat (dcomp s1 (dcomp s delta)) e -> Semantics.sat (dcomp (dcomp s1 s) delta) e)
    by (intros s1 e Hs; exact (proj2 (Semantics.sat_ext _ _ _ (Sq s1)) Hs)).
  refine (conj _ (conj (K3 s) (conj _ (conj _ (conj _ _))))).
  - intros s1; exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (GS _ _ (GS _ _ G)) (GS _ _ (GS _ _ G')) (Ee _ _ G) (Ee _ _ G') (Sq s1) (K1 (dcomp s1 s))).
  - intros s1; exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (GS _ _ (GS _ _ G)) (GS _ _ (GS _ _ G')) (Ee _ _ G) (Ee _ _ G') (Sq s1) (K3 (dcomp s1 s))).
  - intros s1 Hs; exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (GS _ _ (GS _ _ G)) (GS _ _ (GS _ _ G')) (Ee _ _ G) (Ee _ _ G') (Sq s1) (K4 (dcomp s1 s) (Mv _ _ Hs))).
  - intros s1 Hs sigma; exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS _ _ (GS _ _ G)) (GS _ _ (GS _ _ G')) (GS _ _ (GS _ _ (GS _ _ G))) (GS _ _ (GS _ _ (GS _ _ G')))
      (Eu _ _ _ G) (Su _ _) (Eu _ _ _ G') (Su _ _) (K5 (dcomp s1 s) (Mv _ _ Hs) sigma)).
  - intros s1 Hs sigma.
    pose proof (GS sigma _ (GS s1 _ (GS s _ G))) as G1; pose proof (GS sigma _ (GS s1 _ (GS s _ G'))) as G1'.
    exact (cper_move _ _ _ _ _ _ _ _ _ (GS _ _ (GS _ _ G)) G1 (Eu _ _ _ G) (Su _ _)
      (comp_eq_eval _ _ _ _ _ (Eu _ _ _ G) (Su _ _)) (comp_eq_eval _ _ _ _ _ (Eu _ _ _ G') (Su _ _))
      (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') (K6 (dcomp s1 s) (Mv _ _ Hs) sigma)).
Qed.

(** * The parts' Kan predicates *)

(** The fiber of a composition in the base at the target. *)
Definition gfib (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (r r' : dim) (a : cof) (T B : tm) : ty :=
  hfiber (ty_dsubst1 r' T0) (ty_dsubst1 r' B0) (equiv_fun (tm_dsubst1 r' f0))
    (com B0 r r' a (unglue c0 f0 T) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B)).

(** What the composition off the cofibration reads of its parts: the Kan predicates at the Glue
    line, at the filler's line of [T] where [∀z.α] holds, at [B], and at the constant lines of the
    fiber and of the base at each target. *)
Record gglue_parts_kan (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) : Prop := {
  gpk_glue : forall s, ckan_at l (TGlue c0 T0 f0 B0) (TGlue c0 T0 f0 B0) (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta);
  gpk_fill : forall s, Semantics.sat (dcomp s delta) (call c0) -> forall s',
    ckan_at l (ty_dsubst (dup dshift) T0) (ty_dsubst (dup dshift) T0)
      (cenv_shift s' (cenv_shift dshift (cenv_shift s rho))) (cenv_shift s' (cenv_shift dshift (cenv_shift s rho)))
      (dcomp s' (dup (dcomp s delta)));
  gpk_gfill : forall s, Semantics.sat (dcomp s delta) (call c0) -> forall s',
    gkan l (ty_dsubst (dup dshift) T0) (cenv_shift s' (cenv_shift dshift (cenv_shift s rho))) (dcomp s' (dup (dcomp s delta)));
  gpk_tfill : forall s, Semantics.sat (dcomp s delta) (call c0) ->
    gkan_tie (ty_dsubst (dup dshift) T0) (cenv_shift dshift (cenv_shift s rho)) (dup (dcomp s delta));
  gpk_base : forall s, ckan_at l B0 B0 (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta);
  gpk_gbase : forall s, gkan l B0 (cenv_shift s rho) (dcomp s delta);
  gpk_tbase : gkan_tie B0 rho delta;
  gpk_fib : forall r r' a T B s, decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true ->
    ckan_at l (ty_dshift (gfib c0 T0 f0 B0 r r' a T B)) (ty_dshift (gfib c0 T0 f0 B0 r r' a T B))
      (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta);
  gpk_gfib : forall r' s, decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true ->
    gfiber_parts_kan l (ty_dshift (ty_dsubst1 r' T0)) (ty_dshift (ty_dsubst1 r' B0)) (cenv_shift s rho) (dcomp s delta);
  gpk_tfib : forall r r' a T B s, decide [] (csubst (dcomp s delta) (csubst1 r' c0)) = true ->
    gkan_tie (ty_dshift (gfib c0 T0 f0 B0 r r' a T B)) (cenv_shift s rho) (dcomp s delta);
  gpk_tgt : forall r' s, ckan_at l (ty_dshift (ty_dsubst1 r' B0)) (ty_dshift (ty_dsubst1 r' B0))
    (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta);
  gpk_gtgt : forall r', gkan l (ty_dshift (ty_dsubst1 r' B0)) rho delta;
  gpk_ttgt : forall r', gkan_tie (ty_dshift (ty_dsubst1 r' B0)) rho delta
}.

(** * The case *)

Section Off.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (K : gglue_parts_kan l c0 T0 f0 B0 rho delta).

Local Notation Ac := (TGlue c0 T0 f0 B0).
Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation L := (ty_dsubst (dup dshift) T0).

Let GS s : cereg (Es s) := cereg_shift s _ G.

(** The filler's line at each later point, and [T] along the line, where [∀z.α] holds. *)
Let KT s (Ha : Semantics.sat (Ds s) (call c0)) sigma y :
  ckan_at l L L (cenv_shift sigma (Es s)) (cenv_shift sigma (Es s)) (dscons y (dcomp sigma (Ds s))) :=
  ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ (GS s))) (cereg_shift _ _ (cereg_shift _ _ (GS s)))
    (cereg_shift _ _ (GS s)) (cereg_shift _ _ (GS s)) (gu_env _ (GS s) sigma y) (gu_env _ (GS s) sigma y) (gu_seq _ sigma y)
    (gpk_fill _ _ _ _ _ _ _ K s Ha (dscons y sigma)).

Let KTs s (Ha : Semantics.sat (Ds s) (call c0)) : ckan_at l T0 T0 (Es s) (Es s) (Ds s).
Proof.
  pose proof (proj2 (decide_csubst _ _) Ha) as Hc.
  pose proof (ckan_at_glue_r_inv _ _ _ _ _ _ _ _ _ (GS s) (GS s) Hc (gpk_glue _ _ _ _ _ _ _ K s)) as K1.
  exact (ckan_at_glue_r_inv _ _ _ _ _ _ _ _ _ (GS s) (GS s) Hc (ckan_at_sym _ _ _ _ _ _ (GS s) (GS s) K1)).
Qed.

(** A composition glued where [∀z.α] fails. *)
Theorem gkan_glue_off : gkan l Ac rho delta.
Proof.
  intros Delta A' r r' a t b T B H.
  destruct (gglue_line_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoff H)
    as (a1 & T' & f' & B' & PB & EB & PT & ET & PF & EF & DB & DT & DF & Q & Pa).
  pose proof Pa as (H1 & H2 & Pr).
  set (a2 := csubst (dup delta) c0) in *.
  assert (Hy : forall y, entails [y] y) by (intros y; apply Entailment.E_hyp; now left).
  (* the line at the code's cofibration *)
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ Q)) as W1.
  assert (Q1 : ty_eq [] (dshift_ctx Delta) (TGlue a1 T' f' B') (TGlue a2 T' f' B')).
  { inversion W1; subst.
    apply TE_glue; [exact W1 | exact H1 | exact H2 | apply TE_refl; assumption | apply Typing.E_refl; assumption | apply TE_refl; assumption]. }
  pose proof (TE_trans _ _ _ _ _ Q Q1) as QL.
  assert (Pa2 : gglue_parts c0 T0 f0 B0 (cenv_shift dshift rho) (dup delta) PB PT EF (dshift_ctx Delta) a2 T' f' B')
    by exact (conj (Hy _) (conj (Hy _) Pr)).
  (* the parts *)
  destruct K as [KA KL GKL TKL KB GK TK KF HP TF KW KG KX].
  pose proof (gl_com_glue_at l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H T' f' B' QL KA KL GKL TKL
    PB EB PT ET PF EF DB DT DF Pa2 KB GK TK (KF _ _ _ _ _) (HP _) (TF _ _ _ _ _) (KW _) (KG _) (KX _)) as (O & _).
  (* the composition, as [com_glue] *)
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HK.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ HK QL) as HK'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hc'.
  pose proof (kan_ok_com_eq _ _ _ _ _ _ _ _ HK QL) as E1.
  pose proof (ty_eq_dsubst1 [] _ _ _ (dsubst delta r') QL) as QS.
  pose proof (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ (E_com_glue _ _ _ _ _ _ _ _ _ _ _ Hc') (TE_sym _ _ _ _ QS))) as Ec.
  pose proof (gl_one_conv _ _ _ _ _ _ _ _ _ _ G O (TE_refl _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ QS))) (E_sym _ _ _ _ _ Ec)) as O1.
  (* its value, along the model *)
  pose proof (gu_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hoff H) as Hh.
  pose proof (ic_kan_com_glue l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H T' f' B' QL KA KL GKL TKL
    PB EB PT ET PF EF DB DT DF Pa2 KB GK TK (KF _ _ _ _ _) (KW _)) as Kic.
  pose proof (gk_left_l l c0 c0 a a T0 T0 B0 B0 f0 f0 T T B B r r r' r' rho rho delta G G Hh KT KTs Kic
    (fun s _ => ic_kan_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G Kic)) as P.
  pose proof (cper_sym _ _ _ _ _ G (proj1 (cper_ty1 _ _ _ _ _ _ G) P)) as P1.
  destruct O1 as (Pg & Eg & D & He).
  exists Pg, Eg; split; [exact D |].
  exact (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ G P1 D (ex_intro _ Pg (ex_intro _ Eg (conj D He)))).
Qed.

End Off.

(** * Examples *)

(** A composition at a line of Glue types of booleans, off its cofibration. *)
Example gkan_glue_off_bool l c0 f0 B0 rho delta : cereg rho -> decide [] (csubst delta (call c0)) = false ->
  gglue_parts_kan l c0 TBool f0 B0 rho delta -> gkan l (TGlue c0 TBool f0 B0) rho delta.
Proof. intros G Hoff K; exact (gkan_glue_off _ _ _ _ _ _ _ G Hoff K). Qed.
