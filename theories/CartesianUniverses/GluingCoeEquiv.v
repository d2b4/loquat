(** The equivalence that a line of codes (GluingCodeLine.v) gives between two of its points, in C4's gluing
    family: given the Kan predicate at the level below, the pair of the coercion [coe_fun] and its proof
    [coe_is_equiv] is glued at the type of equivalences at one closure ([gl_coe_equiv]) and tied to its value
    ([gtie_coe_equiv]), from GluingEquivPair.v's [gl_equiv_pair] and [gtie_equiv_pair] at GluingCoeFun.v's and
    GluingCoeIsEquiv.v's parts. Part (n4e6d3c1) of C4's Norm (docs/plans/c4-norm.md), for a composition in a
    universe.

    Source: Written here, following C4's NbeKanCoeEquivPair.v's [cper_coe_equiv_pair], the same pair in the
    completeness model. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Import ComUTyping GluingCoeIsEquiv GluingEquivPair GluingEnvModel NbeKanCoeEquivSnd NbeKanCoeFun NbeKanCoeIsEquiv NbeSemDsubst.
Import ListNotations.

Section Line.
Variables (l j : nat) (U : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) (q p : dim).
Hypotheses (G : cereg E) (H : gcode_line l j U E D Delta u)
  (GK : forall X rho delta, cereg rho -> gkanv j X rho delta).

Local Notation X := (tm_dsubst1 q U).
Local Notation Y := (tm_dsubst1 p U).
Local Notation F := (coe_fun U q p).
Local Notation Pr := (coe_is_equiv U p q).
Local Notation x0 := (tm_dsubst1 (dsubst D q) u).
Local Notation y0 := (tm_dsubst1 (dsubst D p) u).
Local Notation f0 := (coe_fun u (dsubst D q) (dsubst D p)).
Local Notation p0 := (coe_is_equiv u (dsubst D p) (dsubst D q)).
Local Notation L := (is_equiv (TEl (tm_dshift (tm_dsubst1 q U))) (TEl U) (coe_fun (tm_dsubst (dup dshift) U) (dshift_dim q) (dvar 0))).

Let Pu s z (_ : Semantics.sat (dcomp s D) (ceq (dvar 0) (dvar 0))) : cper (TU j) (cenv_shift s E) (dscons z (dcomp s D)) (ctube U E D s z) (ctube U E D s z) :=
  gcl_per _ _ _ _ _ _ _ G H s z _ _.

Let HD : wf_ctx [] Delta := gcl_ctx _ _ _ _ _ _ _ H.
Let Tx : gtie Delta (TU j) x0 (ceval X E D) := gcl_point_tie _ _ _ _ _ _ _ G H q.
Let Ty : gtie Delta (TU j) y0 (ceval Y E D) := gcl_point_tie _ _ _ _ _ _ _ G H p.
Let Gx rho (Gr : cereg rho) : gl l (TU j) rho D Delta (TU j) x0 (ceval X E D) := gcl_point_any _ _ _ _ _ _ _ G H q rho D Gr.
Let Gy rho (Gr : cereg rho) : gl l (TU j) rho D Delta (TU j) y0 (ceval Y E D) := gcl_point_any _ _ _ _ _ _ _ G H p rho D Gr.

Let Pf : cper (TPi (TEl X) (ty_ren S (TEl Y))) E D (ceval F E D) (ceval F E D) :=
  cper_coe_fun j U U E E D q q p p G G (fun s z => gcl_per _ _ _ _ _ _ _ G H s z _ _) eq_refl eq_refl.

Let Pp : cper (is_equiv (TEl X) (TEl Y) F) E D (ceval Pr E D) (ceval Pr E D) :=
  cper_coe_is_equiv_at j p p q q _ U U E E D G G eq_refl eq_refl Pu (sat_a0 D).

Let Tp : gtie Delta (is_equiv (TEl x0) (TEl y0) f0) p0 (ceval Pr E D).
Proof.
  pose proof (gtie_coe_is_equiv _ _ _ _ _ _ _ q p G H) as T; rewrite ty_dsubst1_is_equiv_line in T; exact T.
Qed.

(** The line of proofs at [p], against the type at the closure. *)
Let C : cteq j L E (dscons (dsubst D p) D) (is_equiv (TEl X) (TEl Y) F) E D.
Proof.
  pose proof (cteq_line_is_equiv j q q _ U U E E D G G eq_refl Pu (sat_a0 D) dvar (dsubst D p)) as C0.
  assert (Q : seq (dscons (dsubst D p) (dcomp dvar D)) (dscons (dsubst D p) D)) by exact (dscons_seq _ _ _ (dcomp_id_l D)).
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) G G (ceenv_shift_dvar _ G) Q (ceenv_shift_dvar _ G) Q C0) as C1.
  rewrite <- is_equiv_line_at.
  assert (Q2 : seq (dscons (dsubst D p) D) (dcomp D (dscons p dvar))) by (intros [| n]; reflexivity).
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G G G (ceenv_refl _) (seq_sym _ _ (dcomp_id_r _)) (ceenv_refl _) Q2 C1) as C2.
  pose proof (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G) C2) as C3.
  rewrite ty_dsubst_id in C3; exact C3.
Qed.

Let Gp : gl j (is_equiv (TEl X) (TEl Y) F) E D Delta (is_equiv (TEl x0) (TEl y0) f0) p0 (ceval Pr E D).
Proof.
  pose proof (gl_coe_is_equiv _ _ _ _ _ _ _ q p G H GK) as Gm; rewrite ty_dsubst1_is_equiv_line in Gm.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G C Pp Gm) as Gn.
  rewrite Nat.max_id in Gn; exact Gn.
Qed.

(** The pair is tied to its value. *)
Theorem gtie_coe_equiv : gtie Delta (equiv (TEl x0) (TEl y0)) (pair f0 p0) (ceval (pair F Pr) E D).
Proof.
  exact (gtie_equiv_pair l j j X Y F E D Delta x0 y0 f0 G HD Tx Ty Gx Gy Pf (gtie_coe_fun _ _ _ _ _ _ _ _ _ G H) (gl_coe_fun _ _ _ _ _ _ _ q p G H GK) j Pr p0 Pp Tp Gp).
Qed.

(** And glued. *)
Theorem gl_coe_equiv : exists k, gl k (equiv (TEl X) (TEl Y)) E D Delta (equiv (TEl x0) (TEl y0)) (pair f0 p0) (ceval (pair F Pr) E D).
Proof.
  exact (gl_equiv_pair l j j X Y F E D Delta x0 y0 f0 G HD Tx Ty Gx Gy Pf (gtie_coe_fun _ _ _ _ _ _ _ _ _ G H) (gl_coe_fun _ _ _ _ _ _ _ q p G H GK) j Pr p0 Pp Tp Gp).
Qed.

End Line.

(** * Examples *)

(** A point's coercion to itself gives a pair tied to its value. *)
Example gtie_coe_equiv_here l j U E D Delta u q : cereg E -> gcode_line l j U E D Delta u ->
  (forall X rho delta, cereg rho -> gkanv j X rho delta) ->
  gtie Delta (equiv (TEl (tm_dsubst1 (dsubst D q) u)) (TEl (tm_dsubst1 (dsubst D q) u)))
    (pair (coe_fun u (dsubst D q) (dsubst D q)) (coe_is_equiv u (dsubst D q) (dsubst D q)))
    (ceval (pair (coe_fun U q q) (coe_is_equiv U q q)) E D).
Proof. intros G H GK; exact (gtie_coe_equiv _ _ _ _ _ _ _ q q G H GK). Qed.
