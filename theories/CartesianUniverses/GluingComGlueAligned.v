(** The aligned composition at a Glue line ([com_glue], ComGlue.v) in C4's gluing family (Gluing.v):
    [com_glue] glued and tied to its value by GluingIcomAt.v's [gl_icom_at] ([gl_com_glue_at]), and the
    premises of the model's [icom_glue] ([ic_kan_com_glue]), both at the widened tube of
    GluingComGlueAt.v. Part (n4e5f1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComGlueAt.v (CartesianCircle),
    [glued_com_glue_eval_at]. Departure: the premises of the model's [icom_glue] are stated too, for
    the composition off its cofibration (GluingKanGlueOff.v).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingComGlueAt.
From Loquat.CartesianUniverses Require Import GluingKanFiber.
Import ListNotations.

Section ComGlueAligned.
Variables (l : nat) (c0 : cof) (T0 : ty) (f0 : tm) (B0 : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (Hoff : decide [] (csubst delta (call c0)) = false)
  (H : gcom_prem l (TGlue c0 T0 f0 B0) rho delta Delta A' r r' a t b T B).

Local Notation a' := (csubst (dup delta) c0).
Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').
Local Notation ci := (csubst delta a).
Local Notation Ac := (TGlue c0 T0 f0 B0).
Local Notation L := (ty_dsubst (dup dshift) T0).

Variables (T' : ty) (f' : tm) (B' : ty).
Hypothesis (QL : ty_eq [] (dshift_ctx Delta) A' (TGlue a' T' f' B')).

Local Notation Fi := (fill T' r1 ci t b).
Local Notation Fc := (fill T0 r a T B).
Local Notation Wi := (tsplit (cshift ci) t (cshift (call a')) Fi).
Local Notation Wc := (tsplit (cshift a) T (cshift (call c0)) Fc).

(** The composition's Kan predicate at the Glue line, and [T]'s at the filler's line, where [∀z.α]
    holds. *)
Hypotheses (KA : forall s, ckan_at l Ac Ac (Es s) (Es s) (Ds s))
  (KL : forall s, Semantics.sat (Ds s) (call c0) -> forall s',
     ckan_at l L L (cenv_shift s' (cenv_shift dshift (Es s))) (cenv_shift s' (cenv_shift dshift (Es s))) (dcomp s' (dup (Ds s))))
  (GKL : forall s, Semantics.sat (Ds s) (call c0) -> forall s',
     gkan l L (cenv_shift s' (cenv_shift dshift (Es s))) (dcomp s' (dup (Ds s)))).

Let Pw := gcom_prem_widen l c0 T0 f0 B0 rho delta Delta A' r r' a t b T B G Hoff H T' f' B' QL KA KL GKL.

Local Notation Tc := (ty_dsubst1 r' T0).
Local Notation Bc := (ty_dsubst1 r' B0).
Local Notation Fn := (tm_dsubst1 r' f0).
Local Notation Vc := (com B0 r r' (cor a (call c0)) (unglue c0 f0 Wc) (unglue (csubst1 r c0) (tm_dsubst1 r f0) B)).
Local Notation Fib := (hfiber Tc Bc (equiv_fun Fn) Vc).

Variables (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype) (ET : stage -> gterm)
  (PF : stage -> gtype) (EF : stage -> gterm).
Hypotheses (DB : forall s, glu l B0 (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l T0 (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (dcomp s (dup delta)) c0) = true ->
     glu l (equiv T0 B0) (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta)) (PF s) (EF s))
  (Pa : gglue_parts c0 T0 f0 B0 (cenv_shift dshift rho) (dup delta) PB PT EF (dshift_ctx Delta) a' T' f' B')
  (KB : forall s, ckan_at l B0 B0 (Es s) (Es s) (Ds s))
  (GK : forall s, gkan l B0 (Es s) (Ds s))
  (KF : forall s, decide [] (csubst (Ds s) (csubst1 r' c0)) = true -> ckan_at l (ty_dshift Fib) (ty_dshift Fib) (Es s) (Es s) (Ds s))
  (HP : forall s, decide [] (csubst (Ds s) (csubst1 r' c0)) = true -> gfiber_parts_kan l (ty_dshift Tc) (ty_dshift Bc) (Es s) (Ds s))
  (KW : forall s, ckan_at l (ty_dshift Bc) (ty_dshift Bc) (Es s) (Es s) (Ds s))
  (KG : gkan l (ty_dshift Bc) rho delta).

(** [com_glue] is glued and tied to its value at the target. *)
Theorem gl_com_glue_at :
  gl_one l Ac rho (dscons r2 delta) Delta (ty_dsubst1 r2 A') (com_glue a' T' f' B' r1 r2 ci t b)
    (ceval (com_glue c0 T0 f0 B0 r r' a T B) rho delta) /\
  gtie Delta (ty_dsubst1 r2 A') (com_glue a' T' f' B' r1 r2 ci t b)
    (ceval (com_glue c0 T0 f0 B0 r r' a T B) rho delta).
Proof.
  exact (gl_icom_at l c0 T0 f0 B0 rho delta Delta A' r r' (cor a (call c0)) Wi b Wc B G Hoff Pw
    T' f' B' PB EB PT ET PF EF DB DT DF QL Pa KB GK KF HP KW KG).
Qed.

(** The premises of the model's [icom_glue] at the widened tube. *)
Theorem ic_kan_com_glue :
  ic_kan l c0 T0 f0 B0 c0 T0 f0 B0 rho rho delta r r r' r' (cor a (call c0)) (cor a (call c0)) Wc Wc B B.
Proof.
  exact (ic_kan_at l c0 T0 f0 B0 rho delta Delta A' r r' (cor a (call c0)) Wi b Wc B G Hoff Pw
    T' f' B' PB EB PT ET PF EF DB DT DF QL Pa KB GK KF KW).
Qed.

End ComGlueAligned.
