(** Facts of the two-point model of C1b that its soundness uses: the
    environments of extended and shifted contexts, the
    elements of path types, which are singletons, and the value of the
    right side of [com]'s equation in a path type.

    Source: Written here, for the model of [Model.v], with the
    valuations of C1a's [Valuations.v].

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.ModelLaws, CartesianPaths.Induction,
    CartesianInterval.Valuations, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPaths Require Export ModelLaws Induction.
Import ListNotations.

(** * Environments of contexts *)

Lemma sctx_shift Gamma z rho g :
  sctx Gamma rho g -> sctx (dshift_ctx Gamma) (bcons z rho) g.
Proof.
  intros H n B Hn; apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
  apply sty_dshift, H, HA.
Qed.

Lemma sctx_cons Gamma A rho g v :
  sctx Gamma rho g -> sty A rho g v -> sctx (A :: Gamma) rho (vcons v g).
Proof.
  intros H Hv n B Hn; inversion Hn; subst; simpl; apply sty_ren_S; auto.
Qed.

(** * Path types are singletons *)

(** Two types with the same elements give [com] the same value when its
    cofibration fails. *)
Lemma coev_unique A A' rho g x :
  (forall v, sty A rho g v <-> sty A' rho g v) ->
  sty A rho g (coev A rho g x) -> coev A rho g x = coev A' rho g x.
Proof.
  intros HA Hx; destruct A as [| A a0 a1], A' as [| A' a0' a1']; simpl in *.
  - reflexivity.
  - pose proof Hx as Hb; apply HA in Hx; destruct Hx as [Hx _].
    destruct Hb; congruence.
  - apply HA in Hx; destruct Hx as [Hx | Hx]; discriminate.
  - apply HA in Hx; now destruct Hx as [Hx _].
Qed.

(** An element of a path type at an endpoint. *)
Lemma sty_papp A a0 a1 r rho g v :
  sty (TPath A a0 a1) rho g v -> sty (ty_dsubst1 r A) rho g (vapp v (deval rho r)).
Proof.
  intros [-> [H0 H1]]; apply sty_dsubst1; now destruct (deval rho r).
Qed.

(** The value of the right side of [com]'s equation in a path type:
    each endpoint is the tube's when the cofibration holds, and the
    type's endpoint at [r'] otherwise. *)
Lemma ev_com_path A a0 a1 r r' a t b rho g :
  ev (com_path A a0 a1 r r' a t b) rho g =
  vpath
    (if satb (dval rho) a then vapp (ev t (bcons (deval rho r') rho) g) false
     else ev a0 (bcons (deval rho r') rho) g)
    (if satb (dval rho) a then vapp (ev t (bcons (deval rho r') rho) g) true
     else ev a1 (bcons (deval rho r') rho) g).
Proof.
  unfold com_path; cbn [ev]; f_equal.
  all: rewrite deval_shift, !satb_shift.
  all: cbn [satb dsubst dval bcons deval bdim dim_eqb]; rewrite ?orb_true_r.
  all: rewrite !(proj2 ev_dsubst_all); destruct (satb (dval rho) a);
    (erewrite ev_ext; [reflexivity | now intros [|n] | reflexivity]).
Qed.
