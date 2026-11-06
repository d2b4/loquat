(** The typing of the right sides of C3's Kan equations of Σ and Π
    types: the premises of the two [com]s in [com_sigma] and of the [com] under
    [λa] in [com_pi], when the left side has the premises of a [com];
    and [com_sigma] and [com_pi] have the type of the left side.

    Source: Written here, following C2's ComPiSigmaTyping.v (CartesianGlue),
    and through it C1c's ComPiSigmaTyping.v
    (CartesianPiSigma), whose statements hold unchanged over C3's
    judgments, for the equations of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (filling, p. 442), §2.8 (Σ, p. 445) and §2.9
    (Π, p. 446), which state them with the typing of their left sides
    only. The paper says why the second component of [com_sigma] has its
    type (p. 445): the filler is [fst b] at [r], [fst t] on [α], and the
    first component at [r']; and why the base of the [com] in [com_pi]
    does (p. 446): at [r] the filler is the coercion of [a] to [r]. At
    [r'] it is [a] itself, so the body has the codomain at [a].

    The proofs are LibCubical.ComPiSigmaTyping's, taken at this row's
    judgments.

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.FillTyping, CartesianCircle.Injectivity,
    CartesianCircle.Functionality, LibCubical.ComPiSigmaTyping,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export FillTyping.
From Loquat.CartesianCircle Require Import Injectivity Functionality.
From Loquat.LibCubical Require ComPiSigmaTyping.
Import ListNotations.

(** Two laws of this row's syntax, which the library takes. *)

Lemma ty_dsubst1_subst1 s u C :
  ty_dsubst1 s (ty_subst1 u C) = ty_subst1 (tm_dsubst1 s u) (ty_dsubst1 s C).
Proof. apply ty_dsubst_subst1. Qed.

Lemma ty_subst_scons_shift u B :
  ty_subst (scons u (fun n => var (S n))) B = ty_subst1 u (ty_ren (up_ren S) B).
Proof. unfold ty_subst1; rewrite ty_subst_ren; apply ty_subst_ext; now intros [|n]. Qed.

(** The theorems below are proved by LibCubical.ComPiSigmaTyping's,
    taken at C1a's and this row's syntax, judgments, definitions and
    rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof ceq cbot cshift cshift_ctx entails cof_le
  ty tm ty_dsubst1 tm_dsubst1 ty_dshift dshift_ctx up_ren ty_ren tm_ren
  ty_subst scons ty_subst1 TPi TSigma var lam app pair fst snd abort com fill
  coe com_sigma com_pi in_ctx ren_ok wf_ctx wf_ty has_ty ty_eq tm_eq kan_ok
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ => eq_refl)
  Entailment.E_refl cof_le_tl ty_dsubst1_subst1
  (fun xi r t => tm_dsubst_ren t (dscons r dvar) xi) ty_ren_dsubst1
  ty_subst_scons_shift ty_subst1_var0_shift fill_dsubst1
  in_here C_cons T_var (fun phi Gamma A B t HA _ => T_lam phi Gamma A B t HA)
  T_app T_pair T_fst T_snd T_conv TE_refl TE_trans
  Typing.E_refl E_sym E_trans E_conv E_app E_fst E_snd E_com_refl
  wf_pi_inv wf_sigma_inv wf_ctx_dshift wf_ctx_cof_weaken wf_ty_cof_cons
  has_ty_cof_weaken wf_ty_dsubst1 has_ty_dsubst1 wf_ty_weaken has_ty_weaken
  ren_ok_shift ren_ok_up wf_ty_ren tm_eq_ren wf_ty_subst1 ty_eq_subst1_arg
  tm_eq_cof_le has_ty_kan has_ty_fill fill_tube fill_base kan_ok_coe
  has_ty_coe).

(** * Σ types *)

Lemma kan_ok_sigma_fst phi Gamma A B r r' a t b :
  kan_ok phi Gamma (TSigma A B) r r' a t b -> kan_ok phi Gamma A r r' a (fst t) (fst b).
Proof. apply (gen LibCubical.ComPiSigmaTyping.kan_ok_sigma_fst). Qed.

Theorem kan_ok_sigma_snd phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  kan_ok phi Gamma (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b).
Proof. apply (gen LibCubical.ComPiSigmaTyping.kan_ok_sigma_snd). Qed.

(** At [r'] the filler is the first component, so the second
    component has the type of the left side's second projection. *)
Theorem com_sigma_parts phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  wf_ty phi Gamma (ty_dsubst1 r' A) /\
  wf_ty phi (ty_dsubst1 r' A :: Gamma) (ty_dsubst1 r' B) /\
  has_ty phi Gamma (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' A) /\
  has_ty phi Gamma (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b))
    (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B)).
Proof. apply (gen LibCubical.ComPiSigmaTyping.com_sigma_parts). Qed.

Theorem has_ty_com_sigma phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  has_ty phi Gamma (com_sigma A B r r' a t b) (ty_dsubst1 r' (TSigma A B)).
Proof. apply (gen LibCubical.ComPiSigmaTyping.has_ty_com_sigma). Qed.

(** * Π types *)

(** The argument [a] under [λa], coerced from [r'] along the domain. *)
Lemma kan_ok_pi_arg phi Gamma A B r r' r'' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  kan_ok phi (ty_dsubst1 r' A :: Gamma) (ty_ren S A) r' r'' cbot abort (var 0).
Proof. apply (gen LibCubical.ComPiSigmaTyping.kan_ok_pi_arg). Qed.

(** The [com] under [λa]: its line is [B] at the filler of the
    coercion of [a] from [r']. *)
Theorem kan_ok_pi_body phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  kan_ok phi (ty_dsubst1 r' A :: Gamma) (ty_subst (scons F (fun n => var (S n))) B) r r' a
    (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))).
Proof. apply (gen LibCubical.ComPiSigmaTyping.kan_ok_pi_body). Qed.

(** At [r'] the filler is [a] itself, so the body's type is the
    codomain at [a]. *)
Lemma ty_eq_pi_body phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  ty_eq phi (ty_dsubst1 r' A :: Gamma)
    (ty_dsubst1 r' (ty_subst (scons (fill (ty_ren S A) r' cbot abort (var 0))
       (fun n => var (S n))) B))
    (ty_dsubst1 r' B).
Proof. apply (gen LibCubical.ComPiSigmaTyping.ty_eq_pi_body). Qed.

Theorem has_ty_pi_body phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  has_ty phi (ty_dsubst1 r' A :: Gamma)
    (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
       (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))))
    (ty_dsubst1 r' B).
Proof. apply (gen LibCubical.ComPiSigmaTyping.has_ty_pi_body). Qed.

Theorem has_ty_com_pi phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  has_ty phi Gamma (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)).
Proof. apply (gen LibCubical.ComPiSigmaTyping.has_ty_com_pi). Qed.
