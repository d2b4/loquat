(** Typing of the parts of C4's Kan equation of Glue types that do not
    compose in a Glue type: a contraction joins its centre to any
    element; [contr_extend] extends a partial element of a contractible
    type; where [α] holds, [glue_to_fiber] puts an element of a Glue
    type in the fiber of its equivalence over its [unglue]; and the
    second component of an equivalence contracts each fiber.

    Source: Written here, following C3's FiberTyping.v
    (CartesianCircle), whose statements and proofs hold unchanged over
    C4's judgments, and through it C2's FiberTyping.v (CartesianGlue),
    itself written for the definitions of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.7 ([Contractible], [HFiber], [Equiv] and
    [contr_extend_partial], pp. 442–443) and §2.11 ([glue_to_fiber], p.
    448), which state them with no typing lemmas.

    The proofs are LibCubical.FiberTyping's, taken at this row's
    judgments; the row keeps the laws of its syntax that the library
    takes.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.FillTyping, CartesianUniverses.EquivTyping,
    CartesianUniverses.ComGlueLaws, CartesianUniverses.Functionality,
    LibCubical.FiberTyping, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianUniverses Require Export FillTyping EquivTyping.
From Loquat.CartesianUniverses Require Import ComGlueLaws Functionality.
From Loquat.LibCubical Require FiberTyping.
Import ListNotations.

(** * Laws of this row's syntax, which the library takes *)

Lemma contr_path_ty A u x :
  ty_subst1 x (ty_subst (up (scons u var))
    (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))) =
  TPath (ty_dshift A) u x.
Proof.
  rewrite ty_subst1_up; cbn; f_equal.
  rewrite ty_subst_dshift; f_equal.
  rewrite !ty_subst_ren; apply ty_subst_id.
Qed.

Lemma papp_shift_end r p :
  tm_dsubst1 r (papp (tm_dshift p) (dvar 0)) = papp p r.
Proof. unfold tm_dsubst1; cbn; f_equal; exact (tm_dsubst1_shift r p). Qed.

Lemma hfiber_path_ty B F v g :
  ty_subst1 g (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) =
  TPath (ty_dshift B) (app F g) v.
Proof.
  unfold ty_subst1; cbn.
  rewrite ty_subst_dshift, ty_subst_ren, !tm_subst_ren, ty_subst_id, !tm_subst_id.
  reflexivity.
Qed.

Lemma ty_subst1_pi_shift u A B :
  ty_subst1 u (TPi (ty_ren S A) B) = TPi A (ty_subst (up (scons u var)) B).
Proof. unfold ty_subst1; cbn [ty_subst]; now rewrite ty_subst_ren, ty_subst_id. Qed.

Lemma equiv_contr_ty T B f v :
  ty_subst1 v (ty_subst (up (scons f var))
    (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))) =
  contractible (hfiber T B f v).
Proof.
  unfold ty_subst1; rewrite !ty_subst_contractible, !ty_subst_hfiber; cbn [tm_subst].
  rewrite !ty_subst_comp, !ty_subst_ren; cbn.
  rewrite tm_subst_ren, tm_subst_id, !ty_subst_id; reflexivity.
Qed.

(** The lemmas below are proved by LibCubical.FiberTyping's, taken at
    C1a's and this row's syntax, judgments, definitions and rules:
    [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 ceq cshift cshift_ctx entails cof_le
  ty tm ty_dsubst1 tm_dsubst1 ty_dshift tm_dshift (ty_dsubst (dup dshift))
  dshift_ctx ty_ren tm_ren ty_subst up scons ty_subst1 TPi TSigma TPath TGlue
  var app pair fst snd plam papp unglue com hcom contractible hfiber equiv
  equiv_fun contr_extend glue_to_fiber wf_ctx wf_ty has_ty ty_eq tm_eq kan_ok
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ => eq_refl)
  Entailment.E_hyp Entailment.E_refl cof_le_cut ty_dsubst1_shift
  tm_dsubst1_shift ty_dsubst1_fill papp_shift_end ty_subst1_pi_shift
  contr_path_ty hfiber_path_ty equiv_contr_ty
  T_app T_pair T_fst T_snd T_plam T_papp T_unglue T_conv TE_glue_face
  E_sym E_trans E_conv E_fst E_snd E_fst_beta E_snd_beta E_papp E_papp0
  E_papp1 E_com_tube E_unglue_face
  wf_ty_wf_ctx (fun phi Gamma A H => proj1 (proj2 judg_dsubst) phi Gamma A H dshift)
  has_ty_dshift
  (fun phi Gamma t u A H => proj2 (proj2 (proj2 (proj2 judg_dsubst))) phi Gamma t u A H dshift)
  has_ty_cof_weaken has_ty_cof_cut (proj1 (proj2 judg_cof_le)) wf_sigma_inv
  wf_glue_inv ty_eq_subst1_arg has_ty_kan hfiber_wf).

(** * Paths of a contraction *)

(** A contraction [c] of [A] joins its centre to any [x] in [A]. *)
Lemma has_ty_contr_path phi Gamma A c x :
  has_ty phi Gamma c (contractible A) -> has_ty phi Gamma x A ->
  has_ty phi Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x).
Proof. apply (gen LibCubical.FiberTyping.has_ty_contr_path). Qed.

(** A path in a type that does not depend on its dimension, applied to
    a fresh dimension. *)
Lemma has_ty_papp_shift phi Gamma A a0 a1 p :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0)) (ty_dshift A).
Proof. apply (gen LibCubical.FiberTyping.has_ty_papp_shift). Qed.

Lemma tm_eq_papp_shift phi Gamma A a0 a1 p q :
  tm_eq phi Gamma p q (TPath (ty_dshift A) a0 a1) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
    (papp (tm_dshift q) (dvar 0)) (ty_dshift A).
Proof. apply (gen LibCubical.FiberTyping.tm_eq_papp_shift). Qed.

(** * Extension of a partial element of a contractible type *)

(** The premises of the [com] of [contr_extend]. *)
Lemma kan_ok_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  kan_ok phi Gamma (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c).
Proof. apply (gen LibCubical.FiberTyping.kan_ok_contr_extend). Qed.

(** [contr_extend] is an element of [A] that is [x] where [b] holds. *)
Lemma has_ty_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  has_ty phi Gamma (contr_extend A c b x) A /\
  tm_eq (b :: phi) Gamma (contr_extend A c b x) x A.
Proof. apply (gen LibCubical.FiberTyping.has_ty_contr_extend). Qed.

(** * The fiber of an element of a Glue type *)

(** The premises of the pair [glue_to_fiber a f g]. *)
Lemma glue_to_fiber_parts phi Gamma a T f B g v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  wf_ty phi Gamma T /\
  wf_ty phi (T :: Gamma)
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S (equiv_fun f)) (var 0)) (tm_ren S v)) /\
  has_ty phi Gamma g T /\
  has_ty phi Gamma (plam (tm_dshift (unglue a f g))) (TPath (ty_dshift B) (app (equiv_fun f) g) v).
Proof. apply (gen LibCubical.FiberTyping.glue_to_fiber_parts). Qed.

(** Where [α] holds, [glue_to_fiber a f g] is in the fiber of [f] over
    [v] when [unglue a f g] is [v]. *)
Lemma has_ty_glue_to_fiber phi Gamma a T f B g v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  has_ty phi Gamma (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v).
Proof. apply (gen LibCubical.FiberTyping.has_ty_glue_to_fiber). Qed.

(** Where [α] holds, a term equal to [glue_to_fiber a f g] has the path
    of [glue_to_fiber a f g]. *)
Lemma fiber_snd_eq phi Gamma a T f B g v h :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  tm_eq phi Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v) ->
  tm_eq phi Gamma (snd h) (plam (tm_dshift (unglue a f g)))
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) v).
Proof. apply (gen LibCubical.FiberTyping.fiber_snd_eq). Qed.

(** * Contractions of fibers *)

(** The second component of an equivalence at [v] contracts the fiber
    over [v]. *)
Lemma has_ty_equiv_contr phi Gamma T B f v :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma (app (snd f) v) (contractible (hfiber T B (equiv_fun f) v)).
Proof. apply (gen LibCubical.FiberTyping.has_ty_equiv_contr). Qed.
