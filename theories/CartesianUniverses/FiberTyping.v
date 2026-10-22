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

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.FillTyping, CartesianUniverses.EquivTyping,
    CartesianUniverses.ComGlueLaws, CartesianUniverses.Functionality,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianUniverses Require Export FillTyping EquivTyping.
From Loquat.CartesianUniverses Require Import ComGlueLaws Functionality.
Import ListNotations.

(** * Paths of a contraction *)

Lemma contr_path_ty A u x :
  ty_subst1 x (ty_subst (up (scons u var))
    (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))) =
  TPath (ty_dshift A) u x.
Proof.
  rewrite ty_subst1_up; cbn; f_equal.
  rewrite ty_subst_dshift; f_equal.
  rewrite !ty_subst_ren; apply ty_subst_id.
Qed.

(** A contraction [c] of [A] joins its centre to any [x] in [A]. *)
Lemma has_ty_contr_path phi Gamma A c x :
  has_ty phi Gamma c (contractible A) -> has_ty phi Gamma x A ->
  has_ty phi Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x).
Proof.
  intros Hc Hx; rewrite <- contr_path_ty.
  apply (T_app _ _ A); [| exact Hx].
  pose proof (T_snd _ _ _ _ _ Hc) as Hs; unfold ty_subst1 in Hs; cbn [ty_subst] in Hs.
  rewrite ty_subst_ren, ty_subst_id in Hs; exact Hs.
Qed.

(** A path in a type that does not depend on its dimension, applied to
    a fresh dimension. *)
Lemma has_ty_papp_shift phi Gamma A a0 a1 p :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0)) (ty_dshift A).
Proof.
  intros Hp; pose proof (T_papp _ _ _ _ _ _ (dvar 0) (has_ty_dshift _ _ _ _ Hp)) as H.
  now rewrite ty_dsubst1_fill in H.
Qed.

Lemma tm_eq_papp_shift phi Gamma A a0 a1 p q :
  tm_eq phi Gamma p q (TPath (ty_dshift A) a0 a1) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
    (papp (tm_dshift q) (dvar 0)) (ty_dshift A).
Proof.
  intros E; pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ E dshift) as E'.
  pose proof (E_papp _ _ _ _ _ _ _ (dvar 0) (dvar 0) E' (Entailment.E_refl _ _)) as H.
  now rewrite ty_dsubst1_fill in H.
Qed.

Lemma papp_shift_end r p :
  tm_dsubst1 r (papp (tm_dshift p) (dvar 0)) = papp p r.
Proof. unfold tm_dsubst1; cbn; f_equal; exact (tm_dsubst1_shift r p). Qed.

(** * Extension of a partial element of a contractible type *)

(** The premises of the [com] of [contr_extend]. *)
Lemma kan_ok_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  kan_ok phi Gamma (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c).
Proof.
  intros HA Hc Hx.
  assert (Hp : has_ty (b :: phi) Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x))
    by (apply has_ty_contr_path; [apply has_ty_cof_weaken |]; assumption).
  split; [exact (proj1 (proj2 judg_dsubst) _ _ _ HA dshift) |].
  split; [exact (has_ty_papp_shift _ _ _ _ _ _ Hp) |].
  split; [rewrite ty_dsubst1_shift; exact (T_fst _ _ _ _ _ Hc) |].
  rewrite papp_shift_end; exact (E_papp0 _ _ _ _ _ _ Hp).
Qed.

(** [contr_extend] is an element of [A] that is [x] where [b] holds. *)
Lemma has_ty_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  has_ty phi Gamma (contr_extend A c b x) A /\
  tm_eq (b :: phi) Gamma (contr_extend A c b x) x A.
Proof.
  intros HA Hc Hx.
  assert (Hp : has_ty (b :: phi) Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x))
    by (apply has_ty_contr_path; [apply has_ty_cof_weaken |]; assumption).
  pose proof (kan_ok_contr_extend _ _ _ _ _ _ HA Hc Hx) as Hk.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as H.
  unfold contr_extend, hcom; split; [now rewrite ty_dsubst1_shift in H |].
  apply has_ty_cof_weaken with (a := b) in H.
  pose proof (E_com_tube _ _ _ _ _ _ _ _ H (E_hyp _ _ (in_eq _ _))) as E.
  rewrite papp_shift_end in E.
  pose proof (E_trans _ _ _ _ _ _ E (E_papp1 _ _ _ _ _ _ Hp)) as E'.
  now rewrite ty_dsubst1_shift in E'.
Qed.

(** * The fiber of an element of a Glue type *)

Lemma hfiber_path_ty B F v g :
  ty_subst1 g (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) =
  TPath (ty_dshift B) (app F g) v.
Proof.
  unfold ty_subst1; cbn.
  rewrite ty_subst_dshift, ty_subst_ren, !tm_subst_ren, ty_subst_id, !tm_subst_id.
  reflexivity.
Qed.

Section Fiber.

Variables (phi : list cof) (Gamma : list ty) (a : cof) (T : ty) (f : tm) (B : ty)
  (g v : tm).
Hypotheses (HG : wf_ty phi Gamma (TGlue a T f B)) (Ha : entails phi a)
  (Hg : has_ty phi Gamma g (TGlue a T f B)) (Hv : has_ty phi Gamma v B)
  (Ev : tm_eq phi Gamma (unglue a f g) v B).

(** The premises of the pair [glue_to_fiber a f g]. *)
Lemma glue_to_fiber_parts :
  wf_ty phi Gamma T /\
  wf_ty phi (T :: Gamma)
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S (equiv_fun f)) (var 0)) (tm_ren S v)) /\
  has_ty phi Gamma g T /\
  has_ty phi Gamma (plam (tm_dshift (unglue a f g))) (TPath (ty_dshift B) (app (equiv_fun f) g) v).
Proof.
  destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (proj1 (proj2 judg_cof_le) _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'.
  assert (HF : has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B))) by exact (T_fst _ _ _ _ _ Hf').
  pose proof (hfiber_wf _ _ _ _ _ _ HT' HB HF Hv) as Hw.
  split; [exact HT' |]; split; [exact (proj2 (wf_sigma_inv _ _ _ _ Hw)) |].
  split; [exact (T_conv _ _ _ _ _ Hg (TE_glue_face _ _ _ _ _ _ HG Ha)) |].
  apply T_plam.
  - exact (has_ty_dshift _ _ _ _ (T_unglue _ _ _ _ _ _ _ Hf Hg)).
  - rewrite tm_dsubst1_shift, ty_dsubst1_shift; exact (E_unglue_face _ _ _ _ _ _ _ Hg Ha).
  - rewrite tm_dsubst1_shift, ty_dsubst1_shift; exact Ev.
Qed.

(** Where [α] holds, [glue_to_fiber a f g] is in the fiber of [f] over
    [v] when [unglue a f g] is [v]. *)
Lemma has_ty_glue_to_fiber :
  has_ty phi Gamma (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v).
Proof.
  destruct glue_to_fiber_parts as (HT & HP & HgT & Hp).
  apply T_pair; [exact HT | exact HP | exact HgT | now rewrite hfiber_path_ty].
Qed.

End Fiber.

(** Where [α] holds, a term equal to [glue_to_fiber a f g] has the path
    of [glue_to_fiber a f g]. *)
Lemma fiber_snd_eq phi Gamma a T f B g v h :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  tm_eq phi Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v) ->
  tm_eq phi Gamma (snd h) (plam (tm_dshift (unglue a f g)))
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) v).
Proof.
  intros HG Ha Hg Hv Ev E.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG Ha Hg Hv Ev) as (HT & HP & HgT & Hp).
  rewrite <- hfiber_path_ty; rewrite <- hfiber_path_ty in Hp.
  pose proof (E_snd _ _ _ _ _ _ E) as E1.
  pose proof (E_snd_beta _ _ _ _ _ _ HT HP HgT Hp) as E2.
  pose proof (E_trans _ _ _ _ _ _ (E_fst _ _ _ _ _ _ E)
    (E_fst_beta _ _ _ _ _ _ HT HP HgT Hp)) as Ef.
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ HT) HP HgT
    (E_sym _ _ _ _ _ Ef)) as TE.
  exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E2 TE)).
Qed.

(** * Contractions of fibers *)

(** The second component of an equivalence at [v] contracts the fiber
    over [v]. *)
Lemma has_ty_equiv_contr phi Gamma T B f v :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma v B ->
  has_ty phi Gamma (app (snd f) v) (contractible (hfiber T B (equiv_fun f) v)).
Proof.
  intros Hf Hv; pose proof (T_snd _ _ _ _ _ Hf) as Hs.
  unfold ty_subst1 at 1 in Hs; cbn [ty_subst] in Hs.
  rewrite ty_subst_ren, ty_subst_id, ty_subst_contractible, ty_subst_hfiber in Hs.
  pose proof (T_app _ _ _ _ _ _ Hs Hv) as H.
  unfold ty_subst1 in H; rewrite ty_subst_contractible, ty_subst_hfiber in H.
  cbn [tm_subst] in H.
  rewrite !ty_subst_comp, !ty_subst_ren in H; cbn in H.
  rewrite tm_subst_ren, tm_subst_id in H; rewrite !ty_subst_id in H; exact H.
Qed.
