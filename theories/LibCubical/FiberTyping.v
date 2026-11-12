(** The typing of the parts of the cubical rows' Kan equation of Glue
    types that do not compose in a Glue type, generic over the terms and
    the judgments: a contraction joins its centre to any element;
    [contr_extend] extends a partial element of a contractible type;
    where [α] holds, [glue_to_fiber] puts an element of a Glue type in
    the fiber of its equivalence over its [unglue]; and the second
    component of an equivalence contracts each fiber. As in
    [EquivTyping.v], each lemma takes C1a's cofibrations, the row's
    syntax, judgments and definitions, and the rules and lemmas its
    proof uses as arguments, every one of them in the order of the
    section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them. The row's definitions, and its
    dimension shift through path types, are hypotheses that it proves
    by [eq_refl]; the laws of its substitutions that the proofs use are
    hypotheses stated at the types they rewrite.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C2's to C4's [FiberTyping.v]
    (CartesianGlue, CartesianCircle, CartesianUniverses), written for
    the definitions of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.7 ([Contractible], [HFiber], [Equiv] and
    [contr_extend_partial], pp. 442–443) and §2.11 ([glue_to_fiber],
    p. 448), which give the types of [contr_extend_partial] (p. 442) and
    [glue_to_fiber] (p. 448), the latter with the reasons its two
    components are typed, but derive neither.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section FiberTyping.

(** C1a's dimension terms and cofibrations, and its entailment and
    order. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (ceq : dim -> dim -> cof) (cshift : cof -> cof) (cshift_ctx : list cof -> list cof)
  (entails : list cof -> cof -> Prop) (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments and definitions; [ty_dup]
    is the row's dimension substitution by [dup dshift]. *)
Variables (ty tm : Type)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm) (ty_dup : ty -> ty)
  (dshift_ctx : list ty -> list ty)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (up : (nat -> tm) -> nat -> tm)
  (scons : tm -> (nat -> tm) -> nat -> tm) (ty_subst1 : tm -> ty -> ty)
  (TPi TSigma : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (TGlue : cof -> ty -> tm -> ty -> ty)
  (var : nat -> tm) (app pair : tm -> tm -> tm) (fst snd plam : tm -> tm)
  (papp : tm -> dim -> tm) (unglue : cof -> tm -> tm -> tm)
  (com hcom : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (contractible : ty -> ty) (hfiber : ty -> ty -> tm -> tm -> ty) (equiv : ty -> ty -> ty)
  (equiv_fun : tm -> tm) (contr_extend : ty -> tm -> cof -> tm -> tm)
  (glue_to_fiber : cof -> tm -> tm -> tm)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop).

(** C1a's and the row's definitions and computations, which the row
    proves by [eq_refl]. *)
Hypotheses
  (cshift_ctx_cons : forall a phi, cshift_ctx (a :: phi) = cshift a :: cshift_ctx phi)
  (ty_dshift_path : forall A a0 a1,
    ty_dshift (TPath A a0 a1) = TPath (ty_dup A) (tm_dshift a0) (tm_dshift a1))
  (hcom_def : forall A r r' a t b, hcom A r r' a t b = com (ty_dshift A) r r' a t b)
  (contractible_def : forall A, contractible A =
    TSigma A (TPi (ty_ren S A) (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))))
  (hfiber_def : forall T B f b, hfiber T B f b =
    TSigma T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b)))
  (equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B))
      (TPi (ty_ren S B)
         (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))))
  (equiv_fun_def : forall f, equiv_fun f = fst f)
  (contr_extend_def : forall A c b x, contr_extend A c b x =
    hcom A d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c))
  (glue_to_fiber_def : forall a f g,
    glue_to_fiber a f g = pair g (plam (tm_dshift (unglue a f g))))
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A))).

(** C1a's rules of entailment and order, and the row's laws, stated at
    the types they rewrite. *)
Hypotheses
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (entails_refl : forall phi r, entails phi (ceq r r))
  (cof_le_cut : forall phi a, entails phi a -> cof_le phi (a :: phi))
  (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
  (tm_dsubst1_shift : forall r t, tm_dsubst1 r (tm_dshift t) = t)
  (ty_dsubst1_fill : forall A, ty_dsubst1 (dvar 0) (ty_dup A) = A)
  (papp_shift_end : forall r p, tm_dsubst1 r (papp (tm_dshift p) (dvar 0)) = papp p r)
  (ty_subst1_pi_shift : forall u A B,
    ty_subst1 u (TPi (ty_ren S A) B) = TPi A (ty_subst (up (scons u var)) B))
  (contr_path_ty : forall A u x,
    ty_subst1 x (ty_subst (up (scons u var))
      (TPath (ty_dshift (ty_ren S (ty_ren S A))) (var 1) (var 0))) =
    TPath (ty_dshift A) u x)
  (hfiber_path_ty : forall B F v g,
    ty_subst1 g (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) =
    TPath (ty_dshift B) (app F g) v)
  (equiv_contr_ty : forall T B f v,
    ty_subst1 v (ty_subst (up (scons f var))
      (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))) =
    contractible (hfiber T B f v)).

(** The row's rules. *)
Hypotheses
  (T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A -> has_ty phi Gamma (app t u) (ty_subst1 u B))
  (T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> has_ty phi Gamma (pair u v) (TSigma A B))
  (T_fst : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A)
  (T_snd : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (snd t) (ty_subst1 (fst t) B))
  (T_plam : forall phi Gamma A t a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1))
  (T_papp : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A))
  (T_unglue : forall phi Gamma a T f B g,
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
    has_ty phi Gamma (unglue a f g) B)
  (T_conv : forall phi Gamma t A B, has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B)
  (TE_glue_face : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a -> ty_eq phi Gamma (TGlue a T f B) T)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A)
  (E_conv : forall phi Gamma t u A B, tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B)
  (E_fst : forall phi Gamma A B t t',
    tm_eq phi Gamma t t' (TSigma A B) -> tm_eq phi Gamma (fst t) (fst t') A)
  (E_snd : forall phi Gamma A B t t',
    tm_eq phi Gamma t t' (TSigma A B) -> tm_eq phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B))
  (E_fst_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> tm_eq phi Gamma (fst (pair u v)) u A)
  (E_snd_beta : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B))
  (E_papp : forall phi Gamma A a0 a1 t t' r r',
    tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A))
  (E_papp0 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A))
  (E_papp1 : forall phi Gamma A a0 a1 t,
    has_ty phi Gamma t (TPath A a0 a1) -> tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A))
  (E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A))
  (E_unglue_face : forall phi Gamma a T f B g,
    has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (unglue a f g) (app (equiv_fun f) g) B).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma)
  (wf_ty_dshift : forall phi Gamma A,
    wf_ty phi Gamma A -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A))
  (has_ty_dshift : forall phi Gamma t A,
    has_ty phi Gamma t A -> has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift A))
  (tm_eq_dshift : forall phi Gamma t u A,
    tm_eq phi Gamma t u A ->
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (tm_dshift u) (ty_dshift A))
  (has_ty_cof_weaken : forall phi a Gamma t A, has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A)
  (has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A)
  (wf_ty_cof_le : forall phi Gamma A, wf_ty phi Gamma A ->
    forall psi, cof_le psi phi -> wf_ty psi Gamma A)
  (wf_sigma_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B)
  (wf_glue_inv : forall phi Gamma a T f B,
    wf_ty phi Gamma (TGlue a T f B) ->
    wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B))
  (ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C))
  (has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (hfiber_wf : forall phi Gamma T B f b,
    wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    wf_ty phi Gamma (hfiber T B f b)).

(** * Paths of a contraction *)

(** A contraction [c] of [A] joins its centre to any [x] in [A]. *)
Lemma has_ty_contr_path phi Gamma A c x :
  has_ty phi Gamma c (contractible A) -> has_ty phi Gamma x A ->
  has_ty phi Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x).
Proof.
  intros Hc Hx; rewrite <- (contr_path_ty A (fst c) x).
  apply (T_app _ _ A); [| exact Hx].
  rewrite contractible_def in Hc; pose proof (T_snd _ _ _ _ _ Hc) as Hs.
  rewrite ty_subst1_pi_shift in Hs; exact Hs.
Qed.

(** A path in a type that does not depend on its dimension, applied to
    a fresh dimension. *)
Lemma has_ty_papp_shift phi Gamma A a0 a1 p :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0)) (ty_dshift A).
Proof.
  intros Hp; pose proof (has_ty_dshift _ _ _ _ Hp) as H0; rewrite ty_dshift_path in H0.
  pose proof (T_papp _ _ _ _ _ _ (dvar 0) H0) as H.
  now rewrite ty_dsubst1_fill in H.
Qed.

Lemma tm_eq_papp_shift phi Gamma A a0 a1 p q :
  tm_eq phi Gamma p q (TPath (ty_dshift A) a0 a1) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0))
    (papp (tm_dshift q) (dvar 0)) (ty_dshift A).
Proof.
  intros E; pose proof (tm_eq_dshift _ _ _ _ _ E) as E'; rewrite ty_dshift_path in E'.
  pose proof (E_papp _ _ _ _ _ _ _ (dvar 0) (dvar 0) E' (entails_refl _ _)) as H.
  now rewrite ty_dsubst1_fill in H.
Qed.

(** * Extension of a partial element of a contractible type *)

(** The premises of the [com] of [contr_extend]. *)
Lemma kan_ok_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  kan_ok phi Gamma (ty_dshift A) d0 d1 b (papp (tm_dshift (app (snd c) x)) (dvar 0)) (fst c).
Proof.
  intros HA Hc Hx.
  assert (Hp : has_ty (b :: phi) Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x))
    by (apply has_ty_contr_path; [apply has_ty_cof_weaken |]; assumption).
  rewrite kan_ok_def; split; [exact (wf_ty_dshift _ _ _ HA) |].
  split; [rewrite <- cshift_ctx_cons; exact (has_ty_papp_shift _ _ _ _ _ _ Hp) |].
  rewrite contractible_def in Hc.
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
  rewrite contr_extend_def, hcom_def; split; [now rewrite ty_dsubst1_shift in H |].
  apply has_ty_cof_weaken with (a := b) in H.
  pose proof (E_com_tube _ _ _ _ _ _ _ _ H (E_hyp _ _ (in_eq _ _))) as E.
  rewrite papp_shift_end in E.
  pose proof (E_trans _ _ _ _ _ _ E (E_papp1 _ _ _ _ _ _ Hp)) as E'.
  now rewrite ty_dsubst1_shift in E'.
Qed.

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
Proof.
  intros HG Ha Hg Hv Ev.
  destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (wf_ty_cof_le _ _ _ HT _ (cof_le_cut _ _ Ha)) as HT'.
  pose proof (has_ty_cof_cut _ _ _ _ _ Ha Hf) as Hf'; rewrite equiv_def in Hf'.
  assert (HF : has_ty phi Gamma (equiv_fun f) (TPi T (ty_ren S B)))
    by (rewrite equiv_fun_def; exact (T_fst _ _ _ _ _ Hf')).
  pose proof (hfiber_wf _ _ _ _ _ _ HT' HB HF Hv) as Hw; rewrite hfiber_def in Hw.
  split; [exact HT' |]; split; [exact (proj2 (wf_sigma_inv _ _ _ _ Hw)) |].
  split; [exact (T_conv _ _ _ _ _ Hg (TE_glue_face _ _ _ _ _ _ HG Ha)) |].
  apply T_plam.
  - exact (wf_ty_dshift _ _ _ HB).
  - exact (has_ty_dshift _ _ _ _ (T_unglue _ _ _ _ _ _ _ HG Hf Hg)).
  - rewrite tm_dsubst1_shift, ty_dsubst1_shift; exact (E_unglue_face _ _ _ _ _ _ _ Hg Ha).
  - rewrite tm_dsubst1_shift, ty_dsubst1_shift; exact Ev.
Qed.

(** Where [α] holds, [glue_to_fiber a f g] is in the fiber of [f] over
    [v] when [unglue a f g] is [v]. *)
Lemma has_ty_glue_to_fiber phi Gamma a T f B g v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  has_ty phi Gamma (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v).
Proof.
  intros HG Ha Hg Hv Ev.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG Ha Hg Hv Ev) as (HT & HP & HgT & Hp).
  rewrite glue_to_fiber_def, hfiber_def.
  apply T_pair; [exact HT | exact HP | exact HgT | now rewrite hfiber_path_ty].
Qed.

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
  rewrite glue_to_fiber_def, hfiber_def in E.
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
  intros Hf Hv; rewrite equiv_def in Hf; pose proof (T_snd _ _ _ _ _ Hf) as Hs.
  rewrite ty_subst1_pi_shift in Hs.
  pose proof (T_app _ _ _ _ _ _ Hs Hv) as H.
  rewrite equiv_contr_ty in H; rewrite equiv_fun_def; exact H.
Qed.

End FiberTyping.
