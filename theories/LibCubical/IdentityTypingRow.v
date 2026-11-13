(** The centre and the contraction of each homotopy fiber of the
    identity of any type, typed, over any cubical rung's judgments. A
    module type [IdentityTypingJudgments] holds C1a's dimension terms,
    the row's syntax, judgments and definitions, and the laws, rules and
    lemmas the proofs use, and a functor [Make] over it proves the
    lemmas. A rung's `RowIdentityTyping.v` gives the fields, and its
    `IdentityTyping.v` includes [Make] at that row.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443), and C4's and C5's [IdentityTyping.v]
    (CartesianUniverses, CartesianTarget), whose proofs these are, and
    C3's [IdentityFibers.v] (CartesianCircle), whose typing at [bool]
    these lemmas state at any type, folded from a section file of the
    shared library into this functor on 2026-11-13 (owner decision of
    that day, decisions.md); the module type and functor follow the
    reuse pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

#[local] Set Default Proof Using "All".

(** C1a's dimension terms, the row's syntax, judgments and definitions,
    and the laws, rules and lemmas the proofs of `IdentityTyping.v` use;
    [fib_ctx], [fibX] and [fiberTy] are fields whose definitions are
    laws, so that the lemmas of [Make] name a rung's own. *)
Module Type IdentityTypingJudgments.
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dshift_dim : dim -> dim.
  Parameter Inline cshift_ctx : list cof -> list cof.

  Parameter Inline ty tm : Type.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline tm_dshift : tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_subst1 : tm -> ty -> ty.
  Parameter Inline TPi TSigma : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline hfiber : ty -> ty -> tm -> tm -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline lam snd fst plam : tm -> tm.
  Parameter Inline app pair : tm -> tm -> tm.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline id_fun centre : tm.
  Parameter Inline contraction : ty -> tm.
  Parameter Inline sq_at : ty -> dim -> dim -> tm.
  Parameter Inline in_ctx : list ty -> nat -> ty -> Prop.
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline fib_ctx : list cof -> list ty -> ty -> Prop.
  Parameter Inline fibX : ty -> ty.
  Parameter Inline fiberTy : ty -> tm -> ty.

  (** ** The row's definitions, which it proves by [eq_refl] *)
  Parameter Inline fib_ctx_def : forall psi Delta A, fib_ctx psi Delta A =
    (wf_ty psi Delta A /\ has_ty psi Delta (var 1) A /\ has_ty psi Delta (fst (var 0)) A /\
     has_ty psi Delta (snd (var 0)) (TPath (ty_dshift A) (app id_fun (fst (var 0))) (var 1))).
  Parameter Inline fibX_def : forall A, fibX A = hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0).
  Parameter Inline fiberTy_def : forall A b,
    fiberTy A b = TSigma A (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b)).

  Parameter Inline dshift_dim_dvar0 : dshift_dim (dvar 0) = dvar 1.
  Parameter Inline dshift_dim_d0 : dshift_dim d0 = d0.
  Parameter Inline dshift_dim_d1 : dshift_dim d1 = d1.
  Parameter Inline centre_def : centre = pair (var 0) (plam (var 0)).
  Parameter Inline contraction_def : forall A, contraction A =
    lam (plam (pair (sq_at (ty_dshift (ty_ren S A)) (dvar 0) d0)
    (plam (sq_at (ty_dshift (ty_dshift (ty_ren S A))) (dvar 1) (dvar 0))))).
  Parameter Inline tm_ren_centre : tm_ren S centre = pair (var 1) (plam (var 1)).
  Parameter Inline tm_dsubst1_var0 : forall r, tm_dsubst1 r (var 0) = var 0.
  Parameter Inline tm_dshift_snd0 : tm_dshift (snd (var 0)) = snd (var 0).

  Parameter Inline ty_subst1_shift : forall u A, ty_subst1 u (ty_ren S A) = A.
  Parameter Inline ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A.
  Parameter Inline hfiber_centre : forall A,
    hfiber (ty_ren S A) (ty_ren S A) id_fun (var 0) = fiberTy (ty_ren S A) (var 0).
  Parameter Inline fiberTy_subst1 : forall u A b,
    ty_subst1 u (TPath (ty_dshift (ty_ren S A)) (app id_fun (var 0)) (tm_ren S b))
    = TPath (ty_dshift A) (app id_fun u) b.
  Parameter Inline fibX_dshift : forall A,
    ty_dshift (ty_ren S (fibX A)) = fiberTy (ty_dshift (ty_ren S (ty_ren S A))) (var 1).
  Parameter Inline fibX_ren : forall A, ty_ren S (fibX A) = fiberTy (ty_ren S (ty_ren S A)) (var 1).
  Parameter Inline pair_sq_dsubst1 : forall r A,
    tm_dsubst1 r (pair (sq_at (ty_dshift A) (dvar 0) d0)
    (plam (sq_at (ty_dshift (ty_dshift A)) (dvar 1) (dvar 0))))
    = pair (sq_at A r d0) (plam (sq_at (ty_dshift A) (dshift_dim r) (dvar 0))).

  Parameter Inline in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A).
  Parameter Inline in_there : forall Gamma A B n, in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).
  Parameter Inline C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline W_path : forall phi Gamma A a0 a1, wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1).
  Parameter Inline T_var : forall phi Gamma n A, wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A.
  Parameter Inline T_lam : forall phi Gamma A B t, wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi (A :: Gamma) t B -> has_ty phi Gamma (lam t) (TPi A B).
  Parameter Inline T_pair : forall phi Gamma A B u v, wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    has_ty phi Gamma (pair u v) (TSigma A B).
  Parameter Inline T_fst : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A.
  Parameter Inline T_snd : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) ->
    has_ty phi Gamma (snd t) (ty_subst1 (fst t) B).
  Parameter Inline T_plam : forall phi Gamma A t a0 a1, wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1).
  Parameter Inline TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A.
  Parameter Inline TE_path : forall phi Gamma A A' a0 a0' a1 a1', ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
  Parameter Inline E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A ->
    tm_eq phi Gamma t v A.
  Parameter Inline E_conv : forall phi Gamma t u A B, tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
  Parameter Inline E_app : forall phi Gamma A B t t' u u', tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B).
  Parameter Inline E_pair : forall phi Gamma A B u u' v v', wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    tm_eq phi Gamma u u' A -> tm_eq phi Gamma v v' (ty_subst1 u B) ->
    tm_eq phi Gamma (pair u v) (pair u' v') (TSigma A B).
  Parameter Inline E_plam : forall phi Gamma A t t' a0 a1, has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    tm_eq phi Gamma (plam t) (plam t') (TPath A a0 a1).
  Parameter Inline E_pair_eta : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) ->
    tm_eq phi Gamma t (pair (fst t) (snd t)) (TSigma A B).
  Parameter Inline E_path_eta : forall phi Gamma A a0 a1 t, has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1).

  Parameter Inline wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma.
  Parameter Inline wf_ty_weaken : forall phi Gamma A B, wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) ->
    wf_ty phi (B :: Gamma) (ty_ren S A).
  Parameter Inline has_ty_weaken : forall phi Gamma t A B, has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
    has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
  Parameter Inline wf_ty_dshift : forall phi Gamma A, wf_ty phi Gamma A ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A).
  Parameter Inline has_ty_dshift_var : forall phi Gamma n A, has_ty phi Gamma (var n) A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) (var n) (ty_dshift A).
  Parameter Inline wf_sigma_inv : forall phi Gamma A B, wf_ty phi Gamma (TSigma A B) ->
    wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
  Parameter Inline hfiber_wf : forall phi Gamma T B f b, wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
    wf_ty phi Gamma (hfiber T B f b).
  Parameter Inline has_ty_at : forall phi Gamma t A B, has_ty phi Gamma t A -> A = B -> has_ty phi Gamma t B.
  Parameter Inline tm_eq_at : forall phi Gamma t u A B, tm_eq phi Gamma t u A -> A = B -> tm_eq phi Gamma t u B.
  Parameter Inline id_fun_typed : forall phi Gamma A, wf_ty phi Gamma A ->
    has_ty phi Gamma id_fun (TPi A (ty_ren S A)).
  Parameter Inline id_fun_beta : forall phi Gamma A t, wf_ty phi Gamma A -> has_ty phi Gamma t A ->
    tm_eq phi Gamma (app id_fun t) t A.
  Parameter Inline fib_ctx_dshift : forall psi Delta A,
    fib_ctx psi Delta A -> fib_ctx (cshift_ctx psi) (dshift_ctx Delta) (ty_dshift A).
  Parameter Inline sq_at_typed : forall psi Delta A i k, fib_ctx psi Delta A -> has_ty psi Delta (sq_at A i k) A.
  Parameter Inline sq_at_i0 : forall psi Delta A k, fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d0 k) (var 1) A.
  Parameter Inline sq_at_i1 : forall psi Delta A k, fib_ctx psi Delta A ->
    tm_eq psi Delta (sq_at A d1 k) (papp (snd (var 0)) k) A.
  Parameter Inline sq_at_fst : forall psi Delta A, fib_ctx psi Delta A ->
    tm_eq psi Delta (sq_at A d1 d0) (fst (var 0)) A.
  Parameter Inline plam_sq_typed : forall psi Delta A i, fib_ctx psi Delta A ->
    has_ty psi Delta (plam (sq_at (ty_dshift A) (dshift_dim i) (dvar 0)))
    (TPath (ty_dshift A) (app id_fun (sq_at A i d0)) (var 1)).
End IdentityTypingJudgments.

Module Make (Import R : IdentityTypingJudgments).

Local Notation sq_pair A :=
  (pair (sq_at (ty_dshift (ty_ren S (ty_ren S A))) (dvar 0) d0)
     (plam (sq_at (ty_dshift (ty_dshift (ty_ren S (ty_ren S A)))) (dvar 1) (dvar 0)))).

Lemma fibX_wf phi Gamma A : wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) (fibX A).
Proof.
  intros HA; rewrite fibX_def.
  assert (HG1 : wf_ctx phi (A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  apply hfiber_wf; [now apply wf_ty_weaken | now apply wf_ty_weaken
    | now apply id_fun_typed, wf_ty_weaken | apply T_var; [exact HG1 | apply in_here]].
Qed.

Lemma fib_ctx_fib phi Gamma A :
  wf_ty phi Gamma A -> fib_ctx phi (fibX A :: A :: Gamma) (ty_ren S (ty_ren S A)).
Proof.
  intros HA.
  assert (HG1 : wf_ctx phi (A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  assert (HA1 : wf_ty phi (A :: Gamma) (ty_ren S A)) by now apply wf_ty_weaken.
  assert (HX : wf_ty phi (A :: Gamma) (fibX A)) by now apply fibX_wf.
  assert (HG2 : wf_ctx phi (fibX A :: A :: Gamma)) by now apply C_cons.
  assert (Hy : has_ty phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)))
    by (apply T_var; [exact HG2 | apply in_here]).
  rewrite fibX_ren, fiberTy_def in Hy.
  rewrite fib_ctx_def; repeat split.
  - now apply wf_ty_weaken.
  - apply T_var; [exact HG2 | apply in_there, in_here].
  - exact (T_fst _ _ _ _ _ Hy).
  - eapply has_ty_at; [exact (T_snd _ _ _ _ _ Hy) | apply fiberTy_subst1].
Qed.

Lemma centre_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) centre (fibX A).
Proof.
  intros HA.
  assert (HG1 : wf_ctx phi (A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA]).
  assert (H0 : has_ty phi (A :: Gamma) (var 0) (ty_ren S A))
    by (apply T_var; [exact HG1 | apply in_here]).
  pose proof (fibX_wf _ _ _ HA) as HX; rewrite fibX_def, hfiber_centre, fiberTy_def in HX |- *.
  destruct (wf_sigma_inv _ _ _ _ HX) as [HA1 HP].
  rewrite centre_def; apply T_pair; [exact HA1 | exact HP | exact H0 |].
  rewrite fiberTy_subst1; apply T_plam.
  - exact (wf_ty_dshift _ _ _ HA1).
  - exact (has_ty_dshift_var _ _ _ _ H0).
  - rewrite tm_dsubst1_var0, ty_dsubst1_shift; apply E_sym, id_fun_beta; assumption.
  - rewrite tm_dsubst1_var0, ty_dsubst1_shift; now apply E_refl.
Qed.

(** The pair [(q i, Λk.q' i k)], an element of the fiber over [b]. *)
Lemma pair_sq_typed psi Delta A i :
  fib_ctx psi Delta A -> wf_ty psi Delta (fiberTy A (var 1)) ->
  has_ty psi Delta
    (pair (sq_at A i d0) (plam (sq_at (ty_dshift A) (dshift_dim i) (dvar 0))))
    (fiberTy A (var 1)).
Proof.
  intros HF HW; rewrite fiberTy_def in HW |- *.
  pose proof HF as HF0; rewrite fib_ctx_def in HF0; destruct HF0 as (HA & _ & _ & _).
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP].
  apply T_pair; [exact HA | exact HP | now apply sq_at_typed |].
  rewrite fiberTy_subst1; now apply plam_sq_typed.
Qed.

(** The contraction's path, with its body and its two ends. *)
Lemma contraction_path_wf phi Gamma A :
  wf_ty phi Gamma A ->
  wf_ty phi (fibX A :: A :: Gamma)
    (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0)).
Proof.
  intros HA.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HG2 : wf_ctx phi (fibX A :: A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]).
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A)))
    by now apply wf_ty_weaken.
  assert (Hv : has_ty phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)))
    by (apply T_var; [exact HG2 | apply in_here]).
  apply W_path; rewrite ?ty_dsubst1_shift; [exact (wf_ty_dshift _ _ _ HX2) | | exact Hv].
  rewrite <- tm_ren_centre.
  exact (has_ty_weaken _ _ _ _ _ (centre_typed _ _ _ HA) HG2).
Qed.

Lemma contraction_body_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty (cshift_ctx phi) (dshift_ctx (fibX A :: A :: Gamma)) (sq_pair A) (ty_dshift (ty_ren S (fibX A))).
Proof.
  intros HA.
  pose proof (fib_ctx_dshift _ _ _ (fib_ctx_fib _ _ _ HA)) as HF'.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A))).
  { apply wf_ty_weaken; [exact HX | apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]]. }
  rewrite fibX_dshift, <- dshift_dim_dvar0; apply pair_sq_typed; [exact HF' |].
  rewrite <- fibX_dshift; exact (wf_ty_dshift _ _ _ HX2).
Qed.

(** At [i = 0], the centre. *)
Lemma contraction_end0 phi Gamma A :
  wf_ty phi Gamma A ->
  tm_eq phi (fibX A :: A :: Gamma) (tm_dsubst1 d0 (sq_pair A)) (pair (var 1) (plam (var 1)))
    (ty_dsubst1 d0 (ty_dshift (ty_ren S (fibX A)))).
Proof.
  intros HA.
  pose proof (fib_ctx_fib _ _ _ HA) as HF; pose proof (fib_ctx_dshift _ _ _ HF) as HF'.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A))).
  { apply wf_ty_weaken; [exact HX | apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]]. }
  pose proof HX2 as HW; rewrite fibX_ren, fiberTy_def in HW.
  destruct (wf_sigma_inv _ _ _ _ HW) as [HA2 HP].
  rewrite pair_sq_dsubst1, ty_dsubst1_shift, fibX_ren, fiberTy_def.
  apply E_pair; [exact HA2 | exact HP | now apply sq_at_i0 |].
  rewrite fiberTy_subst1; apply E_plam; [exact (plam_sq_typed _ _ _ d0 HF) |].
  rewrite dshift_dim_d0; now apply sq_at_i0.
Qed.

(** At [i = 1], the element [y], by η for pairs and for paths. *)
Lemma contraction_end1 phi Gamma A :
  wf_ty phi Gamma A ->
  tm_eq phi (fibX A :: A :: Gamma) (tm_dsubst1 d1 (sq_pair A)) (var 0)
    (ty_dsubst1 d1 (ty_dshift (ty_ren S (fibX A)))).
Proof.
  intros HA.
  pose proof (fib_ctx_fib _ _ _ HA) as HF; pose proof (fib_ctx_dshift _ _ _ HF) as HF'.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HG2 : wf_ctx phi (fibX A :: A :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]).
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A)))
    by now apply wf_ty_weaken.
  assert (Hv : has_ty phi (fibX A :: A :: Gamma) (var 0) (ty_ren S (fibX A)))
    by (apply T_var; [exact HG2 | apply in_here]).
  pose proof HX2 as HW; rewrite fibX_ren, fiberTy_def in HW.
  destruct (wf_sigma_inv _ _ _ _ HW) as [HA2 HP].
  rewrite pair_sq_dsubst1, ty_dsubst1_shift; rewrite fibX_ren, fiberTy_def in Hv |- *.
  eapply E_trans; [| apply E_sym, E_pair_eta, Hv].
  apply E_pair; [exact HA2 | exact HP | now apply sq_at_fst |].
  rewrite fiberTy_subst1; pose proof HF as HF0; rewrite fib_ctx_def in HF0; destruct HF0 as (_ & Hb & _ & Hy).
  pose proof HF' as HF1; rewrite fib_ctx_def in HF1; destruct HF1 as (HA2d & _ & _ & _).
  eapply E_trans;
    [apply E_plam; [exact (plam_sq_typed _ _ _ d1 HF) | rewrite dshift_dim_d1; now apply sq_at_i1] |].
  apply E_sym; eapply E_conv;
    [pose proof (E_path_eta _ _ _ _ _ _ Hy) as Heta; rewrite tm_dshift_snd0 in Heta; exact Heta |].
  apply TE_path; [now apply TE_refl | rewrite ty_dsubst1_shift
    | rewrite ty_dsubst1_shift; now apply E_refl].
  eapply tm_eq_at; [apply (E_app _ _ (ty_ren S (ty_ren S A))
    (ty_ren S (ty_ren S (ty_ren S A))));
    [apply E_refl, id_fun_typed, HA2 | apply E_sym, sq_at_fst, HF]
    | apply ty_subst1_shift].
Qed.

Lemma contraction_typed phi Gamma A :
  wf_ty phi Gamma A ->
  has_ty phi (A :: Gamma) (contraction (ty_ren S A))
    (TPi (fibX A)
       (TPath (ty_dshift (ty_ren S (fibX A))) (pair (var 1) (plam (var 1))) (var 0))).
Proof.
  intros HA.
  pose proof (fibX_wf _ _ _ HA) as HX.
  assert (HX2 : wf_ty phi (fibX A :: A :: Gamma) (ty_ren S (fibX A))).
  { apply wf_ty_weaken; [exact HX | apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HX) | exact HX]]. }
  rewrite contraction_def; apply T_lam; [exact HX | exact (contraction_path_wf _ _ _ HA) | apply T_plam].
  - exact (wf_ty_dshift _ _ _ HX2).
  - exact (contraction_body_typed _ _ _ HA).
  - exact (contraction_end0 _ _ _ HA).
  - exact (contraction_end1 _ _ _ HA).
Qed.

End Make.
