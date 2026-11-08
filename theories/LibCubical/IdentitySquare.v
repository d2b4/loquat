(** The square of the contraction of the fibers of the identity of any
    type, typed, generic over the terms and the judgments: the identity
    function, and the square [q'] with its sides, in any context in
    which the fiber's point and element have the types the premise
    states. As in [FiberTyping.v], each lemma takes C1a's cofibrations,
    the row's syntax, judgments and definitions, and the rules and laws
    its proof uses as arguments, every one of them in the order of the
    section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them. The row's definitions of [hcom],
    [id_fun] and [sq_at] are hypotheses that it proves by [eq_refl], and
    the laws of its syntax are hypotheses that it proves there.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443), and C4's and C5's [IdentitySquare.v]
    (CartesianUniverses, CartesianTarget), whose proofs these are, and
    C3's [IdentityFibers.v] (CartesianCircle), whose typing at [bool]
    these lemmas state at any type.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

#[local] Set Default Proof Using "All".

Section IdentitySquare.

Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dshift_dim : dim -> dim)
  (ceq : dim -> dim -> cof) (cor : cof -> cof -> cof) (cbot : cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof)
  (entails : list cof -> cof -> Prop).

Variables (ty tm : Type)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (ty_dshift : ty -> ty)
  (dshift_ctx : list ty -> list ty)
  (ty_ren : (nat -> nat) -> ty -> ty)
  (ty_subst1 : tm -> ty -> ty) (tm_subst1 : tm -> tm -> tm)
  (TPi : ty -> ty -> ty) (TPath : ty -> tm -> tm -> ty)
  (var : nat -> tm) (lam snd fst plam : tm -> tm) (app : tm -> tm -> tm)
  (papp : tm -> dim -> tm) (abort : tm) (tsplit : cof -> tm -> cof -> tm -> tm)
  (com hcom : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (id_fun : tm) (sq_at : ty -> dim -> dim -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop).

Local Notation fib_ctx psi Delta A :=
  (wf_ty psi Delta A /\ has_ty psi Delta (var 1) A /\ has_ty psi Delta (fst (var 0)) A /\
   has_ty psi Delta (snd (var 0)) (TPath (ty_dshift A) (app id_fun (fst (var 0))) (var 1))).

Hypotheses
  (cshift_or_eq : forall i,
    cshift (cor (ceq i d0) (ceq i d1)) = cor (ceq (dshift_dim i) d0) (ceq (dshift_dim i) d1))
  (hcom_def : forall A r r' a t b, hcom A r r' a t b = com (ty_dshift A) r r' a t b)
  (id_fun_def : id_fun = lam (var 0))
  (tm_subst1_var0 : forall u, tm_subst1 u (var 0) = u)
  (sq_at_def : forall A i k, sq_at A i k =
    hcom A d1 k (cor (ceq i d0) (ceq i d1))
      (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1)
         (papp (snd (var 0)) (dvar 0)))
      (var 1)).

Hypotheses
  (ty_subst1_shift : forall u A, ty_subst1 u (ty_ren S A) = A)
  (ty_dsubst1_shift : forall r A, ty_dsubst1 r (ty_dshift A) = A)
  (tm_dsubst1_tube : forall i k,
    tm_dsubst1 k (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1)
      (papp (snd (var 0)) (dvar 0))) =
    tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) k))
  (tm_dsubst1_sq_at_shift : forall r A i,
    tm_dsubst1 r (sq_at (ty_dshift A) (dshift_dim i) (dvar 0)) = sq_at A i r).

Hypotheses
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (E_or_l : forall phi a b, entails phi a -> entails phi (cor a b))
  (E_or_r : forall phi a b, entails phi b -> entails phi (cor a b))
  (E_ent_refl : forall phi r, entails phi (ceq r r))
  (entails_bot01 : forall psi r,
    entails psi (ceq r d0) -> entails psi (ceq r d1) -> entails psi cbot).

Hypotheses
  (in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A))
  (C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma))
  (T_var : forall phi Gamma n A, wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A)
  (T_lam : forall phi Gamma A B t, wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi (A :: Gamma) t B -> has_ty phi Gamma (lam t) (TPi A B))
  (T_plam : forall phi Gamma A t a0 a1, wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1))
  (T_papp : forall phi Gamma A a0 a1 t r, has_ty phi Gamma t (TPath A a0 a1) ->
    has_ty phi Gamma (papp t r) (ty_dsubst1 r A))
  (T_com : forall phi Gamma A r r' a t b, wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (T_split : forall phi Gamma A a t b u, entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A -> has_ty phi Gamma (tsplit a t b u) A)
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A ->
    tm_eq phi Gamma t v A)
  (E_split : forall phi Gamma A a a' t t' b b' u u',
    has_ty phi Gamma (tsplit a t b u) A -> entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b -> tm_eq (a :: phi) Gamma t t' A ->
    tm_eq (b :: phi) Gamma u u' A ->
    tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A)
  (E_split_eta : forall phi Gamma A a t b, has_ty phi Gamma t A -> entails phi (cor a b) ->
    tm_eq phi Gamma t (tsplit a t b t) A)
  (E_split_l : forall phi Gamma A a t b u, has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    tm_eq phi Gamma (tsplit a t b u) t A)
  (E_split_r : forall phi Gamma A a t b u, has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    tm_eq phi Gamma (tsplit a t b u) u A)
  (E_app_beta : forall phi Gamma A B t u, wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
    has_ty phi Gamma u A -> tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B))
  (E_papp0 : forall phi Gamma A a0 a1 t, has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A))
  (E_papp1 : forall phi Gamma A a0 a1 t, has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A))
  (E_com_refl : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A))
  (E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A))
  (E_absurd : forall phi Gamma t A, entails phi cbot -> has_ty phi Gamma t A ->
    tm_eq phi Gamma t abort A).

Hypotheses
  (wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma)
  (wf_ty_weaken : forall phi Gamma A B, wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) ->
    wf_ty phi (B :: Gamma) (ty_ren S A))
  (wf_ty_cof_cons : forall phi a Gamma A, wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A)
  (has_ty_cof_weaken : forall phi a Gamma t A, has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A)
  (wf_ty_dshift : forall phi Gamma A, wf_ty phi Gamma A ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A))
  (has_ty_at : forall phi Gamma t A B, has_ty phi Gamma t A -> A = B -> has_ty phi Gamma t B)
  (tm_eq_at : forall phi Gamma t u A B, tm_eq phi Gamma t u A -> A = B -> tm_eq phi Gamma t u B)
  (fib_ctx_dshift : forall psi Delta A,
    fib_ctx psi Delta A -> fib_ctx (cshift_ctx psi) (dshift_ctx Delta) (ty_dshift A)).

Lemma sq_at_com A i k :
  sq_at A i k =
  com (ty_dshift A) d1 k (cor (ceq i d0) (ceq i d1))
    (tsplit (ceq (dshift_dim i) d0) (var 1) (ceq (dshift_dim i) d1) (papp (snd (var 0)) (dvar 0)))
    (var 1).
Proof. now rewrite sq_at_def, hcom_def. Qed.

(** Under [0 = 1] any two terms of a type are equal. *)
Lemma tm_eq_absurd phi Gamma t u A :
  entails phi cbot -> has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hbot Ht Hu. apply E_trans with abort.
  - now apply E_absurd.
  - now apply E_sym, E_absurd.
Qed.

(** * The identity function *)

Lemma id_fun_typed phi Gamma A :
  wf_ty phi Gamma A -> has_ty phi Gamma id_fun (TPi A (ty_ren S A)).
Proof.
  intros HA; rewrite id_fun_def; apply T_lam;
    [exact HA | exact (wf_ty_weaken _ _ _ _ HA (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA)) |].
  apply T_var; [apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA] | apply in_here].
Qed.

Lemma id_fun_beta phi Gamma A t :
  wf_ty phi Gamma A -> has_ty phi Gamma t A -> tm_eq phi Gamma (app id_fun t) t A.
Proof.
  intros HA Ht; rewrite id_fun_def.
  eapply tm_eq_at; [pose proof (E_app_beta _ _ A (ty_ren S A) (var 0) t HA) as H; rewrite tm_subst1_var0 in H; apply H |].
  - apply T_var; [| apply in_here].
    apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA].
  - exact Ht.
  - apply ty_subst1_shift.
Qed.

(** * The square [q'] *)

Lemma fib_ctx_cof psi a Delta A : fib_ctx psi Delta A -> fib_ctx (a :: psi) Delta A.
Proof.
  intros (HA & Hb & Hf & Hy); repeat split;
    auto using wf_ty_cof_cons, has_ty_cof_weaken.
Qed.

(** A partial element agrees with its left side when its right side
    does. *)
Lemma split_same psi Gamma a b x y A :
  entails psi (cor a b) -> has_ty psi Gamma x A -> has_ty (a :: psi) Gamma x A ->
  has_ty psi Gamma (tsplit a x b y) A -> tm_eq (b :: psi) Gamma y x A ->
  tm_eq psi Gamma (tsplit a x b y) x A.
Proof.
  intros Hab Hx Hax Hs Hy. apply E_trans with (tsplit a x b x).
  - apply E_split; try (apply E_hyp; now left);
      [exact Hs | now apply E_refl | exact Hy].
  - now apply E_sym, E_split_eta.
Qed.

Lemma papp_y_typed psi Delta A r :
  fib_ctx psi Delta A -> has_ty psi Delta (papp (snd (var 0)) r) A.
Proof.
  intros (_ & _ & _ & Hy); eapply has_ty_at; [exact (T_papp _ _ _ _ _ _ r Hy) |].
  apply ty_dsubst1_shift.
Qed.

(** The tube of [q'], at the line [r] of its composition. *)
Lemma tube_typed psi Delta A i r :
  fib_ctx psi Delta A -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  has_ty psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) r)) A.
Proof.
  intros HF Hi; pose proof HF as (HA & Hb & _ & _).
  apply T_split; [exact Hi | exact HA | apply fib_ctx_cof, HF
    | apply papp_y_typed, fib_ctx_cof, HF | apply tm_eq_absurd].
  - eapply entails_bot01; apply E_hyp; [right; now left | now left].
  - now apply fib_ctx_cof, fib_ctx_cof.
  - now apply papp_y_typed, fib_ctx_cof, fib_ctx_cof.
Qed.

Lemma tube_end psi Delta A i :
  fib_ctx psi Delta A -> entails psi (cor (ceq i d0) (ceq i d1)) ->
  tm_eq psi Delta (tsplit (ceq i d0) (var 1) (ceq i d1) (papp (snd (var 0)) d1))
    (var 1) A.
Proof.
  intros HF Hi; pose proof HF as (_ & Hb & _ & _).
  apply split_same; [exact Hi | exact Hb | apply fib_ctx_cof, HF
    | now apply tube_typed |].
  pose proof (fib_ctx_cof _ (ceq i d1) _ _ HF) as (_ & _ & _ & Hy).
  eapply tm_eq_at; [exact (E_papp1 _ _ _ _ _ _ Hy) | apply ty_dsubst1_shift].
Qed.

Lemma sq_at_typed psi Delta A i k :
  fib_ctx psi Delta A -> has_ty psi Delta (sq_at A i k) A.
Proof.
  intros HF; pose proof (fib_ctx_dshift _ _ _ HF) as HF'.
  pose proof HF as (_ & Hb & _ & _); pose proof HF' as (HA' & _ & _ & _).
  rewrite sq_at_com; eapply has_ty_at; [apply T_com | apply ty_dsubst1_shift].
  - exact HA'.
  - rewrite cshift_or_eq; apply tube_typed;
      [apply fib_ctx_cof, HF' | apply E_hyp; now left].
  - eapply has_ty_at; [exact Hb | symmetry; apply ty_dsubst1_shift].
  - eapply tm_eq_at; [| symmetry; apply ty_dsubst1_shift].
    rewrite tm_dsubst1_tube; apply tube_end;
      [apply fib_ctx_cof, HF | apply E_hyp; now left].
Qed.

(** Its sides: [q' i 1 ≡ b], [q' 0 k ≡ b] and [q' 1 k ≡ p k]. *)
Lemma sq_at_k1 psi Delta A i :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A i d1) (var 1) A.
Proof.
  intros HF; eapply tm_eq_at; [| apply ty_dsubst1_shift].
  rewrite sq_at_com; apply E_com_refl; [| apply E_ent_refl].
  rewrite <- sq_at_com.
  eapply has_ty_at; [now apply sq_at_typed | symmetry; apply ty_dsubst1_shift].
Qed.

Lemma sq_at_i0 psi Delta A k :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d0 k) (var 1) A.
Proof.
  intros HF; eapply tm_eq_at; [| apply ty_dsubst1_shift].
  rewrite sq_at_com.
  eapply E_trans; [apply E_com_tube; [| apply E_or_l, E_ent_refl] |].
  - rewrite <- sq_at_com.
    eapply has_ty_at; [now apply sq_at_typed | symmetry; apply ty_dsubst1_shift].
  - eapply tm_eq_at; [| symmetry; apply ty_dsubst1_shift].
    rewrite tm_dsubst1_tube.
    apply E_split_l; [apply tube_typed, E_or_l | ]; [exact HF | |];
      apply E_ent_refl.
Qed.

Lemma sq_at_i1 psi Delta A k :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d1 k) (papp (snd (var 0)) k) A.
Proof.
  intros HF; eapply tm_eq_at; [| apply ty_dsubst1_shift].
  rewrite sq_at_com.
  eapply E_trans; [apply E_com_tube; [| apply E_or_r, E_ent_refl] |].
  - rewrite <- sq_at_com.
    eapply has_ty_at; [now apply sq_at_typed | symmetry; apply ty_dsubst1_shift].
  - eapply tm_eq_at; [| symmetry; apply ty_dsubst1_shift].
    rewrite tm_dsubst1_tube.
    apply E_split_r; [apply tube_typed, E_or_r | ]; [exact HF | |];
      apply E_ent_refl.
Qed.

(** [Λk.q' i k], a path from [q i] to [b]. *)
Lemma plam_sq_typed psi Delta A i :
  fib_ctx psi Delta A ->
  has_ty psi Delta (plam (sq_at (ty_dshift A) (dshift_dim i) (dvar 0)))
    (TPath (ty_dshift A) (app id_fun (sq_at A i d0)) (var 1)).
Proof.
  intros HF; pose proof HF as (HA & _ & _ & _); apply T_plam.
  - exact (wf_ty_dshift _ _ _ HA).
  - now apply sq_at_typed, fib_ctx_dshift.
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift.
    apply E_sym, id_fun_beta; [exact HA | now apply sq_at_typed].
  - rewrite tm_dsubst1_sq_at_shift, ty_dsubst1_shift; now apply sq_at_k1.
Qed.

(** [q 1 ≡ fst y]. *)
Lemma sq_at_fst psi Delta A :
  fib_ctx psi Delta A -> tm_eq psi Delta (sq_at A d1 d0) (fst (var 0)) A.
Proof.
  intros HF; pose proof HF as (HA & _ & Hf & Hy).
  eapply E_trans; [now apply sq_at_i1 |].
  eapply E_trans;
    [eapply tm_eq_at; [exact (E_papp0 _ _ _ _ _ _ Hy) | apply ty_dsubst1_shift] |].
  now apply id_fun_beta.
Qed.

End IdentitySquare.
