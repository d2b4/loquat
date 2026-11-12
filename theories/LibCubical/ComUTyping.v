(** The typing of the right side of the composition in a row's
    universes, generic over the terms and the judgments: when
    [com (TU l) r r' α t b] has the premises of a [com], [com_u] has
    type [TU l]. Its system of codes is [t⟨r'/z⟩] under [α] and [b]
    under [r = r'], which agree where both hold; its system of
    equivalences is the coercion of the line [El t] from [r'] to [r]
    with the paper's [e] under [α], and the identity equivalence under
    [r = r'], which agree where both hold: there the coercion is the
    identity, and [e] the identity's proof [e']. As in
    [FiberTyping.v], each lemma takes the row's syntax, judgments and
    definitions, and the rules and lemmas its proof uses as arguments,
    every one of them in the order of the section below.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.12 (p. 450), where [e] is [e'] transported
    along the line of [isEquiv(λx.coe^{z:r'→z'}_T(x))], "which agrees
    with [e'] under [r = r'] as required", and C4's and C5's
    [ComUTyping.v] (CartesianUniverses, CartesianTarget), whose proofs
    these are.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

#[local] Set Default Proof Using "All".

Section ComUTyping.

(** C1a's dimension terms, cofibrations and entailment. *)
Variables (dim cof : Type) (dvar : nat -> dim) (dshift : nat -> dim)
  (dup : (nat -> dim) -> nat -> dim) (dshift_dim : dim -> dim)
  (cshift : cof -> cof) (cshift_ctx : list cof -> list cof)
  (csubst1 : dim -> cof -> cof)
  (ceq : dim -> dim -> cof) (cor : cof -> cof -> cof)
  (entails : list cof -> cof -> Prop).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm)
  (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst1 : tm -> ty -> ty)
  (TPi TSigma : ty -> ty -> ty) (TU : nat -> ty) (TEl : tm -> ty)
  (equiv : ty -> ty -> ty) (is_equiv : ty -> ty -> tm -> ty)
  (var : nat -> tm) (lam : tm -> tm) (pair : tm -> tm -> tm)
  (coe : ty -> dim -> dim -> tm -> tm)
  (coe_fun coe_is_equiv : tm -> dim -> dim -> tm)
  (id_fun : tm) (id_is_equiv id_equiv : ty -> tm)
  (tsplit : cof -> tm -> cof -> tm -> tm) (cglue : cof -> tm -> tm -> tm -> tm)
  (com_u : dim -> dim -> cof -> tm -> tm -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi)
  (dshift_ctx_cons : forall A Gamma, dshift_ctx (A :: Gamma) = ty_dshift A :: dshift_ctx Gamma)
  (ty_dsubst1_U : forall r l, ty_dsubst1 r (TU l) = TU l)
  (ty_dsubst1_El : forall r t, ty_dsubst1 r (TEl t) = TEl (tm_dsubst1 r t))
  (ty_dshift_El : forall t, ty_dshift (TEl t) = TEl (tm_dshift t))
  (ty_ren_El : forall xi t, ty_ren xi (TEl t) = TEl (tm_ren xi t))
  (equiv_def : forall T B, equiv T B =
    TSigma (TPi T (ty_ren S B)) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)))
  (id_fun_def : id_fun = lam (var 0))
  (id_equiv_def : forall A, id_equiv A = pair id_fun (id_is_equiv A))
  (coe_fun_def : forall t r r', coe_fun t r r' = lam (coe (TEl (tm_ren S t)) r r' (var 0)))
  (coe_is_equiv_def : forall t r r', coe_is_equiv t r r' =
    coe (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
           (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)))
      r' r (id_is_equiv (TEl (tm_dsubst1 r' t))))
  (com_u_def : forall r r' a t b, com_u r r' a t b =
    cglue (cor a (ceq r r')) (tsplit a (tm_dsubst1 r' t) (ceq r r') b)
      (tsplit a (pair (coe_fun t r' r) (coe_is_equiv t r r')) (ceq r r') (id_equiv (TEl b))) b)
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A))).

(** The row's laws. *)
Hypotheses
  (tm_ren_dsubst1 : forall xi r t, tm_ren xi (tm_dsubst1 r t) = tm_dsubst1 r (tm_ren xi t))
  (tm_dsubst1_fill_tube : forall t, tm_dsubst1 (dvar 0) (tm_dsubst (dup dshift) t) = t)
  (tm_dsubst1_dshift_line : forall r t,
    tm_dsubst1 (dshift_dim r) (tm_dsubst (dup dshift) t) = tm_dshift (tm_dsubst1 r t))
  (csubst1_shift : forall r a, csubst1 r (cshift a) = a)
  (is_equiv_subst1 : forall T B f,
    ty_subst1 f (is_equiv (ty_ren S T) (ty_ren S B) (var 0)) = is_equiv T B f)
  (ty_dsubst1_is_equiv_line : forall t r' s,
    ty_dsubst1 s (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
      (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)))
    = is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 s t)) (coe_fun t r' s)).

(** C1a's rules of entailment. *)
Hypotheses
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (entails_refl : forall phi r, entails phi (ceq r r))
  (entails_sym : forall phi r s, entails phi (ceq r s) -> entails phi (ceq s r)).

(** The row's rules. *)
Hypotheses
  (in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A))
  (C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma))
  (W_U : forall phi Gamma l, wf_ctx phi Gamma -> wf_ty phi Gamma (TU l))
  (W_El : forall phi Gamma l a, has_ty phi Gamma a (TU l) -> wf_ty phi Gamma (TEl a))
  (W_pi : forall phi Gamma A B, wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    wf_ty phi Gamma (TPi A B))
  (T_var : forall phi Gamma n A, wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A)
  (T_lam : forall phi Gamma A B t, wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi (A :: Gamma) t B -> has_ty phi Gamma (lam t) (TPi A B))
  (T_conv : forall phi Gamma t A B, has_ty phi Gamma t A -> ty_eq phi Gamma A B ->
    has_ty phi Gamma t B)
  (T_split : forall phi Gamma A a t b u, entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A -> has_ty phi Gamma (tsplit a t b u) A)
  (T_cglue : forall phi Gamma l c t f b, has_ty phi Gamma b (TU l) ->
    has_ty (c :: phi) Gamma t (TU l) -> has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
    has_ty phi Gamma (cglue c t f b) (TU l))
  (TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A)
  (TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A)
  (TE_trans : forall phi Gamma A B C, ty_eq phi Gamma A B -> ty_eq phi Gamma B C ->
    ty_eq phi Gamma A C)
  (TE_pi : forall phi Gamma A A' B B',
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi A B) (TPi A' B'))
  (TE_El : forall phi Gamma l a a', tm_eq phi Gamma a a' (TU l) ->
    ty_eq phi Gamma (TEl a) (TEl a'))
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A ->
    tm_eq phi Gamma t v A)
  (E_conv : forall phi Gamma t u A B, tm_eq phi Gamma t u A -> ty_eq phi Gamma A B ->
    tm_eq phi Gamma t u B)
  (E_lam : forall phi Gamma A B t t', wf_ty phi Gamma A -> tm_eq phi (A :: Gamma) t t' B ->
    tm_eq phi Gamma (lam t) (lam t') (TPi A B))
  (E_pair : forall phi Gamma A B u u' v v', wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    tm_eq phi Gamma u u' A -> tm_eq phi Gamma v v' (ty_subst1 u B) ->
    tm_eq phi Gamma (pair u v) (pair u' v') (TSigma A B))
  (E_split_l : forall phi Gamma A a t b u, has_ty phi Gamma (tsplit a t b u) A ->
    entails phi a -> tm_eq phi Gamma (tsplit a t b u) t A)
  (E_split_r : forall phi Gamma A a t b u, has_ty phi Gamma (tsplit a t b u) A ->
    entails phi b -> tm_eq phi Gamma (tsplit a t b u) u A).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_ty_wf_ctx : forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma)
  (has_ty_wf_ctx : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma)
  (wf_ctx_dshift : forall phi Gamma, wf_ctx phi Gamma ->
    wf_ctx (cshift_ctx phi) (dshift_ctx Gamma))
  (wf_ctx_cof_weaken : forall phi a Gamma, wf_ctx phi Gamma -> wf_ctx (a :: phi) Gamma)
  (has_ty_cof_weaken : forall phi a Gamma t A, has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A)
  (has_ty_incl : forall phi psi Gamma t A, has_ty phi Gamma t A -> incl phi psi ->
    has_ty psi Gamma t A)
  (tm_eq_incl : forall phi psi Gamma t u A, tm_eq phi Gamma t u A -> incl phi psi ->
    tm_eq psi Gamma t u A)
  (wf_ty_weaken : forall phi Gamma A B, wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) ->
    wf_ty phi (B :: Gamma) (ty_ren S A))
  (ty_eq_weaken : forall phi Gamma A B C, wf_ctx phi (C :: Gamma) -> ty_eq phi Gamma A B ->
    ty_eq phi (C :: Gamma) (ty_ren S A) (ty_ren S B))
  (wf_ty_dshift : forall phi Gamma A, wf_ty phi Gamma A ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A))
  (wf_ty_dsubst1 : forall phi Gamma A r, wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    wf_ty phi Gamma (ty_dsubst1 r A))
  (has_ty_dsubst1 : forall phi Gamma t A r,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A))
  (tm_eq_dim_cof : forall phi Gamma r r' a t A, entails phi (ceq r r') ->
    has_ty (a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq (csubst1 r a :: phi) Gamma (tm_dsubst1 r t) (tm_dsubst1 r' t) (ty_dsubst1 r A))
  (line_El_wf : forall phi Gamma t, wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TEl t) ->
    wf_ty (cshift_ctx (cshift_ctx phi)) (dshift_ctx (dshift_ctx Gamma))
      (TEl (tm_dsubst (dup dshift) t)))
  (has_ty_coe : forall phi Gamma A r r' b, wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma b (ty_dsubst1 r A) -> has_ty phi Gamma (coe A r r' b) (ty_dsubst1 r' A))
  (E_coe_refl : forall phi Gamma A r r' b, has_ty phi Gamma (coe A r r' b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') -> tm_eq phi Gamma (coe A r r' b) b (ty_dsubst1 r' A))
  (equiv_wf : forall phi Gamma T B, wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    wf_ty phi Gamma (equiv T B))
  (equiv_eq : forall phi Gamma T T' B B', wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' -> ty_eq phi Gamma (equiv T B) (equiv T' B'))
  (id_fun_typed : forall phi Gamma A, wf_ty phi Gamma A ->
    has_ty phi Gamma id_fun (TPi A (ty_ren S A)))
  (id_is_equiv_typed : forall phi Gamma A, wf_ty phi Gamma A ->
    has_ty phi Gamma (id_is_equiv A) (is_equiv A A id_fun))
  (id_equiv_typed : forall phi Gamma A, wf_ty phi Gamma A ->
    has_ty phi Gamma (id_equiv A) (equiv A A))
  (is_equiv_fam_wf : forall phi Gamma T B, wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    wf_ty phi (TPi T (ty_ren S B) :: Gamma) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)))
  (is_equiv_wf : forall phi Gamma T B f, wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> wf_ty phi Gamma (is_equiv T B f))
  (pair_equiv_typed : forall phi Gamma T B f e, wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma e (is_equiv T B f) ->
    has_ty phi Gamma (pair f e) (equiv T B))
  (is_equiv_eq_fun : forall phi Gamma T B f f', wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> tm_eq phi Gamma f f' (TPi T (ty_ren S B)) ->
    ty_eq phi Gamma (is_equiv T B f) (is_equiv T B f'))
  (is_equiv_eq_ty : forall phi Gamma T T' B B' f, wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' -> has_ty phi Gamma f (TPi T (ty_ren S B)) ->
    ty_eq phi Gamma (is_equiv T B f) (is_equiv T' B' f))
  (is_equiv_eq : forall phi Gamma T T' B B' f f', wf_ty phi Gamma T -> wf_ty phi Gamma B ->
    wf_ty phi Gamma T' -> wf_ty phi Gamma B' -> ty_eq phi Gamma T T' -> ty_eq phi Gamma B B' ->
    has_ty phi Gamma f (TPi T (ty_ren S B)) -> tm_eq phi Gamma f f' (TPi T (ty_ren S B)) ->
    ty_eq phi Gamma (is_equiv T B f) (is_equiv T' B' f'))
  (id_is_equiv_code_eq : forall phi Gamma l u u', has_ty phi Gamma u (TU l) ->
    tm_eq phi Gamma u u' (TU l) ->
    tm_eq phi Gamma (id_is_equiv (TEl u)) (id_is_equiv (TEl u'))
      (is_equiv (TEl u) (TEl u) id_fun)).

(** * Coercion along a line of codes *)

Lemma ty_dsubst1_El_ren r t :
  ty_dsubst1 r (TEl (tm_ren S t)) = ty_ren S (TEl (tm_dsubst1 r t)).
Proof. now rewrite ty_dsubst1_El, ty_ren_El, tm_ren_dsubst1. Qed.

Lemma wf_El_dsubst1 psi Gamma t r :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) -> wf_ty psi Gamma (TEl (tm_dsubst1 r t)).
Proof. intros Ht; rewrite <- ty_dsubst1_El; now apply wf_ty_dsubst1. Qed.

Lemma coe_body_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi (TEl (tm_dsubst1 r t) :: Gamma) (coe (TEl (tm_ren S t)) r r' (var 0))
    (ty_ren S (TEl (tm_dsubst1 r' t))).
Proof.
  intros Ht; pose proof (wf_El_dsubst1 _ _ _ r Ht) as Hr.
  assert (HG : wf_ctx psi (TEl (tm_dsubst1 r t) :: Gamma))
    by (apply C_cons; [exact (wf_ty_wf_ctx _ _ _ Hr) | exact Hr]).
  assert (HW : wf_ty (cshift_ctx psi) (dshift_ctx (TEl (tm_dsubst1 r t) :: Gamma))
    (TEl (tm_ren S t))).
  { pose proof (wf_ctx_dshift _ _ HG) as HGd; rewrite dshift_ctx_cons in HGd |- *.
    rewrite <- ty_ren_El; exact (wf_ty_weaken _ _ _ _ Ht HGd). }
  rewrite <- ty_dsubst1_El_ren; apply has_ty_coe; [exact HW |].
  rewrite ty_dsubst1_El_ren; apply T_var; [exact HG | apply in_here].
Qed.

Lemma coe_fun_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi Gamma (coe_fun t r r') (TPi (TEl (tm_dsubst1 r t)) (ty_ren S (TEl (tm_dsubst1 r' t)))).
Proof.
  intros Ht; pose proof (wf_El_dsubst1 _ _ _ r Ht) as Hr.
  rewrite coe_fun_def; apply T_lam; [exact Hr | | now apply coe_body_typed].
  exact (wf_ty_weaken _ _ _ _ (wf_El_dsubst1 _ _ _ r' Ht)
           (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ Hr) Hr)).
Qed.

(** Where [r = r'], the coercion is the identity. *)
Lemma coe_fun_refl psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) -> entails psi (ceq r r') ->
  tm_eq psi Gamma (coe_fun t r r') id_fun
    (TPi (TEl (tm_dsubst1 r t)) (ty_ren S (TEl (tm_dsubst1 r' t)))).
Proof.
  intros Ht Hr; rewrite coe_fun_def, id_fun_def; apply E_lam; [exact (wf_El_dsubst1 _ _ _ r Ht) |].
  pose proof (coe_body_typed _ _ _ r r' Ht) as Hc.
  rewrite <- ty_dsubst1_El_ren; apply E_coe_refl; [| exact Hr].
  rewrite ty_dsubst1_El_ren; exact Hc.
Qed.

(** The line of [is_equiv] types along which [coe_is_equiv] coerces. *)
Lemma is_equiv_line_wf psi Gamma t r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma)
    (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
       (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0))).
Proof.
  intros Ht; pose proof (wf_El_dsubst1 _ _ _ r' Ht) as HA.
  apply is_equiv_wf; [rewrite <- ty_dshift_El; exact (wf_ty_dshift _ _ _ HA) | exact Ht |].
  pose proof (coe_fun_typed _ _ _ (dshift_dim r') (dvar 0) (line_El_wf _ _ _ Ht)) as H.
  rewrite tm_dsubst1_fill_tube, tm_dsubst1_dshift_line in H; exact H.
Qed.

(** The paper's [e], typed: the identity's proof coerced along the line
    of [isEquiv(λx.coe^{z:r'→z'}_T(x))] from [r'] to [r]. *)
Lemma coe_is_equiv_typed psi Gamma t r r' :
  wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t) ->
  has_ty psi Gamma (coe_is_equiv t r r')
    (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r)).
Proof.
  intros Ht; pose proof (wf_El_dsubst1 _ _ _ r' Ht) as HA.
  pose proof (is_equiv_line_wf _ _ _ r' Ht) as HL.
  rewrite <- (ty_dsubst1_is_equiv_line t r' r), coe_is_equiv_def.
  apply (has_ty_coe _ _ _ r' r _ HL).
  rewrite ty_dsubst1_is_equiv_line.
  apply T_conv with (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r' t)) id_fun);
    [now apply id_is_equiv_typed |].
  apply is_equiv_eq_fun; [exact HA | exact HA | now apply id_fun_typed |].
  apply E_sym, coe_fun_refl; [exact Ht | apply entails_refl].
Qed.

#[local] Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; simpl in *; tauto.

(** * The typing of [com_u] *)

Theorem has_ty_com_u phi Gamma l r r' a t b :
  kan_ok phi Gamma (TU l) r r' a t b -> has_ty phi Gamma (com_u r r' a t b) (TU l).
Proof.
  intros Hk; rewrite kan_ok_def, !ty_dsubst1_U in Hk; destruct Hk as (_ & Ht & Hb & Etb).
  pose proof (has_ty_wf_ctx _ _ _ _ Hb) as HG.
  set (c := cor a (ceq r r')); set (Sy := tsplit a (tm_dsubst1 r' t) (ceq r r') b).
  assert (Hline : forall psi, incl (a :: phi) psi ->
    has_ty (cshift a :: cshift_ctx psi) (dshift_ctx Gamma) t (TU l)).
  { intros psi Hi; apply (has_ty_incl _ _ _ _ _ Ht); rewrite !cshift_ctx_def.
    intros x [<- | Hx]; [now left | right; apply (incl_map cshift Hi); now right]. }
  assert (HEl : forall psi, incl (a :: phi) psi ->
    wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t)).
  { intros psi Hi; apply (W_El _ _ l), (has_ty_incl _ _ _ _ _ (Hline _ Hi)); rewrite !cshift_ctx_def.
    intros x [<- | Hx]; [apply (incl_map cshift Hi); now left | exact Hx]. }
  assert (Hr' : forall psi, incl (a :: phi) psi -> has_ty psi Gamma (tm_dsubst1 r' t) (TU l)).
  { intros psi Hi; rewrite <- (ty_dsubst1_U r' l); apply has_ty_dsubst1.
    apply (has_ty_incl _ _ _ _ _ (Hline _ Hi)); rewrite !cshift_ctx_def.
    intros x [<- | Hx]; [apply (incl_map cshift Hi); now left | exact Hx]. }
  assert (Ebr : forall psi, incl (a :: phi) psi -> tm_eq psi Gamma (tm_dsubst1 r t) b (TU l))
    by (intros psi Hi; exact (tm_eq_incl _ _ _ _ _ _ Etb Hi)).
  assert (Err : forall psi, incl (a :: phi) psi -> entails psi (ceq r r') ->
    tm_eq psi Gamma (tm_dsubst1 r' t) b (TU l)).
  { intros psi Hi Hr; apply E_trans with (tm_dsubst1 r t); [apply E_sym | now apply Ebr].
    pose proof (tm_eq_dim_cof psi Gamma r r' (cshift a) t (TU l) Hr (Hline _ Hi)) as E.
    rewrite csubst1_shift, ty_dsubst1_U in E; apply (tm_eq_incl _ _ _ _ _ _ E).
    intros x [<- | Hx]; [apply Hi; now left | exact Hx]. }
  assert (HS : has_ty (c :: phi) Gamma Sy (TU l)).
  { apply T_split.
    - apply E_hyp; now left.
    - now apply W_U, wf_ctx_cof_weaken.
    - apply Hr'; incl_tac.
    - now apply has_ty_cof_weaken, has_ty_cof_weaken.
    - apply Err; [incl_tac | apply E_hyp; now left]. }
  assert (HSy : forall psi, incl (c :: phi) psi -> has_ty psi Gamma Sy (TU l))
    by (intros psi Hi; exact (has_ty_incl _ _ _ _ _ HS Hi)).
  assert (HElb : forall psi, incl phi psi -> wf_ty psi Gamma (TEl b))
    by (intros psi Hi; exact (W_El _ _ l _ (has_ty_incl _ _ _ _ _ Hb Hi))).
  assert (ESb : forall psi, incl (c :: phi) psi -> entails psi (ceq r r') ->
    ty_eq psi Gamma (TEl b) (TEl Sy)).
  { intros psi Hi Hr; apply (TE_El _ _ l), E_sym, E_split_r; [now apply HSy | exact Hr]. }
  rewrite com_u_def; fold c Sy; apply T_cglue; [exact Hb | exact HS |].
  apply T_split.
  - apply E_hyp; now left.
  - apply equiv_wf; [exact (W_El _ _ l _ HS) | apply HElb; incl_tac].
  - (* Under [α], the coercion of the line. *)
    assert (HtA : wf_ty (cshift_ctx (a :: c :: phi)) (dshift_ctx Gamma) (TEl t))
      by (apply HEl; incl_tac).
    apply T_conv with (equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t))).
    + apply pair_equiv_typed;
        [exact (wf_El_dsubst1 _ _ _ r' HtA) | exact (wf_El_dsubst1 _ _ _ r HtA)
        | now apply coe_fun_typed | now apply coe_is_equiv_typed].
    + apply equiv_eq; [exact (wf_El_dsubst1 _ _ _ r' HtA) | exact (wf_El_dsubst1 _ _ _ r HtA) | |].
      * apply (TE_El _ _ l), E_sym, E_split_l;
          [apply HSy; incl_tac | apply E_hyp; now left].
      * apply (TE_El _ _ l), Ebr; incl_tac.
  - (* Where [r = r'], the identity. *)
    apply T_conv with (equiv (TEl b) (TEl b)); [apply id_equiv_typed, HElb; incl_tac |].
    apply equiv_eq; [apply HElb; incl_tac | apply HElb; incl_tac | | apply TE_refl, HElb; incl_tac].
    apply ESb; [incl_tac | apply E_hyp; now left].
  - (* Where both hold, the two agree. *)
    set (psi := ceq r r' :: a :: c :: phi).
    assert (Hr : entails psi (ceq r r')) by (apply E_hyp; now left).
    assert (Hr2 : entails psi (ceq r' r)) by now apply entails_sym.
    assert (HtA : wf_ty (cshift_ctx psi) (dshift_ctx Gamma) (TEl t)) by (apply HEl; incl_tac).
    assert (HA : wf_ty psi Gamma (TEl b)) by (apply HElb; incl_tac).
    pose proof (wf_El_dsubst1 _ _ _ r' HtA) as HA'; pose proof (wf_El_dsubst1 _ _ _ r HtA) as HB0.
    assert (EA' : ty_eq psi Gamma (TEl (tm_dsubst1 r' t)) (TEl b))
      by (apply (TE_El _ _ l), Err; [incl_tac | exact Hr]).
    assert (EB0 : ty_eq psi Gamma (TEl (tm_dsubst1 r t)) (TEl b))
      by (apply (TE_El _ _ l), Ebr; incl_tac).
    pose proof (coe_fun_typed _ _ t r' r HtA) as Hf.
    pose proof (coe_fun_refl _ _ t r' r HtA Hr2) as Ef.
    apply E_conv with (equiv (TEl b) (TEl b));
      [| apply equiv_eq;
         [exact HA | exact HA | apply ESb; [incl_tac | exact Hr] | now apply TE_refl]].
    assert (EP : ty_eq psi Gamma (TPi (TEl (tm_dsubst1 r' t)) (ty_ren S (TEl (tm_dsubst1 r t))))
      (TPi (TEl b) (ty_ren S (TEl b)))).
    { apply TE_pi; [exact HA' | exact EA' |].
      apply ty_eq_weaken; [| exact EB0].
      apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA') | exact HA']. }
    rewrite id_equiv_def, equiv_def; apply E_pair.
    + apply W_pi; [exact HA | apply wf_ty_weaken; [exact HA |]].
      apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA) | exact HA].
    + exact (is_equiv_fam_wf _ _ _ _ HA HA).
    + now apply E_conv with (TPi (TEl (tm_dsubst1 r' t)) (ty_ren S (TEl (tm_dsubst1 r t)))).
    + rewrite is_equiv_subst1.
      apply E_trans with (id_is_equiv (TEl (tm_dsubst1 r' t))).
      * apply E_conv
          with (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r t)) (coe_fun t r' r));
          [| now apply is_equiv_eq_ty].
        pose proof (coe_is_equiv_typed _ _ t r r' HtA) as He.
        rewrite <- ty_dsubst1_is_equiv_line in He |- *.
        rewrite coe_is_equiv_def in He |- *; now apply E_coe_refl.
      * apply E_conv with (is_equiv (TEl (tm_dsubst1 r' t)) (TEl (tm_dsubst1 r' t)) id_fun).
        { apply (id_is_equiv_code_eq _ _ l);
            [apply Hr'; incl_tac | apply Err; [incl_tac | exact Hr]]. }
        apply is_equiv_eq; try assumption; [now apply id_fun_typed |].
        apply E_sym, E_conv with (TPi (TEl (tm_dsubst1 r' t)) (ty_ren S (TEl (tm_dsubst1 r t))));
          [exact Ef |].
        apply TE_pi; [exact HA' | now apply TE_refl |].
        apply ty_eq_weaken; [apply C_cons; [exact (wf_ty_wf_ctx _ _ _ HA') | exact HA'] |].
        exact (TE_trans _ _ _ _ _ EB0 (TE_sym _ _ _ _ EA')).
Qed.

End ComUTyping.
