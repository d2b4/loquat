(** The typing of the right sides of the circle's equations, generic
    over the terms and the judgments: [l] and an equal [l'] at an
    endpoint of the loop, the congruence of [s1ind], its equation at
    [loop], and its equation on a composition in [S1]. As in
    [FiberTyping.v], each lemma takes the row's syntax, judgments and
    definitions, and the rules and lemmas its proof uses as arguments,
    every one of them in the order of the section below. A row's
    inversion of [s1ind] and its syntactic laws are hypotheses that it
    proves.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 2
    (p. 4), for the rules of the circle, and the equation of [ind_S1] on
    [hcom_S1] that their Fig. 11 (p. 21) implements on [fhcom], to which
    Fig. 10 takes [hcom_S1], Fig. 2's caption leaving the syntactic rule
    to their reference [9], and C3's, C4's and C5's [CircleTyping.v]
    (CartesianCircle, CartesianUniverses, CartesianTarget), whose proofs
    these are. The right side on a composition is typed as C2's right
    sides of [com] are ([ComPiSigmaTyping.v], CartesianGlue): its line
    is the motive at the filling of the composition, which is the tube
    on [α], the base at [r] and the composition at [r'].

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

#[local] Set Default Proof Using "All".

Section CircleTyping.

(** C1a's dimension terms, cofibrations, entailment and order. *)
Variables (dim cof : Type) (d0 d1 : dim) (dvar : nat -> dim) (dshift : nat -> dim)
  (dup : (nat -> dim) -> nat -> dim)
  (cshift : cof -> cof) (cshift_ctx : list cof -> list cof)
  (ceq : dim -> dim -> cof) (cor : cof -> cof -> cof)
  (entails : list cof -> cof -> Prop)
  (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm)
  (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty) (ty_subst1 : tm -> ty -> ty)
  (TS1 : ty) (tbase : tm) (tloop : dim -> tm) (s1ind : ty -> tm -> tm -> tm -> tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (fill : ty -> dim -> cof -> tm -> tm -> tm)
  (s1ind_com : ty -> tm -> tm -> dim -> dim -> cof -> tm -> tm -> tm)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)))
  (s1ind_com_def : forall C b l r r' a t u, s1ind_com C b l r r' a t u =
    com (ty_subst1 (fill TS1 r a t u) (ty_dshift C)) r r' a
      (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) t) (s1ind C b l u))
  (ty_dsubst1_TS1 : forall r, ty_dsubst1 r TS1 = TS1)
  (tm_dsubst1_tloop_dvar : forall e, tm_dsubst1 e (tloop (dvar 0)) = tloop e)
  (tm_dshift_s1ind : forall C b l x, tm_dshift (s1ind C b l x) =
    s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) (tm_dshift x))
  (cshift_ctx_cons : forall a phi, cshift_ctx (a :: phi) = cshift a :: cshift_ctx phi)
  (dshift_ctx_TS1 : forall Gamma, dshift_ctx (TS1 :: Gamma) = TS1 :: dshift_ctx Gamma).

(** The row's laws. *)
Hypotheses
  (ty_dsubst1_motive : forall s u C,
    ty_dsubst1 s (ty_subst1 u (ty_dshift C)) = ty_subst1 (tm_dsubst1 s u) C)
  (tm_dsubst1_s1ind_tube : forall s C b l t,
    tm_dsubst1 s (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) t)
    = s1ind C b l (tm_dsubst1 s t))
  (fill_dsubst1 : forall A r a t b s, tm_dsubst1 s (fill A r a t b) = com A r s a t b).

(** C1a's rules of entailment and order. *)
Hypotheses
  (E_or_l : forall phi a b, entails phi a -> entails phi (cor a b))
  (E_or_r : forall phi a b, entails phi b -> entails phi (cor a b))
  (entails_refl : forall phi r, entails phi (ceq r r))
  (cof_le_tl : forall phi a, cof_le (a :: phi) phi).

(** The row's rules. *)
Hypotheses
  (T_conv : forall phi Gamma t A B, has_ty phi Gamma t A -> ty_eq phi Gamma A B ->
    has_ty phi Gamma t B)
  (T_base : forall phi Gamma, wf_ctx phi Gamma -> has_ty phi Gamma tbase TS1)
  (T_loop : forall phi Gamma r, wf_ctx phi Gamma -> has_ty phi Gamma (tloop r) TS1)
  (T_s1ind : forall phi Gamma C b l x,
    wf_ty phi (TS1 :: Gamma) C -> has_ty phi Gamma b (ty_subst1 tbase C) ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
    tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
    tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
    has_ty phi Gamma x TS1 -> has_ty phi Gamma (s1ind C b l x) (ty_subst1 x C))
  (T_com : forall phi Gamma A r r' a t b,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A)
  (TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A)
  (TE_trans : forall phi Gamma A B C, ty_eq phi Gamma A B -> ty_eq phi Gamma B C ->
    ty_eq phi Gamma A C)
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A ->
    tm_eq phi Gamma t v A)
  (E_conv : forall phi Gamma t u A B, tm_eq phi Gamma t u A -> ty_eq phi Gamma A B ->
    tm_eq phi Gamma t u B)
  (E_loop_end : forall phi Gamma r, wf_ctx phi Gamma ->
    entails phi (cor (ceq r d0) (ceq r d1)) -> tm_eq phi Gamma (tloop r) tbase TS1)
  (E_s1ind : forall phi Gamma C C' b b' l l' x x',
    has_ty phi Gamma (s1ind C b l x) (ty_subst1 x C) ->
    ty_eq phi (TS1 :: Gamma) C C' -> tm_eq phi Gamma b b' (ty_subst1 tbase C) ->
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
    tm_eq phi Gamma x x' TS1 ->
    tm_eq phi Gamma (s1ind C b l x) (s1ind C' b' l' x') (ty_subst1 x C)).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (has_ty_wf_ctx : forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma)
  (wf_ctx_dshift : forall phi Gamma, wf_ctx phi Gamma ->
    wf_ctx (cshift_ctx phi) (dshift_ctx Gamma))
  (wf_ctx_cof_weaken : forall phi a Gamma, wf_ctx phi Gamma -> wf_ctx (a :: phi) Gamma)
  (has_ty_cof_weaken : forall phi a Gamma t A, has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A)
  (tm_eq_cof_le : forall phi Gamma t u A, tm_eq phi Gamma t u A ->
    forall psi, cof_le psi phi -> tm_eq psi Gamma t u A)
  (has_ty_dsubst1 : forall phi Gamma t A r,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A))
  (tm_eq_dsubst1 : forall phi Gamma t u A r,
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) t u A ->
    tm_eq phi Gamma (tm_dsubst1 r t) (tm_dsubst1 r u) (ty_dsubst1 r A))
  (has_ty_dshift : forall phi Gamma t A, has_ty phi Gamma t A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift A))
  (ty_eq_dshift : forall phi Gamma A B, ty_eq phi Gamma A B ->
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift B))
  (wf_ty_subst1 : forall phi Gamma A B v, wf_ctx phi Gamma -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma v A -> wf_ty phi Gamma (ty_subst1 v B))
  (ty_eq_subst1 : forall phi Gamma A B B' v, wf_ctx phi Gamma ->
    ty_eq phi (A :: Gamma) B B' -> has_ty phi Gamma v A ->
    ty_eq phi Gamma (ty_subst1 v B) (ty_subst1 v B'))
  (ty_eq_subst1_arg : forall phi Gamma C u u' B, wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C ->
    has_ty phi Gamma u B -> tm_eq phi Gamma u u' B ->
    ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C))
  (s1ind_inv : forall phi Gamma C b l x X,
    has_ty phi Gamma (s1ind C b l x) X ->
    wf_ty phi (TS1 :: Gamma) C /\ has_ty phi Gamma b (ty_subst1 tbase C) /\
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) /\
    tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) /\
    tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) /\
    has_ty phi Gamma x TS1)
  (com_inv : forall phi Gamma A r r' a t b X, has_ty phi Gamma (com A r r' a t b) X ->
    kan_ok phi Gamma A r r' a t b)
  (has_ty_fill : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A)
  (fill_tube : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A)
  (fill_base : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b ->
    tm_eq phi Gamma (tm_dsubst1 r (fill A r a t b)) b (ty_dsubst1 r A)).

(** * The right sides *)

(** [l] and an equal [l'] agree at an endpoint of the loop, at the
    motive at [base]. *)
Lemma tm_eq_loop_end phi Gamma C l l' e :
  wf_ctx phi Gamma -> wf_ty phi (TS1 :: Gamma) C ->
  entails phi (cor (ceq e d0) (ceq e d1)) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 e l) (tm_dsubst1 e l') (ty_subst1 tbase C).
Proof.
  intros HG HC He Hl; pose proof (tm_eq_dsubst1 _ _ _ _ _ e Hl) as H.
  rewrite ty_dsubst1_motive, tm_dsubst1_tloop_dvar in H.
  apply E_conv with (ty_subst1 (tloop e) C); [exact H |].
  exact (ty_eq_subst1_arg _ _ _ _ _ _ HG HC (T_loop _ _ e HG) (E_loop_end _ _ _ HG He)).
Qed.

(** The right side of the congruence of [s1ind], given its parts
    typed. *)
Lemma has_ty_s1ind_eq phi Gamma C C' b b' l l' x x' X :
  has_ty phi Gamma (s1ind C b l x) X ->
  ty_eq phi (TS1 :: Gamma) C C' -> wf_ty phi (TS1 :: Gamma) C' ->
  tm_eq phi Gamma b b' (ty_subst1 tbase C) -> has_ty phi Gamma b' (ty_subst1 tbase C) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma x x' TS1 -> has_ty phi Gamma x' TS1 ->
  has_ty phi Gamma (s1ind C' b' l' x') (ty_subst1 x C).
Proof.
  intros Hs HCC' HC' Hbb Hb2 Hll Hl2 Hxx Hx2.
  destruct (s1ind_inv _ _ _ _ _ _ _ Hs) as (HC & Hb & _ & H0 & H1 & Hx).
  pose proof (has_ty_wf_ctx _ _ _ _ Hb) as HG.
  pose proof (wf_ctx_dshift _ _ HG) as HGd.
  pose proof (ty_eq_subst1 _ _ _ _ _ _ HG HCC' (T_base _ _ HG)) as EB.
  assert (Hend : forall e, entails phi (cor (ceq e d0) (ceq e d1)) ->
    tm_eq phi Gamma (tm_dsubst1 e l) b (ty_subst1 tbase C) ->
    tm_eq phi Gamma (tm_dsubst1 e l') b' (ty_subst1 tbase C')).
  { intros e He Hlb; apply E_conv with (ty_subst1 tbase C); [| exact EB].
    exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (tm_eq_loop_end _ _ _ _ _ e HG HC He Hll))
      (E_trans _ _ _ _ _ _ Hlb Hbb)). }
  apply T_conv with (ty_subst1 x' C').
  - apply T_s1ind; [exact HC' | exact (T_conv _ _ _ _ _ Hb2 EB) | |
      exact (Hend d0 (E_or_l _ _ _ (entails_refl _ _)) H0)
      | exact (Hend d1 (E_or_r _ _ _ (entails_refl _ _)) H1) | exact Hx2].
    pose proof (ty_eq_dshift _ _ _ _ HCC') as ECd; rewrite dshift_ctx_TS1 in ECd.
    exact (T_conv _ _ _ _ _ Hl2 (ty_eq_subst1 _ _ _ _ _ _ HGd ECd (T_loop _ _ (dvar 0) HGd))).
  - exact (TE_sym _ _ _ _ (TE_trans _ _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC Hx Hxx)
      (ty_eq_subst1 _ _ _ _ _ _ HG HCC' Hx2))).
Qed.

Lemma has_ty_s1ind_loop phi Gamma C b l r X :
  has_ty phi Gamma (s1ind C b l (tloop r)) X ->
  has_ty phi Gamma (tm_dsubst1 r l) (ty_subst1 (tloop r) C).
Proof.
  intros H; destruct (s1ind_inv _ _ _ _ _ _ _ H) as (_ & _ & Hl & _).
  pose proof (has_ty_dsubst1 _ _ _ _ r Hl) as Hr.
  now rewrite ty_dsubst1_motive, tm_dsubst1_tloop_dvar in Hr.
Qed.

Lemma has_ty_s1ind_com phi Gamma C b l r r' a t u X :
  has_ty phi Gamma (s1ind C b l (com TS1 r r' a t u)) X ->
  has_ty phi Gamma (s1ind_com C b l r r' a t u) (ty_subst1 (com TS1 r r' a t u) C).
Proof.
  intros H; destruct (s1ind_inv _ _ _ _ _ _ _ H) as (HC & Hb & Hl & H0 & H1 & Hx).
  pose proof (com_inv _ _ _ _ _ _ _ _ _ Hx) as Hk.
  pose proof Hk as Hk'; rewrite kan_ok_def, !ty_dsubst1_TS1 in Hk';
    destruct Hk' as (_ & Ht & Hu & Htu).
  pose proof (has_ty_wf_ctx _ _ _ _ Hb) as HG.
  pose proof (has_ty_wf_ctx _ _ _ _ Ht) as HGs.
  pose proof (wf_ctx_dshift _ _ HG) as HGd; pose proof (wf_ctx_cof_weaken _ a _ HG) as HGa.
  pose proof (T_s1ind _ _ _ _ _ _ HC Hb Hl H0 H1 Hu) as Hsu.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ Hk) as HF.
  pose proof (fill_tube _ _ _ _ _ _ _ _ Hk) as HFt.
  pose proof (fill_base _ _ _ _ _ _ _ _ Hk) as HFb; rewrite ty_dsubst1_TS1 in HFb.
  pose proof (tm_eq_cof_le _ _ _ _ _ HFb (a :: phi) (cof_le_tl _ _)) as HFba.
  set (F := fill TS1 r a t u) in *; set (A := ty_subst1 F (ty_dshift C)).
  enough (Hc : has_ty phi Gamma (s1ind_com C b l r r' a t u) (ty_dsubst1 r' A))
    by (unfold A in Hc; rewrite ty_dsubst1_motive in Hc; unfold F in Hc;
        now rewrite fill_dsubst1 in Hc).
  (* The premises of [s1ind] weakened past [z], and under [α]. *)
  pose proof (has_ty_dshift _ _ _ _ Hsu) as Hsd; rewrite tm_dshift_s1ind in Hsd.
  destruct (s1ind_inv _ _ _ _ _ _ _ Hsd) as (HCd & _).
  destruct (s1ind_inv _ _ _ _ _ _ _ (has_ty_cof_weaken _ (cshift a) _ _ _ Hsd))
    as (HCs & Hbs & Hls & H0s & H1s & _).
  destruct (s1ind_inv _ _ _ _ _ _ _ (has_ty_cof_weaken _ a _ _ _ Hsu))
    as (HCa & Hba & Hla & H0a & H1a & _).
  pose proof (has_ty_dsubst1 (a :: phi) Gamma t TS1 r) as Hdr;
    rewrite ty_dsubst1_TS1, cshift_ctx_cons in Hdr.
  pose proof (has_ty_dsubst1 _ _ _ _ r HF) as HFr; rewrite ty_dsubst1_TS1 in HFr.
  rewrite s1ind_com_def; fold F; fold A; apply T_com.
  - exact (wf_ty_subst1 _ _ _ _ _ HGd HCd HF).
  - (* The tube: the motive at [t], which is the filling on [α]. *)
    apply T_conv with (ty_subst1 t (ty_dshift C));
      [exact (T_s1ind _ _ _ _ _ _ HCs Hbs Hls H0s H1s Ht) |].
    exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HGs HCs
      (has_ty_cof_weaken _ _ _ _ _ HF) HFt)).
  - (* The base: the motive at [u], which is the filling at [r]. *)
    unfold A; rewrite ty_dsubst1_motive.
    apply T_conv with (ty_subst1 u C); [exact Hsu |].
    exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC HFr HFb)).
  - (* The tube at [r] is the base on [α]. *)
    rewrite tm_dsubst1_s1ind_tube; unfold A; rewrite ty_dsubst1_motive.
    apply E_conv with (ty_subst1 (tm_dsubst1 r t) C).
    + exact (E_s1ind _ _ _ _ _ _ _ _ _ _ (T_s1ind _ _ _ _ _ _ HCa Hba Hla H0a H1a (Hdr Ht))
        (TE_refl _ _ _ HCa) (E_refl _ _ _ _ Hba) (E_refl _ _ _ _ Hla) Htu).
    + exact (ty_eq_subst1_arg _ _ _ _ _ _ HGa HCa (Hdr Ht)
        (E_trans _ _ _ _ _ _ Htu (E_sym _ _ _ _ _ HFba))).
Qed.

End CircleTyping.
