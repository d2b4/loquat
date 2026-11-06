(** The typing of the right sides of the cubical rows' Kan equations of
    Σ and Π types, generic over the terms and the judgments: the
    premises of the two [com]s in [com_sigma] and of the [com] under
    [λa] in [com_pi], when the left side has the premises of a [com];
    and [com_sigma] and [com_pi] have the type of the left side. As in
    [ComPathTyping.v], each lemma takes C1a's cofibrations, the row's
    syntax, judgments and definitions, and the rules and lemmas its
    proof uses as arguments, every one of them in the order of the
    section below, so that a row takes a lemma as [gen x] with a
    notation [gen] that supplies them. The row's computations through
    its term formers, under dimension substitution and renaming, are
    hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C4's [ComPiSigmaTyping.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), written for the equations of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 (filling, p. 442), §2.8
    (Σ, p. 445) and §2.9 (Π, p. 446), which state them with the typing
    of their left sides only. The paper says why the second component
    of [com_sigma] has its type (p. 445): the filler is [fst b] at [r],
    [fst t] on [α], and the first component at [r']; and why the base of
    the [com] in [com_pi] does (p. 446): at [r] the filler is the
    coercion of [a] to [r]. At [r'] it is [a] itself, so the body has
    the codomain at [a].

    System: LibCubical. Layer: syntactic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section ComPiSigmaTyping.

(** C1a's dimension terms and cofibrations, and its entailment and
    order. *)
Variables (dim cof : Type) (ceq : dim -> dim -> cof) (cbot : cof)
  (cshift : cof -> cof) (cshift_ctx : list cof -> list cof)
  (entails : list cof -> cof -> Prop)
  (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (ty_dshift : ty -> ty) (dshift_ctx : list ty -> list ty)
  (up_ren : (nat -> nat) -> nat -> nat)
  (ty_ren : (nat -> nat) -> ty -> ty) (tm_ren : (nat -> nat) -> tm -> tm)
  (ty_subst : (nat -> tm) -> ty -> ty) (scons : tm -> (nat -> tm) -> nat -> tm)
  (ty_subst1 : tm -> ty -> ty)
  (TPi TSigma : ty -> ty -> ty) (var : nat -> tm) (lam : tm -> tm)
  (app : tm -> tm -> tm) (pair : tm -> tm -> tm) (fst snd : tm -> tm) (abort : tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (fill : ty -> dim -> cof -> tm -> tm -> tm) (coe : ty -> dim -> dim -> tm -> tm)
  (com_sigma com_pi : ty -> ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (in_ctx : list ty -> nat -> ty -> Prop)
  (ren_ok : (nat -> nat) -> list ty -> list ty -> Prop)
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
  (dshift_ctx_cons : forall A Gamma, dshift_ctx (A :: Gamma) = ty_dshift A :: dshift_ctx Gamma)
  (ty_dsubst1_pi : forall r A B, ty_dsubst1 r (TPi A B) = TPi (ty_dsubst1 r A) (ty_dsubst1 r B))
  (ty_dsubst1_sigma : forall r A B,
    ty_dsubst1 r (TSigma A B) = TSigma (ty_dsubst1 r A) (ty_dsubst1 r B))
  (tm_dsubst1_app : forall r t u, tm_dsubst1 r (app t u) = app (tm_dsubst1 r t) (tm_dsubst1 r u))
  (tm_dsubst1_fst : forall r t, tm_dsubst1 r (fst t) = fst (tm_dsubst1 r t))
  (tm_dsubst1_snd : forall r t, tm_dsubst1 r (snd t) = snd (tm_dsubst1 r t))
  (ty_ren_pi : forall xi A B, ty_ren xi (TPi A B) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B))
  (coe_def : forall A r r' b, coe A r r' b = com A r r' cbot abort b)
  (com_sigma_def : forall A B r r' a t b, com_sigma A B r r' a t b =
    pair (com A r r' a (fst t) (fst b))
      (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b)))
  (com_pi_def : forall A B r r' a t b, com_pi A B r r' a t b =
    lam (com (ty_subst (scons (fill (ty_ren S A) r' cbot abort (var 0)) (fun n => var (S n))) B)
      r r' a (app (tm_ren S t) (fill (ty_ren S A) r' cbot abort (var 0)))
      (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0)))))
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A))).

(** C1a's and the row's laws. *)
Hypotheses
  (entails_refl : forall phi r, entails phi (ceq r r))
  (cof_le_tl : forall phi a, cof_le (a :: phi) phi)
  (ty_dsubst1_subst1 : forall s u C,
    ty_dsubst1 s (ty_subst1 u C) = ty_subst1 (tm_dsubst1 s u) (ty_dsubst1 s C))
  (tm_dsubst1_ren : forall xi r t, tm_dsubst1 r (tm_ren xi t) = tm_ren xi (tm_dsubst1 r t))
  (ty_ren_dsubst1 : forall xi r A, ty_ren xi (ty_dsubst1 r A) = ty_dsubst1 r (ty_ren xi A))
  (ty_subst_scons_shift : forall u B,
    ty_subst (scons u (fun n => var (S n))) B = ty_subst1 u (ty_ren (up_ren S) B))
  (ty_subst1_var0_shift : forall B, ty_subst1 (var 0) (ty_ren (up_ren S) B) = B)
  (fill_dsubst1 : forall A r a t b s, tm_dsubst1 s (fill A r a t b) = com A r s a t b).

(** The row's rules. *)
Hypotheses
  (in_here : forall Gamma A, in_ctx (A :: Gamma) 0 (ty_ren S A))
  (C_cons : forall phi Gamma A, wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma))
  (T_var : forall phi Gamma n A, wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A)
  (T_lam : forall phi Gamma A B t,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi (A :: Gamma) t B ->
    has_ty phi Gamma (lam t) (TPi A B))
  (T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A -> has_ty phi Gamma (app t u) (ty_subst1 u B))
  (T_pair : forall phi Gamma A B u v,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
    has_ty phi Gamma v (ty_subst1 u B) -> has_ty phi Gamma (pair u v) (TSigma A B))
  (T_fst : forall phi Gamma A B t, has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A)
  (T_snd : forall phi Gamma A B t,
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (snd t) (ty_subst1 (fst t) B))
  (T_conv : forall phi Gamma t A B, has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B)
  (TE_refl : forall phi Gamma A, wf_ty phi Gamma A -> ty_eq phi Gamma A A)
  (TE_trans : forall phi Gamma A B C,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C)
  (E_refl : forall phi Gamma t A, has_ty phi Gamma t A -> tm_eq phi Gamma t t A)
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A)
  (E_conv : forall phi Gamma t u A B, tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B)
  (E_app : forall phi Gamma A B t t' u u',
    tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B))
  (E_fst : forall phi Gamma A B t t',
    tm_eq phi Gamma t t' (TSigma A B) -> tm_eq phi Gamma (fst t) (fst t') A)
  (E_snd : forall phi Gamma A B t t',
    tm_eq phi Gamma t t' (TSigma A B) -> tm_eq phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B))
  (E_com_refl : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A)).

(** The lemmas of the row's judgments that the proofs use. *)
Hypotheses
  (wf_pi_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TPi A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B)
  (wf_sigma_inv : forall phi Gamma A B,
    wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B)
  (wf_ctx_dshift : forall phi Gamma,
    wf_ctx phi Gamma -> wf_ctx (cshift_ctx phi) (dshift_ctx Gamma))
  (wf_ctx_cof_weaken : forall phi a Delta, wf_ctx phi Delta -> wf_ctx (a :: phi) Delta)
  (wf_ty_cof_cons : forall phi a Gamma A, wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A)
  (has_ty_cof_weaken : forall phi a Gamma t A, has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A)
  (wf_ty_dsubst1 : forall phi Gamma A r,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> wf_ty phi Gamma (ty_dsubst1 r A))
  (has_ty_dsubst1 : forall phi Gamma t A r,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A))
  (wf_ty_weaken : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) -> wf_ty phi (B :: Gamma) (ty_ren S A))
  (has_ty_weaken : forall phi Gamma t A B,
    has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
    has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A))
  (ren_ok_shift : forall Gamma B, ren_ok S Gamma (B :: Gamma))
  (ren_ok_up : forall xi Gamma Delta B,
    ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (B :: Gamma) (ty_ren xi B :: Delta))
  (wf_ty_ren : forall phi Gamma Delta xi A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Gamma A -> wf_ty phi Delta (ty_ren xi A))
  (tm_eq_ren : forall phi Gamma Delta xi t u A,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> tm_eq phi Gamma t u A ->
    tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A))
  (wf_ty_subst1 : forall phi Gamma A B v,
    wf_ctx phi Gamma -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma v A ->
    wf_ty phi Gamma (ty_subst1 v B))
  (ty_eq_subst1_arg : forall phi Gamma C u u' B,
    wf_ctx phi Gamma -> wf_ty phi (B :: Gamma) C -> has_ty phi Gamma u B ->
    tm_eq phi Gamma u u' B -> ty_eq phi Gamma (ty_subst1 u C) (ty_subst1 u' C))
  (tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A)
  (has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (has_ty_fill : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A)
  (fill_tube : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A)
  (fill_base : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b ->
    tm_eq phi Gamma (tm_dsubst1 r (fill A r a t b)) b (ty_dsubst1 r A))
  (kan_ok_coe : forall phi Gamma A r r' b,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
    kan_ok phi Gamma A r r' cbot abort b)
  (has_ty_coe : forall phi Gamma A r r' b,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
    has_ty phi Gamma (coe A r r' b) (ty_dsubst1 r' A)).

(** * Σ types *)

Lemma kan_ok_sigma_fst phi Gamma A B r r' a t b :
  kan_ok phi Gamma (TSigma A B) r r' a t b -> kan_ok phi Gamma A r r' a (fst t) (fst b).
Proof.
  rewrite !kan_ok_def; intros (HS & Ht & Hb & Htb); apply wf_sigma_inv in HS as [HA HB].
  rewrite ty_dsubst1_sigma in Hb, Htb; rewrite tm_dsubst1_fst.
  repeat split; [exact HA | eapply T_fst, Ht | eapply T_fst, Hb | eapply E_fst, Htb].
Qed.

(** The second components of the left side and of its base agree, at
    the filler of the first components. *)
Theorem kan_ok_sigma_snd phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  kan_ok phi Gamma (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b).
Proof.
  intros HG H; pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ H) as H1.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ H1) as HF.
  pose proof (fill_tube _ _ _ _ _ _ _ _ H1) as HFt.
  pose proof (fill_base _ _ _ _ _ _ _ _ H1) as HFb.
  set (F := fill A r a (fst t) (fst b)) in *.
  pose proof (wf_ctx_dshift _ _ HG) as HG'.
  rewrite kan_ok_def in H; destruct H as (HS & Ht & Hb & Htb).
  pose proof (wf_ty_dsubst1 _ _ _ r HS) as HSr.
  apply wf_sigma_inv in HS as [HA HB].
  rewrite ty_dsubst1_sigma in HSr, Hb, Htb.
  apply wf_sigma_inv in HSr as [HAr HBr].
  rewrite kan_ok_def, ty_dsubst1_subst1, tm_dsubst1_snd.
  repeat split.
  - exact (wf_ty_subst1 _ _ _ _ _ HG' HB HF).
  - (* On [α] the filler is [fst t]. *)
    eapply T_conv; [eapply T_snd, Ht |].
    apply ty_eq_subst1_arg with A;
      [now apply wf_ctx_cof_weaken | now apply wf_ty_cof_cons | eapply T_fst, Ht
      | now apply E_sym].
  - (* At [r] the filler is [fst b]. *)
    eapply T_conv; [eapply T_snd, Hb |].
    apply ty_eq_subst1_arg with (ty_dsubst1 r A);
      [exact HG | exact HBr | eapply T_fst, Hb | now apply E_sym].
  - eapply E_conv; [eapply E_snd, Htb |].
    apply ty_eq_subst1_arg with (ty_dsubst1 r A);
      [now apply wf_ctx_cof_weaken | now apply wf_ty_cof_cons | |].
    + pose proof (has_ty_dsubst1 (a :: phi) Gamma (fst t) A r) as Hd.
      rewrite cshift_ctx_cons, tm_dsubst1_fst in Hd; exact (Hd (T_fst _ _ _ _ _ Ht)).
    + eapply E_trans; [eapply E_fst, Htb |].
      apply E_sym; apply (tm_eq_cof_le _ _ _ _ _ _ HFb), cof_le_tl.
Qed.

(** At [r'] the filler is the first component, so the second
    component has the type of the left side's second projection. *)
Theorem com_sigma_parts phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  wf_ty phi Gamma (ty_dsubst1 r' A) /\
  wf_ty phi (ty_dsubst1 r' A :: Gamma) (ty_dsubst1 r' B) /\
  has_ty phi Gamma (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' A) /\
  has_ty phi Gamma (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b))
    (ty_subst1 (com A r r' a (fst t) (fst b)) (ty_dsubst1 r' B)).
Proof.
  intros HG H.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ H)) as H1.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ HG H)) as H2.
  rewrite ty_dsubst1_subst1, fill_dsubst1 in H2.
  rewrite kan_ok_def in H; destruct H as (HS & _); pose proof (wf_ty_dsubst1 _ _ _ r' HS) as HSr.
  rewrite ty_dsubst1_sigma in HSr; apply wf_sigma_inv in HSr.
  tauto.
Qed.

Theorem has_ty_com_sigma phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  has_ty phi Gamma (com_sigma A B r r' a t b) (ty_dsubst1 r' (TSigma A B)).
Proof.
  intros HG H; destruct (com_sigma_parts _ _ _ _ _ _ _ _ _ HG H) as (HAr & HBr & H1 & H2).
  rewrite ty_dsubst1_sigma, com_sigma_def; now apply T_pair.
Qed.

(** * Π types *)

(** The argument [a] under [λa], coerced from [r'] along the domain. *)
Lemma kan_ok_pi_arg phi Gamma A B r r' r'' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  kan_ok phi (ty_dsubst1 r' A :: Gamma) (ty_ren S A) r' r'' cbot abort (var 0).
Proof.
  intros HG H; rewrite kan_ok_def in H; destruct H as (HP & _).
  pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  apply wf_pi_inv in HP as [HA _].
  rewrite ty_dsubst1_pi in HPr; apply wf_pi_inv in HPr as [HAr _].
  pose proof (C_cons _ _ _ HG HAr) as HG1.
  apply kan_ok_coe.
  - pose proof (wf_ctx_dshift _ _ HG1) as HG1'; rewrite dshift_ctx_cons in HG1' |- *.
    apply wf_ty_weaken; [exact HA | exact HG1'].
  - rewrite <- ty_ren_dsubst1; apply T_var; [exact HG1 | apply in_here].
Qed.

(** The [com] under [λa]: its line is [B] at the filler of the
    coercion of [a] from [r']. *)
Theorem kan_ok_pi_body phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  kan_ok phi (ty_dsubst1 r' A :: Gamma) (ty_subst (scons F (fun n => var (S n))) B) r r' a
    (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))).
Proof.
  intros HG H F; pose proof (kan_ok_pi_arg _ _ _ _ _ _ r' _ _ _ HG H) as HK.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ HK) as HF; fold F in HF.
  pose proof HK as HK'; rewrite kan_ok_def in HK'; destruct HK' as (HKA & _ & HKb & _).
  pose proof (has_ty_coe _ _ _ r' r _ HKA HKb) as HC.
  rewrite <- ty_ren_dsubst1 in HC; rewrite ty_subst_scons_shift.
  rewrite kan_ok_def in H; destruct H as (HP & Ht & Hb & Htb).
  pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  apply wf_pi_inv in HP as [HA HB].
  rewrite ty_dsubst1_pi in HPr, Hb, Htb.
  apply wf_pi_inv in HPr as [HAr _].
  pose proof (C_cons _ _ _ HG HAr) as HG1; pose proof (wf_ctx_dshift _ _ HG1) as HG1'.
  assert (HB' : wf_ty (cshift_ctx phi) (ty_ren S A :: dshift_ctx (ty_dsubst1 r' A :: Gamma))
                  (ty_ren (up_ren S) B)).
  { apply wf_ty_ren with (A :: dshift_ctx Gamma); [| | exact HB].
    - rewrite dshift_ctx_cons; apply ren_ok_up, ren_ok_shift.
    - apply C_cons; [exact HG1' | exact HKA]. }
  rewrite kan_ok_def; repeat split.
  - exact (wf_ty_subst1 _ _ _ _ _ HG1' HB' HF).
  - eapply T_app; [| apply has_ty_cof_weaken, HF].
    pose proof (has_ty_weaken _ _ _ _ (ty_dshift (ty_dsubst1 r' A)) Ht) as Hw.
    rewrite <- dshift_ctx_cons, ty_ren_pi in Hw; apply Hw, wf_ctx_cof_weaken, HG1'.
  - (* At [r] the filler is the coercion of [a] to [r]. *)
    rewrite ty_dsubst1_subst1, <- ty_ren_dsubst1; unfold F; rewrite fill_dsubst1, <- coe_def.
    pose proof (has_ty_weaken _ _ _ _ _ Hb HG1) as Hw; rewrite ty_ren_pi in Hw.
    eapply T_app; [exact Hw | exact HC].
  - rewrite ty_dsubst1_subst1, <- ty_ren_dsubst1, tm_dsubst1_app, tm_dsubst1_ren.
    unfold F; rewrite fill_dsubst1, <- coe_def.
    eapply E_app; [| apply E_refl, has_ty_cof_weaken, HC].
    pose proof (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ _) (wf_ctx_cof_weaken _ _ _ HG1) Htb)
      as He.
    rewrite ty_ren_pi in He; exact He.
Qed.

(** At [r'] the filler is [a] itself, so the body's type is the
    codomain at [a]. *)
Lemma ty_eq_pi_body phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  ty_eq phi (ty_dsubst1 r' A :: Gamma)
    (ty_dsubst1 r' (ty_subst (scons (fill (ty_ren S A) r' cbot abort (var 0))
       (fun n => var (S n))) B))
    (ty_dsubst1 r' B).
Proof.
  intros HG H.
  pose proof (has_ty_kan _ _ _ _ r' _ _ _ (kan_ok_pi_arg _ _ _ _ _ _ r' _ _ _ HG H)) as Hid.
  pose proof (E_com_refl _ _ _ _ _ _ _ _ Hid (entails_refl _ _)) as HE.
  rewrite <- ty_ren_dsubst1 in Hid, HE.
  rewrite ty_subst_scons_shift, ty_dsubst1_subst1, <- ty_ren_dsubst1, fill_dsubst1.
  rewrite kan_ok_def in H; destruct H as (HP & _); pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  rewrite ty_dsubst1_pi in HPr; apply wf_pi_inv in HPr as [HAr HBr].
  pose proof (C_cons _ _ _ HG HAr) as HG1.
  eapply TE_trans;
    [eapply ty_eq_subst1_arg with (u' := var 0); [exact HG1 | | exact Hid | exact HE] |].
  - apply (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ _ (ren_ok_shift _ _))); [| exact HBr].
    apply C_cons; [exact HG1 | exact (wf_ty_weaken _ _ _ _ HAr HG1)].
  - rewrite ty_subst1_var0_shift; apply TE_refl, HBr.
Qed.

Theorem has_ty_pi_body phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  has_ty phi (ty_dsubst1 r' A :: Gamma)
    (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
       (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))))
    (ty_dsubst1 r' B).
Proof.
  intros HG H F.
  pose proof (has_ty_kan _ _ _ _ r' _ _ _ (kan_ok_pi_body _ _ _ _ _ _ _ _ _ HG H)) as Hbody.
  exact (T_conv _ _ _ _ _ Hbody (ty_eq_pi_body _ _ _ _ _ _ _ _ _ HG H)).
Qed.

Theorem has_ty_com_pi phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  has_ty phi Gamma (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)).
Proof.
  intros HG H; pose proof (has_ty_pi_body _ _ _ _ _ _ _ _ _ HG H) as Hbody.
  rewrite kan_ok_def in H; destruct H as (HP & _); pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  rewrite ty_dsubst1_pi in HPr |- *; apply wf_pi_inv in HPr as [HAr HBr].
  rewrite com_pi_def; apply T_lam; [exact HAr | exact HBr | exact Hbody].
Qed.

End ComPiSigmaTyping.
