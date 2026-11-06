(** The typing of the right side of the cubical rows' Kan equation of
    path types, generic over the terms and the judgments: the [com]
    under [Λx] in [com_path] has the premises of a [com] when the left
    side does, and [com_path] has the type of the left side. As in
    [KanTyping.v], each lemma takes C1a's dimensions, substitutions and
    cofibrations, the row's syntax, judgments and definitions, and the
    rules and laws its proof uses as arguments, every one of them in the
    order of the section below, so that a row takes a lemma as [gen x]
    with a notation [gen] that supplies them. The rows' steps by
    computation on C1a's substitutions are C1a's pointwise laws here.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C4's [ComPathTyping.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), written for the equation of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.10 (p. 447). At the start of
    the composition the tube is the base: on [α] by the left side's
    agreement with its base, on [x = 0] and [x = 1] because the base is
    a path with the line's endpoints. At [x = 0] and [x = 1] the
    composition is its tube, so [com_path] has the endpoints of the left
    side's type.

    System: LibCubical. Layer: syntactic metatheory.
    Dependencies: Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section ComPathTyping.

(** C1a's dimension terms, substitutions, cofibrations, entailment,
    order and entailed unifiers. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (dup : (nat -> dim) -> nat -> dim) (dshift_dim : dim -> dim)
  (dins1 dswap : nat -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof) (csubst1 : dim -> cof -> cof)
  (ceq : dim -> dim -> cof) (cor : cof -> cof -> cof)
  (entails : list cof -> cof -> Prop)
  (cof_le : list cof -> list cof -> Prop)
  (entails_unifier : list cof -> (nat -> dim) -> Prop).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_dshift : ty -> ty) (tm_dshift : tm -> tm)
  (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty)
  (TPath : ty -> tm -> tm -> ty) (papp : tm -> dim -> tm) (plam : tm -> tm)
  (tsplit : cof -> tm -> cof -> tm -> tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (com_path : ty -> tm -> tm -> dim -> dim -> cof -> tm -> tm -> tm)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (com_path_cof : cof -> cof) (com_path_tube : tm -> tm -> cof -> tm -> tm)
  (com_path_base : tm -> tm).

(** C1a's computations and definitions, which the row proves by
    [eq_refl]. *)
Hypotheses
  (dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n)
  (dsubst_d0 : forall sigma, dsubst sigma d0 = d0)
  (dsubst_d1 : forall sigma, dsubst sigma d1 = d1)
  (dscons_0 : forall r sigma, dscons r sigma 0 = r)
  (dscons_S : forall r sigma n, dscons r sigma (S n) = sigma n)
  (cshift_def : forall a, cshift a = csubst dshift a)
  (cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi)
  (csubst1_def : forall r a, csubst1 r a = csubst (dscons r dvar) a)
  (csubst_ceq : forall sigma r s, csubst sigma (ceq r s) = ceq (dsubst sigma r) (dsubst sigma s))
  (csubst_cor : forall sigma a b, csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b))
  (cof_le_intro : forall psi phi,
    (forall c, In c phi -> entails psi c) -> cof_le psi phi).

(** C1a's laws, among them the pointwise laws of its substitutions. *)
Hypotheses
  (dsubst_shift_dim : forall e r, dsubst (dscons e dvar) (dshift_dim r) = r)
  (csubst1_shift : forall r a, csubst1 r (cshift a) = a)
  (map_csubst_id : forall phi, map (csubst dvar) phi = phi)
  (E_hyp : forall phi a, In a phi -> entails phi a)
  (entails_refl : forall phi r, entails phi (ceq r r))
  (E_or_l : forall phi a b, entails phi a -> entails phi (cor a b))
  (E_or_r : forall phi a b, entails phi b -> entails phi (cor a b))
  (unifier_pin0 : forall psi c,
    entails psi (ceq (dvar 0) c) -> entails_unifier psi (dscons c dshift))
  (dswap_dscons_shift : forall r n,
    dsubst (dscons (dshift_dim r) dvar) (dswap n) = dup (dscons r dvar) n)
  (dins1_dscons_shift : forall r n,
    dsubst (dscons (dshift_dim r) dvar) (dins1 n) = dsubst dshift (dscons r dvar n))
  (dvar0_dup_dshift : forall n, dsubst (dscons (dvar 0) dvar) (dup dshift n) = dvar n)
  (dup_dshift_dscons : forall c n,
    dsubst (dscons c dvar) (dup dshift n) = dscons c dshift n)
  (dshift_dscons : forall c n,
    dsubst dshift c = c -> dsubst dshift (dscons c dvar n) = dscons c dshift n)
  (dup_dscons_swap : forall c r n, dsubst (dscons c dvar) (dup (dscons r dvar) n)
    = dsubst (dscons r (dscons c dvar)) (dswap n))
  (dup_dscons2 : forall r c n,
    dsubst (dscons r dvar) (dup (dscons c dvar) n) = dscons r (dscons c dvar) n)
  (dins1_dscons2 : forall r c n,
    dscons r dvar n = dsubst (dscons r (dscons c dvar)) (dins1 n)).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
  (tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t)
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t)
  (dshift_ctx_def : forall Gamma, dshift_ctx Gamma = map ty_dshift Gamma)
  (ty_dsubst_path : forall sigma A a0 a1, ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1))
  (tm_dsubst_com : forall sigma A r r' a t b, tm_dsubst sigma (com A r r' a t b)
    = com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
        (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)))
  (com_path_cof_def : forall a,
    com_path_cof a = cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)))
  (cshift_com_path_cof : forall a, cshift (com_path_cof a)
    = cor (cshift (cshift a)) (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1)))
  (csubst1_com_path_cof : forall r a, csubst (dscons r dvar) (com_path_cof a)
    = cor (csubst (dscons r dvar) (cshift a)) (cor (ceq r d0) (ceq r d1)))
  (com_path_tube_dsubst1 : forall s a0 a1 a t,
    tm_dsubst1 s (com_path_tube a0 a1 a t)
    = tsplit (csubst1 s (cshift (cshift a)))
        (papp (tm_dsubst (dscons s dvar) (tm_dsubst dins1 t)) (dvar 0))
        (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1))
        (tsplit (ceq (dvar 0) d0) (tm_dsubst (dscons s dvar) (tm_dsubst dins1 a0))
           (ceq (dvar 0) d1) (tm_dsubst (dscons s dvar) (tm_dsubst dins1 a1))))
  (com_path_base_def : forall b, com_path_base b = papp (tm_dshift b) (dvar 0)).

(** The row's laws of substitution. *)
Hypotheses
  (ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
  (tm_dsubst_ext : forall t sigma tau,
    (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (dctx_id : forall Gamma, map (ty_dsubst dvar) Gamma = Gamma)
  (ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A))
  (ty_dsubst_id : forall A, ty_dsubst dvar A = A).

(** The row's rules, and the lemmas of its judgments that the proofs
    use, from its [DimStability.v], [KanSystems.v] and [KanTyping.v]. *)
Hypotheses
  (T_papp : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A))
  (T_plam : forall phi Gamma A t a0 a1,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1))
  (TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A)
  (E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A)
  (E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A))
  (wf_ty_dsubst1 : forall phi Gamma A r,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> wf_ty phi Gamma (ty_dsubst1 r A))
  (has_ty_dsubst1 : forall phi Gamma t A r,
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A))
  (has_ty_dshift : forall phi Gamma t A, has_ty phi Gamma t A ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift A))
  (tm_eq_dsubst : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A))
  (ty_eq_dsubst_conv : forall phi Gamma A sigma,
    wf_ty phi Gamma A -> entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A))
  (wf_ty_incl : forall phi psi Gamma A,
    wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A)
  (tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A)
  (wf_path_inv : forall phi Gamma A a0 a1, wf_ty phi Gamma (TPath A a0 a1) ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A))
  (split3_eq : forall psi Gamma al e A' D t' a0' a1',
    wf_ty psi Gamma A' -> ty_dsubst1 e D = A' ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d0) ->
      ty_eq psi' Gamma (ty_dsubst1 d0 D) A') ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d1) ->
      ty_eq psi' Gamma (ty_dsubst1 d1 D) A') ->
    has_ty (al :: psi) Gamma t' (TPath D a0' a1') ->
    has_ty psi Gamma a0' (ty_dsubst1 d0 D) -> has_ty psi Gamma a1' (ty_dsubst1 d1 D) ->
    forall b', has_ty psi Gamma b' (TPath D a0' a1') ->
    tm_eq (al :: psi) Gamma t' b' (TPath D a0' a1') ->
    tm_eq (cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
      (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
         (tsplit (ceq e d0) a0' (ceq e d1) a1')) (papp b' e) A')
  (has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (ctx_dsubst_shift2 : forall sigma rho phi Gamma,
    (forall n, sigma (S (S n)) = rho n) ->
    map (csubst sigma) (cshift_ctx (cshift_ctx phi)) = map (csubst rho) phi /\
    map (ty_dsubst sigma) (dshift_ctx (dshift_ctx Gamma)) = map (ty_dsubst rho) Gamma)
  (com_path_parts : forall A a0 a1 r r' a t b,
    com_path A a0 a1 r r' a t b
    = plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
              (com_path_cof a) (com_path_tube a0 a1 a t) (com_path_base b)))
  (com_path_tube_typed : forall phi Gamma A a0 a1 a t,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TPath A a0 a1) ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPath A a0 a1) ->
    wf_ty (cshift_ctx (cshift_ctx phi)) (dshift_ctx (dshift_ctx Gamma))
      (ty_dsubst dswap A) /\
    has_ty (cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
      (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (ty_dsubst dswap A) /\
    tm_eq (ceq (dvar 1) d0 :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
      (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 a0)
      (ty_dsubst dswap A) /\
    tm_eq (ceq (dvar 1) d1 :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
      (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 a1)
      (ty_dsubst dswap A)).

(** * The substitutions of the line *)

(** The line under [z] and [x] at [r] is the line under [x] at [r]. *)
Local Lemma line_at A r :
  ty_dsubst1 (dshift_dim r) (ty_dsubst dswap A) = ty_dsubst (dup (dscons r dvar)) A.
Proof.
  rewrite ty_dsubst1_def, ty_dsubst_comp; apply ty_dsubst_ext, dswap_dscons_shift.
Qed.

Local Lemma ty_dsubst1_fill A : ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A) = A.
Proof.
  rewrite ty_dsubst1_def, ty_dsubst_comp; etransitivity; [| apply ty_dsubst_id];
    apply ty_dsubst_ext, dvar0_dup_dshift.
Qed.

Local Lemma fill_at c B : ty_dsubst1 c (ty_dsubst (dup dshift) B) = ty_dsubst (dscons c dshift) B.
Proof. rewrite ty_dsubst1_def, ty_dsubst_comp; apply ty_dsubst_ext, dup_dshift_dscons. Qed.

(** A term under [z] and [x] at [r], weakened under [x]. *)
Local Lemma ins1_at r t :
  tm_dsubst (dscons (dshift_dim r) dvar) (tm_dsubst dins1 t) = tm_dshift (tm_dsubst1 r t).
Proof.
  rewrite tm_dshift_def, tm_dsubst1_def, !tm_dsubst_comp; apply tm_dsubst_ext, dins1_dscons_shift.
Qed.

(** The line at [r] and then at an endpoint [c], weakened. *)
Local Lemma line_end_at r c A : (forall sigma, dsubst sigma c = c) ->
  ty_dshift (ty_dsubst1 r (ty_dsubst1 c A))
  = ty_dsubst1 c (ty_dsubst (dup dshift) (ty_dsubst (dup (dscons r dvar)) A)).
Proof.
  intros Hc; rewrite fill_at, (ty_dsubst1_def r), ty_dsubst_dsubst1, Hc.
  rewrite ty_dshift_def, (ty_dsubst1_def c), ty_dsubst_comp.
  apply ty_dsubst_ext; intros n; apply dshift_dscons, Hc.
Qed.

(** The two-variable substitution [x ↦ c, z ↦ r'] in two steps. *)
Local Lemma ty_at2 r c B :
  ty_dsubst1 r (ty_dsubst (dup (dscons c dvar)) B) = ty_dsubst (dscons r (dscons c dvar)) B.
Proof. rewrite ty_dsubst1_def, ty_dsubst_comp; apply ty_dsubst_ext, dup_dscons2. Qed.

Local Lemma tm_at2 r c t :
  tm_dsubst1 r (tm_dsubst (dup (dscons c dvar)) t) = tm_dsubst (dscons r (dscons c dvar)) t.
Proof. rewrite tm_dsubst1_def, tm_dsubst_comp; apply tm_dsubst_ext, dup_dscons2. Qed.

Local Lemma line_end2 c r A :
  ty_dsubst1 c (ty_dsubst (dup (dscons r dvar)) A)
  = ty_dsubst1 r (ty_dsubst (dup (dscons c dvar)) (ty_dsubst dswap A)).
Proof.
  rewrite (ty_at2 r c), ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext, dup_dscons_swap.
Qed.

Local Lemma ins1_at2 r c t :
  tm_dsubst (dscons r dvar) t = tm_dsubst (dscons r (dscons c dvar)) (tm_dsubst dins1 t).
Proof. rewrite tm_dsubst_comp; apply tm_dsubst_ext, dins1_dscons2. Qed.

Local Lemma cshift_ctx_cons a phi : cshift_ctx (a :: phi) = cshift a :: cshift_ctx phi.
Proof. now rewrite !cshift_ctx_def. Qed.

Local Lemma map_csubst_dshift phi : map (csubst dshift) phi = cshift_ctx phi.
Proof. rewrite cshift_ctx_def; apply map_ext; intros a; now rewrite cshift_def. Qed.

Local Lemma map_ty_dsubst_dshift Gamma : map (ty_dsubst dshift) Gamma = dshift_ctx Gamma.
Proof. rewrite dshift_ctx_def; apply map_ext; intros A; now rewrite ty_dshift_def. Qed.

(** * The [com] under [Λx] *)

Theorem kan_ok_path_body phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A)
    (dshift_dim r) (dshift_dim r') (com_path_cof a)
    (com_path_tube a0 a1 a t) (com_path_base b).
Proof.
  rewrite !kan_ok_def; intros (HP & Ht & Hb & Htb).
  destruct (com_path_tube_typed _ _ _ _ _ _ _ HP Ht) as (HA' & HT & _).
  destruct (wf_path_inv _ _ _ _ _ HP) as (_ & Ha0 & Ha1).
  set (X := ty_dsubst (dup dshift) (ty_dsubst (dup (dscons r dvar)) A)).
  assert (E5 : ty_dsubst1 (dshift_dim r) (ty_dsubst dswap A) = ty_dsubst1 (dvar 0) X)
    by (subst X; now rewrite ty_dsubst1_fill, line_at).
  assert (EP : forall a0 a1, ty_dshift (ty_dsubst1 r (TPath A a0 a1))
      = TPath X (tm_dshift (tm_dsubst1 r a0)) (tm_dshift (tm_dsubst1 r a1)))
    by (intros; now rewrite ty_dshift_def, ty_dsubst1_def, !ty_dsubst_path, <- !tm_dsubst1_def,
          <- !tm_dshift_def).
  pose proof (has_ty_dshift _ _ _ _ Hb) as Hb1.
  rewrite <- cshift_ctx_cons in Ht.
  pose proof (has_ty_dshift _ _ _ _ (has_ty_dsubst1 (a :: phi) _ _ _ r Ht)) as Ht1.
  pose proof (has_ty_dshift _ _ _ _ (has_ty_dsubst1 _ _ _ _ r Ha0)) as Ha01.
  pose proof (has_ty_dshift _ _ _ _ (has_ty_dsubst1 _ _ _ _ r Ha1)) as Ha11.
  pose proof (tm_eq_dsubst _ _ _ _ _ Htb dshift) as Htb1.
  rewrite map_csubst_dshift, map_ty_dsubst_dshift, <- !tm_dshift_def, <- ty_dshift_def in Htb1.
  rewrite cshift_ctx_cons in Ht1, Htb1.
  rewrite EP in Hb1, Ht1, Htb1.
  rewrite (line_end_at r d0 A dsubst_d0) in Ha01; rewrite (line_end_at r d1 A dsubst_d1) in Ha11.
  fold X in Ha01, Ha11.
  split; [exact HA' |]; split; [exact HT |]; split.
  - rewrite E5, com_path_base_def; eapply T_papp; exact Hb1.
  - rewrite com_path_tube_dsubst1, csubst1_shift, !ins1_at, E5, com_path_base_def,
      com_path_cof_def.
    assert (HwX : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst1 (dvar 0) X))
      by (rewrite <- E5; now apply wf_ty_dsubst1).
    apply (split3_eq _ _ _ _ _ X); auto.
    + intros psi' Hi Hc; apply TE_sym.
      replace (ty_dsubst1 d0 X) with (ty_dsubst (dscons d0 dshift) (ty_dsubst1 (dvar 0) X))
        by (subst X; now rewrite ty_dsubst1_fill, fill_at).
      apply ty_eq_dsubst_conv; [eapply wf_ty_incl; [exact HwX | exact Hi] | now apply unifier_pin0].
    + intros psi' Hi Hc; apply TE_sym.
      replace (ty_dsubst1 d1 X) with (ty_dsubst (dscons d1 dshift) (ty_dsubst1 (dvar 0) X))
        by (subst X; now rewrite ty_dsubst1_fill, fill_at).
      apply ty_eq_dsubst_conv; [eapply wf_ty_incl; [exact HwX | exact Hi] | now apply unifier_pin0].
Qed.

(** * The type of [com_path] *)

(** At an endpoint [c] of [x], the composition under [Λx] is the
    endpoint of the line at [c], where its tube is. *)
Local Lemma com_path_end phi Gamma A a0 a1 r r' a t b c a' :
  (forall sigma, dsubst sigma c = c) -> entails phi (cor (ceq c d0) (ceq c d1)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma)
    (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r') (com_path_cof a)
       (com_path_tube a0 a1 a t) (com_path_base b))
    (ty_dsubst (dup (dscons r' dvar)) A) ->
  tm_eq (ceq (dvar 1) c :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
    (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 a')
    (ty_dsubst dswap A) ->
  tm_eq phi Gamma
    (tm_dsubst1 c (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r') (com_path_cof a)
       (com_path_tube a0 a1 a t) (com_path_base b)))
    (tm_dsubst (dscons r' dvar) a') (ty_dsubst1 c (ty_dsubst (dup (dscons r' dvar)) A)).
Proof.
  intros Hc Hor Hbody HE.
  assert (Hctx : map (csubst (dscons r' (dscons c dvar))) (cshift_ctx (cshift_ctx phi)) = phi /\
    map (ty_dsubst (dscons r' (dscons c dvar))) (dshift_ctx (dshift_ctx Gamma)) = Gamma).
  { destruct (ctx_dsubst_shift2 (dscons r' (dscons c dvar)) dvar phi Gamma
      (fun n => eq_trans (dscons_S _ _ _) (dscons_S _ _ _))) as [-> ->].
    split; [apply map_csubst_id | apply dctx_id]. }
  pose proof (tm_eq_dsubst _ _ _ _ _ HE (dscons r' (dscons c dvar))) as HE'.
  cbn [map] in HE'; destruct Hctx as [Hc0 Hg0]; rewrite Hc0, Hg0 in HE'.
  pose proof (has_ty_dsubst1 _ _ _ _ c Hbody) as Hb0.
  rewrite tm_dsubst1_def, tm_dsubst_com in Hb0 |- *.
  rewrite !dsubst_shift_dim in Hb0 |- *.
  rewrite line_end2 in Hb0 |- *.
  eapply E_trans; [apply E_com_tube; [exact Hb0 | rewrite csubst1_com_path_cof; now apply E_or_r] |].
  rewrite tm_at2, (ins1_at2 r' c a'), ty_at2.
  apply (tm_eq_cof_le _ _ _ _ _ _ HE'), cof_le_intro.
  intros c' [<- | [<- | Hin]].
  - rewrite csubst_ceq, dsubst_dvar, Hc, dscons_S, dscons_0; apply entails_refl.
  - rewrite cshift_com_path_cof, !csubst_cor, !csubst_ceq, dsubst_dvar, dsubst_d0, dsubst_d1,
      dscons_S, dscons_0; now apply E_or_r.
  - now apply E_hyp.
Qed.

Theorem has_ty_com_path phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  has_ty phi Gamma (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof.
  intros H; pose proof (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ H) as Hk.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as Hbody.
  rewrite kan_ok_def in Hk; pose proof (wf_ty_dsubst1 _ _ _ (dshift_dim r') (proj1 Hk)) as HL.
  rewrite kan_ok_def in H; destruct H as (HP & Ht & _ & _).
  destruct (com_path_tube_typed _ _ _ _ _ _ _ HP Ht) as (_ & _ & HE0 & HE1).
  rewrite com_path_parts, ty_dsubst1_def, ty_dsubst_path.
  rewrite line_at in Hbody, HL.
  apply T_plam; [exact HL | exact Hbody | |].
  - apply (com_path_end _ _ _ _ _ _ _ _ _ _ _ _ dsubst_d0); [now apply E_or_l, entails_refl
      | exact Hbody | exact HE0].
  - apply (com_path_end _ _ _ _ _ _ _ _ _ _ _ _ dsubst_d1); [now apply E_or_r, entails_refl
      | exact Hbody | exact HE1].
Qed.

End ComPathTyping.
