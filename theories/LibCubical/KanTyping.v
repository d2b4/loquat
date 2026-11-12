(** The premises of the cubical rows' Kan operation and the parts of the
    Kan equation of path types, generic over the terms and the
    judgments: the premises of [com] give its typing and are stable
    under substitution of dimensions; contexts under binders of
    dimensions under a substitution; and the typing of the line and the
    tube of the [com] under [Λx] in [com_path], which is an endpoint
    where [x] is one. As in [KanSystems.v], each lemma takes C1a's
    dimensions, substitutions and cofibrations, the row's syntax,
    judgments and definitions, and the rules and laws its proof uses as
    arguments, every one of them in the order of the section below, so
    that a row takes a lemma as [gen x] with a notation [gen] that
    supplies them. The row's definitions are arguments given by their
    equations, which the row proves by [eq_refl], as are C1a's
    computations on its substitutions.

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1b's to C4's [KanTyping.v] (CartesianPaths,
    CartesianPiSigma, CartesianGlue, CartesianCircle,
    CartesianUniverses), written for the equation of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.10 (p. 447), written there
    without premises: by the paper's convention (§2.5, p. 441) it has
    typing premises for each meta-variable, which make both sides typed,
    where the rows' rule takes the typing of its left side only, so the
    typing of the right side's parts is proved here.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section KanTyping.

(** C1a's dimension terms, substitutions, cofibrations, entailment and
    entailed unifiers. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dshift : nat -> dim)
  (dup : (nat -> dim) -> nat -> dim) (dins1 dswap : nat -> dim)
  (dpin1 : dim -> nat -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof)
  (ceq : dim -> dim -> cof) (cor : cof -> cof -> cof)
  (entails : list cof -> cof -> Prop)
  (entails_unifier : list cof -> (nat -> dim) -> Prop).

(** The row's syntax, operations, judgments and definitions. *)
Variables (ty tm : Type)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (ty_dshift : ty -> ty) (ty_dsubst1 : dim -> ty -> ty)
  (tm_dsubst1 : dim -> tm -> tm) (dshift_ctx : list ty -> list ty)
  (TPath : ty -> tm -> tm -> ty) (papp : tm -> dim -> tm)
  (tsplit : cof -> tm -> cof -> tm -> tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (ty_eq : list cof -> list ty -> ty -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (com_path_cof : cof -> cof) (com_path_tube : tm -> tm -> cof -> tm -> tm).

(** C1a's computations and definitions, which the row proves by
    [eq_refl]. *)
Hypotheses
  (dshift_def : forall n, dshift n = dvar (S n))
  (dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n)
  (dsubst_d0 : forall sigma, dsubst sigma d0 = d0)
  (dsubst_d1 : forall sigma, dsubst sigma d1 = d1)
  (dins1_S : forall n, dins1 (S n) = dvar (S (S n)))
  (dswap_SS : forall n, dswap (S (S n)) = dvar (S (S n)))
  (cshift_def : forall a, cshift a = csubst dshift a)
  (cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi).

(** C1a's laws. *)
Hypotheses
  (csubst_ext : forall sigma tau a,
    (forall n, sigma n = tau n) -> csubst sigma a = csubst tau a)
  (csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a)
  (map_csubst_id : forall phi, map (csubst dvar) phi = phi)
  (csubst_up_shift : forall sigma a,
    csubst (dup sigma) (cshift a) = cshift (csubst sigma a))
  (cshift_ctx_dsubst : forall sigma phi,
    cshift_ctx (map (csubst sigma) phi) = map (csubst (dup sigma)) (cshift_ctx phi))
  (dins1_dswap : forall n, dsubst (dscons (dvar 1) dvar) (dup dins1 n) = dswap n)
  (dins1_dpin1 : forall c n,
    dsubst (dscons c dvar) (dup dins1 n) = dsubst (dpin1 c) (dswap n))
  (unifier_pin1 : forall psi c,
    entails psi (ceq (dvar 1) c) -> entails_unifier psi (dpin1 c)).

(** The row's definitions and computations, which it proves by
    [eq_refl]. *)
Hypotheses
  (ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A)
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (dshift_ctx_def : forall Gamma, dshift_ctx Gamma = map ty_dshift Gamma)
  (ty_dsubst_path : forall sigma A a0 a1, ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1))
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)))
  (cshift_com_path_cof : forall a, cshift (com_path_cof a)
    = cor (cshift (cshift a)) (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1)))
  (com_path_tube_def : forall a0 a1 a t, com_path_tube a0 a1 a t
    = tsplit (cshift (cshift a)) (papp (tm_dsubst dins1 t) (dvar 1))
        (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
        (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0)
           (ceq (dvar 1) d1) (tm_dsubst dins1 a1))).

(** The row's laws of substitution. *)
Hypotheses
  (ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (dctx_id : forall Gamma, map (ty_dsubst dvar) Gamma = Gamma)
  (dshift_ctx_dsubst : forall sigma Gamma,
    dshift_ctx (map (ty_dsubst sigma) Gamma) = map (ty_dsubst (dup sigma)) (dshift_ctx Gamma))
  (ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A))
  (tm_dsubst_dsubst1 : forall sigma r t,
    tm_dsubst sigma (tm_dsubst1 r t) = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t)).

(** The row's rules and the lemmas of its judgments that the proofs
    use, [split3_typed] and [split3_ends] from [KanSystems.v]. *)
Hypotheses
  (wf_ty_dsubst : forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
    wf_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A))
  (has_ty_dsubst : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (tm_dsubst sigma t) (ty_dsubst sigma A))
  (tm_eq_dsubst : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A))
  (T_com : forall phi Gamma A r r' a t b,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A)
  (ty_eq_dsubst_conv : forall phi Gamma A sigma,
    wf_ty phi Gamma A -> entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A))
  (wf_ty_incl : forall phi psi Gamma A,
    wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A)
  (wf_path_inv : forall phi Gamma A a0 a1, wf_ty phi Gamma (TPath A a0 a1) ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A))
  (split3_typed : forall psi Gamma al e A' D t' a0' a1',
    wf_ty psi Gamma A' -> ty_dsubst1 e D = A' ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d0) ->
      ty_eq psi' Gamma (ty_dsubst1 d0 D) A') ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d1) ->
      ty_eq psi' Gamma (ty_dsubst1 d1 D) A') ->
    has_ty (al :: psi) Gamma t' (TPath D a0' a1') ->
    has_ty psi Gamma a0' (ty_dsubst1 d0 D) -> has_ty psi Gamma a1' (ty_dsubst1 d1 D) ->
    has_ty (cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
      (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
         (tsplit (ceq e d0) a0' (ceq e d1) a1')) A')
  (split3_ends : forall psi Gamma al e A' D t' a0' a1',
    wf_ty psi Gamma A' -> ty_dsubst1 e D = A' ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d0) ->
      ty_eq psi' Gamma (ty_dsubst1 d0 D) A') ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d1) ->
      ty_eq psi' Gamma (ty_dsubst1 d1 D) A') ->
    has_ty (al :: psi) Gamma t' (TPath D a0' a1') ->
    has_ty psi Gamma a0' (ty_dsubst1 d0 D) -> has_ty psi Gamma a1' (ty_dsubst1 d1 D) ->
    tm_eq (ceq e d0 :: cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
      (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
         (tsplit (ceq e d0) a0' (ceq e d1) a1')) a0' A' /\
    tm_eq (ceq e d1 :: cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
      (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
         (tsplit (ceq e d0) a0' (ceq e d1) a1')) a1' A').

(** A substitution after the shift reads the next index. *)
Local Lemma dsubst_dshift sigma n : dsubst sigma (dshift n) = sigma (S n).
Proof. now rewrite dshift_def, dsubst_dvar. Qed.

(** * The premises of the Kan operation *)

Lemma has_ty_kan phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof. rewrite kan_ok_def; intros (HA & Ht & Hb & Htb); now apply T_com. Qed.

Lemma kan_ok_dsubst sigma phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  kan_ok (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
    (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
    (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  rewrite !kan_ok_def; intros (HA & Ht & Hb & Htb).
  pose proof (wf_ty_dsubst _ _ _ HA (dup sigma)) as HA'.
  pose proof (has_ty_dsubst _ _ _ _ Ht (dup sigma)) as Ht'.
  pose proof (has_ty_dsubst _ _ _ _ Hb sigma) as Hb'.
  pose proof (tm_eq_dsubst _ _ _ _ _ Htb sigma) as Htb'.
  cbn [map] in HA', Ht', Hb', Htb'.
  rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in HA', Ht'.
  rewrite ty_dsubst_dsubst1 in Hb', Htb'; rewrite tm_dsubst_dsubst1 in Htb'.
  rewrite csubst_up_shift in Ht'.
  repeat split; assumption.
Qed.

(** * Substitutions of dimensions *)

Lemma ctx_dsubst_shift1 sigma rho phi Gamma :
  (forall n, sigma (S n) = rho n) ->
  map (csubst sigma) (cshift_ctx phi) = map (csubst rho) phi /\
  map (ty_dsubst sigma) (dshift_ctx Gamma) = map (ty_dsubst rho) Gamma.
Proof.
  intros H; rewrite cshift_ctx_def, dshift_ctx_def, !map_map.
  split; apply map_ext; intros c;
    [rewrite cshift_def, csubst_comp; apply csubst_ext
    | rewrite ty_dshift_def, ty_dsubst_comp; apply ty_dsubst_ext];
    intros n; rewrite dsubst_dshift; apply H.
Qed.

Lemma ctx_dsubst_shift2 sigma rho phi Gamma :
  (forall n, sigma (S (S n)) = rho n) ->
  map (csubst sigma) (cshift_ctx (cshift_ctx phi)) = map (csubst rho) phi /\
  map (ty_dsubst sigma) (dshift_ctx (dshift_ctx Gamma)) = map (ty_dsubst rho) Gamma.
Proof.
  intros H; rewrite !cshift_ctx_def, !dshift_ctx_def, !map_map.
  split; apply map_ext; intros c;
    [rewrite !cshift_def, !csubst_comp; apply csubst_ext
    | rewrite !ty_dshift_def, !ty_dsubst_comp; apply ty_dsubst_ext];
    intros n; rewrite dsubst_dshift; cbv beta; rewrite dsubst_dshift; apply H.
Qed.

(** The contexts under two binders of dimensions are fixed by a
    substitution that fixes the indices from 2 on. *)
Lemma ctx_dsubst_fix2 sigma phi Gamma :
  (forall n, sigma (S (S n)) = dvar (S (S n))) ->
  map (csubst sigma) (cshift_ctx (cshift_ctx phi)) = cshift_ctx (cshift_ctx phi) /\
  map (ty_dsubst sigma) (dshift_ctx (dshift_ctx Gamma))
  = dshift_ctx (dshift_ctx Gamma).
Proof.
  intros H.
  destruct (ctx_dsubst_shift2 sigma (fun n => dvar (S (S n))) phi Gamma H) as [-> ->].
  destruct (ctx_dsubst_shift2 dvar (fun n => dvar (S (S n))) phi Gamma
    (fun n => eq_refl)) as [<- <-].
  split; [apply map_csubst_id | apply dctx_id].
Qed.

(** * Typing the tube *)

Lemma ctx_dsubst_ins1 phi Gamma :
  map (csubst dins1) (cshift_ctx phi) = cshift_ctx (cshift_ctx phi) /\
  map (ty_dsubst dins1) (dshift_ctx Gamma) = dshift_ctx (dshift_ctx Gamma).
Proof.
  destruct (ctx_dsubst_shift1 dins1 (fun n => dvar (S (S n))) phi Gamma dins1_S)
    as [-> ->].
  destruct (ctx_dsubst_shift2 dvar (fun n => dvar (S (S n))) phi Gamma
    (fun n => eq_refl)) as [<- <-].
  split; [apply map_csubst_id | apply dctx_id].
Qed.

(** Where [x] is an endpoint [c], the type of the endpoint at [c],
    under [z] and [x], is the line [A']. *)
Lemma ty_eq_com_path_end phi Gamma A psi c :
  wf_ty (cshift_ctx (cshift_ctx phi)) (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst dswap A) ->
  incl (cshift_ctx (cshift_ctx phi)) psi -> entails psi (ceq (dvar 1) c) ->
  ty_eq psi (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst1 c (ty_dsubst (dup dins1) A))
    (ty_dsubst dswap A).
Proof.
  intros HA Hi Hc; apply TE_sym.
  replace (ty_dsubst1 c (ty_dsubst (dup dins1) A)) with (ty_dsubst (dpin1 c) (ty_dsubst dswap A))
    by (rewrite ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext; intros n;
        symmetry; apply dins1_dpin1).
  apply ty_eq_dsubst_conv; [eapply wf_ty_incl; [exact HA | exact Hi] | now apply unifier_pin1].
Qed.

(** The parts of [com_path] that its line and tube give, under [z] and
    [x]: the line [A'], and the tube, which is an endpoint where [x] is
    one. *)
Lemma com_path_tube_typed phi Gamma A a0 a1 a t :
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
    (ty_dsubst dswap A).
Proof.
  intros HP Ht; destruct (wf_path_inv _ _ _ _ _ HP) as (HA & Ha0 & Ha1).
  destruct (ctx_dsubst_fix2 dswap phi Gamma dswap_SS) as [Hsw1 Hsw2].
  destruct (ctx_dsubst_ins1 phi Gamma) as [Hin1 Hin2].
  pose proof (wf_ty_dsubst _ _ _ HA dswap) as HA'.
  pose proof (has_ty_dsubst _ _ _ _ Ht dins1) as Ht'.
  pose proof (has_ty_dsubst _ _ _ _ Ha0 dins1) as Ha0'.
  pose proof (has_ty_dsubst _ _ _ _ Ha1 dins1) as Ha1'.
  rewrite Hsw1, Hsw2 in HA'; cbn [map] in Ht'; rewrite ty_dsubst_path in Ht'.
  rewrite Hin1, Hin2 in Ht', Ha0', Ha1'.
  rewrite ty_dsubst_dsubst1, dsubst_d0 in Ha0'; rewrite ty_dsubst_dsubst1, dsubst_d1 in Ha1'.
  assert (Hc : csubst dins1 (cshift a) = cshift (cshift a))
    by (rewrite !cshift_def, !csubst_comp; apply csubst_ext; intros n;
        now rewrite !dsubst_dshift, dins1_S, dshift_def).
  rewrite Hc in Ht'; split; [exact HA' |].
  pose proof (fun psi c => ty_eq_com_path_end phi Gamma A psi c HA') as Hpin.
  assert (HD : ty_dsubst1 (dvar 1) (ty_dsubst (dup dins1) A) = ty_dsubst dswap A)
    by (rewrite ty_dsubst1_def, ty_dsubst_comp; apply ty_dsubst_ext, dins1_dswap).
  pose proof (fun psi => Hpin psi d0) as H0; pose proof (fun psi => Hpin psi d1) as H1.
  pose proof (split3_typed _ _ _ _ _ _ _ _ _ HA' HD H0 H1 Ht' Ha0' Ha1') as HT.
  pose proof (split3_ends _ _ _ _ _ _ _ _ _ HA' HD H0 H1 Ht' Ha0' Ha1') as [HE0 HE1].
  rewrite cshift_com_path_cof, com_path_tube_def; repeat split; assumption.
Qed.

End KanTyping.
