(** Computability of the Kan operation at path types for open terms,
    given it at smaller types, generic over the terms, the judgments and
    the computability of the cubical rows' fundamental lemma of open
    terms: [com] is [com_path], whose applications to a dimension are
    [com]s in the line of the path type, with the tube of the left side
    applied on [α] and the endpoints on [x = 0] and [x = 1]. As in
    [OpenInstances.v], each lemma takes C1a's dimensions and
    cofibrations, the row's syntax, judgments and computability, and the
    rules and lemmas its proof uses as arguments, every one of them in
    the order of the section below, so that a row takes a lemma as
    [gen x] with a notation [gen] that supplies them. The row's
    definitions of [ocomp_on], [kan_comp] and [kan_ok], and its
    computations of substitution through path types, [com], the tube and
    the base of [com_path], are hypotheses that it proves by [eq_refl].

    Source: Written here, for the shared cubical library; the statements
    and proofs are those of C1c's to C3's [OpenKanPath.v]
    (CartesianPiSigma, CartesianGlue, CartesianCircle), written after
    C1b's [OpenKan.v] (CartesianPaths) and Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), here its
    case Pa-C (p. 26). Its [kan_comp_path] states the first conclusion
    of Theorem 4.19 (1), the composition computable, from any [r] to any
    [r'] where the theorem's goes from [i0] to [i1]; the second, the
    composition forced equal to its reduct, is not stated.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
Import ListNotations.

(** Every lemma takes all of the section's variables, in their order. *)
#[local] Set Default Proof Using "All".

Section OpenKanPath.

(** C1a's dimension terms and substitutions, cofibrations, their
    substitution, entailment and order. *)
Variables (dim cof : Type) (dvar : nat -> dim) (d0 d1 : dim)
  (dsubst : (nat -> dim) -> dim -> dim)
  (dscons : dim -> (nat -> dim) -> nat -> dim) (dup : (nat -> dim) -> nat -> dim)
  (dshift_dim : dim -> dim) (dins1 dswap : nat -> dim)
  (csubst : (nat -> dim) -> cof -> cof) (cshift : cof -> cof)
  (cshift_ctx : list cof -> list cof)
  (ceq : dim -> dim -> cof) (cor : cof -> cof -> cof)
  (entails : list cof -> cof -> Prop) (cof_le : list cof -> list cof -> Prop).

(** The row's syntax, operations, judgments, computability and
    definitions. *)
Variables (ty tm : Type) (TPath : ty -> tm -> tm -> ty)
  (papp : tm -> dim -> tm) (plam : tm -> tm) (tsplit : cof -> tm -> cof -> tm -> tm)
  (com : ty -> dim -> dim -> cof -> tm -> tm -> tm)
  (com_path : ty -> tm -> tm -> dim -> dim -> cof -> tm -> tm -> tm)
  (ty_dsubst : (nat -> dim) -> ty -> ty) (tm_dsubst : (nat -> dim) -> tm -> tm)
  (tm_dshift : tm -> tm) (ty_dsubst1 : dim -> ty -> ty) (tm_dsubst1 : dim -> tm -> tm)
  (dshift_ctx : list ty -> list ty) (ty_size : ty -> nat)
  (wf_ctx : list cof -> list ty -> Prop)
  (wf_ty : list cof -> list ty -> ty -> Prop)
  (has_ty : list cof -> list ty -> tm -> ty -> Prop)
  (tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop)
  (kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop)
  (ocompty : list ty -> ty -> Prop) (ocomp : list ty -> ty -> tm -> Prop)
  (ocomp_on : cof -> list ty -> ty -> tm -> Prop) (kan_comp : ty -> Prop)
  (com_path_cof : cof -> cof) (com_path_tube : tm -> tm -> cof -> tm -> tm)
  (com_path_base : tm -> tm).

(** The row's contexts under a substitution of dimensions. *)
Local Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** C1a's and the row's definitions and computations, which the row
    proves by [eq_refl]. *)
Hypotheses
  (dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n)
  (dsubst_d0 : forall sigma, dsubst sigma d0 = d0)
  (dsubst_d1 : forall sigma, dsubst sigma d1 = d1)
  (csubst_ceq : forall sigma r s, csubst sigma (ceq r s) = ceq (dsubst sigma r) (dsubst sigma s))
  (cshift_ctx_nil : cshift_ctx [] = [])
  (csubst_cshift_com_path_cof : forall theta a, csubst theta (cshift (com_path_cof a))
    = cor (csubst theta (cshift (cshift a))) (cor (ceq (theta 1) d0) (ceq (theta 1) d1)))
  (ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A)
  (tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t)
  (ty_size_path : forall B a0 a1, ty_size (TPath B a0 a1) = S (ty_size B))
  (ty_dsubst_path : forall sigma A a0 a1, ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1))
  (tm_dsubst_com : forall sigma A r r' a t b, tm_dsubst sigma (com A r r' a t b)
    = com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
        (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
  (tm_dsubst_com_path_tube : forall theta a0 a1 a t,
    tm_dsubst theta (com_path_tube a0 a1 a t)
    = tsplit (csubst theta (cshift (cshift a)))
        (papp (tm_dsubst theta (tm_dsubst dins1 t)) (theta 1))
        (csubst theta (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1)))
        (tsplit (csubst theta (ceq (dvar 1) d0)) (tm_dsubst theta (tm_dsubst dins1 a0))
           (csubst theta (ceq (dvar 1) d1)) (tm_dsubst theta (tm_dsubst dins1 a1))))
  (com_path_base_dsubst1 : forall s b,
    tm_dsubst (dscons s dvar) (com_path_base b) = papp (tm_dsubst1 s (tm_dshift b)) s)
  (kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
    (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
     has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
     has_ty phi Gamma b (ty_dsubst1 r A) /\
     tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)))
  (ocomp_on_def : forall a Gamma A t, ocomp_on a Gamma A t =
    (forall rho, entails [] (csubst rho a) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho t)))
  (kan_comp_def : forall A, kan_comp A =
    (forall Gamma r r' a t b,
     wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
     ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
     ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b))).

(** C1a's laws, among them the pointwise laws of its substitutions that
    its [KanPathSubst.v] proves for this file. *)
Hypotheses
  (csubst_up_shift : forall sigma a, csubst (dup sigma) (cshift a) = cshift (csubst sigma a))
  (dsubst_shift_dim : forall e r, dsubst (dscons e dvar) (dshift_dim r) = r)
  (entails_nil_or : forall a b, entails [] (cor a b) -> entails [] a \/ entails [] b)
  (entails_nil_eq : forall r s, entails [] (ceq r s) -> r = s)
  (cof_le_intro : forall psi phi,
    (forall c, In c phi -> entails psi c) -> cof_le psi phi)
  (dswap_ins1 : forall theta n,
    dscons (theta 1) (fun m => dsubst theta (dins1 m)) n = dsubst theta (dswap n))
  (dup_ins1_dswap : forall theta n,
    dsubst (dscons (theta 1) dvar) (dup (fun m => dsubst theta (dins1 m)) n)
    = dsubst theta (dswap n))
  (dscons_ins1_dswap : forall theta e n,
    theta 1 = e -> (forall sigma, dsubst sigma e = e) ->
    dsubst theta (dswap n) = dsubst (fun m => dsubst theta (dins1 m)) (dscons e dvar n))
  (cshift_ins1 : forall theta a,
    csubst (fun n => dsubst theta (dins1 n)) (cshift a) = csubst theta (cshift (cshift a)))
  (dup_dup_dscons : forall rho s r n,
    dsubst (fun m => dsubst (dscons s dvar) (dup (dscons (dsubst rho r) dvar) m))
      (dup (dup rho) n)
    = dsubst (dscons s rho) (dup (dscons r dvar) n))
  (dup_dup_dswap : forall rho s e n,
    dsubst (fun m => dsubst (fun k => dsubst (dscons e dvar) (dup (dscons s dvar) k)) (dswap m))
      (dup (dup rho) n)
    = dsubst (fun m => dsubst (dscons s dvar) (dup (dscons e dvar) m)) (dup (dup rho) n))
  (dscons_shift_dup_dswap : forall rho s n,
    dscons (dshift_dim s) (dup rho) n
    = dsubst (fun m => dsubst (dup (dscons s dvar)) (dswap m)) (dup (dup rho) n)).

(** The row's laws of substitution and of the parts of [com_path]. *)
Hypotheses
  (ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A)
  (ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A)
  (tm_dsubst_comp : forall t sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t)
  (dctx_id : forall Gamma, dctx dvar Gamma = Gamma)
  (tm_dsubst_id : forall t, tm_dsubst dvar t = t)
  (dctx_dscons_dshift : forall r rho Gamma, dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma)
  (dshift_ctx_dsubst : forall sigma Gamma,
    dshift_ctx (dctx sigma Gamma) = dctx (dup sigma) (dshift_ctx Gamma))
  (dctx_ins1 : forall theta Gamma,
    dctx (fun n => dsubst theta (dins1 n)) (dshift_ctx Gamma)
    = dctx theta (dshift_ctx (dshift_ctx Gamma)))
  (tm_dsubst1_shift : forall r t, tm_dsubst1 r (tm_dshift t) = t)
  (ty_size_dsubst : forall sigma A, ty_size (ty_dsubst sigma A) = ty_size A)
  (tm_dsubst_com_path : forall sigma A a0 a1 r r' a t b,
    tm_dsubst sigma (com_path A a0 a1 r r' a t b)
    = com_path (ty_dsubst (dup (dup sigma)) A) (tm_dsubst (dup sigma) a0)
        (tm_dsubst (dup sigma) a1) (dsubst sigma r) (dsubst sigma r') (csubst sigma a)
        (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
  (com_path_parts : forall A a0 a1 r r' a t b,
    com_path A a0 a1 r r' a t b
    = plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r') (com_path_cof a)
              (com_path_tube a0 a1 a t) (com_path_base b))).

(** The row's rules and the lemmas of its judgments that the proofs
    use. *)
Hypotheses
  (T_papp : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A))
  (E_sym : forall phi Gamma t u A, tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A)
  (E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    tm_eq phi Gamma (tsplit a t b u) t A)
  (E_path_beta : forall phi Gamma A a0 a1 t r,
    has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    tm_eq phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A))
  (E_com_path : forall phi Gamma A a0 a1 r r' a t b,
    has_ty phi Gamma (com (TPath A a0 a1) r r' a t b) (ty_dsubst1 r' (TPath A a0 a1)) ->
    tm_eq phi Gamma (com (TPath A a0 a1) r r' a t b) (com_path A a0 a1 r r' a t b)
      (ty_dsubst1 r' (TPath A a0 a1)))
  (has_ty_kan : forall phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b -> has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A))
  (has_ty_com_path : forall phi Gamma A a0 a1 r r' a t b,
    kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
    has_ty phi Gamma (com_path A a0 a1 r r' a t b) (ty_dsubst1 r' (TPath A a0 a1)))
  (kan_ok_dsubst : forall sigma phi Gamma A r r' a t b,
    kan_ok phi Gamma A r r' a t b ->
    kan_ok (map (csubst sigma) phi) (dctx sigma Gamma) (ty_dsubst (dup sigma) A)
      (dsubst sigma r) (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t)
      (tm_dsubst sigma b))
  (kan_ok_path_body : forall phi Gamma A a0 a1 r r' a t b,
    kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
    kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A) (dshift_dim r)
      (dshift_dim r') (com_path_cof a) (com_path_tube a0 a1 a t) (com_path_base b))
  (com_path_tube_typed : forall phi Gamma A a0 a1 a t,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TPath A a0 a1) ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPath A a0 a1) ->
    wf_ty (cshift_ctx (cshift_ctx phi)) (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst dswap A) /\
    has_ty (cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
      (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (ty_dsubst dswap A) /\
    tm_eq (ceq (dvar 1) d0 :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
      (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 a0)
      (ty_dsubst dswap A) /\
    tm_eq (ceq (dvar 1) d1 :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
      (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 a1)
      (ty_dsubst dswap A))
  (has_ty_cof_cut : forall phi a Gamma t A,
    entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A)
  (tm_eq_cof_le : forall phi psi Gamma t u A,
    tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A)
  (has_ty_dsubst_cof : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A))
  (tm_eq_dsubst_cof : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
      (ty_dsubst sigma A))
  (wf_ctx_dsubst : forall sigma Gamma, wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma)).

(** The row's computability at path types and the lemmas of it that
    the proofs use. *)
Hypotheses
  (ocompty_path : forall Gamma B a0 a1, ocompty Gamma (TPath B a0 a1) <->
    wf_ctx [] Gamma /\ wf_ty [] Gamma (TPath B a0 a1) /\
    (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
    ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1)
  (ocomp_path : forall Gamma B a0 a1 u, ocomp Gamma (TPath B a0 a1) u <->
    has_ty [] Gamma u (TPath B a0 a1) /\
    (forall rho r,
      ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r)))
  (ocompty_dsubst : forall sigma Gamma A,
    ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A))
  (ocomp_dsubst : forall sigma Gamma A u,
    ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u))
  (ocomp_on_dsubst : forall a Gamma A t sigma,
    ocomp_on a Gamma A t ->
    ocomp_on (csubst sigma a) (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma t))
  (ocomp_tm_eq : forall Gamma A u v,
    ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
    ocomp Gamma A v).

(** * The tube of [com_path] *)

Lemma com_path_tube_ocomp Gamma B a0 a1 a t :
  wf_ty [] (dshift_ctx Gamma) (TPath B a0 a1) ->
  has_ty [cshift a] (dshift_ctx Gamma) t (TPath B a0 a1) ->
  ocompty (dshift_ctx Gamma) (TPath B a0 a1) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TPath B a0 a1) t ->
  ocomp_on (cshift (com_path_cof a)) (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst dswap B)
    (com_path_tube a0 a1 a t).
Proof.
  intros HP Ht HPc Hton; rewrite ocomp_on_def in Hton; rewrite ocomp_on_def; intros theta Hth.
  rewrite ocompty_path in HPc; destruct HPc as (_ & _ & HcB & Hc0 & Hc1).
  pose proof (com_path_tube_typed [] Gamma B a0 a1 a t) as Htt; rewrite !cshift_ctx_nil in Htt.
  destruct (Htt HP Ht) as (_ & HT & HE0 & HE1); clear Htt.
  pose proof (has_ty_dsubst_cof _ _ _ _ HT theta) as HT'.
  cbn [map] in HT'; apply (has_ty_cof_cut _ _ _ _ _ Hth) in HT'.
  assert (Hcut : forall c u v C, entails [] (csubst theta c) ->
    tm_eq [c; cshift (com_path_cof a)] (dshift_ctx (dshift_ctx Gamma)) u v C ->
    tm_eq [] (dctx theta (dshift_ctx (dshift_ctx Gamma)))
      (tm_dsubst theta u) (tm_dsubst theta v) (ty_dsubst theta C)).
  { intros c u v C Hc H.
    pose proof (tm_eq_dsubst_cof _ _ _ _ _ H theta) as H'.
    apply (tm_eq_cof_le _ _ _ _ _ _ H'), cof_le_intro.
    intros c' [<- | [<- | []]]; assumption. }
  clear HT HP.
  rewrite csubst_cshift_com_path_cof in Hth.
  set (nu := fun n => dsubst theta (dins1 n)).
  assert (Hty : ocompty (dctx theta (dshift_ctx (dshift_ctx Gamma)))
                  (ty_dsubst theta (ty_dsubst dswap B))).
  { specialize (HcB nu (theta 1)); unfold nu in HcB; rewrite dctx_ins1 in HcB.
    replace (ty_dsubst theta (ty_dsubst dswap B)) with (ty_dsubst (dscons (theta 1) nu) B);
      [exact HcB |].
    rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros n; apply dswap_ins1. }
  destruct (entails_nil_or _ _ Hth) as [Ha | H01];
    [| destruct (entails_nil_or _ _ H01) as [H0 | H1]].
  - (* On [α], the tube of the left side applied to [x]. *)
    rewrite tm_dsubst_com_path_tube in HT' |- *.
    eapply ocomp_tm_eq; [exact Hty | | apply E_sym, E_split_l; [exact HT' | exact Ha] | exact HT'].
    pose proof (Hton nu ltac:(unfold nu; rewrite cshift_ins1; exact Ha)) as Hn.
    rewrite ty_dsubst_path, ocomp_path in Hn.
    destruct Hn as [_ Hn]; specialize (Hn dvar (theta 1)); rewrite tm_dsubst_id, dctx_id in Hn.
    unfold nu in Hn; rewrite dctx_ins1 in Hn.
    rewrite tm_dsubst_comp; fold nu.
    replace (ty_dsubst theta (ty_dsubst dswap B))
      with (ty_dsubst (dscons (theta 1) dvar) (ty_dsubst (dup nu) B)); [exact Hn |].
    rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros n; apply dup_ins1_dswap.
  - (* On [x = 0], the endpoint [a0]. *)
    assert (H0' : entails [] (csubst theta (ceq (dvar 1) d0)))
      by (rewrite csubst_ceq, dsubst_dvar, dsubst_d0; exact H0).
    pose proof (Hcut (ceq (dvar 1) d0) _ _ _ H0' HE0) as Hq.
    pose proof (entails_nil_eq _ _ H0) as Heq.
    pose proof (ocomp_dsubst nu _ _ _ Hc0) as Hn; unfold nu in Hn; rewrite dctx_ins1 in Hn.
    fold nu in Hn.
    replace (ty_dsubst nu (ty_dsubst1 d0 B)) with (ty_dsubst theta (ty_dsubst dswap B)) in Hn.
    2: { rewrite ty_dsubst1_def; unfold nu; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
         intros n; apply dscons_ins1_dswap; [exact Heq | exact dsubst_d0]. }
    rewrite tm_dsubst_comp in Hq; fold nu in Hq.
    eapply ocomp_tm_eq; [exact Hty | exact Hn | apply E_sym, Hq |].
    exact HT'.
  - (* On [x = 1], the endpoint [a1]. *)
    assert (H1' : entails [] (csubst theta (ceq (dvar 1) d1)))
      by (rewrite csubst_ceq, dsubst_dvar, dsubst_d1; exact H1).
    pose proof (Hcut (ceq (dvar 1) d1) _ _ _ H1' HE1) as Hq.
    pose proof (entails_nil_eq _ _ H1) as Heq.
    pose proof (ocomp_dsubst nu _ _ _ Hc1) as Hn; unfold nu in Hn; rewrite dctx_ins1 in Hn.
    fold nu in Hn.
    replace (ty_dsubst nu (ty_dsubst1 d1 B)) with (ty_dsubst theta (ty_dsubst dswap B)) in Hn.
    2: { rewrite ty_dsubst1_def; unfold nu; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
         intros n; apply dscons_ins1_dswap; [exact Heq | exact dsubst_d1]. }
    rewrite tm_dsubst_comp in Hq; fold nu in Hq.
    eapply ocomp_tm_eq; [exact Hty | exact Hn | apply E_sym, Hq |].
    exact HT'.
Qed.

(** * [com] at a path type *)

Theorem kan_comp_path B a0 a1 :
  (forall A, ty_size A < ty_size (TPath B a0 a1) -> kan_comp A) -> kan_comp (TPath B a0 a1).
Proof.
  intros IH; rewrite kan_comp_def; intros Gamma r r' a t b HG HK HtyA Hton Hb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  (* A path type: [com] is [com_path], whose applications are [com]s
     in the line. *)
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ HK) as Hcp0.
  rewrite ty_dsubst1_def, ty_dsubst_path in Hcp0.
  pose proof (ocompty_dsubst (dscons r' dvar) _ _ HtyA) as HtyR.
  rewrite dctx_dscons_dshift, dctx_id, <- ty_dsubst1_def in HtyR.
  apply ocomp_tm_eq with (com_path B a0 a1 r r' a t b);
    [exact HtyR | | apply E_sym, E_com_path, Hcom | exact Hcom].
  rewrite ty_dsubst1_def, ty_dsubst_path; apply ocomp_path; split; [exact Hcp0 |].
  intros rho s.
  rewrite tm_dsubst_com_path, com_path_parts.
  pose proof (kan_ok_dsubst rho _ _ _ _ _ _ _ _ HK) as Kr; cbn [map] in Kr.
  rewrite ty_dsubst_path in Kr.
  pose proof (has_ty_com_path _ _ _ _ _ _ _ _ _ _ Kr) as Hcp.
  rewrite ty_dsubst1_def, ty_dsubst_path, com_path_parts in Hcp.
  pose proof (E_path_beta _ _ _ _ _ _ s Hcp) as Hbeta.
  replace (ty_dsubst (dscons s rho) (ty_dsubst (dup (dscons r' dvar)) B))
    with (ty_dsubst1 s (ty_dsubst (dup (dscons (dsubst rho r') dvar))
            (ty_dsubst (dup (dup rho)) B))).
  2: { rewrite ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext; intros n;
       apply dup_dup_dscons. }
  pose proof (T_papp _ _ _ _ _ _ s Hcp) as Hps.
  pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hr1; rewrite <- dshift_ctx_dsubst in Hr1.
  pose proof (ocompty_dsubst (dscons (dsubst rho r') dvar) _ _ Hr1) as Hr2.
  rewrite dctx_dscons_dshift, dctx_id, !ty_dsubst_path in Hr2.
  rewrite ocompty_path in Hr2; destruct Hr2 as (_ & _ & HX & _).
  specialize (HX dvar s); rewrite dctx_id, <- ty_dsubst1_def in HX.
  eapply ocomp_tm_eq; [exact HX | | apply E_sym, Hbeta | exact Hps].
  clear Hbeta Hcp Hcom Hps Hcp0 HX Hr1 HtyR.
  pose proof (kan_ok_dsubst (dscons s dvar) _ _ _ _ _ _ _ _
    (kan_ok_path_body _ _ _ _ _ _ _ _ _ _ Kr)) as Kb.
  rewrite cshift_ctx_nil in Kb; cbn [map] in Kb; rewrite dctx_dscons_dshift, dctx_id in Kb.
  rewrite tm_dsubst1_def, tm_dsubst_com.
  replace (ty_dsubst1 s (ty_dsubst (dup (dscons (dsubst rho r') dvar))
             (ty_dsubst (dup (dup rho)) B)))
    with (ty_dsubst1 (dsubst (dscons s dvar) (dshift_dim (dsubst rho r')))
            (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B)))).
  2: { rewrite dsubst_shift_dim, !ty_dsubst1_def, !ty_dsubst_comp;
       apply ty_dsubst_ext; intros n; apply dup_dup_dswap. }
  assert (Hsz : ty_size (ty_dsubst (dup (dscons s dvar))
      (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B))) < ty_size (TPath B a0 a1))
    by (rewrite !ty_size_dsubst, ty_size_path; lia).
  pose proof (IH _ Hsz) as IHB; rewrite kan_comp_def in IHB.
  apply IHB; [apply wf_ctx_dsubst, HG | exact Kb | | |].
  + (* The line, an instance of the path type's line. *)
    pose proof HtyA as HP; rewrite ocompty_path in HP; destruct HP as (_ & _ & HB & _).
    specialize (HB (dup rho) (dshift_dim s)); rewrite <- dshift_ctx_dsubst in HB.
    replace (ty_dsubst (dup (dscons s dvar)) (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B)))
      with (ty_dsubst (dscons (dshift_dim s) (dup rho)) B); [exact HB |].
    rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros n; apply dscons_shift_dup_dswap.
  + (* The tube, case by case. *)
    assert (Hctx : dshift_ctx (dctx rho Gamma)
        = dctx (dup (dscons s dvar)) (dshift_ctx (dshift_ctx (dctx rho Gamma))))
      by (rewrite <- dshift_ctx_dsubst, dctx_dscons_dshift, dctx_id; reflexivity).
    rewrite Hctx, <- csubst_up_shift; apply ocomp_on_dsubst.
    pose proof (ocomp_on_dsubst _ _ _ _ (dup rho) Hton) as Hr.
    rewrite csubst_up_shift, <- dshift_ctx_dsubst, ty_dsubst_path in Hr.
    pose proof (ocompty_dsubst (dup rho) _ _ HtyA) as Hty.
    rewrite <- dshift_ctx_dsubst, ty_dsubst_path in Hty.
    rewrite kan_ok_def, cshift_ctx_nil in Kr.
    apply com_path_tube_ocomp; [exact (proj1 Kr) | exact (proj1 (proj2 Kr)) | exact Hty | exact Hr].
  + (* The base, an application of the base. *)
    rewrite com_path_base_dsubst1, tm_dsubst1_shift, dsubst_shift_dim.
    rewrite ty_dsubst1_def, ty_dsubst_path, ocomp_path in Hb.
    destruct Hb as [_ Hb]; specialize (Hb rho s).
    replace (ty_dsubst1 (dsubst rho r) (ty_dsubst (dup (dscons s dvar))
               (ty_dsubst dswap (ty_dsubst (dup (dup rho)) B))))
      with (ty_dsubst (dscons s rho) (ty_dsubst (dup (dscons r dvar)) B)); [exact Hb |].
    rewrite ty_dsubst1_def, !ty_dsubst_comp; apply ty_dsubst_ext; intros n.
    etransitivity; [symmetry; apply dup_dup_dscons | symmetry; apply dup_dup_dswap].
Qed.

End OpenKanPath.
