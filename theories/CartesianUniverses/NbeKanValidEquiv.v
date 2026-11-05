(** The validity at every substitution of dimensions ([ckv],
    NbeKanValid.v) of the type of proofs that a function between two
    decodings is an equivalence, [is_equiv (TEl x) (TEl y) f]
    (IdentityEquiv.v), in C4's completeness model (C4's Norm, part
    (n3d8h2c2c2), docs/plans/c4-norm.md). [ckv] at a Π, Σ or path type
    is that of its components with the equality of the whole; a
    decoding stays valid under weakening (NbeSemIdFiber.v's
    [cuniv_wk]), so a homotopy fiber of decodings is valid in every
    context it is weakened to, and so is a contractible type over it,
    whose components are that fiber weakened once and twice. NbeKanLineAll.v's [ckan_line_ckv_free]
    turns this validity into the Kan predicate along the line of
    [is_equiv] types that [coe_is_equiv] (ComU.v) coerces along.

    Source: Written here, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([Contractible], p. 442;
    [HFiber] and [isEquiv], p. 443), read in the completeness model of
    NbeSemJudg.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemEquiv,
    CartesianUniverses.NbeSemIdFiber, CartesianUniverses.NbeSemForm,
    CartesianUniverses.NbeSubst, CartesianUniverses.ComGlueLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.ContextLaws,
    CartesianUniverses.Equivalences, CartesianUniverses.IdentityEquiv,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeSemEquiv.
From Loquat.CartesianUniverses Require Import NbeSemIdFiber NbeSemForm NbeSubst ComGlueLaws SyntaxLaws
  ContextLaws Equivalences IdentityEquiv.
Import ListNotations.

(** * Builders *)

(** A Π, Σ or path type is valid with another of its former where
    their components are and the two are equal. *)
Lemma ckv_pi phi Gamma A A' B B' : csv phi Gamma (TPi A B) (TPi A' B') ->
  ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' -> ckv phi Gamma (TPi A B) (TPi A' B').
Proof. intros H HA HB; exact (conj H (conj HA HB)). Qed.

Lemma ckv_sigma phi Gamma A A' B B' : csv phi Gamma (TSigma A B) (TSigma A' B') ->
  ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' -> ckv phi Gamma (TSigma A B) (TSigma A' B').
Proof. intros H HA HB; exact (conj H (conj HA HB)). Qed.

Lemma ckv_path phi Gamma A A' a0 a0' a1 a1' : csv phi Gamma (TPath A a0 a1) (TPath A' a0' a1') ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' -> ckv phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof. intros H HA; exact (conj H HA). Qed.

(** * Weakening and a dimension *)

Lemma ckv_dshift phi Gamma A A' : ckv phi Gamma A A' ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift A').
Proof. intros H; pose proof (ckv_dsubst _ dshift _ _ _ H) as H1; rewrite dctx_dshift in H1; exact H1. Qed.

Lemma ckv_el_wk phi Gamma A t X' : csv phi Gamma A A -> ckv phi Gamma (TEl t) X' ->
  ckv phi (A :: Gamma) (TEl (tm_ren S t)) (ty_ren S X').
Proof. intros HA (H & Ht); exact (conj (csv_wk _ _ _ _ _ HA H) (cuniv_wk _ _ _ _ HA Ht)). Qed.

(** Terms equal at every substitution of dimensions, weakened. *)
Lemma cstv_wk phi Gamma A t t' X : csv phi Gamma A A ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t)
     (tm_dsubst zeta t') (ty_dsubst zeta X)) ->
  forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta (A :: Gamma)) (tm_dsubst zeta (tm_ren S t))
    (tm_dsubst zeta (tm_ren S t')) (ty_dsubst zeta (ty_ren S X)).
Proof.
  intros HA H zeta; cbn [map]; rewrite !tm_dsubst_ren, ty_dsubst_ren.
  exact (csem_tm_wk _ _ _ _ _ _ (HA zeta) (H zeta)).
Qed.

(** * Contractible types *)

(** The family of a Π or Σ type, by which the family of a type former
    under a substitution of dimensions is read off the former's law. *)
Definition ty_fam (A : ty) : ty := match A with TPi _ B | TSigma _ B => B | _ => A end.

(** A contractible type is valid where its type is, weakened once and
    twice, each given as the equal of the type renamed. *)
Lemma ckv_contractible phi Gamma X X' X1 X1' X2 X2' :
  ty_ren S X = X1 -> ty_ren S X' = X1' -> ty_ren S X1 = X2 -> ty_ren S X1' = X2' ->
  csv phi Gamma X X' -> ckv phi Gamma X X' -> ckv phi (X :: Gamma) X1 X1' ->
  ckv phi (X1 :: X :: Gamma) X2 X2' -> ckv phi Gamma (contractible X) (contractible X').
Proof.
  intros <- <- <- <- H K K1 K2.
  assert (C : csv phi Gamma (contractible X) (contractible X')).
  { intros zeta; rewrite !ty_dsubst_contractible; exact (csem_contractible _ _ _ _ (csv_dsubst _ _ _ _ _ H)). }
  unfold contractible in C |- *; apply ckv_sigma; [exact C | exact K |].
  apply ckv_pi; [| exact K1 |].
  - intros zeta; change (csem_ty_eq (map (csubst zeta) phi) (dctx zeta (X :: Gamma))
      (ty_fam (ty_dsubst zeta (contractible X))) (ty_fam (ty_dsubst zeta (contractible X')))).
    rewrite !ty_dsubst_contractible; exact (csem_contr_fam _ _ _ _ (csv_dsubst _ _ _ _ _ H)).
  - apply ckv_path; [| exact (ckv_dshift _ _ _ _ K2)].
    intros zeta; change (csem_ty_eq (map (csubst zeta) phi) (dctx zeta (ty_ren S X :: X :: Gamma))
      (ty_fam (ty_fam (ty_dsubst zeta (contractible X)))) (ty_fam (ty_fam (ty_dsubst zeta (contractible X'))))).
    cbn [map]; rewrite !ty_dsubst_contractible, ty_dsubst_ren.
    exact (csem_contr_path _ _ _ _ (csv_dsubst _ _ _ _ _ H)).
Qed.

(** * Homotopy fibers of decodings *)

(** [chf φ Γ x x' y y' f b]: the hypotheses at which the fiber of [f]
    over [b], from the decoding of [x] to that of [y], is valid with
    the fiber between [x']'s and [y']'s. *)
Definition chf (phi : list cof) (Gamma : list ty) (x x' y y' f b : tm) : Prop :=
  cuniv_tm phi Gamma x /\ cuniv_tm phi Gamma y /\
  csv phi Gamma (TEl x) (TEl x') /\ csv phi Gamma (TEl y) (TEl y') /\
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta f)
     (ty_dsubst zeta (TPi (TEl x) (ty_ren S (TEl y))))) /\
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta b)
     (ty_dsubst zeta (TEl y))).

Lemma cfun_wk phi Gamma A x y f : csv phi Gamma A A ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta f)
     (ty_dsubst zeta (TPi (TEl x) (ty_ren S (TEl y))))) ->
  forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta (A :: Gamma)) (tm_dsubst zeta (tm_ren S f))
    (ty_dsubst zeta (TPi (TEl (tm_ren S x)) (ty_ren S (TEl (tm_ren S y))))).
Proof.
  intros HA Hf zeta; pose proof (cstv_wk _ _ _ _ _ _ HA Hf zeta) as F; cbn [ty_ren] in F |- *.
  rewrite tm_ren_up_shift in F; exact F.
Qed.

Lemma chf_wk phi Gamma A x x' y y' f b : csv phi Gamma A A -> chf phi Gamma x x' y y' f b ->
  chf phi (A :: Gamma) (tm_ren S x) (tm_ren S x') (tm_ren S y) (tm_ren S y') (tm_ren S f) (tm_ren S b).
Proof.
  intros HA (Hx & Hy & HT & HB & Hf & Hb).
  split; [exact (cuniv_wk _ _ _ _ HA Hx) |]; split; [exact (cuniv_wk _ _ _ _ HA Hy) |].
  split; [exact (csv_wk _ _ _ _ _ HA HT) |]; split; [exact (csv_wk _ _ _ _ _ HA HB) |].
  exact (conj (cfun_wk _ _ _ _ _ _ HA Hf) (cstv_wk _ _ _ _ _ _ HA Hb)).
Qed.

Lemma ckv_hfiber phi Gamma x x' y y' f b : chf phi Gamma x x' y y' f b ->
  ckv phi Gamma (hfiber (TEl x) (TEl y) f b) (hfiber (TEl x') (TEl y') f b).
Proof.
  intros (Hx & Hy & HT & HB & Hf & Hb).
  assert (Hf' : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta f)
    (TPi (ty_dsubst zeta (TEl x)) (ty_ren S (ty_dsubst zeta (TEl y))))).
  { intros zeta; pose proof (Hf zeta) as F; cbn [ty_dsubst] in F |- *; rewrite ty_dsubst_ren in F; exact F. }
  assert (C : csv phi Gamma (hfiber (TEl x) (TEl y) f b) (hfiber (TEl x') (TEl y') f b)).
  { intros zeta; rewrite !ty_dsubst_hfiber.
    exact (csem_hfiber _ _ _ _ _ _ _ _ (csv_dsubst _ _ _ _ _ HT) (csv_dsubst _ _ _ _ _ HB) (Hf' zeta) (Hb zeta)). }
  unfold hfiber in C |- *; apply ckv_sigma; [exact C | exact (conj HT Hx) |].
  apply ckv_path; [| exact (ckv_dshift _ _ _ _ (ckv_el_wk _ _ _ _ _ (csv_wf_l _ _ _ _ HT) (conj HB Hy)))].
  intros zeta; change (csem_ty_eq (map (csubst zeta) phi) (dctx zeta (TEl x :: Gamma))
    (ty_fam (ty_dsubst zeta (hfiber (TEl x) (TEl y) f b))) (ty_fam (ty_dsubst zeta (hfiber (TEl x') (TEl y') f b)))).
  rewrite !ty_dsubst_hfiber.
  exact (csem_hfiber_fam _ _ _ _ _ _ _ _ (csv_dsubst _ _ _ _ _ HT) (csv_dsubst _ _ _ _ _ HB) (Hf' zeta) (Hb zeta)).
Qed.

Lemma ckv_contr_hfiber phi Gamma x x' y y' f b : chf phi Gamma x x' y y' f b ->
  ckv phi Gamma (contractible (hfiber (TEl x) (TEl y) f b)) (contractible (hfiber (TEl x') (TEl y') f b)).
Proof.
  intros H; pose proof (ckv_hfiber _ _ _ _ _ _ _ _ H) as K.
  pose proof (csv_wf_l _ _ _ _ (ckv_csv _ _ _ _ K)) as W.
  pose proof (ckv_hfiber _ _ _ _ _ _ _ _ (chf_wk _ _ _ _ _ _ _ _ _ W H)) as K1.
  pose proof (csv_wf_l _ _ _ _ (ckv_csv _ _ _ _ K1)) as W1.
  pose proof (ckv_hfiber _ _ _ _ _ _ _ _ (chf_wk _ _ _ _ _ _ _ _ _ W1 (chf_wk _ _ _ _ _ _ _ _ _ W H))) as K2.
  exact (ckv_contractible _ _ _ _ _ _ _ _ (ty_ren_hfiber _ _ _ _ _) (ty_ren_hfiber _ _ _ _ _)
    (ty_ren_hfiber _ _ _ _ _) (ty_ren_hfiber _ _ _ _ _) (ckv_csv _ _ _ _ K) K K1 K2).
Qed.

(** * Proofs that a function is an equivalence *)

(** [is_equiv] over two decodings and a function between them is valid
    with [is_equiv] over two decodings equal to them and the same
    function. *)
Theorem ckv_is_equiv phi Gamma x x' y y' f :
  cuniv_tm phi Gamma x -> cuniv_tm phi Gamma y ->
  csv phi Gamma (TEl x) (TEl x') -> csv phi Gamma (TEl y) (TEl y') ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta f)
     (ty_dsubst zeta (TPi (TEl x) (ty_ren S (TEl y))))) ->
  ckv phi Gamma (is_equiv (TEl x) (TEl y) f) (is_equiv (TEl x') (TEl y') f).
Proof.
  intros Hx Hy HT HB Hf; pose proof (csv_wf_l _ _ _ _ HB) as W.
  assert (H : chf phi (TEl y :: Gamma) (tm_ren S x) (tm_ren S x') (tm_ren S y) (tm_ren S y') (tm_ren S f) (var 0)).
  { split; [exact (cuniv_wk _ _ _ _ W Hx) |]; split; [exact (cuniv_wk _ _ _ _ W Hy) |].
    split; [exact (csv_wk _ _ _ _ _ W HT) |]; split; [exact (csv_wk _ _ _ _ _ W HB) |].
    split; [exact (cfun_wk _ _ _ _ _ _ W Hf) |].
    intros zeta; cbn [map tm_dsubst ty_dsubst]; rewrite tm_dsubst_ren.
    apply csem_var; [exact (csem_ctx_cons _ _ _ (proj1 (W zeta)) (W zeta)) | apply in_here]. }
  pose proof (ckv_contr_hfiber _ _ _ _ _ _ _ _ H) as K.
  apply ckv_pi; [| exact (conj HB Hy) | exact K].
  apply csv_pi; [exact HB | exact (ckv_csv _ _ _ _ K)].
Qed.
