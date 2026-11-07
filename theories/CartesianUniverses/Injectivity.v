(** Injectivity of C4's Π, Σ and path types up to judgmental equality:
    equal Π or Σ types have equal domains and families, and equal path
    types equal lines and ends. Under no cofibration hypotheses this
    comes from normalization by evaluation, with no inversion of type
    equality, which C4 lacks (Inversion.v's header): a Π or Σ type reads
    as the former of its parts' readings, a path type as a path type
    whose line is its line's reading, and equal types read alike
    (NfOfNbe.v), so their parts read alike and are equal
    (Soundness.v's [ty_eq_normty]); a path type's ends are related by
    the completeness model at every pair of related environments, and
    so normalize alike. Under hypotheses, Π and Σ types are compared
    face by face (FaceDecision.v). Part (e3a) of C4's Dec
    (docs/plans/c4-dec.md), toward the completeness of its checker.

    Source: Written here, following C4-SNe's Injectivity.v
    (CartesianUniverses_SNe), its [path_inj], at C4's Π, Σ and path
    types, and C3's Inversion.v (CartesianCircle), its [pi_inj] and
    [sigma_inj], whose statements these are, proved there by inversion
    of type equality. Abel, Öhman and Vezzosi, Decidability of
    Conversion for Type Theory in Type Theory, Proc. ACM Program. Lang.
    2 (POPL), 2018, Article 23, published version, Theorem 3.25
    (Π-injectivity), p. 23:21, state [pi_inj] under no hypotheses and
    prove it from their logical relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition NfOfNbe Soundness NbeRbSigma
  NbeSemComplete NbeSemPath NbePathEnds GluingTieEval GluingParts FaceDecision.
Import ListNotations.

(** * Readings of type formers *)

(** The environment of a context extended by a type is that of the
    context extended by the variable reflected at the type, as a family
    under a binder reads it. *)
Lemma cenv_id_cons Gamma A :
  ceenv (ccons (cvar0 A (cenv_shift dvar (cenv_id Gamma)) (dcomp dvar dvar))
    (cenv_ren S (cenv_shift dvar (cenv_id Gamma)))) (cenv_id (A :: Gamma)).
Proof.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  assert (Et : ceenv (cenv_ren S (cenv_shift dvar (cenv_id Gamma))) (cenv_ctx Gamma S))
    by exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_dvar _ Gr)) (cenv_ctx_ren S Gamma (fun k => k))).
  intros [| k]; [| exact (Et k)]; unfold cvar0.
  eapply comp_eq_trans; [apply creflect_ext; [apply ceenv_ren, ceenv_shift_dvar, Gr | apply dcomp_id_l] |].
  eapply comp_eq_trans; [apply creflect_ext; [exact (cenv_ctx_ren S Gamma (fun k => k)) | apply seq_refl] |].
  intros m s; apply req_refl.
Qed.

Lemma nbety_pi Gamma A B NA NB : nbety Gamma A NA -> nbety (A :: Gamma) B NB ->
  nbety Gamma (TPi A B) (TPi NA NB).
Proof.
  intros HA HB; apply crbty_pi_of; [apply cereg_cenv_ctx | exact HA |].
  exact (crbty_ext _ _ _ _ _ _ (ceenv_sym _ _ (cenv_id_cons Gamma A)) (seq_sym _ _ (dcomp_id_l _)) HB).
Qed.

Lemma nbety_sigma Gamma A B NA NB : nbety Gamma A NA -> nbety (A :: Gamma) B NB ->
  nbety Gamma (TSigma A B) (TSigma NA NB).
Proof.
  intros HA HB; apply crbty_sigma_of; [apply cereg_cenv_ctx | exact HA |].
  exact (crbty_ext _ _ _ _ _ _ (ceenv_sym _ _ (cenv_id_cons Gamma A)) (seq_sym _ _ (dcomp_id_l _)) HB).
Qed.

(** A path type reads as a path type whose line is its line's reading. *)
Lemma nbety_line Gamma A a0 a1 N : wf_ty [] Gamma (TPath A a0 a1) ->
  nbety Gamma (TPath A a0 a1) N -> exists NA n0 n1, N = TPath NA n0 n1 /\ nbety (dshift_ctx Gamma) A NA.
Proof.
  intros HP R; destruct (crbty_path_inv _ _ _ _ _ _ R) as (NA & n0 & n1 & -> & RA).
  exists NA, n0, n1; split; [reflexivity |].
  destruct (wf_path_inv _ _ _ _ _ HP) as (HA & _).
  pose proof (cereg_shift dshift _ (cereg_cenv_ctx Gamma (fun k => k))) as Gs.
  assert (HA' : wf_ty [] (dctx dshift Gamma) A) by (rewrite dctx_dshift; exact HA).
  destruct (cteq_env_stage dshift Gamma A (wf_ty_wf_ctx _ _ _ HP) HA') as (l & D).
  destruct (cteq_crbty _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) Gs D) as (T & R1 & R2).
  rewrite <- dctx_dshift.
  assert (Q : seq (dscons (dvar 0) (dcomp dshift dvar)) dvar) by (intros [| k]; reflexivity).
  pose proof (crbty_ext _ _ _ _ _ _ (ceenv_refl _) Q RA) as RA'.
  rewrite (crbty_unique _ _ _ _ _ Gs R2 RA') in R1; exact R1.
Qed.

(** * Under no hypotheses *)

(** Domains and families that read alike are equal. *)
Lemma fam_eq_of Gamma A B A' B' NA NB :
  wf_ty [] Gamma A -> wf_ty [] (A :: Gamma) B -> wf_ty [] Gamma A' -> wf_ty [] (A' :: Gamma) B' ->
  nbety Gamma A NA -> nbety (A :: Gamma) B NB -> nbety Gamma A' NA -> nbety (A' :: Gamma) B' NB ->
  ty_eq [] Gamma A A' /\ ty_eq [] (A :: Gamma) B B'.
Proof.
  intros HA HB HA' HB' RA RB RA' RB'.
  assert (EA : ty_eq [] Gamma A A')
    by (apply ty_eq_normty; [exact HA | exact HA' | exists NA; exact (conj RA RA')]).
  split; [exact EA |].
  pose proof (wf_ty_wf_ctx _ _ _ HA) as HG.
  apply ty_eq_normty; [exact HB | exact (wf_ty_binder _ _ _ _ HG HA EA _ HB') |].
  exists NB; split; [exact RB |].
  refine (nbety_ctx _ _ _ _ _ HB' RB').
  apply cs_cons; [apply ctx_same_refl, HG | apply TE_sym, EA].
Qed.

Theorem pi_inj Gamma A B A' B' :
  ty_eq [] Gamma (TPi A B) (TPi A' B') -> ty_eq [] Gamma A A' /\ ty_eq [] (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (wf_pi_inv _ _ _ _ HP) as [HA HB], (wf_pi_inv _ _ _ _ HP') as [HA' HB'].
  destruct (nfty_of_normty _ _ HA) as (NA & RA & _), (nfty_of_normty _ _ HB) as (NB & RB & _).
  destruct (nfty_of_normty _ _ HA') as (NA' & RA' & _), (nfty_of_normty _ _ HB') as (NB' & RB' & _).
  pose proof (nbety_unique _ _ _ _ _ E (nbety_pi _ _ _ _ _ RA RB) (nbety_pi _ _ _ _ _ RA' RB')) as N.
  injection N as <- <-; exact (fam_eq_of _ _ _ _ _ _ _ HA HB HA' HB' RA RB RA' RB').
Qed.

Theorem sigma_inj Gamma A B A' B' :
  ty_eq [] Gamma (TSigma A B) (TSigma A' B') -> ty_eq [] Gamma A A' /\ ty_eq [] (A :: Gamma) B B'.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (wf_sigma_inv _ _ _ _ HP) as [HA HB], (wf_sigma_inv _ _ _ _ HP') as [HA' HB'].
  destruct (nfty_of_normty _ _ HA) as (NA & RA & _), (nfty_of_normty _ _ HB) as (NB & RB & _).
  destruct (nfty_of_normty _ _ HA') as (NA' & RA' & _), (nfty_of_normty _ _ HB') as (NB' & RB' & _).
  pose proof (nbety_unique _ _ _ _ _ E (nbety_sigma _ _ _ _ _ RA RB) (nbety_sigma _ _ _ _ _ RA' RB')) as N.
  injection N as <- <-; exact (fam_eq_of _ _ _ _ _ _ _ HA HB HA' HB' RA RB RA' RB').
Qed.

(** The ends of equal path types are related by the completeness model
    at every pair of related environments. *)
Lemma path_end_sem Gamma A a0 a1 B b0 b1 (b : bool) :
  ty_eq [] Gamma (TPath A a0 a1) (TPath B b0 b1) ->
  csem_tm_eq [] Gamma (tend b a0 a1) (tend b b0 b1) (ty_dsubst1 (dend b) A).
Proof.
  intros E; destruct (csem_ty_eq_of _ _ _ _ E) as (_ & l & H).
  destruct (wf_path_inv _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as (HA & _).
  split; [exact (csem_of_wf _ _ (wf_ty_dsubst1 _ _ _ (dend b) HA)) |].
  intros delta tau rho tau' rho' Hs Gr Gr' Hc.
  pose proof (cteq_path_end b _ _ _ _ _ _ _ _ _ _ _ Gr Gr' (H _ _ _ _ _ Hs Gr Gr' Hc)) as P.
  apply (cper_line_dsubst1 (dend b) A delta tau rho _ _ Gr).
  destruct b; exact P.
Qed.

Theorem path_inj Gamma A a0 a1 B b0 b1 :
  ty_eq [] Gamma (TPath A a0 a1) (TPath B b0 b1) ->
  ty_eq [] (dshift_ctx Gamma) A B /\ tm_eq [] Gamma a0 b0 (ty_dsubst1 d0 A) /\
  tm_eq [] Gamma a1 b1 (ty_dsubst1 d1 A).
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (nfty_of_normty _ _ HP) as (N & R & _), (nfty_of_normty _ _ HP') as (N' & R' & _).
  rewrite <- (nbety_unique _ _ _ _ _ E R R') in R'.
  destruct (nbety_line _ _ _ _ _ HP R) as (NA & n0 & n1 & -> & RA).
  destruct (nbety_line _ _ _ _ _ HP' R') as (NB & m0 & m1 & EN & RB); injection EN as <- _ _.
  destruct (wf_path_inv _ _ _ _ _ HP) as (HA & Ha0 & Ha1), (wf_path_inv _ _ _ _ _ HP') as (HB & Hb0 & Hb1).
  assert (EA : ty_eq [] (dshift_ctx Gamma) A B)
    by (apply ty_eq_normty; [exact HA | exact HB | exists NA; exact (conj RA RB)]).
  pose proof (TE_sym _ _ _ _ EA) as EA'.
  split; [exact EA | split].
  - apply (tm_eq_norm _ _ _ _ Ha0 (T_conv _ _ _ _ _ Hb0 (ty_eq_dsubst1 [] _ _ _ d0 EA'))).
    exact (csem_complete _ _ _ _ (path_end_sem _ _ _ _ _ _ _ false E)).
  - apply (tm_eq_norm _ _ _ _ Ha1 (T_conv _ _ _ _ _ Hb1 (ty_eq_dsubst1 [] _ _ _ d1 EA'))).
    exact (csem_complete _ _ _ _ (path_end_sem _ _ _ _ _ _ _ true E)).
Qed.

(** * Under hypotheses, face by face *)

Section Faces.

Variables (phi : list cof) (Gamma : list ty).

(** A family's equality on every face, read off its former's. *)
Lemma fam_eq_faces (K : ty -> ty -> ty) A B A' B' :
  (forall Gamma0 X Y X' Y', ty_eq [] Gamma0 (K X Y) (K X' Y') ->
     ty_eq [] Gamma0 X X' /\ ty_eq [] (X :: Gamma0) Y Y') ->
  (forall theta X Y, ty_dsubst theta (K X Y) = K (ty_dsubst theta X) (ty_dsubst theta Y)) ->
  (forall X Y, wf_ty phi Gamma (K X Y) -> wf_ty phi Gamma X /\ wf_ty phi (X :: Gamma) Y) ->
  ty_eq phi Gamma (K A B) (K A' B') -> ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  intros Inj Hd Inv E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (Inv _ _ HP) as [HA HB], (Inv _ _ HP') as [HA' HB'].
  pose proof (proj1 (ty_eq_on_faces _ _ _ _ HP HP') E) as F; rewrite Forall_forall in F.
  assert (Fc : forall C, In C (choices (map nf phi)) -> match solve dvar C with
    | Some theta => ty_eq [] (dctx theta Gamma) (ty_dsubst theta A) (ty_dsubst theta A') /\
        ty_eq [] (ty_dsubst theta A :: dctx theta Gamma) (ty_dsubst theta B) (ty_dsubst theta B')
    | None => True end).
  { intros C HC; specialize (F C HC); unfold face_ty in F.
    destruct (solve dvar C) as [theta |]; [| exact I].
    rewrite !Hd in F; exact (Inj _ _ _ _ _ F). }
  assert (EA : ty_eq phi Gamma A A').
  { apply (ty_eq_on_faces _ _ _ _ HA HA'); rewrite Forall_forall; intros C HC.
    specialize (Fc C HC); unfold face_ty; destruct (solve dvar C); [exact (proj1 Fc) | exact I]. }
  split; [exact EA |].
  pose proof (wf_ty_wf_ctx _ _ _ HA) as HG.
  apply (ty_eq_on_faces _ _ _ _ HB (wf_ty_binder _ _ _ _ HG HA EA _ HB')); rewrite Forall_forall.
  intros C HC; specialize (Fc C HC); unfold face_ty; destruct (solve dvar C); [exact (proj2 Fc) | exact I].
Qed.

Theorem pi_inj_cof A B A' B' :
  ty_eq phi Gamma (TPi A B) (TPi A' B') -> ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  apply fam_eq_faces; [exact pi_inj | reflexivity |].
  intros X Y; apply wf_pi_inv.
Qed.

Theorem sigma_inj_cof A B A' B' :
  ty_eq phi Gamma (TSigma A B) (TSigma A' B') -> ty_eq phi Gamma A A' /\ ty_eq phi (A :: Gamma) B B'.
Proof.
  apply fam_eq_faces; [exact sigma_inj | reflexivity |].
  intros X Y; apply wf_sigma_inv.
Qed.

End Faces.

(** * Examples *)

(** Function types from the booleans are equal only at equal codomains. *)
Example pi_bool_inj B B' :
  ty_eq [] [] (TPi TBool B) (TPi TBool B') -> ty_eq [] [TBool] B B'.
Proof. intros E; exact (proj2 (pi_inj _ _ _ _ _ E)). Qed.
