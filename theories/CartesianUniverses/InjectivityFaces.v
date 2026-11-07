(** Injectivity of C4's Π, Σ and path types under cofibration
    hypotheses, face by face: two types equal under [φ] are equal at the
    unifier of each face of [φ] (FaceDecision.v), where Injectivity.v
    compares their parts, and parts equal on every face are equal under
    [φ]. A path type's line lives under the hypotheses shifted past its
    dimension, so it is compared on the faces of those, at the
    instances of the path types weakened by that dimension, the line
    read back by substituting each face's own value of the fresh
    dimension; its ends are compared on the faces of [φ]. Parts (e3a)
    and (e3b) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's Inversion.v (CartesianCircle),
    its [pi_inj] and [sigma_inj], and C3's Injectivity.v, whose
    [path_eq] states a path type's parts under hypotheses; both are
    proved there by inversion of type equality, here face by face from
    normalization by evaluation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import Presupposition FaceDecision Injectivity.
Import ListNotations.

(** * Π and Σ types *)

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

(** * Path types *)

(** The line, on the faces of the shifted hypotheses. *)
Theorem path_line_cof phi Gamma A a0 a1 B b0 b1 :
  ty_eq phi Gamma (TPath A a0 a1) (TPath B b0 b1) -> ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B.
Proof.
  intros E; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (wf_path_inv _ _ _ _ _ HP) as (HA & _), (wf_path_inv _ _ _ _ _ HP') as (HB & _).
  pose proof (ty_eq_dshift _ _ _ _ E) as Es.
  destruct (ty_eq_wf_ty _ _ _ _ Es) as [HPs HPs'].
  pose proof (proj1 (ty_eq_on_faces _ _ _ _ HPs HPs') Es) as F; rewrite Forall_forall in F.
  apply (ty_eq_on_faces _ _ _ _ HA HB); rewrite Forall_forall; intros C HC.
  specialize (F C HC); unfold face_ty in F |- *; destruct (solve dvar C) as [theta |]; [| exact I].
  unfold ty_dshift in F; rewrite !ty_dsubst_comp in F.
  destruct (path_inj _ _ _ _ _ _ _ F) as (EL & _).
  pose proof (ty_eq_dsubst1 [] _ _ _ (theta 0) EL) as EL'.
  unfold ty_dsubst1 in EL'; rewrite !ty_dsubst_dup_dscons in EL'.
  assert (Ht : forall n, dscons (theta 0) (fun m => dsubst dvar (dsubst theta (dshift m))) n = theta n)
    by (intros [| n]; [reflexivity | cbn; apply dsubst_id]).
  rewrite !(ty_dsubst_ext _ _ _ Ht) in EL'; exact EL'.
Qed.

(** An end, on the faces of the hypotheses. *)
Lemma path_end_cof phi Gamma A a0 a1 B b0 b1 r a b :
  ty_eq phi Gamma (TPath A a0 a1) (TPath B b0 b1) ->
  r = d0 /\ a = a0 /\ b = b0 \/ r = d1 /\ a = a1 /\ b = b1 ->
  tm_eq phi Gamma a b (ty_dsubst1 r A).
Proof.
  intros E Hr; destruct (ty_eq_wf_ty _ _ _ _ E) as [HP HP'].
  destruct (wf_path_inv _ _ _ _ _ HP) as (HA & Ha0 & Ha1), (wf_path_inv _ _ _ _ _ HP') as (HB & Hb0 & Hb1).
  pose proof (ty_eq_dsubst1 _ _ _ _ r (TE_sym _ _ _ _ (path_line_cof _ _ _ _ _ _ _ _ E))) as EL.
  assert (Ha : has_ty phi Gamma a (ty_dsubst1 r A))
    by (destruct Hr as [(-> & -> & _) | (-> & -> & _)]; assumption).
  assert (Hb : has_ty phi Gamma b (ty_dsubst1 r A))
    by (refine (T_conv _ _ _ (ty_dsubst1 r B) _ _ EL); destruct Hr as [(-> & _ & ->) | (-> & _ & ->)]; assumption).
  pose proof (proj1 (ty_eq_on_faces _ _ _ _ HP HP') E) as F; rewrite Forall_forall in F.
  apply (tm_eq_on_faces _ _ _ _ _ Ha Hb); rewrite Forall_forall; intros C HC.
  specialize (F C HC); unfold face_ty in F; unfold face_tm; destruct (solve dvar C) as [theta |]; [| exact I].
  destruct (path_inj _ _ _ _ _ _ _ F) as (_ & E0 & E1).
  unfold ty_dsubst1 in E0, E1 |- *; rewrite ty_dsubst_dup_dscons in E0, E1; rewrite ty_dsubst_dscons_comp.
  assert (Ht : forall r, dsubst theta r = r -> forall n,
    dscons r (fun m => dsubst dvar (theta m)) n = dscons (dsubst theta r) (fun m => dsubst theta (dvar m)) n)
    by (intros r0 Hr0 [| n]; cbn; [now rewrite Hr0 | apply dsubst_id]).
  destruct Hr as [(-> & -> & ->) | (-> & -> & ->)].
  - rewrite <- (ty_dsubst_ext _ _ _ (Ht d0 eq_refl)); exact E0.
  - rewrite <- (ty_dsubst_ext _ _ _ (Ht d1 eq_refl)); exact E1.
Qed.

Theorem path_inj_cof phi Gamma A a0 a1 B b0 b1 :
  ty_eq phi Gamma (TPath A a0 a1) (TPath B b0 b1) ->
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B /\ tm_eq phi Gamma a0 b0 (ty_dsubst1 d0 A) /\
  tm_eq phi Gamma a1 b1 (ty_dsubst1 d1 A).
Proof.
  intros E; split; [exact (path_line_cof _ _ _ _ _ _ _ _ E) |].
  split; apply (path_end_cof _ _ _ _ _ _ _ _ _ _ _ E); [left | right]; auto.
Qed.

(** * Examples *)

(** Under the hypothesis that the dimension [0] is [0], equal function
    types have equal domains. *)
Example pi_inj_face Gamma A B A' B' :
  ty_eq [ceq (dvar 0) d0] Gamma (TPi A B) (TPi A' B') -> ty_eq [ceq (dvar 0) d0] Gamma A A'.
Proof. intros E; exact (proj1 (pi_inj_cof _ _ _ _ _ _ E)). Qed.
