(** The premises of C1b's Kan operation and the parts of the Kan
    equation of path types: the premises of [com] as one predicate,
    stable under substitution of dimensions; the cofibration, tube and
    base of the [com] under [Λx] in [com_path]; and the typing of the
    line and the tube, which is an endpoint where [x] is one.

    Source: Written here, for the equation of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.10 (p. 447), which states
    it with the typing of its left side only.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.KanSystems, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianPaths Require Export KanSystems.
Import ListNotations.

(** * The premises of the Kan operation *)

(** [kan_ok φ Γ A r r' α t b]: the premises of [T_com], by which
    [com A r r' α t b] has type [A⟨r'/z⟩]. *)
Definition kan_ok (phi : list cof) (Gamma : list ty) (A : ty) (r r' : dim)
  (a : cof) (t b : tm) : Prop :=
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
  has_ty phi Gamma b (ty_dsubst1 r A) /\
  tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A).

Lemma has_ty_kan phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof. intros (HA & Ht & Hb & Htb); now apply T_com. Qed.

Lemma kan_ok_dsubst sigma phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  kan_ok (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
    (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
    (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
Proof.
  intros (HA & Ht & Hb & Htb).
  pose proof (proj1 (proj2 judg_dsubst) _ _ _ HA (dup sigma)) as HA'.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ht (dup sigma)) as Ht'.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hb sigma) as Hb'.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Htb sigma) as Htb'.
  cbn [map] in *; rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in HA', Ht'.
  rewrite ty_dsubst_dsubst1 in Hb', Htb'; rewrite tm_dsubst_dsubst1 in Htb'.
  rewrite csubst_up_shift in Ht'.
  repeat split; assumption.
Qed.

(** * Substitutions of dimensions *)

(** Prove an equation between two substitutions of dimensions in one
    type or term, pointwise. *)
Ltac dext :=
  unfold ty_dsubst1, tm_dsubst1, ty_dshift, tm_dshift;
  rewrite ?ty_dsubst_comp, ?tm_dsubst_comp;
  first [apply ty_dsubst_ext | apply tm_dsubst_ext];
  intros [|[|?]]; cbn; rewrite ?dsubst_comp; try reflexivity;
  first [apply dsubst_ext; intros [|?]; reflexivity
        | etransitivity; [symmetry; apply dsubst_id | apply dsubst_ext; intros [|?]; reflexivity]
        | etransitivity; [| apply dsubst_id]; apply dsubst_ext; intros [|?]; reflexivity].

(** Give index 1 the value [c], and fix the others. *)
Definition dpin1 (c : dim) (n : nat) : dim :=
  match n with 1 => c | n => dvar n end.

Lemma unifier_pin1 psi c :
  entails psi (ceq (dvar 1) c) -> entails_unifier psi (dpin1 c).
Proof.
  intros H [|[|k]]; simpl; [apply Entailment.E_refl | exact H | apply Entailment.E_refl].
Qed.

Lemma unifier_pin0 psi c :
  entails psi (ceq (dvar 0) c) -> entails_unifier psi (dscons c dshift).
Proof. intros H [|k]; simpl; [exact H | apply Entailment.E_refl]. Qed.

Lemma ctx_dsubst_shift1 sigma rho phi Gamma :
  (forall n, sigma (S n) = rho n) ->
  map (csubst sigma) (cshift_ctx phi) = map (csubst rho) phi /\
  map (ty_dsubst sigma) (dshift_ctx Gamma) = map (ty_dsubst rho) Gamma.
Proof.
  intros H; unfold cshift_ctx, dshift_ctx, cshift, ty_dshift; rewrite !map_map.
  split; apply map_ext; intros c;
    [rewrite csubst_comp; apply csubst_ext | rewrite ty_dsubst_comp; apply ty_dsubst_ext];
    intros n; apply H.
Qed.

Lemma ctx_dsubst_shift2 sigma rho phi Gamma :
  (forall n, sigma (S (S n)) = rho n) ->
  map (csubst sigma) (cshift_ctx (cshift_ctx phi)) = map (csubst rho) phi /\
  map (ty_dsubst sigma) (dshift_ctx (dshift_ctx Gamma)) = map (ty_dsubst rho) Gamma.
Proof.
  intros H; unfold cshift_ctx, dshift_ctx, cshift, ty_dshift; rewrite !map_map.
  split; apply map_ext; intros c;
    [rewrite !csubst_comp; apply csubst_ext | rewrite !ty_dsubst_comp; apply ty_dsubst_ext];
    intros n; apply H.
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
  split; [rewrite <- (map_id (cshift_ctx _)) at 2 | rewrite <- (map_id (dshift_ctx _)) at 2];
    apply map_ext; [apply csubst_id | apply ty_dsubst_id].
Qed.

(** * The parts of [com_path] *)

(** The cofibration, tube and base of the [com] under [Λx] in
    [com_path]. *)
Definition com_path_cof (a : cof) : cof :=
  cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)).

Definition com_path_tube (a0 a1 : tm) (a : cof) (t : tm) : tm :=
  tsplit (cshift (cshift a)) (papp (tm_dsubst dins1 t) (dvar 1))
    (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
    (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0)
       (ceq (dvar 1) d1) (tm_dsubst dins1 a1)).

Definition com_path_base (b : tm) : tm := papp (tm_dshift b) (dvar 0).

Lemma com_path_parts A a0 a1 r r' a t b :
  com_path A a0 a1 r r' a t b
  = plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
            (com_path_cof a) (com_path_tube a0 a1 a t) (com_path_base b)).
Proof. reflexivity. Qed.

(** * Typing the tube *)

Lemma ctx_dsubst_ins1 phi Gamma :
  map (csubst dins1) (cshift_ctx phi) = cshift_ctx (cshift_ctx phi) /\
  map (ty_dsubst dins1) (dshift_ctx Gamma) = dshift_ctx (dshift_ctx Gamma).
Proof.
  destruct (ctx_dsubst_shift1 dins1 (fun n => dvar (S (S n))) phi Gamma
    (fun n => eq_refl)) as [-> ->].
  destruct (ctx_dsubst_shift2 dvar (fun n => dvar (S (S n))) phi Gamma
    (fun n => eq_refl)) as [<- <-].
  split; (erewrite map_ext; [apply map_id | intros; first [apply csubst_id | apply ty_dsubst_id]]).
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
  destruct (ctx_dsubst_fix2 dswap phi Gamma (fun n => eq_refl)) as [Hsw1 Hsw2].
  destruct (ctx_dsubst_ins1 phi Gamma) as [Hin1 Hin2].
  pose proof (proj1 (proj2 judg_dsubst) _ _ _ HA dswap) as HA'.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ht dins1) as Ht'.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ha0 dins1) as Ha0'.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Ha1 dins1) as Ha1'.
  rewrite Hsw1, Hsw2 in HA'; cbn [map ty_dsubst] in Ht'.
  rewrite Hin1, Hin2 in Ht', Ha0', Ha1'.
  rewrite ty_dsubst_dsubst1 in Ha0', Ha1'; cbn [dsubst] in Ha0', Ha1'.
  assert (Hc : csubst dins1 (cshift a) = cshift (cshift a))
    by (unfold cshift; rewrite !csubst_comp; now apply csubst_ext).
  rewrite Hc in Ht'; split; [exact HA' |].
  assert (E3 : forall c, ty_dsubst (dpin1 c) (ty_dsubst dswap A)
    = ty_dsubst1 c (ty_dsubst (dup dins1) A)) by (intros c; dext).
  assert (Hpin : forall psi c, incl (cshift_ctx (cshift_ctx phi)) psi ->
    entails psi (ceq (dvar 1) c) ->
    ty_eq psi (dshift_ctx (dshift_ctx Gamma)) (ty_dsubst1 c (ty_dsubst (dup dins1) A))
      (ty_dsubst dswap A)).
  { intros psi c Hi Hc'; apply TE_sym; rewrite <- E3; apply ty_eq_dsubst_conv;
      [eapply wf_ty_incl; [exact HA' | exact Hi] | now apply unifier_pin1]. }
  assert (HD : ty_dsubst1 (dvar 1) (ty_dsubst (dup dins1) A) = ty_dsubst dswap A) by dext.
  pose proof (fun psi => Hpin psi d0) as H0; pose proof (fun psi => Hpin psi d1) as H1.
  pose proof (split3_typed _ _ _ _ _ _ _ _ _ HA' HD H0 H1 Ht' Ha0' Ha1') as HT.
  pose proof (split3_ends _ _ _ _ _ _ _ _ _ HA' HD H0 H1 Ht' Ha0' Ha1') as [HE0 HE1].
  repeat split; assumption.
Qed.
