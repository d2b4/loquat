(** The equations of a composition at a sum in C5, for its gluing (part
    (n5d5c6b) of C5's Norm, docs/plans/c5-norm.md): a composition at
    [TSum A B] whose base is an injection [tinj bp b0] and whose tube is,
    at every consistent clause of its cofibration's canonical form, an
    injection on the same side, equals that injection of the composition
    at the side's part ([com_sum_inj], by [E_com_inl] and [E_com_inr]).
    The part's tube is the projection [tproj] of the tube by [sumrec],
    since the clauses give only each face of the tube as an injection;
    [sumrec]'s other branch is the filler of the base's coercion along
    the part, a term of the part that needs no injection. The
    projection takes an injection to its payload ([tproj_inj]), so a term
    equal to an injection is the injection of its projection
    ([tm_eq_inj_proj]).

    Source: Written here, following C5's GluingComNat.v, whose predecessor
    [tpred] by [natrec] plays the projection's part for [E_com_succ]. C4
    has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Clauses.
From Loquat.CartesianTarget Require Import FillTyping NfOfClauses.
Import ListNotations.

(** An injection into a sum, its side's part, and the projection to that
    part by [sumrec], whose other branch is a given term [d] of the part. *)
Definition tinj (bp : bool) (v : tm) : tm := if bp then tinl v else tinr v.
Definition tside (bp : bool) (A B : ty) : ty := if bp then A else B.
Definition tproj (bp : bool) (X : ty) (d u : tm) : tm :=
  sumrec (ty_ren S X) (if bp then var 0 else tm_ren S d) (if bp then tm_ren S d else var 0) u.

Lemma sumrec_inl_ty_wk A : sumrec_inl_ty (ty_ren S A) = ty_ren S A.
Proof. unfold sumrec_inl_ty; rewrite ty_subst_ren; exact (ty_subst_var_ren S A). Qed.

Lemma sumrec_inr_ty_wk A : sumrec_inr_ty (ty_ren S A) = ty_ren S A.
Proof. unfold sumrec_inr_ty; rewrite ty_subst_ren; exact (ty_subst_var_ren S A). Qed.

Lemma tproj_dsubst sigma bp X d u :
  tm_dsubst sigma (tproj bp X d u) = tproj bp (ty_dsubst sigma X) (tm_dsubst sigma d) (tm_dsubst sigma u).
Proof. destruct bp; cbn; rewrite ty_dsubst_ren, tm_dsubst_ren; reflexivity. Qed.

(** * The projection *)

Section Parts.
Variables (phi : list cof) (Gamma : list ty) (A B : ty) (bp : bool) (d : tm).
Hypotheses (HA : wf_ty phi Gamma A) (HB : wf_ty phi Gamma B).

Local Notation X := (tside bp A B).

Let HG : wf_ctx phi Gamma := wf_ty_wf_ctx _ _ _ HA.
Let HS : wf_ctx phi (TSum A B :: Gamma) := C_cons _ _ _ HG (W_sum _ _ _ _ HA HB).

Lemma tproj_parts : has_ty phi Gamma d X ->
  wf_ty phi (TSum A B :: Gamma) (ty_ren S X) /\
  has_ty phi (A :: Gamma) (if bp then var 0 else tm_ren S d) (sumrec_inl_ty (ty_ren S X)) /\
  has_ty phi (B :: Gamma) (if bp then tm_ren S d else var 0) (sumrec_inr_ty (ty_ren S X)).
Proof.
  intros Hd; rewrite sumrec_inl_ty_wk, sumrec_inr_ty_wk.
  pose proof (C_cons _ _ _ HG HA) as HGA; pose proof (C_cons _ _ _ HG HB) as HGB.
  split; [exact (wf_ty_weaken _ _ _ _ (if bp as b return wf_ty phi Gamma (tside b A B) then HA else HB) HS) |].
  destruct bp; cbn [tside] in *; (split; [| ]);
    first [exact (T_var _ _ _ _ HGA (in_here _ _)) | exact (T_var _ _ _ _ HGB (in_here _ _)) |
           exact (has_ty_weaken _ _ _ _ _ Hd HGB) | exact (has_ty_weaken _ _ _ _ _ Hd HGA)].
Qed.

Lemma tproj_typed u : has_ty phi Gamma d X -> has_ty phi Gamma u (TSum A B) -> has_ty phi Gamma (tproj bp X d u) X.
Proof.
  intros Hd Hu; destruct (tproj_parts Hd) as (H1 & H2 & H3).
  pose proof (T_sumrec _ _ _ _ _ _ _ _ H1 HA HB H2 H3 Hu) as H; rewrite ty_subst1_shift in H; exact H.
Qed.

Lemma tproj_inj v : has_ty phi Gamma d X -> has_ty phi Gamma v X -> tm_eq phi Gamma (tproj bp X d (tinj bp v)) v X.
Proof.
  intros Hd Hv; destruct (tproj_parts Hd) as (H1 & H2 & H3); destruct bp; cbn [tinj tproj tside] in *.
  - pose proof (E_sumrec_inl _ _ _ _ _ _ _ _ H1 HA HB H2 H3 Hv) as H; rewrite ty_subst1_shift in H; exact H.
  - pose proof (E_sumrec_inr _ _ _ _ _ _ _ _ H1 HA HB H2 H3 Hv) as H; rewrite ty_subst1_shift in H; exact H.
Qed.

Lemma tproj_cong u u' : has_ty phi Gamma d X -> tm_eq phi Gamma u u' (TSum A B) ->
  tm_eq phi Gamma (tproj bp X d u) (tproj bp X d u') X.
Proof.
  intros Hd E; destruct (tproj_parts Hd) as (H1 & H2 & H3).
  pose proof (E_sumrec _ _ _ _ _ _ _ _ _ _ _ _ (TE_refl _ _ _ H1) HA HB (Typing.E_refl _ _ _ _ H2)
    (Typing.E_refl _ _ _ _ H3) E) as H; rewrite ty_subst1_shift in H; exact H.
Qed.

Lemma tinj_cong v v' : tm_eq phi Gamma v v' X -> tm_eq phi Gamma (tinj bp v) (tinj bp v') (TSum A B).
Proof. destruct bp; [apply E_inl | apply E_inr]; assumption. Qed.

(** A term equal to an injection is the injection of its projection. *)
Lemma tm_eq_inj_proj u v : has_ty phi Gamma d X -> has_ty phi Gamma v X ->
  tm_eq phi Gamma u (tinj bp v) (TSum A B) -> tm_eq phi Gamma u (tinj bp (tproj bp X d u)) (TSum A B).
Proof.
  intros Hd Hv E; refine (E_trans _ _ _ _ _ _ E (tinj_cong _ _ (E_sym _ _ _ _ _ _))).
  exact (E_trans _ _ _ _ _ _ (tproj_cong _ _ Hd E) (tproj_inj _ Hd Hv)).
Qed.

End Parts.

(** * The composition *)

Lemma tinj_dsubst sigma bp v : tm_dsubst sigma (tinj bp v) = tinj bp (tm_dsubst sigma v).
Proof. destruct bp; reflexivity. Qed.

Lemma tside_dsubst sigma bp A B : ty_dsubst sigma (tside bp A B) = tside bp (ty_dsubst sigma A) (ty_dsubst sigma B).
Proof. destruct bp; reflexivity. Qed.

(** A composition at a sum whose base and tube are injections on one side is that injection
    of the composition at the side's part. *)
Theorem com_sum_inj Delta A B bp r r' a t b b0 Cs :
  kan_ok [] Delta (TSum A B) r r' a t b ->
  entails [cshift a] (dnf Cs) ->
  (forall C, In C Cs -> clause_ok C = true -> exists v,
     has_ty [] (dctx (face_mgu C) (dshift_ctx Delta)) v (ty_dsubst (face_mgu C) (tside bp A B)) /\
     tm_eq [] (dctx (face_mgu C) (dshift_ctx Delta)) (tm_dsubst (face_mgu C) t) (tinj bp v)
       (ty_dsubst (face_mgu C) (TSum A B))) ->
  has_ty [] Delta b0 (ty_dsubst1 r (tside bp A B)) ->
  tm_eq [] Delta b (tinj bp b0) (ty_dsubst1 r (TSum A B)) ->
  let X := tside bp A B in
  let t' := tproj bp X (fill X r cbot abort b0) t in
  kan_ok [] Delta X r r' a t' b0 /\
  tm_eq [] Delta (com (TSum A B) r r' a t b) (tinj bp (com X r r' a t' b0)) (ty_dsubst1 r' (TSum A B)).
Proof.
  intros HK Hent Ht Hb0 Eb X t'.
  pose proof HK as (HW & Htt & Hbt & Etb); cbn [cshift_ctx map] in HW, Htt.
  destruct (wf_sum_inv _ _ _ _ HW) as [HA HB].
  assert (HX : wf_ty [] (dshift_ctx Delta) X) by (unfold X; destruct bp; assumption).
  assert (Wk : forall Gamma Y, wf_ty [] Gamma Y -> forall c, wf_ty [c] Gamma Y)
    by (intros Gamma Y H c; exact (proj1 (proj2 judg_cof_le) _ _ _ H _ (cof_le_tl [] c))).
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ (kan_ok_coe [] Delta X r r' b0 HX Hb0)) as Hd; cbn [cshift_ctx map] in Hd.
  pose proof (tproj_typed _ _ _ _ bp _ (Wk _ _ HA _) (Wk _ _ HB _) t (has_ty_cof_weaken _ _ _ _ _ Hd) Htt) as Ht'.
  assert (HK' : kan_ok [] Delta X r r' a t' b0).
  { split; [exact HX |]; split; [exact Ht' |]; split; [exact Hb0 |].
    pose proof (wf_ty_dsubst1 [] _ _ r HA) as HAr; pose proof (wf_ty_dsubst1 [] _ _ r HB) as HBr.
    pose proof (has_ty_cof_weaken [] a _ _ _ (has_ty_dsubst1 [] _ _ _ r Hd)) as Hdr.
    unfold t', tm_dsubst1; rewrite tproj_dsubst; fold (tm_dsubst1 r t) (tm_dsubst1 r (fill X r cbot abort b0)).
    unfold ty_dsubst1 in *; unfold X in *; rewrite tside_dsubst in *.
    refine (E_trans _ _ _ _ _ _ (tproj_cong _ _ _ _ bp _ (Wk _ _ HAr _) (Wk _ _ HBr _) _ _ Hdr Etb) _).
    refine (E_trans _ _ _ _ _ _ (tproj_cong _ _ _ _ bp _ (Wk _ _ HAr _) (Wk _ _ HBr _) _ _ Hdr
      (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Eb _ (cof_le_tl [] a))) _).
    exact (tproj_inj _ _ _ _ bp _ (Wk _ _ HAr _) (Wk _ _ HBr _) _ Hdr (has_ty_cof_weaken _ _ _ _ _ Hb0)). }
  split; [exact HK' |].
  assert (Et : tm_eq [cshift a] (dshift_ctx Delta) t (tinj bp t') (TSum A B)).
  { apply (tm_eq_clauses Cs); [| exact Hent | exact Htt |].
    - intros C HC Hok; destruct (Ht C HC Hok) as (v & Hv & Ev).
      pose proof (wf_ty_dsubst (face_mgu C) _ _ HA) as HAs; pose proof (wf_ty_dsubst (face_mgu C) _ _ HB) as HBs.
      pose proof (has_ty_dsubst (face_mgu C) _ _ _ Hd) as Hds.
      unfold t'; rewrite tinj_dsubst, tproj_dsubst; unfold X in *; rewrite tside_dsubst in *.
      exact (tm_eq_inj_proj _ _ _ _ bp _ HAs HBs _ _ Hds Hv Ev).
    - destruct bp; [apply T_inl | apply T_inr]; first [exact (Wk _ _ HA _) | exact (Wk _ _ HB _) | exact Ht']. }
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hc; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hc'.
  unfold X in *; destruct bp; [exact (E_com_inl _ _ _ _ _ _ _ _ _ _ _ Hc Hc' Et Eb) | exact (E_com_inr _ _ _ _ _ _ _ _ _ _ _ Hc Hc' Et Eb)].
Qed.

(** * Examples *)

(** The left projection of [inl false] at [bool + bool] is [false]. *)
Example tproj_inl_bool : tm_eq [] [] (tproj true TBool ttrue (tinl tfalse)) tfalse TBool.
Proof.
  exact (tproj_inj [] [] TBool TBool true ttrue (W_bool _ _ (C_nil _)) (W_bool _ _ (C_nil _)) tfalse
    (T_true _ _ (C_nil _)) (T_false _ _ (C_nil _))).
Qed.
