(** Uniqueness up to judgmental equality of the terms and types related
    to one normal form of (a′) (NfOf.v): two terms with a normal form in
    common at one type are judgmentally equal, two with a neutral normal
    form in common have equal types, and two types with a normal type in
    common are equal. The proof is by induction on the first derivation,
    inverting the second by the head of the normal form (NfOfInv.v), as
    C2's. Unlike C2's, two Glue types with one normal form are equal
    part by part: their partial types are equal at each face of the
    normal form's cofibration, so under it ([ty_eq_faces], SysFaces.v),
    and the open terms of their equivalences, moved into one context by
    the partial types' equality at the faces ([nfsys_of_binder],
    NfOfCtx.v), are equal at each face, so under the cofibration
    ([tm_eq_faces]). Part (r3) of the experiment "Uniqueness of (a′)'s
    normal forms on C2-Plain"
    (docs/experiments/plainness-uniqueness.md).

    Source: Written here, following C2's NfOfUnique.v (CartesianGlue)
    for the fragment. [in_ctx_fun] and [disj_inj], which are about the
    syntax C2-Plain shares with C2, are taken from C2's Uniqueness.v.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NfOfInv, CartesianGlue_Plain.NfOfCtx,
    CartesianGlue_Plain.SysFaces, CartesianGlue_Plain.Injectivity,
    CartesianGlue.Uniqueness, CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianGlue_Plain Require Export NfOfInv NfOfCtx.
From Loquat.CartesianGlue_Plain Require Import SysFaces Injectivity.
From Loquat.CartesianGlue Require Uniqueness.
Import ListNotations.

(** * Lemmas *)

(** The last steps of a neutral case: the second term's equality with
    its root, and its type's. *)
Lemma ne_close Gamma u1 w0 u2 A1 A0 A2 :
  tm_eq [] Gamma u1 w0 A1 -> ty_eq [] Gamma A1 A0 -> tm_eq [] Gamma w0 u2 A0 ->
  ty_eq [] Gamma A0 A2 -> tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2.
Proof.
  intros E1 EA E2 EA'; split; [| exact (TE_trans _ _ _ _ _ EA EA')].
  exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E2 (TE_sym _ _ _ _ EA))).
Qed.

(** * Uniqueness *)

Theorem nf_of_unique_all :
  (forall Gamma u1 e A1, ne_of Gamma u1 e A1 -> forall u2 A2, ne_of Gamma u2 e A2 ->
     tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2) /\
  (forall Gamma A u1 t, nf_of Gamma A u1 t -> forall u2, nf_of Gamma A u2 t ->
     tm_eq [] Gamma u1 u2 A) /\
  (forall Gamma C1 C', nfty_of Gamma C1 C' -> forall C2, nfty_of Gamma C2 C' ->
     ty_eq [] Gamma C1 C2) /\
  (forall Gamma T u1 es s, nfsys_of Gamma T u1 es s -> forall T2 u2,
     nfsys_of Gamma T2 u2 es s ->
     (forall e, In e es -> ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T)
        (ty_dsubst (face_mgu e) T2)) ->
     forall e, In e es ->
       tm_eq [] (dctx (face_mgu e) Gamma) (tm_dsubst (face_mgu e) u1)
         (tm_dsubst (face_mgu e) u2) (ty_dsubst (face_mgu e) T)) /\
  (forall Gamma T es S, nftysys_of Gamma T es S -> forall T2, nftysys_of Gamma T2 es S ->
     forall e, In e es ->
       ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) (ty_dsubst (face_mgu e) T2)).
Proof.
  apply nf_of_all_mut.
  (* Neutral normal forms *)
  - intros Gamma n A1 H1 u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & [-> Hw] & E & EA).
    destruct (var_inv _ _ _ _ H1) as (X1 & Hn1 & E1).
    destruct (var_inv _ _ _ _ Hw) as (X0 & Hn0 & E0).
    rewrite (Uniqueness.in_ctx_fun _ _ _ _ Hn1 Hn0) in E1.
    apply (ne_close _ _ _ _ _ _ _ (E_refl _ _ _ _ H1) (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) E0) E EA).
  - intros Gamma C C' u e v1 t1 v2 t2 HC IHC _ IHe _ IHv1 _ IHv2 u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (C2 & u' & v1' & v2' & -> & -> & HC2 & Hu' & Hv1 & Hv2) & E & EA).
    pose proof (nfty_of_wf _ _ _ HC) as HCw.
    pose proof (wf_ty_wf_ctx _ _ _ HCw) as HG; inversion HG; subst.
    pose proof (IHC _ HC2) as EC.
    destruct (IHe _ _ Hu') as [Eu _].
    pose proof (nf_of_typed _ _ _ _ Hv1) as Hv1'; pose proof (nf_of_typed _ _ _ _ Hv2) as Hv2'.
    pose proof (IHv1 _ (nf_conv _ _ _ _ _ _ Hv1 (E_refl _ _ _ _ Hv1')
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_true _ _ H3)))) as Ev1.
    pose proof (IHv2 _ (nf_conv _ _ _ _ _ _ Hv2 (E_refl _ _ _ _ Hv2')
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_false _ _ H3)))) as Ev2.
    exact (ne_close _ _ _ _ _ _ _ (E_if _ _ _ _ _ _ _ _ _ _ EC Eu Ev1 Ev2)
      (ty_eq_subst1_both _ _ _ _ _ _ EC Eu) E EA).
  - (* A neutral [unglue]: the equivalences are equal on the cofibration. *)
    intros Gamma c T f g B u e a Hu IHu Hc Hca Hac u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c' & T' & f' & g' & u' & _ & -> & Hu' & Hc' & Hc'a & Hac') & E & EA).
    destruct (IHu _ _ Hu') as [Eu EG].
    destruct (glue_eq_inv _ _ _ _ _ _ _ _ _ Hc Hc' EG)
      as (Ecc' & Ec'c & EB & _ & f1 & g1 & f1' & g1' & Hq & Hq' & Ef & Eg).
    injection Hq as <- <-; injection Hq' as <- <-.
    pose proof (ne_of_typed _ _ _ _ Hu) as Hu0.
    exact (ne_close _ _ _ _ _ _ _ (E_unglue _ _ _ _ _ _ _ _ _ _ _ _
      (has_ty_wf_ty _ _ _ _ Hu0) Hu0 Ecc' Ec'c Ef Eg Eu) EB E EA).
  - intros Gamma u u' e A A' _ IH Euu EAA u2 A2 H2.
    destruct (IH _ _ H2) as [E EA].
    split; [| exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EAA) EA)].
    exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Euu) E) EAA).
  (* Normal forms *)
  - intros Gamma u e He IHe u2 H2.
    destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & Hw0 & E & _).
    exact (E_trans _ _ _ _ _ _ (proj1 (IHe _ _ Hw0)) E).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - (* A [glue]: the terms are equal on the cofibration by the part's
       system, and their [unglue]s off it by the base. *)
    intros Gamma c T f g B u es s b Hu Hc Hces Hesc Hs IHs Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c2 & T2 & f2 & g2 & B2 & es2 & -> & Hes & Hw & Hc2 & Hc2es & Hesc2 & Hs2 & Hb2)
        & E & EA).
    apply Uniqueness.disj_inj in Hes; subst es2.
    destruct (glue_eq_inv _ _ _ _ _ _ _ _ _ Hc2 Hc EA)
      as (Ec2c & Ecc2 & EB2 & ET2 & f1 & g1 & f1' & g1' & Hq & Hq' & Ef2 & Eg2).
    injection Hq as <- <-; injection Hq' as <- <-.
    pose proof (nfsys_of_proper _ _ _ _ _ Hs) as Hp.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    assert (HcT : ty_eq [c] Gamma (TGlue c T (qeqv f g) B) T).
    { apply TE_glue_face;
        [exact (has_ty_wf_ty _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu)) | apply entails_head]. }
    assert (Eface : tm_eq [c] Gamma u w0 T).
    { apply (tm_eq_faces es); auto.
      - apply (IHs _ _ Hs2); intros e He.
        exact (TE_sym _ _ _ _ (ty_eq_face_inst _ _ _ _ _ _ (entails_trans1 _ _ _ Hesc Ecc2) He
          (Hp e He) ET2)).
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hu) HcT).
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hw') HcT). }
    assert (Eb : tm_eq [] Gamma (unglue c (qeqv f g) u) (unglue c (qeqv f g) w0) B).
    { apply IHb, (nf_conv _ _ _ _ _ _ Hb2); [| exact EB2].
      exact (E_unglue _ _ _ _ _ _ _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hw) Hw Ec2c Ecc2 Ef2 Eg2
        (E_refl _ _ _ _ Hw)). }
    apply (E_trans _ _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ (glue c w0 (unglue c (qeqv f g) w0))).
    { apply E_glue; auto.
      - exact (has_ty_wf_ty _ _ _ _ Hu).
      - apply entails_head.
      - apply entails_head.
      - exact (E_sym _ _ _ _ _
          (E_unglue_face _ _ _ T _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu) (entails_head _ _))). }
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros Gamma A A' u u' t _ IH Euu EAA u2 H2.
    pose proof (IH _ (nf_conv _ _ _ _ _ _ H2 (E_refl _ _ _ _ (nf_of_typed _ _ _ _ H2))
      (TE_sym _ _ _ _ EAA))) as E.
    exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Euu) E) EAA).
  (* Normal types *)
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - (* A Glue type: equal parts at the faces, so under the cofibration. *)
    intros Gamma c T f g B es T' f' g' B' Hw Hc Hces Hesc HT IHT Hf IHf Hg IHg HB IHB C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (c2 & T2 & f2 & g2 & B2 & es2 & f1 & g1 & Hq & -> & Hes
      & Hw2 & Hc2 & Hc2es & Hesc2 & HT2 & Hf2 & Hg2 & HB2) & E).
    injection Hq as <- <-; apply Uniqueness.disj_inj in Hes; subst es2.
    pose proof (nftysys_of_proper _ _ _ _ HT) as Hp.
    pose proof (IHB _ HB2) as EB; pose proof (IHT _ HT2) as ETe.
    destruct (wf_glue_inv _ _ _ _ _ _ _ Hw) as (HBw & HTw & Hfw & Hgw).
    destruct (wf_glue_inv _ _ _ _ _ _ _ Hw2) as (_ & HT2w & Hf2w & Hg2w).
    pose proof (entails_trans1 _ _ _ Hces Hesc2) as Hcc2.
    pose proof (entails_trans1 _ _ _ Hc2es Hesc) as Hc2c.
    pose proof (wf_ty_wf_ctx _ _ _ HBw) as HG.
    pose proof (wf_ctx_cof_weaken _ c _ HG) as HGc.
    pose proof (wf_ty_cof_weaken _ c _ _ HBw) as HBc.
    pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EB [c] (cof_le_nil _)) as EBc.
    assert (EBe : forall e, ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) B)
      (ty_dsubst (face_mgu e) B2))
      by (intros e; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ EB (face_mgu e))).
    pose proof (ty_eq_faces es [c] Gamma T T2 Hp ETe Hces HTw (wf_ty_cof_move _ _ _ _ Hcc2 HT2w))
      as ET.
    pose proof (nfsys_of_binder _ T2 T _ _ _ _ (fun e He _ => ETe e He) Hf2) as Hf2'.
    pose proof (nfsys_of_binder _ B2 B _ _ _ _ (fun e _ _ => EBe e) Hg2) as Hg2'.
    assert (Ef : tm_eq [c] (T :: Gamma) f f2 (ty_ren S B)).
    { apply (tm_eq_faces es); [exact Hp | | exact Hces | exact Hfw |].
      - intros e He; apply (IHf _ _ Hf2'); [| exact He].
        intros e1 He1; cbn [map]; rewrite !ty_dsubst_ren; apply ty_eq_weaken; [| exact (EBe e1)].
        exact (C_cons _ _ _ (wf_ctx_dsubst0 _ _ HG) (wf_ty_face _ _ _ _ _ Hesc He1 (Hp e1 He1) HTw)).
      - apply T_conv with (ty_ren S B2).
        + exact (has_ty_binder _ _ _ _ HGc HTw ET _ _ (has_ty_cof_move _ _ _ _ _ Hcc2 Hf2w)).
        + exact (ty_eq_weaken _ _ _ _ _ (C_cons _ _ _ HGc HTw) (TE_sym _ _ _ _ EBc)). }
    assert (Eg : tm_eq [c] (B :: Gamma) g g2 (ty_ren S T)).
    { apply (tm_eq_faces es); [exact Hp | | exact Hces | exact Hgw |].
      - intros e He; apply (IHg _ _ Hg2'); [| exact He].
        intros e1 He1; cbn [map]; rewrite !ty_dsubst_ren; apply ty_eq_weaken; [| exact (ETe e1 He1)].
        exact (C_cons _ _ _ (wf_ctx_dsubst0 _ _ HG) (wf_ty_dsubst0 _ _ _ HBw)).
      - apply T_conv with (ty_ren S T2).
        + exact (has_ty_binder _ _ _ _ HGc HBc EBc _ _ (has_ty_cof_move _ _ _ _ _ Hcc2 Hg2w)).
        + exact (ty_eq_weaken _ _ _ _ _ (C_cons _ _ _ HGc HBc) (TE_sym _ _ _ _ ET)). }
    exact (TE_trans _ _ _ _ _ (TE_glue _ _ _ _ _ _ _ _ _ _ _ _ Hw Hcc2 Hc2c ET Ef Eg EB) E).
  - intros Gamma C C2 C' _ IH EC C3 H3.
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EC) (IH _ H3)).
  (* Systems *)
  - intros Gamma T u T2 u2 H2 HT e [].
  - intros Gamma T u e es n s Hpe Hn IHn Hs IHs T2 u2 H2 HT e0 Hin.
    inversion H2 as [| ? ? ? ? ? ? ? Hp2 Hn2 Hs2]; subst.
    destruct Hin as [<- | Hin].
    + apply IHn, (nf_conv _ _ _ _ _ _ Hn2 (E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hn2))).
      exact (TE_sym _ _ _ _ (HT e (or_introl eq_refl))).
    + apply (IHs _ _ Hs2); [| exact Hin].
      intros e1 He1; apply HT; now right.
  - intros Gamma T T2 H2 e [].
  - intros Gamma T e es T0 S0 Hpe HT0 IHT0 HS IHS T2 H2 e0 Hin.
    inversion H2 as [| ? ? ? ? ? ? Hp2 HT2 HS2]; subst.
    destruct Hin as [<- | Hin]; [exact (IHT0 _ HT2) | exact (IHS _ HS2 _ Hin)].
Qed.

Corollary ne_of_unique Gamma u1 u2 e A1 A2 :
  ne_of Gamma u1 e A1 -> ne_of Gamma u2 e A2 ->
  tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2.
Proof. intros H1 H2; exact (proj1 nf_of_unique_all _ _ _ _ H1 _ _ H2). Qed.

Corollary nf_of_unique Gamma A u1 u2 t :
  nf_of Gamma A u1 t -> nf_of Gamma A u2 t -> tm_eq [] Gamma u1 u2 A.
Proof. intros H1 H2; exact (proj1 (proj2 nf_of_unique_all) _ _ _ _ H1 _ H2). Qed.

Corollary nfty_of_unique Gamma C1 C2 C' :
  nfty_of Gamma C1 C' -> nfty_of Gamma C2 C' -> ty_eq [] Gamma C1 C2.
Proof. intros H1 H2; exact (proj1 (proj2 (proj2 nf_of_unique_all)) _ _ _ H1 _ H2). Qed.

(** * Examples *)

(** A term with the normal form [true] is [true]. *)
Example nf_of_true_unique u : nf_of [] TBool u ttrue -> tm_eq [] [] u ttrue TBool.
Proof. intros H; exact (nf_of_unique _ _ _ _ _ H nf_of_true). Qed.
