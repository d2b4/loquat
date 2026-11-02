(** Renaming of C2-Plain's normal forms as a relation (NfOf.v): a term
    or type related to a normal form in a context stays related, after
    a renaming of term variables into a well-formed context, to the
    renamed normal form. Renaming commutes with the instances at a
    system's faces, and leaves cofibrations alone. The systems of a
    normal Glue type's open terms live in a context extended by the
    Glue type's [T], which is a type only where the cofibration holds,
    so a system is renamed into a context asked to be well formed only
    at the unifiers of its faces. Part (q3) of the experiment
    "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md), for the gluing of (q4).

    Source: Written here, following C2's NfOfRen.v (CartesianGlue) for
    the fragment.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NfOf, CartesianInterval.Faces,
    CartesianInterval.Decision, CartesianInterval.Semantics,
    CartesianInterval.FacesCanon, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Decision Semantics FacesCanon.
From Loquat.CartesianGlue_Plain Require Export NfOf.
Import ListNotations.

(** * Instances at the faces *)

(** A cofibration that a system's faces entail holds at the unifier of
    each of its proper faces. *)
Lemma face_holds c es e :
  entails [disj es] c -> In e es -> proper e = true ->
  entails [] (csubst (face_mgu e) c).
Proof.
  intros Hesc He Hp; apply decide_sound, sat_dvar_decide, sat_dvar_csubst.
  apply (entails_sound _ _ Hesc); intros b [<- | []].
  apply sat_disj; exists e; split; [exact He | exact (face_mgu_sat _ Hp)].
Qed.

Lemma wf_ctx_dsubst0 sigma Gamma : wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
Proof. intros H; exact (proj1 judg_dsubst _ _ H sigma). Qed.

Lemma wf_ty_dsubst0 sigma Gamma A :
  wf_ty [] Gamma A -> wf_ty [] (dctx sigma Gamma) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 judg_dsubst) _ _ _ H sigma). Qed.

(** A type under a cofibration that the faces entail, at the unifier
    of a face. *)
Lemma wf_ty_face c es e Gamma A :
  entails [disj es] c -> In e es -> proper e = true -> wf_ty [c] Gamma A ->
  wf_ty [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A).
Proof.
  intros Hesc He Hp H.
  apply (proj1 (proj2 judg_cof_le) _ _ _ (proj1 (proj2 judg_dsubst) _ _ _ H (face_mgu e))).
  apply cof_le_cons_r; [apply cof_le_refl | exact (face_holds _ _ _ Hesc He Hp)].
Qed.

(** A judgment under a cofibration that the faces entail, at the
    unifier of a face. *)
Lemma ty_eq_face_inst c es e Gamma A B :
  entails [disj es] c -> In e es -> proper e = true -> ty_eq [c] Gamma A B ->
  ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) A) (ty_dsubst (face_mgu e) B).
Proof.
  intros Hesc He Hp H.
  apply (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H (face_mgu e))).
  apply cof_le_cons_r; [apply cof_le_refl | exact (face_holds _ _ _ Hesc He Hp)].
Qed.

(** A system's faces are proper. *)
Lemma nfsys_of_proper Gamma T u es s :
  nfsys_of Gamma T u es s -> forall e, In e es -> proper e = true.
Proof. induction 1; intros e0 Hin; [destruct Hin | destruct Hin as [<- | Hin]; auto]. Qed.

Lemma nftysys_of_proper Gamma T es S :
  nftysys_of Gamma T es S -> forall e, In e es -> proper e = true.
Proof. induction 1; intros e0 Hin; [destruct Hin | destruct Hin as [<- | Hin]; auto]. Qed.

(** * Renaming *)

Lemma ty_eq_ren phi Gamma Delta xi A B :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> ty_eq phi Gamma A B ->
  ty_eq phi Delta (ty_ren xi A) (ty_ren xi B).
Proof. intros Hxi HD H; exact (proj1 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ H _ _ Hxi HD). Qed.

#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 : nfren.

(** Push renamings through the instances of a motive. *)
Ltac nfnorm := repeat progress (cbn [ty_ren tm_ren] in *; autorewrite with nfren in *).

(** At the faces of a system, the context it is renamed into. *)
Definition faces_wf (es : list eqn) (Delta : list ty) : Prop :=
  forall e, In e es -> proper e = true -> wf_ctx [] (dctx (face_mgu e) Delta).

Theorem nf_of_ren_all :
  (forall Gamma u e A, ne_of Gamma u e A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     ne_of Delta (tm_ren xi u) (tm_ren xi e) (ty_ren xi A)) /\
  (forall Gamma A u t, nf_of Gamma A u t -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nf_of Delta (ty_ren xi A) (tm_ren xi u) (tm_ren xi t)) /\
  (forall Gamma C C', nfty_of Gamma C C' -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nfty_of Delta (ty_ren xi C) (ty_ren xi C')) /\
  (forall Gamma T u es s, nfsys_of Gamma T u es s -> forall xi Delta,
     ren_ok xi Gamma Delta -> faces_wf es Delta ->
     nfsys_of Delta (ty_ren xi T) (tm_ren xi u) es (tm_ren xi s)) /\
  (forall Gamma T es S, nftysys_of Gamma T es S -> forall xi Delta,
     ren_ok xi Gamma Delta -> faces_wf es Delta ->
     nftysys_of Delta (ty_ren xi T) es (ty_ren xi S)).
Proof.
  apply nf_of_all_mut.
  - (* no_var *)
    intros Gamma n A h xi Delta Hxi HD; apply no_var; exact (has_ty_ren _ _ _ _ _ _ Hxi HD h).
  - (* no_if *)
    intros Gamma C C' u e v1 t1 v2 t2 _ IHC _ IHe _ IH1 _ IH2 xi Delta Hxi HD.
    specialize (IHC (up_ren xi) _ (ren_ok_up_bool _ _ _ Hxi) (wf_ctx_cons_bool _ _ HD)).
    specialize (IHe xi Delta Hxi HD); specialize (IH1 xi Delta Hxi HD).
    specialize (IH2 xi Delta Hxi HD).
    nfnorm; exact (no_if _ _ _ _ _ _ _ _ _ IHC IHe IH1 IH2).
  - (* no_unglue *)
    intros Gamma c T f g B u e a _ IHu Hc Hca Hac xi Delta Hxi HD.
    specialize (IHu xi Delta Hxi HD); cbn [ty_ren tm_ren] in IHu |- *.
    exact (no_unglue _ c (ty_ren xi T) (tm_ren (up_ren xi) f) (tm_ren (up_ren xi) g)
      (ty_ren xi B) _ _ a IHu Hc Hca Hac).
  - (* no_conv *)
    intros Gamma u u' e A A' _ IH E EA xi Delta Hxi HD.
    exact (no_conv _ _ _ _ _ _ (IH xi Delta Hxi HD) (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)
      (ty_eq_ren _ _ _ _ _ _ Hxi HD EA)).
  - (* nf_ne *)
    intros Gamma u e _ IH xi Delta Hxi HD; exact (nf_ne _ _ _ (IH xi Delta Hxi HD)).
  - (* nf_true *)
    intros Gamma u E xi Delta Hxi HD; exact (nf_true _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - (* nf_false *)
    intros Gamma u E xi Delta Hxi HD; exact (nf_false _ _ (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)).
  - (* nf_glue *)
    intros Gamma c T f g B u es s b h Hc Hces Hesc _ IHs _ IHb xi Delta Hxi HD.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD h) as h'.
    specialize (IHs xi Delta Hxi (fun e _ _ => wf_ctx_dsubst0 _ _ HD)).
    specialize (IHb xi Delta Hxi HD); cbn [ty_ren tm_ren] in h', IHb |- *.
    exact (nf_glue _ c (ty_ren xi T) (tm_ren (up_ren xi) f) (tm_ren (up_ren xi) g)
      (ty_ren xi B) _ es _ _ h' Hc Hces Hesc IHs IHb).
  - (* nf_conv *)
    intros Gamma A A' u u' t _ IH E EA xi Delta Hxi HD.
    exact (nf_conv _ _ _ _ _ _ (IH xi Delta Hxi HD) (tm_eq_ren _ _ _ _ _ _ _ Hxi HD E)
      (ty_eq_ren _ _ _ _ _ _ Hxi HD EA)).
  - (* nt_bool *)
    intros Gamma _ xi Delta Hxi HD; exact (nt_bool _ HD).
  - (* nt_glue *)
    intros Gamma c T f g B es T' f' g' B' Hw Hc Hces Hesc _ IHT _ IHf _ IHg _ IHB
      xi Delta Hxi HD.
    pose proof (proj1 (proj2 judg_ren) _ _ _ Hw _ _ Hxi HD) as Hw'.
    destruct (wf_glue_inv _ _ _ _ _ _ _ Hw) as (HB & HT & _ & _).
    pose proof (proj1 (proj2 judg_ren) _ _ _ HT _ _ Hxi (wf_ctx_cof_weaken _ c _ HD)) as HTr.
    pose proof (proj1 (proj2 judg_ren) _ _ _ HB _ _ Hxi HD) as HBr.
    specialize (IHT xi Delta Hxi (fun e _ _ => wf_ctx_dsubst0 _ _ HD)).
    specialize (IHf (up_ren xi) _ (ren_ok_up _ _ _ T Hxi)
      (fun e He Hp => C_cons _ _ _ (wf_ctx_dsubst0 _ _ HD) (wf_ty_face _ _ _ _ _ Hesc He Hp HTr))).
    specialize (IHg (up_ren xi) _ (ren_ok_up _ _ _ B Hxi)
      (fun e He Hp => C_cons _ _ _ (wf_ctx_dsubst0 _ _ HD) (wf_ty_dsubst0 _ _ _ HBr))).
    specialize (IHB xi Delta Hxi HD).
    rewrite ty_ren_up_shift in IHf, IHg; cbn [ty_ren tm_ren] in Hw' |- *.
    exact (nt_glue _ c (ty_ren xi T) (tm_ren (up_ren xi) f) (tm_ren (up_ren xi) g)
      (ty_ren xi B) es _ _ _ _ Hw' Hc Hces Hesc IHT IHf IHg IHB).
  - (* nt_conv *)
    intros Gamma C C2 C' _ IH E xi Delta Hxi HD.
    exact (nt_conv _ _ _ _ (IH xi Delta Hxi HD) (ty_eq_ren _ _ _ _ _ _ Hxi HD E)).
  - (* ns_nil *)
    intros Gamma T u xi Delta Hxi HD; exact (ns_nil _ _ _).
  - (* ns_cons *)
    intros Gamma T u e es n s Hp _ IHn _ IHs xi Delta Hxi HD.
    specialize (IHn xi _ (ren_ok_dsubst _ _ _ _ Hxi) (HD e (or_introl eq_refl) Hp)).
    specialize (IHs xi Delta Hxi (fun e0 H0 => HD e0 (or_intror H0))).
    cbn [tm_ren]; apply (ns_cons _ _ _ _ _ _ _ Hp); [| exact IHs].
    rewrite ty_dsubst_ren, tm_dsubst_ren; exact IHn.
  - (* nts_nil *)
    intros Gamma T xi Delta Hxi HD; exact (nts_nil _ _).
  - (* nts_cons *)
    intros Gamma T e es T0 S0 Hp _ IHT _ IHS xi Delta Hxi HD.
    specialize (IHT xi _ (ren_ok_dsubst _ _ _ _ Hxi) (HD e (or_introl eq_refl) Hp)).
    specialize (IHS xi Delta Hxi (fun e0 H0 => HD e0 (or_intror H0))).
    cbn [ty_ren tm_ren]; apply (nts_cons _ _ _ _ _ _ Hp); [| exact IHS].
    rewrite ty_dsubst_ren; exact IHT.
Qed.

Corollary nf_of_ren xi Gamma Delta A u t :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> nf_of Gamma A u t ->
  nf_of Delta (ty_ren xi A) (tm_ren xi u) (tm_ren xi t).
Proof. intros Hxi HD H; exact (proj1 (proj2 nf_of_ren_all) _ _ _ _ H _ _ Hxi HD). Qed.

Corollary nfty_of_ren xi Gamma Delta C C' :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> nfty_of Gamma C C' ->
  nfty_of Delta (ty_ren xi C) (ty_ren xi C').
Proof. intros Hxi HD H; exact (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ H _ _ Hxi HD). Qed.

(** * Examples *)

(** [true] stays its own normal form after weakening. *)
Example nf_of_true_weaken : nf_of [TBool] TBool (tm_ren S ttrue) (tm_ren S ttrue).
Proof.
  apply (nf_of_ren S [] [TBool] TBool); [| | exact nf_of_true].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_bool; constructor.
Qed.
