(** Renaming of C5's normal and neutral forms as a relation (NfOf.v):
    a term related to a normal form in a context stays related, after a
    renaming of term variables into a well-formed context, to the
    renamed normal form, at the renamed type. Renaming commutes with
    the eliminations through which a normal form is related, with the
    instances at a system's clauses, and leaves cofibrations alone. A
    clause's reading of its type's parts renames by [nbety_ren]
    (NfOfNbe.v), read from the completeness model. The gluing relation
    needs this to be closed under renaming. Part (n5b) of C5's Norm
    (docs/plans/c5-norm.md).

    Each case instantiates its induction hypotheses at the renaming
    lifted under the binders of the premise ([ren_at]), renames the
    premises that are judgments of the context, and pushes the
    renaming inward ([nfnorm]); the clause then applies, where C4's
    file states each case by hand.

    Source: Written here, following C4's NfOfRen.v (CartesianUniverses),
    with the cases of C5's new types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NfOfCtx.
Import ListNotations.

#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 ty_ren_dsubst1 tm_ren_dsubst1
  ty_ren_dshift tm_ren_dshift tm_ren_up_shift ty_dsubst_ren tm_dsubst_ren ty_ren_equiv
  ty_ren_singleton tm_ren_trefl ty_ren_natrec_step ty_ren_sumrec_inl ty_ren_sumrec_inr : nfren.

(** Push renamings through the eliminations and the substitutions of
    dimensions. *)
Ltac nfnorm := repeat progress (cbn [ty_ren tm_ren] in *; autorewrite with nfren in *).

(** A renaming of the context [G], built from the renaming of the
    case's context by lifting under binders and dimension
    substitutions, with the renamed context well formed. *)
Ltac ren_at G :=
  lazymatch goal with
  | H1 : ren_ok _ G ?D, H2 : wf_ctx [] ?D |- _ => idtac
  | _ =>
    lazymatch G with
    | ?A :: ?G0 =>
        ren_at G0;
        lazymatch goal with
        | H1 : ren_ok _ G0 ?D, H2 : wf_ctx [] ?D |- _ =>
            let Hw := fresh "Hw" in
            assert (Hw : wf_ty [] G0 A) by ctx_wf;
            pose proof (ren_ok_up _ _ _ A H1);
            pose proof (C_cons _ _ _ H2 (wf_ty_ren _ _ _ _ _ H1 H2 Hw)); clear Hw
        end
    | dshift_ctx ?G0 =>
        ren_at G0;
        lazymatch goal with
        | H1 : ren_ok _ G0 ?D, H2 : wf_ctx [] ?D |- _ =>
            pose proof (ren_ok_dshift _ _ _ H1);
            pose proof (wf_ctx_dshift _ _ H2 : wf_ctx [] (dshift_ctx D))
        end
    | dctx ?s ?G0 =>
        ren_at G0;
        lazymatch goal with
        | H1 : ren_ok _ G0 ?D, H2 : wf_ctx [] ?D |- _ =>
            pose proof (ren_ok_dsubst s _ _ _ H1); pose proof (wf_ctx_dsubst s _ H2)
        end
    end
  end.

(** Instantiate every induction hypothesis, then rename the premises
    that are judgments or readings in the case's context [G]. *)
Ltac ren_prep G :=
  repeat match goal with
  | IH : forall (x : nat -> nat) (D : list ty), ren_ok x ?G0 D -> wf_ctx [] D -> _ |- _ =>
      ren_at G0;
      lazymatch goal with
      | H1 : ren_ok ?x G0 ?D, H2 : wf_ctx [] ?D |- _ => specialize (IH x D H1 H2)
      end
  end;
  lazymatch goal with
  | Hxi : ren_ok _ G ?D, HD : wf_ctx [] ?D |- _ =>
      repeat match goal with
      | H : nbety G ?A _ |- _ =>
          let Hw := fresh "Hw" in
          assert (Hw : wf_ty [] G A) by ctx_wf;
          pose proof (nbety_ren _ _ _ _ _ Hxi Hw H); clear H Hw
      end;
      repeat match goal with
      | H : has_ty [] G _ _ |- _ => pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD H); clear H
      | H : tm_eq [] G _ _ _ |- _ => pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HD H); clear H
      | H : tm_eq [?c] G _ _ _ |- _ =>
          pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi (wf_ctx_cof_weaken _ c _ HD) H); clear H
      | H : ty_eq [] G _ _ |- _ => pose proof (ty_eq_ren _ _ _ _ _ _ Hxi HD H); clear H
      | H : wf_ty [] G _ |- _ => pose proof (wf_ty_ren _ _ _ _ _ Hxi HD H); clear H
      end
  end;
  nfnorm.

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
  (forall Gamma c T f B Cs T' f' B', nfglue_of Gamma c T f B Cs T' f' B' -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nfglue_of Delta c (ty_ren xi T) (tm_ren xi f) (ty_ren xi B) Cs
       (ty_ren xi T') (tm_ren xi f') (ty_ren xi B')) /\
  (forall Gamma T u Cs s, nfsys_of Gamma T u Cs s -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nfsys_of Delta (ty_ren xi T) (tm_ren xi u) Cs (tm_ren xi s)) /\
  (forall Gamma T Cs S', nftysys_of Gamma T Cs S' -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
     nftysys_of Delta (ty_ren xi T) Cs (ty_ren xi S')).
Proof.
  apply nf_of_all_mut; intros.
  all: lazymatch goal with Hxi : ren_ok _ ?G _ |- _ => ren_prep G end.
  all: solve [econstructor; autorewrite with nfren; eassumption].
Qed.

Corollary nf_of_ren xi Gamma Delta A u t :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> nf_of Gamma A u t ->
  nf_of Delta (ty_ren xi A) (tm_ren xi u) (tm_ren xi t).
Proof. intros Hxi HD H; exact (proj1 (proj2 nf_of_ren_all) _ _ _ _ H _ _ Hxi HD). Qed.

Corollary ne_of_ren xi Gamma Delta A u e :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> ne_of Gamma u e A ->
  ne_of Delta (tm_ren xi u) (tm_ren xi e) (ty_ren xi A).
Proof. intros Hxi HD H; exact (proj1 nf_of_ren_all _ _ _ _ H _ _ Hxi HD). Qed.

(** * Examples *)

(** [true] stays its own normal form after weakening. *)
Example nf_of_true_weaken : nf_of [TBool] TBool (tm_ren S ttrue) (tm_ren S ttrue).
Proof.
  apply (nf_of_ren S [] [TBool] TBool); [| | exact nf_of_true].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_bool; constructor.
Qed.

(** The successor of [zero] stays its own normal form after weakening. *)
Example nf_of_succ_zero_weaken :
  nf_of [TNat] TNat (tm_ren S (tsucc tzero)) (tm_ren S (tsucc tzero)).
Proof.
  apply (nf_of_ren S [] [TNat] TNat); [| | exact nf_of_succ_zero].
  - intros n A H; inversion H.
  - apply wf_ctx_cons_nat; constructor.
Qed.
