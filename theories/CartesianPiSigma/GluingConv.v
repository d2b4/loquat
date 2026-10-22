(** Closure of C1c's gluing relation (Gluing.v) under judgmental
    equality: a term glued at a type is glued at every type equal to
    it, and a typed term judgmentally equal to a glued one is glued to
    the same reading.

    Source: Written here, following C1b's Gluing.v (CartesianPaths),
    whose [glue_conv] and [glue_tm_eq] these extend with Π and Σ, as
    OpenConversion.v's [ocomp_conv] and [ocomp_tm_eq] extend C1b's
    computability predicates; after Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.2
    (from p. 30). Departure from OpenConversion.v: the relation is
    recursive on shapes, so conversion needs no induction on sizes, and
    closure under judgmental equality asks for no computable type, since
    the family of a Σ type is well formed by presupposition
    (Presupposition.v).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.Gluing, CartesianPiSigma.Presupposition,
    CartesianPiSigma.Functionality, CartesianPiSigma.Renaming,
    CartesianPiSigma.DimStability, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.SyntaxLaws, CartesianInterval.Semantics,
    CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Semantics Entailment.
From Loquat.CartesianPiSigma Require Export Gluing.
From Loquat.CartesianPiSigma Require Import Presupposition Functionality Renaming
  DimStability ContextLaws SyntaxLaws.
Import ListNotations.

(** * Conversion *)

(** Invariance under judgmental equality of types, by inversion of
    type equality (Injectivity.v) after renaming, as for
    OpenConversion.v's [ocomp_conv]. *)
Theorem rglue_conv s : forall Delta T T' u a,
  rglue s Delta T u a -> ty_eq [] Delta T T' -> rglue s Delta T' u a.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1]; intros Delta T T' u a Hu HT;
    pose proof (T_conv _ _ _ _ _ (rglue_typed _ _ _ _ _ Hu) HT) as Hu';
    destruct (ty_eq_inv _ _ _ _ HT) as [Hc | Hh]; try (exfalso; exact (consistent Hc));
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1], T' as [| T1' T2' | T1' T2' | T1' t0' t1'];
    simpl in *; try easy; destruct Hu as [_ H]; split; try exact Hu'.
  - intros xi Delta' Hxi HD b x Hxr Hx n.
    pose proof (ty_eq_ren _ _ _ _ _ _ Hxi HD HT) as E; simpl in E.
    destruct (pi_eq_inv _ _ _ _ _ _ consistent E) as [E1 E2].
    assert (Hx' : forall sigma, rglue s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                                  (tm_dsubst sigma b) (x sigma))
      by (intros sigma; exact (IH1 _ _ _ _ _ (Hx sigma) (ty_eq_dsubst sigma _ _ _ (TE_sym _ _ _ _ E1)))).
    refine (IH2 _ _ _ _ _ (H _ _ Hxi HD _ _ Hxr Hx' n) (E2 _ HD _)).
    pose proof (rglue_typed _ _ _ _ _ (Hx' dvar)) as Hb.
    now rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hb.
  - destruct (sigma_eq_inv _ _ _ _ _ _ consistent HT) as [F1 _]; destruct H as [H1 H2].
    split; [exact (IH1 _ _ _ _ _ H1 F1) |].
    intros xi Delta' Hxi HD x Hxr Hx.
    pose proof (ty_eq_ren _ _ _ _ _ _ Hxi HD HT) as E; simpl in E.
    destruct (sigma_eq_inv _ _ _ _ _ _ consistent E) as [E1 E2].
    assert (Hx' : forall sigma, rglue s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                                  (tm_dsubst sigma (fst (tm_ren xi u))) (x sigma))
      by (intros sigma; exact (IH1 _ _ _ _ _ (Hx sigma) (ty_eq_dsubst sigma _ _ _ (TE_sym _ _ _ _ E1)))).
    refine (IH2 _ _ _ _ _ (H2 _ _ Hxi HD _ Hxr Hx') (E2 _ HD _)).
    pose proof (rglue_typed _ _ _ _ _ (Hx' dvar)) as Hb.
    now rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hb.
  - destruct Hh as (HA & _); intros r n.
    exact (IH1 _ _ _ _ _ (H r n) (ty_eq_dsubst1 _ _ _ _ r HA)).
Qed.

Corollary glue_conv s Delta T T' u v :
  glue s Delta T u v -> ty_eq [] Delta T T' -> glue s Delta T' u v.
Proof. intros H HT sigma; exact (rglue_conv _ _ _ _ _ _ (H sigma) (ty_eq_dsubst sigma _ _ _ HT)). Qed.

(** * Judgmental equality *)

(** A term judgmentally equal to a glued one is glued; at Σ, the second
    projection's type moves along the equal first projections. *)
Theorem rglue_tm_eq s : forall Delta T u u' a,
  rglue s Delta T u a -> tm_eq [] Delta u u' T -> has_ty [] Delta u' T ->
  rglue s Delta T u' a.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1]; intros Delta T u u' a Hu Huu Hu';
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1]; simpl in *; try easy;
    destruct Hu as [Hu0 H]; split; try exact Hu'.
  - split; [exact (proj1 H) |]; intros t Ht; exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Huu) (proj2 H t Ht)).
  - intros xi Delta' Hxi HD b x Hxr Hx n.
    pose proof (rglue_typed _ _ _ _ _ (Hx dvar)) as Hb.
    rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hb.
    apply (IH2 _ _ _ _ _ (H _ _ Hxi HD _ _ Hxr Hx n)).
    + eapply E_app; [exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Huu) | exact (E_refl _ _ _ _ Hb)].
    + eapply T_app; [exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu') | exact Hb].
  - destruct H as [H1 H2]; split.
    + apply (IH1 _ _ _ _ _ H1); [eapply E_fst; exact Huu | eapply T_fst; exact Hu'].
    + intros xi Delta' Hxi HD x Hxr Hx.
      pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Huu) as E; simpl in E.
      pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD Hu') as Hr; simpl in Hr.
      pose proof (E_fst _ _ _ _ _ _ E) as Ef.
      assert (Hx' : forall sigma, rglue s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                                    (tm_dsubst sigma (fst (tm_ren xi u))) (x sigma)).
      { intros sigma; apply (IH1 _ _ _ _ _ (Hx sigma)).
        - exact (tm_eq_dsubst sigma _ _ _ _ (E_sym _ _ _ _ _ Ef)).
        - apply has_ty_dsubst; eapply T_fst.
          exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu0). }
      pose proof (T_fst _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu0)) as Hf.
      destruct (wf_sigma_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hr)) as [_ HB].
      pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HB Hf Ef) as Eq.
      refine (rglue_conv _ _ _ _ _ _ (IH2 _ _ _ _ _ (H2 _ _ Hxi HD _ Hxr Hx') _ _) Eq).
      * eapply E_snd; exact E.
      * exact (T_conv _ _ _ _ _ (T_snd _ _ _ _ _ Hr) (TE_sym _ _ _ _ Eq)).
  - intros r n; apply (IH1 _ _ _ _ _ (H r n)).
    + eapply E_papp; [exact Huu | apply Entailment.E_refl].
    + eapply T_papp; exact Hu'.
Qed.

Corollary glue_tm_eq s Delta T u u' v :
  glue s Delta T u v -> tm_eq [] Delta u u' T -> has_ty [] Delta u' T -> glue s Delta T u' v.
Proof.
  intros H Huu Hu' sigma; apply (rglue_tm_eq _ _ _ _ _ _ (H sigma)).
  - exact (tm_eq_dsubst sigma _ _ _ _ Huu).
  - exact (has_ty_dsubst sigma _ _ _ Hu').
Qed.
