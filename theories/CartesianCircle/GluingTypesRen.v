(** C3's glued types closed under renaming of the context: a type glued
    to a closure is glued, renamed, to the closure under the renamed
    values ([rglued_ty_ren], at one stage; [glued_ty_ren], at every
    stage). The clauses of Π and Σ types hold at every renaming already,
    and at a Glue type the readback of the renamed equivalence is the
    renamed readback (EvalRen.v's [readback_vren]), whose normal forms
    rename (NfOfRen.v's [nf_of_ren]). The clause of Σ types asks its
    family at every renaming, so a Σ type built at one environment, as
    a fiber of a Glue type's equivalence, needs its parts renamed.
    Part (l4c2b3) of docs/plans/c3-plainness.md.

    Source: Written here, following C2-Plain's GluingTypes.v
    ([rglued_ty_ren], [glued_ty_ren]), at C3's clause of Glue types,
    which reads the equivalence back rather than relating open terms.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingTypes, CartesianCircle.EvalRen,
    CartesianCircle.NfOfRen, CartesianCircle.ReadingLaws,
    CartesianCircle.ComGlueLaws, CartesianCircle.Renaming,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export GluingTypes.
From Loquat.CartesianCircle Require Import EvalRen NfOfRen ReadingLaws ComGlueLaws Renaming.
Import ListNotations.

(** * Renaming *)

Theorem rglued_ty_ren s : forall Delta Delta' zeta T A rho delta,
  ren_ok zeta Delta Delta' -> wf_ctx [] Delta' -> rglued_ty s Delta T A rho delta ->
  rglued_ty s Delta' (ty_ren zeta T) A (renv zeta rho) delta.
Proof.
  assert (Ec : forall xi zeta rho, env_req (renv xi (renv zeta rho)) (renv (fun n => xi (zeta n)) rho))
    by (intros xi zeta rho k sigma; apply rd_ren_comp).
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2 |];
    intros Delta Delta' zeta T A rho delta Hz HD;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B |],
      A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 g B' |];
    cbn [rglued_ty ty_ren]; try easy; intros [HT H];
    (split; [exact (proj1 (proj2 judg_ren) _ _ _ HT _ _ Hz HD) |]); try exact I.
  (* Π and Σ: their clause holds at every renaming, so at the composite *)
  1, 2: intros xi Delta'' Hxi HD'; destruct (H _ _ (ren_ok_comp _ _ _ _ _ Hz Hxi) HD') as [H1 H2];
    rewrite ty_ren_comp, ty_ren_up_comp; split;
    [exact (rglued_ty_ext _ _ _ _ _ _ _ _ (env_req_sym _ _ (Ec _ _ _)) (seq_refl _) H1) |];
    intros b x Hx Hb;
    exact (rglued_ty_ext _ _ _ _ _ _ _ _ (env_req_cons _ _ _ (env_req_sym _ _ (Ec _ _ _)))
      (seq_refl _) (H2 b x Hx Hb)).
  - destruct H as (H1 & H2 & H3); split; [| split].
    + intros r; rewrite <- ty_ren_dsubst1; exact (IH1 _ _ _ _ _ _ _ Hz HD (H1 r)).
    + intros n sigma; rewrite <- ty_ren_dsubst1.
      apply (rglued_req _ _ _ _ _ _ (req_sym _ _ (eval_vren n a0 zeta rho delta sigma))).
      exact (glued_ren _ _ _ _ _ _ _ Hz HD (H2 n) sigma).
    + intros n sigma; rewrite <- ty_ren_dsubst1.
      apply (rglued_req _ _ _ _ _ _ (req_sym _ _ (eval_vren n a1 zeta rho delta sigma))).
      exact (glued_ren _ _ _ _ _ _ _ Hz HD (H3 n) sigma).
  - destruct H as (Hc & Hc' & HB & H).
    split; [exact Hc | split; [exact Hc' | split; [exact (IH2 _ _ _ _ _ _ _ Hz HD HB) |]]].
    destruct (decide [] c); [| exact I]; destruct H as (H1 & H2 & H3).
    split; [exact (IH1 _ _ _ _ _ _ _ Hz HD H1) | split].
    + intros n; rewrite <- ty_ren_equiv.
      apply (proj1 (rglued_skel _ _ _ _ _ _ (f_equal shape_skel (eq_sym (shape_of_ren _ _))))).
      apply (rglued_req _ _ _ _ _ _ (req_sym _ _ (eval_vren n g zeta rho delta dvar))).
      exact (rglued_ren _ _ _ _ _ _ _ Hz HD (H2 n)).
    + (* the readback of the renamed equivalence is the renamed readback *)
      intros n f' Hf.
      rewrite <- (readback_ext n _ _ _ _ _ _ _ (env_req_refl _) (seq_refl _)
        (eval_vren n g zeta rho delta)), readback_vren in Hf.
      destruct (readback n (equiv A1 B') rho delta (eval n g rho delta)) as [f0 |] eqn:E;
        [| discriminate].
      cbn in Hf; injection Hf as <-; rewrite <- ty_ren_equiv.
      exact (nf_of_ren _ _ _ _ _ _ Hz HD (H3 n _ E)).
Qed.

(** Glued at every stage, so after renaming. *)
Corollary glued_ty_ren zeta s Delta Delta' T A rho delta :
  ren_ok zeta Delta Delta' -> wf_ctx [] Delta' -> glued_ty s Delta T A rho delta ->
  glued_ty s Delta' (ty_ren zeta T) A (renv zeta rho) delta.
Proof.
  intros Hz HD [Hr H]; split; [exact (erel_renv _ _ _ Hr) |]; intros sigma.
  rewrite ty_dsubst_ren.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ _ (seq_refl _)
    (rglued_ty_ren _ _ _ _ _ _ _ _ (ren_ok_dsubst sigma _ _ _ Hz) (wf_ctx_dsubst sigma _ HD) (H sigma))).
  intros k tau; apply req_refl.
Qed.
