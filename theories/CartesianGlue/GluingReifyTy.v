(** Reification of types for C2's gluing relation (Gluing.v): a glued
    type (GluingTypes.v) whose type structure has no Glue type
    ([gfree], Plain.v) is related to its readback, whenever defined, by
    the normal forms of types of NfOf.v ([nfty_of]). At Π and Σ the
    family is read back under its domain's variable reflected, which
    is glued ([glued_reflect_var]); at path types the endpoints are
    reified ([glued_reify]). These are the motives of [if], which
    plain terms keep free of Glue types (Plain.v). Part (d6c3d) of C2's
    Dec (docs/plans/c2-dec.md).

    Source: Written here, following C1c's [glue_reify_ty] in its
    GluingReflection.v (CartesianPiSigma). Departures: the conclusion
    is the relation [nfty_of] to the readback, not an equality of
    types, and the type is free of Glue types, whose readback writes
    no normal form of [nfty_of].

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingReflection, CartesianGlue.Plain,
    CartesianGlue.EvalStageExt, CartesianGlue.SubstLaws,
    CartesianGlue.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export GluingReflection Plain.
From Loquat.CartesianGlue Require Import EvalStageExt SubstLaws ContextLaws.
Import ListNotations.

(** * Reification of types *)

Theorem glued_reify_ty s : forall Delta T A rho delta n T',
  gfree T -> shape_skel s = shape_skel (shape_of T) ->
  glued_ty s Delta T A rho delta -> readback_ty n A rho delta = Some T' -> nfty_of Delta T T'.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2];
    intros Delta T A rho delta n T' Hg Hs G Hr;
    pose proof (glued_ty_base _ _ _ _ _ _ G) as G0;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B],
      A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 g B'];
    destruct G0 as [HT G0]; try contradiction;
    destruct n as [| m]; simpl in Hr; try discriminate;
    cbn [shape_of shape_skel gfree] in Hs, Hg; try injection Hs as Hs1 Hs2;
    try injection Hs as Hs1.
  (* bool *)
  1: injection Hr as <-; exact (nt_bool _ (glued_ty_wf_ctx _ _ _ _ _ _ G)).
  (* Π and Σ *)
  1, 2: destruct Hg as [Hg1 Hg2];
    destruct (readback_ty m A1 rho delta) as [A1' |] eqn:E1; [| discriminate];
    destruct (readback_ty m A2 _ delta) as [A2' |] eqn:E2; [| discriminate];
    injection Hr as <-;
    pose proof (glued_ty_wf_ctx _ _ _ _ _ _ G) as HD.
  1: pose proof (glued_ty_dom0 true _ _ _ _ _ _ _ _ _ G) as GD.
  2: pose proof (glued_ty_dom0 false _ _ _ _ _ _ _ _ _ G) as GD.
  1, 2: pose proof (rglued_ty_wf _ _ _ _ _ _ (glued_ty_base _ _ _ _ _ _ GD)) as HT1;
    pose proof (C_cons _ _ _ HD HT1) as HD';
    pose proof (vrel_reflect A1 _ _ delta delta (var 0) (erel_renv S _ _ (proj1 G)) (seq_refl _))
      as Hxr.
  1: pose proof (glued_ty_dom true _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD') as GS.
  2: pose proof (glued_ty_dom false _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD') as GS.
  1, 2: assert (Hs1' : shape_skel s1 = shape_skel (shape_of (ty_ren S T1))) by skel;
    pose proof (glued_reflect_var _ _ _ _ _ _ 0 Hs1' GS
      (T_var _ _ _ _ HD' (in_here _ _))) as Hx.
  1: pose proof (glued_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD' Hxr Hx) as GF.
  2: pose proof (glued_ty_fam false _ _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD' Hxr Hx) as GF.
  1, 2: rewrite ty_subst1_var0_shift in GF.
  1: apply nt_pi.
  3: apply nt_sigma.
  1, 3: exact (IH1 _ _ _ _ _ _ _ Hg1 Hs1 GD E1).
  1, 2: exact (IH2 _ _ _ _ _ _ _ Hg2 Hs2 GF E2).
  (* paths *)
  destruct (readback_ty m A1 _ _) as [A1' |] eqn:E1; [| discriminate].
  destruct (readback m A1 rho (dscons d0 delta) _) as [u0 |] eqn:E2; [| discriminate].
  destruct (readback m A1 rho (dscons d1 delta) _) as [u1 |] eqn:E3; [| discriminate].
  injection Hr as <-.
  destruct (glued_ty_ends _ _ _ _ _ _ _ _ _ _ G) as [H0 H1].
  pose proof (fun a => proj1 (eval_vrel m) a rho rho delta delta (proj1 G) (seq_refl _)) as Hv.
  assert (Hs0 : shape_skel s1 = shape_skel (shape_of (ty_dsubst1 d0 T1))) by skel.
  assert (Hs1' : shape_skel s1 = shape_skel (shape_of (ty_dsubst1 d1 T1))) by skel.
  apply nt_path.
  - exact (IH1 _ _ _ _ _ _ _ Hg Hs1 (glued_ty_line _ _ _ _ _ _ _ _ _ _ G) E1).
  - exact (glued_reify _ _ _ _ _ _ _ _ _ _ Hs0 (glued_ty_at _ _ _ _ _ _ _ _ _ _ d0 G) (H0 m)
      (Hv _) E2).
  - exact (glued_reify _ _ _ _ _ _ _ _ _ _ Hs1' (glued_ty_at _ _ _ _ _ _ _ _ _ _ d1 G) (H1 m)
      (Hv _) E3).
Qed.

(** * Examples *)

(** [bool] is related to its readback. *)
Example glued_reify_ty_bool : nfty_of [] TBool TBool.
Proof.
  exact (glued_reify_ty SBool [] TBool TBool (fun _ => vtrue) dvar 1 TBool I eq_refl
    glued_ty_bool eq_refl).
Qed.
