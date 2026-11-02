(** Reification of types for C2's gluing relation (Gluing.v): a glued
    type (GluingTypes.v) is related to its readback, whenever defined,
    by the normal forms of types of NfOf.v ([nfty_of]), Glue types with
    their parts included, as (a′)'s readback writes them. At Π and Σ
    the family is read back under its domain's variable reflected,
    which is glued ([glued_reflect_var]); at path types the endpoints
    are reified ([glued_reify]). At a Glue type off its cofibration,
    its [T] is read at the faces' unifiers, where the cofibration holds
    and [T] is glued, and its equivalence there is related to its
    readback at [equiv T B] by the clause of glued Glue types
    ([glued_ty_equiv_nf]). These are the motives of [if]. Part (d6c3d)
    of C2's Dec (docs/plans/c2-dec.md); Glue types since part (l4b) of
    docs/plans/c2-plainness.md.

    Source: Written here, following C1c's [glue_reify_ty] in its
    GluingReflection.v (CartesianPiSigma), and at Glue types C2-Plain's
    GluingReifyTy.v (CartesianGlue_Plain), whose equivalences are pairs
    of open terms reified under their argument's binder. Departure from
    C1c: the conclusion is the relation [nfty_of] to the readback, not
    an equality of types.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingReflection,
    CartesianGlue.EvalStageExt, CartesianGlue.SubstLaws,
    CartesianGlue.ContextLaws, CartesianInterval.Faces,
    CartesianInterval.FacesCanon, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.FaceSystems,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces FacesCanon Decision
  InstanceLaws FaceSystems.
From Loquat.CartesianGlue Require Export GluingReflection.
From Loquat.CartesianGlue Require Import EvalStageExt SubstLaws ContextLaws.
Import ListNotations.

(** * The parts of a glued Glue type at its faces *)

(** At a stage where the cofibration of a glued Glue type holds, the
    readback of the closure's equivalence is a normal form of the
    syntactic one. *)
Lemma glued_ty_equiv_nf c0 s1 s2 Delta c T1 f B a A1 g B' rho delta sigma n k :
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  decide [] (csubst sigma c) = true ->
  readback n (equiv A1 B') (venv sigma rho) (dcomp sigma delta)
    (eval n g (venv sigma rho) (dcomp sigma delta)) = Some k ->
  nf_of (dctx sigma Delta) (ty_dsubst sigma (equiv T1 B)) (tm_dsubst sigma f) k.
Proof.
  intros [_ H] Hc Hk; pose proof (H sigma) as H'; cbn [ty_dsubst rglued_ty] in H'.
  rewrite Hc in H'; destruct H' as (_ & _ & _ & _ & _ & _ & Hf).
  rewrite ty_dsubst_equiv; exact (Hf n k Hk).
Qed.

Lemma rbsys_ty_nftysys Gamma T rb es S0 :
  (forall e, In e es -> proper e = true) ->
  (forall e X, In e es -> rb e = Some X ->
     nfty_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) X) ->
  rbsys_ty rb es = Some S0 -> nftysys_of Gamma T es S0.
Proof.
  revert S0; induction es as [| e es IH]; intros S0 Hp He Hs; cbn [rbsys_ty] in Hs.
  - injection Hs as <-; apply nts_nil.
  - destruct (rb e) as [X |] eqn:HX; [| discriminate].
    destruct (rbsys_ty rb es) as [S' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply nts_cons; [now apply Hp; left | exact (He e X (or_introl eq_refl) HX) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' X' H; apply He; now right | reflexivity].
Qed.

(** * Reification of types *)

Theorem glued_reify_ty s : forall Delta T A rho delta n T',
  shape_skel s = shape_skel (shape_of T) ->
  glued_ty s Delta T A rho delta -> readback_ty n A rho delta = Some T' -> nfty_of Delta T T'.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2];
    intros Delta T A rho delta n T' Hs G Hr;
    pose proof (glued_ty_base _ _ _ _ _ _ G) as G0;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B],
      A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 g B'];
    destruct G0 as [HT G0]; try contradiction;
    destruct n as [| m]; simpl in Hr; try discriminate;
    cbn [shape_of shape_skel] in Hs; try injection Hs as Hs1 Hs2;
    try injection Hs as Hs1.
  (* bool *)
  1: injection Hr as <-; exact (nt_bool _ (glued_ty_wf_ctx _ _ _ _ _ _ G)).
  (* Π and Σ *)
  1, 2: destruct (readback_ty m A1 rho delta) as [A1' |] eqn:E1; [| discriminate];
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
  1, 3: exact (IH1 _ _ _ _ _ _ _ Hs1 GD E1).
  1, 2: exact (IH2 _ _ _ _ _ _ _ Hs2 GF E2).
  (* Glue types *)
  2: { destruct G0 as (Hca & Hac & _ & _).
    rewrite <- (decide_agree _ _ Hca Hac) in Hr.
    destruct (decide [] c) eqn:Hc.
    - pose proof (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)) as EG.
      exact (nt_conv _ _ _ _ (IH1 _ _ _ _ _ _ _ Hs1
        (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hc) Hr) (TE_sym _ _ _ _ EG)).
    - assert (Hx : decide [] (csubst delta a) = false)
        by now rewrite <- (decide_agree _ _ Hca Hac).
      destruct (rbsys_ty _ _) as [T0 |] eqn:ET; [| discriminate].
      destruct (rbsys _ _) as [f0 |] eqn:Ef; [| discriminate].
      destruct (readback_ty m B' _ _) as [B0 |] eqn:EB; [| discriminate].
      injection Hr as <-.
      destruct (ccanon_entails _ _ Hca Hac Hx) as [H1 H2].
      assert (Hcp : forall p, In p (faces (csubst delta a)) ->
                      decide [] (csubst (face_mgu p) c) = true).
      { intros p Hp.
        apply decide_complete, (Instances.sat_entails _ _ _ (face_mgu_inst p (faces_proper _ _ Hp))).
        apply (entails_cut _ _ _ (faces_sound _ _ Hp)), (entails_weaken _ _ Hac).
        intros y [<- | []]; now left. }
      apply (nt_glue _ _ _ _ _ _ _ _ _ HT); [| exact H1 | exact H2 | | |].
      { intros H; rewrite (decide_complete _ _ H) in Hc; discriminate. }
      + refine (rbsys_ty_nftysys _ _ _ _ _ (faces_proper _) _ ET).
        intros p X Hp EX.
        pose proof (glued_ty_dsubst (face_mgu p) _ _ _ _ _ _ G) as Gp; cbn [ty_dsubst] in Gp.
        refine (IH1 _ _ _ _ _ _ _ _ (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gp (Hcp p Hp)) EX).
        rewrite shape_skel_of_dsubst; exact Hs1.
      + refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ Ef).
        intros p k Hp Ek; cbv beta in Ek.
        exact (glued_ty_equiv_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G (Hcp p Hp) Ek).
      + exact (IH2 _ _ _ _ _ _ _ Hs2 (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) EB). }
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
  - exact (IH1 _ _ _ _ _ _ _ Hs1 (glued_ty_line _ _ _ _ _ _ _ _ _ _ G) E1).
  - exact (glued_reify _ _ _ _ _ _ _ _ _ _ Hs0 (glued_ty_at _ _ _ _ _ _ _ _ _ _ d0 G) (H0 m)
      (Hv _) E2).
  - exact (glued_reify _ _ _ _ _ _ _ _ _ _ Hs1' (glued_ty_at _ _ _ _ _ _ _ _ _ _ d1 G) (H1 m)
      (Hv _) E3).
Qed.

(** * Examples *)

(** [bool] is related to its readback. *)
Example glued_reify_ty_bool : nfty_of [] TBool TBool.
Proof.
  exact (glued_reify_ty SBool [] TBool TBool (fun _ => vtrue) dvar 1 TBool eq_refl
    glued_ty_bool eq_refl).
Qed.
