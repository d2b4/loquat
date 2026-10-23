(** Laws used by reflection and reification for C2's gluing relation
    (GluingReflection.v): cofibrations that entail each other are
    decided alike, and one that does not hold entails its canonical
    form, readback's cofibration of a Glue type, and is entailed by it;
    a system read back at the faces' stages is related to a term
    ([nfsys_of]) when its entries are related to the term's instances;
    and a typed term is glued to the reading out of fuel at a glued
    type's shape. Part (d6c3c) of C2's Dec (docs/plans/c2-dec.md).

    Source: Written here, beside C1c's GluingReflection.v
    (CartesianPiSigma), which glues readings out of fuel by reflecting
    the term itself, where here reflection needs a neutral normal form.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingTypeParts, CartesianGlue.NfOf,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianGlue Require Export GluingTypeParts NfOf.
Import ListNotations.

(** * Cofibrations entailing each other *)

(** Cofibrations that entail each other are decided alike. *)
Lemma decide_agree c x : entails [c] x -> entails [x] c -> decide [] c = decide [] x.
Proof.
  intros H1 H2; destruct (decide [] c) eqn:Hc, (decide [] x) eqn:Hx; try reflexivity; exfalso.
  - rewrite (decide_complete _ _ (entails_cut _ _ _ (decide_sound _ _ Hc) H1)) in Hx; discriminate.
  - rewrite (decide_complete _ _ (entails_cut _ _ _ (decide_sound _ _ Hx) H2)) in Hc; discriminate.
Qed.

(** A cofibration entailing one that does not hold, and entailed by
    it, entails its canonical form and is entailed by it. *)
Lemma ccanon_entails c x : entails [c] x -> entails [x] c -> decide [] x = false ->
  entails [c] (ccanon x) /\ entails [ccanon x] c.
Proof.
  intros Hcx Hxc Hx; split.
  - apply (entails_cut _ _ _ Hcx); apply (entails_weaken _ _ (faces_cover _ Hx)).
    intros y [<- | []]; now left.
  - apply (entails_cut _ x).
    + apply (disj_elim _ _ _ (entails_head _ _)); intros e He.
      apply (entails_weaken _ _ (faces_sound _ _ He)); intros y [<- | []]; now left.
    + apply (entails_weaken _ _ Hxc); intros y [<- | []]; now left.
Qed.

(** * Systems read back *)

(** A system read back at the faces' stages is related to a term when
    each of its entries is related to the term's instance at its face. *)
Lemma rbsys_nfsys Gamma T u rb es s :
  (forall e, In e es -> proper e = true) ->
  (forall e n, In e es -> rb e = Some n ->
     nf_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) (tm_dsubst (face_mgu e) u) n) ->
  rbsys rb es = Some s -> nfsys_of Gamma T u (fun c => c) face_mgu es s.
Proof.
  revert s; induction es as [| e es IH]; intros s Hp He Hs; cbn [rbsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - destruct (rb e) as [n |] eqn:Hn; [| discriminate].
    destruct (rbsys rb es) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply ns_cons; [now apply Hp; left | exact (He e n (or_introl eq_refl) Hn) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' n' H; apply He; now right | reflexivity].
Qed.

(** * Out of fuel at a glued type *)

(** A typed term is glued to the reading out of fuel at a glued type's
    shape. *)
Lemma rglued_ty_bot s : forall Delta T A rho delta u,
  glued_ty s Delta T A rho delta -> has_ty [] Delta u T -> rglued s Delta T u RBot.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2];
    intros Delta T A rho delta u G Hu;
    pose proof (glued_ty_base _ _ _ _ _ _ G) as G0;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B],
      A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 g B'];
    destruct G0 as [HT G0]; try contradiction; cbn [rglued]; split; try exact Hu.
  - split; [exact I | intros t Ht; discriminate].
  - intros xi Delta' Hxi HD b x Hxr Hx n.
    replace (vapp n (rd_ren xi RBot) x) with RBot by (destruct n; reflexivity).
    apply (IH2 _ _ _ _ _ _ (glued_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx)).
    exact (T_app _ _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu) (glued_typed _ _ _ _ _ Hx)).
  - split; [exact (IH1 _ _ _ _ _ _ (glued_ty_dom0 false _ _ _ _ _ _ _ _ _ G) (T_fst _ _ _ _ _ Hu)) |].
    intros xi Delta' Hxi HD x Hxr Hx.
    apply (IH2 _ _ _ _ _ _ (glued_ty_fam false _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx)).
    exact (T_snd _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu)).
  - intros r n; replace (vpapp n RBot r) with RBot by (destruct n; reflexivity).
    exact (IH1 _ _ _ _ _ _ (glued_ty_at _ _ _ _ _ _ _ _ _ _ r G) (T_papp _ _ _ _ _ _ r Hu)).
  - destruct (decide [] c) eqn:Hc.
    + apply (IH1 _ _ _ _ _ _ (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hc)).
      apply (T_conv _ _ _ _ _ Hu), TE_glue_face; [exact HT | exact (decide_sound _ _ Hc)].
    + apply (IH2 _ _ _ _ _ _ (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)).
      destruct (wf_glue_inv _ _ _ _ _ _ HT) as (_ & _ & Hf).
      exact (T_unglue _ _ _ _ _ _ _ Hf Hu).
Qed.

(** * Reflection and reification *)
