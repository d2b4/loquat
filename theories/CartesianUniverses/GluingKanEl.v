(** The Kan predicate of C4's gluing family (GluingKanOff.v) at a decoding whose
    code line reads a neutral code: the reflection of the neutral composition of the
    readbacks of its tube on the faces of its cofibration and of its base, by
    reification and [no_com_el] ([gcom_el_ne], [gkan_el_ne]). Part (n4e3a) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeComElNe.v, whose
    [rcof_com_el_reflect] is the reading this relates; C3 (CartesianCircle) has
    no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianInterval Require Entailment InstanceLaws Semantics.
From Loquat.CartesianUniverses Require Export GluingKanOff.
From Loquat.CartesianUniverses Require Import KanTyping GluingReflect NbeComElNe NbeRbEl GluingKanTieValid.
Import ListNotations.

(** * A decoding of a neutral code *)

Section ElNe.
Variables (l : nat) (u : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TEl u) rho delta Delta A' r r' a t b T B).

Local Notation D' := (dscons (dsubst delta r') delta).
Local Notation c := (ceval (com (TEl u) r r' a T B) rho delta).
Local Notation E0 := (cenv_shift dshift (cenv_shift dvar rho)).
Local Notation d := (dcomp dvar delta).

(** Off the direction and the cofibration, the reflection of the neutral
    composition. *)
Theorem gcom_el_ne e : dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
  ccne (ceval u E0 (dup d)) dvar e ->
  gl_one l (TEl u) rho D' Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) c.
Proof.
  intros Er Sa He.
  assert (Q : seq d delta) by exact (dcomp_id_l delta).
  assert (GE : cereg E0) by (apply cereg_shift, cereg_shift, G).
  pose proof (cereg_shift dvar _ G) as Gs.
  assert (Er0 : dsubst d r = dsubst delta r) by (apply dsubst_seq, Q).
  assert (Er1 : dsubst d r' = dsubst delta r') by (apply dsubst_seq, Q).
  assert (Ea0 : csubst d a = csubst delta a) by (apply csubst_ext, Q).
  assert (Hr : dim_eqb (dsubst d r) (dsubst d r') = false).
  { rewrite Er0, Er1; destruct (dim_eqb _ _) eqn:E; [| reflexivity].
    apply dim_eqb_spec in E; contradiction. }
  assert (Ea : decide [] (csubst delta a) = false).
  { destruct (decide _ _) eqn:E; [| reflexivity].
    exfalso; apply Sa, (proj1 (InstanceLaws.decide_csubst _ _) E). }
  assert (Ha : decide [] (csubst d a) = false) by (rewrite Ea0; exact Ea).
  pose proof (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as PM.
  destruct (rcof_com_el_reflect u r r' a T B rho delta dvar G l (TEl u) rho r r' a T B G PM e Hr Ha He)
    as (xb & f & Ts & Hb & Hf & Hs & Hrc).
  rewrite Er1 in Hrc; rewrite Er0, Ea0 in Hrc.
  rewrite Ea0 in Hf, Hs; rewrite Er0 in Hb.
  (* The base. *)
  assert (Nb : nf_of Delta (ty_dsubst1 (dsubst delta r) A') b xb).
  { assert (Qb : seq (dscons (dsubst delta r) delta) (dscons (dsubst delta r) d))
      by (intros [| i]; [reflexivity | symmetry; exact (Q i)]).
    pose proof (creg_eval B _ delta G) as RB.
    pose proof (comp_eq_sym _ _ (comp_eq_shift_dvar _ RB)) as Eb.
    pose proof (creg_shift dvar _ RB) as Rb.
    pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ G)) as Erho.
    refine (gl_reify _ _ _ _ _ _ _ _ _ Gs (gl_ext _ _ _ _ _ _ _ _ _ _ _ G Gs Erho Qb Rb Eb (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H))
      (gtie_ext _ _ _ _ _ Rb Eb (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) _ Hb).
    exact (cper_move _ _ _ _ _ _ _ _ _ G Gs Erho Qb Eb Eb Rb Rb (proj1 (proj2 (proj2 (proj2 (proj2 PM)))))). }
  (* The tube at the faces. *)
  assert (Nf : forall e' n, In e' (faces (csubst delta a)) -> Some (f e') = Some n ->
    nf_of (dctx (dup (face_mgu e')) (dshift_ctx Delta)) (ty_dsubst (dup (face_mgu e')) A')
      (tm_dsubst (dup (face_mgu e')) t) n).
  { intros e' n He' En; injection En as <-.
    pose proof (decide_face_shift _ e' He') as Dk; rewrite <- Ea0 in Dk.
    pose proof (proj1 (InstanceLaws.decide_csubst _ _) Dk) as Sk.
    destruct (gcom_line l (TEl u) rho delta Delta A' r r' a t b T B G H _ Sk) as (_ & Tie & Per).
    exact (gl_reify _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE)
      (gcom_line_gl l (TEl u) rho delta Delta A' r r' a t b T B G H _ Sk) Tie Per (Hf e' He')). }
  pose proof (rsys_nfsys _ _ _ _ _ _ (fun e0 => faces_proper _ e0) Nf Hs) as Nsys.
  (* The line. *)
  assert (Nl : nfty_of (dshift_ctx Delta) A' (TEl (unlift e))).
  { destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P0 & E00 & D0 & Hp0).
    rewrite ty_dsubst_dscons_shift in Hp0.
    pose proof (glu_tyof _ _ _ _ _ _ _ D0 (cereg_shift _ _ G) _ _ Hp0) as Ty.
    assert (Eq : seq (dscons (dvar 0) (dcomp dshift delta)) (dup d)).
    { intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
      rewrite dsubst_id; reflexivity. }
    assert (Ee : ceenv (cenv_shift dshift rho) E0)
      by exact (ceenv_shift dshift _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ G))).
    destruct (tyof_ext _ _ _ _ _ _ _ Ee Eq Ty) as (N & Rd & Hn & _).
    rewrite (crbty_unique _ _ _ _ _ GE Rd (crbty_ne_of _ _ _ _ GE He)) in Hn; exact Hn. }
  (* The neutral. *)
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hc.
  assert (Ne : ne_of Delta (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
      (com (TEl (unlift e)) (dsubst delta r) (dsubst delta r') (disj (faces (csubst delta a))) Ts xb)
      (ty_dsubst1 (dsubst delta r') A')).
  { apply no_com_el; [exact Hc | exact Nl | exact (faces_cover _ Ea) | | exact Nsys | exact Nb].
    apply (disj_elim _ (faces (csubst delta a))); [apply Entailment.E_hyp; now left |].
    intros e0 He0; apply (entails_weaken _ _ (faces_sound _ _ He0)).
    intros c0 [<- | []]; now left. }
  (* The reflection. *)
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar (dsubst delta r')) as (P & E & D & Hp).
  rewrite dctx_id in Hp.
  assert (Qd : seq (dscons (dsubst delta r') d) D') by (intros [| i]; [reflexivity | exact (Q i)]).
  pose proof (ceenv_shift_dvar _ G) as Erho.
  pose proof (creg_eval (com (TEl u) r r' a T B) _ delta G) as Rc.
  pose proof (cper_move _ _ _ _ _ _ _ _ _ G Gs (ceenv_sym _ _ Erho) (seq_sym _ _ Qd) (comp_eq_refl _) (comp_eq_refl _) Rc Rc
    (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ G H)) as Per.
  pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ D Gs Hp Ne Per Hrc) as Hg.
  exists P, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ Gs G Erho Qd D) | exact Hg].
Qed.
End ElNe.

(** A decoding whose code line reads a neutral code is Kan. *)
Theorem gkan_el_ne l u rho delta e : cereg rho ->
  ccne (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) dvar e ->
  gkan l (TEl u) rho delta.
Proof.
  intros G He; apply gkan_of_off; [exact G |]; intros Delta A' r r' a t b T B H Er Sa.
  exact (gcom_el_ne _ _ _ _ _ _ _ _ _ _ _ _ _ G H e Er Sa He).
Qed.
