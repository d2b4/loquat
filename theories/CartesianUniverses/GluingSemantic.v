(** The semantic judgments of C4's gluing family (Gluing.v), toward the
    soundness of normalization by evaluation, and the rules of C4's judgments
    that need no type former: variables, booleans and conversion. At every glued
    substitution (GluingEnv.v), a type is glued to its closure at a level chosen
    before the substitution, since a Π or Σ type's clause asks one level of its
    family; and a term to its evaluation, at some level and at some type glued
    to the closure, by the decision of 2026-11-06 in docs/process/decisions.md:
    an eliminator's instance type is not known to be glued. The instance's own
    type is glued where its semantic judgment holds ([gsem_tm_inst]). Part (n4d3)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingSemantic.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, conversion moves a term
    along the completeness model's equality of closures ([gl_model]), where C3
    has the relation's closure under equality of types at any two shapes, and a
    term's judgment names no instance type, where C3's shapes read the syntax.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export GluingEnvExtend.
From Loquat.CartesianUniverses Require Import CtxConv GluingParts.
Import ListNotations.

(** * Semantic judgments *)

Definition gsem_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  exists l, forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A)).

Definition gsem_tm (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    exists l T, gl l A rho delta Delta T (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta).

(** Each judgment need only be shown at the identity stage, a term's at its
    instance type, since glued substitutions are closed under later stages. *)
Lemma gty_of_at phi Gamma A l :
  (forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
     exists P E, glu l A rho delta P E /\ P Delta (ty_subst tau (ty_dsubst delta A))) ->
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A)).
Proof.
  intros H Delta tau rho delta Hg sigma.
  pose proof (genv_stage sigma _ _ _ _ _ _ Hg) as Hg'.
  pose proof (proj1 (proj2 (proj2 (proj2 Hg)))) as Gr.
  destruct (H _ _ _ _ Hg') as (P & E & D & Hp).
  pose proof (cereg_shift sigma _ Gr) as Gs.
  exists P, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ (cereg_ren _ _ Gs) Gs (ceenv_ren_id _) (seq_refl _) D) |].
  rewrite <- ty_later, ty_ren_id in Hp; exact Hp.
Qed.

Lemma gsem_ty_intro phi Gamma A l :
  (forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
     exists P E, glu l A rho delta P E /\ P Delta (ty_subst tau (ty_dsubst delta A))) ->
  gsem_ty phi Gamma A.
Proof. intros H; exists l; exact (gty_of_at _ _ _ _ H). Qed.

Lemma gsem_tm_intro phi Gamma t A l :
  (forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
     exists P E, glu l A rho delta P E /\
       E Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta)) ->
  gsem_tm phi Gamma t A.
Proof.
  intros H Delta tau rho delta Hg; exists l, (ty_subst tau (ty_dsubst delta A)); intros sigma.
  pose proof (genv_stage sigma _ _ _ _ _ _ Hg) as Hg'.
  pose proof (proj1 (proj2 (proj2 (proj2 Hg)))) as Gr.
  destruct (H _ _ _ _ Hg') as (P & E & D & He).
  pose proof (cereg_shift sigma _ Gr) as Gs.
  pose proof (cereg_ren (fun n => n) _ Gs) as Gi.
  assert (D1 := glu_ext _ _ _ _ _ _ _ _ Gi Gs (ceenv_ren_id _) (seq_refl _) D).
  exists P, E; split; [exact D1 |].
  rewrite <- ty_later, <- tm_later, ty_ren_id, tm_ren_id in He.
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D Gi (creg_shift _ _ (creg_eval _ _ _ Gr)) _ He).
  refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ Gr) _)).
  exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_ren_id _)) (seq_refl _)).
Qed.

(** * Variables, booleans and conversion *)

Lemma gsem_var phi Gamma n A : in_ctx Gamma n A -> gsem_tm phi Gamma (var n) A.
Proof.
  intros Hn Delta tau rho delta Hg; pose proof Hg as (_ & HG & _ & Gr & _ & H).
  destruct (H _ _ Hn) as (_ & l & Hl).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG Hn)) Hg) as (k & C).
  exists (max l k), (ty_subst tau (ty_dsubst delta A)); cbn [tm_dsubst tm_subst].
  refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C _ Hl).
  exact (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (ccof_sym _ _ (ccof_var _ _ _ Gr)) (genv_cper _ _ _ _ _ _ _ _ Hn Hg)).
Qed.

Lemma tyof_bool_self rho delta Delta : wf_ctx [] Delta -> tyof TBool rho delta Delta TBool.
Proof.
  intros HD; exists TBool; split; [exists 1; reflexivity | split; [apply nt_bool, HD | exists 1; reflexivity]].
Qed.

Lemma gsem_W_bool phi Gamma : gsem_ty phi Gamma TBool.
Proof.
  apply (gsem_ty_intro _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & _).
  eexists; eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] | exact (tyof_bool_self _ _ _ HD)].
Qed.

(** A boolean constant, glued at [bool]. *)
Lemma gsem_bool_const phi Gamma b : (b = ttrue \/ b = tfalse) -> gsem_tm phi Gamma b TBool.
Proof.
  intros Hb; apply (gsem_tm_intro _ _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & Gr & _).
  eexists; eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |].
  assert (Ht : has_ty [] Delta (tm_subst tau (tm_dsubst delta b)) TBool)
    by (destruct Hb as [-> | ->]; [apply T_true, HD | apply T_false, HD]).
  split; [exact (conj (creg_eval _ _ _ Gr) (conj Ht (tyof_bool_self _ _ _ HD))) |].
  intros [| m]; [split; [exact I | intros t Ht'; discriminate] |].
  destruct Hb as [-> | ->]; (split; [exact I |]); intros t Ht'; injection Ht' as <-.
  - exact (nf_true _ _ (Typing.E_refl _ _ _ _ Ht)).
  - exact (nf_false _ _ (Typing.E_refl _ _ _ _ Ht)).
Qed.

Lemma gsem_T_true phi Gamma : gsem_tm phi Gamma ttrue TBool.
Proof. apply gsem_bool_const; now left. Qed.

Lemma gsem_T_false phi Gamma : gsem_tm phi Gamma tfalse TBool.
Proof. apply gsem_bool_const; now right. Qed.

Theorem gsem_conv phi Gamma t A B : ty_eq phi Gamma A B -> has_ty phi Gamma t A ->
  gsem_tm phi Gamma t A -> gsem_tm phi Gamma t B.
Proof.
  intros EX Ht H Delta tau rho delta Hg; pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (H _ _ _ _ Hg) as (l & T & Hl).
  destruct (genv_cteq _ _ _ _ _ _ _ _ EX Hg) as (k & C).
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gr C) (genv_tm_cper _ _ _ _ _ _ _ _ Ht Hg)) as Pb.
  exists (max l k), T; exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pb Hl).
Qed.

(** * The instance's own type *)

(** A type glued at every stage, at the identity stage. *)
Lemma gty_at l A rho delta Gamma T : cereg rho -> gty l A rho delta Gamma T ->
  exists P E, glu l A rho delta P E /\ P Gamma T.
Proof.
  intros Gr H; destruct (H dvar) as (P & E & D & He); rewrite dctx_id, ty_dsubst_id in He.
  exists P, E; split; [| exact He].
  exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) D).
Qed.

(** A term glued at a closure is glued at any type glued to that closure, since
    two types glued to one closure are equal. *)
Lemma gl_at_type l k A rho delta Delta T T' u c : cereg rho -> gty k A rho delta Delta T' ->
  gl l A rho delta Delta T u c -> gl l A rho delta Delta T' u c.
Proof.
  intros Gr Hy H.
  destruct (gty_at _ _ _ _ _ _ Gr Hy) as (P & E & D & Hp).
  pose proof (tyof_unique _ _ _ _ _ _ _ _ Gr (ceenv_refl _) (seq_refl _) (gl_tyof _ _ _ _ _ _ _ _ Gr H)
    (glu_tyof _ _ _ _ _ _ _ D Gr _ _ Hp)) as EX.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gr H EX (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ H))).
Qed.

(** A term's judgment at its instance type, given the type's judgment. *)
Theorem gsem_tm_inst phi Gamma t A : gsem_ty phi Gamma A -> gsem_tm phi Gamma t A ->
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
  exists l, gl l A rho delta Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta).
Proof.
  intros (k & IA) It Delta tau rho delta Hg; pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (It _ _ _ _ Hg) as (l & T & H).
  exists l; exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (IA _ _ _ _ Hg) H).
Qed.

(** * The instance of a family *)

Lemma ty_inst_subst1 tau delta t C :
  ty_subst tau (ty_dsubst delta (ty_subst1 t C)) =
  ty_subst1 (tm_subst tau (tm_dsubst delta t)) (ty_subst (up tau) (ty_dsubst delta C)).
Proof. rewrite ty_dsubst_subst1, ty_subst_subst1; reflexivity. Qed.

Theorem gsem_ty_subst1 phi Gamma A B u : wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B -> gsem_tm phi Gamma u A ->
  gsem_ty phi Gamma (ty_subst1 u B).
Proof.
  intros WA WB Tu IA (lB & IB) Iu.
  destruct (genv_family_lvl _ _ _ _ WB) as (k & Hk).
  exists (max lB k); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg) as Px.
  destruct (gsem_tm_inst _ _ _ _ IA Iu _ _ _ _ Hg) as (l & Gu).
  pose proof (genv_cons _ _ _ _ _ _ _ _ _ _ Hg WA Px (genv_tm_tie _ _ _ _ _ _ _ _ Tu Hg) Gu) as Hg1.
  pose proof (IB _ _ _ _ Hg1) as H.
  pose proof (cereg_ccons _ _ (creg_eval u _ delta Gr) Gr) as Gc.
  pose proof (gty_model _ _ _ _ _ _ _ _ _ _ Gc Gr (Hk _ _ _ _ u _ Hg Px) H) as H'.
  rewrite ty_inst_subst1, ty_subst1_up; exact H'.
Qed.

(** * Examples *)

(** [true] is glued at the empty context, under any regular environment. *)
Example gl_true_nil rho : cereg rho -> exists l, gl l TBool rho dvar [] TBool ttrue (ceval ttrue rho dvar).
Proof. intros Gr; exact (gsem_tm_inst [] [] _ _ (gsem_W_bool _ _) (gsem_T_true _ _) [] _ _ _ (genv_nil _ Gr)). Qed.

(** The type [bool] is glued at the empty context. *)
Example gty_bool_nil rho : cereg rho -> exists l, gty l TBool rho dvar [] TBool.
Proof.
  intros Gr; destruct (gsem_W_bool [] []) as (l & H); exists l; exact (H _ _ _ _ (genv_nil _ Gr)).
Qed.
