(** The parts of C4's Π and Σ types at a glued substitution (GluingEnv.v), for
    their semantic rules. The type's derivation in the gluing family (Gluing.v)
    comes from its closure in the completeness model, at the total relations of
    its parts (GluingTotal.v), so the semantic judgments of the parts say that
    an instance lies in them, at every renaming and later stage; the type's
    reading then comes from its relation to the closure ([genv_ty_rel]), as the
    decision of 2026-11-05 in docs/process/decisions.md proposes. Part (n4d4a)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPiSigma.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, and a clause's parts are at
    every renaming, not only those that type, so the model supplies the
    derivations.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingSemantic,
    CartesianUniverses.GluingInversion, CartesianUniverses.GluingParts,
    CartesianUniverses.GluingPartsStage, CartesianUniverses.GluingReflect,
    CartesianUniverses.GluingReflectSigma, CartesianUniverses.GluingReflectVar,
    CartesianUniverses.GluingTeq, CartesianUniverses.GluingTotal,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeRbSigma, CartesianUniverses.NbeSemComplete,
    CartesianUniverses.ContextLaws,
    CartesianUniverses.Inversion, CartesianUniverses.SubstLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.CartesianUniverses Require Export GluingSemantic.
From Loquat.CartesianUniverses Require Import GluingInversion GluingParts GluingPartsStage GluingReflect GluingReflectSigma
  GluingReflectVar GluingTeq GluingTotal NbeCperStat NbeRbPi NbeRbSigma NbeSemComplete ContextLaws Inversion SubstLaws.
Import ListNotations.

(** * Readings and derivations *)

(** A term's computation, renamed, is its evaluation at the renamed environment. *)
Lemma comp_eq_eval_ren t xi rho delta : cereg rho ->
  comp_eq (cren xi (ceval t rho delta)) (ceval t (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta)).
Proof.
  intros G.
  exact (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ G))))
    (comp_eq_eval_kripke _ _ _ _ _ G)).
Qed.

(** A type related to a closure reads as the closure does. *)
Lemma gty_rel_nbety Gamma T C rho delta N : cereg rho -> wf_ctx [] Gamma ->
  gty_rel Gamma T C rho delta -> crbty C rho delta N -> nbety Gamma T N.
Proof.
  intros Gr HG H HN.
  assert (Hi : ren_ok (fun k => k) (dctx dvar Gamma) Gamma).
  { rewrite dctx_id; intros n A Hn; rewrite ty_ren_id; exact Hn. }
  destruct (H dvar _ Gamma Hi HG) as (l & D).
  rewrite ty_ren_id, ty_dsubst_id in D.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GE.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as Gs.
  destruct (cteq_crbty _ _ _ _ _ _ _ GE Gs D) as (N' & (m & H1) & H2).
  pose proof (crbty_ext _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) (seq_sym _ _ (dcomp_id_l _)) HN) as HN'.
  rewrite <- (crbty_unique _ _ _ _ _ Gs H2 HN'); exists m; exact H1.
Qed.

(** An instance of a family under a binder, at a later stage and renaming. *)
Lemma ty_later_up sigma xi tau delta B b :
  ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma (ty_subst (up tau) (ty_dsubst delta B)))) =
  ty_subst (scons b (fun n => tm_ren xi (tm_dsubst sigma (tau n)))) (ty_dsubst (dcomp sigma delta) B).
Proof.
  pose proof (ty_later sigma xi tau delta (TPi TBool B)) as E.
  cbn [ty_ren ty_dsubst ty_subst] in E; injection E as E.
  rewrite E, ty_subst1_up; reflexivity.
Qed.

(** * A Π or Σ type's parts *)

(** The total relations of the parts at a level. *)
Definition gpa l A rho delta : (nat -> nat) -> stage -> gtype :=
  fun xi s => gtot l (gels l) A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta).
Definition gea l A rho delta : (nat -> nat) -> stage -> gterm :=
  fun xi s => etot l (gels l) A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta).
Definition gpb l B rho delta : (nat -> nat) -> stage -> comp -> gtype :=
  fun xi s x => gtot l (gels l) B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta).
Definition geb l B rho delta : (nat -> nat) -> stage -> comp -> gterm :=
  fun xi s x => etot l (gels l) B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta).

Section Parts.
  Variables (phi : list cof) (Gamma : list ty) (A B : ty) (l : nat).
  Hypothesis WA : wf_ty phi Gamma A.
  Hypothesis IA : forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A)).
  Hypothesis IB : forall Delta tau rho delta, genv phi (A :: Gamma) Delta tau rho delta ->
    gty l B rho delta Delta (ty_subst tau (ty_dsubst delta B)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.
  Hypothesis HA : forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
    (gpa l A rho delta xi s) (gea l A rho delta xi s).

  (** The instances of the parts lie in their total relations. *)
  Lemma genv_gfam : gfam A rho delta (gpa l A rho delta) (gea l A rho delta) (gpb l B rho delta) Delta
    (ty_subst tau (ty_dsubst delta A)) (ty_subst (up tau) (ty_dsubst delta B)).
  Proof.
    pose proof Hg as (_ & _ & _ & Gr & _).
    split; [exact (genv_ty_rel _ _ _ _ _ _ _ WA Hg) |].
    intros sigma xi Theta Hxi HT.
    pose proof (genv_later sigma xi _ _ _ _ _ _ _ Hg Hxi HT) as Hg'.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gr'.
    split.
    - rewrite ty_later; exact (gty_at _ _ _ _ _ _ Gr' (IA _ _ _ _ Hg')).
    - intros b x Hx Hb Ht; rewrite ty_later in Hb, Ht.
      pose proof (genv_cons _ _ _ _ _ _ A b x l Hg' WA Hx Ht (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr HA Hb)) as Hc.
      rewrite ty_later_up.
      exact (gty_at _ _ _ _ _ _ (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) Gr') (IB _ _ _ _ Hc)).
  Qed.

  (** Given the variable related at the domain, the parts' normal types. *)
  Lemma genv_bind_parts : forall (HB : forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
      glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (gpb l B rho delta xi s x) (geb l B rho delta xi s x)),
    cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
      (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) ->
    exists NA NB, crbty A rho delta NA /\
      crbty B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
                 (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) NB /\
      nfty_of Delta (ty_subst tau (ty_dsubst delta A)) NA /\
      nfty_of (ty_subst tau (ty_dsubst delta A) :: Delta) (ty_subst (up tau) (ty_dsubst delta B)) NB.
  Proof.
    intros HB Px.
    pose proof Hg as (_ & _ & HD & Gr & _).
    pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ WA) as W1.
    pose proof (C_cons _ _ _ HD W1) as Wc.
    pose proof (fun xi s => proj1 (glu_grr _ _ _ _ _ _ (HA xi s) (cereg_ren xi _ (cereg_shift s _ Gr)))) as RA.
    pose proof (gout_var _ _ _ _ _ _ _ _ _ Gr RA Px Wc genv_gfam) as Hv.
    exact (gfam_parts_id _ _ A B rho delta _ _ _ _ Delta _ _ Gr HD HA HB Px Hv genv_gfam).
  Qed.
End Parts.

(** The total relations of the parts, from any derivations of them. *)
Lemma gbind_total l A B rho delta PA EA PB EB : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s)) /\
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (gpb l B rho delta xi s x) (geb l B rho delta xi s x)).
Proof.
  intros Gr DA DB.
  exact (glu_parts_total l (gels l) (fun j _ => gels_ext l j) A B rho delta Gr
    (fun xi s => ex_intro _ _ (ex_intro _ _ (DA xi s)))
    (fun xi s x H => ex_intro _ _ (ex_intro _ _ (DB xi s x H)))).
Qed.

(** * Formation *)

(** What Π and Σ share at a glued substitution, at the total relations of the
    parts: the parts' derivations, the instance's parts in them, and the
    instance related to the closure. *)
Definition gbind_at (K : ty -> ty -> ty) (phi : list cof) (Gamma : list ty) (A B : ty) (l : nat) : Prop :=
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s)) /\
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (gpb l B rho delta xi s x) (geb l B rho delta xi s x)) /\
    gfam A rho delta (gpa l A rho delta) (gea l A rho delta) (gpb l B rho delta) Delta
      (ty_subst tau (ty_dsubst delta A)) (ty_subst (up tau) (ty_dsubst delta B)) /\
    tyof (K A B) rho delta Delta (K (ty_subst tau (ty_dsubst delta A)) (ty_subst (up tau) (ty_dsubst delta B))).

(** All but the type's inversion, its variable, and the reading that names it. *)
Section Bind.
  Variables (K : ty -> ty -> ty) (phi : list cof) (Gamma : list ty) (A B : ty).
  Hypothesis K_inst : forall tau delta, ty_subst tau (ty_dsubst delta (K A B)) =
    K (ty_subst tau (ty_dsubst delta A)) (ty_subst (up tau) (ty_dsubst delta B)).
  Hypothesis K_inv : forall l rho delta P E, glu l (K A B) rho delta P E ->
    exists PA EA PB EB,
    (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)).
  Hypothesis K_var : forall rho delta c, cereg rho -> cper (K A B) rho delta c c ->
    cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
      (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)).
  Hypothesis K_rb : forall rho delta NA NB, cereg rho -> crbty A rho delta NA ->
    crbty B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
               (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) NB ->
    crbty (K A B) rho delta (K NA NB).
  Hypothesis K_nt : forall Delta T1 T2 NA NB, nfty_of Delta T1 NA -> nfty_of (T1 :: Delta) T2 NB ->
    nfty_of Delta (K T1 T2) (K NA NB).

  Lemma gbind_at_intro : wf_ty phi Gamma (K A B) -> wf_ty phi Gamma A ->
    gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B -> exists l, gbind_at K phi Gamma A B l.
  Proof.
    intros HT WA (la & IA) (lb & IB).
    destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ HT)) as (k & Hk).
    pose (l := max k (max la lb)).
    assert (Hl : la <= l) by (unfold l; lia).
    assert (Hl' : lb <= l) by (unfold l; lia).
    assert (Hk' : k <= l) by (unfold l; lia).
    exists l; intros Delta tau rho delta Hg.
    pose proof Hg as (_ & _ & HD & Gr & _).
    pose proof (Hk _ _ _ _ Hg) as C; pose proof C as (R & D).
    destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P0 & E0 & D0).
    destruct (K_inv _ _ _ _ _ D0) as (PA0 & EA0 & PB0 & EB0 & DA0 & DB0).
    destruct (gbind_total l A B rho delta PA0 EA0 PB0 EB0 Gr
      (fun xi s => glu_cumu k _ _ _ _ _ _ Hk' (DA0 xi s))
      (fun xi s x H => glu_cumu k _ _ _ _ _ _ Hk' (DB0 xi s x H))) as (TA & TB).
    pose proof (fun Delta tau rho delta H => gty_cumu la _ _ _ _ _ _ Hl (IA Delta tau rho delta H)) as IA'.
    pose proof (fun Delta tau rho delta H => gty_cumu lb _ _ _ _ _ _ Hl' (IB Delta tau rho delta H)) as IB'.
    pose proof (genv_gfam phi Gamma A B l WA IA' IB' Delta tau rho delta Hg TA) as Hf.
    pose proof (K_var _ _ _ Gr (cper_creflect _ _ _ _ _ Gr (nterm_var 0) C)) as Px.
    destruct (genv_bind_parts phi Gamma A B l WA IA' IB' Delta tau rho delta Hg TA TB Px) as (NA & NB & RA & RB & Na & Nb).
    pose proof (K_rb _ _ _ _ Gr RA RB) as Rp.
    split; [exact TA | split; [exact TB | split; [exact Hf |]]].
    exists (K NA NB); split; [exact Rp | split; [exact (K_nt _ _ _ _ _ Na Nb) |]].
    rewrite <- K_inst; exact (gty_rel_nbety _ _ _ _ _ _ Gr HD (genv_ty_rel _ _ _ _ _ _ _ HT Hg) Rp).
  Qed.
End Bind.

(** A Π type's clause, for [gbind_parts]. *)
Lemma gpi_clause A B rho delta Delta k P E : glu k (TPi A B) rho delta P E -> exists PA EA PB EB,
  (forall xi s, glu k A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu k B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) /\
  forall T v d, E Delta T v d -> exists T1 T2, gfam A rho delta PA EA PB Delta T1 T2.
Proof.
  intros D; destruct (glu_pi_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & _ & SE).
  exists PA, EA, PB, EB; split; [exact DA | split; [exact DB |]].
  intros T v d He; destruct (proj1 (SE _ _ _ _) He) as (_ & T1 & T2 & _ & Hf & _); exists T1, T2; exact Hf.
Qed.

(** A Σ type's clause, for [gbind_parts]. *)
Lemma gsigma_clause A B rho delta Delta k P E : glu k (TSigma A B) rho delta P E -> exists PA EA PB EB,
  (forall xi s, glu k A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) /\
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu k B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) /\
  forall T v d, E Delta T v d -> exists T1 T2, gfam A rho delta PA EA PB Delta T1 T2.
Proof.
  intros D; destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & _ & SE).
  exists PA, EA, PB, EB; split; [exact DA | split; [exact DB |]].
  intros T v d He; destruct (proj1 (SE _ _ _ _) He) as (_ & T1 & T2 & _ & Hf & _); exists T1, T2; exact Hf.
Qed.

Lemma gpi_at phi Gamma A B : wf_ty phi Gamma (TPi A B) ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B -> exists l, gbind_at TPi phi Gamma A B l.
Proof.
  intros HT; refine (gbind_at_intro TPi phi Gamma A B _ _ _ _ _ HT (proj1 (wf_pi_inv _ _ _ _ HT))).
  - reflexivity.
  - intros l rho delta P E D; destruct (gpi_clause A B rho delta [] l P E D) as (PA & EA & PB & EB & DA & DB & _).
    exists PA, EA, PB, EB; exact (conj DA DB).
  - exact (cvar0_pi A B).
  - exact (crbty_pi_of A B).
  - intros Delta T1 T2 NA NB Na Nb; exact (nt_pi _ _ _ _ _ Na Nb).
Qed.

Lemma gsigma_at phi Gamma A B : wf_ty phi Gamma (TSigma A B) ->
  gsem_ty phi Gamma A -> gsem_ty phi (A :: Gamma) B -> exists l, gbind_at TSigma phi Gamma A B l.
Proof.
  intros HT; refine (gbind_at_intro TSigma phi Gamma A B _ _ _ _ _ HT (proj1 (wf_sigma_inv _ _ _ _ HT))).
  - reflexivity.
  - intros l rho delta P E D; destruct (gsigma_clause A B rho delta [] l P E D) as (PA & EA & PB & EB & DA & DB & _).
    exists PA, EA, PB, EB; exact (conj DA DB).
  - exact (cvar0_sigma A B).
  - exact (crbty_sigma_of A B).
  - intros Delta T1 T2 NA NB Na Nb; exact (nt_sigma _ _ _ _ _ Na Nb).
Qed.

(** * Examples *)

(** [bool → bool] has its parts at the empty context. *)
Example gpi_at_bool : exists l, gbind_at TPi [] [] TBool TBool l.
Proof.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  exact (gpi_at [] [] TBool TBool (W_pi _ _ _ _ HB (W_bool _ _ (C_cons _ _ _ (C_nil []) HB)))
    (gsem_W_bool _ _) (gsem_W_bool _ _)).
Qed.
