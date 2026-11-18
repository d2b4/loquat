(** The rules of sums in C5's semantic judgments (GluingSemantic.v), but for
    the eliminator: their formation, the injections and the code. A sum's
    derivation in the gluing family (Gluing.v) comes from its closure in
    the completeness model, at the total relations of its parts
    (GluingTeq.v), and the semantic judgments of the parts say that an
    instance lies in them at every renaming and later stage
    ([gsum_at_intro]), as Π's and Σ's do in GluingBindAt.v. An injection's
    payload is glued at its part at every later stage, moved along the
    completeness model from the payload's own computation to the
    projection [cout] of the injection's ([gout_sinj]), an instance of
    [gout_ccof], which GluingIdPairRule.v uses for a pair's path. The code reads
    back as the code of its parts' readbacks. Part (n5d5e3a) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingBindAt.v ([gbind_at_intro],
    a type former's parts at a glued substitution), GluingSigmaRules.v
    ([gsem_T_pair], a pair's first component moved along the model) and
    GluingCodePath.v ([gsem_T_cpath], a code's readback from its parts'),
    whose headers give the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export GluingUniv.
From Loquat.CartesianTarget Require Import GluingPiParts GluingTeq NbeRbSum
  NbeSemCodesSum NbeSumComInj.
Import ListNotations.

(** * Formation *)

(** A sum's parts at a glued substitution, at their total relations: their
    derivations, the instance's parts in them, and the instance related to
    the closure. *)
Definition gsum_at (phi : list cof) (Gamma : list ty) (A B : ty) (l : nat) : Prop :=
  forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s)) /\
    (forall xi s, glu l B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l B rho delta xi s) (gea l B rho delta xi s)) /\
    gsum_parts A B rho delta (gpa l A rho delta) (gpa l B rho delta) Delta
      (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B)) /\
    tyof (TSum A B) rho delta Delta (TSum (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B))).

Lemma gsum_at_intro phi Gamma A B : wf_ty phi Gamma (TSum A B) ->
  gsem_ty phi Gamma A -> gsem_ty phi Gamma B -> exists l, gsum_at phi Gamma A B l.
Proof.
  intros HT (la & IA) (lb & IB); destruct (wf_sum_inv _ _ _ _ HT) as (WA & WB).
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ HT)) as (k & Hk).
  pose (l := max k (max la lb)).
  assert (Hl : la <= l) by (unfold l; lia).
  assert (Hl' : lb <= l) by (unfold l; lia).
  assert (Hk' : k <= l) by (unfold l; lia).
  exists l; intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (Hk _ _ _ _ Hg) as (R & D).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ D Gr Gr) as (P0 & E0 & D0).
  destruct (glu_sum_inv _ _ _ _ _ _ _ _ D0) as (PA0 & EA0 & PB0 & EB0 & DA0 & DB0 & _).
  assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s rho Gr)).
  assert (TA : forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l A rho delta xi s) (gea l A rho delta xi s))
    by (intros xi s; exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (Rr xi s)
      (ex_intro _ _ (ex_intro _ _ (glu_cumu k _ _ _ _ _ _ Hk' (DA0 xi s)))))).
  assert (TB : forall xi s, glu l B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (gpa l B rho delta xi s) (gea l B rho delta xi s))
    by (intros xi s; exact (glu_total_of l (gels l) (fun j _ => gels_ext l j) _ _ _ (Rr xi s)
      (ex_intro _ _ (ex_intro _ _ (glu_cumu k _ _ _ _ _ _ Hk' (DB0 xi s)))))).
  pose proof (fun Delta tau rho delta H => gty_cumu la _ _ _ _ _ _ Hl (IA Delta tau rho delta H)) as IA'.
  pose proof (fun Delta tau rho delta H => gty_cumu lb _ _ _ _ _ _ Hl' (IB Delta tau rho delta H)) as IB'.
  split; [exact TA | split; [exact TB | split]].
  - split; [exact (genv_ty_rel _ _ _ _ _ _ _ WA Hg) | split; [exact (genv_ty_rel _ _ _ _ _ _ _ WB Hg) |]].
    intros sigma xi Theta Hxi HT'.
    pose proof (genv_later sigma xi _ _ _ _ _ _ _ Hg Hxi HT') as Hg'.
    rewrite !ty_later; split; [exact (gty_at _ _ _ _ _ _ (Rr xi sigma) (IA' _ _ _ _ Hg')) |
      exact (gty_at _ _ _ _ _ _ (Rr xi sigma) (IB' _ _ _ _ Hg'))].
  - destruct (gty_at _ _ _ _ _ _ Gr (IA _ _ _ _ Hg)) as (PA & EA & DA & Ha).
    destruct (gty_at _ _ _ _ _ _ Gr (IB _ _ _ _ Hg)) as (PB & EB & DB & Hb).
    destruct (glu_tyof _ _ _ _ _ _ _ DA Gr _ _ Ha) as (NA & Ra & Na & _).
    destruct (glu_tyof _ _ _ _ _ _ _ DB Gr _ _ Hb) as (NB & Rb & Nb & _).
    pose proof (crbty_sum_of _ _ _ _ _ _ (cereg_mono _ Gr) Ra Rb) as Rs.
    exists (TSum NA NB); split; [exact Rs | split; [exact (nt_sum _ _ _ _ _ Na Nb) |]].
    exact (genv_nbety _ _ _ _ _ _ _ _ HT Hg Rs).
Qed.

Theorem gsem_W_sum phi Gamma A B : wf_ty phi Gamma (TSum A B) ->
  gsem_ty phi Gamma A -> gsem_ty phi Gamma B -> gsem_ty phi Gamma (TSum A B).
Proof.
  intros HT IA IB; destruct (gsum_at_intro _ _ _ _ HT IA IB) as (l & H).
  apply (gsem_ty_intro _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TB & Hp & Hy).
  eexists; eexists; split; [exact (glu_sum _ _ _ _ _ _ _ _ _ _ _ _ TA TB (gty_same_refl _) (gtm_same_refl _)) |].
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'; cbn [ty_dsubst ty_subst] in HT' |- *.
  split; [exact Hy |]; do 2 eexists; split; [exact (TE_refl _ _ _ HT') | exact Hp].
Qed.

(** * The injections *)

(** A term glued to its own computation is glued at every later stage to
    any regular computation cofinal with it, along the completeness
    model: an injection's payload to the projection [cout] of the
    injection's, and a pair's path to the path [cidpath] read off the
    pair's (GluingIdPairRule.v). *)
Lemma gout_ccof l X rho delta PX EX Delta T t v d : cereg rho -> creg d -> ccof (ceval t rho delta) d ->
  (forall xi s, glu l X (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PX xi s) (EX xi s)) ->
  (exists k, cteq k X rho delta X rho delta) -> cper X rho delta (ceval t rho delta) (ceval t rho delta) ->
  (exists l1, gl l1 X rho delta Delta T v (ceval t rho delta)) ->
  gout EX (fun n => n) dvar Delta T v d.
Proof.
  intros Gr Rd Hc HX (k & C) Pt (l1 & Gt).
  pose proof (cper_r_ccof _ _ _ _ _ _ Gr Rd Hc Pt) as Pu.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C Pu Gt) as M.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as G1.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr G1 (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr))
    (seq_sym _ _ (dcomp_id_l _)) Rd (comp_eq_refl _) M) as M1.
  assert (L1 : l <= max l (max l1 k)) by lia.
  assert (L2 : max l1 k <= max l (max l1 k)) by lia.
  exact (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ Gr (fun xi s => glu_cumu _ _ _ _ _ _ _ L1 (HX xi s))
    (gl_cumu _ _ _ _ _ _ _ _ _ L2 M1)).
Qed.

(** An injection's payload, glued to its own computation, is glued at the
    part at every later stage to the projection of the injection's. *)
Lemma gout_sinj bp l X rho delta PX EX Delta T t v : cereg rho ->
  (forall xi s, glu l X (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PX xi s) (EX xi s)) ->
  (exists k, cteq k X rho delta X rho delta) -> cper X rho delta (ceval t rho delta) (ceval t rho delta) ->
  (exists l1, gl l1 X rho delta Delta T v (ceval t rho delta)) ->
  gout EX (fun n => n) dvar Delta T v (cout (ceval (sinj bp t) rho delta)).
Proof.
  intros Gr; apply (gout_ccof l X rho delta PX EX Delta T t v _ Gr
    (creg_out _ (creg_eval (sinj bp t) rho delta Gr)) (ccof_sym _ _ (ccof_out_sinj bp t rho delta Gr))).
Qed.

(** The rule of either injection, by the part [bp] it injects into. *)
Theorem gsem_T_sinj bp phi Gamma A B t : wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  has_ty phi Gamma t (spart bp A B) -> gsem_ty phi Gamma A -> gsem_ty phi Gamma B ->
  gsem_tm phi Gamma t (spart bp A B) -> gsem_tm phi Gamma (sinj bp t) (TSum A B).
Proof.
  intros WA WB Tt IA IB It.
  pose proof (W_sum _ _ _ _ WA WB) as HT.
  assert (Ts : has_ty phi Gamma (sinj bp t) (TSum A B)) by (destruct bp; [apply T_inl | apply T_inr]; assumption).
  assert (WX : wf_ty phi Gamma (spart bp A B)) by (destruct bp; assumption).
  assert (IX : gsem_ty phi Gamma (spart bp A B)) by (destruct bp; assumption).
  destruct (gsum_at_intro _ _ _ _ HT IA IB) as (l & H).
  apply (gsem_tm_intro _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TB & Hp & Hy).
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ts) as Tl.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HT) as HT'.
  pose proof (creg_eval (sinj bp t) _ delta Gr) as Rc.
  pose proof (gsem_tm_inst _ _ _ _ IX It _ _ _ _ Hg) as Gt.
  pose proof (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WX) Hg) as C.
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tt Hg) as Pt.
  eexists; eexists; split; [exact (glu_sum _ _ _ _ _ _ _ _ _ _ _ _ TA TB (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst] in Tl, HT' |- *.
  split; [exact (Logic.conj Rc (Logic.conj Tl Hy)) |].
  do 2 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hp |]].
  pose proof (cpart_sinj bp t rho delta) as Hc.
  pose proof (Typing.E_refl _ _ _ _ Tl) as El.
  destruct bp; [left | right; left]; (split; [exact Hc |]); eexists; (split; [exact El |]).
  - exact (gout_sinj true _ _ _ _ _ _ _ _ _ _ Gr TA C Pt Gt).
  - exact (gout_sinj false _ _ _ _ _ _ _ _ _ _ Gr TB C Pt Gt).
Qed.

Corollary gsem_T_inl phi Gamma A B t : wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  has_ty phi Gamma t A -> gsem_ty phi Gamma A -> gsem_ty phi Gamma B ->
  gsem_tm phi Gamma t A -> gsem_tm phi Gamma (tinl t) (TSum A B).
Proof. exact (gsem_T_sinj true phi Gamma A B t). Qed.

Corollary gsem_T_inr phi Gamma A B t : wf_ty phi Gamma A -> wf_ty phi Gamma B ->
  has_ty phi Gamma t B -> gsem_ty phi Gamma A -> gsem_ty phi Gamma B ->
  gsem_tm phi Gamma t B -> gsem_tm phi Gamma (tinr t) (TSum A B).
Proof. exact (gsem_T_sinj false phi Gamma A B t). Qed.

(** * The code *)

Theorem gsem_T_csum phi Gamma l a b : has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
  gsem_tm phi Gamma a (TU l) -> gsem_tm phi Gamma b (TU l) -> gsem_tm phi Gamma (csum a b) (TU l).
Proof.
  intros Ha Hb Ga Gb; pose proof (T_csum _ _ _ _ _ Ha Hb) as Ht.
  apply (gsem_code _ _ _ (TSum (TEl a) (TEl b))).
  - intros n rho delta; reflexivity.
  - exact Ht.
  - exact (gsem_W_sum _ _ _ _ (W_sum _ _ _ _ (W_El _ _ _ _ Ha) (W_El _ _ _ _ Hb))
      (gsem_W_El _ _ _ _ Ha Ga) (gsem_W_El _ _ _ _ Hb Gb)).
  - exact (TE_sym _ _ _ _ (TE_El_sum _ _ _ _ _ Ht)).
  - intros Delta tau rho delta Hg m n Hn; pose proof Hg as (_ & _ & _ & Gr & _).
    destruct (gsem_univ_read _ _ _ _ _ _ _ _ Ha Ga Hg) as (ta & Ua & Na).
    destruct (gsem_univ_read _ _ _ _ _ _ _ _ Hb Gb Hg) as (tb & Ub & Nb).
    pose proof (urb_csum _ _ _ _ _ _ _ Gr Ua Ub) as U.
    rewrite (urb_read_eq _ _ _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ Gr)) Hn U).
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ht) as Ti; cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Ti |- *.
    exact (nf_csum _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ Ti) Na Nb).
Qed.

(** * Examples *)

(** [inl true] is glued at [bool + bool] in the empty context. *)
Example gsem_inl_true : gsem_tm [] [] (tinl ttrue) (TSum TBool TBool).
Proof.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  exact (gsem_T_inl _ _ _ _ _ HB HB (T_true _ _ (C_nil [])) (gsem_W_bool _ _) (gsem_W_bool _ _) (gsem_T_true _ _)).
Qed.

(** The code of [bool + bool] is glued at the first universe. *)
Example gsem_T_csum_bool : gsem_tm [] [] (csum (cbool 0) (cbool 0)) (TU 0).
Proof.
  pose proof (T_cbool [] [] 0 (C_nil _)) as Ta.
  exact (gsem_T_csum _ _ _ _ _ Ta Ta (gsem_T_cbool _ _ _ (C_nil _)) (gsem_T_cbool _ _ _ (C_nil _))).
Qed.
