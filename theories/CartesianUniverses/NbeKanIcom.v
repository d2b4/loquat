(** The incoherent composition at two Glue lines in C4's completeness
    model (C4's Norm, part (n3d8g5e2), docs/plans/c4-norm.md): the
    paper's [icom], a weak glue of the fiber's extension, is related at
    the instance at [r'] of the Glue line to the other, and, where
    [β ∨ r = r'] holds, to the other tube there, given the premises of
    composition at the two lines, [B] Kan at every later stage, and,
    where [α⟨r'/z⟩] holds, the fibers of [f⟨r'/z⟩] over the
    compositions [b'] equal, their contractions related and the fiber
    Kan, with the constant line at [B⟨r'/z⟩] Kan.

    Source: Written here, following C3's NbeKanIcom.v
    (CartesianCircle), with the premises of C4's [cper_wglue]
    (NbeKanWeak.v) and [cper_glue_l_at] (NbeKanWglue.v), the Glue type
    at [r'] equal to itself where C3 asks the lines of [T] equal, and
    without C3's line at the identity, which C4's PER laws do not ask.
    C3's file follows C2's NbeKanIcom.v (CartesianGlue) and C2's
    OpenWeakGlue.v ([ocomp_icom_glue]), for the definitions of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 ([icom],
    p. 449).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianUniverses Require Export NbeKanIcomX.
From Loquat.CartesianInterval Require Import InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Import NbeKanWeak NbeKanContr NbeSubst NbeSemDsubst NbeSubstWk
  NbeShiftLaws ComGlue NbeKanWglue NbeSemSigma NbeGlueEval.
Import ListNotations.

(** * The incoherent composition *)

Section Icom.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm)
  (r r1 r' r1' : dim) (rho rho' : cenv) (delta : stage).

Let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b.
Let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b'.
Let v := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b).
Let v' := com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b').
Let A := hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v.
Let A' := hfiber (ty_dsubst1 r1' T') (ty_dsubst1 r1' B') (equiv_fun (tm_dsubst1 r1' f')) v'.
Let k := app (snd (tm_dsubst1 r' f)) v.
Let k' := app (snd (tm_dsubst1 r1' f')) v'.

Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (K : forall s, ic_brel B B' a a' c c' f f' t t' b b' r r1 r' r1' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KW0 : ckan_at l (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B')) rho rho' delta)
  (KW : forall s, ckan_at l (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B'))
     (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (HA : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
     cteq l A (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
       A' (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)))
  (HK : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
     cper (contractible A) (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
       (ceval k (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta)))
       (ceval k' (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)))).

Let d := cor c (ceq r r').
Let d' := cor c' (ceq r1 r1').
Let h := contr_extend A k d (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) g).
Let h' := contr_extend A' k' d' (glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g').
Let gt := glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) g.
Let gt' := glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g'.

(** The extension's readings, at each later stage where [α⟨r'/z⟩] holds, from the model's Kan predicate at the fiber's constant line. *)
Lemma icom_ce_of_kan s : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  ckan_at l (ty_dshift A) (ty_dshift A') (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) ->
  ce_rel A A' d d' k k' gt gt' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta).
Proof.
  intros Hs KF.
  assert (GS : forall E sigma, cereg E -> cereg (cenv_shift sigma (cenv_shift s E)))
    by (intros; do 2 apply cereg_shift; assumption).
  destruct (icw_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K) as (_ & _ & Wd & _).
  refine (ce_rel_of_kan _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (HA s Hs) (HK s Hs) _
    (icx_gtf_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K s Hs
      (fun sigma => cteq_refl _ _ _ _ _ _ _ (GS _ sigma G) (GS _ sigma G') (HA s Hs sigma))) KF).
  intros sigma; rewrite !sat_later_iff; apply Wd.
Qed.

Hypothesis (KA : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  ce_rel A A' d d' k k' gt gt' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta)).

(** The fiber's extension, where [α⟨r'/z⟩] holds, is related to the
    other, and, where [β ∨ r = r'] holds, to the other tube's fiber. *)
Lemma icom_fiber s : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  cper A (cenv_shift s rho) (dcomp s delta) (ceval h (cenv_shift s rho) (dcomp s delta))
    (ceval h' (cenv_shift s rho') (dcomp s delta)) /\
  (Semantics.sat (dcomp s delta) d -> cper A (cenv_shift s rho) (dcomp s delta)
    (ceval h (cenv_shift s rho) (dcomp s delta))
    (ceval (glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g') (cenv_shift s rho')
       (dcomp s delta))).
Proof.
  intros Hs.
  assert (GS : forall E sigma, cereg E -> cereg (cenv_shift sigma (cenv_shift s E)))
    by (intros; do 2 apply cereg_shift; assumption).
  exact (cper_contr_extend _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (HK s Hs)
    (icx_gtf_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K s Hs
      (fun sigma => cteq_refl _ _ _ _ _ _ _ (GS _ sigma G) (GS _ sigma G') (HA s Hs sigma)))
    (KA s Hs)).
Qed.

(** The premises of weak glue's tube. *)
Lemma icom_wt : wt_hyps l (ty_dsubst1 r' B) (ty_dsubst1 r1' B') (ty_dsubst1 r' T) (csubst1 r' a)
  (csubst1 r1' a') d (tm_dsubst1 r' f) (tm_dsubst1 r1' f') h h' g g' v rho rho' delta.
Proof.
  destruct (icw_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K)
    as (WB & Wa & _ & _ & _ & Wu & Wv).
  split; [exact WB |]; split; [exact Wa |]; split; [intros s Hs; exact (proj1 (icom_fiber s Hs)) |].
  split; [exact Wu |]; split; [| exact Wv].
  intros s y Hs Hd.
  exact (icx_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) _ y Hd
    (proj2 (icom_fiber s Hs) Hd)).
Qed.

(** The compositions [b'], at the stage itself. *)
Lemma icom_base : cper (ty_dsubst1 r' B) rho delta (ceval v rho delta) (ceval v' rho' delta).
Proof.
  pose proof (icw_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift dvar _ G)
    (cereg_shift dvar _ G') (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar G G' H)
    (K dvar)) as P.
  refine (cper_eenv _ _ _ _ _ _ _ (cereg_shift dvar _ G) G (ceenv_shift_dvar _ G) (dcomp_id_l _) _).
  refine (cper_ext _ _ _ _ _ _ _ (cereg_shift dvar _ G) _ _ (creg_eval _ _ _ G) (creg_eval _ _ _ G') P);
    apply comp_eq_eval; first [apply ceenv_shift_dvar; assumption | apply dcomp_id_l].
Qed.

(** The paper's [icom]: weak glue of the fiber's extension at the
    compositions [b'], with the tube where [β ∨ r = r'] holds, is
    related to the other at the instance at [r'] of the Glue line. *)
Theorem cper_icom :
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval (icom_glue a T f B r r' c t b) rho delta)
    (ceval (icom_glue a' T' f' B' r1 r1' c' t' b') rho' delta).
Proof.
  destruct (icw_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K)
    as (_ & _ & Wd & _ & WF & _).
  exact (cper_wglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' icom_wt
    (icw_G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H) WF
    (wg_rel_of_kan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' icom_wt Wd icom_base KW0)
    (fun s => wg_rel_of_kan_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' icom_wt Wd icom_base (KW s))).
Qed.

(** Where [β ∨ r = r'] holds, the incoherent composition is related
    to the other tube there: the fiber's first component is the tube
    where [α⟨r'/z⟩] holds, and weak glue's [hcom] is the tube's
    [unglue], by the [β]-face of its own tube. *)
Theorem cper_icom_tube : Semantics.sat delta (cor c (ceq r r')) ->
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval (icom_glue a T f B r r' c t b) rho delta)
    (ceval (tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b') rho' delta).
Proof.
  intros Hd.
  assert (GS : forall s, cereg (cenv_shift s rho)) by (intros; apply cereg_shift, G).
  assert (GS' : forall s, cereg (cenv_shift s rho')) by (intros; apply cereg_shift, G').
  destruct (icw_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K) as (_ & _ & Wd & _).
  pose proof (icw_B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H) as HB0.
  (* related to this tube, which is related to the other *)
  refine (cper_trans _ _ _ _ _ _ G _
    (ict_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Hd)).
  refine (cper_glue_l_at l (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)
    (fst h)
    (hcom (ty_dsubst1 r' B) d1 d0 (cor (csubst1 r' a) d)
       (wglue_tube (csubst1 r' a) (tm_dsubst1 r' f) h d g) v)
    _ rho delta G (creg_eval _ _ _ G)
    (icw_G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H)
    (cteq_refl _ _ _ _ _ _ _ G G' HB0) _ _ _).
  - (* the fiber's first component, from the other tube's fiber *)
    intros s Hs.
    assert (Hs' : Semantics.sat (dcomp s delta) (csubst1 r' a))
      by (apply InstanceLaws.decide_csubst, Hs).
    pose proof (proj1 (cper_hfiber_parts _ _ _ _ _ _ _ _ (GS s)
      (proj2 (icom_fiber s Hs') (sat_later s _ _ Hd)))) as F.
    unfold glue_to_fiber in F.
    apply (cper_r_ccof _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS' s)) (ccof_fst_pair _ _ _ _ (GS' s)))
      in F.
    pose proof (icx_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s)
      (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) Hs
      (sat_later s _ _ Hd)) as Q.
    apply (cper_l_eq _ _ _ (ceval (fst h) (cenv_shift s rho) (dcomp s delta)));
      [apply GS | apply creg_shift, creg_eval, G | apply comp_eq_sym, comp_eq_shift_eval, G |].
    apply (cper_r_eq _ _ _ _ (ceval g (cenv_shift s rho) (dcomp s delta)));
      [apply GS | apply creg_shift, creg_eval, G | apply comp_eq_sym, comp_eq_shift_eval, G |].
    apply (cper_l_ccof _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS s))
      (ccof_sym _ _ (ccof_eval_fst _ _ _ (GS s)))).
    exact (cper_trans _ _ _ _ _ _ (GS s) F (cper_sym _ _ _ _ _ (GS s) Q)).
  - (* weak glue's [hcom], this tube's [unglue] *)
    apply (cper_r_ccof _ _ _ _ (ceval (unglue (csubst1 r' a) (tm_dsubst1 r' f) g) rho delta));
      [exact G | apply creg_unglue; apply creg_eval, G | apply ccof_eval_unglue, G |].
    exact (wglue_hcom_ung _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' icom_wt
      (wg_rel_of_kan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' icom_wt Wd icom_base KW0) Hd).
  - exact (wglue_fus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' icom_wt
      (fun s => wg_rel_of_kan_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' icom_wt Wd icom_base (KW s))).
Qed.

End Icom.
