(** Theorem 9's element in C5 (part (u1) of docs/plans/d4-d5-cons.md):
    [wglue_path (α ↦ h) (b) (β ↦ p)], the weak glue of WeakGlueTyping.v
    with the tube on [β] a path [p] ending at the base [b], not the
    constant line at [unglue g]. It is in the Glue type
    ([has_ty_wglue_path]) when [h] is in the fiber over [b] where [α]
    holds, [p] is a path to [b] where [β] holds, and [snd h] is [p]
    where both hold; where [β] holds it is [g] ([wglue_path_face]) when
    [p] starts at [unglue g] and [fst h] is [g] where both hold.

    Source: Written here, following Cohen, Coquand, Huber and Mörtberg,
    Cubical Type Theory: a constructive interpretation of the univalence
    axiom, arXiv 1611.02108v1, the proof of Theorem 9 (p. 16), its
    element [b̃ = glue [φ ↦ t] (comp^i A [φ ↦ β i, ψ ↦ α i] u)], with
    these differences: the fiber element [(t, β)] where [φ] holds is a
    premise, which the paper gets by Lemma 7; the paths end at the base,
    as C5's fibers' do, so the composition runs from 1 to 0; and the
    face is shown here, the path [α̃] not yet. The proofs are those of
    LibCubical.WeakGlueTypingRow for [wglue], with the constant tube's
    equations replaced by the path's ends, and the face by C5's [E_glue]
    and [E_glue_eta].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import WeakGlueTyping.
From Loquat.CartesianTarget Require RowWeakGlueTyping Typing.
From Loquat.CartesianInterval_Conj Require Entailment.

Import Loquat.CartesianTarget.RowWeakGlueTyping.R.

(** Close an inclusion of explicit lists of cofibrations. *)
Local Ltac inc_cof := intros ? ?; rewrite ?cshift_ctx_cons in *; simpl in *; tauto.

(** The weak glue with a path [p] on [c]. *)
Definition wglue_path (a : cof) (f : tm) (B : ty) (h b : tm) (c : cof) (p : tm) : tm :=
  glue a (fst h) (com (ty_dshift B) d1 d0 (cor a c)
    (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (papp (tm_dshift p) (dvar 0)))
    b).

(** The premises of its [com]. *)
Lemma kan_ok_wglue_path phi Gamma a T f B h b c p v :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma p (TPath (ty_dshift B) v b) ->
  tm_eq (c :: a :: phi) Gamma (snd h) p (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b) ->
  kan_ok phi Gamma (ty_dshift B) d1 d0 (cor a c)
    (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c) (papp (tm_dshift p) (dvar 0)))
    b.
Proof.
  intros HG Hh Hb Hp Eh; destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (has_ty_fiber_snd _ _ _ _ _ _ _ Hh) as Hs.
  pose proof (T_papp _ _ _ _ _ _ d1 Hs) as Hs1; rewrite ty_dsubst1_shift in Hs1.
  pose proof (E_papp1 _ _ _ _ _ _ Hs) as Es1; rewrite ty_dsubst1_shift in Es1.
  pose proof (T_papp _ _ _ _ _ _ d1 Hp) as Hp1; rewrite ty_dsubst1_shift in Hp1.
  pose proof (E_papp1 _ _ _ _ _ _ Hp) as Ep1; rewrite ty_dsubst1_shift in Ep1.
  pose proof (wf_ty_dshift _ _ _ HB) as HB'.
  set (P := papp (tm_dshift (snd h)) (dvar 0)); set (Q := papp (tm_dshift p) (dvar 0)).
  assert (Ht : has_ty (cshift (cor a c) :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit (cshift a) P (cshift c) Q) (ty_dshift B)).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HB' | inc_cof] |
      eapply has_ty_incl; [exact (has_ty_papp_shift _ _ _ _ _ _ Hs) | inc_cof] |
      eapply has_ty_incl; [exact (has_ty_papp_shift _ _ _ _ _ _ Hp) | inc_cof] |].
    eapply tm_eq_incl; [exact (tm_eq_papp_shift _ _ _ _ _ _ _ Eh) | inc_cof]. }
  try rewrite kan_ok_def.
  split; [exact HB' |]; split; [exact Ht |]; split; [now rewrite ty_dsubst1_shift |].
  rewrite tm_dsubst1_split, ty_dsubst1_shift; unfold P, Q; rewrite !papp_shift_end.
  assert (Hsp : has_ty (cor a c :: phi) Gamma (tsplit a (papp (snd h) d1) c (papp p d1)) B).
  { apply T_split; [apply E_hyp; now left | eapply wf_ty_incl; [exact HB | inc_cof] |
      eapply has_ty_incl; [exact Hs1 | inc_cof] | eapply has_ty_incl; [exact Hp1 | inc_cof] |].
    apply (E_trans _ _ _ b); [eapply tm_eq_incl; [exact Es1 | inc_cof] |].
    apply E_sym; eapply tm_eq_incl; [exact Ep1 | inc_cof]. }
  apply (tm_eq_or _ _ a c); [apply E_hyp; now left | eapply wf_ty_incl; [exact HB | inc_cof] |
    exact Hsp | eapply has_ty_incl; [exact Hb | inc_cof] | |].
  - apply (E_trans _ _ _ (papp (snd h) d1));
      [apply (E_split_l _ _ B); [eapply has_ty_incl; [exact Hsp | inc_cof] | apply E_hyp; now left] |
       eapply tm_eq_incl; [exact Es1 | inc_cof]].
  - apply (E_trans _ _ _ (papp p d1));
      [apply (E_split_r _ _ B); [eapply has_ty_incl; [exact Hsp | inc_cof] | apply E_hyp; now left] |
       eapply tm_eq_incl; [exact Ep1 | inc_cof]].
Qed.

(** Where [α] holds, the equivalence takes the first component of [h]
    to the base of [wglue_path]: its [com] is the tube there. *)
Lemma wglue_path_fun_eq phi Gamma a T f B h b c p v :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma p (TPath (ty_dshift B) v b) ->
  tm_eq (c :: a :: phi) Gamma (snd h) p (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b) ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) (fst h))
    (com (ty_dshift B) d1 d0 (cor a c)
       (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0))
          (cshift c) (papp (tm_dshift p) (dvar 0)))
       b) B.
Proof.
  intros HG Hh Hb Hp Eh.
  pose proof (has_ty_fiber_snd _ _ _ _ _ _ _ Hh) as Hs.
  pose proof (E_papp0 _ _ _ _ _ _ Hs) as Es0; rewrite ty_dsubst1_shift in Es0.
  pose proof (kan_ok_wglue_path _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh) as Hk.
  pose proof Hk as Hk'; try rewrite kan_ok_def in Hk'.
  set (P := papp (tm_dshift (snd h)) (dvar 0)) in Hk, Hk'.
  set (Q := papp (tm_dshift p) (dvar 0)) in Hk, Hk'.
  pose proof (proj1 (proj2 Hk')) as Ht; try rewrite <- cshift_ctx_cons in Ht.
  pose proof (has_ty_dsubst1 (cor a c :: phi) _ _ _ d0 Ht) as Ht0.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in Ht0; unfold P, Q in Ht0;
    rewrite !papp_shift_end in Ht0.
  pose proof (has_ty_kan phi Gamma (ty_dshift B) d1 d0 (cor a c) _ b Hk) as Hcom.
  assert (Hac : entails (a :: phi) (cor a c)) by (apply E_or_l, E_hyp; now left).
  assert (Hcom' := has_ty_cof_weaken _ a _ _ _ Hcom).
  pose proof (E_com_tube _ _ _ _ _ _ _ _ Hcom' Hac) as E.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in E; unfold P, Q in E;
    rewrite !papp_shift_end in E.
  assert (Ht0' := has_ty_cof_le _ _ _ _ Ht0 (a :: phi)
    (cof_le_cons_r _ _ _ (cof_le_tl _ _) Hac)).
  apply E_sym, (E_trans _ _ _ _ _ _ E).
  apply (E_trans _ _ _ (papp (snd h) d0)); [| exact Es0].
  apply (E_split_l _ _ B); [exact Ht0' | apply E_hyp; now left].
Qed.

(** [wglue_path] is in the Glue type. *)
Lemma has_ty_wglue_path phi Gamma a T f B h b c p v :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma p (TPath (ty_dshift B) v b) ->
  tm_eq (c :: a :: phi) Gamma (snd h) p (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b) ->
  has_ty phi Gamma (wglue_path a f B h b c p) (TGlue a T f B).
Proof.
  intros HG Hh Hb Hp Eh.
  pose proof (has_ty_kan phi Gamma (ty_dshift B) d1 d0 (cor a c) _ b
    (kan_ok_wglue_path _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh)) as Hcom.
  unfold wglue_path; apply T_glue;
    [exact HG | now rewrite ty_dsubst1_shift in Hcom | |].
  - try rewrite hfiber_def in Hh; exact (T_fst _ _ _ _ _ Hh).
  - exact (wglue_path_fun_eq _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh).
Qed.

(** Where [β] holds, [wglue_path] is [g] when [p] starts at [unglue g]
    and [h] is [(g, p)] where both hold: its [com] is [p] at [0] there,
    and the Glue type's η-law gives [g]. *)
Lemma wglue_path_face phi Gamma a T f B h b c p g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  has_ty (c :: phi) Gamma p (TPath (ty_dshift B) (unglue a f g) b) ->
  tm_eq (c :: a :: phi) Gamma (snd h) p (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b) ->
  tm_eq (c :: a :: phi) Gamma (fst h) g T ->
  tm_eq (c :: phi) Gamma (wglue_path a f B h b c p) g (TGlue a T f B).
Proof.
  intros HG Hh Hb Hg Hp Eh Ef.
  pose proof (kan_ok_wglue_path _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh) as Hk.
  pose proof (has_ty_kan phi Gamma (ty_dshift B) d1 d0 (cor a c) _ b Hk) as Hcom.
  pose proof Hk as Hk'; try rewrite kan_ok_def in Hk'.
  pose proof (proj1 (proj2 Hk')) as Ht; try rewrite <- cshift_ctx_cons in Ht.
  pose proof (has_ty_dsubst1 (cor a c :: phi) _ _ _ d0 Ht) as Ht0.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in Ht0; rewrite !papp_shift_end in Ht0.
  assert (Hcc : entails (c :: phi) (cor a c)) by (apply Loquat.CartesianInterval_Conj.Entailment.E_or_r, E_hyp; now left).
  assert (Ht0' := has_ty_cof_le _ _ _ _ Ht0 (c :: phi)
    (cof_le_cons_r _ _ _ (cof_le_tl _ _) Hcc)).
  pose proof (E_com_tube _ _ _ _ _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hcom) Hcc) as E.
  rewrite tm_dsubst1_split, ty_dsubst1_shift in E; rewrite !papp_shift_end in E.
  pose proof (E_papp0 _ _ _ _ _ _ Hp) as Ep0; rewrite ty_dsubst1_shift in Ep0.
  pose proof (wglue_path_fun_eq _ _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hp Eh) as Ea.
  apply (E_trans _ _ _ (glue a g (unglue a f g))); [| apply E_sym, Typing.E_glue_eta; exact Hg].
  unfold wglue_path; apply Typing.E_glue.
  - eapply wf_ty_incl; [exact HG | inc_cof].
  - apply E_hyp; now left.
  - apply E_hyp; now left.
  - eapply tm_eq_incl; [exact Ef | inc_cof].
  - apply (E_trans _ _ _ _ _ _ E), (E_trans _ _ _ (papp p d0)); [| exact Ep0].
    apply (E_split_r _ _ B); [exact Ht0' | apply E_hyp; now left].
  - eapply tm_eq_incl; [exact Ea | inc_cof].
Qed.
