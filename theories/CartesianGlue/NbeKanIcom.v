(** The incoherent composition at two Glue lines in C2's completeness
    model: the paper's [icom], a weak glue of the fiber's extension, is
    related at the instance at [r'] of the Glue line to the other,
    given the premises of composition at the two lines, [B] Kan at
    every later stage, and, where [α⟨r'/z⟩] holds, the fibers of
    [f⟨r'/z⟩] over the compositions [b'] equal, their contractions
    related and the fiber Kan, with the constant line at [B⟨r'/z⟩]
    Kan.

    Source: Written here, following C2's OpenWeakGlue.v
    ([ocomp_icom_glue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([icom], p. 449).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKanIcomX, CartesianGlue.NbeKanWeak,
    CartesianGlue.NbeKanFiber, CartesianGlue.NbeSubst,
    CartesianGlue.ComGlue, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianGlue Require Export NbeKanIcomX.
From Loquat.CartesianGlue Require Import NbeKanWeak NbeKanFiber NbeSubst ComGlue.
Import ListNotations.

(** * The incoherent composition *)

Section Icom.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).

Let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b.
Let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b'.
Let v := com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b).
Let v' := com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b').
Let A := hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v.
Let A' := hfiber (ty_dsubst1 r1' T') (ty_dsubst1 r1' B') (equiv_fun (tm_dsubst1 r1' f')) v'.
Let k := app (snd (tm_dsubst1 r' f)) v.
Let k' := app (snd (tm_dsubst1 r1' f')) v'.

Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (K : forall s, ckan_at B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KW0 : ckan_at (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B')) rho rho' delta)
  (KW : forall s, ckan_at (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B'))
     (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KA : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) ->
     ckan_at (ty_dshift A) (ty_dshift A') (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (HA : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
     cteq A (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
       A' (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)))
  (HK : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma,
     cper (contractible A) (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta))
       (ceval k (cenv_shift sigma (cenv_shift s rho)) (dcomp sigma (dcomp s delta)))
       (ceval k' (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)))).

(** The paper's [icom]: weak glue of the fiber's extension at the
    compositions [b'], with the tube where [β ∨ r = r'] holds, is
    related to the other at the instance at [r'] of the Glue line. *)
Theorem cper_icom :
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval (icom_glue a T f B r r' c t b) rho delta)
    (ceval (icom_glue a' T' f' B' r1 r1' c' t' b') rho' delta).
Proof.
  assert (GS : forall s, cereg (cenv_shift s rho)) by (intros; apply cereg_shift, G).
  assert (GS' : forall s, cereg (cenv_shift s rho')) by (intros; apply cereg_shift, G').
  destruct (icw_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K)
    as (WB & Wa & Wd & WT & WF & Wu & Wv).
  set (d := cor c (ceq r r')); set (d' := cor c' (ceq r1 r1')).
  set (h := contr_extend A k d (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) g)).
  set (h' := contr_extend A' k' d' (glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g')).
  (* the fiber's extension, where [α⟨r'/z⟩] holds *)
  assert (X : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) ->
    cper A (cenv_shift s rho) (dcomp s delta) (ceval h (cenv_shift s rho) (dcomp s delta))
      (ceval h' (cenv_shift s rho') (dcomp s delta)) /\
    (Semantics.sat (dcomp s delta) d -> cper A (cenv_shift s rho) (dcomp s delta)
      (ceval h (cenv_shift s rho) (dcomp s delta))
      (ceval (glue_to_fiber (csubst1 r1' a') (tm_dsubst1 r1' f') g') (cenv_shift s rho')
         (dcomp s delta)))).
  { intros s Hs.
    refine (cper_contr_extend _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s) (KA s Hs) (HA s Hs) (HK s Hs) _
      (icx_gtf_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H K s Hs)).
    intros sigma; rewrite !sat_later_iff; apply Wd. }
  (* the premises of weak glue's tube *)
  assert (W : wt_hyps (ty_dsubst1 r' B) (ty_dsubst1 r1' B') (ty_dsubst1 r' T) (csubst1 r' a)
    (csubst1 r1' a') d (tm_dsubst1 r' f) (tm_dsubst1 r1' f') h h' g g' v rho rho' delta).
  { split; [exact WB |]; split; [exact Wa |]; split; [intros s Hs; exact (proj1 (X s Hs)) |].
    split; [exact Wu |]; split; [| exact Wv].
    intros s y Hs Hd.
    exact (icx_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS' s)
      (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G' H) _ y Hd (proj2 (X s Hs) Hd)). }
  (* the compositions [b'], at the stage itself *)
  assert (Hb : cper (ty_dsubst1 r' B) rho delta (ceval v rho delta) (ceval v' rho' delta)).
  { pose proof (icw_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (GS dvar) (GS' dvar)
      (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar G G' H) (K dvar)) as P.
    refine (cper_ext _ _ _ _ _ _ _ _ _ (GS dvar) G (ceenv_shift_id _ G) (dcomp_id_l _) _ _
      (creg_eval _ _ _ G) (creg_eval _ _ _ G') P);
      apply comp_eq_eval; first [apply ceenv_shift_id; assumption | apply dcomp_id_l]. }
  exact (cper_wglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' W Wd WT WF Hb KW0 KW).
Qed.

End Icom.
