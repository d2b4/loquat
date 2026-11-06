(** The premises of the incoherent composition from the fibers and the
    line of [B], for the aligned composition's widened tube, in C4's
    completeness model (C4's Norm, part (n3d8g7a4b),
    docs/plans/c4-norm.md): NbeKanAlign.v's [ic_kan] of the widened tube
    of [ckan_at_glue_glue] (NbeKanGlue.v), from the Kan predicates of
    [B], of the constant lines at [B⟨r'/z⟩] and [T⟨r'/z⟩], also with a
    dimension inserted, and the types at [r'] equal at every pair of
    environments reached where the cofibration holds at [r'] (part
    (n3d8h2c3a) asks no more of [B]). The fiber over the composition in [B] is Kan
    by [ckan_at_hfiber] (NbeKanFiber.v), its parts read at the stage
    with the line's dimension dropped; the last two clauses are
    NbeKanIcomContr.v's.

    Source: Written here, following C3's NbeKanIcomKan.v
    (CartesianCircle), with a level on [cteq] and [ckan_at] and C4's
    relations: the equivalences' functions are read by [cper_sigma_fst],
    where C3 unfolds its clause at Σ. C3's file follows C2's NbeKanIcomKan.v
    (CartesianGlue), written for the composition at Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.11 (p. 449),
    whose contractibility step reads the fibers of §2.7 ([HFiber] and
    equivalences, p. 443).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanIcomContr,
    CartesianUniverses.NbeKanAlign, CartesianUniverses.NbeKanFiber,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeKanExt,
    CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.ComGlueLaws, CartesianInterval.Stages,
    CartesianInterval.InstanceLaws.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Stages InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeKanIcomContr NbeKanAlign.
From Loquat.CartesianUniverses Require Import NbeKanFiber NbeKanFill NbeKanExt NbeSemDsubst ComGlueLaws.

(** * Parts read with a dimension inserted *)

Lemma ty_dswap_dshift2 X : ty_dsubst dswap (ty_dshift (ty_dshift X)) = ty_dshift (ty_dshift X).
Proof. unfold ty_dshift; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros n; reflexivity. Qed.

(** * The premises of the widened tube *)

Section IcKan.

Variables (l : nat) (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KT : forall s, Semantics.sat (dcomp s delta) (call a) ->
     forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta))))
  (KB : forall s, ckan_at l B B' (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KB0 : forall s, ckan_at l (ty_dshift (ty_dsubst1 r' B)) (ty_dshift (ty_dsubst1 r1' B'))
     (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KB1 : forall s sigma y, ckan_at l (ty_dshift (ty_dshift (ty_dsubst1 r' B)))
     (ty_dshift (ty_dshift (ty_dsubst1 r1' B')))
     (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
     (dscons y (dcomp sigma (dcomp s delta))))
  (KT0 : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) ->
     ckan_at l (ty_dshift (ty_dsubst1 r' T)) (ty_dshift (ty_dsubst1 r1' T'))
       (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
  (KT1 : forall s, Semantics.sat (dcomp s delta) (csubst1 r' a) -> forall sigma y,
     ckan_at l (ty_dshift (ty_dshift (ty_dsubst1 r' T))) (ty_dshift (ty_dshift (ty_dsubst1 r1' T')))
       (cenv_shift sigma (cenv_shift s rho)) (cenv_shift sigma (cenv_shift s rho'))
       (dscons y (dcomp sigma (dcomp s delta))))
  (HTr : forall E1 E1' D1, kreach rho rho' delta E1 E1' D1 -> Semantics.sat D1 (csubst1 r' a) ->
     cteq l (ty_dsubst1 r' T) E1 D1 (ty_dsubst1 r1' T') E1' D1)
  (HBr : forall E1 E1' D1, kreach rho rho' delta E1 E1' D1 -> Semantics.sat D1 (csubst1 r' a) ->
     cteq l (ty_dsubst1 r' B) E1 D1 (ty_dsubst1 r1' B') E1' D1).

Let W := tsplit (cshift c) t (cshift (call a)) (fill T r c t b).
Let W' := tsplit (cshift c') t' (cshift (call a')) (fill T' r1 c' t' b').
Let v := com B r r' (cor c (call a)) (unglue a f W) (unglue (csubst1 r a) (tm_dsubst1 r f) b).
Let v' := com B' r1 r1' (cor c' (call a')) (unglue a' f' W') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b').
Let F := TPi (ty_dsubst1 r' T) (ty_ren S (ty_dsubst1 r' B)).
Let F' := TPi (ty_dsubst1 r1' T') (ty_ren S (ty_dsubst1 r1' B')).

Let HW : ic_hyps l a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a'))
  W W' b b'.
Proof. exact (ica_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KT). Qed.

(** The fiber over the composition in [B] is Kan where the cofibration
    holds at [r']. *)
Lemma ick_fiber s : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  ckan_at l (ty_dshift (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v))
    (ty_dshift (hfiber (ty_dsubst1 r1' T') (ty_dsubst1 r1' B') (equiv_fun (tm_dsubst1 r1' f')) v'))
    (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta).
Proof.
  intros Ha; unfold ty_dshift at 1 2; rewrite !ty_dsubst_hfiber; fold ty_dshift tm_dshift.
  assert (Gs : cereg (cenv_shift s rho)) by apply cereg_shift, G.
  assert (Gs' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
  apply (ckan_at_hfiber _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' (KT0 s Ha)).
  - intros sigma y; rewrite !ty_dsubst_up_shift; exact (KT1 s Ha sigma y).
  - intros sigma y; rewrite !ty_dswap_dshift2; exact (KB1 s sigma y).
Qed.

(** The premises of the incoherent composition hold of the widened
    tube. *)
Theorem ic_kan_widened :
  ic_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a')) W W' b b'.
Proof.
  split; [exact KB |]; split.
  { exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G'
      (ceenv_shift_dvar _ G) (ceenv_shift_dvar _ G') (dcomp_id_l _) (KB0 dvar)). }
  split; [exact KB0 |]; split; [exact ick_fiber |]; split.
  - exact (icc_fiber_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB HTr HBr).
  - exact (icc_contr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB HTr HBr).
Qed.

End IcKan.
