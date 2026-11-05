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
    relations: C4's [fiber_ok] also asks the fiber's parts at renamings
    after later stages, which NbeReach.v's [kreach_cper_eval] gives from
    the parts at the stage where the cofibration holds at [r'], and the
    equivalences' functions are read by [cper_sigma_fst], where C3
    unfolds its clause at Σ. C3's file follows C2's NbeKanIcomKan.v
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

Lemma ty_dshift_pi_fun T B : TPi (ty_dshift T) (ty_ren S (ty_dshift B)) = ty_dshift (TPi T (ty_ren S B)).
Proof. unfold ty_dshift; cbn [ty_dsubst]; rewrite ty_dsubst_ren; reflexivity. Qed.

Lemma ty_dswap_dshift2 X : ty_dsubst dswap (ty_dshift (ty_dshift X)) = ty_dshift (ty_dshift X).
Proof. unfold ty_dshift; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros n; reflexivity. Qed.

(** Two terms related at a stage shifted by the identity are related at
    the stage. *)
Lemma cper_eval_shift_dvar X E E' D t t' : cereg E -> cereg E' ->
  cper X (cenv_shift dvar E) (dcomp dvar D)
    (ceval t (cenv_shift dvar E) (dcomp dvar D)) (ceval t' (cenv_shift dvar E') (dcomp dvar D)) ->
  cper X E D (ceval t E D) (ceval t' E' D).
Proof.
  intros G G' P.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) (dcomp_id_l _)) in P.
  exact (cper_ext _ _ _ _ _ _ _ G (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ G) (dcomp_id_l _))
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ G') (dcomp_id_l _)) (creg_eval _ _ _ G) (creg_eval _ _ _ G') P).
Qed.

(** The parts of a fiber whose line is constant, at a stage that drops
    the line's dimension to [D], are its parts at [D]. *)
Lemma fiber_at_dshift l T B F v E D D' : cereg E -> seq (dcomp D' dshift) D ->
  fiber_at l T B F v E D -> fiber_at l (ty_dshift T) (ty_dshift B) (tm_dshift F) (tm_dshift v) E D'.
Proof.
  intros G Q (HB & HF & Hv).
  assert (L : forall X w, cper X E D (ceval w E D) (ceval w E D) ->
    cper (ty_dshift X) E D' (ceval (tm_dshift w) E D') (ceval (tm_dshift w) E D')).
  { intros X w P; unfold ty_dshift; apply (proj2 (cper_ty_dsubst _ _ _ _ _ _ G)).
    apply (proj2 (cper_l_dsubst _ _ _ _ w dshift _ _ D G G (creg_eval _ _ _ G) Q)).
    apply (proj2 (cper_r_dsubst _ _ _ _ w dshift _ _ D G G (creg_eval _ _ _ G) Q)).
    exact (cper_eenv _ _ _ _ _ _ _ G G (ceenv_refl _) (seq_sym _ _ Q) P). }
  split; [| split; [rewrite ty_dshift_pi_fun; apply L, HF | apply L, Hv]].
  unfold ty_dshift; apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G)).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G G G G (ceenv_refl _) (seq_sym _ _ Q) (ceenv_refl _)
    (seq_sym _ _ Q) HB).
Qed.

(** The parts of a fiber whose line is constant are valid at every
    point of the line where they are valid at every later stage and at
    every renaming after one. *)
Lemma fiber_ok_dshift l T B F v E D : cereg E ->
  (forall sigma, fiber_at l T B F v (cenv_shift sigma E) (dcomp sigma D)) ->
  (forall xi sigma, fiber_at l T B F v (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)) ->
  fiber_ok l (ty_dshift T) (ty_dshift B) (tm_dshift F) (tm_dshift v) E D.
Proof.
  intros G H1 H2; split.
  - intros sigma x; apply (fiber_at_dshift _ _ _ _ _ _ (dcomp sigma D));
      [apply cereg_shift, G | apply dshift_seq | apply H1].
  - intros xi sigma x; apply (fiber_at_dshift _ _ _ _ _ _ (dcomp sigma D));
      [apply cereg_ren, cereg_shift, G | intros n; reflexivity | apply H2].
Qed.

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

Let GS s sigma E : cereg E -> cereg (cenv_shift sigma (cenv_shift s E)).
Proof. intros; apply cereg_shift, cereg_shift; assumption. Qed.

Let KS s sigma : kreach rho rho' delta (cenv_shift sigma (cenv_shift s rho))
  (cenv_shift sigma (cenv_shift s rho')) (dcomp sigma (dcomp s delta)).
Proof. apply kreach_shift, kreach_shift, kreach_refl. Qed.

(** The two function types at [r'] are equal at every pair reached
    where the cofibration holds there. *)
Lemma ick_fun_ty E1 E1' D1 : kreach rho rho' delta E1 E1' D1 -> Semantics.sat D1 (csubst1 r' a) ->
  cteq l F E1 D1 F' E1' D1.
Proof.
  intros K Ha; destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
  apply (cteq_fun_reached _ _ _ _ _ _ _ _ G1 G1'); intros E2 E2' D2 K2.
  - apply HTr; [exact (kreach_trans _ _ _ _ _ _ _ _ _ K K2) | exact (kreach_sat _ _ _ _ _ _ _ Ha K2)].
  - exact (HBr _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ K K2) (kreach_sat _ _ _ _ _ _ _ Ha K2)).
Qed.

(** The functions of the two equivalences at [r'], related at the left
    function type. *)
Lemma ick_fun s sigma : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  let E := cenv_shift sigma (cenv_shift s rho) in let E' := cenv_shift sigma (cenv_shift s rho') in
  let D := dcomp sigma (dcomp s delta) in
  cper F E D (ceval (equiv_fun (tm_dsubst1 r' f)) E D) (ceval (equiv_fun (tm_dsubst1 r1' f')) E' D).
Proof.
  intros Ha E E' D; pose proof (GS s sigma _ G) as GE; pose proof (GS s sigma _ G') as GE'.
  pose proof (icc_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW s sigma Ha) as P.
  destruct (cper_reg _ _ _ _ _ P) as (Rf & Rf').
  assert (PF : cper F E D (cfst (ceval (tm_dsubst1 r' f) E D)) (cfst (ceval (tm_dsubst1 r1' f') E' D))).
  { refine (cper_sigma_fst _ _ _ _ _ _ _ _ GE _ _ (ccof_refl _) (ccof_refl _) P); apply creg_fst; assumption. }
  unfold equiv_fun.
  refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_eval_fst _ _ _ GE)) _).
  exact (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (ccof_sym _ _ (ccof_eval_fst _ _ _ GE')) PF).
Qed.

(** The fiber's parts at every pair reached from a stage where the
    cofibration holds at [r']. *)
Lemma ick_reached s E1 E1' D1 : Semantics.sat (dcomp s delta) (csubst1 r' a) ->
  kreach (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) E1 E1' D1 ->
  cteq l (ty_dsubst1 r' B) E1 D1 (ty_dsubst1 r1' B') E1' D1 /\ cteq l F E1 D1 F' E1' D1 /\
  cper F E1 D1 (ceval (equiv_fun (tm_dsubst1 r' f)) E1 D1) (ceval (equiv_fun (tm_dsubst1 r1' f')) E1' D1) /\
  cper (ty_dsubst1 r' B) E1 D1 (ceval v E1 D1) (ceval v' E1' D1).
Proof.
  intros Ha K.
  assert (Gs : cereg (cenv_shift s rho)) by apply cereg_shift, G.
  assert (Gs' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
  assert (Ks : kreach rho rho' delta (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta))
    by apply kreach_shift, kreach_refl.
  assert (HF : forall E2 E2' D2, kreach (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) E2 E2' D2 ->
    cteq l F E2 D2 F' E2' D2).
  { intros E2 E2' D2 K2; apply ick_fun_ty;
      [exact (kreach_trans _ _ _ _ _ _ _ _ _ Ks K2) | exact (kreach_sat _ _ _ _ _ _ _ Ha K2)]. }
  assert (HB : forall E2 E2' D2, kreach (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) E2 E2' D2 ->
    cteq l (ty_dsubst1 r' B) E2 D2 (ty_dsubst1 r1' B') E2' D2)
    by (intros E2 E2' D2 K2;
        exact (HBr _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ Ks K2) (kreach_sat _ _ _ _ _ _ _ Ha K2))).
  split; [exact (HB _ _ _ K) | split; [exact (HF _ _ _ K) | split]].
  - apply (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ Gs Gs' HF); [| exact K].
    exact (cper_eval_shift_dvar _ _ _ _ _ _ Gs Gs' (ick_fun s dvar Ha)).
  - apply (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ Gs Gs' HB); [| exact K].
    exact (cper_eval_shift_dvar _ _ _ _ _ _ Gs Gs'
      (icc_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB s dvar)).
Qed.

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
  assert (L : forall E1 E1' D1, kreach (cenv_shift s rho) (cenv_shift s rho') (dcomp s delta) E1 E1' D1 ->
    fiber_at l (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) v E1 D1 /\
    fiber_at l (ty_dsubst1 r1' T') (ty_dsubst1 r1' B') (equiv_fun (tm_dsubst1 r1' f')) v' E1' D1).
  { intros E1 E1' D1 K; destruct (kreach_reg _ _ _ _ _ _ Gs Gs' K) as (G1 & G1').
    destruct (ick_reached s _ _ _ Ha K) as (CB & CF & PF & Pv); split.
    - split; [exact (cteq_refl _ _ _ _ _ _ _ G1 G1' CB) |].
      split; [exact (cper_refl _ _ _ _ _ G1 PF) | exact (cper_refl _ _ _ _ _ G1 Pv)].
    - split; [exact (cteq_refl _ _ _ _ _ _ _ G1' G1 (cteq_sym _ _ _ _ _ _ _ G1 G1' CB)) |].
      split; [exact (cper_refl_r _ _ _ _ _ G1' (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 G1' CF) PF)) |].
      exact (cper_refl_r _ _ _ _ _ G1' (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G1 G1' CB) Pv)). }
  apply (ckan_at_hfiber _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' (KT0 s Ha)).
  - intros sigma y; rewrite !ty_dsubst_up_shift; exact (KT1 s Ha sigma y).
  - intros sigma y; rewrite !ty_dswap_dshift2; exact (KB1 s sigma y).
  - apply (fiber_ok_dshift _ _ _ _ _ _ _ Gs).
    + intros sigma; exact (proj1 (L _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)))).
    + intros xi sigma; exact (proj1 (L _ _ _ (kreach_ren1 _ _ _ xi sigma))).
  - apply (fiber_ok_dshift _ _ _ _ _ _ _ Gs').
    + intros sigma; exact (proj2 (L _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)))).
    + intros xi sigma; exact (proj2 (L _ _ _ (kreach_ren1 _ _ _ xi sigma))).
Qed.

(** The premises of the incoherent composition hold of the widened
    tube. *)
Theorem ic_kan_widened :
  ic_kan l a T f B a' T' f' B' rho rho' delta r r1 r' r1' (cor c (call a)) (cor c' (call a')) W W' b b'.
Proof.
  split; [exact KB |]; split.
  { exact (ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G'
      (ceenv_shift_id _ G) (ceenv_shift_id _ G') (dcomp_id_l _) (KB0 dvar)). }
  split; [exact KB0 |]; split; [exact ick_fiber |]; split.
  - exact (icc_fiber_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB HTr HBr).
  - exact (icc_contr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HW KB HTr HBr).
Qed.

End IcKan.
