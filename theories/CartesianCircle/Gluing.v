(** A Kripke gluing relation between C3's terms, judged under no
    cofibration hypotheses, and the readings and values of its
    evaluation (Domain.v), toward the soundness of normalization by
    evaluation. Readback writes the parts of Glue types and of [glue]
    by the faces of their cofibration, which C3's syntax has no systems
    to write, and a placeholder for a neutral [unglue]'s equivalence
    (Evaluation.v), so a term is glued to a reading at [bool] when
    the reading is out of fuel or a normal form the term is related to
    (NfOf.v), whose systems relate the term's instances at the faces of
    a Glue type's cofibration to the readings there.
    At Π, Σ, path and Glue types the clauses are C2's; at the circle
    the relation is GluingS1.v's inductive [gs1]. The relation is
    closed under definedness, substitution of dimensions, and it holds
    of the reading out of fuel. Part (d6c1) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's Gluing.v (CartesianGlue), with
    its clause at [bool] as revised in C2's (d6b5), and through it
    C1c's Gluing.v (CartesianPiSigma) and Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP 33,
    2023, §7.2 (the gluing model, from p. 30). C2's departures stay:
    from the paper, a partial relation over readings by fuel, by
    recursion on shapes, a type taken by its head where the paper asks
    it judgmentally equal to a type former, Kripke over renamings and
    substitutions of dimensions where the paper's is over restricted
    weakenings; for Glue, normal forms at [bool] related by [nf_of],
    the cofibration read in the type, and the [unglue] glued at one
    stage.
    The clause at the circle departs from C2's as GluingS1.v says.

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NormalForms Fuel NfOf GluingS1.
From Loquat.CartesianCircle Require Import Injectivity Presupposition Renaming DimStability
  ContextLaws.
From Loquat.CartesianCircle Require Export StageLaws.
Import ListNotations.

(** * Skeletons of shapes *)

(** A shape with every cofibration of its Glue shapes forgotten. *)
Fixpoint shape_skel (s : shape) : shape :=
  match s with
  | SBool => SBool
  | SPi s1 s2 => SPi (shape_skel s1) (shape_skel s2)
  | SSigma s1 s2 => SSigma (shape_skel s1) (shape_skel s2)
  | SPath s1 => SPath (shape_skel s1)
  | SGlue _ s1 s2 => SGlue cbot (shape_skel s1) (shape_skel s2)
  | SS1 => SS1
  end.

Lemma shape_skel_dsubst sigma s : shape_skel (shape_dsubst sigma s) = shape_skel s.
Proof. revert sigma; induction s; intros sigma; cbn; f_equal; auto. Qed.

Lemma shape_skel_of_dsubst sigma A :
  shape_skel (shape_of (ty_dsubst sigma A)) = shape_skel (shape_of A).
Proof. now rewrite shape_of_dsubst, shape_skel_dsubst. Qed.

(** * The relation *)

(** A reading that [bool]'s elimination reads as a constant or a
    neutral: a normal form, or out of fuel. *)
Definition rnormal (a : rd) : Prop := match a with RNf _ | RBot => True | _ => False end.

Lemma rnormal_le a b : rle a b -> rnormal b -> rnormal a.
Proof. destruct a, b; simpl; easy. Qed.

(** [rglued s Δ T u a]: [u] has type [T] in [Δ] and is glued to the
    reading [a] at the shape [s]. *)
Fixpoint rglued (s : shape) (Delta : list ty) (T : ty) (u : tm) (a : rd) {struct s} : Prop :=
  has_ty [] Delta u T /\
  match s, T with
  | SBool, TBool =>
      rnormal a /\
      forall t, rnfo a = Some t -> nf_of Delta TBool u t
  | SPi s1 s2, TPi T1 T2 =>
      forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
      forall b x, vrel x x ->
      (forall sigma, rglued s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                       (tm_dsubst sigma b) (x sigma)) ->
      forall n, rglued s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2))
                  (app (tm_ren xi u) b) (vapp n (rd_ren xi a) x)
  | SSigma s1 s2, TSigma T1 T2 =>
      rglued s1 Delta T1 (fst u) (vfst a) /\
      forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
      forall x, vrel x x ->
      (forall sigma, rglued s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                       (tm_dsubst sigma (fst (tm_ren xi u))) (x sigma)) ->
      rglued s2 Delta' (ty_subst1 (fst (tm_ren xi u)) (ty_ren (up_ren xi) T2))
        (snd (tm_ren xi u)) (vsnd (rd_ren xi a) x)
  | SPath s1, TPath T1 _ _ =>
      forall r n, rglued s1 Delta (ty_dsubst1 r T1) (papp u r) (vpapp n a r)
  | SGlue _ s1 s2, TGlue c T1 f B =>
      if decide [] c then rglued s1 Delta T1 u a
      else rglued s2 Delta B (unglue c f u) (vunglue a)
  | SS1, TS1 => gs1 Delta u a
  | _, _ => False
  end.

(** [glued s Δ T u v]: [u] is glued to [v] at every stage. *)
Definition glued (s : shape) (Delta : list ty) (T : ty) (u : tm) (v : val) : Prop :=
  forall sigma, rglued s (dctx sigma Delta) (ty_dsubst sigma T) (tm_dsubst sigma u) (v sigma).

Lemma rglued_typed s Delta T u a : rglued s Delta T u a -> has_ty [] Delta u T.
Proof. destruct s; intros [H _]; exact H. Qed.

Lemma glued_typed s Delta T u v : glued s Delta T u v -> has_ty [] Delta u T.
Proof.
  intros H; pose proof (rglued_typed _ _ _ _ _ (H dvar)) as Hu.
  now rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hu.
Qed.

(** The relation sees a shape only through its skeleton. *)
Theorem rglued_skel s : forall s' Delta T u a, shape_skel s = shape_skel s' ->
  rglued s Delta T u a <-> rglued s' Delta T u a.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c s1 IH1 s2 IH2 |];
    intros [| s1' s2' | s1' s2' | s1' | c' s1' s2' |] Delta T u a E; cbn in E;
    try discriminate; try (injection E as E1 E2); try (injection E as E1);
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | d T1 f B |]; cbn [rglued]; try easy;
    apply and_iff_compat_l.
  - split; intros H xi Delta' Hxi HD b x Hxr Hx n.
    + apply (IH2 _ _ _ _ _ E2), (H _ _ Hxi HD _ _ Hxr); intros sigma.
      exact (proj2 (IH1 _ _ _ _ _ E1) (Hx sigma)).
    + apply (IH2 _ _ _ _ _ E2), (H _ _ Hxi HD _ _ Hxr); intros sigma.
      exact (proj1 (IH1 _ _ _ _ _ E1) (Hx sigma)).
  - rewrite (IH1 _ _ _ _ _ E1); apply and_iff_compat_l.
    split; intros H xi Delta' Hxi HD x Hxr Hx.
    + apply (IH2 _ _ _ _ _ E2), (H _ _ Hxi HD _ Hxr); intros sigma.
      exact (proj2 (IH1 _ _ _ _ _ E1) (Hx sigma)).
    + apply (IH2 _ _ _ _ _ E2), (H _ _ Hxi HD _ Hxr); intros sigma.
      exact (proj1 (IH1 _ _ _ _ _ E1) (Hx sigma)).
  - split; intros H r n; apply (IH1 _ _ _ _ _ E1), H.
  - destruct (decide [] d); [exact (IH1 _ _ _ _ _ E1) | exact (IH2 _ _ _ _ _ E2)].
Qed.

(** * Definedness *)

(** A reading less defined than a glued one is glued. *)
Theorem rglued_le s :
  forall Delta T u a b, rle a b -> rglued s Delta T u b -> rglued s Delta T u a.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c s1 IH1 s2 IH2 |];
    intros Delta T u a b Hab;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | d T1 f B |]; cbn [rglued]; try easy;
    intros [Hu H];
    split; try exact Hu.
  - split; [exact (rnormal_le _ _ Hab (proj1 H)) |].
    intros t Ht; apply H; exact (rnfo_le _ _ _ Hab Ht).
  - intros xi Delta' Hxi HD b' x Hxr Hx n; eapply IH2; [| exact (H _ _ Hxi HD _ _ Hxr Hx n)].
    exact (proj1 (proj2 (proj2 (fuel_mono n n (le_n n)))) _ _ _ _ (rle_ren xi _ _ Hab)
      (vle_refl x)).
  - destruct H as [H1 H2]; split; [exact (IH1 _ _ _ _ _ (rle_fst _ _ Hab) H1) |].
    intros xi Delta' Hxi HD x Hxr Hx; eapply IH2; [| exact (H2 _ _ Hxi HD _ Hxr Hx)].
    exact (rle_snd _ _ _ _ (rle_ren xi _ _ Hab) (vle_refl x)).
  - intros r n; eapply IH1; [| exact (H r n)].
    exact (proj1 (proj2 (proj2 (proj2 (fuel_mono n n (le_n n))))) _ _ r Hab).
  - destruct (decide [] d); [exact (IH1 _ _ _ _ _ Hab H) |].
    exact (IH2 _ _ _ _ _ (rle_unglue _ _ Hab) H).
  - exact (gs1_le _ _ _ H _ Hab).
Qed.

Corollary rglued_req s Delta T u a b :
  req a b -> rglued s Delta T u b -> rglued s Delta T u a.
Proof. intros [Hab _]; exact (rglued_le s Delta T u a b Hab). Qed.

Corollary glued_le s Delta T u v w : vle v w -> glued s Delta T u w -> glued s Delta T u v.
Proof. intros Hvw H sigma; exact (rglued_le _ _ _ _ _ _ (Hvw sigma) (H sigma)). Qed.

(** * Substitution of dimensions *)

Theorem glued_dsubst tau s Delta T u v :
  glued s Delta T u v ->
  glued s (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau u) (vshift tau v).
Proof.
  intros H sigma; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  exact (H (dcomp sigma tau)).
Qed.

(** * Out of fuel *)

(** Every typed term is glued, at a shape with its type's skeleton, to
    the reading out of fuel, which constrains nothing. *)
Theorem rglued_bot s : forall Delta T u,
  shape_skel (shape_of T) = shape_skel s -> has_ty [] Delta u T -> rglued s Delta T u RBot.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c s1 IH1 s2 IH2 |];
    intros Delta T u Hs Hu;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | d T1 f B |]; simpl in Hs; try discriminate;
    cbn [rglued]; split; try exact Hu.
  - split; [exact I | intros t Ht; discriminate].
  - injection Hs as E1 E2; intros xi Delta' Hxi HD b x _ Hx n.
    pose proof (rglued_typed _ _ _ _ _ (Hx dvar)) as Hb.
    rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hb.
    replace (vapp n (rd_ren xi RBot) x) with RBot by (destruct n; reflexivity).
    refine (IH2 _ _ _ _ (T_app _ _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu) Hb)).
    unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
  - injection Hs as E1 E2; split; [exact (IH1 _ _ _ E1 (T_fst _ _ _ _ _ Hu)) |].
    intros xi Delta' Hxi HD x _ Hx.
    refine (IH2 _ _ _ _ (T_snd _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu))).
    unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
  - injection Hs as E1; intros r n.
    replace (vpapp n RBot r) with RBot by (destruct n; reflexivity).
    refine (IH1 _ _ _ _ (T_papp _ _ _ _ _ _ r Hu)).
    unfold ty_dsubst1; now rewrite shape_skel_of_dsubst.
  - injection Hs as E1 E2; pose proof (has_ty_wf_ty _ _ _ _ Hu) as HW.
    destruct (decide [] d) eqn:Hd.
    + apply (IH1 _ _ _ E1), (T_conv _ _ _ _ _ Hu), TE_glue_face; [exact HW |].
      exact (decide_sound _ _ Hd).
    + destruct (wf_glue_inv _ _ _ _ _ _ HW) as (_ & _ & Hf).
      exact (IH2 _ _ _ E2 (T_unglue _ _ _ _ _ _ _ Hf Hu)).
  - exact (gs1_bot _ _ Hu).
Qed.

Corollary glued_bot Delta T u : has_ty [] Delta u T -> glued (shape_of T) Delta T u vbot.
Proof.
  intros Hu sigma; apply rglued_bot;
    [apply shape_skel_of_dsubst | exact (has_ty_dsubst sigma _ _ _ Hu)].
Qed.

(** * Examples *)

(** [true] is glued to its value at [bool], through itself. *)
Example glued_true : glued SBool [] TBool ttrue vtrue.
Proof.
  intros sigma; simpl; split; [now repeat constructor | split; [exact I |]].
  intros t Ht; injection Ht as <-; apply nf_true, E_refl; now repeat constructor.
Qed.

(** [base] is glued to its value at the circle, through itself. *)
Example glued_base : glued SS1 [] TS1 tbase vbase.
Proof.
  intros sigma; simpl; split; [now repeat constructor |].
  apply gs1_nf; [exact I |]; apply nf_base, E_refl; now repeat constructor.
Qed.
