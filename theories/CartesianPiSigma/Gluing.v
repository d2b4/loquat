(** A Kripke gluing relation between C1c's terms, judged under no
    cofibration hypotheses, and the readings and values of its
    evaluation (Domain.v), toward the soundness of normalization by
    evaluation. A term is glued to a reading at [bool] when the reading
    is out of fuel or a normal form judgmentally equal to the term; at Π when each
    application of the term, after any renaming, to a term glued to a
    regular value is glued to the reading applied to the value, at every fuel;
    at Σ when its projections are glued to the reading's; and at a path
    type when each of its applications to a dimension term is glued to
    the reading's, at every fuel. A term is glued to a value when it is
    glued, after every substitution of dimensions, to the value read at
    that stage. The relation is closed under substitution of
    dimensions, and it holds of the reading out of fuel; it is closed
    under judgmental equality and conversion in GluingConv.v.

    Source: Written here, following C1b's Gluing.v (CartesianPaths), and
    through it Hu, Jang and Pientka, Normalization by evaluation for
    modal dependent type theory, JFP 33, 2023, §7.2 (the gluing model,
    from p. 30), with the clauses at Π and Σ of OpenComputability.v's
    predicates, which are Kripke over renamings as the paper's are over
    its restricted weakenings (§7.1, p. 30). Departures:
    - The relation is partial: evaluation is by a fuel (Evaluation.v),
      and the relation constrains only the readings defined at it, so
      it is closed under the order of definedness ([rle], FuelOrder.v),
      and a normal form read back at some fuel is the term's.
    - There are no universes, so the relation is defined by recursion
      on shapes, not on a semantic type, and it does not mention the
      type's closure.
    - A reading is glued at one stage ([rglue]) and a value at every
      stage ([glue]); at Π the argument is a value, so that
      application can shift it, as [vapp] does.
    - A type is taken by its head at the shape, where the paper's
      clauses ask it judgmentally equal to a type former ("T and
      ΠT1.T2 are equivalent", pp. 32–33), so closure under judgmental
      equality is GluingConv.v's theorem; and at Π and Σ the argument
      is asked glued after every substitution of dimensions, which the
      paper has not.

    System: CartesianPiSigma. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export NormalForms Injectivity Fuel.
From Loquat.CartesianPiSigma Require Import Renaming DimStability ContextLaws SyntaxLaws
  ReadingLaws.
From Loquat.CartesianPiSigma Require Export StageLaws.
Import ListNotations.

(** * The relation *)

(** A reading that [bool]'s elimination reads as a constant or a
    neutral: a normal form, or out of fuel. *)
Definition rnormal (a : rd) : Prop := match a with RNf _ | RBot => True | _ => False end.

Lemma rnormal_le a b : rle a b -> rnormal b -> rnormal a.
Proof. destruct a, b; simpl; easy. Qed.

(** [rglue s Δ T u a]: [u] has type [T] in [Δ] and is glued to the
    reading [a] at the shape [s]. *)
Fixpoint rglue (s : shape) (Delta : list ty) (T : ty) (u : tm) (a : rd) {struct s} : Prop :=
  has_ty [] Delta u T /\
  match s, T with
  | SBool, TBool => rnormal a /\ forall t, rnfo a = Some t -> tm_eq [] Delta u t TBool
  | SPi s1 s2, TPi T1 T2 =>
      forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
      forall b x, vrel x x ->
      (forall sigma, rglue s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                       (tm_dsubst sigma b) (x sigma)) ->
      forall n, rglue s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2))
                  (app (tm_ren xi u) b) (vapp n (rd_ren xi a) x)
  | SSigma s1 s2, TSigma T1 T2 =>
      rglue s1 Delta T1 (fst u) (vfst a) /\
      forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
      forall x, vrel x x ->
      (forall sigma, rglue s1 (dctx sigma Delta') (ty_dsubst sigma (ty_ren xi T1))
                       (tm_dsubst sigma (fst (tm_ren xi u))) (x sigma)) ->
      rglue s2 Delta' (ty_subst1 (fst (tm_ren xi u)) (ty_ren (up_ren xi) T2))
        (snd (tm_ren xi u)) (vsnd (rd_ren xi a) x)
  | SPath s1, TPath T1 _ _ =>
      forall r n, rglue s1 Delta (ty_dsubst1 r T1) (papp u r) (vpapp n a r)
  | _, _ => False
  end.

(** [glue s Δ T u v]: [u] is glued to [v] at every stage. *)
Definition glue (s : shape) (Delta : list ty) (T : ty) (u : tm) (v : val) : Prop :=
  forall sigma, rglue s (dctx sigma Delta) (ty_dsubst sigma T) (tm_dsubst sigma u) (v sigma).

Lemma rglue_typed s Delta T u a : rglue s Delta T u a -> has_ty [] Delta u T.
Proof. destruct s; intros [H _]; exact H. Qed.

Lemma glue_typed s Delta T u v : glue s Delta T u v -> has_ty [] Delta u T.
Proof.
  intros H; pose proof (rglue_typed _ _ _ _ _ (H dvar)) as Hu.
  now rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hu.
Qed.

(** * Definedness *)

(** A reading less defined than a glued one is glued. *)
Theorem rglue_le s : forall Delta T u a b, rle a b -> rglue s Delta T u b -> rglue s Delta T u a.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1]; intros Delta T u a b Hab;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1]; simpl; try easy; intros [Hu H];
    split; try exact Hu.
  - split; [exact (rnormal_le _ _ Hab (proj1 H)) |].
    intros t Ht; apply H; exact (rnfo_le _ _ _ Hab Ht).
  - intros xi Delta' Hxi HD b' x Hxr Hx n; eapply IH2; [| exact (H _ _ Hxi HD _ _ Hxr Hx n)].
    exact (proj1 (proj2 (fuel_mono n n (le_n n))) _ _ _ _ (rle_ren xi _ _ Hab) (vle_refl x)).
  - destruct H as [H1 H2]; split; [exact (IH1 _ _ _ _ _ (rle_fst _ _ Hab) H1) |].
    intros xi Delta' Hxi HD x Hxr Hx; eapply IH2; [| exact (H2 _ _ Hxi HD _ Hxr Hx)].
    exact (rle_snd _ _ _ _ (rle_ren xi _ _ Hab) (vle_refl x)).
  - intros r n; eapply IH1; [| exact (H r n)].
    exact (proj1 (proj2 (proj2 (fuel_mono n n (le_n n)))) _ _ r Hab).
Qed.

Corollary rglue_req s Delta T u a b : req a b -> rglue s Delta T u b -> rglue s Delta T u a.
Proof. intros [Hab _]; exact (rglue_le s Delta T u a b Hab). Qed.

Corollary glue_le s Delta T u v w : vle v w -> glue s Delta T u w -> glue s Delta T u v.
Proof. intros Hvw H sigma; exact (rglue_le _ _ _ _ _ _ (Hvw sigma) (H sigma)). Qed.

(** * Substitution of dimensions *)

Theorem glue_dsubst tau s Delta T u v :
  glue s Delta T u v ->
  glue s (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau u) (vshift tau v).
Proof.
  intros H sigma; rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  exact (H (dcomp sigma tau)).
Qed.

(** * Out of fuel *)

(** Every typed term is glued, at its type's shape, to the reading out
    of fuel, which constrains nothing. *)
Theorem rglue_bot s : forall Delta T u,
  shape_of T = s -> has_ty [] Delta u T -> rglue s Delta T u RBot.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1]; intros Delta T u Hs Hu;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1]; simpl in Hs; try discriminate;
    simpl; split; try exact Hu.
  - split; [exact I | intros t Ht; discriminate].
  - injection Hs as E1 E2; intros xi Delta' Hxi HD b x _ Hx n.
    pose proof (rglue_typed _ _ _ _ _ (Hx dvar)) as Hb.
    rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Hb.
    replace (vapp n RBot x) with RBot by (destruct n; reflexivity).
    refine (IH2 _ _ _ _ (T_app _ _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu) Hb)).
    unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
  - injection Hs as E1 E2; split; [exact (IH1 _ _ _ E1 (T_fst _ _ _ _ _ Hu)) |].
    intros xi Delta' Hxi HD x _ Hx.
    refine (IH2 _ _ _ _ (T_snd _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu))).
    unfold ty_subst1; now rewrite shape_of_subst, shape_of_ren.
  - injection Hs as E1; intros r n.
    replace (vpapp n RBot r) with RBot by (destruct n; reflexivity).
    refine (IH1 _ _ _ _ (T_papp _ _ _ _ _ _ r Hu)).
    unfold ty_dsubst1; now rewrite shape_of_dsubst.
Qed.

Corollary glue_bot Delta T u : has_ty [] Delta u T -> glue (shape_of T) Delta T u vbot.
Proof.
  intros Hu sigma; apply rglue_bot; [apply shape_of_dsubst | exact (has_ty_dsubst sigma _ _ _ Hu)].
Qed.

(** * Examples *)

(** [true] is glued to its value at [bool]. *)
Example glue_true : glue SBool [] TBool ttrue vtrue.
Proof.
  intros sigma; simpl; split; [now repeat constructor | split; [exact I |]].
  intros t Ht; injection Ht as <-; now repeat constructor.
Qed.
