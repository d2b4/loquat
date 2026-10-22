(** The clause of C2's fundamental lemma of open terms for an equality
    of types, for path and Glue types, systems and absurdity: the
    computability of the two sides at every instance and computable
    substitution ([ofund_ty]) passes between them, given it for the
    parts of the equality, and for its terms the term clause
    [ofund_tm].

    Source: Written here, beside Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), whose
    [Γ ⊨ a : A] includes the computability of [A] (Remark 4.2 (5),
    p. 17), as [ofund_tm] does, and OpenTypeEq.v, whose cases for Π and
    Σ types these complete.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.OpenTypeEq, CartesianInterval.InstanceLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export OpenTypeEq.
From Loquat.CartesianInterval Require InstanceLaws.
Import ListNotations.

(** * The term clause *)

(** [ofund_tm φ Γ t A]: at every instance satisfying [φ] and every
    computable substitution, the type is computable and the term is
    computable in it. *)
Definition ofund_tm (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall rho tau Delta, sat rho phi -> osub tau (dctx rho Gamma) Delta ->
  ocompty Delta (ty_subst tau (ty_dsubst rho A)) /\
  ocomp Delta (ty_subst tau (ty_dsubst rho A)) (tm_subst tau (tm_dsubst rho t)).

(** * Path types *)

(** The line of a computable path type is computable under the
    dimension's binder. *)
Lemma ofund_ty_path_line phi Gamma A a0 a1 :
  ofund_ty phi Gamma (TPath A a0 a1) -> ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A.
Proof.
  intros H rho tau Delta Hs Hos.
  set (rho' := fun n => rho (S n)).
  assert (E : forall n, dscons (rho 0) rho' n = rho n) by (intros [|n]; reflexivity).
  assert (EG : dctx rho (dshift_ctx Gamma) = dctx rho' Gamma).
  { rewrite <- (dctx_dscons_dshift (rho 0) rho').
    apply map_ext; intros B; symmetry; apply ty_dsubst_ext, E. }
  assert (Hs' : sat rho' phi).
  { apply (InstanceLaws.sat_unshift _ (rho 0)), (InstanceLaws.sat_seq rho);
      [intros n; symmetry; apply E | exact Hs]. }
  rewrite EG in Hos.
  pose proof (H rho' tau Delta Hs' Hos) as HP; cbn [ty_dsubst ty_subst] in HP.
  apply ocompty_path in HP; destruct HP as (_ & _ & HL & _).
  specialize (HL dvar (rho 0)); rewrite ty_binder_inst, dctx_id in HL.
  erewrite ty_subst_ext, ty_dsubst_ext in HL; [exact HL | |].
  - intros [|n]; cbn; [reflexivity | apply dsubst_id].
  - intros n; apply tm_dsubst_id.
Qed.

(** Computability passes from a path type to an equal one whose line
    it passes to, with endpoints computable at types equal to its. *)
Lemma ofund_ty_path_conv phi Gamma A A' a0 a0' a1 a1' X0 X1 :
  ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1') ->
  (ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
   ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A') ->
  ofund_tm phi Gamma a0' X0 -> ty_eq phi Gamma X0 (ty_dsubst1 d0 A') ->
  ofund_tm phi Gamma a1' X1 -> ty_eq phi Gamma X1 (ty_dsubst1 d1 A') ->
  ofund_ty phi Gamma (TPath A a0 a1) -> ofund_ty phi Gamma (TPath A' a0' a1').
Proof.
  intros EP IA H0 E0 H1 E1 HP rho tau Delta Hs Hos.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EP)) as HwP.
  pose proof (osub_ok _ _ _ Hos) as Hok.
  pose proof (wf_ty_os _ _ _ _ _ Hs Hok (proj1 Hos) _ HwP) as Hw.
  (* An endpoint, converted to the second line's. *)
  assert (Hconv : forall r a X, ofund_tm phi Gamma a X -> ty_eq phi Gamma X (ty_dsubst1 r A') ->
    ocomp Delta (ty_dsubst1 (dsubst rho r) (ty_subst (dlift tau) (ty_dsubst (dup rho) A')))
      (tm_subst tau (tm_dsubst rho a))).
  { intros r a X Ha Er; pose proof (proj2 (Ha rho tau Delta Hs Hos)) as K.
    apply (ty_eq_os _ _ _ _ _ Hs Hok (proj1 Hos)) in Er.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in Er.
    exact (ocomp_conv _ _ _ _ (proj1 Hos) Er K). }
  cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_path.
  split; [exact (proj1 Hos) | split; [exact Hw | split;
    [| split; [exact (Hconv _ _ _ H0 E0) | exact (Hconv _ _ _ H1 E1)]]]].
  intros rho' r; rewrite ty_binder_inst.
  destruct (binder_inst phi Gamma rho tau Delta rho' r Hs Hos) as [Hs' Hos'].
  exact (IA (ofund_ty_path_line _ _ _ _ _ HP) _ _ _ Hs' Hos').
Qed.

(** Two path types equal by [TE_path]'s premises, whose lines pass
    computability both ways and whose endpoints are computable, pass
    it both ways. *)
Theorem ofund_ty_path_eq phi Gamma A A' a0 a0' a1 a1' :
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  (ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A <->
   ofund_ty (cshift_ctx phi) (dshift_ctx Gamma) A') ->
  ofund_tm phi Gamma a0 (ty_dsubst1 d0 A) -> ofund_tm phi Gamma a0' (ty_dsubst1 d0 A) ->
  ofund_tm phi Gamma a1 (ty_dsubst1 d1 A) -> ofund_tm phi Gamma a1' (ty_dsubst1 d1 A) ->
  ofund_ty phi Gamma (TPath A a0 a1) <-> ofund_ty phi Gamma (TPath A' a0' a1').
Proof.
  intros EA E0 E1 IA H0 H0' H1 H1'.
  pose proof (TE_path _ _ _ _ _ _ _ _ EA E0 E1) as EP.
  assert (Er : forall r, ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A'))
    by (intros r; exact (ty_eq_dsubst1 _ _ _ _ r EA)).
  assert (Err : forall r, ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A))
    by (intros r; exact (TE_trans _ _ _ _ _ (Er r) (TE_sym _ _ _ _ (Er r)))).
  split.
  - exact (ofund_ty_path_conv _ _ _ _ _ _ _ _ _ _ EP (proj1 IA) H0' (Er d0) H1' (Er d1)).
  - exact (ofund_ty_path_conv _ _ _ _ _ _ _ _ _ _ (TE_sym _ _ _ _ EP) (proj2 IA)
      H0 (Err d0) H1 (Err d1)).
Qed.

(** * Glue types *)

(** A computable Glue type's base and partial type are computable. *)
Lemma ofund_ty_glue_parts phi Gamma a T f B :
  ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma B /\ ofund_ty (a :: phi) Gamma T.
Proof.
  intros H; split; intros rho tau Delta Hs Hos.
  - pose proof (H rho tau Delta Hs Hos) as HG; cbn [ty_dsubst ty_subst] in HG.
    destruct (proj1 (ocompty_glue _ _ _ _ _) HG) as (_ & _ & HB & _).
    specialize (HB dvar); rewrite dctx_id, ty_dsubst_id in HB; exact HB.
  - pose proof (H rho tau Delta (InstanceLaws.sat_tl _ _ _ Hs) Hos) as HG.
    cbn [ty_dsubst ty_subst] in HG.
    destruct (proj1 (ocompty_glue _ _ _ _ _) HG) as (_ & _ & _ & HT).
    destruct (HT dvar) as [HT' _]; [rewrite csubst_id; apply Hs; left; reflexivity |].
    rewrite dctx_id, ty_dsubst_id in HT'; exact HT'.
Qed.

(** An instance and a computable substitution followed by [ρ'], as the
    instance [ρ'∘ρ] and a computable substitution. *)
Lemma osub_dstage rho tau Gamma Delta rho' :
  osub tau (dctx rho Gamma) Delta ->
  osub (fun n => tm_dsubst rho' (tau n)) (dctx (fun m => dsubst rho' (rho m)) Gamma)
    (dctx rho' Delta).
Proof. intros Hos; rewrite <- dctx_comp; now apply osub_dsubst. Qed.

Lemma ofund_ty_stage phi Gamma A rho tau Delta rho' :
  ofund_ty phi Gamma A -> sat (fun m => dsubst rho' (rho m)) phi ->
  osub tau (dctx rho Gamma) Delta ->
  ocompty (dctx rho' Delta) (ty_dsubst rho' (ty_subst tau (ty_dsubst rho A))).
Proof.
  intros H Hs Hos; rewrite ty_dsubst_subst, ty_dsubst_comp.
  exact (H _ _ _ Hs (osub_dstage _ _ _ _ rho' Hos)).
Qed.

Lemma ofund_ty_glue_conv phi Gamma a a' T T' f f' B B' :
  ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B') ->
  entails (a' :: phi) a -> ty_eq (a :: phi) Gamma T T' -> ty_eq phi Gamma B B' ->
  (ofund_ty (a :: phi) Gamma T -> ofund_ty (a :: phi) Gamma T') ->
  (ofund_ty phi Gamma B -> ofund_ty phi Gamma B') ->
  ofund_tm (a :: phi) Gamma f' (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B) -> ofund_ty phi Gamma (TGlue a' T' f' B').
Proof.
  intros EG Ha ET EB IT IB Hf HG rho tau Delta Hs Hos.
  destruct (ty_eq_wf_ty _ _ _ _ EG) as [HwG HwG'].
  destruct (wf_glue_inv _ _ _ _ _ _ HwG) as (HwB & HwT & _).
  destruct (ofund_ty_glue_parts _ _ _ _ _ _ HG) as [HB HT].
  pose proof (wf_ty_os _ _ _ _ _ Hs (osub_ok _ _ _ Hos) (proj1 Hos) _ HwG') as Hw.
  cbn [ty_dsubst ty_subst] in Hw |- *; apply ocompty_glue.
  split; [exact (proj1 Hos) | split; [exact Hw | split]].
  - intros rho'; apply ocompty_dsubst; exact (IB HB rho tau Delta Hs Hos).
  - (* At a stage where [a'] holds, so does [a]. *)
    intros rho' Ha'.
    set (rho'' := fun m => dsubst rho' (rho m)).
    assert (Hs'' : sat rho'' phi) by exact (sat_comp _ _ _ Hs).
    assert (Hs' : sat rho'' (a :: phi)).
    { apply sat_cons; [exact Hs'' |]. apply (sat_entails _ (a' :: phi)); [| exact Ha].
      apply sat_cons; [exact Hs'' |]. unfold rho''; rewrite <- csubst_comp; exact Ha'. }
    split; [exact (ofund_ty_stage _ _ _ _ _ _ _ (IT HT) Hs' Hos) |].
    pose proof (osub_dstage _ _ _ _ rho' Hos) as Hos'.
    destruct (Hf _ _ _ Hs' Hos') as [_ K].
    assert (EE : ty_eq (a :: phi) Gamma (equiv T B) (equiv T' B')).
    { apply equiv_eq; [exact HwT | exact (wf_ty_cof_cons _ _ _ _ HwB) | exact ET |
        exact (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl _ _))]. }
    pose proof (ty_eq_os _ _ _ _ _ Hs' (osub_ok _ _ _ Hos') (proj1 Hos') _ _ EE) as E'.
    pose proof (ocomp_conv _ _ _ _ (proj1 Hos') E' K) as K'.
    rewrite !ty_dsubst_subst, !ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
    rewrite ty_dsubst_equiv, ty_subst_equiv in K'; exact K'.
Qed.

(** Two Glue types equal by [TE_glue]'s premises, the first computable,
    whose parts pass computability and whose second equivalence is
    computable, pass it both ways. *)
Theorem ofund_ty_glue_eq phi Gamma a a' T T' f f' B B' :
  wf_ty phi Gamma (TGlue a T f B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
  ty_eq phi Gamma B B' ->
  (ofund_ty (a :: phi) Gamma T <-> ofund_ty (a :: phi) Gamma T') ->
  (ofund_ty phi Gamma B <-> ofund_ty phi Gamma B') ->
  ofund_tm (a :: phi) Gamma f' (equiv T B) ->
  ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma (TGlue a T f B) <-> ofund_ty phi Gamma (TGlue a' T' f' B').
Proof.
  intros Hw Ha Ha' ET Ef EB IT IB Hf HG; split; [intros _ | intros _; exact HG].
  exact (ofund_ty_glue_conv _ _ _ _ _ _ _ _ _ _
    (TE_glue _ _ _ _ _ _ _ _ _ _ Hw Ha Ha' ET Ef EB) Ha' ET EB (proj1 IT) (proj1 IB) Hf HG).
Qed.

(** A computable Glue type whose cofibration holds and its partial
    type pass computability both ways. *)
Theorem ofund_ty_glue_face phi Gamma a T f B :
  entails phi a -> ofund_ty phi Gamma (TGlue a T f B) ->
  ofund_ty phi Gamma (TGlue a T f B) <-> ofund_ty phi Gamma T.
Proof.
  intros Ha HG; split; [intros _ | intros _; exact HG].
  intros rho tau Delta Hs Hos.
  apply (proj2 (ofund_ty_glue_parts _ _ _ _ _ _ HG) _ _ _); [| exact Hos].
  exact (sat_cons _ _ _ Hs (sat_entails _ _ _ Hs Ha)).
Qed.

(** * Systems and absurdity *)

(** No instance satisfies absurd hypotheses. *)
Theorem ofund_ty_absurd phi Gamma A B :
  entails phi cbot -> ofund_ty phi Gamma A <-> ofund_ty phi Gamma B.
Proof.
  intros Hb; split; intros _ rho tau Delta Hs _;
    destruct (InstanceLaws.sat_absurd _ _ Hs Hb).
Qed.

(** Computability under hypotheses holds under more. *)
Lemma ofund_ty_cons phi Gamma a A :
  ofund_ty phi Gamma A -> ofund_ty (a :: phi) Gamma A.
Proof. intros H rho tau Delta Hs; exact (H rho tau Delta (InstanceLaws.sat_tl _ _ _ Hs)). Qed.

(** Computability under each side of a disjunction that holds. *)
Lemma ofund_ty_or phi Gamma a b A :
  entails phi (cor a b) -> ofund_ty (a :: phi) Gamma A -> ofund_ty (b :: phi) Gamma A ->
  ofund_ty phi Gamma A.
Proof.
  intros Hab Ha Hb rho tau Delta Hs.
  destruct (InstanceLaws.split_stage _ _ _ _ Hs Hab) as [[_ Hs'] | [_ Hs']];
    [exact (Ha _ _ _ Hs') | exact (Hb _ _ _ Hs')].
Qed.

(** Two types equal by [TE_split]'s premises, passing computability
    both ways under each side of the disjunction, pass it both ways. *)
Theorem ofund_ty_split phi Gamma a b A B :
  entails phi (cor a b) ->
  (ofund_ty (a :: phi) Gamma A <-> ofund_ty (a :: phi) Gamma B) ->
  (ofund_ty (b :: phi) Gamma A <-> ofund_ty (b :: phi) Gamma B) ->
  ofund_ty phi Gamma A <-> ofund_ty phi Gamma B.
Proof.
  intros Hab Ia Ib; split; intros H; apply (ofund_ty_or _ _ a b _ Hab);
    first [apply Ia | apply Ib]; apply ofund_ty_cons, H.
Qed.
