(** The case of [unglue] in C4's checker on closures, inferred under
    hypotheses that entail the equations of a face that unification
    solves, and that do not entail its cofibration. The instance of the
    closure inferred for the argument at the face's unifier is read as a
    Glue type whose cofibration does not hold (CheckerGlueHead.v's
    [read_glue_pointed]); the argument's principal type is equal under
    the hypotheses to the Glue type its instance is equal to
    (CheckerGluePointed.v's [glue_parts_pointed]), which agrees with the
    one of any typing of [unglue] ([unglue_infer_inv_pointed]). So the
    instance of [unglue]'s cofibration is compared with the closure's,
    its equivalence checked at the closure's equivalence type under its
    cofibration (CheckerGlueParts.v's [crel_glue_equiv_cof] at the
    instance, carried to the context by CheckerGluePointed.v's
    [crel_ty_cof_later]) and compared with the type's by their readings
    face by face at the closures moved to the unifier
    ([glue_equiv_eq_pointed]), and the closure's base is inferred
    ([infer_unglue_pointed]), and so under none, at the empty face,
    whose unifier is the identity (CheckerUnglue.v's
    [infer_unglue_nil]). Part (e3d3d3d4) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerGlue.v
    (CartesianCircle), its [unglue_infer_inv] and [infer_unglue], for
    closures under pointed hypotheses, as CheckerGlueCheckPointed.v's
    [check_glue_pointed].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import GluingEnvModel Presupposition TermInversion Restriction
  InjectivityGlue CheckerCtx CheckerConvFaces CheckerCases CheckerBool CheckerShift
  CheckerPointed CheckerElim CheckerGlueHead CheckerGlueParts CheckerGlueEquiv CheckerGlueEquivEq CheckerGluePointed.
Import ListNotations.

(** * Inversion at a Glue type *)

(** Under hypotheses with a unifier that do not entail its cofibration,
    an [unglue] whose argument's principal type is equal under them to a
    Glue type, whose instance at the unifier is one whose cofibration
    does not hold, has the instance of its cofibration equivalent to
    the type's, its equivalence typed at the type's equivalence type and
    equal there to the type's equivalence, and the type's base as its
    type. *)
Lemma unglue_infer_inv_pointed phi theta Gamma a f g P c X h B Z :
  entails_unifier phi theta -> Instances.sat theta phi -> ~ entails phi a -> ~ entails [] c ->
  ty_eq [] (dctx theta Gamma) (TGlue c X h B) (ty_dsubst theta P) -> ty_eq phi Gamma (TGlue c X h B) P ->
  (forall Y, has_ty phi Gamma g Y -> ty_eq phi Gamma P Y) -> has_ty phi Gamma (unglue a f g) Z ->
  entails [csubst theta a] c /\ entails [c] (csubst theta a) /\ has_ty (a :: phi) Gamma f (equiv X B) /\
  tm_eq (a :: phi) Gamma h f (equiv X B) /\ ty_eq phi Gamma B Z.
Proof.
  intros Hun Hsat Na Nc E0 E Hp H; destruct (has_ty_inv _ _ _ _ H) as (Y & (T0 & _ & Hf & Hg) & EZ).
  pose proof (Hp _ Hg) as EP; pose proof (ty_eq_inst _ _ _ _ _ EP Hsat) as EPi; cbn [ty_dsubst] in EPi.
  destruct (glue_inj _ _ _ _ _ _ _ _ _ Nc (unifier_not_entails _ _ _ Hun Na) (TE_trans _ _ _ _ _ E0 EPi))
    as (Hc & Ha & _).
  assert (Nc' : ~ entails phi c)
    by (intros Hpc; apply Na, (entails_csubst_back _ _ _ Hun), (entails_le _ _ _ Hc); intros x [<- | []]; exact Hpc).
  destruct (glue_inj_unifier _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Nc' Na (TE_trans _ _ _ _ _ E EP))
    as (_ & Hac & EB & _ & EE & Eh).
  assert (Le : cof_le (a :: phi) (c :: phi))
    by (intros x [<- | Hx]; [exact Hac | exact (Entailment.E_hyp _ _ (in_cons _ _ _ Hx))]).
  split; [exact Ha | split; [exact Hc | split]].
  - exact (T_conv _ _ _ _ _ Hf (TE_sym _ _ _ _ (ty_eq_cof_le _ _ _ _ _ EE Le))).
  - exact (conj (tm_eq_cof_le _ _ _ _ _ _ Eh Le) (TE_trans _ _ _ _ _ EB EZ)).
Qed.

(** * Under pointed hypotheses *)

(** By the reading of the instance of the argument's closure at the
    face's unifier as a Glue type: the instance of the cofibration
    compared, the equivalence checked at the closure's equivalence type
    and compared with the type's by the readings at the moved closures,
    and the closure's base inferred. *)
Definition infer_unglue_pointed phi F theta a f g :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ~ entails phi a -> checks (a :: phi) f -> infers phi g -> infers phi (unglue a f g).
Proof.
  intros HF Hs He Na cf ig D Ex.
  pose proof (pointed_unifier _ _ _ HF Hs He) as Hun; pose proof (pointed_sat _ _ _ HF Hs) as Hsat.
  destruct (ig _ Ex) as [[[[A rho] delta] HC] | N];
    [| right; intros Gamma HG Z (Y & (T0 & _ & _ & Hg) & _)%has_ty_inv; exact (N _ HG _ Hg)].
  destruct (read_glue_pointed _ _ _ _ _ _ _ HF Hs He (ex_ty_of_inferred _ _ _ _ Ex HC))
    as [[[[[[[a' T'] f'] B'] rho'] delta'] (Hd & Ew & Hh)] | Hn];
    [| right; intros Gamma HG Z (Y & (T0 & _ & _ & Hg) & _)%has_ty_inv; destruct (HC _ HG) as (P & (HP & Hp) & H);
       exact (Hn _ _ HG (conj (has_ty_wf_ty _ _ _ _ HP) H) _ _ _ _ Na (TE_sym _ _ _ _ (Hp _ Hg)))].
  assert (Pp : forall Gamma, ctx_of phi D Gamma -> exists P c X h B, principal phi Gamma g P /\ ~ entails [] c /\
    crel_ty (dctx theta Gamma) (ty_dsubst theta P) (A, cenv_shift theta rho, dcomp theta delta) /\
    ty_eq [] (dctx theta Gamma) (TGlue c X h B) (ty_dsubst theta P) /\ ty_eq phi Gamma (TGlue c X h B) P /\
    ty_of phi Gamma (B', rho', delta') B /\ entails [c] (csubst delta' a') /\ entails [csubst delta' a'] c).
  { intros Gamma HG; destruct (HC _ HG) as (P & Hpr & H), Ew as (m & Ew).
    destruct (glue_parts_pointed _ _ _ HF Hs He _ _ _ _ _ _ _ _ _ _ _ _ _ HG
      (conj (has_ty_wf_ty _ _ _ _ (proj1 Hpr)) H) Hh Ew Hd) as (c & X & h & B & Nc & HC0 & E0 & E & HB & H1 & H2 & _).
    exists P, c, X, h, B; exact (conj Hpr (conj Nc (conj HC0 (conj E0 (conj E (conj HB (conj H1 H2))))))). }
  destruct (entails_dec [csubst theta a] (csubst delta' a')) as [Ha | N];
    [| right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & _ & E0 & E & _ & H1 & _);
       apply N, (entails_le _ _ _ H1); intros x [<- | []];
       exact (proj1 (unglue_infer_inv_pointed _ _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E Hp H))].
  destruct (entails_dec [csubst delta' a'] (csubst theta a)) as [Ha' | N];
    [| right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & _ & E0 & E & _ & _ & H2);
       apply N, (entails_le _ _ _ (proj1 (proj2 (unglue_infer_inv_pointed _ _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E Hp H))));
       intros x [<- | []]; exact H2].
  assert (Hac : forall c, entails [csubst delta' a'] c -> entails (a :: phi) c).
  { intros c H; apply (entails_le _ _ _ H); intros x [<- | []]; apply (entails_le _ _ _ Ha); intros y [<- | []].
    exact (proj1 (entails_csubst_conv _ _ a Hun)). }
  assert (Hca : forall c, entails [c] (csubst delta' a') -> entails (c :: phi) a).
  { intros c H; apply (entails_csubst_back _ theta _ (unifier_cons _ _ c Hun)), (entails_le _ _ _ Ha').
    intros x [<- | []]; apply (entails_le _ _ _ H); intros y [<- | []]; exact (Entailment.E_hyp _ _ (in_eq _ _)). }
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl phi a) HG).
  assert (Pf : forall Gamma P c X h B, ctx_of phi D Gamma -> ~ entails [] c ->
    crel_ty (dctx theta Gamma) (ty_dsubst theta P) (A, cenv_shift theta rho, dcomp theta delta) ->
    ty_eq [] (dctx theta Gamma) (TGlue c X h B) (ty_dsubst theta P) -> ty_eq phi Gamma (TGlue c X h B) P ->
    entails [csubst delta' a'] c -> ty_of (a :: phi) Gamma (equiv T' B', rho', delta') (equiv X B)).
  { intros Gamma P c X h B HG Nc HC0 E0 E H2; pose proof (Hac _ H2) as Hc; destruct Ew as (m & Ew).
    split; [| exact (crel_ty_cof_later _ _ _ HF Hs He _ _ _ _ (cof_le_tl phi a)
      (crel_glue_equiv_cof (a :: phi) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC0 E0 Nc Ew Hd Hc))].
    destruct (wf_glue_inv _ _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as (_ & _ & Hh0).
    assert (Le : cof_le (a :: phi) (c :: phi))
      by (intros x [<- | Hx]; [exact Hc | exact (Entailment.E_hyp _ _ (in_cons _ _ _ Hx))]).
    exact (proj1 (proj2 judg_cof_le) _ _ _ (has_ty_wf_ty _ _ _ _ Hh0) _ Le). }
  assert (Exf : exists Gamma Q, ctx_of (a :: phi) D Gamma /\ ty_of (a :: phi) Gamma (equiv T' B', rho', delta') Q)
    by (destruct Ex as (Gamma & HG); destruct (Pp _ HG) as (P & c & X & h & B & _ & Nc & HC0 & E0 & E & _ & _ & H2);
        exists Gamma, (equiv X B); exact (conj (L _ HG) (Pf _ _ _ _ _ _ HG Nc HC0 E0 E H2))).
  destruct (cf _ _ Exf) as [Hf | Nf];
    [| right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & HC0 & E0 & E & _ & _ & H2);
       exact (Nf _ _ (L _ HG) (Pf _ _ _ _ _ _ HG Nc HC0 E0 E H2)
         (proj1 (proj2 (proj2 (unglue_infer_inv_pointed _ _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E Hp H)))))].
  set (D0 := map (clo_at theta) D).
  assert (Pe : forall Gamma P c X h B, ctx_of phi D Gamma -> ~ entails [] c ->
    crel_ty (dctx theta Gamma) (ty_dsubst theta P) (A, cenv_shift theta rho, dcomp theta delta) ->
    ty_eq [] (dctx theta Gamma) (TGlue c X h B) (ty_dsubst theta P) -> ty_eq phi Gamma (TGlue c X h B) P ->
    entails [csubst delta' a'] c ->
    has_ty (a :: phi) Gamma f (equiv X B) /\
    (tm_eq (a :: phi) Gamma h f (equiv X B) <->
     Forall (read_face D0 (equiv T' B') rho' delta' f (glue_equiv_at f' rho' delta')) (choices (map nf (a :: phi))))).
  { intros Gamma P c X h B HG Nc HC0 E0 E H2; destruct Ew as (m & Ew).
    pose proof (Hf _ _ (L _ HG) (Pf _ _ _ _ _ _ HG Nc HC0 E0 E H2)) as Hf0; split; [exact Hf0 |].
    exact (glue_equiv_eq_pointed _ _ _ HF Hs He (a :: phi) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cof_le_tl phi a) HG
      (proj1 (ty_eq_wf_ty _ _ _ _ E)) HC0 E0 Nc Ew Hd (Hac _ H2) Hf0). }
  assert (Rd : forall F', In F' (choices (map nf (a :: phi))) ->
    read_face_reads D0 (equiv T' B') rho' delta' f (glue_equiv_at f' rho' delta') F').
  { destruct Ex as (Gamma & HG), Ew as (m & Ew).
    destruct (Pp _ HG) as (P & c & X & h & B & _ & Nc & HC0 & E0 & E & _ & _ & H2).
    exact (glue_equiv_reads_pointed _ _ _ HF Hs He (a :: phi) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cof_le_tl phi a) HG
      HC0 E0 Nc Ew Hd (Hac _ H2) (proj1 (Pe _ _ _ _ _ _ HG Nc HC0 E0 E H2))). }
  destruct (read_faces_dec _ _ _ _ _ _ _ Rd) as [R | NR].
  - left; exists (B', rho', delta'); intros Gamma HG.
    destruct (Pp _ HG) as (P & c & X & h & B & (HP & Hp) & Nc & HC0 & E0 & E & HB & H1 & H2).
    destruct (Pe _ _ _ _ _ _ HG Nc HC0 E0 E H2) as (Hf0 & Hq).
    pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; destruct (wf_glue_inv _ _ _ _ _ _ W) as (HB0 & HX & _).
    assert (Le : cof_le (c :: phi) (a :: phi))
      by (intros x [<- | Hx]; [exact (Hca _ H1) | exact (Entailment.E_hyp _ _ (in_cons _ _ _ Hx))]).
    pose proof (TE_glue _ _ _ _ _ _ _ _ _ _ W (Hca _ H1) (Hac _ H2) (TE_refl _ _ _ HX)
      (tm_eq_cof_le _ _ _ _ _ _ (proj2 Hq R) Le) (TE_refl _ _ _ HB0)) as EG.
    exists B; split; [split |].
    + refine (T_unglue _ _ _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ EG)) Hf0 _).
      exact (T_conv _ _ _ _ _ HP (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E) EG)).
    + intros Z H; exact (proj2 (proj2 (proj2 (proj2 (unglue_infer_inv_pointed _ _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E
        Hp H))))).
    + exact (proj2 HB).
  - right; intros Gamma HG Z H; destruct (Pp _ HG) as (P & c & X & h & B & (_ & Hp) & Nc & HC0 & E0 & E & _ & _ & H2).
    destruct (Pe _ _ _ _ _ _ HG Nc HC0 E0 E H2) as (_ & Hq).
    exact (NR (proj1 Hq (proj1 (proj2 (proj2 (proj2 (unglue_infer_inv_pointed _ _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E
      Hp H))))))).
Defined. (* computes: a decider, run by reduction *)
