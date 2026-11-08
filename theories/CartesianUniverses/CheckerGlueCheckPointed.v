(** The case of [glue] in C4's checker on closures, checked under
    hypotheses that entail the equations of a face that unification
    solves, and that do not entail its cofibration. The closure's
    instance at the face's unifier is read as a Glue type whose
    cofibration does not hold (CheckerGlueHead.v's
    [read_glue_pointed]); the type is equal under the hypotheses to the
    Glue type its instance is equal to (CheckerGluePointed.v's
    [glue_parts_pointed]), which agrees with the one of any typing of
    [glue], their cofibrations at the instance and their other parts
    under the hypotheses (InjectivityGlue.v's [glue_inj] and
    [glue_inj_unifier], [glue_check_inv_pointed]). So the instance of
    [glue]'s cofibration is compared with the closure's, its parts are
    checked at the closure's base and fiber, and the equivalence's
    function applied to the one is compared with the other by their
    readings face by face at the closures moved to the unifier
    (CheckerGluePointed.v's [glue_fun_eq_pointed])
    ([check_glue_pointed]). No hypotheses entail the equations of the
    empty face, whose unifier is the identity, so the case under none is
    this one there ([check_glue_nil]). Part (e3d3d3d4) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerGlue.v
    (CartesianCircle), its [glue_check_inv] and [check_glue], for
    closures under pointed hypotheses, as CheckerPlamPointed.v's
    [check_plam_pointed].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import GluingEnvModel Presupposition TermInversion Restriction
  InjectivityGlue CheckerCtx CheckerConvFaces CheckerCases CheckerBool CheckerShift CheckerPointed
  CheckerGlueHead CheckerGlueEquiv CheckerGlueCheck CheckerGluePointed.
Import ListNotations.

(** * Inversion at a Glue type *)

(** Under hypotheses with a unifier that do not entail its cofibration,
    a [glue] typed at a type equal under them to a Glue type, whose
    instance at the unifier is one whose cofibration does not hold, has
    the instance of its cofibration equivalent to the type's, its parts
    typed at the type's base and fiber, and the type's function applied
    to the one equal to the other. *)
Lemma glue_check_inv_pointed phi theta Gamma a t u T c X f B :
  entails_unifier phi theta -> Instances.sat theta phi -> ~ entails phi a -> ~ entails [] c ->
  ty_eq [] (dctx theta Gamma) (TGlue c X f B) (ty_dsubst theta T) -> ty_eq phi Gamma (TGlue c X f B) T ->
  has_ty phi Gamma (glue a t u) T ->
  entails [csubst theta a] c /\ entails [c] (csubst theta a) /\ has_ty phi Gamma u B /\
  has_ty (a :: phi) Gamma t X /\ tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B.
Proof.
  intros Hun Hsat Na Nc E0 E H; destruct (has_ty_inv _ _ _ _ H) as (Y & (T1 & f1 & B1 & -> & _ & Hu & Ht & Ef) & EY).
  pose proof (ty_eq_inst _ _ _ _ _ EY Hsat) as EYi; cbn [ty_dsubst] in EYi.
  destruct (glue_inj _ _ _ _ _ _ _ _ _ Nc (unifier_not_entails _ _ _ Hun Na) (TE_trans _ _ _ _ _ E0 (TE_sym _ _ _ _ EYi)))
    as (Hc & Ha & _).
  assert (Nc' : ~ entails phi c)
    by (intros Hpc; apply Na, (entails_csubst_back _ _ _ Hun), (entails_le _ _ _ Hc); intros x [<- | []]; exact Hpc).
  destruct (glue_inj_unifier _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Nc' Na (TE_trans _ _ _ _ _ E (TE_sym _ _ _ _ EY)))
    as (_ & Hac & EB & ET & _ & Eff).
  assert (Le : cof_le (a :: phi) (c :: phi))
    by (intros x [<- | Hx]; [exact Hac | exact (Entailment.E_hyp _ _ (in_cons _ _ _ Hx))]).
  pose proof (T_conv _ _ _ _ _ Ht (TE_sym _ _ _ _ (ty_eq_cof_le _ _ _ _ _ ET Le))) as HtX.
  split; [exact Ha | split; [exact Hc | split; [exact (T_conv _ _ _ _ _ Hu (TE_sym _ _ _ _ EB)) | split; [exact HtX |]]]].
  apply (E_trans _ _ _ (app (equiv_fun f1) t)); [exact (equiv_fun_eq _ _ _ _ _ _ _ (tm_eq_cof_le _ _ _ _ _ _ Eff Le) HtX) |].
  exact (E_conv _ _ _ _ _ _ Ef (TE_sym _ _ _ _ (ty_eq_cof_le _ _ _ _ _ EB (cof_le_tl phi a)))).
Qed.

(** * Under pointed hypotheses *)

(** By the reading of the closure's instance at the face's unifier as a
    Glue type: the instance of the cofibration compared, the parts
    checked at the closure's base and fiber, and the equivalence's
    function applied compared by the readings at the moved closures. *)
Definition check_glue_pointed phi F theta a t u :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ~ entails phi a -> checks (a :: phi) t -> checks phi u -> checks phi (glue a t u).
Proof.
  intros HF Hs He Na ct cu D [[A rho] delta] Ex.
  pose proof (pointed_unifier _ _ _ HF Hs He) as Hun; pose proof (pointed_sat _ _ _ HF Hs) as Hsat.
  destruct (read_glue_pointed _ _ _ _ _ _ _ HF Hs He Ex) as [[[[[[[a' T'] f'] B'] rho'] delta'] (Hd & Ew & Hh)] | Hn];
    [| right; intros Gamma T HG HT (Y & (T0 & f0 & B0 & -> & _) & E)%has_ty_inv; exact (Hn _ _ HG HT _ _ _ _ Na E)].
  assert (Pp : forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T -> exists c X f B,
    ~ entails [] c /\ crel_ty (dctx theta Gamma) (ty_dsubst theta T) (A, cenv_shift theta rho, dcomp theta delta) /\
    ty_eq [] (dctx theta Gamma) (TGlue c X f B) (ty_dsubst theta T) /\ ty_eq phi Gamma (TGlue c X f B) T /\
    ty_of phi Gamma (B', rho', delta') B /\ entails [c] (csubst delta' a') /\ entails [csubst delta' a'] c /\
    forall psi, cof_le psi phi -> entails psi c -> ty_of psi Gamma (T', rho', delta') X)
    by (intros Gamma T HG HT; destruct Ew as (m & Ew);
        exact (glue_parts_pointed _ _ _ HF Hs He _ _ _ _ _ _ _ _ _ _ _ _ _ HG HT Hh Ew Hd)).
  destruct (entails_dec [csubst theta a] (csubst delta' a')) as [Ha | N];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & _ & E0 & E & _ & H1 & _);
       apply N, (entails_le _ _ _ H1); intros x [<- | []];
       exact (proj1 (glue_check_inv_pointed _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E H))].
  destruct (entails_dec [csubst delta' a'] (csubst theta a)) as [Ha' | N];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & _ & E0 & E & _ & _ & H2 & _);
       apply N, (entails_le _ _ _ (proj1 (proj2 (glue_check_inv_pointed _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E H))));
       intros x [<- | []]; exact H2].
  assert (Hac : forall c, entails [csubst delta' a'] c -> entails (a :: phi) c).
  { intros c H; apply (entails_le _ _ _ H); intros x [<- | []]; apply (entails_le _ _ _ Ha); intros y [<- | []].
    exact (proj1 (entails_csubst_conv _ _ a Hun)). }
  assert (Hca : forall c, entails [c] (csubst delta' a') -> entails (c :: phi) a).
  { intros c H; apply (entails_csubst_back _ theta _ (unifier_cons _ _ c Hun)), (entails_le _ _ _ Ha').
    intros x [<- | []]; apply (entails_le _ _ _ H); intros y [<- | []]; exact (Entailment.E_hyp _ _ (in_eq _ _)). }
  pose (L := fun Gamma (HG : ctx_of phi D Gamma) => ctx_of_le _ _ _ _ (cof_le_tl phi a) HG).
  assert (Exu : exists Gamma B, ctx_of phi D Gamma /\ ty_of phi Gamma (B', rho', delta') B)
    by (destruct Ex as (Gamma & T & HG & HT); destruct (Pp _ _ HG HT) as (c & X & f & B & _ & _ & _ & _ & HB & _);
        exists Gamma, B; exact (conj HG HB)).
  destruct (cu _ _ Exu) as [Hu | Nu];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & _ & E0 & E & HB & _);
       exact (Nu _ _ HG HB (proj1 (proj2 (proj2 (glue_check_inv_pointed _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E H)))))].
  assert (Ext : exists Gamma X, ctx_of (a :: phi) D Gamma /\ ty_of (a :: phi) Gamma (T', rho', delta') X)
    by (destruct Ex as (Gamma & T & HG & HT); destruct (Pp _ _ HG HT) as (c & X & f & B & _ & _ & _ & _ & _ & _ & H2 & HX);
        exists Gamma, X; exact (conj (L _ HG) (HX _ (cof_le_tl phi a) (Hac _ H2)))).
  destruct (ct _ _ Ext) as [Ht | Nt];
    [| right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & _ & E0 & E & _ & _ & H2 & HX);
       exact (Nt _ _ (L _ HG) (HX _ (cof_le_tl phi a) (Hac _ H2))
         (proj1 (proj2 (proj2 (proj2 (glue_check_inv_pointed _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E H))))))].
  set (D0 := map (clo_at theta) D).
  assert (Pe : forall Gamma T0 c X f B, ctx_of phi D Gamma -> ~ entails [] c ->
    crel_ty (dctx theta Gamma) T0 (A, cenv_shift theta rho, dcomp theta delta) ->
    ty_eq [] (dctx theta Gamma) (TGlue c X f B) T0 -> wf_ty phi Gamma (TGlue c X f B) ->
    ty_of phi Gamma (B', rho', delta') B -> ty_of (a :: phi) Gamma (T', rho', delta') X -> entails [csubst delta' a'] c ->
    has_ty (a :: phi) Gamma t X /\ has_ty (a :: phi) Gamma u B /\
    (tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B <->
     Forall (read_face D0 B' rho' delta' u (glue_fun_at D0 f' rho' delta' t)) (choices (map nf (a :: phi))))).
  { intros Gamma T0 c X f B HG Nc HC0 E0 W HB HX H2; destruct Ew as (m & Ew).
    pose proof (Ht _ _ (L _ HG) HX) as Ht0; pose proof (has_ty_cof_weaken _ a _ _ _ (Hu _ _ HG HB)) as Hu0.
    split; [exact Ht0 | split; [exact Hu0 |]].
    exact (glue_fun_eq_pointed _ _ _ HF Hs He (a :: phi) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cof_le_tl phi a) HG W
      HC0 E0 Nc Ew Hd (Hac _ H2) Ht0 Hu0). }
  assert (Rd : forall F', In F' (choices (map nf (a :: phi))) ->
    read_face_reads D0 B' rho' delta' u (glue_fun_at D0 f' rho' delta' t) F').
  { destruct Ex as (Gamma & T & HG & HT), Ew as (m & Ew).
    destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & HC0 & E0 & E & HB & _ & H2 & HX).
    pose proof (HX _ (cof_le_tl phi a) (Hac _ H2)) as HX'.
    destruct (Pe _ _ _ _ _ _ HG Nc HC0 E0 (proj1 (ty_eq_wf_ty _ _ _ _ E)) HB HX' H2) as (Ht0 & Hu0 & _).
    exact (glue_fun_reads_pointed _ _ _ HF Hs He (a :: phi) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cof_le_tl phi a) HG
      HC0 E0 Nc Ew Hd (Hac _ H2) Ht0 Hu0). }
  destruct (read_faces_dec _ _ _ _ _ _ _ Rd) as [R | NR].
  - left; intros Gamma T HG HT; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & HC0 & E0 & E & HB & H1 & H2 & HX).
    pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W.
    destruct (Pe _ _ _ _ _ _ HG Nc HC0 E0 W HB (HX _ (cof_le_tl phi a) (Hac _ H2)) H2) as (Ht0 & _ & Hq).
    destruct (glue_cof_conv _ _ _ _ _ _ _ W (Hca _ H1) (Hac _ H2)) as [Wa Ea].
    refine (T_conv _ _ _ _ _ (T_glue _ _ _ _ _ _ _ _ Wa (Hu _ _ HG HB) Ht0 (proj2 Hq R)) _).
    exact (TE_trans _ _ _ _ _ Ea E).
  - right; intros Gamma T HG HT H; destruct (Pp _ _ HG HT) as (c & X & f & B & Nc & HC0 & E0 & E & HB & _ & H2 & HX).
    destruct (Pe _ _ _ _ _ _ HG Nc HC0 E0 (proj1 (ty_eq_wf_ty _ _ _ _ E)) HB (HX _ (cof_le_tl phi a) (Hac _ H2)) H2)
      as (_ & _ & Hq).
    exact (NR (proj1 Hq (proj2 (proj2 (proj2 (proj2 (glue_check_inv_pointed _ _ _ _ _ _ _ _ _ _ _ Hun Hsat Na Nc E0 E H))))))).
Defined. (* computes: a decider, run by reduction *)

(** * Under no hypotheses *)

(** As under pointed ones: no hypotheses entail the equations of the
    empty face, whose unifier is the identity. *)
Definition check_glue_nil a t u : ~ entails [] a -> checks [a] t -> checks [] u -> checks [] (glue a t u) :=
  check_glue_pointed [] [] dvar a t u (or_introl eq_refl) eq_refl (fun e H => match H with end).
