(** The contraction of an equivalence in C4's completeness model (C4's
    Norm, part (n3d8g7a3), docs/plans/c4-norm.md): at related
    equivalences [f], [f'] from [T] to [B] and related points [v], [v']
    of [B], the contractions [snd f v] and [snd f' v'] are related at
    [Contractible(HFiber(f, v))], where [T] and [B] are types at a level
    at every environment reached from the closure's by renamings and
    later stages. The equivalence's own family reads the fiber at an
    environment extended by [f] and [v] (Equivalences.v's [equiv]), and
    the fiber of [f] at [v] is equal to it by [cteq_contractible] and
    [cteq_hfiber]. NbeKanAlign.v's [ic_kan] asks this of the
    equivalences of a Glue type at the compositions in its base.

    Source: Written here, following C3's NbeEquivContr.v
    (CartesianCircle), with a level on [cteq] and C4's relations: the
    pairs reached from one environment twice are that environment's
    ([kreach_diag], new), so the types' equality at them gives
    NbeReach.v's [kreach_cper_eval] its hypothesis; the renamed types
    are read by [cteq_ty_ren_l] and [cper_ty_ren] and moved to equal
    environments by [cteq_eenv] and [cper_eenv], where C3 reads them by
    similar closures; the function type is built by [teq_pi] at [cper]
    relations ([cteq_fun_reached]); and the equivalence's parts are read by
    [cper_sigma_fst] and [cper_sigma_snd], where C3 unfolds its clause
    at Σ. C3's file follows C2's NbeEquivContr.v (CartesianGlue),
    written for the definitions of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 ([Contractible], p. 442; [HFiber] and
    equivalences, p. 443).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeContrEq,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.Equivalences.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeContrEq.
From Loquat.CartesianUniverses Require Import NbePerLeft NbeSemDsubst NbeRenLaws SyntaxLaws
  Equivalences.

(** * Along the environments reached *)

(** The pairs reached from one environment twice are that
    environment's. *)
Lemma kreach_diag E D E1 E1' D1 : kreach E E D E1 E1' D1 -> E1' = E1.
Proof.
  intros K; induction K as [| xi sigma E1 E1' D1 K IH | s E1 E1' D1 K IH];
    [reflexivity | rewrite IH; reflexivity | rewrite IH; reflexivity].
Qed.

(** The environments reached from the equivalence's family and the
    closure's: the family's two variables are the function and the
    point at the closure's environment reached. *)
Lemma kreach_fam f v E D E1 E1' D1 : cereg E ->
  kreach (ccons (ceval v E D) (ccons (cfst (ceval f E D)) E)) E D E1 E1' D1 ->
  comp_eq (E1 0) (ceval v E1' D1) /\ comp_eq (E1 1) (cfst (ceval f E1' D1)) /\
  forall k, E1 (S (S k)) = E1' k.
Proof.
  intros G K; induction K as [| xi sigma E1 E1' D1 K (H0 & H1 & H2) | s E1 E1' D1 K (H0 & H1 & H2)].
  - split; [apply comp_eq_refl | split; [apply comp_eq_refl | reflexivity]].
  - assert (G1 : cereg E1') by (apply kreach_r in K; exact (proj2 (kreach_reg _ _ _ _ _ _ G G K))).
    split; [| split; [| intros k; unfold cenv_ren, cenv_shift; rewrite H2; reflexivity]].
    + eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_shift, H0 | apply comp_eq_eval_kripke, G1].
    + eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_shift, H1 |].
      eapply comp_eq_trans; [apply comp_eq_ren_fst |]; apply comp_eq_fst, comp_eq_eval_kripke, G1.
  - assert (G1 : cereg E1') by (apply kreach_r in K; exact (proj2 (kreach_reg _ _ _ _ _ _ G G K))).
    split; [| split; [| intros k; unfold cenv_shift; rewrite H2; reflexivity]].
    + eapply comp_eq_trans; [apply comp_eq_shift, H0 | apply comp_eq_shift_eval, G1].
    + eapply comp_eq_trans; [apply comp_eq_shift, H1 |]; apply comp_eq_fst, comp_eq_shift_eval, G1.
Qed.

(** Two function types whose types are equal at every pair reached are
    equal. *)
Lemma cteq_fun_reached l T B T' B' E E' D : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq l T E1 D1 T' E1' D1) ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq l B E1 D1 B' E1' D1) ->
  cteq l (TPi T (ty_ren S B)) E D (TPi T' (ty_ren S B')) E' D.
Proof.
  intros G G' HT HB.
  assert (GK : forall xi sigma E0, cereg E0 -> cereg (cenv_ren xi (cenv_shift sigma E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  eexists; eapply teq_pi with
    (RA := fun xi sigma => cper T (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D))
    (RB := fun xi sigma b b' => cper (ty_ren S B) (ccons b (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)).
  - intros xi sigma; exact (cteq_cper _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G') (HT _ _ _ (kreach_ren1 _ _ _ _ _))).
  - intros xi sigma b b' Hb; destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
    assert (GB : cereg (ccons b (cenv_ren xi (cenv_shift sigma E)))) by (apply cereg_ccons; [exact Rb | apply GK, G]).
    assert (GB' : cereg (ccons b' (cenv_ren xi (cenv_shift sigma E')))) by (apply cereg_ccons; [exact Rb' | apply GK, G']).
    apply cteq_cper; [exact GB | exact GB' |].
    apply (cteq_ty_ren_l _ _ _ _ _ _ _ _ GB GB'), (cteq_ty_ren_r _ _ _ _ _ _ _ _ (GK _ _ _ G) GB').
    exact (HB _ _ _ (kreach_ren1 _ _ _ _ _)).
  - apply releq_refl.
Qed.

(** The equality at every pair reached from one environment twice, from
    the equality at its diagonal. *)
Lemma kreach_cteq_diag l X E D : (forall E1 D1, kreach E E D E1 E1 D1 -> cteq l X E1 D1 X E1 D1) ->
  forall E1 E1' D1, kreach E E D E1 E1' D1 -> cteq l X E1 D1 X E1' D1.
Proof.
  intros HX E1 E1' D1 K; pose proof (kreach_diag _ _ _ _ _ K) as Q; subst E1'; exact (HX _ _ K).
Qed.

(** A function type whose types are types at every environment reached
    is equal to itself at every pair reached. *)
Lemma kreach_fun_refl l T B E D : cereg E ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq l T E1 D1 T E1 D1) ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq l B E1 D1 B E1 D1) ->
  forall E1 D1, kreach E E D E1 E1 D1 -> cteq l (TPi T (ty_ren S B)) E1 D1 (TPi T (ty_ren S B)) E1 D1.
Proof.
  intros G HT HB E1 D1 K; pose proof (proj1 (kreach_reg _ _ _ _ _ _ G G K)) as G1.
  apply (cteq_fun_reached _ _ _ _ _ _ _ _ G1 G1); apply kreach_cteq_diag; intros E2 D2 K2;
    [apply HT | apply HB]; exact (kreach_trans _ _ _ _ _ _ _ _ _ K K2).
Qed.

(** * The fiber at the environments reached *)

Section Reached.
  Variables (l : nat) (T B : ty) (f v : tm) (E : cenv) (D : stage).

  (** The environment of the equivalence's family. *)
  Let Ef := ccons (ceval v E D) (ccons (cfst (ceval f E D)) E).

  Lemma cereg_fam : cereg E -> cereg Ef.
  Proof. intros G; repeat apply cereg_ccons; [apply creg_eval, G | apply creg_fst, creg_eval, G | exact G]. Qed.

  Lemma kreach_fam_ty X E1 E1' D1 : cereg E ->
    (forall E2 D2, kreach E E D E2 E2 D2 -> cteq l X E2 D2 X E2 D2) ->
    kreach Ef E D E1 E1' D1 -> cteq l (ty_ren S (ty_ren S X)) E1 D1 X E1' D1.
  Proof.
    intros G HX K; destruct (kreach_reg _ _ _ _ _ _ (cereg_fam G) G K) as (G1 & G1').
    destruct (kreach_fam _ _ _ _ _ _ _ G K) as (_ & _ & H).
    assert (GS : cereg (fun k => E1 (S k))) by (intros k; apply G1).
    apply (cteq_ty_ren_l _ _ _ _ _ _ _ _ G1 G1'), (cteq_ty_ren_l _ _ _ _ _ _ _ _ GS G1').
    refine (cteq_eenv _ _ E1' D1 _ E1' D1 _ _ _ _ G1' G1' _ G1' _ (seq_refl _) (ceenv_refl _) (seq_refl _)
      (HX _ _ (kreach_r _ _ _ _ _ _ K))).
    - intros k; apply G1.
    - intros k; cbn; rewrite H; apply comp_eq_refl.
  Qed.

  (** The parts of the family's fiber and of the fiber of [f] at [v]
      are related at every pair reached. *)
  Lemma kreach_fiber_rel E1 E1' D1 : cereg E ->
    (forall E2 D2, kreach E E D E2 E2 D2 -> cteq l T E2 D2 T E2 D2) ->
    (forall E2 D2, kreach E E D E2 E2 D2 -> cteq l B E2 D2 B E2 D2) ->
    cper (TPi T (ty_ren S B)) E D (ceval (fst f) E D) (ceval (fst f) E D) ->
    cper B E D (ceval v E D) (ceval v E D) ->
    kreach Ef E D E1 E1' D1 ->
    fiber_rel l (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0) T B (fst f) v
      E1 E1' D1.
  Proof.
    intros G HT HB HF Hv K; destruct (kreach_reg _ _ _ _ _ _ (cereg_fam G) G K) as (G1 & G1').
    destruct (kreach_fam _ _ _ _ _ _ _ G K) as (H0 & H1 & H2).
    pose proof (kreach_r _ _ _ _ _ _ K) as K'.
    assert (GS : cereg (fun k => E1 (S (S k)))) by (intros k; apply G1).
    assert (HE : ceenv E1' (fun k => E1 (S (S k)))) by (intros k; rewrite H2; apply comp_eq_refl).
    split; [exact (kreach_fam_ty T _ _ _ G HT K) | split; [exact (kreach_fam_ty B _ _ _ G HB K) |]].
    split; [intros s; exact (kreach_fam_ty B _ _ _ G HB (kreach_shift _ _ _ s _ _ _ K)) | split].
    - pose proof (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ G G
        (kreach_cteq_diag _ _ _ _ (kreach_fun_refl _ _ _ _ _ G HT HB)) HF K') as P.
      refine (cper_l_ccof _ _ _ (ceval (fst f) E1' D1) _ _ G1 (creg_eval _ _ _ G1) _ _).
      { exact (ccof_trans _ _ _ (ccof_eval_fst f E1' D1 G1') (ccof_trans _ _ _
          (ccof_comp_eq _ _ (comp_eq_sym _ _ H1)) (ccof_sym _ _ (ccof_var 1 _ _ G1)))). }
      replace (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))
        with (ty_ren (fun k => S (S k)) (TPi T (ty_ren S B))).
      2:{ cbn [ty_ren]; rewrite !ty_ren_comp; f_equal; apply ty_ren_ext; intros [| n]; reflexivity. }
      apply (proj2 (cper_ty_ren _ _ _ _ _ _ G1)).
      exact (cper_eenv _ _ _ _ _ _ _ G1' GS HE (seq_refl _) P).
    - pose proof (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ G G (kreach_cteq_diag _ _ _ _ HB) Hv K') as P.
      refine (cper_l_ccof _ _ _ (ceval v E1' D1) _ _ G1 (creg_eval _ _ _ G1) _ _).
      { exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ H0))
          (ccof_sym _ _ (ccof_var 0 _ _ G1))). }
      rewrite ty_ren_comp; apply (proj2 (cper_ty_ren _ _ _ _ _ _ G1)).
      exact (cper_eenv _ _ _ _ _ _ _ G1' GS HE (seq_refl _) P).
  Qed.
End Reached.

(** * The contraction of related equivalences *)

(** The fiber of the equivalence's family is the fiber of [f] at [v],
    as contractible types. *)
Lemma cteq_fam_contr l T B f v E D : cereg E ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq l T E1 D1 T E1 D1) ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq l B E1 D1 B E1 D1) ->
  cper (TPi T (ty_ren S B)) E D (ceval (fst f) E D) (ceval (fst f) E D) ->
  cper B E D (ceval v E D) (ceval v E D) ->
  cteq l (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))
    (ccons (ceval v E D) (ccons (cfst (ceval f E D)) E)) D
    (contractible (hfiber T B (fst f) v)) E D.
Proof.
  intros G HT HB HF Hv; pose proof (cereg_fam f v E D G) as GF.
  apply (cteq_contractible _ _ _ _ _ _ GF G); intros E1 E1' D1 K.
  destruct (kreach_reg _ _ _ _ _ _ GF G K) as (G1 & G1').
  apply (cteq_hfiber _ _ _ _ _ _ _ _ _ _ _ _ G1 G1');
    [exact (kreach_fiber_rel _ _ _ _ _ _ _ _ _ _ G HT HB HF Hv K) |].
  intros xi sigma; exact (kreach_fiber_rel _ _ _ _ _ _ _ _ _ _ G HT HB HF Hv
    (kreach_ren _ _ _ xi sigma _ _ _ K)).
Qed.

(** Related equivalences at related points have related contractions,
    at the contractible closure of the fiber of the left equivalence at
    the left point. *)
Theorem cper_equiv_contr l T B f v f' v' E E' D : cereg E -> cereg E' ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq l T E1 D1 T E1 D1) ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq l B E1 D1 B E1 D1) ->
  cper (equiv T B) E D (ceval f E D) (ceval f' E' D) ->
  cper B E D (ceval v E D) (ceval v' E' D) ->
  cper (contractible (hfiber T B (equiv_fun f) v)) E D (ceval (app (snd f) v) E D)
    (ceval (app (snd f') v') E' D).
Proof.
  intros G G' HT HB Hf Hv; unfold equiv_fun.
  set (c := ceval f E D) in *; set (c' := ceval f' E' D) in *.
  set (b := ceval v E D) in *; set (b' := ceval v' E' D) in *.
  destruct (cper_reg _ _ _ _ _ Hv) as (Rb & Rb'); destruct (cper_reg _ _ _ _ _ Hf) as (Rc & Rc').
  assert (HF : cper (TPi T (ty_ren S B)) E D (cfst c) (cfst c')).
  { refine (cper_sigma_fst _ _ _ _ _ _ _ _ G _ _ (ccof_refl _) (ccof_refl _) Hf);
      apply creg_fst; assumption. }
  assert (Hs : cper (TPi (ty_ren S B) (contractible (hfiber (ty_ren S (ty_ren S T))
    (ty_ren S (ty_ren S B)) (var 1) (var 0)))) (ccons (cfst c) E) D (csnd c) (csnd c')).
  { refine (cper_sigma_snd _ _ _ _ _ _ _ _ _ G _ _ _ (ccof_refl _) (ccof_refl _) (ccof_refl _) Hf);
      [apply creg_snd | apply creg_snd | apply creg_fst]; assumption. }
  pose proof (cper_refl _ _ _ _ _ G HF) as HF0.
  assert (HF1 : cper (TPi T (ty_ren S B)) E D (ceval (fst f) E D) (ceval (fst f) E D)).
  { refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst f E D G)) _).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst f E D G)) HF0). }
  pose proof (cper_refl _ _ _ _ _ G Hv) as Hv0.
  pose proof (cteq_fam_contr l T B f v E D G HT HB HF1 Hv0) as HC.
  assert (GA : cereg (ccons (cfst c) E)) by (apply cereg_ccons; [apply creg_fst, Rc | exact G]).
  assert (GF : cereg (ccons b (ccons (cfst c) E))) by (apply cereg_ccons; [exact Rb | exact GA]).
  assert (Hb : cper (ty_ren S B) (ccons (cfst c) E) D b b') by exact (proj2 (cper_ty_ren B S _ _ _ _ GA) Hv).
  pose proof (cper_pi_app _ _ _ _ _ _ _ _ GA Hs Hb) as Q.
  apply (cper_teq _ _ _ _ _ _ _ _ _ GF G HC) in Q.
  refine (cper_r_ccof _ _ _ _ (capp (csnd c') b') _ G (creg_eval _ _ _ G') _ _).
  { apply ccof_sym; eapply ccof_trans; [apply ccof_eval_app, G' |].
    apply ccof_app; [apply creg_eval, G' | apply creg_snd, Rc' | apply creg_eval, G' | exact Rb' |
      apply ccof_eval_snd, G' | apply ccof_refl]. }
  refine (cper_l_ccof _ _ _ (capp (csnd c) b) _ _ G (creg_eval _ _ _ G) _ Q).
  apply ccof_sym; eapply ccof_trans; [apply ccof_eval_app, G |].
  apply ccof_app; [apply creg_eval, G | apply creg_snd, Rc | apply creg_eval, G | exact Rb |
    apply ccof_eval_snd, G | apply ccof_refl].
Qed.
