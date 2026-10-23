(** The contraction of an equivalence in C2's completeness model: at
    related equivalences [f], [f'] from [T] to [B] and related points
    [v], [v'] of [B], the contractions [snd f v] and [snd f' v'] are
    related at [Contractible(HFiber(f, v))], where [T] and [B] are
    types at every environment reached from the closure's by renamings
    and later stages. The equivalence's own family reads the fiber at
    an environment extended by [f] and [v] (Equivalences.v's [equiv]),
    and the fiber of [f] at [v] is equal to it by [cteq_contractible]
    and [cteq_hfiber]. NbeKanAlign.v's [ic_kan] asks this of the
    equivalences of a Glue type at the compositions in its base.

    Source: Written here, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([Contractible], p. 442;
    [HFiber] and equivalences,
    p. 443), read in the completeness model of
    NbePer.v.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeContrEq, CartesianGlue.SyntaxLaws,
    CartesianGlue.ContextLaws, CartesianGlue.NbeGlueEval,
    CartesianGlue.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export NbeContrEq.
From Loquat.CartesianGlue Require Import SyntaxLaws ContextLaws NbeGlueEval Equivalences.

(** * Along the environments reached *)

Lemma kreach_reg E E' D E1 E1' D1 : cereg E -> cereg E' ->
  kreach E E' D E1 E1' D1 -> cereg E1 /\ cereg E1'.
Proof.
  intros G G' K; induction K as [| xi sigma E1 E1' D1 K (G1 & G1') | s E1 E1' D1 K (G1 & G1')];
    [split; assumption | split; apply cereg_ren, cereg_shift; assumption |
     split; apply cereg_shift; assumption].
Qed.

(** The right environments of the pairs reached are reached from the
    right one. *)
Lemma kreach_r E E' D E1 E1' D1 : kreach E E' D E1 E1' D1 -> kreach E' E' D E1' E1' D1.
Proof.
  intros K; induction K; [apply kreach_refl | apply kreach_ren; assumption |
    apply kreach_shift; assumption].
Qed.

(** Two terms related at a pair of environments stay so at the pairs
    reached. *)
Lemma kreach_cper_eval X t t' E E' D E1 E1' D1 : cereg E -> cereg E' ->
  cper X E D (ceval t E D) (ceval t' E' D) -> kreach E E' D E1 E1' D1 ->
  cper X E1 D1 (ceval t E1 D1) (ceval t' E1' D1).
Proof.
  intros G G' H K; induction K as [| xi sigma E1 E1' D1 K IH | s E1 E1' D1 K IH]; [exact H | |].
  - destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    assert (Q : forall u E2, cereg E2 -> comp_eq (cren xi (comp_shift sigma (ceval u E2 D1)))
      (ceval u (cenv_ren xi (cenv_shift sigma E2)) (dcomp sigma D1))).
    { intros u E2 G2.
      eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_eval_shift, G2 | apply comp_eq_ren_eval]. }
    pose proof (cper_ren X _ _ _ _ xi (cereg_shift _ _ G1) (cper_shift X _ _ _ _ sigma G1 IH)) as P.
    refine (cper_ext X _ _ _ _ _ _ _ _ _ _ (ceenv_ren _ _ _ (ceenv_shift _ _ _ (fun k => comp_eq_refl _)))
      (seq_refl _) (Q t _ G1) (Q t' _ G1') (creg_eval _ _ _ _) (creg_eval _ _ _ _) P);
      apply cereg_ren, cereg_shift; assumption.
  - destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    pose proof (cper_shift X _ _ _ _ s G1 IH) as P.
    refine (cper_ext X _ _ _ _ _ _ _ _ _ _ (fun k => comp_eq_refl _) (seq_refl _)
      (comp_eq_eval_shift _ _ _ _ G1) (comp_eq_eval_shift _ _ _ _ G1')
      (creg_eval _ _ _ _) (creg_eval _ _ _ _) P);
      apply cereg_shift; assumption.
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
    + eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_shift, H0 |].
      eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_eval_shift, G1 | apply comp_eq_ren_eval].
    + eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_shift, H1 |].
      eapply comp_eq_trans; [apply comp_eq_ren_fst |]; apply comp_eq_fst.
      eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_eval_shift, G1 | apply comp_eq_ren_eval].
  - assert (G1 : cereg E1') by (apply kreach_r in K; exact (proj2 (kreach_reg _ _ _ _ _ _ G G K))).
    split; [| split; [| intros k; unfold cenv_ren, cenv_shift; rewrite H2; reflexivity]].
    + eapply comp_eq_trans; [apply comp_eq_shift, H0 | apply comp_eq_eval_shift, G1].
    + eapply comp_eq_trans; [apply comp_eq_shift, H1 |]; apply comp_eq_fst, comp_eq_eval_shift, G1.
Qed.

(** * The fiber at the environments reached *)

Lemma cclo_sim_id A E D : cclo_sim A E D A E D.
Proof.
  intros m; exists (fun n => n), dvar; rewrite ty_dsubst_id, ty_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]].
Qed.

Lemma cclo_sim_ty_ren2 A E2 E D : (forall m, env_sim (fun k => S (S k)) (cat E2 m) (cat E m)) ->
  cclo_sim (ty_ren S (ty_ren S A)) E2 D A E D.
Proof.
  intros H m; exists (fun k => S (S k)), dvar; rewrite ty_dsubst_id, ty_ren_comp.
  split; [reflexivity | split; [intros i; reflexivity | apply H]].
Qed.

(** The function type of the family's fiber, renamed past its two
    variables. *)
Lemma cclo_sim_fun_ren2 T B E2 E D : (forall m, env_sim (fun k => S (S k)) (cat E2 m) (cat E m)) ->
  cclo_sim (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B)))) E2 D
    (TPi T (ty_ren S B)) E D.
Proof.
  intros H m; exists (fun k => S (S k)), dvar; rewrite ty_dsubst_id; cbn [ty_ren].
  rewrite !ty_ren_comp; split; [f_equal; apply ty_ren_ext; intros [| n]; reflexivity |].
  split; [intros i; reflexivity | apply H].
Qed.

Section Reached.
  Variables (T B : ty) (f v : tm) (E : cenv) (D : stage).

  (** The environment of the equivalence's family. *)
  Let Ef := ccons (ceval v E D) (ccons (cfst (ceval f E D)) E).

  Lemma cereg_fam : cereg E -> cereg Ef.
  Proof. intros G; repeat apply cereg_ccons; [apply creg_eval, G | apply creg_fst, creg_eval, G | exact G]. Qed.

  Lemma kreach_fam_sim E1 E1' D1 : cereg E -> kreach Ef E D E1 E1' D1 ->
    forall m, env_sim (fun k => S (S k)) (cat E1 m) (cat E1' m).
  Proof.
    intros G K m k; destruct (kreach_fam _ _ _ _ _ _ _ G K) as (_ & _ & H).
    unfold cat; rewrite H; apply vsim_refl.
  Qed.

  Lemma kreach_fam_ty X E1 E1' D1 : cereg E ->
    (forall E2 D2, kreach E E D E2 E2 D2 -> cteq X E2 D2 X E2 D2) ->
    kreach Ef E D E1 E1' D1 -> cteq (ty_ren S (ty_ren S X)) E1 D1 X E1' D1.
  Proof.
    intros G HX K; destruct (kreach_reg _ _ _ _ _ _ (cereg_fam G) G K) as (G1 & G1').
    apply (proj2 (proj2 (cper_cteq_sim X) _ _ _ _ _ _ _ _ _ _ _ G1 G1' G1' G1'
      (cclo_sim_ty_ren2 X _ _ _ (kreach_fam_sim _ _ _ G K)) (cclo_sim_id X E1' D1))).
    exact (HX _ _ (kreach_r _ _ _ _ _ _ K)).
  Qed.

  (** The parts of the family's fiber and of the fiber of [f] at [v]
      are related at every pair reached. *)
  Lemma kreach_fiber_rel E1 E1' D1 : cereg E ->
    (forall E2 D2, kreach E E D E2 E2 D2 -> cteq T E2 D2 T E2 D2) ->
    (forall E2 D2, kreach E E D E2 E2 D2 -> cteq B E2 D2 B E2 D2) ->
    cper (TPi T (ty_ren S B)) E D (ceval (fst f) E D) (ceval (fst f) E D) ->
    cper B E D (ceval v E D) (ceval v E D) ->
    kreach Ef E D E1 E1' D1 ->
    fiber_rel (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0) T B (fst f) v
      E1 E1' D1.
  Proof.
    intros G HT HB HF Hv K; destruct (kreach_reg _ _ _ _ _ _ (cereg_fam G) G K) as (G1 & G1').
    destruct (kreach_fam _ _ _ _ _ _ _ G K) as (H0 & H1 & _).
    pose proof (kreach_r _ _ _ _ _ _ K) as K'.
    split; [exact (kreach_fam_ty T _ _ _ G HT K) | split; [exact (kreach_fam_ty B _ _ _ G HB K) |]].
    split; [intros s; exact (kreach_fam_ty B _ _ _ G HB (kreach_shift _ _ _ s _ _ _ K)) | split].
    - pose proof (kreach_cper_eval _ _ _ _ _ _ _ _ _ G G HF K') as P.
      refine (cper_l_ccof _ _ _ (ceval (fst f) E1' D1) _ _ G1 (creg_eval _ _ _ G1) _ _).
      { exact (ccof_trans _ _ _ (ccof_eval_fst f E1' D1 G1') (ccof_trans _ _ _
          (ccof_comp_eq _ _ (comp_eq_sym _ _ H1)) (ccof_sym _ _ (ccof_var 1 _ _ G1)))). }
      apply (proj2 (proj1 (cper_cteq_sim (TPi T (ty_ren S B))) _ _ _ _ _ _ _ _ _ G1 G1'
        (cclo_sim_fun_ren2 T B _ _ _ (kreach_fam_sim _ _ _ G K)) (creg_eval _ _ _ G1')
        (creg_eval _ _ _ G1') (creg_eval _ _ _ G1') (creg_eval _ _ _ G1') (csim_refl _)
        (csim_refl _))).
      exact P.
    - pose proof (kreach_cper_eval _ _ _ _ _ _ _ _ _ G G Hv K') as P.
      refine (cper_l_ccof _ _ _ (ceval v E1' D1) _ _ G1 (creg_eval _ _ _ G1) _ _).
      { exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ H0))
          (ccof_sym _ _ (ccof_var 0 _ _ G1))). }
      apply (proj2 (proj1 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ G1 G1'
        (cclo_sim_ty_ren2 B _ _ _ (kreach_fam_sim _ _ _ G K)) (creg_eval _ _ _ G1')
        (creg_eval _ _ _ G1') (creg_eval _ _ _ G1') (creg_eval _ _ _ G1') (csim_refl _)
        (csim_refl _))).
      exact P.
  Qed.
End Reached.

(** * The contraction of related equivalences *)

(** A function type whose types are types at every environment reached
    is equal to itself. *)
Lemma cteq_fun_refl T B E D : cereg E ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq T E1 D1 T E1 D1) ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq B E1 D1 B E1 D1) ->
  cteq (TPi T (ty_ren S B)) E D (TPi T (ty_ren S B)) E D.
Proof.
  intros G HT HB; cbn [cteq ty_head]; split; [intros xi sigma; exact (HT _ _ (kreach_ren1 _ _ _ _ _)) |].
  intros xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (G2 : cereg (cenv_ren xi (cenv_shift sigma E))) by (apply cereg_ren, cereg_shift, G).
  apply (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G2) G2
    (cereg_ccons _ _ Ra' G2) G2 (cclo_sim_ren_cons B _ _ _) (cclo_sim_ren_cons B _ _ _))).
  exact (HB _ _ (kreach_ren1 _ _ _ _ _)).
Qed.

(** The fiber of the equivalence's family is the fiber of [f] at [v],
    as contractible types. *)
Lemma cteq_fam_contr T B f v E D : cereg E ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq T E1 D1 T E1 D1) ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq B E1 D1 B E1 D1) ->
  cper (TPi T (ty_ren S B)) E D (ceval (fst f) E D) (ceval (fst f) E D) ->
  cper B E D (ceval v E D) (ceval v E D) ->
  cteq (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))
    (ccons (ceval v E D) (ccons (cfst (ceval f E D)) E)) D
    (contractible (hfiber T B (fst f) v)) E D.
Proof.
  intros G HT HB HF Hv; pose proof (cereg_fam f v E D G) as GF.
  apply (cteq_contractible _ _ _ _ _ GF G); intros E1 E1' D1 K.
  destruct (kreach_reg _ _ _ _ _ _ GF G K) as (G1 & G1').
  apply (cteq_hfiber _ _ _ _ _ _ _ _ _ _ _ G1 G1');
    [exact (kreach_fiber_rel _ _ _ _ _ _ _ _ _ G HT HB HF Hv K) |].
  intros xi sigma; exact (kreach_fiber_rel _ _ _ _ _ _ _ _ _ G HT HB HF Hv (kreach_ren _ _ _ xi sigma _ _ _ K)).
Qed.

(** Related equivalences at related points have related contractions,
    at the contractible closure of the fiber of the left equivalence at
    the left point. *)
Theorem cper_equiv_contr T B f v f' v' E E' D : cereg E -> cereg E' ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq T E1 D1 T E1 D1) ->
  (forall E1 D1, kreach E E D E1 E1 D1 -> cteq B E1 D1 B E1 D1) ->
  cper (equiv T B) E D (ceval f E D) (ceval f' E' D) ->
  cper B E D (ceval v E D) (ceval v' E' D) ->
  cper (contractible (hfiber T B (equiv_fun f) v)) E D (ceval (app (snd f) v) E D)
    (ceval (app (snd f') v') E' D).
Proof.
  intros G G' HT HB Hf Hv; unfold equiv_fun.
  set (c := ceval f E D) in *; set (c' := ceval f' E' D) in *.
  set (b := ceval v E D) in *; set (b' := ceval v' E' D) in *.
  destruct (cper_reg _ _ _ _ _ Hv) as (Rb & Rb').
  unfold equiv in Hf; destruct Hf as (Rc & Rc' & HF & Hs & _).
  change (cper (TPi T (ty_ren S B)) E D (cfst c) (cfst c')) in HF.
  change (cper (TPi (ty_ren S B) (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B))
    (var 1) (var 0)))) (ccons (cfst c) E) D (csnd c) (csnd c')) in Hs.
  pose proof (cper_refl _ _ _ _ _ _ _ _ (cteq_fun_refl T B E D G HT HB) HF) as HF0.
  assert (HF1 : cper (TPi T (ty_ren S B)) E D (ceval (fst f) E D) (ceval (fst f) E D)).
  { refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst f E D G)) _).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst f E D G)) HF0). }
  pose proof (cper_refl _ _ _ _ _ _ _ _ (HB _ _ (kreach_refl _ _ _)) Hv) as Hv0.
  pose proof (cteq_fam_contr T B f v E D G HT HB HF1 Hv0) as HC.
  assert (GA : cereg (ccons (cfst c) E)) by (apply cereg_ccons; [apply creg_fst, Rc | exact G]).
  assert (Hb : cper (ty_ren S B) (cenv_ren (fun n => n) (ccons (cfst c) E)) D b b').
  { refine (cper_ext _ _ _ _ _ _ _ _ _ GA (cereg_ren _ _ GA) (ceenv_sym _ _ (ceenv_ren_id _))
      (seq_refl _) (comp_eq_refl _) (comp_eq_refl _) Rb Rb' _).
    exact (proj2 (proj1 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ GA G (cclo_sim_ren_cons B _ E D)
      Rb Rb' Rb Rb' (csim_refl _) (csim_refl _)) Hv). }
  pose proof (cper_pi_app _ _ _ _ _ _ (fun n => n) _ _ GA Hs Hb) as Q.
  assert (RQ : creg (capp (csnd c) b)) by (apply creg_app; [apply creg_snd, Rc | exact Rb]).
  assert (RQ' : creg (capp (csnd c') b')) by (apply creg_app; [apply creg_snd, Rc' | exact Rb']).
  assert (Q1 : cper (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0)))
    (ccons b (ccons (cfst c) E)) D (capp (csnd c) b) (capp (csnd c') b')).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Rb (cereg_ren _ _ GA)) (cereg_ccons _ _ Rb GA)
      _ (seq_refl _) _ _ RQ RQ' Q).
    - intros k; destruct k as [| k]; [apply comp_eq_refl | apply (ceenv_ren_id _ k)].
    - apply comp_eq_app; [apply (ceenv_ren_id (fun _ => csnd c) 0) | apply comp_eq_refl].
    - apply comp_eq_app; [apply (ceenv_ren_id (fun _ => csnd c') 0) | apply comp_eq_refl]. }
  apply (cper_teq _ _ _ _ _ _ _ _ HC) in Q1.
  refine (cper_r_ccof _ _ _ _ (capp (csnd c') b') _ G (creg_eval _ _ _ G') _ _).
  { apply ccof_sym; eapply ccof_trans; [apply ccof_eval_app, G' |].
    apply ccof_app; [apply creg_eval, G' | apply creg_snd, Rc' | apply creg_eval, G' | exact Rb' |
      apply ccof_eval_snd, G' | apply ccof_refl]. }
  refine (cper_l_ccof _ _ _ (capp (csnd c) b) _ _ G (creg_eval _ _ _ G) _ Q1).
  apply ccof_sym; eapply ccof_trans; [apply ccof_eval_app, G |].
  apply ccof_app; [apply creg_eval, G | apply creg_snd, Rc | apply creg_eval, G | exact Rb |
    apply ccof_eval_snd, G | apply ccof_refl].
Qed.
