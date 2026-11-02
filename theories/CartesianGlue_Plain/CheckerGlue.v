(** The cases of C2-Plain's type checker that read a Glue type: [glue],
    checked, and [unglue], inferred, where they are decided, under
    absurd hypotheses or under prime ones that do not entail their
    cofibration, as in C2; and the formation of Glue types. Under prime
    hypotheses a type equal to the Glue type of a [glue], or of
    [unglue]'s argument, is read as a Glue type with an equivalent
    cofibration and equal parts (GlueInversion.v), so [glue]'s parts are checked at the parts of the type it is checked
    at, and [unglue]'s open terms are compared with those of its
    argument's type. Part (b2) of C2-Plain's Dec beyond the
    experiments.

    Source: Written here, following C2's CheckerGlue.v and the case of
    Glue types of its CheckerTypes.v (CartesianGlue), for the fragment's
    rules. Departures from C2: an equivalence is a pair [qeqv f g] of
    open terms, so [unglue] and Glue types are decided at such a pair
    and refuted at any other term, and the open terms are checked and
    compared each in the context extended by its argument's type.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.CheckerCases,
    CartesianGlue_Plain.GlueInversion, CartesianGlue_Plain.FaceDecision,
    CartesianGlue_Plain.Injectivity, CartesianGlue_Plain.Inversion,
    CartesianGlue_Plain.Substitution, CartesianGlue_Plain.SysFaces,
    CartesianGlue_Plain.Stability, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianGlue_Plain Require Import CheckerCases GlueInversion FaceDecision
  Injectivity Inversion Substitution SysFaces Stability.
Import ListNotations.

(** Where [glue] and [unglue] are decided. *)
Definition decisive (phi : list cof) (a : cof) : Type :=
  {entails phi cbot} + {cof_prime phi /\ ~ entails phi a}.

(** * Glue types *)

Definition form_glue phi a T f g B :
  forms phi B -> forms (a :: phi) T -> checks (a :: phi) f -> checks (a :: phi) g ->
  forms phi (TGlue a T (qeqv f g) B).
Proof.
  intros fB fT cf cg Gamma HG; pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  destruct (fB _ HG) as [HB | N];
    [| right; intros H; exact (N (proj1 (wf_glue_inv _ _ _ _ _ _ _ H)))].
  destruct (fT _ HG') as [HT | N];
    [| right; intros H; exact (N (proj1 (proj2 (wf_glue_inv _ _ _ _ _ _ _ H))))].
  pose proof (wf_ty_cof_weaken _ a _ _ HB) as HB'.
  pose proof (C_cons _ _ _ HG' HT) as HGT; pose proof (C_cons _ _ _ HG' HB') as HGB.
  destruct (cf _ _ HGT (wf_ty_weaken _ _ _ _ HGT HB')) as [Hf | N];
    [| right; intros H; exact (N (proj1 (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ _ H)))))].
  destruct (cg _ _ HGB (wf_ty_weaken _ _ _ _ HGB HT)) as [Hg | N]; [left; now apply W_glue |].
  right; intros H; exact (N (proj2 (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ _ H))))).
Defined. (* computes: a decider, run by reduction *)

(** A Glue type whose equivalence is no pair of open terms is no type. *)
Definition form_glue_other phi a T e B :
  (forall f g, e <> qeqv f g) -> forms phi (TGlue a T e B).
Proof.
  intros Ne Gamma _; right; intros (f & g & E & _)%wf_glue_inv_any; exact (Ne _ _ E).
Defined. (* computes: a decider, run by reduction *)

(** * [glue] *)

(** The identity of booleans as an equivalence. *)
Lemma wf_glue_bool phi Gamma a :
  wf_ctx phi Gamma -> wf_ty phi Gamma (TGlue a TBool (qeqv (var 0) (var 0)) TBool).
Proof.
  intros HG; pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  pose proof (C_cons _ _ _ HG' (W_bool _ _ HG')) as HGb.
  apply W_glue; [exact (W_bool _ _ HG) | exact (W_bool _ _ HG') | |];
    apply T_var; first [exact HGb | constructor].
Qed.

Definition check_glue phi a t u :
  decisive phi a -> checks (a :: phi) t -> checks phi u -> checks phi (glue a t u).
Proof.
  intros [Hbot | [Hp Na]] ct cu Gamma A HG HA;
    pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  - pose proof (entails_bot_cons _ a Hbot) as Hbot'.
    destruct (cu _ TBool HG (W_bool _ _ HG)) as [Hu | N];
      [| right; intros (T & f & g & B & _ & Hu & _)%glue_ty_inv;
         exact (N (has_ty_absurd _ _ _ _ _ Hbot Hu (W_bool _ _ HG)))].
    destruct (ct _ TBool HG' (W_bool _ _ HG')) as [Ht | N];
      [| right; intros (T & f & g & B & _ & _ & Ht & _)%glue_ty_inv;
         exact (N (has_ty_absurd _ _ _ _ _ Hbot' Ht (W_bool _ _ HG')))].
    left; apply (has_ty_absurd _ _ _ (TGlue a TBool (qeqv (var 0) (var 0)) TBool) _ Hbot);
      [| exact HA].
    apply (T_glue _ _ _ _ _ _ _ _ _ (wf_glue_bool _ _ a HG) Hu Ht).
    apply (E_trans _ _ _ abort); [| apply E_sym]; apply E_absurd;
      first [exact Hbot' | exact Ht | exact (has_ty_cof_weaken _ _ _ _ _ Hu)].
  - destruct (whd_ok _ _ _ HA) as (HW & EW).
    destruct (glue_view (whd phi A)) as [(a' & T' & e' & B' & EV) | NG].
    + rewrite EV in HW, EW.
      destruct (qeqv_view e') as [(f' & g' & ->) | Ne];
        [| exfalso; destruct (wf_glue_inv_any _ _ _ _ _ _ HW) as (f' & g' & E & _);
           exact (Ne _ _ E)].
      pose proof (glue_check_inv phi Gamma a t u A _ _ _ _ _ Hp Na EV) as Inv.
      destruct (entails_dec (a :: phi) a') as [Ha | N];
        [| right; intros H; exact (N (proj1 (Inv H)))].
      destruct (entails_dec (a' :: phi) a) as [Ha' | N];
        [| right; intros H; exact (N (proj1 (proj2 (Inv H))))].
      destruct (glue_cof_conv _ _ _ _ _ _ _ _ HW Ha' Ha) as [HWa EWa].
      destruct (wf_glue_inv _ _ _ _ _ _ _ HWa) as (HB & HT & Hf & _).
      destruct (cu _ B' HG HB) as [Hu | N];
        [| right; intros H; exact (N (proj1 (proj2 (proj2 (Inv H)))))].
      destruct (ct _ T' HG' HT) as [Ht | N];
        [| right; intros H; exact (N (proj1 (proj2 (proj2 (proj2 (Inv H))))))].
      pose proof (has_ty_subst1 _ _ _ _ _ _ HG' Hf Ht) as Hft; rewrite ty_subst1_shift in Hft.
      destruct (tm_eq_dec_cof (a :: phi) Gamma (tm_subst1 t f') u B' Hft
                  (has_ty_cof_weaken _ _ _ _ _ Hu)) as [E | N];
        [| right; intros H; exact (N (proj2 (proj2 (proj2 (proj2 (Inv H))))))].
      left; refine (T_conv _ _ _ _ _ (T_glue _ _ _ _ _ _ _ _ _ HWa Hu Ht E) _).
      exact (TE_trans _ _ _ _ _ EWa (TE_sym _ _ _ _ EW)).
    + right; intros (T & f & g & B & _ & _ & _ & _ & EX)%glue_ty_inv.
      destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na EX) as (a1 & T1 & e1 & B1 & EV & _).
      exact (NG _ _ _ _ EV).
Defined. (* computes: a decider, run by reduction *)

(** * [unglue] *)

Definition infer_unglue phi a f g h :
  decisive phi a -> checks (a :: phi) f -> checks (a :: phi) g -> infers phi h ->
  infers phi (unglue a (qeqv f g) h).
Proof.
  intros [Hbot | [Hp Na]] cf cg ih Gamma HG; pose proof (wf_ctx_cof_weaken _ a _ HG) as HG'.
  - pose proof (entails_bot_cons _ a Hbot) as Hbot'.
    pose proof (C_cons _ _ _ HG' (W_bool _ _ HG')) as HGb.
    destruct (cf _ TBool HGb (W_bool _ _ HGb)) as [Hf | N];
      [| right; intros X (T & B & HW & _)%unglue_qeqv_inv; apply N;
         exact (has_ty_absurd_ctx _ _ _ _ _ _ _ Hbot' (W_bool _ _ HG') (W_bool _ _ HGb)
                  (proj1 (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ _ HW)))))].
    destruct (cg _ TBool HGb (W_bool _ _ HGb)) as [Hg | N];
      [| right; intros X (T & B & HW & _)%unglue_qeqv_inv; apply N;
         exact (has_ty_absurd_ctx _ _ _ _ _ _ _ Hbot' (W_bool _ _ HG') (W_bool _ _ HGb)
                  (proj2 (proj2 (proj2 (wf_glue_inv _ _ _ _ _ _ _ HW)))))].
    destruct (ih _ HG) as [[P [HP _]] | N];
      [| right; intros X (T & B & _ & Hh & _)%unglue_qeqv_inv; exact (N _ Hh)].
    assert (HW : wf_ty phi Gamma (TGlue a TBool (qeqv f g) TBool))
      by (apply W_glue; [exact (W_bool _ _ HG) | exact (W_bool _ _ HG') | exact Hf | exact Hg]).
    left; exists TBool; apply principal_absurd; [exact Hbot |].
    exact (T_unglue _ _ _ _ _ _ _ _ HW (has_ty_absurd _ _ _ _ _ Hbot HP HW)).
  - destruct (ih _ HG) as [[P [HP Hpr]] | N];
      [| right; intros X (T & B & _ & Hh & _)%unglue_qeqv_inv; exact (N _ Hh)].
    destruct (whd_ok _ _ _ (has_ty_wf_ty _ _ _ _ HP)) as (HW & EW).
    destruct (glue_view (whd phi P)) as [(a' & T' & e' & B' & EV) | NG].
    + rewrite EV in HW, EW.
      destruct (qeqv_view e') as [(f' & g' & ->) | Ne];
        [| exfalso; destruct (wf_glue_inv_any _ _ _ _ _ _ HW) as (f' & g' & E & _);
           exact (Ne _ _ E)].
      pose proof (fun X => unglue_infer_inv phi Gamma a f g h P X _ _ _ _ _ Hp Na EV Hpr) as Inv.
      destruct (entails_dec (a :: phi) a') as [Ha | N];
        [| right; intros X H; exact (N (proj1 (Inv _ H)))].
      destruct (entails_dec (a' :: phi) a) as [Ha' | N];
        [| right; intros X H; exact (N (proj1 (proj2 (Inv _ H))))].
      destruct (glue_cof_conv _ _ _ _ _ _ _ _ HW Ha' Ha) as [HWa EWa].
      destruct (wf_glue_inv _ _ _ _ _ _ _ HWa) as (HB & HT & Hf' & Hg').
      pose proof (wf_ty_cof_weaken _ a _ _ HB) as HB'.
      pose proof (C_cons _ _ _ HG' HT) as HGT; pose proof (C_cons _ _ _ HG' HB') as HGB.
      destruct (cf _ _ HGT (wf_ty_weaken _ _ _ _ HGT HB')) as [Hf | N];
        [| right; intros X H; exact (N (proj1 (proj2 (proj2 (Inv _ H)))))].
      destruct (cg _ _ HGB (wf_ty_weaken _ _ _ _ HGB HT)) as [Hg | N];
        [| right; intros X H; exact (N (proj1 (proj2 (proj2 (proj2 (Inv _ H))))))].
      destruct (tm_eq_dec_cof _ _ _ _ _ Hf Hf') as [Ef | N];
        [| right; intros X H; exact (N (proj1 (proj2 (proj2 (proj2 (proj2 (Inv _ H)))))))].
      destruct (tm_eq_dec_cof _ _ _ _ _ Hg Hg') as [Eg | N];
        [| right; intros X H;
           exact (N (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Inv _ H))))))))].
      assert (HWf : wf_ty phi Gamma (TGlue a T' (qeqv f g) B')) by (now apply W_glue).
      assert (Hh : has_ty phi Gamma h (TGlue a T' (qeqv f g) B')).
      { refine (T_conv _ _ _ _ _ HP (TE_trans _ _ _ _ _ EW
          (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EWa) _))).
        apply TE_glue; [exact HWa | apply E_hyp, in_eq | apply E_hyp, in_eq
          | exact (TE_refl _ _ _ HT) | exact (E_sym _ _ _ _ _ Ef) | exact (E_sym _ _ _ _ _ Eg)
          | exact (TE_refl _ _ _ HB)]. }
      left; exists B'; split; [exact (T_unglue _ _ _ _ _ _ _ _ HWf Hh) |].
      intros X H; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Inv _ H))))))).
    + right; intros X (T & B & _ & Hh & _)%unglue_qeqv_inv.
      destruct (glue_inv_prime _ _ _ _ _ _ _ Hp Na (TE_sym _ _ _ _ (Hpr _ Hh)))
        as (a1 & T1 & e1 & B1 & EV & _).
      exact (NG _ _ _ _ EV).
Defined. (* computes: a decider, run by reduction *)

(** [unglue] at a term that is no pair of open terms has no type. *)
Definition infer_unglue_other phi a e h :
  (forall f g, e <> qeqv f g) -> infers phi (unglue a e h).
Proof.
  intros Ne Gamma _; right; intros X (T & f & g & B & E & _)%unglue_inv; exact (Ne _ _ E).
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [unglue] of [glue] at the identity of booleans infers [bool]. *)
Example unglue_glue_principal a :
  principal [cbot] [] (unglue a (qeqv (var 0) (var 0)) (glue a ttrue ttrue)) TBool.
Proof.
  apply principal_absurd; [apply E_hyp, in_eq |].
  pose proof (wf_glue_bool [cbot] [] a (C_nil _)) as HW.
  apply (T_unglue _ _ _ _ _ _ _ _ HW).
  pose proof (T_true [cbot] [] (C_nil _)) as Ht.
  pose proof (T_true (a :: [cbot]) [] (C_nil _)) as Ht'.
  exact (T_glue _ _ _ _ _ _ _ _ _ HW Ht Ht' (E_refl _ _ _ _ Ht')).
Qed.
