(** The identity types' eliminator in C5's completeness model at a
    scrutinee reading a neutral: the relations between the data that
    NbeNeIdJ.v's [cneu_idJ] reads back. A neutral read at a stage has
    its ends, in its own environment, related to the identity type's
    ([id_end_part0], [id_end0], from [teq_id]'s neutral clause). Over a
    computation related to the right end, the variable [vsing] reflects
    at the singleton is related to the one reflected at the singleton
    over the right end ([cper_sing_reflect]); the pair of the variable
    and its reflexivity, to the pair of the right end and its
    reflexivity ([cper_pair_refl], [cper_pair_refl_end]); and the pair
    [idJ] reflects its motive under, to the pair of the left end and
    the scrutinee ([cper_cjpair]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumVar.v
    ([sum_var_part0], [cper_sum_var]), which relates the variables
    [vsumrec] reflects, and NbeSemIdJRead.v ([csem_motive_curry]) for
    the pair of the identity type's components. C4 has no identity
    types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Import Typing NbeNeIdJ NbePerLeft NbeKanIdLaws NbeSemGuardSigma NbeSemIdJRead
  NbeKanFill NbeRegularRead NbeSemIdJRefl.

(** * The ends of a neutral at an identity type *)

(** A neutral read at the stage [σ] has its ends, in its own
    environment, related to the identity type's, renamed by [ζ]. *)
Lemma id_end_part0 A a0 a1 rho delta c sigma m0 A1 a01 a11 rho1 d1 e zeta (bp : bool) :
  cereg rho -> cper (TId A a0 a1) rho delta c c ->
  c m0 (dcomp dvar sigma) = RNe (TId A1 a01 a11) rho1 d1 e ->
  cper A (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta)
    (ceval (if bp then a01 else a11) (cenv_ren zeta (cne_env c (dcomp dvar sigma))) d1)
    (ceval (if bp then a0 else a1) (cenv_ren zeta (cenv_shift sigma rho)) (dcomp sigma delta)).
Proof.
  intros G Hc E0.
  destruct (proj2 (proj2 (cper_id_elim _ _ _ _ _ _ _ G Hc)) c zeta (dcomp dvar sigma) dvar m0 A1 a01 a11 rho1 d1 e
              (or_introl eq_refl) E0) as (Q0 & Q1 & _).
  set (N := cne_env c (dcomp dvar sigma)) in *.
  assert (GN : cereg N) by (apply cereg_cne, (cper_reg _ _ _ _ _ Hc)).
  set (s2 := dcomp dvar (dcomp dvar sigma)) in *.
  assert (G0 : cereg (cenv_ren zeta (cenv_shift s2 rho))) by (apply cereg_ren, cereg_shift, G).
  assert (G1 : cereg (cenv_ren zeta (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (Sg : seq s2 sigma) by exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
  assert (Ee : ceenv (cenv_ren zeta (cenv_shift s2 rho)) (cenv_ren zeta (cenv_shift sigma rho)))
    by (apply ceenv_ren, ceenv_shift_seq; [exact G | exact Sg]).
  assert (Sd : seq (dcomp s2 delta) (dcomp sigma delta)) by (apply dcomp_seq; [exact Sg | apply seq_refl]).
  assert (Q : cper A (cenv_ren zeta (cenv_shift s2 rho)) (dcomp s2 delta)
    (ceval (if bp then a01 else a11) (cenv_ren zeta (cenv_shift dvar N)) (dcomp dvar d1))
    (ceval (if bp then a0 else a1) (cenv_ren zeta (cenv_shift s2 rho)) (dcomp s2 delta)))
    by (destruct bp; assumption).
  refine (cper_move _ _ _ _ _ _ _ _ _ G0 G1 Ee Sd
    (comp_eq_eval _ _ _ _ _ (ceenv_ren _ _ _ (ceenv_shift_dvar _ GN)) (dcomp_id_l _)) (comp_eq_eval _ _ _ _ _ Ee Sd)
    (creg_eval _ _ _ (cereg_ren _ _ GN)) (creg_eval _ _ _ G1) Q).
Qed.

(** The same, with no renaming. *)
Corollary id_end0 A a0 a1 rho delta c sigma m0 A1 a01 a11 rho1 d1 e (bp : bool) :
  cereg rho -> cper (TId A a0 a1) rho delta c c ->
  c m0 (dcomp dvar sigma) = RNe (TId A1 a01 a11) rho1 d1 e ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta)
    (ceval (if bp then a01 else a11) (cne_env c (dcomp dvar sigma)) d1)
    (ceval (if bp then a0 else a1) (cenv_shift sigma rho) (dcomp sigma delta)).
Proof.
  intros G Hc E0; pose proof (id_end_part0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun n => n) bp G Hc E0) as Q.
  assert (GN : cereg (cne_env c (dcomp dvar sigma))) by (apply cereg_cne, (cper_reg _ _ _ _ _ Hc)).
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gs) Gs (ceenv_ren_id _) (seq_refl _)
    (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)) (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _))
    (creg_eval _ _ _ GN) (creg_eval _ _ _ Gs) Q).
Qed.

(** * The pair of two variables *)

(** The pair of the last two variables of an environment is the pair of
    their computations, up to the fuel. *)
Lemma ccof_eval_pair_vars x a E D : creg x -> creg a ->
  ccof (ceval (pair (var 1) (var 0)) (ccons x (ccons a E)) D) (cjpair a x).
Proof.
  intros (Mx & _) (Ma & _); split; intros m.
  - exists m; intros s; destruct m as [| [| k]]; cbn; [exact I | split; exact I | split; apply rle_refl].
  - exists (S (S m)); intros s; cbn; split; [apply Ma | apply Mx]; repeat constructor.
Qed.

Section Ends.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm).
Hypothesis H1 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A).
Variables (D : stage) (tau : nat -> tm) (E : cenv).
Hypotheses (Hs : csat D phi) (G : cereg E) (El : csub_per Gamma D tau E tau E).

(** A judgment at every substitution of dimensions holds at the
    identity. *)
Lemma csem_dvar t B :
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (ty_dsubst zeta B)) ->
  csem_has_ty phi Gamma t B.
Proof.
  intros H; pose proof (H dvar) as H'.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id, tm_dsubst_id,
    ty_dsubst_id in H'; exact H'.
Qed.

(** The singleton over the variable, at a computation related to the
    right end, is the singleton over the right end. *)
Lemma cteq_sing_var a : cper (ty_subst tau A) E D a (ceval (tm_subst tau a1) E D) ->
  exists l, cteq l (singleton (ty_ren S (ty_subst tau A)) (var 0)) (ccons a E) D (ty_subst tau (singleton A a1)) E D.
Proof.
  intros P.
  pose proof (csem_dvar _ _ H1) as Ha1. pose proof (csem_ty_wf_l _ _ _ _ (proj1 Ha1)) as HA.
  pose proof (NbeSemEquiv.csem_ty_wk _ _ _ _ _ HA HA) as HA1.
  pose proof (csem_wf_singleton _ _ _ (var 0) HA1 (csem_var _ _ 0 _ (proj1 HA1) (in_here _ _))) as HT.
  destruct (proj2 HT) as (l & HL); exists l.
  pose proof (cper_reg _ _ _ _ _ P) as (Ra & _).
  pose proof (HL _ _ _ _ _ Hs (cereg_ccons _ _ Ra G) G (csub_per_up_l _ _ _ _ _ _ _ _ _ G G El P)) as T.
  rewrite !TypingLaws.ty_subst_singleton in T |- *; cbn [tm_subst up scons] in T.
  rewrite ty_subst_up_shift, TypingLaws.ty_subst_singleton, ty_subst_ren in T; cbn [tm_subst scons] in T; exact T.
Qed.

(** So the variable reflected at the singleton over a computation
    related to the right end, the variable [vsing] reflects, is related
    to the one reflected at the singleton over the right end, and so is
    the one at the singleton over any type equal to the endpoints' and
    a computation related to the first. *)
Lemma cper_sing_reflect A' tau' E' a a' : csem_ty_eq phi Gamma A A' -> cereg E' -> csub_per Gamma D tau E tau' E' ->
  cper (ty_subst tau A) E D a (ceval (tm_subst tau a1) E D) -> cper (ty_subst tau A) E D a a' ->
  cper (ty_subst tau (singleton A a1)) E D (creflect (ty_subst tau (singleton A a1)) E D (var 0))
    (creflect (singleton (ty_ren S (ty_dsubst D (ty_subst tau' A'))) (var 0)) (ccons a' E') dvar (var 0)).
Proof.
  intros HAA G' E2 P Pa; destruct (cteq_sing_var a P) as (l & T).
  pose proof (cper_reg _ _ _ _ _ Pa) as (Ra & Ra').
  assert (Ga : cereg (ccons a E)) by (apply cereg_ccons; assumption).
  assert (Ga' : cereg (ccons a' E')) by (apply cereg_ccons; assumption).
  destruct (proj2 (csem_sing_var_eq _ _ _ _ HAA)) as (l2 & H2).
  pose proof (H2 _ _ _ _ _ Hs Ga Ga' (csub_per_up _ _ _ _ _ _ _ _ _ G G' E2 Pa)) as T2.
  rewrite !TypingLaws.ty_subst_singleton, !ty_subst_up_shift in T2; cbn [tm_subst up scons] in T2.
  pose proof (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l l l2) T) as T1.
  pose proof (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r l l2) T2) as T2'.
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ G Ga Ga' (cteq_sym _ _ _ _ _ _ _ Ga G T1) T2') as T3.
  (* The right closure at the identity stage. *)
  apply (cteq_eenv _ _ _ _ _ _ _ E (dcomp D dvar) (ccons a' E') (dcomp dvar D) G Ga' G Ga' (ceenv_refl _)
    (seq_refl _) (ceenv_refl _) (seq_sym _ _ (dcomp_id_l _))) in T3.
  apply (proj2 (cteq_ty_dsubst _ _ _ dvar D _ _ _ _ G Ga')) in T3.
  rewrite ty_dsubst_id, TypingLaws.ty_dsubst_singleton, ty_dsubst_ren in T3; cbn [tm_dsubst] in T3.
  assert (Hv0 : nterm (var 0))
    by (split; [intros [H | [H | [H | [H | (? & H)]]]]; discriminate | intros [H | (? & H)]; discriminate]).
  exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ G Ga' Hv0 (cteq_cper_le _ _ _ _ _ _ _ _ (le_n _) G Ga' T3)).
Qed.

(** The pair of the variable and its reflexivity, evaluated at the
    identity stage, as at the stage [D]: it holds no dimension. *)
Lemma csim_pair_refl_dvar E1 : csim (ceval (pair (var 0) (trefl (var 0))) E1 dvar)
  (ceval (pair (var 0) (trefl (var 0))) E1 (dcomp dvar D)).
Proof.
  pose proof (NbeKanLeftSubst.csim_dsubst_at D (pair (var 0) (trefl (var 0))) E1 dvar) as K.
  cbn [tm_dsubst] in K; rewrite IdentityLaws.tm_dsubst_trefl in K; exact K.
Qed.

(** The pairs of the variable and its reflexivity over related
    computations, one related to the right end, are related at the
    singleton over the right end. *)
Lemma cper_pair_refl tau' E' a a' : cereg E' -> csub_per Gamma D tau E tau' E' ->
  cper (ty_subst tau A) E D a (ceval (tm_subst tau a1) E D) -> cper (ty_subst tau A) E D a a' ->
  cper (ty_subst tau (singleton A a1)) E D (ceval (pair (var 0) (trefl (var 0))) (ccons a E) dvar)
    (ceval (pair (var 0) (trefl (var 0))) (ccons a' E') dvar).
Proof.
  intros G' E2 P Pa; destruct (cteq_sing_var a P) as (l & T).
  pose proof (cper_reg _ _ _ _ _ Pa) as (Ra & Ra').
  assert (Ga : cereg (ccons a E)) by (apply cereg_ccons; assumption).
  assert (Ga' : cereg (ccons a' E')) by (apply cereg_ccons; assumption).
  pose proof (csem_pair_refl_var phi Gamma A (fun zeta => csem_ty_wf_l _ _ _ _ (proj1 (H1 zeta)))) as Hp.
  pose proof (proj2 Hp _ _ _ _ _ Hs Ga Ga' (csub_per_up _ _ _ _ _ _ _ _ _ G G' E2 Pa)) as W.
  rewrite TypingLaws.ty_subst_singleton, ty_subst_up_shift in W; cbn [tm_subst up scons] in W.
  rewrite !IdentityLaws.tm_subst_trefl in W; cbn [tm_subst up scons] in W.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Ga G T)) in W.
  apply (cper_move _ _ _ E D _ _ (ceval (pair (var 0) (trefl (var 0))) (ccons a E) (dcomp dvar D))
    (ceval (pair (var 0) (trefl (var 0))) (ccons a' E') (dcomp dvar D)) G G (ceenv_refl _) (seq_refl _)
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (dcomp_id_l _)))
    (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (dcomp_id_l _))) (creg_eval _ _ _ Ga)
    (creg_eval _ _ _ Ga')) in W.
  exact (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ Ga) (creg_eval _ _ _ Ga') (csim_pair_refl_dvar _)
    (csim_pair_refl_dvar _) W).
Qed.

(** The pair of the variable and its reflexivity, over a computation
    related to the right end, is related to the pair of the right end
    and its reflexivity, the base case's instance. *)
Lemma cper_pair_refl_end a : cper (ty_subst tau A) E D a (ceval (tm_subst tau a1) E D) ->
  cper (ty_subst tau (singleton A a1)) E D (ceval (pair (var 0) (trefl (var 0))) (ccons a E) dvar)
    (ceval (tm_subst tau (pair a1 (trefl a1))) E D).
Proof.
  intros P; destruct (cteq_sing_var a P) as (l & T).
  pose proof (cper_reg _ _ _ _ _ P) as (Ra & _).
  assert (Ga : cereg (ccons a E)) by (apply cereg_ccons; assumption).
  pose proof (csem_pair_refl_var phi Gamma A (fun zeta => csem_ty_wf_l _ _ _ _ (proj1 (H1 zeta)))) as Hp.
  pose proof (proj2 Hp _ _ _ _ _ Hs Ga G (csub_per_up_l _ _ _ _ _ _ _ _ _ G G El P)) as W.
  rewrite TypingLaws.ty_subst_singleton, ty_subst_up_shift in W; cbn [tm_subst up scons] in W.
  rewrite !IdentityLaws.tm_subst_trefl in W; cbn [tm_subst up scons] in W |- *; rewrite IdentityLaws.tm_subst_trefl.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Ga G T)) in W.
  apply (cper_l_eq _ _ _ _ (ceval (pair (var 0) (trefl (var 0))) (ccons a E) (dcomp dvar D))) in W;
    [| exact G | apply creg_eval, Ga | apply comp_eq_eval; [apply ceenv_refl | apply seq_sym, dcomp_id_l]].
  pose proof (cper_reg _ _ _ _ _ W) as (_ & Rw).
  exact (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ Ga) Rw (csim_pair_refl_dvar _) (NbeSimClo.csim_refl _) W).
Qed.

(** The pair of a computation related to the left end and one related
    to the scrutinee, the pair [idJ] reflects its motive under, is
    related to the pair of the left end and the scrutinee: the
    curried pair of NbeSemIdJRead.v ([csem_curry_pair]) at them. *)
Lemma cper_cjpair a x u : cper (ty_subst tau A) E D a (ceval (tm_subst tau a0) E D) ->
  cper (ty_subst tau (TId A a0 a1)) E D x (ceval (tm_subst tau u) E D) ->
  cper (ty_subst tau (singleton A a1)) E D (cjpair a x) (ceval (tm_subst tau (pair a0 u)) E D).
Proof.
  intros Pa Px.
  pose proof (csem_dvar _ _ H1) as Ha1. pose proof (csem_ty_wf_l _ _ _ _ (proj1 Ha1)) as HA.
  pose proof (cper_reg _ _ _ _ _ Pa) as (Ra & _). pose proof (cper_reg _ _ _ _ _ Px) as (Rx & _).
  assert (Ga : cereg (ccons a E)) by (apply cereg_ccons; assumption).
  assert (Gx : cereg (ccons x (ccons a E))) by (apply cereg_ccons; assumption).
  pose proof (csub_per_up_l _ _ _ _ _ _ _ _ _ G G El Pa) as S1.
  (* The scrutinee's type over the first component. *)
  destruct (proj2 (csem_singleton_fam _ _ _ _ HA Ha1)) as (lB & HB).
  pose proof (HB _ _ _ _ _ Hs Ga G S1) as TB.
  replace (ty_subst (scons (tm_subst tau a0) tau) (TId (ty_ren S A) (var 0) (tm_ren S a1)))
    with (ty_subst tau (TId A a0 a1)) in TB
    by (cbn [ty_subst tm_subst scons]; rewrite ty_subst_ren, tm_subst_ren; reflexivity).
  pose proof (csub_per_up_l _ _ _ _ _ _ _ _ _ Ga G S1 (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Ga G TB) Px)) as S2.
  pose proof (proj2 (csem_curry_pair _ _ _ _ Ha1) _ _ _ _ _ Hs Gx G S2) as W.
  cbn [tm_subst up scons tm_ren] in W.
  assert (EW : ty_subst (up (up tau)) (ty_subst (fun k : nat => var (S (S k))) (singleton A a1))
               = ty_ren (fun k => S (S k)) (ty_subst tau (singleton A a1))).
  { rewrite ty_subst_comp, ty_ren_subst; apply ty_subst_ext; intros n; cbn [up tm_subst].
    unfold up; cbn [scons]; rewrite tm_ren_comp; reflexivity. }
  rewrite EW in W; apply (proj1 (cper_ty_ren _ _ _ _ _ _ Gx)) in W.
  exact (cper_l_ccof _ _ _ _ _ _ G (creg_cjpair _ _ Ra Rx) (ccof_eval_pair_vars x a E D Rx Ra) W).
Qed.

End Ends.
