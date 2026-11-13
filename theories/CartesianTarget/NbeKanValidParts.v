(** A validity of a closure's type over a set of points of C5's
    completeness model, whose only leaf is a decoding's code related at
    a universe ([cvalid]), its stability along [cclo_sb] ([cvalid_sb]),
    and the points a closure's lines reach ([preach]). NbeKanValidAny.v
    gives the Kan predicate against every right side from it. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanValidParts.v
    (CartesianUniverses), whose header gives the sources. Departure:
    [cvalid] has clauses at C5's sums, valid where both components are,
    and at identity types, valid where their type is, as at Σ and paths,
    and [cvalid_sb] has their cases (NbeSbSumId.v's [cclo_sb_sum_l],
    [cclo_sb_sum_r] and [cclo_sb_id_ty]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanInst.
From Loquat.CartesianTarget Require Import NbeKanSb NbeKanU SubstLaws NbeKanGlueAny.
Import ListNotations.

(** * Points *)

Definition pts := cenv -> stage -> Prop.

(** The points below a binder of a term of type [A]. *)
Definition pts_cons (A : ty) (P : pts) : pts :=
  fun E D => exists e E0, E = ccons e E0 /\ P E0 D /\ cper A E0 D e e.

(** The points below a binder of a dimension. *)
Definition pts_dim (P : pts) : pts := fun E D => exists r D0, D = dscons r D0 /\ P E D0.

(** The points where a cofibration holds. *)
Definition pts_on (a : cof) (P : pts) : pts := fun E D => P E D /\ decide [] (csubst D a) = true.

(** * Validity *)

(** [cvalid A P]: at each point of [P], each decoding in [A] is of a code related at a universe, at one
    level for that decoding, and each binder's type is related to itself at some level. *)
Fixpoint cvalid (A : ty) (P : pts) {struct A} : Prop :=
  match A with
  | TEl t => exists j, forall E D, P E D -> exists c, cper (TU j) E D (ceval t E D) c
  | TPi A B | TSigma A B =>
      (forall E D, P E D -> exists l, cteq l A E D A E D) /\ cvalid A P /\ cvalid B (pts_cons A P)
  | TPath A _ _ => cvalid A (pts_dim P)
  | TGlue a T _ B => cvalid T (pts_on a P) /\ cvalid B P
  | TSum A B => cvalid A P /\ cvalid B P
  | TId A _ _ => cvalid A P
  | _ => True
  end.

(** * Along [cclo_sb] *)

Lemma cteq_cclo_sb l X E D Y E2 D2 : cclo_sb X E D Y E2 D2 -> cteq l Y E2 D2 Y E2 D2 -> cteq l X E D X E D.
Proof.
  intros C (R & Dv); pose proof C as (GX & GY & _).
  destruct (teq_sb_lvl _ _ _ _ _ _ _ _ Dv GY GY) as (M & _).
  exists R; exact (M true _ _ _ _ _ _ GX GX C C).
Qed.

Lemma cper_cclo_sb X E D Y E2 D2 c c' : cclo_sb X E D Y E2 D2 -> cper X E D c c' -> cper Y E2 D2 c c'.
Proof.
  intros C (l & R & Dv & H); pose proof C as (GX & GY & _).
  destruct (teq_sb_lvl _ _ _ _ _ _ _ _ Dv GX GX) as (M & _).
  exists l, R; split; [exact (M false _ _ _ _ _ _ GY GY C C) | exact H].
Qed.

Section Binder.

Variables (A B Y1 Y2 : ty) (P P' : pts).
Variable (H1 : ty -> ty -> ty).
Hypotheses (Hdom : forall E D E' D', cclo_sb (H1 Y1 Y2) E' D' (H1 A B) E D -> cclo_sb Y1 E' D' A E D)
  (Hcod : forall E D E' D' e, creg e -> cclo_sb (H1 Y1 Y2) E' D' (H1 A B) E D ->
     cclo_sb Y2 (ccons e E') D' B (ccons e E) D)
  (HP : forall E' D', P' E' D' -> exists E D, P E D /\ cclo_sb (H1 Y1 Y2) E' D' (H1 A B) E D).

Lemma binder_self : (forall E D, P E D -> exists l, cteq l A E D A E D) ->
  forall E' D', P' E' D' -> exists l, cteq l Y1 E' D' Y1 E' D'.
Proof.
  intros HS E' D' Hp; destruct (HP _ _ Hp) as (E & D & Hq & C).
  destruct (HS _ _ Hq) as (l & T); exists l; exact (cteq_cclo_sb _ _ _ _ _ _ _ (Hdom _ _ _ _ C) T).
Qed.

Lemma binder_dom E' D' : P' E' D' -> exists E D, P E D /\ cclo_sb Y1 E' D' A E D.
Proof.
  intros Hp; destruct (HP _ _ Hp) as (E & D & Hq & C); exists E, D; split; [exact Hq | exact (Hdom _ _ _ _ C)].
Qed.

Lemma binder_cod E' D' : pts_cons Y1 P' E' D' -> exists E D, pts_cons A P E D /\ cclo_sb Y2 E' D' B E D.
Proof.
  intros (e & E0 & -> & Hp & He); destruct (HP _ _ Hp) as (E & D & Hq & C).
  destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  exists (ccons e E), D; split; [exists e, E; split; [reflexivity | split; [exact Hq |]] | exact (Hcod _ _ _ _ _ Re C)].
  exact (cper_cclo_sb _ _ _ _ _ _ _ _ (Hdom _ _ _ _ C) He).
Qed.

End Binder.

(** Validity holds at every instance of a valid type, at points each related by [cclo_sb] to a point of
    the original's. *)
Theorem cvalid_sb X : forall P P' sg tau, cvalid X P ->
  (forall E' D', P' E' D' -> exists E D, P E D /\ cclo_sb (ty_subst sg (ty_dsubst tau X)) E' D' X E D) ->
  cvalid (ty_subst sg (ty_dsubst tau X)) P'.
Proof.
  induction X as [| A IA B IB | A IA B IB | A IA a0 a1 | a T IT f B IB | | j | t | | | | A IA B IB | A IA a0 a1];
    intros P P' sg tau HV HP; cbn [ty_dsubst ty_subst] in *.
  - exact I.
  - destruct HV as (HS & HA & HB); split; [| split].
    + exact (binder_self A _ _ _ P P' TPi (fun _ _ _ _ => cclo_sb_pi_dom _ _ _ _ _ _ _ _) HP HS).
    + exact (IA _ _ _ _ HA (binder_dom A _ _ _ P P' TPi (fun _ _ _ _ => cclo_sb_pi_dom _ _ _ _ _ _ _ _) HP)).
    + refine (IB _ _ _ _ HB (binder_cod A B _ _ P P' TPi (fun _ _ _ _ => cclo_sb_pi_dom _ _ _ _ _ _ _ _) _ HP)).
      intros E D E' D' e Re C; exact (cclo_sb_pi_cod _ _ _ _ _ _ _ _ _ _ C (dsb_refl true _ Re)).
  - destruct HV as (HS & HA & HB); split; [| split].
    + exact (binder_self A _ _ _ P P' TSigma (fun _ _ _ _ => cclo_sb_sigma_fst _ _ _ _ _ _ _ _) HP HS).
    + exact (IA _ _ _ _ HA (binder_dom A _ _ _ P P' TSigma (fun _ _ _ _ => cclo_sb_sigma_fst _ _ _ _ _ _ _ _) HP)).
    + refine (IB _ _ _ _ HB (binder_cod A B _ _ P P' TSigma (fun _ _ _ _ => cclo_sb_sigma_fst _ _ _ _ _ _ _ _) _ HP)).
      intros E D E' D' e Re C; exact (cclo_sb_sigma_snd _ _ _ _ _ _ _ _ _ _ C (dsb_refl true _ Re)).
  - refine (IA _ _ _ _ HV _).
    intros E' D' (r & D0 & -> & Hp); destruct (HP _ _ Hp) as (E & D & Hq & C).
    exists E, (dscons r D); split; [exists r, D; split; [reflexivity | exact Hq] | exact (cclo_sb_path_line _ _ _ _ _ _ _ _ _ _ _ C)].
  - destruct HV as (HT & HB); split.
    + refine (IT _ _ _ _ HT _).
      intros E' D' (Hp & Hd); destruct (HP _ _ Hp) as (E & D & Hq & C).
      exists E, D; split; [split; [exact Hq |] | exact (cclo_sb_glue_T _ _ _ _ _ _ _ _ _ _ _ _ C)].
      rewrite <- (proj1 (cclo_sb_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ C)); exact Hd.
    + refine (IB _ _ _ _ HB _).
      intros E' D' Hp; destruct (HP _ _ Hp) as (E & D & Hq & C).
      exists E, D; split; [exact Hq | exact (cclo_sb_glue_B _ _ _ _ _ _ _ _ _ _ _ _ C)].
  - exact I.
  - exact I.
  - destruct HV as (j & Hj); exists j.
    intros E' D' Hp; destruct (HP _ _ Hp) as (E & D & Hq & C); destruct (Hj _ _ Hq) as (c & Hc).
    pose proof C as (GE' & GE & _).
    exists c; apply (cper_univ_move j E D).
    exact (cper_l_sb _ _ _ _ _ _ GE (creg_eval _ _ _ GE') (cclo_sb_el _ _ _ _ _ _ C) Hc).
  - exact I.
  - exact I.
  - exact I.
  - destruct HV as (HA & HB); split; [refine (IA _ _ _ _ HA _) | refine (IB _ _ _ _ HB _)];
      intros E' D' Hp; destruct (HP _ _ Hp) as (E & D & Hq & C); exists E, D; split; try exact Hq.
    + exact (cclo_sb_sum_l _ _ _ _ _ _ _ _ C).
    + exact (cclo_sb_sum_r _ _ _ _ _ _ _ _ C).
  - refine (IA _ _ _ _ HV _).
    intros E' D' Hp; destruct (HP _ _ Hp) as (E & D & Hq & C).
    exists E, D; split; [exact Hq | exact (cclo_sb_id_ty _ _ _ _ _ _ _ _ _ _ C)].
Qed.

(** * Instances at variables *)

Lemma env_sub_ren_vars (xi : nat -> nat) E D m :
  env_sub m (fun n => var (xi n)) (cat E m) D (cat (fun k => E (xi k)) m).
Proof.
  intros k j sigma Hj; destruct (eval_var_cases j (xi k) (cat E m) D sigma) as [-> | ->]; [apply rsub_bot | apply rsub_refl].
Qed.

Lemma env_sup_ren_vars (xi : nat -> nat) E D m :
  env_sup m (fun n => var (xi n)) (cat E m) D (cat (fun k => E (xi k)) m).
Proof. intros k sigma; apply rsup_refl. Qed.

(** A type renamed and substituted of dimensions, and the environment of the renaming's values. *)
Lemma cclo_sb_vars (xi : nat -> nat) tau X E D D2 : cereg E -> seq (dcomp D tau) D2 ->
  cclo_sb (ty_subst (fun n => var (xi n)) (ty_dsubst tau X)) E D X (fun k => E (xi k)) D2.
Proof.
  intros G Q; split; [exact G | split; [intros k; apply G | split]]; intros m;
    exists (fun n => var (xi n)), tau, m; (split; [reflexivity | split; [exact Q |]]);
    [apply env_sub_ren_vars | apply env_sup_ren_vars].
Qed.

Lemma ty_ren_vars xi Y : ty_ren xi Y = ty_subst (fun n => var (xi n)) Y.
Proof.
  rewrite <- (ty_subst_id_dvar (ty_ren xi Y)), ty_dsubst_id, ty_subst_ren; reflexivity.
Qed.

Lemma ty_subst_vars_id Y : ty_subst (fun n => var n) Y = Y.
Proof. rewrite <- (ty_subst_id_dvar Y) at 2; rewrite ty_dsubst_id; reflexivity. Qed.

(** * The points a closure reaches *)

(** The points of the lines of a pair reached from [rho] and [delta]. *)
Definition preach (rho : cenv) (delta : stage) : pts :=
  fun E D => exists E1 D1 x, kreach rho rho delta E1 E1 D1 /\ cereg E /\ ceenv E E1 /\ seq D (dscons x D1).

Lemma preach_form rho delta E D : cereg rho -> preach rho delta E D ->
  cereg E /\ exists xi s x, ceenv E (cenv_ren xi (cenv_shift s rho)) /\ seq D (dscons x (dcomp s delta)).
Proof.
  intros G (E1 & D1 & x & K & GE & HE & HD); split; [exact GE |].
  destruct (kreach_norm _ _ _ _ _ _ G G K) as (xi & s & H1 & _ & HD1).
  exists xi, s, x; split; [exact (ceenv_trans _ _ _ HE H1) | exact (seq_trans _ _ _ HD (dscons_seq _ _ _ HD1))].
Qed.

Lemma preach_intro rho delta F DF E D xi s x : kreach rho rho delta F F DF -> cereg E ->
  ceenv E (cenv_ren xi (cenv_shift s F)) -> seq D (dscons x (dcomp s DF)) -> preach rho delta E D.
Proof.
  intros K GE HE HD; exists (cenv_ren xi (cenv_shift s F)), (dcomp s DF), x.
  split; [exact (kreach_ren _ _ _ _ _ _ _ _ K) | split; [exact GE | split; [exact HE | exact HD]]].
Qed.

(** * At the identity stage *)

(** Validity at the points of a closure's lines moves to a pair reached, its stage substituted in. *)
Lemma cvalid_later X P rho delta F DF : cvalid X P -> cereg rho -> kreach rho rho delta F F DF ->
  (forall E D, preach rho delta E D -> P E D) ->
  cvalid (ty_dsubst (dup DF) X) (preach F dvar).
Proof.
  intros HV G K HP; destruct (kreach_reg _ _ _ _ _ _ G G K) as (GF & _).
  rewrite <- (ty_subst_vars_id (ty_dsubst _ X)).
  apply (cvalid_sb _ P); [exact HV |].
  intros E D Hp; destruct (preach_form _ _ _ _ GF Hp) as (GE & xi1 & s1 & x1 & HE & HD).
  exists E, (dcomp D (dup DF)); split; [| exact (cclo_sb_vars (fun n => n) _ _ _ _ _ GE (seq_refl _))].
  apply HP, (preach_intro _ _ _ _ _ _ xi1 s1 x1 K GE HE).
  exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ HD (seq_refl _)) (seq_point_dup_comp _ _ _ _ (fun n => eq_refl))).
Qed.
