(** Reflection and reification for C4's gluing family (Gluing.v), as
    statements at a closure and its relations, and their cases at the types
    without parts and at the clauses that unfold a closure. Reflection: a term
    related to a neutral normal form (NfOf.v) is glued, at a type the closure
    glues, to a computation of the completeness model whose readings at the
    identity stage are cofinal with the neutral's reflection at the closure.
    Reification: a term glued to a computation of the model is related to the
    computation's readback at the closure. Here [bool], the circle, the
    universes and a neutral code, whose neutrals read as normal forms ([gnf]
    at [TEl] reads them through [T]'s being the decoding of a neutral), and a
    decoded code and a Glue type whose cofibration holds, which unfold. Part
    (n4c5a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle),
    whose [glued_reflect_reify] states the two together by induction on a
    shape; its cases at [bool], the circle and a Glue type whose cofibration
    holds are restated here, and the universes and neutral codes after
    C4-SNe's ComputabilityLaws.v (CartesianUniverses_SNe). Departures: the
    two are stated at a closure's relations, and asked in the completeness
    model, since a family is asked only at arguments of it; and reflection is
    of a computation cofinal with the reflection, since a computation's
    readings are by fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Gluing, CartesianUniverses.GluingAgree,
    CartesianUniverses.GluingConvParts, CartesianUniverses.GluingReifyS1,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbeRbEl, CartesianUniverses.NbeReflectBool,
    CartesianUniverses.NbeS1Agree,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeUnglueCross,
    CartesianUniverses.NfOfInv, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export Gluing GluingReifyS1.
From Loquat.CartesianUniverses Require Import GluingAgree GluingConvParts NbeCperStat NbePerUnfold NbeRbEl NbeS1Agree
  NbeReflectBool NbeSubstWk NbeUnglueCross NfOfInv.
Import ListNotations.

(** * The statements *)

(** Reflection at a closure and its relations. *)
Definition grefl (A : ty) (rho : cenv) (delta : stage) (P : gtype) (E : gterm) : Prop :=
  forall Gamma T u e c, P Gamma T -> ne_of Gamma u e T -> cper A rho delta c c ->
    rcof (fun m => c m dvar) (fun m => reflect m A (cat rho m) delta e) -> E Gamma T u c.

(** Reification at a closure and its relation on terms. *)
Definition greif (A : ty) (rho : cenv) (delta : stage) (E : gterm) : Prop :=
  forall Gamma T u c t, E Gamma T u c -> cper A rho delta c c -> crb A rho delta c t -> nf_of Gamma T u t.

Definition grr (A : ty) (rho : cenv) (delta : stage) (P : gtype) (E : gterm) : Prop :=
  grefl A rho delta P E /\ greif A rho delta E.

Lemma grr_same A rho delta P E Q F : gty_same P Q -> gtm_same E F -> grr A rho delta Q F -> grr A rho delta P E.
Proof.
  intros HP HE [Hr Hb]; split.
  - intros Gamma T u e c Hp He Hc Hq; apply HE, (Hr _ _ _ e); [apply HP, Hp | exact He | exact Hc | exact Hq].
  - intros Gamma T u c t He; apply Hb, HE, He.
Qed.

(** * Readings below a normal form *)

Lemma rle_nf_inv a e : rle a (RNf e) -> a = RBot \/ a = RNf e.
Proof.
  destruct a; cbn; try contradiction; [| now left].
  intros H; injection H as ->; now right.
Qed.

(** A monotone computation cofinal with readings of [e] reads [e]. *)
Lemma rcof_nf_reads c e g : cmono c -> (forall m, g m = RBot \/ g m = RNf e) -> (exists m, g m = RNf e) ->
  rcof (fun m => c m dvar) g -> (forall m, c m dvar = RBot \/ c m dvar = RNf e) /\ crnf c e.
Proof.
  intros Mc Hg (m0 & E0) [H1 H2]; split.
  - intros m; destruct (H1 m) as (m' & L); destruct (Hg m') as [E | E]; rewrite E in L.
    + left; exact (rle_bot_inv _ L).
    + exact (rle_nf_inv _ _ L).
  - destruct (H2 m0) as (m1 & L); rewrite E0 in L; cbn in L.
    exists m1; intros m Hm; pose proof (Mc _ _ Hm dvar) as L'; rewrite L in L'; exact L'.
Qed.

(** Reflection at a type without parts reads the neutral. *)
Lemma reflect_head_reads A rho delta e : (A = TBool \/ A = TS1 \/ exists j, A = TU j) ->
  (forall m, reflect m A (cat rho m) delta e = RBot \/ reflect m A (cat rho m) delta e = RNf e) /\
  exists m, reflect m A (cat rho m) delta e = RNf e.
Proof.
  intros HA; split; [intros [| m]; [now left | right] | exists 1].
  all: destruct HA as [-> | [-> | (j & ->)]]; reflexivity.
Qed.

(** A neutral's normal form is not a lift. *)
Lemma pushlift_ne e : ne_head e -> pushlift e = e.
Proof. destruct e; cbn; easy. Qed.

Lemma unlift_ne e : ne_head e -> unlift e = e.
Proof. destruct e; cbn; easy. Qed.

Lemma nf_of_ty Gamma A A' u t : nf_of Gamma A u t -> ty_eq [] Gamma A A' -> nf_of Gamma A' u t.
Proof. intros H E; exact (nf_conv _ _ _ _ _ _ H (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H)) E). Qed.

Lemma ne_of_ty Gamma A A' u e : ne_of Gamma u e A -> ty_eq [] Gamma A A' -> ne_of Gamma u e A'.
Proof. intros H E; exact (no_conv _ _ _ _ _ _ H (Typing.E_refl _ _ _ _ (ne_of_typed _ _ _ _ H)) E). Qed.

(** * [bool] *)

Lemma grr_bool rho delta : grr TBool rho delta (tyof TBool rho delta)
  (fun Gamma T u c => gbase TBool rho delta Gamma T u c /\ gnf Gamma TBool u c).
Proof.
  split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    destruct (reflect_head_reads TBool rho delta e (or_introl eq_refl)) as [Hg Hx].
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [Hd _].
    split; [exact (conj Rc (conj (ne_of_typed _ _ _ _ He) Hp)) |].
    intros m; destruct (Hd m) as [E | E]; rewrite E; (split; [exact I |]); intros t Ht; [discriminate |].
    injection Ht as <-; exact (nf_ne _ _ _ (ne_of_ty _ _ _ _ _ He (tyof_bool _ _ _ _ Hp))).
  - intros Gamma T u c t [(_ & _ & Hp) Hg] _ ([| m] & Hr); [discriminate |]; cbn [readback] in Hr.
    exact (nf_of_ty _ _ _ _ _ (proj2 (Hg (S m)) t Hr) (TE_sym _ _ _ _ (tyof_bool _ _ _ _ Hp))).
Qed.

(** * The circle *)

Lemma grr_s1 rho delta : grr TS1 rho delta (tyof TS1 rho delta)
  (fun Gamma T u c => gbase TS1 rho delta Gamma T u c /\ gs1 Gamma u c).
Proof.
  split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    destruct (reflect_head_reads TS1 rho delta e (or_intror (or_introl eq_refl))) as [Hg Hx].
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [_ Hn].
    split; [exact (conj Rc (conj (ne_of_typed _ _ _ _ He) Hp)) |].
    exact (gs1_nf _ _ _ _ Hn (gs1_head_ne _ _ _ _ He) (nf_ne_s1 _ _ _ (ne_of_ty _ _ _ _ _ He (tyof_s1 _ _ _ _ Hp)))).
  - intros Gamma T u c t [(Rc & _ & Hp) Hg] _ (m & Hr).
    exact (nf_of_ty _ _ _ _ _ (gs1_reify _ _ _ _ _ _ _ _ Hg Rc Hr) (TE_sym _ _ _ _ (tyof_s1 _ _ _ _ Hp))).
Qed.

(** * The universes *)

Lemma grr_univ G j rho delta : grr (TU j) rho delta (tyof (TU j) rho delta) (guniv_tm G j rho delta).
Proof.
  split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    destruct (reflect_head_reads (TU j) rho delta e (or_intror (or_intror (ex_intro _ j eq_refl)))) as [Hg Hx].
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [Hd _].
    pose proof (ne_of_head _ _ _ _ He) as Hh.
    pose proof (ne_of_ty _ _ _ _ _ He (tyof_univ _ _ _ _ _ Hp)) as He'.
    split; [exact (conj Rc (conj (ne_of_typed _ _ _ _ He) Hp)) | split; [| split]].
    + intros [| m] t Ht; [discriminate |]; cbn [readback] in Ht.
      destruct (Hd (S m)) as [E | E]; rewrite E in Ht; [discriminate |].
      injection Ht as <-; rewrite (pushlift_ne _ Hh); exact (nf_ne_u _ _ _ _ He').
    + intros A' d' (m & r & E); destruct (Hd m) as [E' | E']; rewrite E' in E; discriminate.
    + intros e' (m & E); destruct (Hd m) as [E' | E']; rewrite E' in E; [discriminate |].
      injection E as <-; rewrite (unlift_ne _ Hh); exact (nt_el _ _ _ _ He').
  - intros Gamma T u c t [(_ & _ & Hp) (Hr & _)] _ (m & Hb).
    exact (nf_of_ty _ _ _ _ _ (Hr _ _ Hb) (TE_sym _ _ _ _ (tyof_univ _ _ _ _ _ Hp))).
Qed.

(** * A neutral code *)

Lemma eval_ne_reads t rho delta e n : cereg rho -> ccne (ceval t rho delta) dvar e ->
  eval n t (cat rho (S n)) delta dvar = RBot \/ eval n t (cat rho (S n)) delta dvar = RNf e.
Proof.
  intros Gr He; destruct (eval_ne_above _ _ _ _ Gr He) as (m1 & E).
  pose proof (eval_le n (Nat.max n m1) t (cat rho (S n)) (cat rho (S (Nat.max n m1))) delta dvar
    (Nat.le_max_l _ _) (fun k => cereg_mono _ Gr k _ _ (le_n_S _ _ (Nat.le_max_l _ _)))) as L.
  rewrite (E _ (Nat.le_max_r _ _)) in L; exact (rle_nf_inv _ _ L).
Qed.

(** A type read as the decoding of a neutral equals a decoding. *)
Lemma tyof_ne t rho delta e Gamma T : cereg rho -> ccne (ceval t rho delta) dvar e ->
  tyof (TEl t) rho delta Gamma T -> exists c, ty_eq [] Gamma (TEl c) T.
Proof.
  intros Gr He (N & Rd & Hn & _).
  rewrite (crbty_unique _ _ _ _ _ Gr Rd (crbty_ne_of _ _ _ _ Gr He)) in Hn.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & (l & c & -> & _) & Eq); exists c; exact Eq.
Qed.

Lemma grr_ne t rho delta e0 : cereg rho -> ccne (ceval t rho delta) dvar e0 ->
  grr (TEl t) rho delta (tyof (TEl t) rho delta)
    (fun Gamma T u c => gbase (TEl t) rho delta Gamma T u c /\ gnf Gamma T u c).
Proof.
  intros Gr He0; split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    assert (Hg : forall m, reflect m (TEl t) (cat rho m) delta e = RBot \/ reflect m (TEl t) (cat rho m) delta e = RNf e).
    { intros [| m]; [now left |]; rewrite reflect_el.
      destruct (eval_ne_reads t rho delta e0 m Gr He0) as [E | E]; rewrite E; [now left | now right]. }
    assert (Hx : exists m, reflect m (TEl t) (cat rho m) delta e = RNf e).
    { destruct (eval_ne_above _ _ _ _ Gr He0) as (m1 & E); exists (S m1); rewrite reflect_el, (E _ (le_n _)); reflexivity. }
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [Hd _].
    destruct (tyof_ne _ _ _ _ _ _ Gr He0 Hp) as (c0 & Eq).
    split; [exact (conj Rc (conj (ne_of_typed _ _ _ _ He) Hp)) |].
    intros m; destruct (Hd m) as [E | E]; rewrite E; (split; [exact I |]); intros t0 Ht; [discriminate |].
    injection Ht as <-.
    exact (nf_of_ty _ _ _ _ _ (nf_ne_el _ _ _ _ (ne_of_ty _ _ _ _ _ He (TE_sym _ _ _ _ Eq))) Eq).
  - intros Gamma T u c t0 [_ Hg] Hc ([| m] & Hr); [discriminate |]; rewrite readback_el in Hr.
    destruct (eval_ne_reads t rho delta e0 m Gr He0) as [E | E]; rewrite E in Hr; [discriminate |].
    exact (proj2 (Hg (S m)) t0 Hr).
Qed.

(** * The clauses that unfold *)

(** The relation of a closure reads back. *)
Lemma cper_crb_self A rho delta c : cereg rho -> cper A rho delta c c -> exists t, crb A rho delta c t.
Proof.
  intros Gr (l & R & D & H).
  destruct (cper_crb l _ _ _ _ _ _ c c Gr Gr (ex_intro _ R D) (ex_intro _ l (ex_intro _ R (conj D H))))
    as (t & Ht & _); exists t; exact Ht.
Qed.

Lemma grr_glue_on a T f B rho delta P E : cereg rho -> decide [] (csubst delta a) = true ->
  grr T rho delta P E -> grr (TGlue a T f B) rho delta P E.
Proof.
  intros Gr Ha [Hr Hb]; split.
  - intros Gamma X u e c Hp He Hc Hq.
    refine (Hr _ _ _ e _ Hp He (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Gr Ha) Hc) _).
    exact (rcof_trans _ _ _ Hq (rcof_reflect_glue_on _ _ _ _ _ _ e (cereg_mono _ Gr) Ha)).
  - intros Gamma X u c t He Hc Hd.
    pose proof (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Gr Ha) Hc) as Hc'.
    pose proof (proj1 (proj1 (cper_reg _ _ _ _ _ Hc))) as Mc.
    destruct (cper_crb_self _ _ _ _ Gr Hc') as (t' & Ht).
    pose proof (crb_glue_on a T f B _ _ _ _ (cereg_mono _ Gr) Mc Ha Ht) as Ht'.
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) Mc Hd Ht'); exact (Hb _ _ _ _ _ He Hc' Ht).
Qed.

(** The relation at [TEl t], where [t] reads a code, is at the code's
    decoding. *)
Lemma cper_el_code t rho delta A1 delta1 c c' : cereg rho -> ccode (ceval t rho delta) dvar A1 delta1 ->
  cper (TEl t) rho delta c c' -> cper A1 (ccode_env (ceval t rho delta) dvar) delta1 c c'.
Proof.
  intros Gr Hc (l & R & D & H).
  pose proof (teq_el_l_inv l (uels l) _ _ _ _ _ _ _ _ _ (cereg_mono _ Gr) Hc D) as D'.
  exact (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr D') H).
Qed.

Lemma grr_el t rho delta A1 delta1 P E : cereg rho -> ccode (ceval t rho delta) dvar A1 delta1 ->
  grr A1 (ccode_env (ceval t rho delta) dvar) delta1 P E -> grr (TEl t) rho delta P E.
Proof.
  intros Gr Hk [Hr Hb]; split.
  - intros Gamma X u e c Hp He Hc Hq.
    refine (Hr _ _ _ e _ Hp He (cper_el_code _ _ _ _ _ _ _ Gr Hk Hc) _).
    exact (rcof_trans _ _ _ Hq (rcof_reflect_el _ _ _ _ _ e (cereg_mono _ Gr) Hk)).
  - intros Gamma X u c t0 He Hc Hd.
    pose proof (cper_el_code _ _ _ _ _ _ _ Gr Hk Hc) as Hc'.
    pose proof (proj1 (proj1 (cper_reg _ _ _ _ _ Hc))) as Mc.
    destruct (cper_crb_self _ _ _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)) Hc') as (t' & Ht).
    pose proof (crb_el _ _ _ _ _ _ _ (cereg_mono _ Gr) Mc Hk Ht) as Ht'.
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) Mc Hd Ht'); exact (Hb _ _ _ _ _ He Hc' Ht).
Qed.

(** * Examples *)

(** A neutral of [bool] is glued, and its reflection reads back to it. *)
Example grefl_var rho delta Gamma T c : tyof TBool rho delta Gamma T -> has_ty [] Gamma (var 0) T ->
  cper TBool rho delta c c ->
  rcof (fun m => c m dvar) (fun m => reflect m TBool (cat rho m) delta (var 0)) ->
  gnf Gamma TBool (var 0) c.
Proof.
  intros Hp Ht Hc Hq; exact (proj2 (proj1 (grr_bool rho delta) _ _ _ _ _ Hp (no_var _ _ _ Ht) Hc Hq)).
Qed.
