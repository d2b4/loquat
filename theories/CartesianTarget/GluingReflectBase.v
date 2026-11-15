(** Reflection and reification for C5's gluing family (Gluing.v), as statements
    at a closure and its relations, and their cases at the types without
    parts and at the clauses that unfold a closure. Reflection: a term
    related to a neutral normal form (NfOf.v) is glued, at a type the
    closure glues, to a computation of the completeness model whose readings
    at the identity stage are cofinal with the neutral's reflection at the
    closure. Reification: a term glued to a computation of the model is
    related to the computation's readback at the closure. Here the
    statements, and [bool], the circle and the universes, whose neutrals
    read as normal forms. Part (n5d2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingReflectBase.v
    (CartesianUniverses), with reflection and reification at the natural
    numbers and the empty type, whose neutrals read as normal forms, and at
    unit, whose terms read as [tstar].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Gluing GluingReifyS1.
From Loquat.CartesianTarget Require Import GluingConvParts NbeS1Agree NfOfInv.
Import ListNotations.

(** * The statements *)

(** Reflection at a closure and its relations. *)
Definition grefl (A : ty) (rho : cenv) (delta : stage) (P : gtype) (E : gterm) : Prop :=
  forall Gamma T u e c, P Gamma T -> ne_of Gamma u e T -> cper A rho delta c c ->
    rcof (fun m => c m dvar) (fun m => reflect m A (cat rho m) delta e) -> E Gamma T u c.

(** Reification at a closure and its relation on terms, of a term glued at
    every later stage, at any level: a second projection's type asks the
    first projection glued at every later stage, and a family's instance its
    argument related to the term ([gtie]). *)
Definition greif (A : ty) (rho : cenv) (delta : stage) (E : gterm) : Prop :=
  forall l Gamma T u c t, E Gamma T u c -> gl l A rho delta Gamma T u c -> gtie Gamma T u c ->
    cper A rho delta c c -> crb A rho delta c t -> nf_of Gamma T u t.

Definition grr (A : ty) (rho : cenv) (delta : stage) (P : gtype) (E : gterm) : Prop :=
  grefl A rho delta P E /\ greif A rho delta E.

Lemma grr_same A rho delta P E Q F : gty_same P Q -> gtm_same E F -> grr A rho delta Q F -> grr A rho delta P E.
Proof.
  intros HP HE [Hr Hb]; split.
  - intros Gamma T u e c Hp He Hc Hq; apply HE, (Hr _ _ _ e); [apply HP, Hp | exact He | exact Hc | exact Hq].
  - intros l Gamma T u c t He; apply (Hb l), HE, He.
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

(** Reflection at the natural numbers or the empty type reads the
    neutral, and at unit reads [tstar]. *)
Lemma reflect_num_reads A rho delta e : (A = TNat \/ A = TEmpty) ->
  (forall m, reflect m A (cat rho m) delta e = RBot \/ reflect m A (cat rho m) delta e = RNf e) /\
  exists m, reflect m A (cat rho m) delta e = RNf e.
Proof.
  intros HA; split; [intros [| m]; [now left | right] | exists 1].
  all: destruct HA as [-> | ->]; reflexivity.
Qed.

Lemma reflect_unit_reads rho delta e :
  (forall m, reflect m TUnit (cat rho m) delta e = RBot \/ reflect m TUnit (cat rho m) delta e = RNf tstar) /\
  exists m, reflect m TUnit (cat rho m) delta e = RNf tstar.
Proof. split; [intros [| m]; [now left | now right] | exists 1; reflexivity]. Qed.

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
    split; [exact (Logic.conj Rc (Logic.conj (ne_of_typed _ _ _ _ He) Hp)) |].
    intros m; destruct (Hd m) as [E | E]; rewrite E; (split; [exact I |]); intros t Ht; [discriminate |].
    injection Ht as <-; exact (nf_ne _ _ _ (ne_of_ty _ _ _ _ _ He (tyof_bool _ _ _ _ Hp))).
  - intros _ Gamma T u c t [(_ & _ & Hp) Hg] _ _ _ ([| m] & Hr); [discriminate |]; cbn [readback] in Hr.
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
    split; [exact (Logic.conj Rc (Logic.conj (ne_of_typed _ _ _ _ He) Hp)) |].
    exact (gs1_nf _ _ _ _ Hn (gs1_head_ne _ _ _ _ He) (nf_ne_s1 _ _ _ (ne_of_ty _ _ _ _ _ He (tyof_s1 _ _ _ _ Hp)))).
  - intros _ Gamma T u c t [(Rc & _ & Hp) Hg] _ _ _ (m & Hr).
    exact (nf_of_ty _ _ _ _ _ (gs1_reify _ _ _ _ _ _ _ _ Hg Rc Hr) (TE_sym _ _ _ _ (tyof_s1 _ _ _ _ Hp))).
Qed.

(** * The natural numbers, the empty type and unit *)

Lemma grr_nat rho delta : grr TNat rho delta (tyof TNat rho delta)
  (fun Gamma T u c => gbase TNat rho delta Gamma T u c /\ gnf Gamma TNat u c).
Proof.
  split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    destruct (reflect_num_reads TNat rho delta e (or_introl eq_refl)) as [Hg Hx].
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [Hd _].
    split; [exact (Logic.conj Rc (Logic.conj (ne_of_typed _ _ _ _ He) Hp)) |].
    intros m; destruct (Hd m) as [E | E]; rewrite E; (split; [exact I |]); intros t Ht; [discriminate |].
    injection Ht as <-; exact (nf_ne_nat _ _ _ (ne_of_ty _ _ _ _ _ He (tyof_nat _ _ _ _ Hp))).
  - intros _ Gamma T u c t [(_ & _ & Hp) Hg] _ _ _ ([| m] & Hr); [discriminate |]; cbn [readback] in Hr.
    exact (nf_of_ty _ _ _ _ _ (proj2 (Hg (S m)) t Hr) (TE_sym _ _ _ _ (tyof_nat _ _ _ _ Hp))).
Qed.

Lemma grr_empty rho delta : grr TEmpty rho delta (tyof TEmpty rho delta)
  (fun Gamma T u c => gbase TEmpty rho delta Gamma T u c /\ gnf Gamma TEmpty u c).
Proof.
  split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    destruct (reflect_num_reads TEmpty rho delta e (or_intror eq_refl)) as [Hg Hx].
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [Hd _].
    split; [exact (Logic.conj Rc (Logic.conj (ne_of_typed _ _ _ _ He) Hp)) |].
    intros m; destruct (Hd m) as [E | E]; rewrite E; (split; [exact I |]); intros t Ht; [discriminate |].
    injection Ht as <-; exact (nf_ne_empty _ _ _ (ne_of_ty _ _ _ _ _ He (tyof_empty _ _ _ _ Hp))).
  - intros _ Gamma T u c t [(_ & _ & Hp) Hg] _ _ _ ([| m] & Hr); [discriminate |]; cbn [readback] in Hr.
    exact (nf_of_ty _ _ _ _ _ (proj2 (Hg (S m)) t Hr) (TE_sym _ _ _ _ (tyof_empty _ _ _ _ Hp))).
Qed.

(** At unit every term is related to [tstar], so reflection reads it and
    reification gives it. *)
Lemma grr_unit rho delta : grr TUnit rho delta (tyof TUnit rho delta)
  (fun Gamma T u c => gbase TUnit rho delta Gamma T u c /\ gnf Gamma TUnit u c).
Proof.
  split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    destruct (reflect_unit_reads rho delta e) as [Hg Hx].
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [Hd _].
    pose proof (ne_of_typed _ _ _ _ He) as Tu.
    split; [exact (Logic.conj Rc (Logic.conj Tu Hp)) |].
    intros m; destruct (Hd m) as [E | E]; rewrite E; (split; [exact I |]); intros t Ht; [discriminate |].
    injection Ht as <-; exact (nf_star _ _ (T_conv _ _ _ _ _ Tu (tyof_unit _ _ _ _ Hp))).
  - intros _ Gamma T u c t [(_ & Tu & Hp) _] _ _ _ ([| m] & Hr); [discriminate |]; cbn [readback] in Hr.
    destruct (c (S m) dvar); [..| discriminate]; injection Hr as <-.
    all: exact (nf_of_ty _ _ _ _ _ (nf_star _ _ (T_conv _ _ _ _ _ Tu (tyof_unit _ _ _ _ Hp)))
                  (TE_sym _ _ _ _ (tyof_unit _ _ _ _ Hp))).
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
    split; [exact (Logic.conj Rc (Logic.conj (ne_of_typed _ _ _ _ He) Hp)) | split; [| split]].
    + intros [| m] t Ht; [discriminate |]; cbn [readback] in Ht.
      destruct (Hd (S m)) as [E | E]; rewrite E in Ht; [discriminate |].
      injection Ht as <-; rewrite (pushlift_ne _ Hh); exact (nf_ne_u _ _ _ _ He').
    + intros A' d' (m & r & E); destruct (Hd m) as [E' | E']; rewrite E' in E; discriminate.
    + intros e' (m & E); destruct (Hd m) as [E' | E']; rewrite E' in E; [discriminate |].
      injection E as <-; rewrite (unlift_ne _ Hh); exact (nt_el _ _ _ _ He').
  - intros _ Gamma T u c t [(_ & _ & Hp) (Hr & _)] _ _ _ (m & Hb).
    exact (nf_of_ty _ _ _ _ _ (Hr _ _ Hb) (TE_sym _ _ _ _ (tyof_univ _ _ _ _ _ Hp))).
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
