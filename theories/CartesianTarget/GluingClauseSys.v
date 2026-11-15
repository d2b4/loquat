(** Systems of terms and cofibrations over the clauses of a normal form
    in C5, for the gluing of a composition at an identity type (part
    (n5d5c6c2) of C5's Norm, docs/plans/c5-norm.md), whose tube the
    clauses give only as a pair at each. The system [tsys] of terms [p C]
    at the clauses [Cs], by [tsplit], is typed under their disjunction
    where the terms are typed at their clauses and agree on the overlaps
    of two clauses, and equals each term under its clause
    ([tsys_typed]). The joined cofibration [tcof] is the disjunction of
    each consistent clause's cofibration [c C] under the clause; what
    holds under each disjunct holds under it ([tcof_cases],
    [tcof_tm_eq]).

    Source: Written here, following C5's Evaluation.v, whose [rbsys]
    writes a system read at faces, and Domain.v, whose [vidcof] joins
    the cofibrations of a tube's pairs; [tm_eq_dnf] follows
    NfOfClauses.v's [tm_eq_clauses]. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Clauses.
From Loquat.CartesianTarget Require Import NfOfClauses.
Import ListNotations.

(** * The system of paths *)

(** The system of the terms [p C] at the clauses [Cs]: a [tsplit] on each
    clause, [abort] for none and at an absurd clause, as Evaluation.v's
    [rbsys] writes a system read at faces. *)
Fixpoint tsys (p : list Normal.eqn -> tm) (Cs : list (list Normal.eqn)) : tm :=
  match Cs with
  | [] => abort
  | C :: Cs => tsplit (conj C) (if clause_ok C then p C else abort) (dnf Cs) (tsys p Cs)
  end.
(** The disjunction of each consistent clause's cofibration [c C] under
    the clause, as Domain.v's [vidcof] joins the cofibrations of a tube's
    pairs. *)
Fixpoint tcof (c : list Normal.eqn -> cof) (Cs : list (list Normal.eqn)) : cof :=
  match Cs with
  | [] => cbot
  | C :: Cs => if clause_ok C then cor (cand (conj C) (c C)) (tcof c Cs) else tcof c Cs
  end.
Lemma cof_le_comp chi psi phi : cof_le chi psi -> cof_le psi phi -> cof_le chi phi.
Proof. intros H1 H2 c Hc; exact (entails_le _ _ _ (H2 c Hc) H1). Qed.
(** A clause of a list entails the list's disjunction. *)
Lemma entails_dnf_in C Cs psi : In C Cs -> entails (conj C :: psi) (dnf Cs).
Proof.
  induction Cs as [| C' Cs IH]; [intros [] | intros [<- | H]; cbn [dnf]].
  - apply E_or_l, entails_head.
  - apply E_or_r, IH, H.
Qed.
(** Equality under a disjunction of clauses from equality under each. *)
Lemma tm_eq_dnf Cs : forall psi Gamma u v X,
  (forall C, In C Cs -> tm_eq (conj C :: psi) Gamma u v X) ->
  entails psi (dnf Cs) -> wf_ty psi Gamma X -> has_ty psi Gamma u X -> has_ty psi Gamma v X ->
  tm_eq psi Gamma u v X.
Proof.
  induction Cs as [| C Cs IH]; intros psi Gamma u v X H Hc HX Hu Hv; cbn [dnf] in Hc.
  - exact (E_trans _ _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hc Hu) (E_sym _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hc Hv))).
  - apply (tm_eq_or _ _ _ _ _ _ _ Hc HX Hu Hv); [apply H; now left |].
    apply IH; [intros C' HC' | apply entails_head | now apply wf_ty_cof_cons | now apply has_ty_cof_weaken | now apply has_ty_cof_weaken].
    refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (H C' (or_intror HC')) _ _).
    apply cof_le_incl; intros x [<- | Hx]; [now left | now right; right].
Qed.
Lemma tm_eq_absurd2 psi Gamma u v X : entails psi cbot -> has_ty psi Gamma u X -> has_ty psi Gamma v X ->
  tm_eq psi Gamma u v X.
Proof.
  intros Hb Hu Hv; exact (E_trans _ _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hb Hu) (E_sym _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hb Hv))).
Qed.

Section Sys.
Variables (phi : list cof) (Gamma : list ty) (X : ty) (p : list Normal.eqn -> tm).
Hypothesis HX : wf_ty phi Gamma X.

Let HXp chi : cof_le chi phi -> wf_ty chi Gamma X.
Proof. intros H; exact (proj1 (proj2 judg_cof_le) _ _ _ HX _ H). Qed.

(** A system of terms typed at its clauses and equal on their overlaps is
    typed under their disjunction, and equals each term under its clause. *)
Lemma tsys_typed Cs :
  (forall C, In C Cs -> clause_ok C = true -> has_ty (conj C :: phi) Gamma (p C) X) ->
  (forall C C', In C Cs -> In C' Cs -> clause_ok C = true -> clause_ok C' = true ->
     tm_eq (conj C' :: conj C :: phi) Gamma (p C) (p C') X) ->
  forall psi, cof_le psi phi -> entails psi (dnf Cs) ->
  has_ty psi Gamma (tsys p Cs) X /\
  (forall C, In C Cs -> clause_ok C = true -> tm_eq (conj C :: psi) Gamma (tsys p Cs) (p C) X).
Proof.
  induction Cs as [| C Cs IH]; intros Hp Hov psi Hle Hc; cbn [tsys dnf] in *.
  - split; [| intros _ []]. exact (T_abort _ _ _ Hc (HXp _ Hle)).
  - pose proof (IH (fun C' H => Hp C' (or_intror H)) (fun C1 C2 H1 H2 => Hov C1 C2 (or_intror H1) (or_intror H2))) as IH'.
    set (pc := if clause_ok C then p C else abort).
    assert (Hpc : forall chi, cof_le chi (conj C :: psi) -> has_ty chi Gamma pc X).
    { intros chi H; unfold pc; destruct (clause_ok C) eqn:Hok.
      - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ (Hp C (or_introl eq_refl) Hok) _
          (cof_le_comp _ _ _ H (cof_le_cons _ _ _ Hle))).
      - apply T_abort; [exact (entails_le _ _ _ (clause_absurd_hyp C psi Hok) H) |].
        exact (HXp _ (cof_le_comp _ _ _ H (cof_le_comp _ _ _ (cof_le_tl _ _) Hle))). }
    assert (HIH : forall chi, cof_le chi (dnf Cs :: psi) -> has_ty chi Gamma (tsys p Cs) X /\
      (forall C', In C' Cs -> clause_ok C' = true -> tm_eq (conj C' :: chi) Gamma (tsys p Cs) (p C') X)).
    { intros chi H; apply IH'; [exact (cof_le_comp _ _ _ H (cof_le_comp _ _ _ (cof_le_tl _ _) Hle)) |].
      exact (entails_le _ _ _ (entails_head _ _) H). }
    assert (Hag : forall chi, cof_le chi psi -> tm_eq (dnf Cs :: conj C :: chi) Gamma pc (tsys p Cs) X).
    { intros chi H.
      assert (H1 : cof_le (dnf Cs :: conj C :: chi) (conj C :: psi))
        by (apply cof_le_cons_r; [exact (cof_le_comp _ _ _ (cof_le_tl _ _) (cof_le_comp _ _ _ (cof_le_tl _ _) H)) | apply E_hyp; cbn; tauto]).
      assert (H2 : cof_le (dnf Cs :: conj C :: chi) (dnf Cs :: psi))
        by (apply cof_le_cons, (cof_le_comp _ _ _ (cof_le_tl _ _) H)).
      apply (tm_eq_dnf Cs); [| apply entails_head | exact (HXp _ (cof_le_comp _ _ _ H2 (cof_le_comp _ _ _ (cof_le_tl _ _) Hle)))
        | exact (Hpc _ H1) | exact (proj1 (HIH _ H2))].
      intros C' HC'.
      assert (H3 : cof_le (conj C' :: dnf Cs :: conj C :: chi) (dnf Cs :: conj C :: chi)) by apply cof_le_tl.
      destruct (clause_ok C') eqn:Hok'.
      2: { apply tm_eq_absurd2; [exact (entails_le _ _ _ (clause_absurd_hyp C' _ Hok') (cof_le_incl _ _ (incl_refl _))) |
             exact (Hpc _ (cof_le_comp _ _ _ H3 H1)) | exact (proj1 (HIH _ (cof_le_comp _ _ _ H3 H2)))]. }
      destruct (clause_ok C) eqn:Hok.
      2: { apply tm_eq_absurd2; [| exact (Hpc _ (cof_le_comp _ _ _ H3 H1)) | exact (proj1 (HIH _ (cof_le_comp _ _ _ H3 H2)))].
           apply (entails_le _ _ _ (clause_absurd_hyp C [] Hok)); intros x [<- | []]; apply E_hyp; cbn; tauto. }
      unfold pc; try rewrite Hok.
      refine (E_trans _ _ _ _ _ _ _ (E_sym _ _ _ _ _ (proj2 (HIH _ H2) C' HC' Hok'))).
      refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (Hov C C' (or_introl eq_refl) (or_intror HC') Hok Hok') _ _).
      apply cof_le_cons, cof_le_cons_r; [| apply E_hyp; cbn; tauto].
      exact (cof_le_comp _ _ _ (cof_le_tl _ _) (cof_le_comp _ _ _ (cof_le_tl _ _) (cof_le_comp _ _ _ H Hle))). }
    assert (Hts : forall chi, cof_le chi psi -> has_ty chi Gamma (tsplit (conj C) pc (dnf Cs) (tsys p Cs)) X).
    { intros chi H; apply T_split; [exact (entails_le _ _ _ Hc H) | exact (HXp _ (cof_le_comp _ _ _ H Hle)) | | | exact (Hag _ H)].
      - exact (Hpc _ (cof_le_cons _ _ _ H)).
      - exact (proj1 (HIH _ (cof_le_cons _ _ _ H))). }
    split; [exact (Hts _ (cof_le_incl _ _ (incl_refl _))) |].
    intros C0 [<- | HC0] Hok0.
    + refine (E_trans _ _ _ _ _ _ (E_split_l _ _ _ _ _ _ _ (Hts _ (cof_le_tl _ _)) (entails_head _ _)) _).
      unfold pc; rewrite Hok0; apply Typing.E_refl.
      exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ (Hp C (or_introl eq_refl) Hok0) _ (cof_le_cons _ _ _ Hle)).
    + refine (E_trans _ _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ (Hts _ (cof_le_tl _ _)) (entails_dnf_in _ _ _ HC0)) _).
      assert (H4 : cof_le (conj C0 :: psi) (dnf Cs :: psi)) by (apply cof_le_cons_r; [apply cof_le_tl | apply entails_dnf_in, HC0]).
      refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (proj2 (HIH _ H4) C0 HC0 Hok0) _ _).
      apply cof_le_incl; intros x [<- | Hx]; cbn; tauto.
Qed.
End Sys.

(** * The joined cofibration *)

Lemma tcof_intro c Cs psi C : In C Cs -> clause_ok C = true ->
  entails psi (conj C) -> entails psi (c C) -> entails psi (tcof c Cs).
Proof.
  induction Cs as [| C' Cs IH]; [intros [] | intros [<- | HC] Hok H1 H2; cbn [tcof]].
  - rewrite Hok; apply E_or_l, E_and_intro; assumption.
  - destruct (clause_ok C'); [apply E_or_r |]; exact (IH HC Hok H1 H2).
Qed.

(** What each disjunct entails, the joined cofibration entails. *)
Lemma tcof_cases c Cs : forall psi b,
  (forall C, In C Cs -> clause_ok C = true -> entails (c C :: conj C :: psi) b) ->
  entails (tcof c Cs :: psi) b.
Proof.
  induction Cs as [| C Cs IH]; intros psi b H; cbn [tcof].
  - apply Entailment.E_absurd, entails_head.
  - destruct (clause_ok C) eqn:Hok.
    2: { exact (IH psi b (fun C' HC' => H C' (or_intror HC'))). }
    apply (E_or_elim _ (cand (conj C) (c C)) (tcof c Cs)); [| | apply entails_head].
    + apply (E_and_elim _ (conj C) (c C)); [apply entails_head |].
      apply (entails_le _ _ _ (H C (or_introl eq_refl) Hok)); intros x [<- | [<- | Hx]]; apply E_hyp; cbn; tauto.
    + apply (entails_le _ _ _ (IH psi b (fun C' HC' => H C' (or_intror HC')))).
      intros x [<- | Hx]; apply E_hyp; cbn; tauto.
Qed.

(** Equality under the joined cofibration from equality under each disjunct. *)
Lemma tcof_tm_eq c Cs : forall psi Gamma u v X,
  (forall C, In C Cs -> clause_ok C = true -> tm_eq (c C :: conj C :: psi) Gamma u v X) ->
  wf_ty (tcof c Cs :: psi) Gamma X -> has_ty (tcof c Cs :: psi) Gamma u X -> has_ty (tcof c Cs :: psi) Gamma v X ->
  tm_eq (tcof c Cs :: psi) Gamma u v X.
Proof.
  induction Cs as [| C Cs IH]; intros psi Gamma u v X H HX Hu Hv; cbn [tcof] in *.
  - exact (tm_eq_absurd2 _ _ _ _ _ (entails_head _ _) Hu Hv).
  - destruct (clause_ok C) eqn:Hok.
    2: { exact (IH psi Gamma u v X (fun C' HC' => H C' (or_intror HC')) HX Hu Hv). }
    apply (tm_eq_or _ _ (cand (conj C) (c C)) (tcof c Cs) _ _ _ (entails_head _ _) HX Hu Hv).
    + refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (H C (or_introl eq_refl) Hok) _ _).
      intros x [<- | [<- | Hx]].
      * exact (entails_and_r _ _ _ (entails_head _ _)).
      * exact (entails_and_l _ _ _ (entails_head _ _)).
      * apply E_hyp; cbn; tauto.
    + set (psi' := cor (cand (conj C) (c C)) (tcof c Cs) :: psi).
      assert (Hle : cof_le (tcof c Cs :: psi') psi') by apply cof_le_tl.
      apply (IH psi').
      * intros C' HC' Hok'; refine (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ (H C' (or_intror HC') Hok') _ _).
        intros x [<- | [<- | Hx]]; apply E_hyp; cbn; tauto.
      * exact (proj1 (proj2 judg_cof_le) _ _ _ HX _ Hle).
      * exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hu _ Hle).
      * exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hv _ Hle).
Qed.
