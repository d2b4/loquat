(** A type checker for the λ-calculus with a cost monad, proved sound
    and complete against the typing judgment, so typing is decidable.

    [T_sub] gives a computation every larger bound, so a term has many
    types, and the bound may grow at grades nested inside its type, as
    in [lam A (ret t)] at [TArr A (TM n B)] for every [n]. The checker
    synthesizes a pattern (`Cost/Patterns.v`): a type whose every grade
    is either exact or only bounded below, standing for all the types
    it matches. Domains
    of functions and the types of bound values are annotated, so they
    stay exact, and the branches of [ite] meet by intersecting their
    patterns. [bind A t u] carries the type [A] of the value it binds,
    since different bodies need different grades inside [A]: without
    the annotation a checker would solve constraints between grades.

    Source: Written here, following the type-checking function of
    Pierce, Types and Programming Languages, first edition (2002),
    chapters 10 and 16 (cited from memory): synthesis for Church-style
    terms, with the minimal types of algorithmic subtyping and the meet
    of the branches of a conditional; here the subsumption is only at
    the grades of the monad, so the meet is an intersection of patterns.

    System: Cost. Layer: algorithms.
    Dependencies: Cost.Syntax, Cost.Typing, Cost.Patterns, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Bool Lia.
From Loquat.Cost Require Import Syntax Typing Patterns.
Import ListNotations.

(** * Synthesis and checking *)

(** [infer G t] synthesizes the pattern of all the types of [t]. *)
Fixpoint infer (G : ctx) (t : tm) : option pat :=
  match t with
  | var x =>
      match nth_error G x with Some A => Some (flex (exact A)) | None => None end
  | lam A t =>
      match infer (A :: G) t with Some P => Some (PArr A P) | None => None end
  | app t u =>
      match infer G t, infer G u with
      | Some (PArr A P), Some Q => if mem A Q then Some (flex P) else None
      | _, _ => None
      end
  | tru | fls => Some PBool
  | ite c t e =>
      match infer G c, infer G t, infer G e with
      | Some PBool, Some P, Some Q => inter P Q
      | _, _, _ => None
      end
  | ret t =>
      match infer G t with Some P => Some (PM (AtLeast 0) P) | None => None end
  | bind A t u =>
      match infer G t, infer (A :: G) u with
      | Some (PM g P), Some (PM g' Q) =>
          if mem A P then Some (PM (AtLeast (grade_min g + grade_min g')) Q)
          else None
      | _, _ => None
      end
  | tick t =>
      match infer G t with
      | Some (PM g P) => Some (PM (AtLeast (S (grade_min g))) P)
      | _ => None
      end
  end.

Definition check (G : ctx) (t : tm) (T : ty) : bool :=
  match infer G t with
  | Some P => mem T P
  | None => false
  end.

Example infer_example :
  infer [] (lam TBool (ret (var 0))) = Some (PArr TBool (PM (AtLeast 0) PBool)).
Proof. reflexivity. Qed.

Example two_ticks_checks : check [] two_ticks (TM 2 TBool) = true.
Proof. reflexivity. Qed.

Example check_rejects : check [] two_ticks (TM 1 TBool) = false.
Proof. reflexivity. Qed.

(** The branches agree at the larger bound of the codomain. *)
Example check_ite_meet :
  check [] (ite tru (lam TBool (ret (var 0))) (lam TBool (tick (ret (var 0)))))
    (TArr TBool (TM 1 TBool)) = true.
Proof. reflexivity. Qed.

(** An argument must match the domain exactly inside the monad. *)
Example check_app_exact :
  check [TArr (TM 0 (TM 0 TBool)) TBool]
    (app (var 0) (ret (tick (ret tru)))) TBool = false.
Proof. reflexivity. Qed.

(** * Patterns of synthesized types *)

Lemma infer_sub G t P m n A : infer G t = Some P ->
  mem (TM m A) P = true -> m <= n -> mem (TM n A) P = true.
Proof.
  revert G P; induction t as [x | B t IH | t1 IH1 t2 IH2 | | |
    c IHc t1 IH1 t2 IH2 | t IH | B t1 IH1 t2 IH2 | t IH];
    intros G P E H Hle; simpl in E;
    repeat match type of E with
    | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate
    end;
    try (injection E as <-); try discriminate H;
    try (eapply flex_up; eassumption).
  2-4: exact (flex_up (PM (AtLeast _) _) _ _ _ H Hle).
  apply (inter_sound _ _ _ _ E) in H as [H1 H2].
  destruct (inter_complete p0 p1 (TM n A)) as [R [E' HR]];
    [eapply IH1; eauto | eapply IH2; eauto | congruence].
Qed.

(** A term has every type of [flex P] once it has every type of [P]. *)
Lemma has_type_flex G t P T :
  (forall T', mem T' P = true -> has_type G t T') ->
  mem T (flex P) = true -> has_type G t T.
Proof.
  intros HP H. apply flex_mem in H as [H | (m & n & A & -> & H & Hle)]; auto.
  eapply T_sub; eauto.
Qed.

(** * Soundness and completeness *)

Theorem infer_sound t : forall G P T,
  infer G t = Some P -> mem T P = true -> has_type G t T.
Proof.
  induction t as [x | B t IH | t1 IH1 t2 IH2 | | |
    c IHc t1 IH1 t2 IH2 | t IH | B t1 IH1 t2 IH2 | t IH];
    intros G P T E H; simpl in E;
    repeat match type of E with
    | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate
    end;
    try (injection E as <-); subst.
  - eapply has_type_flex; [| exact H].
    intros T' HT'. apply mem_exact_eq in HT' as ->. now constructor.
  - destruct T as [| B' T' |]; try discriminate. simpl in H.
    destruct (ty_eq_dec B' B) as [-> |]; [| discriminate].
    constructor. eauto.
  - eapply has_type_flex; [| exact H].
    intros T' HT'. apply (T_app _ t).
    + eapply IH1; [exact Heqo |]. simpl. now rewrite ty_eq_dec_refl.
    + eauto.
  - destruct T; try discriminate. constructor.
  - destruct T; try discriminate. constructor.
  - apply (inter_sound _ _ _ _ E) in H as [H1 H2]. constructor; eauto.
  - destruct T as [| | k A]; try discriminate. simpl in H.
    eapply T_sub; [constructor; eauto | lia].
  - destruct T as [| | k C]; try discriminate. simpl in H.
    apply andb_true_iff in H as [Hk H]. apply Nat.leb_le in Hk.
    eapply T_sub; [eapply (T_bind _ (grade_min g) (grade_min g0) B) | exact Hk].
    + eapply IH1; [exact Heqo |]. simpl. now rewrite in_grade_min, Heqb.
    + eapply IH2; [exact Heqo0 |]. simpl. now rewrite in_grade_min, H.
  - destruct T as [| | k A]; try discriminate. simpl in H.
    apply andb_true_iff in H as [Hk H].
    change ((S (grade_min g) <=? k) = true) in Hk. apply Nat.leb_le in Hk.
    eapply T_sub; [eapply (T_tick _ (grade_min g)) | exact Hk].
    eapply IH; [exact Heqo |]. simpl. now rewrite in_grade_min, H.
Qed.

Theorem infer_complete G t T : has_type G t T ->
  exists P, infer G t = Some P /\ mem T P = true.
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu | G | G
    | G A c t e Hc IHc Ht IHt He IHe | G A t Ht IH | G m n A B t u Ht IHt Hu IHu
    | G n A t Ht IH | G m n A t Ht IH Hle]; simpl.
  - rewrite Hx. eexists; split; [reflexivity |]. apply mem_flex, mem_exact.
  - destruct IH as [P [-> HP]]. eexists; split; [reflexivity |].
    simpl. now rewrite ty_eq_dec_refl.
  - destruct IHt as [[| A' P | g P] [-> HP]]; try discriminate. simpl in HP.
    destruct (ty_eq_dec A A') as [<- |]; [| discriminate].
    destruct IHu as [Q [-> HQ]]. rewrite HQ.
    eexists; split; [reflexivity |]. now apply mem_flex.
  - eauto.
  - eauto.
  - destruct IHc as [[| |] [-> HPc]]; try discriminate.
    destruct IHt as [P [-> HP]], IHe as [Q [-> HQ]].
    now apply inter_complete.
  - destruct IH as [P [-> HP]]. eexists; split; [reflexivity | exact HP].
  - destruct IHt as [[| | g P] [-> HP]]; try discriminate.
    destruct IHu as [[| | g' Q] [-> HQ]]; try discriminate.
    simpl in HP, HQ. apply andb_true_iff in HP as [Hg HP], HQ as [Hg' HQ].
    rewrite HP. eexists; split; [reflexivity |]. simpl. rewrite HQ, andb_true_r.
    apply in_grade_le in Hg, Hg'. apply Nat.leb_le. lia.
  - destruct IH as [[| | g P] [-> HP]]; try discriminate.
    simpl in HP. apply andb_true_iff in HP as [Hg HP].
    eexists; split; [reflexivity |]. simpl. rewrite HP, andb_true_r.
    apply in_grade_le in Hg. apply Nat.leb_le. lia.
  - destruct IH as [P [E HP]]. exists P. split; [exact E |].
    eapply infer_sub; eauto.
Qed.

Theorem check_correct G t T : check G t T = true <-> has_type G t T.
Proof.
  unfold check. split.
  - destruct (infer G t) eqn:E; [| discriminate]. now apply infer_sound.
  - intros H. now destruct (infer_complete _ _ _ H) as [P [-> HP]].
Qed.

Theorem has_type_dec G t T : {has_type G t T} + {~ has_type G t T}.
Proof.
  destruct (check G t T) eqn:E.
  - left. now apply check_correct.
  - right. intros H. apply check_correct in H. congruence.
Qed.
