(** Neutral pairs in C3's completeness model: the projections of a
    computation that reads a neutral pair at a stage, the family of the
    pair, which [cper] at [Σ] asks to be equal to the type's, the
    readings that are neutral pairs, and readback of a pair.

    Source: Written here, following C2's NbeNePair.v (CartesianGlue),
    with the circle's stuck composition among the readings and the
    circle among the types, and through it C1c's NbeNePair.v
    (CartesianPiSigma), with a neutral's closure taken at its head (NbeGlue.v) and the
    readings of Glue types. C1c's file
    follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47), whose reflection at function types, an
    application of a neutral reflected at the family's instance, is
    restated here for the projections of a neutral pair; C1c's second
    projection reads its family at the pair's first projection from the
    stage on (Domain.v's [vsnd]), so its closure is equal, not
    identical, to the expected one.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeGlue, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeGlue.

(** * Projections of a neutral pair *)

Lemma cneu_fst A B rho delta c sigma e :
  cneu (TSigma A B) rho delta c sigma e -> cneu A rho delta (cfst c) sigma (fst e).
Proof.
  intros N; destruct (cneu_head _ _ _ _ _ _ N) as (A1 & rho1 & delta1 & Hh & G & T & R).
  destruct A1 as [| | A1 B1 | | |]; simpl in T, Hh; try rewrite Hh in T; try contradiction.
  exists A1, rho1, delta1; split; [exact G | split; [apply T | exact (rcof_fst _ _ R)]].
Qed.

(** The second projection of a neutral pair is the neutral reflected
    at the family's instance at the pair's first projection, read from
    the stage on. *)
Lemma cneu_snd_at B rho delta c sigma A1 B1 rho1 delta1 e a :
  creg c -> cereg rho1 ->
  rcof (fun m => c m sigma) (fun m => RNe (TSigma A1 B1) (cat rho1 m) delta1 e) ->
  cteq B (ccons a rho) delta B1 (ccons (comp_shift sigma (cfst c)) rho1) delta1 ->
  creg a ->
  cneu B (ccons a rho) delta (csnd c) sigma (snd e).
Proof.
  intros (Mc & Vc) G (H1 & H2) T Ra.
  pose proof (cenv_mono_reg _ G) as Mr.
  exists B1, (ccons (comp_shift sigma (cfst c)) rho1), delta1.
  split; [apply cereg_ccons; [apply creg_shift, creg_fst; split; assumption | exact G] |].
  split; [exact T |]; split; intros m.
  - destruct (H1 m) as (m' & Hl). exists (Nat.max m m').
    apply (rle_trans _ (vsnd (RNe (TSigma A1 B1) (cat rho1 m') delta1 e)
                          (vshift sigma (cfst c (Nat.max m m')))));
      [apply rle_snd; [exact Hl | apply vle_shift; intros s; apply rle_fst, Mc; lia] |].
    simpl; apply rle_reflect; [| apply seq_refl].
    intros [| k]; [apply vle_refl | apply Mr; lia].
  - destruct (H2 m) as (m' & Hl).
    assert (Hl' : rle (RNe (TSigma A1 B1) (cat rho1 m) delta1 e) (c (Nat.max m m') sigma))
      by (eapply rle_trans; [exact Hl | apply Mc; lia]).
    exists (Nat.max m m'); unfold csnd.
    destruct (c (Nat.max m m') sigma) as [| A2 rho2 delta2 e2 | | | | | |];
      simpl in Hl'; try contradiction.
    destruct Hl' as (<- & Hd & <- & Hr); simpl.
    apply rle_reflect; [| exact Hd].
    intros [| k]; [apply vle_shift; intros s; apply rle_fst, Mc; lia | intros s; apply Hr].
Qed.

Lemma cneu_snd A B rho delta c sigma e a : creg c ->
  cneu (TSigma A B) rho delta c sigma e -> cper A rho delta a (comp_shift sigma (cfst c)) ->
  cneu B (ccons a rho) delta (csnd c) sigma (snd e).
Proof.
  intros Rc N Ha; destruct (cneu_head _ _ _ _ _ _ N) as (A1 & rho1 & delta1 & Hh & G & T & R).
  destruct A1 as [| | A1 B1 | | |]; simpl in T, Hh; try rewrite Hh in T; try contradiction.
  apply (cneu_snd_at _ _ _ _ _ A1 B1 rho1 delta1); try assumption.
  - apply (proj1 (proj2 T)), Ha.
  - apply (cper_reg _ _ _ _ _ Ha).
Qed.

(** * The family of a neutral pair *)

(** [cper] at [Σ] asks of the neutral pairs a computation reads that
    their families be equal to the type's; so does a computation
    cofinal at one stage with a related one, or reading there a neutral
    pair at a closure equal to the type's. *)
Lemma clause_rcof A B rho delta x y d sigma m A1 B1 rho1 delta1 e :
  cereg rho -> creg d -> cper (TSigma A B) rho delta x y ->
  rcof (fun m => d m sigma) (fun m => x m dvar) ->
  d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
  forall xi a a', cper A (cenv_ren xi rho) delta a a' ->
  cteq B (ccons a (cenv_ren xi rho)) delta B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1.
Proof.
  intros Gr Rd (Rx & _ & _ & _ & N) (H1 & H2) E xi a a' Ha.
  destruct (H1 m) as (m' & Hl); rewrite E in Hl.
  destruct (rle_ne_inv _ _ _ _ _ Hl) as (rho' & delta' & E' & Hd).
  destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (Ha0 : cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) a a')
    by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha); cregs;
        first [apply ceenv_ren, ceenv_sym, ceenv_shift_id; exact Gr
              | apply seq_sym, dcomp_id_l | apply comp_eq_refl]).
  pose proof (N x xi dvar m' A1 B1 rho' delta' e (or_introl eq_refl) E' a a' Ha0) as T.
  assert (T1 : cteq B (ccons a (cenv_ren xi rho)) delta
                 B1 (ccons a' (cenv_ren xi (cne_env x dvar))) delta1)
    by (refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T); cregs;
        first [apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_id; exact Gr]
              | apply dcomp_id_l | apply seq_sym, Hd | apply ceenv_refl]).
  refine (cteq_cle _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1); cregs; [apply cenv_cof_refl |].
  apply cenv_cof_ccons; cregs; [split; apply cle_refl |].
  apply cenv_cof_ren, cenv_cof_sym, (rcof_env _ _ (conj H1 H2)).
Qed.

Lemma clause_cneu A B rho delta d sigma e m A1 B1 rho1 delta1 e' :
  cereg rho -> creg d -> cneu (TSigma A B) rho delta d sigma e ->
  d m sigma = RNe (TSigma A1 B1) rho1 delta1 e' ->
  forall xi a a', cper A (cenv_ren xi rho) delta a a' ->
  cteq B (ccons a (cenv_ren xi rho)) delta B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1.
Proof.
  intros Gr Rd N E xi a a' Ha.
  destruct (cneu_head _ _ _ _ _ _ N) as (A2 & rho2 & delta2 & Hh & G2 & T & H1 & H2).
  destruct A2 as [| | A2 B2 | | |]; simpl in T, Hh; try rewrite Hh in T; try contradiction.
  destruct (H1 m) as (m' & Hl); rewrite E in Hl; simpl in Hl.
  destruct Hl as (Heq & Hd & _ & _); injection Heq as <- <-.
  destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (Ha0 : cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) a a')
    by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha); cregs;
        first [apply ceenv_ren, ceenv_sym, ceenv_shift_id; exact Gr
              | apply seq_sym, dcomp_id_l | apply comp_eq_refl]).
  pose proof (proj2 (proj2 (proj2 T)) xi dvar a a' Ha0) as T0.
  assert (T1 : cteq B (ccons a (cenv_ren xi rho)) delta B1 (ccons a' (cenv_ren xi rho2)) delta1).
  { refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T0); cregs;
      first [apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_id; assumption]
            | apply dcomp_id_l | idtac].
    intros i; rewrite (dcomp_id_l delta2 i); symmetry; apply Hd. }
  refine (cteq_cle _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1); cregs; [apply cenv_cof_refl |].
  apply cenv_cof_ccons; cregs; [split; apply cle_refl |].
  apply cenv_cof_ren, (rcof_env _ _ (conj H2 H1)).
Qed.

Corollary clause_rcof0 A B rho delta x y d sigma m A1 B1 rho1 delta1 e a a' :
  cereg rho -> creg d -> cper (TSigma A B) rho delta x y ->
  rcof (fun m => d m sigma) (fun m => x m dvar) ->
  d m sigma = RNe (TSigma A1 B1) rho1 delta1 e -> cper A rho delta a a' ->
  cteq B (ccons a rho) delta B1 (ccons a' (cne_env d sigma)) delta1.
Proof.
  intros Gr Rd P R E Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (Ha0 : cper A (cenv_ren (fun n => n) rho) delta a a')
    by (refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha); cregs;
        first [apply ceenv_sym, ceenv_ren_id | apply seq_refl | apply comp_eq_refl]).
  refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (clause_rcof _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rd P R E _ _ _ Ha0)); cregs;
    first [apply seq_refl | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren_id]].
Qed.

(** * Readings that are neutral pairs *)

(** A reading that is a neutral pair. *)
Definition rsig (a : rd) : Prop :=
  match a with RNe (TSigma _ _) _ _ _ => True | _ => False end.

Lemma rsig_dec a : {rsig a} + {~ rsig a}.
Proof.
  destruct a as [| A rho delta e | | | | | |]; simpl; try (right; intros []).
  destruct A; simpl; [right; intros [] | right; intros [] | left; exact I | right; intros []
    | right; intros [] | right; intros []].
Qed.

Lemma rle_rsig a b : rle a b -> a <> RBot -> rsig b -> rsig a.
Proof.
  intros H Hn Hs; destruct a as [t | A rho delta e | | | | | |]; simpl in H.
  - subst b; contradiction.
  - destruct b as [| A' | | | | | |]; try contradiction. destruct H as (<- & _); exact Hs.
  - destruct b; simpl in H, Hs; contradiction.
  - destruct b; simpl in H, Hs; contradiction.
  - destruct b; simpl in H, Hs; contradiction.
  - destruct b; simpl in H, Hs; contradiction.
  - destruct b; simpl in H, Hs; contradiction.
  - contradiction.
Qed.

(** Below a reading that is not a neutral pair, the second projection
    does not read its first projection. *)
Lemma rle_snd_nsig a b x y : rle a b -> ~ rsig b -> rle (vsnd a x) (vsnd b y).
Proof.
  intros H Hs; destruct a as [t | A rho delta e | | a1 a2 | | | |]; simpl in H |- *; try exact I.
  - subst b; reflexivity.
  - destruct b as [| A' rho' delta' e' | | | | | |]; try contradiction.
    destruct H as (<- & _). destruct A; simpl; try reflexivity. exfalso; apply Hs; exact I.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; exact (proj2 H).
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
  - destruct b; try contradiction; reflexivity.
Qed.

(** * Shifted second projections, and readback of a pair *)

(** The closure of the second projection, shifted, is the shifted
    environment extended by the shifted first projection. *)
Lemma ceenv_shift_ccons sigma x rho :
  ceenv (ccons (comp_shift sigma x) (cenv_shift sigma rho)) (cenv_shift sigma (ccons x rho)).
Proof. intros [| k]; apply comp_eq_refl. Qed.

Lemma cper_shift_snd B sigma rho delta c c' :
  cereg rho -> creg c -> creg c' ->
  cper B (ccons (cfst (comp_shift sigma c)) (cenv_shift sigma rho)) delta
    (csnd (comp_shift sigma c)) (csnd (comp_shift sigma c')) ->
  cper B (cenv_shift sigma (ccons (cfst c) rho)) delta
    (comp_shift sigma (csnd c)) (comp_shift sigma (csnd c')).
Proof.
  intros Gr Rc Rc' P.
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P).
  - apply cereg_ccons; [apply creg_fst, creg_shift, Rc | apply cereg_shift, Gr].
  - apply cereg_shift, cereg_ccons; [apply creg_fst, Rc | exact Gr].
  - exact (ceenv_shift_ccons sigma (cfst c) rho).
  - apply seq_refl.
  - apply comp_eq_sym, comp_eq_shift_snd, Rc.
  - apply comp_eq_sym, comp_eq_shift_snd, Rc'.
  - apply creg_shift, creg_snd, Rc.
  - apply creg_shift, creg_snd, Rc'.
Qed.

Lemma crb_pair A B rho delta c t u : cereg rho -> creg c ->
  crb A rho delta (cfst c) t -> crb B (ccons (cfst c) rho) delta (csnd c) u ->
  crb (TSigma A B) rho delta c (pair t u).
Proof.
  intros Gr (Mc & _) (m1 & E1) (m2 & E2).
  pose proof (cenv_mono_reg _ Gr) as Mr.
  exists (S (Nat.max m1 m2)); simpl.
  assert (L1 : m1 <= S (Nat.max m1 m2)) by lia.
  assert (L2 : m2 <= S (Nat.max m1 m2)) by lia.
  rewrite (readback_le m1 (Nat.max m1 m2) A (cat rho m1) (cat rho (S (Nat.max m1 m2))) delta delta
    (cfst c m1) (fun s => vfst (c (S (Nat.max m1 m2)) s)) t (Nat.le_max_l _ _)
    (fun k => Mr k _ _ L1) (seq_refl _) (fun s => rle_fst _ _ (Mc _ _ L1 s)) E1).
  rewrite (readback_le m2 (Nat.max m1 m2) B (cat (ccons (cfst c) rho) m2)
    (econs (fun s => vfst (c (S (Nat.max m1 m2)) s)) (cat rho (S (Nat.max m1 m2)))) delta delta
    (csnd c m2)
    (fun s => vsnd (c (S (Nat.max m1 m2)) s) (vshift s (fun s0 => vfst (c (S (Nat.max m1 m2)) s0))))
    u (Nat.le_max_r _ _)); [reflexivity | | apply seq_refl | | exact E2].
  - intros [| k]; [intros s; apply rle_fst, Mc, L2 | apply Mr, L2].
  - intros s; apply rle_snd; [apply Mc, L2 |].
    apply vle_shift; intros s'; apply rle_fst, Mc, L2.
Qed.
