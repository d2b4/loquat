(** Gluing in C5's completeness model at sums ([cglue_sum]). A
    computation that agrees at each stage with one related to the shift
    of a fixed related computation has the fixed one's heads
    (NbeSumHead.v); where both are injections into a part, their
    payloads are related by gluing at the part, at each later stage
    from the injections the stage's agreeing computation reads; and the
    neutral clause holds by NbeSumRel.v. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSigmaGlue.v
    (CartesianUniverses), its gluing at [Σ], whose header gives the
    sources. Departure: C4 has no sums. At [Σ] the projections are glued
    at the domain and family; at a sum, the payload is glued at the part
    the head names.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbePerCof NbeShiftSumId.
From Loquat.CartesianTarget Require Export NbeSumHead.

(** * Payloads *)

(** Computations related at a sum, one of which is an injection into a
    part, are both injections into it with related payloads. *)
Lemma sum_at_part b RA RB c c' : sum_at RA RB c c' -> cmono c -> cmono c' -> cpart b c' ->
  cpart b c /\ spart b RA RB (cout c) (cout c').
Proof.
  intros (_ & _ & [(L & L' & Ha) | [(L & L' & Ha) | (e & N & N')]]) Mc Mc' X; destruct b; simpl in X |- *.
  all: first [split; assumption | destruct (cinl_cinr _ Mc' L' X) | destruct (cinl_cinr _ Mc' X L')
             | destruct (cinl_cneut _ Mc' _ X (cneut_sum_cneut _ _ N'))
             | destruct (cinr_cneut _ Mc' _ X (cneut_sum_cneut _ _ N'))].
Qed.

(** The payloads of cofinal readings are cofinal. *)
Lemma rcof_out f g : rcof f g ->
  rcof (fun m => vout (fun _ => f m) dvar) (fun m => vout (fun _ => g m) dvar).
Proof.
  assert (O : forall a b, rle a b -> rle (vout (fun _ => a) dvar) (vout (fun _ => b) dvar))
    by (intros a b L; unfold vout; destruct a, b; simpl in *;
          first [exact I | assumption | contradiction | reflexivity | discriminate | apply rle_refl]).
  intros (F & G); split; intros m; [destruct (F m) as (m' & L) | destruct (G m) as (m' & L)];
    exists m'; apply O, L.
Qed.

Section Glue.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

Section Out.

Variables (A B : ty) (rho : cenv) (delta : stage) (A' B' : ty) (rho' : cenv) (delta' : stage)
  (RA RB : (nat -> nat) -> stage -> crel) (c d : comp).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DA : forall xi sigma,
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma).
Hypothesis DB : forall xi sigma,
  teq_ l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RB xi sigma).
Hypothesis GX : forall b xi sigma,
  cglue_at l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (spart b RA RB xi sigma).
Hypothesis Rc : creg c.
Hypothesis Rd : creg d.
Hypothesis Sd : forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
  (cren xi (comp_shift sigma d)) (cren xi (comp_shift sigma d)).
Hypothesis H : forall sigma, exists x R',
  teq_ l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta)
    (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
  R' x (comp_shift sigma d) /\ cagree l U (TSum A B) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x.

(** Where [d] is an injection into a part, the payloads of [c] and [d]
    are related at the part. *)
Lemma glue_sum_out b xi sigma : cpart b (cren xi (comp_shift sigma d)) ->
  spart b RA RB xi sigma (cout (cren xi (comp_shift sigma c))) (cout (cren xi (comp_shift sigma d))).
Proof.
  intros Pd.
  assert (Mds : cmono (cren xi (comp_shift sigma d))) by apply creg_ren, creg_shift, Rd.
  apply (GX b xi sigma); [apply creg_out, creg_ren, creg_shift, Rc
                         | destruct b; exact (proj2 (sum_at_part _ _ _ _ _ (Sd xi sigma) Mds Mds Pd)) |].
  intros tau.
  destruct (H (dcomp tau sigma)) as (x & R2 & D2 & Px & Ax).
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  destruct (teq_sum_part l U b _ _ _ _ _ _ _ _ _ D2) as (RX2 & DX2).
  pose proof (glue_sum_DX l U _ _ _ _ _ _ _ _ RA RB DA DB) as DX.
  assert (EX : releq (RX2 xi dvar) (spart b RA RB xi (dcomp tau sigma)))
    by exact (sum_part_releq l U U_creg U_ext b _ _ _ _ _ _ _ _ RA RB (dcomp tau sigma) RX2 xi Gr Gr' DX DX2).
  pose proof (glue_sum_x l U U_creg U_ext _ _ _ _ _ _ _ _ RA RB d Gr Gr' DA DB Rd
                (dcomp tau sigma) x R2 xi D2 Px) as Sx.
  assert (Ed : comp_eq (comp_shift tau (cren xi (comp_shift sigma d)))
                 (cren xi (comp_shift (dcomp tau sigma) d)))
    by exact (comp_eq_sym _ _ (comp_eq_ren_shift_comp xi tau sigma d Rd)).
  assert (Pdt : cpart b (cren xi (comp_shift (dcomp tau sigma) d))).
  { destruct (proj1 (Sd xi sigma) tau) as (Hl & Hr & _); destruct b;
      [exact (cinl_ext _ _ Ed (Hl Pd)) | exact (cinr_ext _ _ Ed (Hr Pd))]. }
  assert (Mxs : cmono (cren xi (comp_shift dvar x))) by apply creg_ren, creg_shift, Rx.
  assert (Mdt : cmono (cren xi (comp_shift (dcomp tau sigma) d))) by apply creg_ren, creg_shift, Rd.
  assert (Pxd : spart b RA RB xi (dcomp tau sigma) (cout (cren xi (comp_shift dvar x)))
                 (cout (cren xi (comp_shift (dcomp tau sigma) d))))
    by (destruct b; exact (proj2 (sum_at_part _ _ _ _ _ Sx Mxs Mdt Pdt))).
  assert (G0 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho))))
    by apply cereg_ren, cereg_shift, cereg_shift, Gr.
  assert (G0' : cereg (cenv_shift tau (cenv_ren xi (cenv_shift sigma rho))))
    by apply cereg_shift, cereg_ren, cereg_shift, Gr.
  assert (E0 : ceenv (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho)))
                 (cenv_shift tau (cenv_ren xi (cenv_shift sigma rho))))
    by exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_dvar _ (cereg_shift _ _ Gr)))
                (ceenv_ren_shift xi tau sigma rho Gr)).
  assert (S0 : seq (dcomp dvar (dcomp (dcomp tau sigma) delta)) (dcomp tau (dcomp sigma delta)))
    by exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_assoc tau sigma delta)).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DX2 xi dvar) G0 G0) as (Mv & X).
  exists (cout (cren xi (comp_shift dvar x))), (RX2 xi dvar).
  split; [apply Mv; first [exact G0' | exact E0 | exact S0] |].
  split.
  - refine (X _ _ _ _ (proj2 (EX _ _) Pxd) _ _ _ _).
    + apply comp_eq_refl.
    + exact (comp_eq_out _ _ (comp_eq_ren_shift_comp xi tau sigma d Rd)).
    + apply creg_out, creg_ren, creg_shift, Rx.
    + apply creg_shift, creg_out, creg_ren, creg_shift, Rd.
  - destruct Ax as [Ax | (e & N & _)].
    + left.
      refine (rcof_out _ _ (rcof_ren xi _ _ (rcof_trans _ _ _ Ax (rcof_req _ _ _)))).
      intros m; first [apply req_refl | apply rrel_req, (proj2 Rx), seq_sym, dcomp_id_l].
    + exfalso.
      destruct (glue_sum_heads l U U_creg U_ext _ _ _ _ _ _ _ _ RA RB c d Gr Gr' DA DB Rc Rd H xi (dcomp tau sigma))
        as (P & _ & _).
      exact (cpart_cneut b _ _ ltac:(apply creg_ren, creg_shift, Rc) (proj2 (P b) Pdt)
               (cneut_ren xi _ _ (cneut_sum_cneut _ _ (cneu_sum_cneut l U _ _ _ _ _ _ _ Rc N)))).
Qed.

End Out.

(** * Gluing at sums *)

Lemma cglue_sum A B rho delta A' B' rho' delta' (RA RB : (nat -> nat) -> stage -> crel) R :
  cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma,
     teq_ l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       B' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RB xi sigma)) ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall xi sigma, sum_at (RA xi sigma) (RB xi sigma)
       (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\
    forall d xi sigma tau m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TSum A1 B1) rho1 delta1 e -> forall e', nterm e' ->
      RA xi (dcomp tau sigma) (creflect A (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect A1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e') /\
      RB xi (dcomp tau sigma) (creflect B (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)) (dcomp (dcomp tau sigma) delta) e')
        (creflect B1 (cenv_ren xi (cenv_shift tau (cne_env d sigma))) (dcomp tau delta1) e')) ->
  (forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma, crefl_at l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RB xi sigma)) ->
  (forall xi sigma, cglue_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma, cglue_at l U B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RB xi sigma)) ->
  cglue_at l U (TSum A B) rho delta R.
Proof.
  intros Gr Gr' DA DB HR FA FB GA GB c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Sd & Cd).
  pose proof (glue_sum_DX l U _ _ _ _ _ _ _ _ RA RB DA DB) as DX.
  assert (FX : forall b xi sigma,
    crefl_at l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (spart b RA RB xi sigma))
    by (intros [|] xi sigma; [apply FA | apply FB]).
  assert (GX : forall b xi sigma,
    cglue_at l U (spart b A B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (spart b RA RB xi sigma))
    by (intros [|] xi sigma; [apply GA | apply GB]).
  apply HR; split; [exact Rc | split; [exact Rd | split]].
  - (* The clause [sum_at] at each renaming and stage. *)
    intros xi sigma.
    split; [exact (glue_sum_cstab l U U_creg U_ext _ _ _ _ _ _ _ _ RA RB c d Gr Gr' DA DB Rc Rd Sd H xi sigma) |].
    split; [exact (proj1 (Sd xi sigma)) |].
    destruct (glue_sum_heads l U U_creg U_ext _ _ _ _ _ _ _ _ RA RB c d Gr Gr' DA DB Rc Rd H xi sigma)
      as (P & _ & _).
    pose proof (glue_sum_out _ _ _ _ _ _ _ _ RA RB c d Gr Gr' DA DB GX Rc Rd Sd H) as O.
    destruct (Sd xi sigma) as (_ & _ & [(L & _ & _) | [(L & _ & _) | (e & Ne & _)]]).
    + left; split; [exact (proj2 (P true) L) | split; [exact L | exact (O true xi sigma L)]].
    + right; left; split; [exact (proj2 (P false) L) | split; [exact L | exact (O false xi sigma L)]].
    + right; right; exists e; split; [| exact Ne].
      exact (glue_sum_neut l U U_creg U_ext _ _ _ _ _ _ _ _ RA RB c d Gr Gr' DA DB Rc Rd H xi sigma e Ne).
  - (* The neutral clause. *)
    intros dd xi sigma tau m A1 B1 rho1 delta1 e Hdd E e' He.
    destruct Hdd as [-> | ->];
      [| exact (Cd d xi sigma tau m A1 B1 rho1 delta1 e (or_introl eq_refl) E e' He)].
    destruct (H sigma) as (x & R2 & D2 & Px & [Ax | (e0 & N & _)]).
    + destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
      pose proof (cereg_mono _ (cereg_shift sigma _ Gr)) as Ms.
      destruct (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms)) as (Sy2 & Tr2).
      pose proof (Tr2 _ _ _ Px (Sy2 _ _ Px)) as Pxx.
      split;
        [exact (sum_clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX true _ _ _ _ _ _ _ _ _ _ _ _ _
                  Rc Rx D2 Pxx Ax E He)
        | exact (sum_clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX false _ _ _ _ _ _ _ _ _ _ _ _ _
                  Rc Rx D2 Pxx Ax E He)].
    + split;
        [exact (sum_clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX FX
                  true _ _ _ _ _ _ _ _ _ _ _ _ Rc N E He)
        | exact (sum_clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DX FX
                  false _ _ _ _ _ _ _ _ _ _ _ _ Rc N E He)].
Qed.

End Glue.

(** * Examples *)

(** The payload of an injection is what it injects. *)
Example vout_inl a : vout (fun _ => RInl a) dvar = a.
Proof. reflexivity. Qed.
