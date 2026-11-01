(** Readback, eventual definedness and type readback in C4's
    completeness model at decodings and neutral codes (C4's Norm, part
    (n3d7b3d1), docs/plans/c4-norm.md): at [TEl t], where [t] reads a
    code at the identity stage, readback and type readback are those at
    the code's decoding, under the environment of the codes [t] reads;
    where [t] reads a neutral code, an element reads back as the normal
    form it reads, and the type as [TEl] of the neutral, without its
    lifts.

    Source: Written here, for C4, whose decodings C3 does not have;
    readback at a code's decoding is NbeReflectBool.v's [crb_el], whose
    reading of the code [eval_code_above] states for type readback; the
    readback at a neutral code follows C3's readback at [bool], a
    normal form read at the identity stage (NbeGlueBool.v,
    CartesianCircle). The cases follow the constructors [teq_el_l],
    [teq_el_r] and [teq_ne] of NbePer.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflectBool, CartesianUniverses.NbeS1Agree,
    CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel NbeS1Agree.
From Loquat.CartesianUniverses Require Export NbeReflectBool.

(** * Readback at a code's decoding *)

Lemma readback_el n t rho delta v : readback (S n) (TEl t) rho delta v =
  match eval n t rho delta dvar with
  | RCode A rho' delta' => readback n A rho' delta' v
  | RNf _ => rnfo (v dvar)
  | RBot => None
  | _ => Some abort
  end.
Proof. reflexivity. Qed.

Lemma readback_ty_el n t rho delta : readback_ty (S n) (TEl t) rho delta =
  match eval n t rho delta dvar with
  | RCode A rho' delta' => readback_ty n A rho' delta'
  | RNf e => Some (TEl (unlift e))
  | RBot => None
  | _ => Some (TEl abort)
  end.
Proof. reflexivity. Qed.

(** From the fuel [m] on, past the fuel at which [t] reads the code,
    the evaluation of [t] at the identity stage reads a code with the
    same decoding, under an environment above the codes' environment at
    the fuel [m], at a stage pointwise equal to the code's. *)
Lemma eval_code_above t rho delta A1 delta1 m : cereg rho ->
  ccode (ceval t rho delta) dvar A1 delta1 ->
  exists M rho2 delta2, m <= M /\
    eval M t (cat rho (S M)) delta dvar = RCode A1 rho2 delta2 /\ seq delta1 delta2 /\
    env_le (cat (ccode_env (ceval t rho delta) dvar) m) rho2.
Proof.
  intros Gr (m1 & rho1 & E1).
  pose proof (cmono_eval t rho delta (cereg_mono _ Gr)) as Mc.
  pose proof (Mc _ _ (Nat.le_max_r m m1) dvar) as L1; rewrite E1 in L1.
  destruct (rle_code_inv _ _ _ _ L1) as (rhoM & deltaM & EM & HdM).
  pose proof (eval_le (Nat.max m m1) (Nat.max m m1) t (cat rho (Nat.max m m1)) (cat rho (S (Nat.max m m1))) delta dvar (le_n _)
                (fun k => cereg_mono _ Gr k _ _ (le_S _ _ (le_n _)))) as L2.
  change (eval (Nat.max m m1) t (cat rho (Nat.max m m1)) delta dvar)
    with (ceval t rho delta (Nat.max m m1) dvar) in L2.
  pose proof (rle_trans _ _ _ (Mc _ _ (Nat.le_max_l m m1) dvar) L2) as L3.
  rewrite EM in L2; destruct (rle_code_inv _ _ _ _ L2) as (rhor & deltar & Er & Hdr).
  exists (Nat.max m m1), rhor, deltar; split; [apply Nat.le_max_l | split; [exact Er | split]].
  - intros i; rewrite <- Hdr, <- HdM; reflexivity.
  - intros k s; unfold cat, ccode_env; rewrite Er in L3; exact (rd_cenv_rle _ _ k s L3).
Qed.

Lemma crbty_el_of t rho delta A1 delta1 X : cereg rho ->
  ccode (ceval t rho delta) dvar A1 delta1 ->
  crbty A1 (ccode_env (ceval t rho delta) dvar) delta1 X -> crbty (TEl t) rho delta X.
Proof.
  intros Gr Hc (m & Hm).
  destruct (eval_code_above t rho delta A1 delta1 m Gr Hc) as (M & rho2 & delta2 & L & E & Hd & Hr).
  exists (S M); rewrite readback_ty_el, E.
  exact (readback_ty_le m M _ _ _ _ _ _ L Hr Hd Hm).
Qed.

(** * Readback at a neutral code *)

(** Past the fuel at which [t] reads the neutral code [e], the
    evaluation of [t] reads it. *)
Lemma eval_ne_above t rho delta e : cereg rho -> ccne (ceval t rho delta) dvar e ->
  exists m1, forall M, m1 <= M -> eval M t (cat rho (S M)) delta dvar = RNf e.
Proof.
  intros Gr (m1 & E1); exists m1; intros M L.
  pose proof (cmono_eval t rho delta (cereg_mono _ Gr) _ _ L dvar) as L1.
  pose proof (eval_le M M t (cat rho M) (cat rho (S M)) delta dvar (le_n _)
                (fun k => cereg_mono _ Gr k _ _ (le_S _ _ (le_n _)))) as L2.
  pose proof (rle_trans _ _ _ L1 L2) as L3.
  change (ceval t rho delta m1 dvar) with (eval m1 t (cat rho m1) delta dvar) in L3.
  unfold ceval in E1; rewrite E1 in L3; simpl in L3; congruence.
Qed.

Lemma crb_ne_of t rho delta e c x : cereg rho ->
  ccne (ceval t rho delta) dvar e -> cnf c dvar x -> crb (TEl t) rho delta c x.
Proof.
  intros Gr He (m2 & Hx).
  destruct (eval_ne_above t rho delta e Gr He) as (m1 & E).
  exists (S (Nat.max m1 m2)); rewrite readback_el, (E _ (Nat.le_max_l _ _)).
  apply Hx; lia.
Qed.

Lemma crbty_ne_of t rho delta e : cereg rho ->
  ccne (ceval t rho delta) dvar e -> crbty (TEl t) rho delta (TEl (unlift e)).
Proof.
  intros Gr He; destruct (eval_ne_above t rho delta e Gr He) as (m1 & E).
  exists (S m1); rewrite readback_ty_el, (E _ (le_n _)); reflexivity.
Qed.

(** * Readback, definedness and type readback at a decoding *)

(** At [teq_el_l] and [teq_el_r]: the laws at the decoding of the code
    that [t] reads at the identity stage, on its side. *)
Lemma crb_el_l t rho delta A' rho' delta' R : cereg rho ->
  (forall c c', R c c' -> creg c /\ creg c') ->
  (exists A1 delta1, ccode (ceval t rho delta) dvar A1 delta1) ->
  (forall A1 delta1, ccode (ceval t rho delta) dvar A1 delta1 ->
     crb_at A1 (ccode_env (ceval t rho delta) dvar) delta1 A' rho' delta' R) ->
  crb_at (TEl t) rho delta A' rho' delta' R.
Proof.
  intros Gr HR (A1 & delta1 & Hc) B c c' P.
  destruct (B _ _ Hc _ _ P) as (u & Hu & Hu').
  exists u; split; [exact (crb_el _ _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 (proj1 (HR _ _ P))) Hc Hu) | exact Hu'].
Qed.

Lemma crb_el_r A rho delta t' rho' delta' R : cereg rho' ->
  (forall c c', R c c' -> creg c /\ creg c') ->
  (exists A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1) ->
  (forall A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1 ->
     crb_at A rho delta A1 (ccode_env (ceval t' rho' delta') dvar) delta1 R) ->
  crb_at A rho delta (TEl t') rho' delta' R.
Proof.
  intros Gr HR (A1 & delta1 & Hc) B c c' P.
  destruct (B _ _ Hc _ _ P) as (u & Hu & Hu').
  exists u; split; [exact Hu | exact (crb_el _ _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 (proj2 (HR _ _ P))) Hc Hu')].
Qed.

Lemma crbty_el_l t rho delta A' rho' delta' : cereg rho ->
  (exists A1 delta1, ccode (ceval t rho delta) dvar A1 delta1) ->
  (forall A1 delta1, ccode (ceval t rho delta) dvar A1 delta1 ->
     crbty_at A1 (ccode_env (ceval t rho delta) dvar) delta1 A' rho' delta') ->
  crbty_at (TEl t) rho delta A' rho' delta'.
Proof.
  intros Gr (A1 & delta1 & Hc) B; destruct (B _ _ Hc) as (X & H & H').
  exists X; split; [exact (crbty_el_of _ _ _ _ _ _ Gr Hc H) | exact H'].
Qed.

Lemma crbty_el_r A rho delta t' rho' delta' : cereg rho' ->
  (exists A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1) ->
  (forall A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1 ->
     crbty_at A rho delta A1 (ccode_env (ceval t' rho' delta') dvar) delta1) ->
  crbty_at A rho delta (TEl t') rho' delta'.
Proof.
  intros Gr (A1 & delta1 & Hc) B; destruct (B _ _ Hc) as (X & H & H').
  exists X; split; [exact H | exact (crbty_el_of _ _ _ _ _ _ Gr Hc H')].
Qed.

(** * Readback, definedness and type readback at neutral codes *)

(** At [teq_ne]: both codes read neutrals at the identity stage, with
    one unlifted form, and related computations read one normal form
    there. *)
Lemma crb_ne t rho delta t' rho' delta' e e' (Rs : stage -> crel) R : cereg rho -> cereg rho' ->
  ccne (ceval t rho delta) dvar e -> ccne (ceval t' rho' delta') dvar e' ->
  releq R (fun c c' => creg c /\ creg c' /\ forall sigma,
    ((exists e, ccne (ceval t rho delta) sigma e) -> exists x, cnf c sigma x /\ cnf c' sigma x) /\
    ((exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1) ->
       Rs sigma (comp_shift sigma c) (comp_shift sigma c'))) ->
  crb_at (TEl t) rho delta (TEl t') rho' delta' R.
Proof.
  intros Gr Gr' He He' HR c c' P; apply HR in P as (_ & _ & P).
  destruct (proj1 (P dvar) (ex_intro _ e He)) as (x & Hx & Hx').
  exists x; split; [exact (crb_ne_of _ _ _ _ _ _ Gr He Hx) | exact (crb_ne_of _ _ _ _ _ _ Gr' He' Hx')].
Qed.

Lemma cdef_ne t rho delta (Rs : stage -> crel) R :
  releq R (fun c c' => creg c /\ creg c' /\ forall sigma,
    ((exists e, ccne (ceval t rho delta) sigma e) -> exists x, cnf c sigma x /\ cnf c' sigma x) /\
    ((exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1) ->
       Rs sigma (comp_shift sigma c) (comp_shift sigma c'))) ->
  (forall sigma, (exists e, ccne (ceval t rho delta) sigma e) \/
                 (exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1)) ->
  (forall sigma, (exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1) -> cdef_at (Rs sigma)) ->
  cdef_at R.
Proof.
  intros HR Ht DS c c' P sigma; apply HR in P as (Rc & _ & P).
  destruct (Ht sigma) as [Hn | Hc].
  - destruct (proj1 (P sigma) Hn) as (x & (m & Hx) & _).
    exists m; intros E; specialize (Hx m (le_n m)); rewrite E in Hx; discriminate.
  - destruct (DS _ Hc _ _ (proj2 (P sigma) Hc) dvar) as (m & Hm); exists m; intros E0; apply Hm.
    pose proof (creg_rle c m _ _ Rc (dcomp_id_l sigma)) as L; rewrite E0 in L.
    exact (rle_bot_inv _ L).
Qed.

Lemma crbty_ne t rho delta t' rho' delta' e e' : cereg rho -> cereg rho' ->
  ccne (ceval t rho delta) dvar e -> ccne (ceval t' rho' delta') dvar e' -> unlift e = unlift e' ->
  crbty_at (TEl t) rho delta (TEl t') rho' delta'.
Proof.
  intros Gr Gr' He He' Eu; exists (TEl (unlift e)); split;
    [| rewrite Eu]; eapply crbty_ne_of; eassumption.
Qed.

(** * Examples *)

(** [TEl t], where [t] evaluates to a neutral code, reads back with two
    units of fuel the normal form its element reads. *)
Example readback_el_ne e x delta :
  readback 2 (TEl (var 0)) (fun _ _ => RNf e) delta (fun _ => RNf x) = Some x.
Proof. reflexivity. Qed.
