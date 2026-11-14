(** The equations of Kan composition at [nat] in C5's completeness
    model (Typing.v's [E_com_zero] and [E_com_succ]; NbeSemJudg.v
    states the judgments): a composition at [nat] whose tube and base
    equal [zero] equals [zero], and one whose tube and base equal
    successors equals the successor of the composition of their
    predecessors. Stage by stage, a composition reads its base, its
    tube at the target, or [rcom_nat] of their normal forms
    (NbeComNat.v), and [rcom_nat] at successors is the successor of
    [rcom_nat] at the predecessors. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemComBool.v for the
    equations at [true] and [false], with their premises, and
    NbeKanNat.v's [nat_rel_com] for the readings of a composition at
    [nat]. C4 has no [nat].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import NbeKanNat NbeComNatWf NbeSemNat NbeStageCases.
Import ListNotations.

(** * Readings at [nat] *)

(** One side's premises of a composition at [nat], each related to
    itself, as NbeSemComPrem.v's [com_self] at [bool]. *)
Lemma com_self_nat phi Gamma r a t b delta tau tau' rho rho' :
  csat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TNat ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TNat) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TNat) ->
  nat_rel (ceval (tm_subst tau b) rho delta) (ceval (tm_subst tau b) rho delta) /\
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube (tm_subst (dlift tau) t) rho delta sigma x)
       (ctube (tm_subst (dlift tau) t) rho delta sigma x)) /\
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube (tm_subst (dlift tau) t) rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval (tm_subst tau b) rho delta))).
Proof.
  intros Hs G G' E Ht Hb Htb.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hb)) Hs) G G' E) as El.
  split; [apply (cper_nat_iff _ delta _ _ G), (proj2 Hb _ _ _ _ _ Hs G G El) | split].
  - intros sigma x Ha.
    apply (cper_nat_iff _ (dscons x (dcomp sigma delta)) _ _ (cereg_shift sigma _ G)).
    exact (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G El (proj1 (proj1 Hb)) _ Ht sigma x Ha).
  - intros sigma Ha.
    apply (cper_nat_iff _ (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) _ _
      (cereg_shift sigma _ G)).
    exact (com_adj_rel _ _ _ _ _ _ _ _ _ _ _ Hs G G El (proj1 (proj1 Hb)) _ Htb sigma Ha).
Qed.

(** [zero] reads [zero] at every stage. *)
Lemma cnf_zero rho delta sigma : cnf (ceval tzero rho delta) sigma tzero.
Proof. exists 1; intros [| m] Hm; [lia | reflexivity]. Qed.

(** What is related at [nat] to a successor reads the successors of
    what the predecessor reads. *)
Lemma cper_succ_rel E D c u E1 D1 : cereg E -> cereg E1 ->
  cper TNat E D c (ceval (tsucc u) E1 D1) -> nat_rel c (csucc (ceval u E1 D1)).
Proof.
  intros G G1 P; apply (cper_nat_iff _ D _ _ G).
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_succ _ (creg_eval _ _ _ G1)) (ccof_eval_succ _ _ _ G1) P).
Qed.

Lemma nat_rel_succ_read c d sigma x : nat_rel c (csucc d) -> (forall m, rnfs (d m sigma)) ->
  cnf d sigma x -> cnf c sigma (tsucc x).
Proof. intros N B H; apply (nat_rel_cnf _ _ _ _ N), cnf_succ; assumption. Qed.

(** * The rules *)

(** At [zero], given tube and base. *)
Theorem csem_com_zero phi Gamma r r' a t b :
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TNat ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TNat) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TNat) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tzero TNat ->
  csem_tm_eq phi Gamma b tzero TNat ->
  csem_tm_eq phi Gamma (com TNat r r' a t b) tzero TNat.
Proof.
  intros Ht Hb Htb Htx Hbx; split; [exact (proj1 Hbx) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hb)) Hs) G G' E) as El.
  destruct (com_self_nat _ _ _ _ _ _ _ _ _ _ _ Hs G G El Ht Hb Htb) as (Sb & St & Stb).
  assert (Z : forall E0 D0 c sigma, cereg E0 -> cper TNat E0 D0 c (ceval tzero E0 D0) ->
                cnf c sigma tzero).
  { intros E0 D0 c sigma G0 P; apply (cper_nat_iff _ _ _ _ G0) in P.
    apply (nat_rel_cnf _ _ _ _ P), cnf_zero. }
  assert (Bx : forall sigma, cnf (ceval (tm_subst tau b) rho delta) sigma tzero)
    by (intros sigma; exact (Z _ _ _ _ G (proj2 Hbx _ _ _ _ _ Hs G G El))).
  assert (Tx : forall sigma y, Semantics.sat (dcomp sigma delta) a ->
                 cnf (ctube (tm_subst (dlift tau) t) rho delta sigma y) dvar tzero).
  { intros sigma y Ha.
    pose proof (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G El (proj1 (proj1 Hb)) _ Htx sigma y Ha) as P.
    exact (Z _ _ _ _ (cereg_shift sigma _ G) P). }
  set (c := ceval (com TNat r r' a (tm_subst (dlift tau) t) (tm_subst tau b)) rho delta).
  assert (Hc : forall sigma, cnf c sigma tzero).
  { intros sigma.
    destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
    - apply (com_nat_read_refl _ _ _ _ _ _ _ G _ _ Er), Bx.
    - apply (com_nat_read_tube _ _ _ _ _ _ _ G _ _ Er Ea), Tx, Ea.
    - destruct (com_nat_stuck _ _ _ _ _ _ _ G Sb St sigma Er Ea) as (f & xb & X & Hxb & Hf & EX & HX).
      rewrite <- (cnf_unique _ _ _ _ (Bx sigma) Hxb) in EX.
      enough (N : nsame tzero X) by (cbn [nsame] in N; subst X; exact HX).
      refine (rcom_nat_keep _ _ _ tzero f tzero X eq_refl _ EX).
      intros C y HC Ok Ey; destruct (Hf C HC Ok) as (y' & Ey' & Cy).
      rewrite Ey in Ey'; injection Ey' as <-.
      rewrite (cnf_unique _ _ _ _ Cy (Tx _ _ (face_stage_sat _ _ _ _ HC Ok))); reflexivity. }
  apply (cper_nat_iff _ _ _ _ G).
  pose proof (proj1 (cper_nat_iff _ _ _ _ G) (proj2 Hbx _ _ _ _ _ Hs G G' E)) as Nz.
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  split; [exact (com_nat_numeric _ _ _ _ _ _ _ G Sb St Stb) |].
  split; [exact (proj1 (proj2 (proj2 (proj2 Nz)))) |].
  intros sigma; exists tzero; split; [apply Hc | apply cnf_zero].
Qed.

(** At successors, given tubes and bases. *)
Theorem csem_com_succ phi Gamma r r' a t b t' b' :
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TNat ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TNat) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TNat) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t' TNat ->
  csem_has_ty phi Gamma b' (ty_dsubst1 r TNat) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t') b' (ty_dsubst1 r TNat) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tsucc t') TNat ->
  csem_tm_eq phi Gamma b (tsucc b') TNat ->
  csem_tm_eq phi Gamma (com TNat r r' a t b) (tsucc (com TNat r r' a t' b')) TNat.
Proof.
  intros Ht Hb Htb Ht' Hb' Htb' Htx Hbx; split; [exact (proj1 Hbx) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  pose proof (csem_ctx_csctx _ _ _ (proj1 (proj1 Hb)) Hs) as HG.
  pose proof (csub_per_refl_l _ _ _ _ _ _ HG G G' E) as El.
  pose proof (csub_per_refl_r _ _ _ _ _ _ HG G G' E) as Er.
  destruct (com_self_nat _ _ _ _ _ _ _ _ _ _ _ Hs G G El Ht Hb Htb) as (Sb & St & Stb).
  destruct (com_self_nat _ _ _ _ _ _ _ _ _ _ _ Hs G G El Ht' Hb' Htb') as (Sb1 & St1 & Stb1).
  destruct (com_self_nat _ _ _ _ _ _ _ _ _ _ _ Hs G' G' Er Ht' Hb' Htb') as (Sb2 & St2 & Stb2).
  set (c := ceval (com TNat r r' a (tm_subst (dlift tau) t) (tm_subst tau b)) rho delta).
  set (e := ceval (com TNat r r' a (tm_subst (dlift tau) t') (tm_subst tau b')) rho delta).
  set (d := ceval (com TNat r r' a (tm_subst (dlift tau') t') (tm_subst tau' b')) rho' delta).
  assert (Ned : nat_rel e d).
  { apply nat_rel_com; try assumption.
    - apply (cper_nat_iff _ delta _ _ G), (proj2 Hb' _ _ _ _ _ Hs G G' E).
    - intros sigma x Ha.
      apply (cper_nat_iff _ (dscons x (dcomp sigma delta)) _ _ (cereg_shift sigma _ G)).
      exact (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G' E (proj1 (proj1 Hb)) _ Ht' sigma x Ha). }
  assert (Bs : nat_rel (ceval (tm_subst tau b) rho delta) (csucc (ceval (tm_subst tau b') rho delta)))
    by exact (cper_succ_rel _ _ _ _ _ _ G G (proj2 Hbx _ _ _ _ _ Hs G G El)).
  assert (Ts : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    nat_rel (ctube (tm_subst (dlift tau) t) rho delta sigma x)
      (csucc (ctube (tm_subst (dlift tau) t') rho delta sigma x))).
  { intros sigma x Ha; unfold ctube at 2.
    exact (cper_succ_rel _ _ _ _ _ _ (cereg_shift sigma _ G) (cereg_shift sigma _ G)
      (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G El (proj1 (proj1 Hb)) _ Htx sigma x Ha)). }
  assert (Bn : forall sigma m, rnfs (ceval (tm_subst tau b') rho delta m sigma))
    by (intros sigma m; exact (proj1 (proj1 (proj2 (proj2 Sb1))) m sigma)).
  assert (Tn : forall sigma x m, Semantics.sat (dcomp sigma delta) a ->
                 rnfs (ctube (tm_subst (dlift tau) t') rho delta sigma x m dvar))
    by (intros sigma x m Ha; exact (proj1 (proj1 (proj2 (proj2 (St1 sigma x Ha)))) m dvar)).
  assert (Hce : forall sigma x, cnf e sigma x -> cnf c sigma (tsucc x)).
  { intros sigma x Hx.
    destruct (stage_cases r r' a (dcomp sigma delta)) as [Er' | [(Er' & Ea) | (Er' & Ea)]].
    - apply (com_nat_read_refl _ _ _ _ _ _ _ G _ _ Er').
      apply (nat_rel_succ_read _ _ _ _ Bs (Bn sigma)).
      exact (proj1 (com_nat_read_refl _ _ _ _ _ _ _ G _ _ Er') Hx).
    - apply (com_nat_read_tube _ _ _ _ _ _ _ G _ _ Er' Ea).
      apply (nat_rel_succ_read _ _ _ _ (Ts _ _ Ea) (fun m => Tn _ _ m Ea)).
      exact (proj1 (com_nat_read_tube _ _ _ _ _ _ _ G _ _ Er' Ea) Hx).
    - destruct (com_nat_stuck _ _ _ _ _ _ _ G Sb St sigma Er' Ea) as (f & xb & X & Hxb & Hf & EX & HX).
      destruct (com_nat_stuck _ _ _ _ _ _ _ G Sb1 St1 sigma Er' Ea)
        as (f' & xb' & X' & Hxb' & Hf' & EX' & HX').
      rewrite (cnf_unique _ _ _ _ Hx HX').
      enough (EXX : X = tsucc X') by (rewrite <- EXX; exact HX).
      rewrite (cnf_unique _ _ _ _ Hxb (nat_rel_succ_read _ _ _ _ Bs (Bn sigma) Hxb')) in EX.
      assert (Hy : forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
                     exists y', f C = Some (tsucc y') /\ f' C = Some y').
      { intros C HC Ok; destruct (Hf C HC Ok) as (y & Ey & Cy), (Hf' C HC Ok) as (y' & Ey' & Cy').
        pose proof (face_stage_sat _ _ _ _ HC Ok) as Ha.
        exists y'; split; [| exact Ey'].
        rewrite Ey, (cnf_unique _ _ _ _ Cy (nat_rel_succ_read _ _ _ _ (Ts _ _ Ha) (fun m => Tn _ _ m Ha) Cy'));
          reflexivity. }
      cbn [rcom_nat] in EX.
      rewrite (sys_forall_intro _ f is_succb) in EX
        by (intros C HC Ok; destruct (Hy C HC Ok) as (y' & Ey & _); exists (tsucc y'); split; [exact Ey | reflexivity]).
      rewrite (rcom_nat_ext_ok _ _ _ _ _ f') in EX
        by (intros C HC Ok; destruct (Hy C HC Ok) as (y' & Ey & Ey'); rewrite Ey, Ey'; reflexivity).
      rewrite EX' in EX; injection EX as <-; reflexivity. }
  apply (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_eval_succ _ _ _ G'))).
  apply (cper_nat_iff _ _ _ _ G).
  split; [apply creg_eval, G | split; [apply creg_succ, creg_eval, G' |]].
  split; [exact (com_nat_numeric _ _ _ _ _ _ _ G Sb St Stb) |].
  split; [apply cnumeric_succ; [apply creg_eval, G' | exact (com_nat_numeric _ _ _ _ _ _ _ G' Sb2 St2 Stb2)] |].
  intros sigma; destruct (proj2 (proj2 (proj2 (proj2 Ned))) sigma) as (x & H1 & H2).
  exists (tsucc x); split; [exact (Hce _ _ H1) |].
  apply cnf_succ; [| exact H2].
  intros m; exact (proj1 (proj1 (proj2 (proj2 (proj2 Ned)))) m sigma).
Qed.

(** * Examples *)

(** A composition at [nat] of the constant tube [zero] from base [zero]
    equals [zero], whatever its directions and cofibration. *)
Example csem_com_zero_const r r' a :
  csem_tm_eq [] [] (com TNat r r' a tzero tzero) tzero TNat.
Proof.
  assert (Z : forall phi, csem_has_ty phi [] tzero TNat) by (intros phi; apply csem_zero, csem_ctx_nil).
  apply csem_com_zero; [apply Z | apply Z | apply Z | apply Z | apply Z].
Qed.
