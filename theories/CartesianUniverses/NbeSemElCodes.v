(** The decodings of the codes of [Π], [Σ] and paths in C4's
    completeness model (C4's Norm, part (n3d8e5b), docs/plans/c4-norm.md):
    a code that evaluates to the code of a type [A] under its
    environment, and that has a universe as its type, decodes to [A]
    (Typing.v's [TE_El_pi], [TE_El_sigma] and [TE_El_path];
    NbeSemJudg.v states the judgments).

    Source: Written here. C3 (CartesianCircle) has no universes; the
    decoding is [teq_el_l] (NbePer.v) at the code's reading at the
    identity stage, whose persistence and naturality the relation at a
    universe asks ([unat]), as in NbeDecode.v's [teq_decode], and the
    equality of that reading's decoding with [A] is the relation at a
    universe at the identity stage and renaming, moved from the
    environment of the code to the code's own by cofinality.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemCodes, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeCofLevels, CartesianUniverses.NbeShiftNat, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemCodes.
From Loquat.CartesianUniverses Require Import NbePerLaws NbeNeApp NbeCofReadings NbeCofLevels
  NbeShiftNat.
Import ListNotations.

(** * Codes of a type under their environment *)

(** The codes [ccon t A] reads, at the stage [σ], are [A] at [σ ∘ δ]. *)
Lemma ccon_ccode_eq t A rho delta sigma A1 delta1 : ccon t A ->
  ccode (ceval t rho delta) sigma A1 delta1 -> A1 = A /\ delta1 = dcomp sigma delta.
Proof.
  intros H (m & rho1 & E); destruct m; [discriminate |].
  unfold ceval in E; rewrite H in E; injection E as <- _ <-; split; reflexivity.
Qed.

(** Their environment is the code's, shifted, but at fuel [0]: the two
    are cofinal. *)
Lemma cenv_cof_ccon t A rho delta sigma : cereg rho -> ccon t A ->
  cenv_cof (ccode_env (ceval t rho delta) sigma) (cenv_shift sigma rho).
Proof.
  intros G H; split; intros m.
  - exists m; intros k s; destruct m as [| n]; [cbn; exact I |].
    unfold cat, ccode_env, ceval; rewrite H; apply rle_refl.
  - exists (S m); intros k s; unfold cat, ccode_env, ceval; rewrite H; cbn.
    apply (cereg_mono _ G); lia.
Qed.

(** * The decoding *)

(** A computation whose codes persist and are natural decodes to what
    the decoding of its code at the identity stage equals. *)
Lemma teq_el_code j t rho delta A' rho' delta' R A1 d1 : cereg rho -> cereg rho' ->
  unat (teq j) (ceval t rho delta) -> ccode (ceval t rho delta) dvar A1 d1 ->
  teq j A1 (ccode_env (ceval t rho delta) dvar) d1 A' rho' delta' R ->
  teq j (TEl t) rho delta A' rho' delta' R.
Proof.
  intros G G' Nc K D; pose proof (creg_eval t _ delta G) as C.
  set (c := ceval t rho delta) in *.
  destruct (el_of_ne j (uels j) (fun i _ => uels_creg j i) (fun i Hi => proj2 (uels_laws j i Hi))
              c (cnat_rel j c) A1 d1 C K (proj1 Nc) (unat_teq j c C Nc)) as (P & N).
  apply (teq_el_l _ _ _ _ _ _ _ _ (fun sigma => cnat_rel j c dvar sigma));
    [exact P | | exact N | exact (unat_el_id j t rho delta G Nc) | exact (proj2 (proj2 (proj2 Nc)))].
  intros B1 e1 K1; destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C) K K1) as (<- & S).
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_code _ _ C) G') _ _ _ _ (cereg_code _ _ C) G'
           (ceenv_refl _) S (ceenv_refl _) (seq_refl _)).
Qed.

(** Codes related at a universe, the right's reading one decoding at the identity
    stage: the left's code there is equal to that decoding at the right's own
    closure. *)
Lemma urel_code_at j c c' A' rho' delta' : cereg rho' ->
  (exists A1 d1, ccode c dvar A1 d1) ->
  (forall A1 d1, ccode c' dvar A1 d1 -> A1 = A' /\ d1 = dcomp dvar delta') ->
  cenv_cof (ccode_env c' dvar) (cenv_shift dvar rho') ->
  urel j (teq j) c c' ->
  exists A1 d1 R, ccode c dvar A1 d1 /\ teq j A1 (ccode_env c dvar) d1 A' rho' delta' R.
Proof.
  intros G' (A0 & d0 & K0) Hq Hcof ((C & C' & U) & _).
  destruct (U (fun n => n) dvar) as [(e & He & _) | (A1 & d1 & A1' & d1' & R & K & K' & D)].
  - destruct (ccne_ccode _ _ _ _ _ (creg_mono _ C) He K0).
  - destruct (Hq _ _ K') as (-> & ->).
    apply teq_ren_id in D; [| apply cereg_code, C | apply cereg_code, C'].
    destruct (teq_cof_lvl _ _ _ _ _ _ _ _ D (cereg_code _ _ C) (cereg_code _ _ C')) as (D1 & _).
    pose proof (D1 _ _ (cereg_code _ _ C) (cereg_shift dvar _ G') (cenv_cof_refl _) Hcof) as D2.
    exists A1, d1, R; split; [exact K |].
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D2 (cereg_code _ _ C) (cereg_shift _ _ G')) _ _ _ _
             (cereg_code _ _ C) G' (ceenv_refl _) (seq_refl _) (ceenv_shift_dvar _ G') (dcomp_id_l _)).
Qed.

Lemma urel_ccon_code j t A rho delta t' A' rho' delta' : cereg rho -> cereg rho' -> ccon t A -> ccon t' A' ->
  urel j (teq j) (ceval t rho delta) (ceval t' rho' delta') ->
  exists A1 d1 R, ccode (ceval t rho delta) dvar A1 d1 /\
    teq j A1 (ccode_env (ceval t rho delta) dvar) d1 A' rho' delta' R.
Proof.
  intros G G' Hc Hc'; apply (urel_code_at _ _ _ _ _ _ G').
  - exact (ccon_read _ _ rho delta dvar Hc).
  - intros A1 d1; apply ccon_ccode_eq, Hc'.
  - exact (cenv_cof_ccon _ _ _ _ _ G' Hc').
Qed.

(** A code of a universe that evaluates, under every substitution, to
    the code of the substituted [A] decodes to [A], at the universe's
    level. *)
Lemma csem_el_code phi Gamma t A l : csem_has_ty phi Gamma t (TU l) ->
  (forall tau, ccon (tm_subst tau t) (ty_subst tau A)) -> csem_ty_eq phi Gamma (TEl t) A.
Proof.
  intros ((HG & _) & H) HA; split; [exact HG |]; exists l.
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  pose proof (proj1 (cper_univ_iff _ _ _ _ _) (H _ _ _ _ _ Hs G G' E)) as Hu.
  destruct (urel_ccon_code _ _ _ _ _ _ _ _ _ G G' (HA tau) (HA tau') Hu) as (A1 & d1 & R & K & D).
  exists R; exact (teq_el_code _ _ _ _ _ _ _ _ A1 d1 G G' (proj1 (proj2 (proj2 Hu))) K D).
Qed.

(** * The rules *)

Corollary csem_el_pi phi Gamma a b l : csem_has_ty phi Gamma (cpi a b) (TU l) ->
  csem_ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b)).
Proof. intros H; apply (csem_el_code _ _ _ _ l H); intros tau n rho delta; reflexivity. Qed.

Corollary csem_el_sigma phi Gamma a b l : csem_has_ty phi Gamma (csigma a b) (TU l) ->
  csem_ty_eq phi Gamma (TEl (csigma a b)) (TSigma (TEl a) (TEl b)).
Proof. intros H; apply (csem_el_code _ _ _ _ l H); intros tau n rho delta; reflexivity. Qed.

Corollary csem_el_path phi Gamma a a0 a1 l : csem_has_ty phi Gamma (cpath a a0 a1) (TU l) ->
  csem_ty_eq phi Gamma (TEl (cpath a a0 a1)) (TPath (TEl a) a0 a1).
Proof. intros H; apply (csem_el_code _ _ _ _ l H); intros tau n rho delta; reflexivity. Qed.

(** * Examples *)

(** The decoding of the code of [bool] is [bool], read off the relation
    at [TU 0] alone, given the code's Kan clause. *)
Example csem_el_code_bool : csem_kan [] [] 0 (cbool 0) -> csem_ty_eq [] [] (TEl (cbool 0)) TBool.
Proof.
  intros HK; apply (csem_el_code _ _ _ _ 0); [apply csem_cbool; [exact I | exact HK] | intros tau n rho delta; reflexivity].
Qed.
