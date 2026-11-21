(** The Kan predicate of C5's completeness model at Π, Σ, path, sum
    and identity types whose parts are decodings of codes related at
    [TU j], against every right side: special cases of
    NbeKanValidAny.v's [ckan_at_valid], each decoding's code related
    at the points of its closure's lines, and its type related to
    itself by NbeDecode.v's [teq_decode_urel]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanElAny.v
    (CartesianUniverses), whose header gives the sources; the cases at
    sums and identity types ([ckan_at_sum_any], [ckan_at_id_any])
    follow its case at path types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeKanValidAny.
From Loquat.CartesianTarget Require Import NbeGlueReadings NbeReach NbeSemDsubst.

(** * A code at a point *)

(** A code related at [TU j] is related so at an equal environment and stage. *)
Lemma code_at j t E D E1 D1 rho delta c : cereg E -> ceenv E E1 -> seq D D1 ->
  cper (TU j) rho delta (ceval t E1 D1) c -> cper (TU j) E D (ceval t E D) c.
Proof.
  intros GE HE HD H; apply (cper_univ_move j _ _ E D) in H.
  exact (cper_l_eq _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ HE) (seq_sym _ _ HD)) H).
Qed.

(** * Π and Σ *)

(** The binder's part of [cvalid], at a domain and a family that are decodings. *)
Lemma cvalid_el_binder j u w rho delta : cereg rho ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c) ->
  (forall E D, preach rho delta E D -> exists l, cteq l (TEl u) E D (TEl u) E D) /\
  cvalid (TEl u) (preach rho delta) /\ cvalid (TEl w) (pts_cons (TEl u) (preach rho delta)).
Proof.
  intros G UA UW.
  assert (U : forall E D, preach rho delta E D -> exists c, cper (TU j) E D (ceval u E D) c).
  { intros E D (E1 & D1 & x & K & GE & HE & HD); destruct (UA _ _ x K) as (c & Hc); exists c.
    exact (code_at _ _ _ _ _ _ _ _ _ GE HE HD Hc). }
  split; [| split; [exists j; exact U |]].
  - intros E D Hp; destruct (U _ _ Hp) as (c & Hc); destruct (preach_form _ _ _ _ G Hp) as (GE & _); exists j.
    apply teq_decode_urel; [exact GE | exact GE |].
    exact (proj1 (cper_univ_iff _ _ _ _ _) (cper_refl _ _ _ _ _ GE Hc)).
  - exists j; intros E D (e & E0 & -> & (E1 & D1 & x & K & GE & HE & HD) & He).
    destruct (cper_reg _ _ _ _ _ He) as (Re & _).
    destruct (kreach_reg _ _ _ _ _ _ G G K) as (G1 & _).
    destruct (UW _ _ x e K (cper_eenv _ _ _ _ _ _ _ GE G1 HE HD He)) as (c & Hc); exists c.
    exact (code_at _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Re GE) (ceenv_ccons _ _ _ _ (comp_eq_refl _) HE) HD Hc).
Qed.

(** At decodings of codes related at [TU j]: each code is read at a stage
    reached from the line. *)
Theorem ckan_at_pi_any l j u w rho rho' delta : cereg rho -> cereg rho' ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c) ->
  forall A', ckan_at l (TPi (TEl u) (TEl w)) A' rho rho' delta.
Proof.
  intros G G' UA UW A'; apply ckan_at_valid; [exact G | exact G' |].
  exact (cvalid_el_binder _ _ _ _ _ G UA UW).
Qed.

Theorem ckan_at_sigma_any l j u w rho rho' delta : cereg rho -> cereg rho' ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c) ->
  forall A', ckan_at l (TSigma (TEl u) (TEl w)) A' rho rho' delta.
Proof.
  intros G G' UA UW A'; apply ckan_at_valid; [exact G | exact G' |].
  exact (cvalid_el_binder _ _ _ _ _ G UA UW).
Qed.

(** * Path types *)

(** At a line that is a decoding of a code related at [TU j]: its code is
    read at a stage reached from the line. *)
Theorem ckan_at_path_any l j u a0 a1 rho rho' delta : cereg rho -> cereg rho' ->
  (forall E1 D1 x r, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons r (dscons x D1))) c) ->
  forall A', ckan_at l (TPath (TEl u) a0 a1) A' rho rho' delta.
Proof.
  intros G G' UA A'; apply ckan_at_valid; [exact G | exact G' |].
  exists j; intros E D (r & D0 & -> & E1 & D1 & x & K & GE & HE & HD).
  destruct (UA _ _ x r K) as (c & Hc); exists c.
  exact (code_at _ _ _ _ _ _ _ _ _ GE HE (dscons_seq _ _ _ HD) Hc).
Qed.

(** * Sums and identity types *)

(** At parts that are decodings of codes related at [TU j]: each code
    is read at a stage reached from the line. *)
Theorem ckan_at_sum_any l j u w rho rho' delta : cereg rho -> cereg rho' ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval w E1 (dscons x D1)) c) ->
  forall A', ckan_at l (TSum (TEl u) (TEl w)) A' rho rho' delta.
Proof.
  intros G G' UA UW A'; apply ckan_at_valid; [exact G | exact G' |].
  split; exists j; intros E D (E1 & D1 & x & K & GE & HE & HD).
  - destruct (UA _ _ x K) as (c & Hc); exists c; exact (code_at _ _ _ _ _ _ _ _ _ GE HE HD Hc).
  - destruct (UW _ _ x K) as (c & Hc); exists c; exact (code_at _ _ _ _ _ _ _ _ _ GE HE HD Hc).
Qed.

Theorem ckan_at_id_any l j u a0 a1 rho rho' delta : cereg rho -> cereg rho' ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  forall A', ckan_at l (TId (TEl u) a0 a1) A' rho rho' delta.
Proof.
  intros G G' UA A'; apply ckan_at_valid; [exact G | exact G' |].
  exists j; intros E D (E1 & D1 & x & K & GE & HE & HD).
  destruct (UA _ _ x K) as (c & Hc); exists c; exact (code_at _ _ _ _ _ _ _ _ _ GE HE HD Hc).
Qed.
