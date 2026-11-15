(** A well-formed type is valid ([cvalid], NbeKanValidParts.v) at every
    point of its context's environments ([cvalid_wf]), by the model's
    fundamental lemma at each decoding's code and each binder's type; so a
    line of the rule [T_com] is valid at the points of the lines reached
    from a closure of its context ([cvalid_line]), where NbeKanValidAny.v's
    [ckan_at_valid] gives the model's Kan predicate ([ckan_at_line]). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanValidWf.v
    (CartesianUniverses), whose header gives the sources. Departure:
    [cvalid_wf]'s cases at C5's new types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeFundamentalEnv NbeKanValidAny NbeCsemSubst Inversion.
From Loquat.CartesianTarget Require NbeStageCases.
Import ListNotations.

(** * The points of a context *)

(** The environments of [Γ] under [φ]. *)
Definition pts_ctx (phi : list cof) (Gamma : list ty) : pts :=
  fun E D => cereg E /\ csat D phi /\ csub_per Gamma D var E var E.

Lemma pts_ctx_cons phi Gamma A E D e : pts_ctx phi Gamma E D -> cper A E D e e -> pts_ctx phi (A :: Gamma) (ccons e E) D.
Proof.
  intros (GE & Hs & Hp) He; destruct (cper_reg _ _ _ _ _ He) as (Re & _).
  split; [apply cereg_ccons; assumption | split; [exact Hs |]].
  rewrite <- (ty_subst_id A) in He.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (csub_per_up _ _ _ _ _ _ _ _ _ GE GE Hp He)); intros [| n]; reflexivity.
Qed.

Lemma pts_ctx_dim phi Gamma E D r : pts_ctx phi Gamma E D -> pts_ctx (cshift_ctx phi) (dshift_ctx Gamma) E (dscons r D).
Proof.
  intros (GE & Hs & Hp); split; [exact GE | split; [exact (csat_shift _ r _ Hs) |]].
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (csub_per_dlift _ _ _ _ _ _ r GE GE Hp)); intros n; reflexivity.
Qed.

Lemma pts_ctx_on a phi Gamma E D : pts_ctx phi Gamma E D -> decide [] (csubst D a) = true -> pts_ctx (a :: phi) Gamma E D.
Proof.
  intros (GE & Hs & Hp) Hd; exact (Logic.conj GE (Logic.conj (csat_cons _ _ _ Hs (proj1 (NbeStageCases.decide_csat _ _) Hd)) Hp)).
Qed.

(** * The theorem *)

Lemma wf_self phi Gamma A E D : wf_ty phi Gamma A -> pts_ctx phi Gamma E D -> exists l, cteq l A E D A E D.
Proof.
  intros W (GE & Hs & Hp).
  destruct (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ W)) as (_ & l & C).
  exists l; pose proof (C _ _ _ _ _ Hs GE GE Hp) as H; rewrite ty_subst_id in H; exact H.
Qed.

Theorem cvalid_wf A : forall phi Gamma (P : pts), wf_ty phi Gamma A ->
  (forall E D, P E D -> pts_ctx phi Gamma E D) -> cvalid A P.
Proof.
  induction A as [| A IA B IB | A IA B IB | A IA a0 a1 | a T IT f B IB | | j | t | | | | A IA B IB | A IA a0 a1]; intros phi Gamma P W HP; cbn [cvalid].
  - exact I.
  - apply wf_pi_inv in W as (WA & WB); split; [| split].
    + intros E D Hp; exact (wf_self _ _ _ _ _ WA (HP _ _ Hp)).
    + exact (IA _ _ _ WA HP).
    + refine (IB _ _ _ WB _); intros E D (e & E0 & -> & Hp & He); exact (pts_ctx_cons _ _ _ _ _ _ (HP _ _ Hp) He).
  - apply wf_sigma_inv in W as (WA & WB); split; [| split].
    + intros E D Hp; exact (wf_self _ _ _ _ _ WA (HP _ _ Hp)).
    + exact (IA _ _ _ WA HP).
    + refine (IB _ _ _ WB _); intros E D (e & E0 & -> & Hp & He); exact (pts_ctx_cons _ _ _ _ _ _ (HP _ _ Hp) He).
  - apply wf_path_inv in W as (WA & _).
    refine (IA _ _ _ WA _); intros E D (r & D0 & -> & Hp); exact (pts_ctx_dim _ _ _ _ _ (HP _ _ Hp)).
  - apply wf_glue_inv in W as (WB & WT & _); split.
    + refine (IT _ _ _ WT _); intros E D (Hp & Hd); exact (pts_ctx_on _ _ _ _ _ (HP _ _ Hp) Hd).
    + exact (IB _ _ _ WB HP).
  - exact I.
  - exact I.
  - inversion W as [| | | | | | | ? ? j ? Ht | | | | |]; subst.
    destruct (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Ht)) as (_ & C).
    exists j; intros E D Hp; destruct (HP _ _ Hp) as (GE & Hs & Hq).
    pose proof (C _ _ _ _ _ Hs GE GE Hq) as H; rewrite tm_subst_id in H; cbn [ty_subst] in H.
    exact (ex_intro _ _ H).
  - exact I.
  - exact I.
  - exact I.
  - apply wf_sum_inv in W as (WA & WB); split; [exact (IA _ _ _ WA HP) | exact (IB _ _ _ WB HP)].
  - apply wf_id_inv in W as (WA & _); exact (IA _ _ _ WA HP).
Qed.

(** * At a line *)

(** The points of the lines reached from a closure of [Γ] are points of the context of a line in [Γ]. *)
Lemma pts_ctx_preach phi Gamma rho delta E D : wf_ctx phi Gamma -> cereg rho -> csat delta phi ->
  csub_per Gamma delta var rho var rho -> preach rho delta E D -> pts_ctx (cshift_ctx phi) (dshift_ctx Gamma) E D.
Proof.
  intros HG G Hs Hp Hq; destruct (preach_form _ _ _ _ G Hq) as (GE & xi & s & x & HE & HD).
  destruct (csem_kripke _ _ _ _ _ _ _ xi s (csem_ctx_of _ _ HG) Hs G G Hp) as (Hs' & Gr & _ & Hp').
  pose proof (pts_ctx_dim _ _ _ _ x (Logic.conj Gr (Logic.conj Hs' Hp'))) as (_ & H1 & H2).
  split; [exact GE | split].
  - intros c Hc; exact (proj2 (CartesianInterval_Conj.Semantics.sat_ext _ _ c HD) (H1 c Hc)).
  - exact (csub_per_ext _ _ _ _ _ _ _ _ _ Gr GE Gr GE (ceenv_sym _ _ HE) (ceenv_sym _ _ HE) (seq_sym _ _ HD) H2).
Qed.

Theorem cvalid_line phi Gamma A rho delta : wf_ctx phi Gamma -> cereg rho -> csat delta phi ->
  csub_per Gamma delta var rho var rho -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> cvalid A (preach rho delta).
Proof.
  intros HG G Hs Hp W; refine (cvalid_wf _ _ _ _ W _); intros E D Hq; exact (pts_ctx_preach _ _ _ _ _ _ HG G Hs Hp Hq).
Qed.

(** The model's Kan predicate at a line of the rule [T_com], against every right side. *)
Corollary ckan_at_line l phi Gamma A A1 rho E1 delta : wf_ctx phi Gamma -> cereg rho -> cereg E1 -> csat delta phi ->
  csub_per Gamma delta var rho var rho -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> ckan_at l A A1 rho E1 delta.
Proof.
  intros HG G G1 Hs Hp W; exact (ckan_at_valid _ _ _ _ _ _ G G1 (cvalid_line _ _ _ _ _ HG G Hs Hp W)).
Qed.

(** * Examples *)

(** A decoding of a closed code is valid at every point. *)
Example cvalid_wf_el j t (P : pts) : has_ty [] [] t (TU j) ->
  (forall E D, P E D -> cereg E) -> cvalid (TEl t) P.
Proof.
  intros Ht HP; refine (cvalid_wf _ [] [] _ (W_El _ _ _ _ Ht) _).
  intros E D Hp; exact (Logic.conj (HP _ _ Hp) (Logic.conj (csat_nil _) I)).
Qed.
