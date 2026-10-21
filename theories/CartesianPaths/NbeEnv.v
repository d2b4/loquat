(** Environments of C1b's model (NbeModel.v, NbeNatural.v) under the
    premises of the rules: an environment that fits [Γ] and is natural
    stays so under a further cofibration (the rule for [split]),
    extended by a value at a type ([if]'s motive), and read at the
    stage of the direction of a composition ([com]'s line and tube),
    whose index [0] is a fresh dimension.

    Source: Written here, extending NbeModel.v and NbeNatural.v; no
    source.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeNatural, CartesianPaths.EvalSubst.

    License: MIT. *)

From Loquat.CartesianPaths Require Export NbeNatural.
From Loquat.CartesianPaths Require Import EvalSubst.

(** * Equal environments at equal stages *)

Lemma nbe_good_ext phi Gamma rho rho' delta delta' :
  erel rho rho' -> seq delta delta' ->
  nbe_good phi Gamma rho delta -> nbe_good phi Gamma rho' delta'.
Proof.
  intros He Hd [Hr Hg].
  split; [intros n; eapply vrel_trans; [apply vrel_sym, He | apply He] |].
  intros n A HA k Hk.
  assert (Hk' : Fundamental.sat (dcomp k delta) phi)
    by (eapply sat_seq; [| exact Hk]; apply dcomp_seq; [apply seq_refl | apply seq_sym, Hd]).
  eapply rtyped_rteq; [eapply rtyped_req; [apply (Hg _ _ HA _ Hk') | apply He, seq_refl] |].
  apply evalty_ext; [exact He | exact Hd | apply seq_refl].
Qed.

Lemma nbe_natural_ext phi Gamma rho rho' delta delta' :
  erel rho rho' -> seq delta delta' ->
  nbe_natural phi Gamma rho delta -> nbe_natural phi Gamma rho' delta'.
Proof.
  intros He Hd Hn n A HA k tau Hk.
  assert (Hk' : Fundamental.sat (dcomp k delta) phi)
    by (eapply sat_seq; [| exact Hk]; apply dcomp_seq; [apply seq_refl | apply seq_sym, Hd]).
  eapply rnat_req; [apply (Hn _ _ HA _ tau Hk') | apply He, seq_refl | apply He, seq_refl].
Qed.

(** * A further cofibration *)

Lemma natural_cof phi a delta s v :
  natural phi delta s v -> natural (a :: phi) delta s v.
Proof. intros H k tau Hk; apply H; intros c Hc; apply Hk; right; exact Hc. Qed.

Lemma nbe_good_cof phi a Gamma rho delta :
  nbe_good phi Gamma rho delta -> nbe_good (a :: phi) Gamma rho delta.
Proof.
  intros [He Hg]; split; [exact He |].
  intros n A HA k Hk; apply (Hg _ _ HA); intros c Hc; apply Hk; right; exact Hc.
Qed.

Lemma nbe_natural_cof phi a Gamma rho delta :
  nbe_natural phi Gamma rho delta -> nbe_natural (a :: phi) Gamma rho delta.
Proof. intros H n A HA; apply natural_cof, H, HA. Qed.

(** * A further variable *)

Lemma nbe_good_econs phi Gamma A v rho delta :
  nbe_good phi Gamma rho delta -> vrel v v ->
  typed phi delta (shape_of A) (evalty A rho delta) v ->
  nbe_good phi (A :: Gamma) (econs v rho) delta.
Proof.
  intros [He Hg] Hv Ht.
  assert (He' : erel (econs v rho) (econs v rho)) by (apply erel_econs; auto).
  split; [exact He' |].
  intros n B HB; inversion HB as [? ? | ? C ? m Hm]; subst; rewrite shape_of_ren;
    (eapply typed_vrel; [| apply trel_sym, (evalty_ren _ S _ delta He') |]).
  - exact Ht.
  - exact Hv.
  - exact (Hg _ _ Hm).
  - exact (He m).
Qed.

Lemma nbe_natural_econs phi Gamma A v rho delta :
  nbe_natural phi Gamma rho delta -> natural phi delta (shape_of A) v ->
  nbe_natural phi (A :: Gamma) (econs v rho) delta.
Proof.
  intros Hn Hv n B HB; inversion HB as [? ? | ? C ? m Hm]; subst; rewrite shape_of_ren;
    [exact Hv | exact (Hn _ _ Hm)].
Qed.

(** * The stage of a composition's direction *)

Lemma dup_dscons_seq sigma delta :
  seq (dscons (dvar 0) (dcomp (dcomp dshift sigma) delta)) (dup (dcomp sigma delta)).
Proof. intros [| n]; [reflexivity |]; unfold dcomp at 1; cbn; apply dsubst_dcomp. Qed.

Lemma nbe_good_dup phi Gamma rho delta sigma :
  nbe_good phi Gamma rho delta ->
  nbe_good (cshift_ctx phi) (dshift_ctx Gamma) (venv dshift (venv sigma rho))
    (dup (dcomp sigma delta)).
Proof.
  intros Hg.
  apply (nbe_good_ext _ _ (venv (dcomp dshift sigma) rho) _
           (dscons (dvar 0) (dcomp (dcomp dshift sigma) delta))).
  - apply erel_venv_comp; [apply Hg | apply seq_refl].
  - apply dup_dscons_seq.
  - apply nbe_good_dshift, Hg.
Qed.

Lemma nbe_natural_dup phi Gamma rho delta sigma :
  erel rho rho -> nbe_natural phi Gamma rho delta ->
  nbe_natural (cshift_ctx phi) (dshift_ctx Gamma) (venv dshift (venv sigma rho))
    (dup (dcomp sigma delta)).
Proof.
  intros He Hn.
  apply (nbe_natural_ext _ _ (venv (dcomp dshift sigma) rho) _
           (dscons (dvar 0) (dcomp (dcomp dshift sigma) delta))).
  - apply erel_venv_comp; [exact He | apply seq_refl].
  - apply dup_dscons_seq.
  - apply nbe_natural_dshift; assumption.
Qed.
