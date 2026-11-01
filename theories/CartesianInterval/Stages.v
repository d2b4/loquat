(** Stages, the substitutions of dimension terms for dimension
    variables at which the values of C1b, C1b-SNe and C1c are read:
    their composition, their pointwise equality, and its laws.

    Source: Written here, following the laws of C1b-SNe's domain, first
    written in CartesianPaths_SNe; moved from C1b's StageLaws.v and
    Domain.v, with C1c's laws of the same subject from its Domain.v,
    FuelOrder.v, ReadingLaws.v, StageLaws.v, EvalStage.v,
    Similarity.v, NbeKanPathLaws.v, NbeComStage.v, NbeKanFill.v,
    NbeKanPiLaws.v, NbeKanPath.v and NbeKanLine.v, and C1b's NbeEnv.v, EvalSubst.v
    and NbeComNatural.v, and the laws of lists of cofibrations under
    stages from C1c's GluingValid.v, for C1b, C1b-SNe and C1c, and
    three laws of C3's NbeKanS1Read.v and five that C2 and C3 restated
    alike, for the cubical rows.

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Syntax.

(** * Stages and their composition *)

(** A stage gives each dimension variable a dimension term of the
    current stage. [dcomp σ τ] substitutes [τ], then [σ]. *)
Definition stage : Type := nat -> dim.

Definition dcomp (sigma tau : stage) : stage := fun n => dsubst sigma (tau n).

(** * Equality of stages *)

Definition seq (sigma tau : stage) : Prop := forall n, sigma n = tau n.

Lemma seq_refl sigma : seq sigma sigma.
Proof. intros n; reflexivity. Qed.

Lemma seq_sym sigma tau : seq sigma tau -> seq tau sigma.
Proof. intros H n; auto. Qed.

Lemma seq_trans s1 s2 s3 : seq s1 s2 -> seq s2 s3 -> seq s1 s3.
Proof. intros H H' n; rewrite H; apply H'. Qed.

Lemma dsubst_seq sigma tau r : seq sigma tau -> dsubst sigma r = dsubst tau r.
Proof. intros H; destruct r; simpl; auto. Qed.

Lemma csubst_seq sigma tau a : seq sigma tau -> csubst sigma a = csubst tau a.
Proof. intros H; exact (csubst_ext _ _ _ H). Qed.

Lemma dcomp_seq sigma sigma' tau tau' :
  seq sigma sigma' -> seq tau tau' -> seq (dcomp sigma tau) (dcomp sigma' tau').
Proof. intros H1 H2 n; unfold dcomp; rewrite H2; now apply dsubst_seq. Qed.

Lemma dcomp_assoc sigma tau delta :
  seq (dcomp (dcomp sigma tau) delta) (dcomp sigma (dcomp tau delta)).
Proof. intros n; unfold dcomp; now rewrite dsubst_comp. Qed.

Lemma dcomp_id_l sigma : seq (dcomp dvar sigma) sigma.
Proof. intros n; apply dsubst_id. Qed.

Lemma dcomp_id_r sigma : seq (dcomp sigma dvar) sigma.
Proof. intros n; reflexivity. Qed.

Lemma dscons_seq r sigma tau : seq sigma tau -> seq (dscons r sigma) (dscons r tau).
Proof. intros H [| n]; simpl; auto. Qed.

Lemma dup_seq sigma tau : seq sigma tau -> seq (dup sigma) (dup tau).
Proof. intros H; exact (dup_ext _ _ H). Qed.

Lemma dsubst_dcomp sigma tau r : dsubst (dcomp sigma tau) r = dsubst sigma (dsubst tau r).
Proof. destruct r; reflexivity. Qed.

Lemma dsubst_dcomp2 s sigma delta r :
  dsubst (dcomp (dcomp s sigma) delta) r = dsubst s (dsubst (dcomp sigma delta) r).
Proof. rewrite !dsubst_dcomp; reflexivity. Qed.

(** The stage [σ] and the stage [dvar] after it agree on the outer
    dimensions. *)
Lemma seq_dcomp_id delta sigma : seq (dcomp (dcomp dvar sigma) delta) (dcomp sigma delta).
Proof. apply dcomp_seq; [apply dcomp_id_l | apply seq_refl]. Qed.

Lemma dcomp_assoc_seq sigma sigma' tau delta :
  seq sigma sigma' -> seq (dcomp (dcomp sigma tau) delta) (dcomp sigma' (dcomp tau delta)).
Proof.
  intros Hs n; unfold dcomp at 1 3 4; rewrite dsubst_dcomp; apply dsubst_seq, Hs.
Qed.

Lemma dcomp_dup_seq r sigma sigma' delta tau :
  seq sigma sigma' ->
  seq (dcomp (dscons r (dcomp sigma delta)) (dup tau))
    (dscons r (dcomp sigma' (dcomp delta tau))).
Proof.
  intros Hs [| n]; [reflexivity |]; unfold dcomp, dup; simpl.
  rewrite dsubst_dscons_shift; fold (dcomp sigma delta); rewrite dsubst_dcomp.
  apply dsubst_seq, Hs.
Qed.

Lemma dsubst1_seq r sigma delta :
  seq (dcomp sigma (dcomp delta (dscons r dvar)))
    (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)).
Proof. intros [| n]; reflexivity. Qed.

Lemma dshift_seq r D : seq (dcomp (dscons r D) dshift) D.
Proof. intros n; reflexivity. Qed.

Lemma seq_dcomp_assoc s s' sigma sigma' tau :
  seq s s' -> seq sigma sigma' -> seq (dcomp s (dcomp sigma tau)) (dcomp (dcomp s' sigma') tau).
Proof.
  intros Hs Hsg i; unfold dcomp; rewrite dsubst_comp; apply dsubst_ext.
  intros n; rewrite (Hsg n); apply dsubst_ext, Hs.
Qed.

(** * Stages that compose to a given one *)

(** C1c's similarity of readings (CartesianPiSigma's Similarity.v)
    relates a closure at the stage [δ] whose term is substituted by [τ]
    to one at [δ'] when [δ ∘ τ] equals [δ']. *)

Lemma dsubst_sim delta delta' tau r :
  seq (dcomp delta tau) delta' -> dsubst delta (dsubst tau r) = dsubst delta' r.
Proof. intros H; rewrite dsubst_comp; apply dsubst_ext, H. Qed.

Lemma csubst_sim delta delta' tau a :
  seq (dcomp delta tau) delta' -> csubst delta (csubst tau a) = csubst delta' a.
Proof. intros H; rewrite csubst_comp; apply csubst_ext, H. Qed.

Lemma seq_sim_comp sigma delta delta' tau :
  seq (dcomp delta tau) delta' -> seq (dcomp (dcomp sigma delta) tau) (dcomp sigma delta').
Proof. intros H i; unfold dcomp at 1 3; rewrite <- H; symmetry; apply dsubst_comp. Qed.

Lemma seq_sim_cons r delta delta' tau :
  seq (dcomp delta tau) delta' -> seq (dcomp (dscons r delta) (dup tau)) (dscons r delta').
Proof.
  intros H [| i]; unfold dcomp; simpl; [reflexivity |].
  rewrite dsubst_comp; rewrite <- H; apply dsubst_ext; reflexivity.
Qed.

(** * Further equalities of composed stages *)

(** Lists of cofibrations under the identity, pointwise equal and
    composed substitutions of dimensions. *)
Lemma map_csubst_id phi : map (csubst dvar) phi = phi.
Proof. rewrite <- (map_id phi) at 2; apply map_ext, csubst_id. Qed.

Lemma map_csubst_ext zeta zeta' phi :
  (forall n, zeta n = zeta' n) -> map (csubst zeta) phi = map (csubst zeta') phi.
Proof. intros H; apply map_ext; intros c; apply csubst_ext, H. Qed.

Lemma map_csubst_comp zeta' zeta phi :
  map (csubst zeta') (map (csubst zeta) phi) = map (csubst (dcomp zeta' zeta)) phi.
Proof. rewrite map_map; apply map_ext; intros c; apply csubst_comp. Qed.

Lemma dcomp_subst_seq sigma sigma' delta tau :
  seq sigma sigma' ->
  seq (fun n => dsubst (dcomp sigma delta) (tau n)) (dcomp sigma' (dcomp delta tau)).
Proof. intros Hs n; unfold dcomp at 2 3; rewrite dsubst_dcomp; apply dsubst_seq, Hs. Qed.

(** The stage of an instance at [r] is the stage extended by [r]'s value. *)
Lemma seq_dsubst1 delta r : seq (dscons (dsubst delta r) delta) (dcomp delta (dscons r dvar)).
Proof. intros [|n]; reflexivity. Qed.

Lemma seq_line tau sigma delta r r' : dsubst tau r = r' ->
  seq (dscons r' (dcomp (dcomp tau sigma) delta)) (dcomp tau (dscons r (dcomp sigma delta))).
Proof. intros E [| n]; [exact (eq_sym E) | exact (dcomp_assoc tau sigma delta n)]. Qed.

Lemma seq_dcomp_dscons2 sigma z w s :
  seq (dcomp sigma (dscons z (dscons w s)))
    (dscons (dsubst sigma z) (dscons (dsubst sigma w) (dcomp sigma s))).
Proof. intros [| [| n]]; reflexivity. Qed.

Lemma seq_line_stage sigma tau y z D :
  seq (dscons z (dscons (dsubst sigma y) (dcomp (dcomp sigma tau) D)))
    (dscons z (dcomp sigma (dscons y (dcomp tau D)))).
Proof. intros [| [| n]]; [reflexivity | reflexivity | apply (dcomp_assoc _ _ _ n)]. Qed.

(** * Stages under one or two more variables *)

Lemma dup_dscons_seq sigma delta :
  seq (dscons (dvar 0) (dcomp (dcomp dshift sigma) delta)) (dup (dcomp sigma delta)).
Proof. intros [| n]; [reflexivity |]; unfold dcomp at 1; cbn; apply dsubst_dcomp. Qed.

Lemma dcomp_dup_dup_seq k D : seq (dcomp (dup k) (dup D)) (dup (dcomp k D)).
Proof. intros n; unfold dcomp at 1; now rewrite dup_comp. Qed.

Lemma dup_dcomp_seq sigma sigma' delta tau :
  seq sigma sigma' ->
  seq (dcomp (dup (dcomp sigma delta)) (dup tau)) (dup (dcomp sigma' (dcomp delta tau))).
Proof.
  intros Hs n; rewrite dcomp_dup_dup_seq.
  apply dup_seq, dcomp_subst_seq, Hs.
Qed.

Lemma dcomp_dup_r_seq k D :
  seq (dcomp k (dup D)) (dscons (k 0) (dcomp (fun n => k (S n)) D)).
Proof.
  intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_seq; intros j; reflexivity.
Qed.

(** The stages of a line weakened under [dup dshift], over a point [z]
    of its direction and a point [y] of a filler, are those of the
    line at [z]. *)
Lemma seq_dcomp_dup_dshift sigma z y s :
  seq (dcomp (dscons z (dcomp sigma (dscons y s))) (dup dshift)) (dscons z (dcomp sigma s)).
Proof. intros [| n]; reflexivity. Qed.

(** The same, at a stage composed of two. *)
Lemma seq_dcomp_dup_dshift_assoc x y s sigma delta :
  seq (dscons x (dcomp (dcomp s sigma) delta))
    (dcomp (dscons x (dcomp s (dscons y (dcomp sigma delta)))) (dup dshift)).
Proof. intros [| n]; [reflexivity | exact (dsubst_dcomp s sigma (delta n))]. Qed.

(** The stage of a line of path types, read with the dimensions of the
    line and of the path exchanged. *)
Lemma seq_dcomp_dswap x y s sigma delta :
  seq (dscons (dsubst s y) (dscons x (dcomp (dcomp s sigma) delta)))
    (dcomp (dscons x (dcomp s (dscons y (dcomp sigma delta)))) dswap).
Proof. intros [| [| n]]; try reflexivity; exact (dsubst_dcomp s sigma (delta n)). Qed.

Lemma dcomp_id_dscons_seq x sigma tau delta :
  seq (dcomp dvar (dscons x (dcomp (dcomp sigma tau) delta)))
    (dscons x (dcomp sigma (dcomp tau delta))).
Proof.
  intros [| n]; [apply dsubst_id | exact (eq_trans (dsubst_id _) (dcomp_assoc sigma tau delta n))].
Qed.

Lemma seq_dscons_dcomp_dsubst sigma s delta r :
  seq (dscons s (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)))
    (dscons s (dcomp sigma (dscons (dsubst delta r) delta))).
Proof. intros [| [| n]]; [reflexivity | apply dsubst_dcomp | reflexivity]. Qed.

(** * Stages extended by a dimension *)

Lemma seq_dvar_cons x delta : seq (dscons x (dcomp dvar delta)) (dscons x delta).
Proof. apply dscons_seq, dcomp_id_l. Qed.

Lemma csubst_line_dvar e x delta : csubst (dscons x (dcomp dvar delta)) e = csubst (dscons x delta) e.
Proof. apply csubst_ext, seq_dvar_cons. Qed.

Lemma seq_later_cons x sigma s delta :
  seq (dscons x (dcomp (dcomp sigma s) delta)) (dscons x (dcomp sigma (dcomp s delta))).
Proof. apply dscons_seq, dcomp_assoc. Qed.

Lemma seq_shift_cons s delta r :
  seq (dcomp s (dscons (dsubst delta r) delta)) (dscons (dsubst (dcomp s delta) r) (dcomp s delta)).
Proof. intros [| n]; [cbn; symmetry; apply dsubst_dcomp | reflexivity]. Qed.

Lemma seq_later_line s sigma x delta :
  seq (dcomp s (dscons x (dcomp sigma delta))) (dscons (dsubst s x) (dcomp (dcomp s sigma) delta)).
Proof. intros [| n]; [reflexivity | cbn; symmetry; apply dcomp_assoc]. Qed.
