(** The motive over valid lines (GluingKanMotiveValid.v) at C5's sums
    and identity types. The case at a sum (GluingKanSum.v's [gkan_sum])
    asks the predicate at each part's line at the environments of a
    composition's payloads ([gsum_parts_kan]), and the case at an
    identity type (GluingKanId.v's [gkan_id]) at the line of its path
    type at the environments of a composition's paths
    ([gid_path_kan]); both lines are [part_ty] of a closure, read past
    the two values the environment conses. Such a line is valid and
    equal to the closure's under a stage where the closure is
    ([kvalid_part], [cteq_part_ty_l]), so the motive at the closure
    gives the predicate there ([gkan_motv_part]). Equal sums have equal
    parts, and equal identity types equal path types (NbeSumPart.v's
    [cteq_sum_part], NbeIdPart.v's [cteq_id_path]), so the motive at a
    sum's parts gives its case's premise ([gkan_motv_sum_parts]), and
    the motive at an identity type's path type its case's
    ([gkan_motv_id_path]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingKanMotiveValidSigma.v
    ([gkan_motv_path_parts], the case at a path line).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanMotiveValidGlue.
From Loquat.CartesianTarget Require Import GluingKanSum GluingKanId NbeSumPart NbeIdPart GluingPathParts.

(** * The line of a part *)

(** A part's line is equal to a closure where the part is, past the two values its environment
    conses and under the part's stage. *)
Lemma cteq_part_ty_l l d Z rho delta Z' E D : cereg rho -> cereg E ->
  cteq l Z (fun k => rho (S (S k))) (dcomp delta (dup d)) Z' E D -> cteq l (part_ty d Z) rho delta Z' E D.
Proof.
  intros G GE C.
  assert (GS : cereg (fun k => rho (S (S k)))) by (intros k; apply G).
  unfold part_ty; apply (proj2 (cteq_ty_ren_l _ _ _ _ _ _ _ _ G GE)).
  rewrite <- (ty_dsubst_id Z').
  apply (proj2 (cteq_ty_dsubst l Z Z' (dup d) dvar _ _ _ _ GS GE)).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GS GE GS GE (ceenv_refl _) (seq_refl _) (ceenv_refl _)
    (seq_sym _ _ (dcomp_id_r _)) C).
Qed.

Lemma cteq_part_ty l d Z rho delta : cereg rho ->
  cteq l Z (fun k => rho (S (S k))) (dcomp delta (dup d)) Z (fun k => rho (S (S k))) (dcomp delta (dup d)) ->
  cteq l (part_ty d Z) rho delta (part_ty d Z) rho delta.
Proof.
  intros G C.
  assert (GS : cereg (fun k => rho (S (S k)))) by (intros k; apply G).
  apply (cteq_part_ty_l _ _ _ _ _ _ _ _ G G).
  unfold part_ty; apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ GS G)).
  exact (cteq_dsubst_r _ _ _ _ _ _ _ _ GS GS C).
Qed.

(** A part's line is valid where the part is. *)
Lemma kvalid_part l d Z rho s x y : cereg rho -> creg x -> creg y ->
  kvalid l Z (cenv_shift dshift rho) (dup d) ->
  kvalid l (part_ty d Z) (cenv_shift dshift (cenv_shift s (ccons x (ccons y rho)))) (dup (dcomp s dvar)).
Proof.
  intros G Rx Ry W xi sigma.
  assert (GF : cereg (ccons x (ccons y rho))) by (apply cereg_ccons; [exact Rx | apply cereg_ccons; [exact Ry | exact G]]).
  apply cteq_part_ty; [reg |].
  set (sg := dcomp sigma (dup (dcomp s dvar))).
  assert (G1 : cereg (cenv_ren xi (cenv_shift sg (cenv_shift dshift rho)))) by reg.
  assert (G2 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift dshift (cenv_shift s rho))))) by reg.
  assert (Q : ceenv (cenv_ren xi (cenv_shift sg (cenv_shift dshift rho)))
    (cenv_ren xi (cenv_shift sigma (cenv_shift dshift (cenv_shift s rho))))).
  { apply ceenv_ren; unfold sg; ceenv_shifts G. }
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 Q (seq_refl _) Q (seq_refl _) (W xi sg)).
Qed.

(** The motive at a closure, at every stage, gives the predicate at the line of a part equal to
    it. *)
Theorem gkan_motv_part l Z Z' rho delta E D s x y : cereg rho -> cereg E -> creg x -> creg y ->
  (forall sigma, gkan_motv l Z' (cenv_shift sigma E) (dcomp sigma D)) ->
  kvalid l Z (cenv_shift dshift rho) (dup delta) ->
  cteq l Z (cenv_shift dshift rho) (dup delta) Z' E D ->
  gkan l (part_ty delta Z) (cenv_shift s (ccons x (ccons y rho))) (dcomp s dvar).
Proof.
  intros G GE Rx Ry M W C.
  assert (GF : cereg (ccons x (ccons y rho))) by (apply cereg_ccons; [exact Rx | apply cereg_ccons; [exact Ry | exact G]]).
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  set (sg := dup (dcomp s dvar)).
  apply (M sg); [reg | exact (kvalid_part _ _ _ _ s _ _ G Rx Ry W) |].
  apply cteq_part_ty_l; [reg | reg |].
  assert (G2 : cereg (cenv_shift sg (cenv_shift dshift rho))) by reg.
  assert (G3 : cereg (cenv_shift dshift (cenv_shift s rho))) by reg.
  assert (GE' : cereg (cenv_shift sg E)) by reg.
  assert (Q : ceenv (cenv_shift sg (cenv_shift dshift rho)) (cenv_shift dshift (cenv_shift s rho)))
    by (unfold sg; ceenv_shifts G).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G2 GE' G3 GE' Q (seq_refl _) (ceenv_refl _) (seq_refl _)
    (cteq_shift _ _ _ _ _ _ _ sg G1 GE C)).
Qed.

(** * Sums *)

(** The motive at a sum's parts gives what the case at sums reads of a valid line equal to it. *)
Theorem gkan_motv_sum_parts l A1 B1 X Y rho delta E D : cereg rho -> cereg E ->
  (forall sigma, gkan_motv l X (cenv_shift sigma E) (dcomp sigma D)) ->
  (forall sigma, gkan_motv l Y (cenv_shift sigma E) (dcomp sigma D)) ->
  kvalid l (TSum A1 B1) (cenv_shift dshift rho) (dup delta) ->
  cteq l (TSum A1 B1) (cenv_shift dshift rho) (dup delta) (TSum X Y) E D ->
  gsum_parts_kan l A1 B1 rho delta.
Proof.
  intros G GE IA IB W C bp b t s.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  unfold part_env; apply (gkan_motv_part l _ (spart bp X Y) _ _ E D);
    [exact G | exact GE | apply creg_part_b, G | apply creg_part_t, G | destruct bp; assumption | |].
  - intros xi sigma.
    assert (G2 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift dshift rho)))) by reg.
    exact (cteq_sum_part _ bp _ _ _ _ _ _ _ _ G2 G2 (W xi sigma)).
  - exact (cteq_sum_part _ bp _ _ _ _ _ _ _ _ G1 GE C).
Qed.

(** * Identity types *)

(** The motive at an identity type's path type gives what the case at identity types reads of a
    valid line equal to it. *)
Theorem gkan_motv_id_path l A1 b0 b1 X a0 a1 rho delta E D : cereg rho -> cereg E ->
  (forall sigma, gkan_motv l (TPath (ty_dshift X) a0 a1) (cenv_shift sigma E) (dcomp sigma D)) ->
  kvalid l (TId A1 b0 b1) (cenv_shift dshift rho) (dup delta) ->
  cteq l (TId A1 b0 b1) (cenv_shift dshift rho) (dup delta) (TId X a0 a1) E D ->
  gid_path_kan l A1 b0 b1 rho delta.
Proof.
  intros G GE IP W C b t s.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  rewrite id_line_part; unfold id_env.
  apply (gkan_motv_part l _ (TPath (ty_dshift X) a0 a1) _ _ E D); [exact G | exact GE | apply creg_id_b, G | apply creg_id_t, G | exact IP | |].
  - intros xi sigma.
    assert (G2 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift dshift rho)))) by reg.
    exact (cteq_id_path _ _ _ _ _ _ _ _ _ _ _ G2 G2 (W xi sigma)).
  - exact (cteq_id_path _ _ _ _ _ _ _ _ _ _ _ G1 GE C).
Qed.
