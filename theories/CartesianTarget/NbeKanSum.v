(** The Kan predicate at sums in C5's completeness model. Given the
    predicate at the parts, at the environments of the compositions at a
    part at every later stage, a sum is Kan against a sum
    ([ckan_at_sum]): the two compositions are related at the sum by
    NbeKanSumNe.v's [sum_kan_com], and the composition is related to the
    right side's tube on the cofibration and to its base along a trivial
    direction by NbeKanSumEnds.v's [sum_kan_tube] and [sum_kan_base]. A
    sum is Kan along every line where its parts are, and its parts with
    themselves, at every substitution of dimensions
    ([ckan_line_sum]): a part's type at a composition's stage is the
    part's line under the substitution of dimensions of that stage,
    renamed past the two variables of the payloads, so the substitutions
    of the line, moved by the same substitution of dimensions
    (NbeSemDsubst.v's [csub_per_dsubst]) and renamed past the payloads
    (NbeKanLine.v's [csub_per_line_wk]), are related along it
    ([ckan_line_part]). The left side's substitution is related to
    itself through the right's, in a valid context. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanLine.v, the Kan
    predicate at Σ along a line, and NbeKanSumNe.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanSumNe NbeKanSumEnds NbeSemDsubst NbeSumPart SubstLaws.
From Loquat.CartesianTarget Require Export NbeKanLine.

(** * The predicate at a sum *)

(** A sum is Kan against a sum where its parts are, against the right
    side's parts and themselves, at the environments of the compositions
    at a part at every later stage. *)
Theorem ckan_at_sum l A B A' B' rho rho' delta : cereg rho -> cereg rho' ->
  (forall bp sigma s b t b' t', ckan_at l (part_ty (dcomp s (dcomp sigma delta)) (spart bp A B))
     (part_ty (dcomp s (dcomp sigma delta)) (spart bp A' B'))
     (part_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (part_env b' t' (cenv_shift s (cenv_shift sigma rho')) (dcomp s (dcomp sigma delta))) dvar) ->
  (forall bp sigma s b t, ckan_at l (part_ty (dcomp s (dcomp sigma delta)) (spart bp A B))
     (part_ty (dcomp s (dcomp sigma delta)) (spart bp A B))
     (part_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)))
     (part_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) dvar) ->
  ckan_at l (TSum A B) (TSum A' B') rho rho' delta.
Proof.
  intros G G' KX K0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (P : ckan_prem l (TSum A B) (TSum A' B') rho rho' delta r r1 r' r1' a a' t t' b b')
    by exact (Logic.conj Er (Logic.conj Er' (Logic.conj Ea (Logic.conj HA (Logic.conj Hb (Logic.conj Ht Htb)))))).
  split; [exact (sum_kan_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P KX K0) | split].
  - exact (sum_kan_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P).
  - exact (sum_kan_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P).
Qed.

(** * Lines at later stages *)

(** The hypotheses of a line hold at every later stage. *)
Lemma line_later phi Gamma delta tau rho tau' rho' sigma : cereg rho -> cereg rho' ->
  (forall s x, NbeSat.csat (dscons x (dcomp s delta)) phi) ->
  (forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho) tau' (cenv_shift s rho')) ->
  (forall s x, NbeSat.csat (dscons x (dcomp s (dcomp sigma delta))) phi) /\
  (forall s x, csub_per Gamma (dscons x (dcomp s (dcomp sigma delta))) tau (cenv_shift s (cenv_shift sigma rho))
     tau' (cenv_shift s (cenv_shift sigma rho'))).
Proof.
  intros G G' Hs Ht; split; [exact (csat_line_comp _ _ _ Hs) |]; intros s x.
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_refl _) (ceenv_refl _)
    (dscons_seq _ _ _ (dcomp_assoc s sigma delta)) (csub_per_line_shift _ _ _ _ _ _ _ _ _ G G' Ht));
    apply cereg_shift, cereg_shift; assumption.
Qed.

(** * A part along a line *)

(** A line Kan at every substitution of dimensions is Kan at the stage
    [D] of the substitutions' line, renamed past two variables, under
    any two regular values for them: the payloads of a composition at a
    part here, the paths of one at an identity type in NbeKanId.v. *)
Lemma ckan_line_two phi Gamma l X X' :
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta X) (ty_dsubst zeta X')) ->
  forall D tau E0 tau' E0' u v u' v', cereg E0 -> cereg E0' -> creg u -> creg v -> creg u' -> creg v' ->
  (forall s x, NbeSat.csat (dscons x (dcomp s D)) phi) ->
  (forall s x, csub_per Gamma (dscons x (dcomp s D)) tau (cenv_shift s E0) tau' (cenv_shift s E0')) ->
  ckan_at l (part_ty D (ty_subst tau X)) (part_ty D (ty_subst tau' X'))
    (ccons u (ccons v E0)) (ccons u' (ccons v' E0')) dvar.
Proof.
  intros K D tau E0 tau' E0' u v u' v' G G' R1 R2 R1' R2' Hs Ht; unfold part_ty.
  rewrite <- !(SyntaxLaws.ty_ren_comp _ S S), !ty_dsubst_subst, !ty_ren_subst.
  apply (K (dup D)); [repeat apply cereg_ccons; assumption | repeat apply cereg_ccons; assumption | |].
  - intros s x; apply csat_map_csubst.
    exact (csat_seq _ _ _ (seq_sym _ _ (seq_part D s x)) (Hs s x)).
  - apply csub_per_line_wk; [apply cereg_ccons; assumption | apply cereg_ccons; assumption | assumption
      | assumption |].
    apply csub_per_line_wk; [assumption | assumption | assumption | assumption |]; intros s x.
    exact (csub_per_dsubst _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (seq_sym _ _ (seq_part D s x)) (Ht s x)).
Qed.

(** Such a line is Kan as the type of a composition at a part, under the
    environment of the payloads. *)
Corollary ckan_line_part phi Gamma l X X' :
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta X) (ty_dsubst zeta X')) ->
  forall D tau E0 tau' E0' b t b' t', cereg E0 -> cereg E0' ->
  (forall s x, NbeSat.csat (dscons x (dcomp s D)) phi) ->
  (forall s x, csub_per Gamma (dscons x (dcomp s D)) tau (cenv_shift s E0) tau' (cenv_shift s E0')) ->
  ckan_at l (part_ty D (ty_subst tau X)) (part_ty D (ty_subst tau' X'))
    (part_env b t E0 D) (part_env b' t' E0' D) dvar.
Proof.
  intros K D tau E0 tau' E0' b t b' t' G G'; unfold part_env.
  exact (ckan_line_two _ _ _ _ _ K D tau E0 tau' E0' _ _ _ _ G G' (creg_part_b b E0 D G)
    (creg_part_t t E0 D G) (creg_part_b b' E0' D G') (creg_part_t t' E0' D G')).
Qed.

(** * The predicate along a line *)

(** A sum is Kan along a line in a valid context where its parts are,
    and its parts with themselves, at every substitution of
    dimensions. *)
Theorem ckan_line_sum phi Gamma l A B A' B' : csem_ctx phi Gamma ->
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta A) (ty_dsubst zeta A')) ->
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta B) (ty_dsubst zeta B')) ->
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta A) (ty_dsubst zeta A)) ->
  (forall zeta, ckan_line (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) l
     (ty_dsubst zeta B) (ty_dsubst zeta B)) ->
  ckan_line phi Gamma l (TSum A B) (TSum A' B').
Proof.
  intros HC KA KB KA0 KB0 delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  assert (HG : forall s x, csctx Gamma (dscons x (dcomp s delta)))
    by (intros s x; exact (csem_ctx_csctx _ _ _ HC (Hs s x))).
  (* the left side's substitution related to itself *)
  assert (Ht0 : forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho)
                  tau (cenv_shift s rho)).
  { intros s x; assert (Gs : cereg (cenv_shift s rho)) by apply cereg_shift, G.
    assert (Gs' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
    exact (csub_per_trans _ _ (HG s x) _ _ _ _ _ _ Gs Gs' Gs
      (Ht s x) (csub_per_sym _ _ (HG s x) _ _ _ _ Gs Gs' (Ht s x))). }
  apply ckan_at_sum; [exact G | exact G' | |].
  - intros bp sigma s b t b' t'.
    destruct (line_later _ _ _ _ _ _ _ sigma G G' Hs Ht) as (Hs1 & Ht1).
    destruct (line_later _ _ _ _ _ _ _ s (cereg_shift _ _ G) (cereg_shift _ _ G') Hs1 Ht1) as (Hs2 & Ht2).
    assert (G2 : cereg (cenv_shift s (cenv_shift sigma rho))) by apply cereg_shift, cereg_shift, G.
    assert (G2' : cereg (cenv_shift s (cenv_shift sigma rho'))) by apply cereg_shift, cereg_shift, G'.
    destruct bp; cbn [spart]; [exact (ckan_line_part _ _ _ _ _ KA _ _ _ _ _ _ _ _ _ G2 G2' Hs2 Ht2)
      | exact (ckan_line_part _ _ _ _ _ KB _ _ _ _ _ _ _ _ _ G2 G2' Hs2 Ht2)].
  - intros bp sigma s b t.
    destruct (line_later _ _ _ _ _ _ _ sigma G G Hs Ht0) as (Hs1 & Ht1).
    destruct (line_later _ _ _ _ _ _ _ s (cereg_shift _ _ G) (cereg_shift _ _ G) Hs1 Ht1) as (Hs2 & Ht2).
    assert (G2 : cereg (cenv_shift s (cenv_shift sigma rho))) by apply cereg_shift, cereg_shift, G.
    destruct bp; cbn [spart]; [exact (ckan_line_part _ _ _ _ _ KA0 _ _ _ _ _ _ _ _ _ G2 G2 Hs2 Ht2)
      | exact (ckan_line_part _ _ _ _ _ KB0 _ _ _ _ _ _ _ _ _ G2 G2 Hs2 Ht2)].
Qed.
