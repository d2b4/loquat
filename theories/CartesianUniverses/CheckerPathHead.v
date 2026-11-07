(** The head of a closure read as a path type under no cofibration
    hypotheses, for C4's checker. A closure related to a type equal to
    a path type unfolds to a path closure whose line is related to the
    type's line at every stage and dimension, and whose ends are related
    to its ends, at every fuel at which it unfolds to one
    ([crel_path_at]); its line at the stage that sends its dimension to
    [r] is related to the type's line at [r] ([crel_path_dim]), and its
    line moved past a fresh dimension to the type's line there
    ([crel_path_line]). The head of a closure is read as a path type
    under no hypotheses ([read_path]), and at the unifier of a face that
    hypotheses entail ([read_path_pointed]), by CheckerReadHead.v's
    [read_head] and [read_head_pointed] at path types, whose parts are a
    type and two terms ([path_ty]); HeadInversion.v gives the inversion
    of path types they ask for. Part (e3d3c4a) of C4's Dec
    (docs/plans/c4-dec.md), with CheckerParts.v's former section on the
    parts of a path type (part (e3d1c)), [crel_path_line] of part
    (e3d3c4b) and [read_path_pointed] of part (e3d3c4c1).

    Source: Written here, for C4's model, from NbeSemPath.v's
    [cteq_path_line] and [cteq_path_end], and CheckerPointed.v's
    [crel_ty_at] for the line moved past a dimension.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbeSemComplete GluingEnvStage GluingEnvModel NbeUnatOfTeq NbePathEnds
  NbeSemPath Presupposition HeadInversion CheckerCtx CheckerHead CheckerParts CheckerConvFaces CheckerCtxCof
  CheckerCases CheckerReadHead.
Import ListNotations.

(** A closure related to a type equal to a path type, unfolded at a
    fuel to a path closure: its line is related to the type's line at
    every stage and dimension, and its ends to the type's ends. *)
Theorem crel_path_at Gamma T X x0 x1 A rho delta m A' b0 b1 rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TPath X x0 x1) T -> cwhd m A rho delta = (TPath A' b0 b1, rho', delta') ->
  cereg rho' /\ exists l, forall zeta,
      (forall sigma s, cteq l X (cenv_shift sigma (cenv_ctx Gamma zeta)) (dscons s (dcomp sigma dvar))
        A' (cenv_shift sigma (cenv_ren zeta rho')) (dscons s (dcomp sigma delta'))) /\
      forall b, cper X (cenv_ctx Gamma zeta) (dscons (dend b) dvar) (ceval (tend b x0 x1) (cenv_ctx Gamma zeta) dvar)
        (ceval (tend b b0 b1) (cenv_ren zeta rho') delta').
Proof.
  intros HC E Ew.
  pose proof (crel_cwhd _ _ _ _ _ _ m HC E (fun _ _ => I)) as Hc; rewrite Ew in Hc; destruct Hc as (Gr' & l & Hz).
  split; [exact Gr' |]; exists l; intros zeta.
  pose proof (cereg_cenv_ctx Gamma zeta) as GL; pose proof (cereg_ren zeta _ Gr') as GR.
  split.
  - intros sigma s; apply (cteq_path_line _ _ x0 x1 _ _ _ b0 b1); [apply cereg_shift, GL | apply cereg_shift, GR |].
    exact (cteq_shift _ _ _ _ _ _ _ sigma GL GR (Hz zeta)).
  - intros b; exact (cteq_path_end b _ _ _ _ _ _ _ _ _ _ _ GL GR (Hz zeta)).
Qed.

(** Such a closure unfolds to a path closure at some fuel. *)
Theorem crel_path Gamma T X x0 x1 A rho delta : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TPath X x0 x1) T ->
  exists m A' b0 b1 rho' delta', cwhd m A rho delta = (TPath A' b0 b1, rho', delta') /\ cereg rho' /\
    exists l, forall zeta,
      (forall sigma s, cteq l X (cenv_shift sigma (cenv_ctx Gamma zeta)) (dscons s (dcomp sigma dvar))
        A' (cenv_shift sigma (cenv_ren zeta rho')) (dscons s (dcomp sigma delta'))) /\
      forall b, cper X (cenv_ctx Gamma zeta) (dscons (dend b) dvar) (ceval (tend b x0 x1) (cenv_ctx Gamma zeta) dvar)
        (ceval (tend b b0 b1) (cenv_ren zeta rho') delta').
Proof.
  intros HC E; destruct (crel_ty_id _ _ _ _ _ (crel_ty_conv _ _ _ _ HC E)) as (Gr & l0 & R0 & D0).
  destruct (cwhd_path _ _ _ _ _ _ _ _ _ _ Gr D0) as (m & A' & b0 & b1 & rho' & delta' & Ew & _).
  exists m, A', b0, b1, rho', delta'; split; [exact Ew | exact (crel_path_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Ew)].
Qed.

(** A closure related to a type equal to a path type, unfolded at a
    fuel to a path closure: its line, at the stage that sends its
    dimension to [r], is related to the type's line at [r]. *)
Theorem crel_path_dim Gamma T X x0 x1 A rho delta m A' b0 b1 rho' delta' r : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TPath X x0 x1) T -> cwhd m A rho delta = (TPath A' b0 b1, rho', delta') ->
  crel_ty Gamma (ty_dsubst1 r X) (A', rho', dscons r delta').
Proof.
  intros HC E Ew; destruct (crel_path_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Ew) as (Gr & l & H).
  split; [exact Gr |]; exists l; intros zeta.
  pose proof (cereg_cenv_ctx Gamma zeta) as GL; pose proof (cereg_ren zeta _ Gr) as GR.
  pose proof (proj1 (H zeta) dvar r) as Hl.
  rewrite <- (ty_dsubst_id A'); apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ GL GR)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GL) (cereg_shift _ _ GR) GL GR
    (ceenv_shift_dvar _ GL) _ (ceenv_shift_dvar _ GR) _ Hl).
  - intros [| k]; cbn; [destruct r; reflexivity | reflexivity].
  - intros [| k]; cbn; [reflexivity | apply dsubst_id].
Qed.

(** A closure related to a type equal to a path type, unfolded at a fuel
    to a path closure: its line, moved past a fresh dimension, is related
    there to the type's line. *)
Theorem crel_path_line Gamma T X x0 x1 A rho delta m A' b0 b1 rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TPath X x0 x1) T -> cwhd m A rho delta = (TPath A' b0 b1, rho', delta') ->
  crel_ty (dshift_ctx Gamma) X (A', cenv_shift dshift rho', dscons (dvar 0) (dcomp dshift delta')).
Proof.
  intros HC E Ew; destruct (crel_path_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Ew) as (Gr & l & H).
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as WP; pose proof (wf_ty_wf_ctx _ _ _ WP) as HG.
  pose proof (proj1 (wf_path_inv _ _ _ _ _ WP)) as WX.
  split; [exact (cereg_shift _ _ Gr) |].
  destruct (csem_of_wf _ _ WX) as (_ & lW & Hl); exists (max lW l); intros xi.
  pose proof (cereg_cenv_ctx (dshift_ctx Gamma) xi) as G0.
  pose proof (cereg_shift dshift _ (cereg_cenv_ctx Gamma xi)) as G1.
  pose proof (cereg_shift dshift _ (cereg_ren xi _ Gr)) as G2.
  pose proof (cenv_per_stage dshift _ HG xi) as P; rewrite dctx_dshift in P.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) G0 G1 (csub_per_cenv _ _ _ _ G0 G1 (fun k => k) P)) as D1.
  rewrite !ty_subst_id in D1.
  assert (D3 : cteq l X (cenv_shift dshift (cenv_ctx Gamma xi)) dvar A' (cenv_shift dshift (cenv_ren xi rho'))
    (dscons (dvar 0) (dcomp dshift delta'))).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G2 G1 G2 (fun k => comp_eq_refl _) _ (fun k => comp_eq_refl _)
      (seq_refl _) (proj1 (H xi) dshift (dvar 0))).
    intros [| k]; reflexivity. }
  pose proof (cereg_ren xi _ (cereg_shift dshift _ Gr)) as G3.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 G2 G0 G3 (fun k => comp_eq_refl _) (seq_refl _)
    (ceenv_shift_ren _ _ _) (seq_refl _) _).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G0 G1 G2 (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) D1)
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) D3)).
Qed.

Definition path_ty_of (T : ty) : option (ty * tm * tm) :=
  match T with TPath A a0 a1 => Some (A, a0, a1) | _ => None end.

(** The path type as a head whose parts are its line and ends, and the
    hypotheses of CheckerReadHead.v's section [Head] at it. *)
Definition path_ty (p : ty * tm * tm) : ty := let '(A, a0, a1) := p in TPath A a0 a1.

Lemma path_ty_of_iff T p : path_ty_of T = Some p <-> T = path_ty p.
Proof.
  destruct p as [[A a0] a1], T; cbn; split; intros E; try discriminate; try injection E as -> -> ->; now try injection E.
Qed.

Lemma nbety_path_ty_inv Gamma T q : wf_ty [] Gamma T -> nbety Gamma T (path_ty q) ->
  exists p, ty_eq [] Gamma T (path_ty p).
Proof.
  destruct q as [[NA n0] n1]; intros W R; destruct (nbety_path_inv _ _ _ _ _ W R) as (X & x0 & x1 & E & _).
  exists (X, x0, x1); exact E.
Qed.

Lemma nbety_path_ty_head Gamma T p N : ty_eq [] Gamma T (path_ty p) -> nbety Gamma T N -> exists q, N = path_ty q.
Proof.
  destruct p as [[X x0] x1]; intros E R; destruct (nbety_path_head _ _ _ _ _ _ E R) as (NA & n0 & n1 & -> & _).
  exists (NA, n0, n1); reflexivity.
Qed.

Lemma crel_path_ty Gamma T p A rho delta : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (path_ty p) T ->
  exists m q rho' delta', cwhd m A rho delta = (path_ty q, rho', delta').
Proof.
  destruct p as [[X x0] x1]; intros HC E.
  destruct (crel_path _ _ _ _ _ _ _ _ HC E) as (m & A' & b0 & b1 & rho' & delta' & Ew & _).
  exists m, (A', b0, b1), rho', delta'; exact Ew.
Qed.

Lemma path_ty_dsubst s p : exists q, ty_dsubst s (path_ty p) = path_ty q.
Proof. destruct p as [[A a0] a1]; eexists (_, _, _); reflexivity. Qed.

(** Under no hypotheses, a closure related to a type at a context
    related to closures unfolds at some fuel to a path closure, and
    every type related to it is equal to a path type; or no type related
    to it is (CheckerReadHead.v's [read_head] at path types). *)
Definition read_path D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : ty * tm * tm * cenv * stage | let '(A', b0, b1, rho', delta') := p in
    (exists m, cwhd m A rho delta = (TPath A' b0 b1, rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
      exists X x0 x1, ty_eq [] Gamma T (TPath X x0 x1)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
      forall X x0 x1, ~ ty_eq [] Gamma (TPath X x0 x1) T}.
Proof.
  intros Ex; destruct (read_head _ _ _ path_ty_of_iff nbety_path_ty_inv nbety_path_ty_head crel_path_ty _ _ _ _ Ex)
    as [[[[[[A' b0] b1] rho'] delta'] [Ew Hs]] | Hn];
    [left; exists (A', b0, b1, rho', delta'); split; [exact Ew |] | right].
  - intros Gamma T HG HT; destruct (Hs _ _ HG HT) as ([[X x0] x1] & E); exists X, x0, x1; exact E.
  - intros Gamma T HG HT X x0 x1; exact (Hn _ _ HG HT (X, x0, x1)).
Defined. (* computes: a decider, run by reduction *)

(** Under hypotheses that entail a solved face's equations, a closure
    related to a type is read at the face's unifier: its instance there
    unfolds at a fuel to a path closure, and every type related to the
    instance is equal to a path type; or no type related to the closure
    is equal under the hypotheses to a path type (CheckerReadHead.v's
    [read_head_pointed] at path types). *)
Definition read_path_pointed phi F theta D A rho delta :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  {p : ty * tm * tm * cenv * stage | let '(A', b0, b1, rho', delta') := p in
    (exists m, cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (TPath A' b0 b1, rho', delta')) /\
    forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 ->
      exists X x0 x1, ty_eq [] Gamma0 T0 (TPath X x0 x1)}
  + {forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
      forall X x0 x1, ~ ty_eq phi Gamma (TPath X x0 x1) T}.
Proof.
  intros HF Hs He Ex.
  destruct (read_head_pointed _ _ _ path_ty_of_iff nbety_path_ty_inv nbety_path_ty_head crel_path_ty path_ty_dsubst
    _ _ _ _ _ _ _ HF Hs He Ex) as [[[[[[A' b0] b1] rho'] delta'] [Ew Hp]] | Hn];
    [left; exists (A', b0, b1, rho', delta'); split; [exact Ew |] | right].
  - intros Gamma0 T0 HG HT; destruct (Hp _ _ HG HT) as ([[X x0] x1] & E); exists X, x0, x1; exact E.
  - intros Gamma T HG HT X x0 x1; exact (Hn _ _ HG HT (X, x0, x1)).
Defined. (* computes: a decider, run by reduction *)

(** A closure related to a type equal to a path type, unfolded at a fuel
    to a path closure: the type is equal to a path type whose line at
    every dimension is related to the path closure's line there. *)
Theorem papp_parts D A rho delta Gamma T m A' b0 b1 rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X x0 x1, ty_eq [] Gamma T (TPath X x0 x1)) ->
  cwhd m A rho delta = (TPath A' b0 b1, rho', delta') ->
  exists X x0 x1, ty_eq [] Gamma T (TPath X x0 x1) /\
    forall r, ty_of [] Gamma (A', rho', dscons r delta') (ty_dsubst1 r X).
Proof.
  intros _ (_ & HT) (X & x0 & x1 & E) Ew; exists X, x0, x1; split; [exact E |]; intros r.
  pose proof (proj1 (wf_path_inv _ _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E)))) as WX.
  split; [exact (wf_ty_dsubst1 _ _ _ r WX) |].
  exact (crel_ty_cof_nil _ _ _ (crel_path_dim _ _ _ _ _ _ _ _ _ _ _ _ _ _ r (crel_ty_of_cof_nil _ _ _ HT)
    (TE_sym _ _ _ _ E) Ew)).
Qed.

(** The path type of booleans from [true] to [true]. *)
Lemma wf_path_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma (TPath TBool ttrue ttrue).
Proof. intros HG; apply W_path; [apply W_bool, wf_ctx_dshift, HG | |]; apply T_true, HG. Qed.

(** * Examples *)

(** The path type of booleans from [true] to [true], read at the
    closures of the empty context, has its line at every dimension
    related to the booleans. *)
Example crel_path_dim_bool r : crel_ty [] TBool (TBool, senv [] (fun k => k), dscons r dvar).
Proof.
  pose proof (wf_path_bool _ _ (C_nil [])) as W.
  exact (crel_path_dim [] _ TBool ttrue ttrue _ _ _ 0 TBool ttrue ttrue _ _ r
    (crel_ty_wf _ _ _ W (crel_ctx_clo _ (C_nil _))) (TE_refl _ _ _ W) eq_refl).
Qed.

(** A valid path type, read at the closures of a valid context,
    unfolds to itself, so its line is related to its own line at the
    identity stage and the first dimension, under every renaming. *)
Example crel_path_wf Gamma X x0 x1 : wf_ctx [] Gamma -> wf_ty [] Gamma (TPath X x0 x1) ->
  exists l, forall zeta, cteq l X (cenv_shift dvar (cenv_ctx Gamma zeta)) (dscons (dvar 0) (dcomp dvar dvar))
    X (cenv_shift dvar (cenv_ren zeta (senv (ctx_clo Gamma) (fun k => k)))) (dscons (dvar 0) (dcomp dvar dvar)).
Proof.
  intros HG HT.
  destruct (crel_path _ _ X x0 x1 _ _ _ (crel_ty_wf _ _ _ HT (crel_ctx_clo _ HG)) (TE_refl _ _ _ HT))
    as (m & A' & b0 & b1 & rho' & delta' & Ew & _ & l & H).
  cbn [cwhd] in Ew; injection Ew as <- <- <- <- <-.
  exists l; intros zeta; exact (proj1 (H zeta) dvar (dvar 0)).
Qed.
