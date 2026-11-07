(** The head of a closure read as a path type under no cofibration
    hypotheses, for C4's checker. A closure related to a type equal to
    a path type unfolds to a path closure whose line is related to the
    type's line at every stage and dimension, and whose ends are related
    to its ends, at every fuel at which it unfolds to one
    ([crel_path_at]); its line at the stage that sends its dimension to
    [r] is related to the type's line at [r] ([crel_path_dim]), and its
    line moved past a fresh dimension to the type's line there
    ([crel_path_line]). A closure related to a type reads back, at some
    fuel, to the type's normal type (CheckerConv.v): when that is a path
    type, every type related to the closure is equal to a path type
    (HeadInversion.v), and a search over fuels finds one at which the
    closure unfolds to a path closure; otherwise no type related to the
    closure is equal to one ([read_path]); under hypotheses that entail
    the equations of a face that unification solves, the closure's
    instance at the face's unifier is read so ([read_path_pointed],
    CheckerPointed.v). Part (e3d3c4a) of C4's Dec
    (docs/plans/c4-dec.md), with CheckerParts.v's former section on the
    parts of a path type (part (e3d1c)), [crel_path_line] of part
    (e3d3c4b) and [read_path_pointed] of part (e3d3c4c1).

    Source: Written here, for C4's model, from NbeSemPath.v's
    [cteq_path_line] and [cteq_path_end], CheckerPointed.v's
    [crel_ty_at] for the line moved past a dimension, and after
    CheckerFormer.v's [read_former] and [read_former_pointed], which read
    a former's head so.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbeSemComplete GluingEnvStage GluingEnvModel NbeUnatOfTeq NbePathEnds
  NbeSemPath Presupposition HeadInversion CheckerCtx CheckerHead CheckerParts CheckerConv CheckerConvFaces
  CheckerCtxCof CheckerCases CheckerPointed.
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

Lemma path_ty_of_iff T A a0 a1 : path_ty_of T = Some (A, a0, a1) <-> T = TPath A a0 a1.
Proof. destruct T; cbn; split; intros E; try discriminate; try injection E as -> -> ->; now try injection E. Qed.

(** The parts of a closure with a path type at its head. *)
Definition path_of (C : clo) : option (ty * tm * tm * cenv * stage) :=
  let '(A, rho, delta) := C in
  match path_ty_of A with Some (A1, b0, b1) => Some (A1, b0, b1, rho, delta) | None => None end.

Lemma path_of_some C A b0 b1 rho delta : path_of C = Some (A, b0, b1, rho, delta) -> C = (TPath A b0 b1, rho, delta).
Proof.
  destruct C as [[A0 r] d]; cbn; destruct (path_ty_of A0) as [[[A1 c0] c1] |] eqn:E; [| discriminate].
  intros Ee; injection Ee as -> -> -> -> ->; rewrite (proj1 (path_ty_of_iff _ _ _ _) E); reflexivity.
Qed.

(** Under no hypotheses, a closure related to a type at a context
    related to closures unfolds at some fuel to a path closure, and
    every type related to it is equal to a path type; or no type related
    to it is. *)
Definition read_path D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : ty * tm * tm * cenv * stage | let '(A', b0, b1, rho', delta') := p in
    (exists m, cwhd m A rho delta = (TPath A' b0 b1, rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
      exists X x0 x1, ty_eq [] Gamma T (TPath X x0 x1)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
      forall X x0 x1, ~ ty_eq [] Gamma (TPath X x0 x1) T}.
Proof.
  intros Ex.
  assert (Hr : exists m N, clo_read m (A, rho, delta) = Some N)
    by (destruct Ex as (Gamma & T & _ & _ & HT); exact (proj2 (crel_ty_reads _ _ _ (crel_ty_of_cof_nil _ _ _ HT)))).
  destruct (fuel_search _ Hr) as [N HN].
  destruct (path_ty_of N) as [[[NA n0] n1] |] eqn:EN;
    [| right; intros Gamma T _ (_ & HT) X x0 x1 E;
       destruct (nbety_path_head _ _ _ _ _ _ (TE_sym _ _ _ _ E) (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN))
         as (NA & n0 & n1 & -> & _);
       discriminate].
  rewrite (proj1 (path_ty_of_iff _ _ _ _) EN) in HN.
  assert (Hs : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
    exists X x0 x1, ty_eq [] Gamma T (TPath X x0 x1)).
  { intros Gamma T _ (WT & HT).
    destruct (nbety_path_inv _ _ _ _ _ WT (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN))
      as (X & x0 & x1 & E & _).
    exists X, x0, x1; exact E. }
  assert (Exh : exists m v, path_of (cwhd m A rho delta) = Some v).
  { destruct Ex as (Gamma & T & HG & HT); destruct (Hs _ _ HG HT) as (X & x0 & x1 & E).
    destruct (crel_path _ _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT)) (TE_sym _ _ _ _ E))
      as (m & A' & b0 & b1 & rho' & delta' & Ew & _).
    exists m, (A', b0, b1, rho', delta'); rewrite Ew; reflexivity. }
  destruct (fuel_search _ Exh) as [[[[[A' b0] b1] rho'] delta'] Hh]; left; exists (A', b0, b1, rho', delta').
  split; [| exact Hs].
  destruct Hh as (m & Hm); exists m; exact (path_of_some _ _ _ _ _ _ Hm).
Defined. (* computes: a decider, run by reduction *)

(** Under hypotheses that entail a solved face's equations, a closure
    related to a type is read at the face's unifier: its instance there
    unfolds at a fuel to a path closure, and every type related to the
    instance is equal to a path type; or no type related to the closure
    is equal under the hypotheses to a path type. *)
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
  assert (Ex0 : exists Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 /\
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0).
  { destruct Ex as (Gamma & T & HG & HT); exists (dctx theta Gamma), (ty_dsubst theta T).
    exact (conj (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT)). }
  destruct (read_path _ _ _ _ Ex0) as [p | Hn]; [left; exact p | right].
  intros Gamma T HG HT X x0 x1 E; pose proof (ty_eq_inst _ _ _ _ _ E (pointed_sat _ _ _ HF Hs)) as E0.
  exact (Hn _ _ (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT) _ _ _ E0).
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
