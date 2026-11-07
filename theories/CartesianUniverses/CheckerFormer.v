(** The head of a closure read under no cofibration hypotheses, for
    C4's checker, once for every type former with a domain and a
    family. A closure related to a type reads back, at some fuel, to
    the type's normal type (CheckerConv.v). When the normal type has
    the former at its head, every type related to the closure is equal
    to one with the former at its head (HeadInversion.v), and a search
    over fuels finds one at which the closure unfolds to such a closure
    (CheckerParts.v); otherwise no type related to the closure is equal
    to one ([read_former]). Under hypotheses that entail the equations
    of a face that unification solves, the closure's instance at the
    face's unifier is read so, and when it is not the former, no type
    related to the closure is equal under the hypotheses to one with
    the former at its head (CheckerPointed.v, [read_former_pointed]).
    Their instances at Π and Σ are the heads read by the cases of λ,
    pairs, applications and projections ([read_pi], [read_sigma] and
    their [_pointed] forms). The
    domain and family of a closure unfolded to a former are related to
    the parts of a type equal to one, the family at the value of each
    term of the domain ([former_parts]), for the cases of pairs,
    applications and projections; and under hypotheses that entail the
    equations of a face that unification solves, when the closure's
    instance at the face's unifier unfolds to the former, the parts it
    gives are related face by face under the hypotheses, the family at
    the value of a term's instance at the unifier
    ([former_parts_pointed], CheckerPointed.v).

    Source: Written here, for C4's model, after CheckerParts.v's
    section [Former], which states the parts of a closure unfolded to
    a former once for Π and Σ, and the steps that CheckerLam.v's case
    of λ and CheckerPair.v's case of pairs took each at its former, the
    latter's [pair_parts] and [pair_parts_pointed] stated here for
    every former.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel GluingParts Presupposition HeadInversion
  CheckerCtx CheckerHead CheckerParts CheckerFamily CheckerConv CheckerCtxCof CheckerConvFaces CheckerCases
  CheckerPointed.
Import ListNotations.

(** * A former's head *)

Section Former.

(** A type former with a domain and a family, recognized at the head
    of a type, whose types are read back to types with it at their
    head, and to whose types a closure equal to one unfolds. *)
Variable K : ty -> ty -> ty.
Variable K_of : ty -> option (ty * ty).
Hypothesis HKof : forall T A B, K_of T = Some (A, B) <-> T = K A B.
Hypothesis Hinv : forall Gamma T NA NB, wf_ty [] Gamma T -> nbety Gamma T (K NA NB) ->
  exists A B, ty_eq [] Gamma T (K A B) /\ nbety Gamma A NA /\ nbety (A :: Gamma) B NB.
Hypothesis Hhead : forall Gamma T A B N, ty_eq [] Gamma T (K A B) -> nbety Gamma T N ->
  exists NA NB, N = K NA NB /\ nbety Gamma A NA /\ nbety (A :: Gamma) B NB.
Hypothesis Hcrel : forall Gamma T X Y A rho delta, crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (K X Y) T ->
  exists m A' B' rho' delta', cwhd m A rho delta = (K A' B', rho', delta') /\
    crel_ty Gamma X (A', rho', delta') /\
    crel_ty (X :: Gamma) Y (B', ccons (cvar0 A' rho' delta') (cenv_ren S rho'), delta').

(** A type whose normal type does not have the former at its head is
    equal to no type that has it. *)
Lemma nbety_not_former Gamma T N : nbety Gamma T N -> (forall NA NB, N <> K NA NB) ->
  forall A B, ~ ty_eq [] Gamma (K A B) T.
Proof.
  intros R HN A B E; destruct (Hhead _ _ _ _ _ (TE_sym _ _ _ _ E) R) as (NA & NB & -> & _).
  exact (HN _ _ eq_refl).
Qed.

(** The parts of a closure with the former at its head. *)
Definition former_of (C : clo) : option (ty * ty * cenv * stage) :=
  let '(A, rho, delta) := C in
  match K_of A with Some (A1, B1) => Some (A1, B1, rho, delta) | None => None end.

Lemma former_of_some C A B rho delta : former_of C = Some (A, B, rho, delta) -> C = (K A B, rho, delta).
Proof.
  destruct C as [[A0 r] d]; cbn; destruct (K_of A0) as [[A1 B1] |] eqn:E; [| discriminate].
  intros Ee; injection Ee as -> -> -> ->; rewrite (proj1 (HKof _ _ _) E); reflexivity.
Qed.

(** Under no hypotheses, a closure related to a type at a context
    related to closures unfolds at some fuel to a closure with the
    former at its head, and every type related to it is equal to one
    with the former at its head; or no type related to it is. *)
Definition read_former D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : ty * ty * cenv * stage | let '(A', B', rho', delta') := p in
    (exists m, cwhd m A rho delta = (K A' B', rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> exists X Y, ty_eq [] Gamma T (K X Y)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> forall X Y, ~ ty_eq [] Gamma (K X Y) T}.
Proof.
  intros Ex.
  assert (Hr : exists m N, clo_read m (A, rho, delta) = Some N)
    by (destruct Ex as (Gamma & T & _ & _ & HT); exact (proj2 (crel_ty_reads _ _ _ (crel_ty_of_cof_nil _ _ _ HT)))).
  destruct (fuel_search _ Hr) as [N HN].
  destruct (K_of N) as [[NA NB] |] eqn:EN;
    [| right; intros Gamma T _ (_ & HT); apply (nbety_not_former _ _ _ (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN));
       intros NA NB ->; rewrite (proj2 (HKof _ _ _) eq_refl) in EN; discriminate].
  rewrite (proj1 (HKof _ _ _) EN) in HN.
  assert (Hs : forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T ->
    exists X Y, ty_eq [] Gamma T (K X Y)).
  { intros Gamma T _ (WT & HT).
    destruct (Hinv _ _ _ _ WT (crel_nbety _ _ _ _ (crel_ty_of_cof_nil _ _ _ HT) HN)) as (X & Y & E & _).
    exists X, Y; exact E. }
  assert (Exh : exists m v, former_of (cwhd m A rho delta) = Some v).
  { destruct Ex as (Gamma & T & HG & HT); destruct (Hs _ _ HG HT) as (X & Y & E).
    destruct (Hcrel _ _ _ _ _ _ _ (crel_ty_of_cof_nil _ _ _ (proj2 HT)) (TE_sym _ _ _ _ E))
      as (m & A' & B' & rho' & delta' & Ew & _).
    exists m, (A', B', rho', delta'); rewrite Ew; cbn; rewrite (proj2 (HKof _ _ _) eq_refl); reflexivity. }
  destruct (fuel_search _ Exh) as [[[[A' B'] rho'] delta'] Hh]; left; exists (A', B', rho', delta'); split; [| exact Hs].
  destruct Hh as (m & Hm); exists m; exact (former_of_some _ _ _ _ _ Hm).
Defined. (* computes: a decider, run by reduction *)

(** A former whose instances at a stage are instances of the former. *)
Hypothesis HKd : forall s A B, ty_dsubst s (K A B) = K (ty_dsubst s A) (ty_dsubst s B).

(** Under hypotheses that entail a solved face's equations, a closure
    related to a type is read at the face's unifier: its instance there
    unfolds at a fuel to a closure with the former at its head, and
    every type related to the instance is equal to one with the former
    at its head; or no type related to the closure is equal under the
    hypotheses to one that has it. *)
Definition read_former_pointed phi F theta D A rho delta :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  (exists Gamma T, ctx_of phi D Gamma /\ ty_of phi Gamma (A, rho, delta) T) ->
  {p : ty * ty * cenv * stage | let '(A', B', rho', delta') := p in
    (exists m, cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (K A' B', rho', delta')) /\
    forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
      ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X Y, ty_eq [] Gamma0 T0 (K X Y)}
  + {forall Gamma T, ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T -> forall X Y, ~ ty_eq phi Gamma (K X Y) T}.
Proof.
  intros HF Hs He Ex.
  assert (Ex0 : exists Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 /\
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0).
  { destruct Ex as (Gamma & T & HG & HT); exists (dctx theta Gamma), (ty_dsubst theta T).
    exact (conj (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT)). }
  destruct (read_former _ _ _ _ Ex0) as [p | Hn]; [left; exact p | right].
  intros Gamma T HG HT X Y E; pose proof (ty_eq_inst _ _ _ _ _ E (pointed_sat _ _ _ HF Hs)) as E0.
  rewrite HKd in E0; exact (Hn _ _ (ctx_of_pointed _ _ _ HF Hs He _ _ HG) (ty_of_pointed _ _ _ HF Hs _ _ _ HT) _ _ E0).
Defined. (* computes: a decider, run by reduction *)

End Former.

(** * The parts of a former, for the checker *)

Section Parts.

(** A former as in CheckerParts.v's section [Former], whose valid types
    have valid parts and whose instances at a stage are instances of
    the former. *)
Variable K : ty -> ty -> ty.
Hypothesis HK : forall A B rho delta, lhead (K A B) rho delta.
Hypothesis Hp : forall l A B rho delta A1 B1 rho1 delta1, cereg rho -> cereg rho1 ->
  cteq l (K A B) rho delta (K A1 B1) rho1 delta1 ->
  cteq l A rho delta A1 rho1 delta1 /\
  forall a a', cper A rho delta a a' -> cteq l B (ccons a rho) delta B1 (ccons a' rho1) delta1.
Hypothesis HI : forall phi Gamma A B, wf_ty phi Gamma (K A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
Hypothesis HKd : forall s A B, ty_dsubst s (K A B) = K (ty_dsubst s A) (ty_dsubst s B).

(** Under no hypotheses, from a closure unfolded at a fuel to some
    [K A' B'], a type related to it and equal to [K X Y] has its domain
    related to the closure's domain, and its family at each term of [X]
    related to the closure's family at that term's value in the
    environment of the context's closures. *)
Theorem former_parts D A rho delta Gamma T m A' B' rho' delta' :
  ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> (exists X Y, ty_eq [] Gamma T (K X Y)) ->
  cwhd m A rho delta = (K A' B', rho', delta') ->
  exists X Y, ty_eq [] Gamma T (K X Y) /\ ty_of [] Gamma (A', rho', delta') X /\
    forall u, has_ty [] Gamma u X ->
      ty_of [] Gamma (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta') (ty_subst1 u Y).
Proof.
  intros (HG & HD) (WT & HT) (X & Y & E) Ew; exists X, Y; split; [exact E |].
  pose proof (crel_ty_of_cof_nil _ _ _ HT) as HC.
  destruct (HI _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
  split; [split; [exact WX |] |].
  - exact (crel_ty_cof_nil _ _ _ (proj1 (crel_former_at K HK Hp _ _ _ _ _ _ _ _ _ _ _ _ HC (TE_sym _ _ _ _ E) Ew))).
  - intros u Hu; split; [exact (wf_ty_subst1 _ _ _ _ _ HG WY Hu) |].
    exact (crel_ty_cof_nil _ _ _ (crel_former_fst K HK Hp (fun Gamma0 A0 B0 W => proj2 (HI _ Gamma0 A0 B0 W))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_of_cof_nil _ _ HD) HC (TE_sym _ _ _ _ E) Ew Hu)).
Qed.

(** Under hypotheses that entail a solved face's equations, from a
    closure unfolded at a fuel to some [K A' B'] from the instance at
    the face's unifier, every type related to the instance being equal
    to one with the former at its head: the type is equal under the
    hypotheses to some [K X Y] whose domain is related to the closure's
    domain, and whose family at each term of the domain is equal to its
    instance at the term's instance at the unifier, to which the
    closure's family is related at that instance's value in the
    environment of the context's closures there. *)
Theorem former_parts_pointed phi F theta D A rho delta Gamma T m A' B' rho' delta' :
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  ctx_of phi D Gamma -> ty_of phi Gamma (A, rho, delta) T ->
  (forall Gamma0 T0, ctx_of [] (map (clo_at theta) D) Gamma0 ->
    ty_of [] Gamma0 (A, cenv_shift theta rho, dcomp theta delta) T0 -> exists X Y, ty_eq [] Gamma0 T0 (K X Y)) ->
  cwhd m A (cenv_shift theta rho) (dcomp theta delta) = (K A' B', rho', delta') ->
  exists X Y, ty_eq phi Gamma T (K X Y) /\ ty_of phi Gamma (A', rho', delta') X /\
    forall u, has_ty phi Gamma u X -> ty_eq phi Gamma (ty_subst1 u Y) (ty_subst1 (tm_dsubst theta u) Y) /\
      ty_of phi Gamma (B', ccons (ceval (tm_dsubst theta u) (senv (map (clo_at theta) D) (fun k => k)) dvar) rho',
        delta') (ty_subst1 (tm_dsubst theta u) Y).
Proof.
  intros HF Hs He HG HT HKh Ew; pose proof (pointed_unifier _ _ _ HF Hs He) as Hun.
  pose proof (ctx_of_pointed _ _ _ HF Hs He _ _ HG) as HG0; pose proof (ty_of_pointed _ _ _ HF Hs _ _ _ HT) as HT0.
  destruct (HKh _ _ HG0 HT0) as (X0 & Y0 & E0).
  pose proof (ty_eq_inst _ _ _ _ theta E0 (Instances.sat_nil theta)) as E; rewrite HKd in E.
  rewrite (dctx_pointed _ _ Hs), (ty_dsubst_pointed _ _ Hs) in E.
  set (X := ty_dsubst theta X0) in E; set (Y := ty_dsubst theta Y0) in E; exists X, Y.
  destruct (HI _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ E))) as [WX WY].
  pose proof (crel_ty_of_cof_nil _ _ _ (proj2 HT0)) as HC.
  pose proof (proj1 (crel_former_at K HK Hp _ _ _ _ _ _ _ _ _ _ _ _ HC (TE_sym _ _ _ _ E) Ew)) as HX.
  destruct (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (A', rho', delta') (proj1 HX) (proj1 HG) WX HX) as [WX' HX'].
  pose proof (TE_trans _ _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (proj1 HT) Hun) (ty_eq_unifier _ _ _ _ _ Hun (proj1 HG) E))
    as ET.
  split; [exact ET |]; split; [exact (conj WX' HX') |]; intros u Hu.
  pose proof (has_ty_inst _ _ _ _ _ Hu (pointed_sat _ _ _ HF Hs)) as Hu0.
  unfold X in Hu0; rewrite (ty_dsubst_pointed _ _ Hs) in Hu0; fold X in Hu0; split.
  - destruct (HI _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ ET))) as [_ WY'].
    exact (ty_eq_subst1_arg _ _ _ _ _ _ (proj1 HG) WY' Hu (proj1 (proj2 (proj2 judg_dsubst_conv)) _ _ _ _ Hu _ Hun)).
  - pose proof (crel_former_fst K HK Hp (fun Gamma0 A0 B0 W => proj2 (HI _ Gamma0 A0 B0 W))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crel_ctx_of_cof_nil _ _ (proj2 HG0)) HC (TE_sym _ _ _ _ E) Ew Hu0) as Hf.
    exact (crel_ty_cof_unifier _ _ _ HF Hs He _ _ (B', _, _) (proj1 Hf) (proj1 HG)
      (wf_ty_subst1 _ _ _ _ _ (proj1 HG0) WY Hu0) Hf).
Qed.

End Parts.

(** * Π and Σ *)

Definition pi_ty_of (T : ty) : option (ty * ty) := match T with TPi A B => Some (A, B) | _ => None end.

Lemma pi_ty_of_iff T A B : pi_ty_of T = Some (A, B) <-> T = TPi A B.
Proof. destruct T; cbn; split; intros E; try discriminate; injection E as -> ->; reflexivity. Qed.

Definition sigma_ty_of (T : ty) : option (ty * ty) := match T with TSigma A B => Some (A, B) | _ => None end.

Lemma sigma_ty_of_iff T A B : sigma_ty_of T = Some (A, B) <-> T = TSigma A B.
Proof. destruct T; cbn; split; intros E; try discriminate; injection E as -> ->; reflexivity. Qed.

(** The head of a closure read at Π, and at Σ. *)
Definition read_pi := read_former TPi pi_ty_of pi_ty_of_iff nbety_pi_inv nbety_pi_head crel_pi.

Definition read_sigma := read_former TSigma sigma_ty_of sigma_ty_of_iff nbety_sigma_inv nbety_sigma_head crel_sigma.

(** The same, at the unifier of a face that hypotheses entail. *)
Definition read_pi_pointed :=
  read_former_pointed TPi pi_ty_of pi_ty_of_iff nbety_pi_inv nbety_pi_head crel_pi (fun _ _ _ => eq_refl).

Definition read_sigma_pointed :=
  read_former_pointed TSigma sigma_ty_of sigma_ty_of_iff nbety_sigma_inv nbety_sigma_head crel_sigma
    (fun _ _ _ => eq_refl).

(** * Examples *)

(** The booleans read back to themselves, so they are equal to no Π
    type and no Σ type. *)
Example bool_not_pi A B : ~ ty_eq [] [] (TPi A B) TBool.
Proof. apply (nbety_not_former TPi nbety_pi_head _ _ TBool); [exists 1; reflexivity | intros ? ? ?; discriminate]. Qed.

Example bool_not_sigma A B : ~ ty_eq [] [] (TSigma A B) TBool.
Proof.
  apply (nbety_not_former TSigma nbety_sigma_head _ _ TBool); [exists 1; reflexivity | intros ? ? ?; discriminate].
Qed.
