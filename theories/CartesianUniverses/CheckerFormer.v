(** The head of a closure read under no cofibration hypotheses, for
    C4's checker, once for every type former with a domain and a
    family. A closure related to a type reads back, at some fuel, to
    the type's normal type (CheckerConv.v). When the normal type has
    the former at its head, every type related to the closure is equal
    to one with the former at its head (HeadInversion.v), and a search
    over fuels finds one at which the closure unfolds to such a closure
    (CheckerParts.v); otherwise no type related to the closure is equal
    to one ([read_former]). Its instances at Π and Σ are the heads
    read by the cases of λ and pairs ([read_pi], [read_sigma]).

    Source: Written here, for C4's model, after CheckerParts.v's
    section [Former], which states the parts of a closure unfolded to
    a former once for Π and Σ, and the steps that CheckerLam.v's case
    of λ and CheckerPair.v's case of pairs took each at its former.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import GluingParts HeadInversion CheckerCtx CheckerHead
  CheckerParts CheckerConv CheckerCtxCof CheckerCases.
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

End Former.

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

(** * Examples *)

(** The booleans read back to themselves, so they are equal to no Π
    type and no Σ type. *)
Example bool_not_pi A B : ~ ty_eq [] [] (TPi A B) TBool.
Proof. apply (nbety_not_former TPi nbety_pi_head _ _ TBool); [exists 1; reflexivity | intros ? ? ?; discriminate]. Qed.

Example bool_not_sigma A B : ~ ty_eq [] [] (TSigma A B) TBool.
Proof.
  apply (nbety_not_former TSigma nbety_sigma_head _ _ TBool); [exists 1; reflexivity | intros ? ? ?; discriminate].
Qed.
