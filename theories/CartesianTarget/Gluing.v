(** A Kripke gluing relation between C5's terms, judged under no
    cofibration hypotheses, and the computations of their evaluation
    (Computations.v), toward the soundness of normalization by
    evaluation. As the completeness model's [teq_] (NbePer.v) it is an
    inductive family over a type closure [(A, ρ, δ)], with the relations
    it defines as indices: [glu_ l G A ρ δ P E] says that at the closure
    a type [T] is glued when [P Γ T], and a term [u] of type [T] is glued
    to the computation [c] when [E Γ T u c], each at the identity stage.
    [gl] and [gty] ask them at every stage. Each clause holds [tyof]: the
    closure reads as a normal type that the type is related to (NfOf.v)
    and that it reads as in the environment of its context ([nbety]).
    Here: the relations, and the levels of the universes. Part (n5d2) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's Gluing.v (CartesianUniverses),
    whose clauses follow McTT,
    theories/Core/Soundness/LogicalRelation/Definitions.v at commit
    2643df3 (MIT), with its departures from McTT (a closure is a
    computation, a family is asked only at arguments of the completeness
    model, a type former's clause holds its parts at every later stage).
    Departures from C4's: clauses at C5's new types, in the completeness
    model's order (GluingClauses.v). The natural numbers, the empty type
    and unit are glued as [bool] is, a computation reading normal forms of
    the term; at the natural numbers the predecessor of a numeral is its
    own normal form, so no clause by induction on numerals is needed, as
    McTT's [glu_nat] has. Sums and identity types hold their parts' glued
    relations at every renaming and stage, as [teq_sum] and [teq_id] do,
    an identity type's both at its type and at its path type.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingClauses.
Import ListNotations.

(** * The family *)

Inductive glu_ (l : nat) (G : nat -> ty -> cenv -> stage -> gtype)
  : ty -> cenv -> stage -> gtype -> gterm -> Prop :=
| glu_bool rho delta P E :
    gty_same P (tyof TBool rho delta) ->
    gtm_same E (fun Gamma T u c => gbase TBool rho delta Gamma T u c /\
      gnf Gamma TBool u c) ->
    glu_ l G TBool rho delta P E
| glu_s1 rho delta P E :
    gty_same P (tyof TS1 rho delta) ->
    gtm_same E (fun Gamma T u c => gbase TS1 rho delta Gamma T u c /\
      gs1 Gamma u c) ->
    glu_ l G TS1 rho delta P E
| glu_nat rho delta P E :
    gty_same P (tyof TNat rho delta) ->
    gtm_same E (fun Gamma T u c => gbase TNat rho delta Gamma T u c /\
      gnf Gamma TNat u c) ->
    glu_ l G TNat rho delta P E
| glu_empty rho delta P E :
    gty_same P (tyof TEmpty rho delta) ->
    gtm_same E (fun Gamma T u c => gbase TEmpty rho delta Gamma T u c /\
      gnf Gamma TEmpty u c) ->
    glu_ l G TEmpty rho delta P E
| glu_unit rho delta P E :
    gty_same P (tyof TUnit rho delta) ->
    gtm_same E (fun Gamma T u c => gbase TUnit rho delta Gamma T u c /\
      gnf Gamma TUnit u c) ->
    glu_ l G TUnit rho delta P E
| glu_univ j rho delta P E :
    j < l -> gty_same P (tyof (TU j) rho delta) -> gtm_same E (guniv_tm G j rho delta) ->
    glu_ l G (TU j) rho delta P E
| glu_pi A B rho delta (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm) P E :
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) ->
    (forall xi sigma x, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         (PB xi sigma x) (EB xi sigma x)) ->
    gty_same P (gpair_ty TPi A rho delta PA EA PB (TPi A B)) ->
    gtm_same E (gpi_tm A B rho delta PA EA PB EB) ->
    glu_ l G (TPi A B) rho delta P E
| glu_sigma A B rho delta (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> comp -> gtype) (EB : (nat -> nat) -> stage -> comp -> gterm) P E :
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) ->
    (forall xi sigma x, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
         (PB xi sigma x) (EB xi sigma x)) ->
    gty_same P (gpair_ty TSigma A rho delta PA EA PB (TSigma A B)) ->
    gtm_same E (gsigma_tm A B rho delta PA EA PB EB) ->
    glu_ l G (TSigma A B) rho delta P E
| glu_path A a0 a1 rho delta (PA : stage -> dim -> gtype) (EA : stage -> dim -> gterm) P E :
    (forall sigma r, glu_ l G A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
                       (PA sigma r) (EA sigma r)) ->
    gty_same P (gpath_ty A a0 a1 rho delta PA EA) ->
    gtm_same E (gpath_tm A a0 a1 rho delta PA EA) ->
    glu_ l G (TPath A a0 a1) rho delta P E
| glu_sum A B rho delta (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PB : (nat -> nat) -> stage -> gtype) (EB : (nat -> nat) -> stage -> gterm) P E :
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) ->
    (forall xi sigma, glu_ l G B (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PB xi sigma) (EB xi sigma)) ->
    gty_same P (gsum_ty A B rho delta PA PB) ->
    gtm_same E (gsum_tm A B rho delta PA EA PB EB) ->
    glu_ l G (TSum A B) rho delta P E
| glu_id A a0 a1 rho delta (PA : (nat -> nat) -> stage -> gtype) (EA : (nat -> nat) -> stage -> gterm)
    (PP : (nat -> nat) -> stage -> gtype) (EP : (nat -> nat) -> stage -> gterm) P E :
    (forall xi sigma, glu_ l G A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
                        (PA xi sigma) (EA xi sigma)) ->
    (forall xi sigma, glu_ l G (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift sigma rho))
                        (dcomp sigma delta) (PP xi sigma) (EP xi sigma)) ->
    gty_same P (gid_ty A a0 a1 rho delta PA EA PP) ->
    gtm_same E (gid_tm A a0 a1 rho delta PA EA PP EP) ->
    glu_ l G (TId A a0 a1) rho delta P E
| glu_glue a T f B rho delta (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype) (ET : stage -> gterm)
    (PF : stage -> gtype) (EF : stage -> gterm) P E :
    decide [] (csubst delta a) = false ->
    (forall sigma, glu_ l G B (cenv_shift sigma rho) (dcomp sigma delta) (PB sigma) (EB sigma)) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
       glu_ l G T (cenv_shift sigma rho) (dcomp sigma delta) (PT sigma) (ET sigma)) ->
    (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
       glu_ l G (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta) (PF sigma) (EF sigma)) ->
    gty_same P (gglue_ty a T f B rho delta PB PT EF) ->
    gtm_same E (gglue_tm a T f B rho delta PB EB PT EF) ->
    glu_ l G (TGlue a T f B) rho delta P E
| glu_glue_on a T f B rho delta P E :
    decide [] (csubst delta a) = true -> glu_ l G T rho delta P E ->
    glu_ l G (TGlue a T f B) rho delta P E
| glu_el t rho delta A1 delta1 P E :
    ccode (ceval t rho delta) dvar A1 delta1 ->
    glu_ l G A1 (ccode_env (ceval t rho delta) dvar) delta1 P E ->
    glu_ l G (TEl t) rho delta P E
| glu_ne t rho delta e P E :
    ccne (ceval t rho delta) dvar e ->
    gty_same P (tyof (TEl t) rho delta) ->
    gtm_same E (fun Gamma T u c => gbase (TEl t) rho delta Gamma T u c /\
      gnf Gamma T u c) ->
    glu_ l G (TEl t) rho delta P E.

(** * The levels *)

(** [gels l j]: the glued types of a closure at the universe [TU j], for
    [j] below [l], as [uels]. *)
Fixpoint gels (l : nat) : nat -> ty -> cenv -> stage -> gtype :=
  match l with
  | 0 => fun _ _ _ _ _ _ => False
  | S l' => fun j A rho delta Gamma T =>
      if Nat.eqb j l'
      then exists P E, glu_ l' (gels l') A rho delta P E /\ P Gamma T
      else gels l' j A rho delta Gamma T
  end.

Definition glu (l : nat) : ty -> cenv -> stage -> gtype -> gterm -> Prop := glu_ l (gels l).

(** A type glued to the closure, and a term of it glued to a computation,
    at every stage. *)
Definition gty (l : nat) (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty) : Prop :=
  forall sigma, exists P E, glu l A (cenv_shift sigma rho) (dcomp sigma delta) P E /\
    P (dctx sigma Gamma) (ty_dsubst sigma T).

Definition gl (l : nat) (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty)
    (u : tm) (c : comp) : Prop :=
  forall sigma, exists P E, glu l A (cenv_shift sigma rho) (dcomp sigma delta) P E /\
    E (dctx sigma Gamma) (ty_dsubst sigma T) (tm_dsubst sigma u) (comp_shift sigma c).

(** * Examples *)

(** At [bool], [true] is glued to a computation that reads as it. *)
Example gl_true l : gl l TBool (fun _ _ _ => RBot) dvar [] TBool ttrue (fun _ _ => RNf ttrue).
Proof.
  intros sigma; exists (tyof TBool (cenv_shift sigma (fun _ _ _ => RBot)) (dcomp sigma dvar)).
  eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |]; cbn.
  split; [split; [| split] | ].
  - split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
  - apply T_true, C_nil.
  - exists TBool; split; [exists 1; reflexivity | split; [apply nt_bool, C_nil | exists 1; reflexivity]].
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-; exact nf_of_true.
Qed.

(** The type [bool] is glued to its own closure. *)
Example gty_bool l : gty l TBool (fun _ _ _ => RBot) dvar [] TBool.
Proof.
  intros sigma; exists (tyof TBool (cenv_shift sigma (fun _ _ _ => RBot)) (dcomp sigma dvar)).
  eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |]; cbn.
  exists TBool; split; [exists 1; reflexivity | split; [apply nt_bool, C_nil | exists 1; reflexivity]].
Qed.

(** At the natural numbers, [zero] is glued to a computation that reads
    as it. *)
Example gl_zero l : gl l TNat (fun _ _ _ => RBot) dvar [] TNat tzero (fun _ _ => RNf tzero).
Proof.
  intros sigma; exists (tyof TNat (cenv_shift sigma (fun _ _ _ => RBot)) (dcomp sigma dvar)).
  eexists; split; [apply glu_nat; [apply gty_same_refl | apply gtm_same_refl] |]; cbn.
  split; [split; [| split] | ].
  - split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
  - apply T_zero, C_nil.
  - exists TNat; split; [exists 1; reflexivity | split; [apply nt_nat, C_nil | exists 1; reflexivity]].
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-.
    apply nf_zero, Typing.E_refl, T_zero, C_nil.
Qed.
