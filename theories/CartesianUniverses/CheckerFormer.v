(** The head of a closure read for C4's checker at every type former
    with a domain and a family: CheckerReadHead.v's [read_head] at such
    a former, its parts taken as a pair, under no cofibration
    hypotheses ([read_former]), and its [read_head_pointed], at the
    unifier of a face that hypotheses entail ([read_former_pointed]).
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
From Loquat.CartesianUniverses Require Import CtxConv GluingEnvModel Presupposition HeadInversion CheckerCtx
  CheckerHead CheckerParts CheckerFamily CheckerCtxCof CheckerConvFaces CheckerCases CheckerPointed CheckerReadHead.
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

(** The former as a head whose parts are its domain and family, and the
    hypotheses of [Head] at it. *)
Definition former_ty (p : ty * ty) : ty := let (A, B) := p in K A B.

Lemma former_kof T p : K_of T = Some p <-> T = former_ty p.
Proof. destruct p as [A B]; exact (HKof T A B). Qed.

Lemma nbety_former_inv Gamma T q : wf_ty [] Gamma T -> nbety Gamma T (former_ty q) ->
  exists p, ty_eq [] Gamma T (former_ty p).
Proof. destruct q; intros W R; destruct (Hinv _ _ _ _ W R) as (A & B & E & _); exists (A, B); exact E. Qed.

Lemma nbety_former_head Gamma T p N : ty_eq [] Gamma T (former_ty p) -> nbety Gamma T N -> exists q, N = former_ty q.
Proof. destruct p; intros E R; destruct (Hhead _ _ _ _ _ E R) as (NA & NB & -> & _); exists (NA, NB); reflexivity. Qed.

Lemma crel_former_ty Gamma T p A rho delta : crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (former_ty p) T ->
  exists m q rho' delta', cwhd m A rho delta = (former_ty q, rho', delta').
Proof.
  destruct p; intros HC E; destruct (Hcrel _ _ _ _ _ _ _ HC E) as (m & A' & B' & rho' & delta' & Ew & _).
  exists m, (A', B'), rho', delta'; exact Ew.
Qed.

(** Under no hypotheses, a closure related to a type at a context
    related to closures unfolds at some fuel to a closure with the
    former at its head, and every type related to it is equal to one
    with the former at its head; or no type related to it is
    ([read_head] at the former). *)
Definition read_former D A rho delta :
  (exists Gamma T, ctx_of [] D Gamma /\ ty_of [] Gamma (A, rho, delta) T) ->
  {p : ty * ty * cenv * stage | let '(A', B', rho', delta') := p in
    (exists m, cwhd m A rho delta = (K A' B', rho', delta')) /\
    forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> exists X Y, ty_eq [] Gamma T (K X Y)}
  + {forall Gamma T, ctx_of [] D Gamma -> ty_of [] Gamma (A, rho, delta) T -> forall X Y, ~ ty_eq [] Gamma (K X Y) T}.
Proof.
  intros Ex; destruct (read_head _ _ _ former_kof nbety_former_inv nbety_former_head crel_former_ty _ _ _ _ Ex)
    as [[[[[A' B'] rho'] delta'] [Ew Hs]] | Hn]; [left; exists (A', B', rho', delta'); split; [exact Ew |] | right].
  - intros Gamma T HG HT; destruct (Hs _ _ HG HT) as ([X Y] & E); exists X, Y; exact E.
  - intros Gamma T HG HT X Y; exact (Hn _ _ HG HT (X, Y)).
Defined. (* computes: a decider, run by reduction *)

(** A former whose instances at a stage are instances of the former. *)
Hypothesis HKd : forall s A B, ty_dsubst s (K A B) = K (ty_dsubst s A) (ty_dsubst s B).

Lemma former_dsubst s p : exists q, ty_dsubst s (former_ty p) = former_ty q.
Proof. destruct p as [A B]; exists (ty_dsubst s A, ty_dsubst s B); exact (HKd s A B). Qed.

(** Under hypotheses that entail a solved face's equations, a closure
    related to a type is read at the face's unifier: its instance there
    unfolds at a fuel to a closure with the former at its head, and
    every type related to the instance is equal to one with the former
    at its head; or no type related to the closure is equal under the
    hypotheses to one that has it ([read_head_pointed] at the
    former). *)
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
  destruct (read_head_pointed _ _ _ former_kof nbety_former_inv nbety_former_head crel_former_ty former_dsubst
    _ _ _ _ _ _ _ HF Hs He Ex) as [[[[[A' B'] rho'] delta'] [Ew Hp]] | Hn];
    [left; exists (A', B', rho', delta'); split; [exact Ew |] | right].
  - intros Gamma0 T0 HG HT; destruct (Hp _ _ HG HT) as ([X Y] & E); exists X, Y; exact E.
  - intros Gamma T HG HT X Y; exact (Hn _ _ HG HT (X, Y)).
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
Proof.
  refine (nbety_not_head _ _ (nbety_former_head TPi nbety_pi_head) [] TBool TBool _ _ (A, B));
    [exists 1; reflexivity | intros [? ?]; discriminate].
Qed.

Example bool_not_sigma A B : ~ ty_eq [] [] (TSigma A B) TBool.
Proof.
  refine (nbety_not_head _ _ (nbety_former_head TSigma nbety_sigma_head) [] TBool TBool _ _ (A, B));
    [exists 1; reflexivity | intros [? ?]; discriminate].
Qed.
