(** The decisions of the parts of a term for C4's checker, and its cases
    of booleans, [if], and the formation of the booleans, Π and Σ types.
    A decision of a part answers for every context of closures that some
    context of types is related to (CheckerCases.v), which justifies its
    searches over fuels: a type is well formed at every related context
    or at none, a term infers a closure or has no type at any, and a
    term checks against a closure related to some type at every related
    context or at none. [true] and [false] infer the booleans read at
    the context's closures; an [if] infers its motive's instance at its
    scrutinee, read there, its motive formed at the context extended by
    the booleans, its branches checked against the motive's instances,
    read at the closures (CheckerSyn.v); a Π or Σ type is formed when
    its domain is, and its family at the context extended by the
    domain. Part (e3d3b2) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, following C3's CheckerCases.v
    (CartesianCircle), its [forms], [infers], [checks], [chk_of_inf],
    [infer_bool] and [infer_if], and C3's CheckerTypes.v, its [form_pi]
    and [form_sigma], for closures.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import Presupposition TermInversion CheckerCtx CheckerCtxCof CheckerCases CheckerSyn.
Import ListNotations.

(** * The decisions of parts *)

(** Whether [A] is well formed at every context related to [D], or at
    none. *)
Definition formed (phi : list cof) (D : list clo) (A : ty) : Type :=
  {forall Gamma, ctx_of phi D Gamma -> wf_ty phi Gamma A}
  + {forall Gamma, ctx_of phi D Gamma -> ~ wf_ty phi Gamma A}.

(** Each at every context of closures some context of types is related
    to under [φ]. *)
Definition forms (phi : list cof) (A : ty) : Type :=
  forall D, (exists Gamma, ctx_of phi D Gamma) -> formed phi D A.

Definition infers (phi : list cof) (t : tm) : Type :=
  forall D, (exists Gamma, ctx_of phi D Gamma) -> inferred phi D t.

Definition checks (phi : list cof) (t : tm) : Type :=
  forall D C, (exists Gamma A, ctx_of phi D Gamma /\ ty_of phi Gamma C A) -> checked phi D t C.

(** A term checked by inferring its closure. *)
Definition chk_of_inf phi t (i : infers phi t) : checks phi t.
Proof.
  intros D C Ex; apply (check_inferred _ _ _ _ Ex), i.
  destruct Ex as (Gamma & _ & HG & _); exists Gamma; exact HG.
Defined. (* computes: a decider, run by reduction *)

(** A type valid at every related context, read at the closures, at
    one of them. *)
Lemma ex_ty_of_syn phi D T : (exists Gamma, ctx_of phi D Gamma) ->
  (forall Gamma, ctx_of phi D Gamma -> wf_ty phi Gamma T) ->
  exists Gamma A, ctx_of phi D Gamma /\ ty_of phi Gamma (syn_clo D T) A.
Proof.
  intros (Gamma & HG) W; exists Gamma, T; split; [exact HG | exact (ty_of_syn _ _ _ _ HG (W _ HG))].
Qed.

Lemma ex_ctx_of_cons phi D T : (exists Gamma, ctx_of phi D Gamma) ->
  (forall Gamma, ctx_of phi D Gamma -> wf_ty phi Gamma T) ->
  exists Gamma, ctx_of phi (syn_clo D T :: D) Gamma.
Proof. intros (Gamma & HG) W; exists (T :: Gamma); exact (ctx_of_cons _ _ _ _ HG (W _ HG)). Qed.

(** * The formation of types *)

Definition form_bool phi : forms phi TBool.
Proof. intros D _; left; intros Gamma (HG & _); exact (W_bool _ _ HG). Defined. (* computes: a decider, run by reduction *)

(** A former of a domain and a family, formed from its parts. *)
Section Former.

Variable K : ty -> ty -> ty.
Hypothesis HW : forall phi Gamma A B, wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  wf_ty phi Gamma (K A B).
Hypothesis HI : forall phi Gamma A B, wf_ty phi Gamma (K A B) ->
  wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.

Definition form_former phi A B : forms phi A -> forms phi B -> forms phi (K A B).
Proof.
  intros fA fB D Ex.
  destruct (fA D Ex) as [HA | N]; [| right; intros Gamma HG W; exact (N _ HG (proj1 (HI _ _ _ _ W)))].
  destruct (fB _ (ex_ctx_of_cons _ _ _ Ex HA)) as [HB | N]; [left | right]; intros Gamma HG.
  - exact (HW _ _ _ _ (HA _ HG) (HB _ (ctx_of_cons _ _ _ _ HG (HA _ HG)))).
  - intros W; exact (N _ (ctx_of_cons _ _ _ _ HG (HA _ HG)) (proj2 (HI _ _ _ _ W))).
Defined. (* computes: a decider, run by reduction *)

End Former.

Definition form_pi phi A B : forms phi A -> forms phi B -> forms phi (TPi A B) :=
  form_former TPi W_pi wf_pi_inv phi A B.

Definition form_sigma phi A B : forms phi A -> forms phi B -> forms phi (TSigma A B) :=
  form_former TSigma W_sigma wf_sigma_inv phi A B.

(** * Booleans and [if] *)

(** [true] and [false] infer the booleans. *)
Definition infer_bool phi t : t = ttrue \/ t = tfalse -> infers phi t.
Proof.
  intros Ht D _; left; exists (syn_clo D TBool); intros Gamma HG; exists TBool.
  pose proof (W_bool _ _ (proj1 HG)) as W.
  split; [split | exact (proj2 (ty_of_syn _ _ _ _ HG W))].
  - destruct Ht as [-> | ->]; constructor; exact (proj1 HG).
  - intros X (Y & HY & E)%has_ty_inv; destruct Ht as [-> | ->]; destruct HY as (_ & ->); exact E.
Defined. (* computes: a decider, run by reduction *)

(** An [if] infers its motive's instance at its scrutinee. *)
Definition infer_if phi M u v1 v2 : forms phi M -> checks phi u -> checks phi v1 -> checks phi v2 ->
  infers phi (tif M u v1 v2).
Proof.
  intros fM cu c1 c2 D Ex.
  pose (WB := fun Gamma (HG : ctx_of phi D Gamma) => W_bool _ _ (proj1 HG)).
  destruct (fM _ (ex_ctx_of_cons _ _ _ Ex WB)) as [HM | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv; exact (N _ (ctx_of_cons _ _ _ _ HG (WB _ HG)) (proj1 HY))].
  pose (WM := fun Gamma (HG : ctx_of phi D Gamma) => HM _ (ctx_of_cons _ _ _ _ HG (WB _ HG))).
  destruct (cu _ _ (ex_ty_of_syn _ _ _ Ex WB)) as [Hu | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)) (proj1 (proj2 HY)))].
  pose (W1 := fun Gamma (HG : ctx_of phi D Gamma) =>
    wf_ty_subst1 _ _ _ _ _ (proj1 HG) (WM _ HG) (T_true _ _ (proj1 HG))).
  pose (W2 := fun Gamma (HG : ctx_of phi D Gamma) =>
    wf_ty_subst1 _ _ _ _ _ (proj1 HG) (WM _ HG) (T_false _ _ (proj1 HG))).
  destruct (c1 _ _ (ex_ty_of_syn _ _ _ Ex W1)) as [H1 | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W1 _ HG)) (proj1 (proj2 (proj2 HY))))].
  destruct (c2 _ _ (ex_ty_of_syn _ _ _ Ex W2)) as [H2 | N];
    [| right; intros Gamma HG X (Y & HY & _)%has_ty_inv;
       exact (N _ _ HG (ty_of_syn _ _ _ _ HG (W2 _ HG)) (proj1 (proj2 (proj2 (proj2 HY)))))].
  left; exists (syn_clo D (ty_subst1 u M)); intros Gamma HG; exists (ty_subst1 u M).
  pose proof (T_if _ _ _ _ _ _ (WM _ HG) (Hu _ _ HG (ty_of_syn _ _ _ _ HG (WB _ HG)))
    (H1 _ _ HG (ty_of_syn _ _ _ _ HG (W1 _ HG))) (H2 _ _ HG (ty_of_syn _ _ _ _ HG (W2 _ HG)))) as Ht.
  split; [split; [exact Ht |] | exact (proj2 (ty_of_syn _ _ _ _ HG (has_ty_wf_ty _ _ _ _ Ht)))].
  intros X (Y & (_ & _ & _ & _ & ->) & E)%has_ty_inv; exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [true] infers a closure in the empty context, and a Π type of
    booleans is formed there. A case that compares closures, as an
    [if]'s checks of its branches do, is not run here: its search over
    fuels recurses on an existence proof that opaque lemmas give. *)
Example infer_true :
  if infer_bool [] ttrue (or_introl eq_refl) [] (ex_intro _ [] (conj (C_nil _) (crel_ctx_cof_nil [] [] I)))
  then True else False.
Proof. vm_compute; exact I. Qed.

Example form_pi_bool :
  if form_pi [] TBool TBool (form_bool []) (form_bool []) []
    (ex_intro _ [] (conj (C_nil _) (crel_ctx_cof_nil [] [] I)))
  then True else False.
Proof. vm_compute; exact I. Qed.
