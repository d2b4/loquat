(** The premises of the Kan operation and the parts of the Kan
    equation of path types, the eight lemmas of `KanTyping.v` at a row,
    over any cubical rung's judgments: a module type
    [KanTypingJudgments], which extends `KanSystemsRow.v`'s
    [KanJudgments] by the further variables and hypotheses of
    `KanTyping.v`'s section, and a functor [Make] over it, which
    defines [kan_ok], [com_path_cof] and [com_path_tube] and takes each
    lemma at the row. A rung's `RowKanTyping.v` gives the fields, and
    its `KanTyping.v` includes [Make] at that row, in place of the
    definitions and the [gen] block each rung restated.

    Source: Written here: the definitions are C1c's to C5's
    `KanTyping.v`'s and the lemmas `KanTyping.v`'s, whose header gives
    their sources; the module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require KanSystemsRow KanTyping.

(** C1a's substitutions, shifts and entailed unifiers, the row's
    substitutions of dimensions and composition, their computations,
    and the laws, rules and lemmas the proofs of `KanTyping.v` use,
    beyond [KanJudgments]. *)
Module Type KanTypingJudgments.
  Include Loquat.LibCubical.KanSystemsRow.KanJudgments.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline dins1 dswap : nat -> dim.
  Parameter Inline dpin1 : dim -> nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline entails_unifier : list cof -> (nat -> dim) -> Prop.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.

  (** ** Computations and definitions, which the row proves by
      [eq_refl]; [cshift_com_path_cof] is the shift of [com_path_cof]'s
      body. *)
  Parameter Inline dshift_def : forall n, dshift n = dvar (S n).
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline dsubst_d0 : forall sigma, dsubst sigma d0 = d0.
  Parameter Inline dsubst_d1 : forall sigma, dsubst sigma d1 = d1.
  Parameter Inline dins1_S : forall n, dins1 (S n) = dvar (S (S n)).
  Parameter Inline dswap_SS : forall n, dswap (S (S n)) = dvar (S (S n)).
  Parameter Inline cshift_def : forall a, cshift a = csubst dshift a.
  Parameter Inline cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi.
  Parameter Inline ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A.
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline dshift_ctx_def : forall Gamma, dshift_ctx Gamma = map ty_dshift Gamma.
  Parameter Inline ty_dsubst_path : forall sigma A a0 a1,
    ty_dsubst sigma (TPath A a0 a1)
    = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline cshift_com_path_cof : forall a,
    cshift (cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)))
    = cor (cshift (cshift a)) (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1)).

  (** ** C1a's laws *)
  Parameter Inline csubst_ext : forall sigma tau a,
    (forall n, sigma n = tau n) -> csubst sigma a = csubst tau a.
  Parameter Inline csubst_comp : forall sigma tau a,
    csubst sigma (csubst tau a) = csubst (fun n => dsubst sigma (tau n)) a.
  Parameter Inline map_csubst_id : forall phi, map (csubst dvar) phi = phi.
  Parameter Inline csubst_up_shift : forall sigma a,
    csubst (dup sigma) (cshift a) = cshift (csubst sigma a).
  Parameter Inline cshift_ctx_dsubst : forall sigma phi,
    cshift_ctx (map (csubst sigma) phi) = map (csubst (dup sigma)) (cshift_ctx phi).
  Parameter Inline dins1_dswap : forall n,
    dsubst (dscons (dvar 1) dvar) (dup dins1 n) = dswap n.
  Parameter Inline dins1_dpin1 : forall c n,
    dsubst (dscons c dvar) (dup dins1 n) = dsubst (dpin1 c) (dswap n).
  Parameter Inline unifier_pin1 : forall psi c,
    entails psi (ceq (dvar 1) c) -> entails_unifier psi (dpin1 c).

  (** ** The row's laws of substitution *)
  Parameter Inline ty_dsubst_ext : forall A sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline dctx_id : forall Gamma, map (ty_dsubst dvar) Gamma = Gamma.
  Parameter Inline dshift_ctx_dsubst : forall sigma Gamma,
    dshift_ctx (map (ty_dsubst sigma) Gamma) = map (ty_dsubst (dup sigma)) (dshift_ctx Gamma).
  Parameter Inline ty_dsubst_dsubst1 : forall sigma r A,
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Parameter Inline tm_dsubst_dsubst1 : forall sigma r t,
    tm_dsubst sigma (tm_dsubst1 r t) = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t).

  (** ** The row's rules, and the lemmas of its `KanSystems.v` *)
  Parameter Inline wf_ty_dsubst : forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
    wf_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A).
  Parameter Inline has_ty_dsubst : forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
    has_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (tm_dsubst sigma t) (ty_dsubst sigma A).
  Parameter Inline tm_eq_dsubst : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
    tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
      (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A).
  Parameter Inline T_com : forall phi Gamma A r r' a t b,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline ty_eq_dsubst_conv : forall phi Gamma A sigma,
    wf_ty phi Gamma A -> entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A).
  Parameter Inline wf_ty_incl : forall phi psi Gamma A,
    wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A.
  Parameter Inline wf_path_inv : forall phi Gamma A a0 a1, wf_ty phi Gamma (TPath A a0 a1) ->
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
  Parameter Inline split3_typed : forall psi Gamma al e A' D t' a0' a1',
    wf_ty psi Gamma A' -> ty_dsubst1 e D = A' ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d0) ->
      ty_eq psi' Gamma (ty_dsubst1 d0 D) A') ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d1) ->
      ty_eq psi' Gamma (ty_dsubst1 d1 D) A') ->
    has_ty (al :: psi) Gamma t' (TPath D a0' a1') ->
    has_ty psi Gamma a0' (ty_dsubst1 d0 D) -> has_ty psi Gamma a1' (ty_dsubst1 d1 D) ->
    has_ty (cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
      (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
         (tsplit (ceq e d0) a0' (ceq e d1) a1')) A'.
  Parameter Inline split3_ends : forall psi Gamma al e A' D t' a0' a1',
    wf_ty psi Gamma A' -> ty_dsubst1 e D = A' ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d0) ->
      ty_eq psi' Gamma (ty_dsubst1 d0 D) A') ->
    (forall psi', incl psi psi' -> entails psi' (ceq e d1) ->
      ty_eq psi' Gamma (ty_dsubst1 d1 D) A') ->
    has_ty (al :: psi) Gamma t' (TPath D a0' a1') ->
    has_ty psi Gamma a0' (ty_dsubst1 d0 D) -> has_ty psi Gamma a1' (ty_dsubst1 d1 D) ->
    tm_eq (ceq e d0 :: cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
      (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
         (tsplit (ceq e d0) a0' (ceq e d1) a1')) a0' A' /\
    tm_eq (ceq e d1 :: cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
      (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
         (tsplit (ceq e d0) a0' (ceq e d1) a1')) a1' A'.
End KanTypingJudgments.

Module Make (Import R : KanTypingJudgments).

(** * The premises of the Kan operation *)

(** [kan_ok φ Γ A r r' α t b]: the premises of [T_com], by which
    [com A r r' α t b] has type [A⟨r'/z⟩]. *)
Definition kan_ok (phi : list cof) (Gamma : list ty) (A : ty) (r r' : dim)
  (a : cof) (t b : tm) : Prop :=
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
  has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
  has_ty phi Gamma b (ty_dsubst1 r A) /\
  tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A).

(** * The parts of [com_path] *)

(** The cofibration, tube and base of the [com] under [Λx] in
    [com_path]. *)
Definition com_path_cof (a : cof) : cof :=
  cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)).

Definition com_path_tube (a0 a1 : tm) (a : cof) (t : tm) : tm :=
  tsplit (cshift (cshift a)) (papp (tm_dsubst dins1 t) (dvar 1))
    (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
    (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0)
       (ceq (dvar 1) d1) (tm_dsubst dins1 a1)).

(** [gen x] applies the library's [x] to the row's fields and the
    definitions above, so that each lemma below has the row's
    statement. *)
Local Notation gen x := (x dim cof dvar d0 d1 dsubst dscons dshift dup dins1
  dswap dpin1 csubst cshift cshift_ctx ceq cor entails entails_unifier
  ty tm ty_dsubst tm_dsubst ty_dshift ty_dsubst1 tm_dsubst1 dshift_ctx
  TPath papp tsplit com wf_ty has_ty ty_eq tm_eq kan_ok com_path_cof
  com_path_tube
  dshift_def dsubst_dvar dsubst_d0 dsubst_d1 dins1_S dswap_SS cshift_def
  cshift_ctx_def
  csubst_ext csubst_comp map_csubst_id csubst_up_shift cshift_ctx_dsubst
  dins1_dswap dins1_dpin1 unifier_pin1
  ty_dshift_def ty_dsubst1_def dshift_ctx_def ty_dsubst_path
  (fun _ _ _ _ _ _ _ _ => eq_refl) cshift_com_path_cof (fun _ _ _ _ => eq_refl)
  ty_dsubst_ext ty_dsubst_comp dctx_id dshift_ctx_dsubst ty_dsubst_dsubst1
  tm_dsubst_dsubst1
  wf_ty_dsubst has_ty_dsubst tm_eq_dsubst T_com TE_sym ty_eq_dsubst_conv
  wf_ty_incl wf_path_inv split3_typed split3_ends).

Definition has_ty_kan := gen Loquat.LibCubical.KanTyping.has_ty_kan.
Definition kan_ok_dsubst := gen Loquat.LibCubical.KanTyping.kan_ok_dsubst.

(** * Substitutions of dimensions *)

Definition ctx_dsubst_shift1 := gen Loquat.LibCubical.KanTyping.ctx_dsubst_shift1.
Definition ctx_dsubst_shift2 := gen Loquat.LibCubical.KanTyping.ctx_dsubst_shift2.

(** The contexts under two binders of dimensions are fixed by a
    substitution that fixes the indices from 2 on. *)
Definition ctx_dsubst_fix2 := gen Loquat.LibCubical.KanTyping.ctx_dsubst_fix2.

(** * Typing the tube *)

Definition ctx_dsubst_ins1 := gen Loquat.LibCubical.KanTyping.ctx_dsubst_ins1.

(** Where [x] is an endpoint [c], the type of the endpoint at [c],
    under [z] and [x], is the line [A']. *)
Definition ty_eq_com_path_end := gen Loquat.LibCubical.KanTyping.ty_eq_com_path_end.

(** The parts of [com_path] that its line and tube give, under [z] and
    [x]: the line [A'], and the tube, which is an endpoint where [x] is
    one. *)
Definition com_path_tube_typed := gen Loquat.LibCubical.KanTyping.com_path_tube_typed.

End Make.
