(** The typing of the right side of the Kan equation of path types,
    `ComPathTyping.v`'s two theorems at a row, over any cubical rung's
    judgments: a module type [ComPathJudgments], whose fields are the
    variables and hypotheses of `ComPathTyping.v`'s section, and a
    functor [Make] over it, which takes each theorem at the row. A
    rung's `RowComPathTyping.v` gives the fields, and its
    `ComPathTyping.v` includes [Make] at that row, in place of the [gen]
    block each rung restated. The section stays, for C1b, which has no
    row.

    Source: Written here: the statements are C1c's to C5's
    `ComPathTyping.v`'s and the proofs `ComPathTyping.v`'s, whose
    header gives their sources; the module type and functor follow the
    reuse pilot (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical Require ComPathTyping.

(** C1a's dimensions, substitutions and cofibrations, the row's syntax,
    judgments and definitions, their computations, and the laws, rules
    and lemmas the proofs of `ComPathTyping.v` use, each a field named
    as the section's variable or hypothesis; [T_plam_wf] is its
    [T_plam], whose premises differ between the rungs. *)
Module Type ComPathJudgments.
  (** C1a's dimension terms, substitutions, cofibrations, entailment,
      order and entailed unifiers. *)
  Parameter Inline dim cof : Type.
  Parameter Inline dvar : nat -> dim.
  Parameter Inline d0 d1 : dim.
  Parameter Inline dsubst : (nat -> dim) -> dim -> dim.
  Parameter Inline dscons : dim -> (nat -> dim) -> nat -> dim.
  Parameter Inline dshift : nat -> dim.
  Parameter Inline dup : (nat -> dim) -> nat -> dim.
  Parameter Inline dshift_dim : dim -> dim.
  Parameter Inline dins1 dswap : nat -> dim.
  Parameter Inline csubst : (nat -> dim) -> cof -> cof.
  Parameter Inline cshift : cof -> cof.
  Parameter Inline cshift_ctx : list cof -> list cof.
  Parameter Inline csubst1 : dim -> cof -> cof.
  Parameter Inline ceq : dim -> dim -> cof.
  Parameter Inline cor : cof -> cof -> cof.
  Parameter Inline entails : list cof -> cof -> Prop.
  Parameter Inline cof_le : list cof -> list cof -> Prop.
  Parameter Inline entails_unifier : list cof -> (nat -> dim) -> Prop.

  (** The row's syntax, operations, judgments and definitions. *)
  Parameter Inline ty tm : Type.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_dshift : ty -> ty.
  Parameter Inline tm_dshift : tm -> tm.
  Parameter Inline ty_dsubst1 : dim -> ty -> ty.
  Parameter Inline tm_dsubst1 : dim -> tm -> tm.
  Parameter Inline dshift_ctx : list ty -> list ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline papp : tm -> dim -> tm.
  Parameter Inline plam : tm -> tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline com_path : ty -> tm -> tm -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline kan_ok : list cof -> list ty -> ty -> dim -> dim -> cof -> tm -> tm -> Prop.
  Parameter Inline com_path_cof : cof -> cof.
  Parameter Inline com_path_tube : tm -> tm -> cof -> tm -> tm.
  Parameter Inline com_path_base : tm -> tm.

  (** C1a's computations and definitions, which the row proves by
      [eq_refl]. *)
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline dsubst_d0 : forall sigma, dsubst sigma d0 = d0.
  Parameter Inline dsubst_d1 : forall sigma, dsubst sigma d1 = d1.
  Parameter Inline dscons_0 : forall r sigma, dscons r sigma 0 = r.
  Parameter Inline dscons_S : forall r sigma n, dscons r sigma (S n) = sigma n.
  Parameter Inline cshift_def : forall a, cshift a = csubst dshift a.
  Parameter Inline cshift_ctx_def : forall phi, cshift_ctx phi = map cshift phi.
  Parameter Inline csubst1_def : forall r a, csubst1 r a = csubst (dscons r dvar) a.
  Parameter Inline csubst_ceq : forall sigma r s,
      csubst sigma (ceq r s) = ceq (dsubst sigma r) (dsubst sigma s).
  Parameter Inline csubst_cor : forall sigma a b,
      csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b).
  Parameter Inline cof_le_intro : forall psi phi,
      (forall c, In c phi -> entails psi c) -> cof_le psi phi.

  (** C1a's laws, among them the pointwise laws of its substitutions. *)
  Parameter Inline dsubst_shift_dim : forall e r, dsubst (dscons e dvar) (dshift_dim r) = r.
  Parameter Inline csubst1_shift : forall r a, csubst1 r (cshift a) = a.
  Parameter Inline map_csubst_id : forall phi, map (csubst dvar) phi = phi.
  Parameter Inline E_hyp : forall phi a, In a phi -> entails phi a.
  Parameter Inline entails_refl : forall phi r, entails phi (ceq r r).
  Parameter Inline E_or_l : forall phi a b, entails phi a -> entails phi (cor a b).
  Parameter Inline E_or_r : forall phi a b, entails phi b -> entails phi (cor a b).
  Parameter Inline unifier_pin0 : forall psi c,
      entails psi (ceq (dvar 0) c) -> entails_unifier psi (dscons c dshift).
  Parameter Inline dswap_dscons_shift : forall r n,
      dsubst (dscons (dshift_dim r) dvar) (dswap n) = dup (dscons r dvar) n.
  Parameter Inline dins1_dscons_shift : forall r n,
      dsubst (dscons (dshift_dim r) dvar) (dins1 n) = dsubst dshift (dscons r dvar n).
  Parameter Inline dvar0_dup_dshift : forall n,
      dsubst (dscons (dvar 0) dvar) (dup dshift n) = dvar n.
  Parameter Inline dup_dshift_dscons : forall c n,
      dsubst (dscons c dvar) (dup dshift n) = dscons c dshift n.
  Parameter Inline dshift_dscons : forall c n,
      dsubst dshift c = c -> dsubst dshift (dscons c dvar n) = dscons c dshift n.
  Parameter Inline dup_dscons_swap : forall c r n,
      dsubst (dscons c dvar) (dup (dscons r dvar) n)
        = dsubst (dscons r (dscons c dvar)) (dswap n).
  Parameter Inline dup_dscons2 : forall r c n,
      dsubst (dscons r dvar) (dup (dscons c dvar) n) = dscons r (dscons c dvar) n.
  Parameter Inline dins1_dscons2 : forall r c n,
      dscons r dvar n = dsubst (dscons r (dscons c dvar)) (dins1 n).

  (** The row's definitions and computations, which it proves by
      [eq_refl]. *)
  Parameter Inline ty_dshift_def : forall A, ty_dshift A = ty_dsubst dshift A.
  Parameter Inline tm_dshift_def : forall t, tm_dshift t = tm_dsubst dshift t.
  Parameter Inline ty_dsubst1_def : forall r A, ty_dsubst1 r A = ty_dsubst (dscons r dvar) A.
  Parameter Inline tm_dsubst1_def : forall r t, tm_dsubst1 r t = tm_dsubst (dscons r dvar) t.
  Parameter Inline dshift_ctx_def : forall Gamma, dshift_ctx Gamma = map ty_dshift Gamma.
  Parameter Inline ty_dsubst_path : forall sigma A a0 a1, ty_dsubst sigma (TPath A a0 a1)
      = TPath (ty_dsubst (dup sigma) A) (tm_dsubst sigma a0) (tm_dsubst sigma a1).
  Parameter Inline tm_dsubst_com : forall sigma A r r' a t b, tm_dsubst sigma (com A r r' a t b)
      = com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
          (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Parameter Inline kan_ok_def : forall phi Gamma A r r' a t b, kan_ok phi Gamma A r r' a t b =
      (wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
       has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
       has_ty phi Gamma b (ty_dsubst1 r A) /\
       tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).
  Parameter Inline com_path_cof_def : forall a,
      com_path_cof a = cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)).
  Parameter Inline cshift_com_path_cof : forall a, cshift (com_path_cof a)
      = cor (cshift (cshift a)) (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1)).
  Parameter Inline csubst1_com_path_cof : forall r a, csubst (dscons r dvar) (com_path_cof a)
      = cor (csubst (dscons r dvar) (cshift a)) (cor (ceq r d0) (ceq r d1)).
  Parameter Inline com_path_tube_dsubst1 : forall s a0 a1 a t,
      tm_dsubst1 s (com_path_tube a0 a1 a t)
      = tsplit (csubst1 s (cshift (cshift a)))
          (papp (tm_dsubst (dscons s dvar) (tm_dsubst dins1 t)) (dvar 0))
          (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1))
          (tsplit (ceq (dvar 0) d0) (tm_dsubst (dscons s dvar) (tm_dsubst dins1 a0))
             (ceq (dvar 0) d1) (tm_dsubst (dscons s dvar) (tm_dsubst dins1 a1))).
  Parameter Inline com_path_base_def : forall b, com_path_base b = papp (tm_dshift b) (dvar 0).

  (** The row's laws of substitution. *)
  Parameter Inline ty_dsubst_ext : forall A sigma tau,
      (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Parameter Inline tm_dsubst_ext : forall t sigma tau,
      (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t.
  Parameter Inline ty_dsubst_comp : forall A sigma tau,
      ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Parameter Inline tm_dsubst_comp : forall t sigma tau,
      tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Parameter Inline dctx_id : forall Gamma, map (ty_dsubst dvar) Gamma = Gamma.
  Parameter Inline ty_dsubst_dsubst1 : forall sigma r A,
      ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Parameter Inline ty_dsubst_id : forall A, ty_dsubst dvar A = A.

  (** The row's rules, and the lemmas of its judgments that the proofs
      use, from its [DimStability.v], [KanSystems.v] and [KanTyping.v]. *)
  Parameter Inline T_papp : forall phi Gamma A a0 a1 t r,
      has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A).
  Parameter Inline T_plam_wf : forall phi Gamma A t a0 a1,
      wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
      has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
      tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
      tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
      has_ty phi Gamma (plam t) (TPath A a0 a1).
  Parameter Inline TE_sym : forall phi Gamma A B, ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
      tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_com_tube : forall phi Gamma A r r' a t b,
      has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) -> entails phi a ->
      tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
  Parameter Inline wf_ty_dsubst1 : forall phi Gamma A r,
      wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> wf_ty phi Gamma (ty_dsubst1 r A).
  Parameter Inline has_ty_dsubst1 : forall phi Gamma t A r,
      has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
      has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A).
  Parameter Inline has_ty_dshift : forall phi Gamma t A, has_ty phi Gamma t A ->
      has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift A).
  Parameter Inline tm_eq_dsubst : forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
      tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
        (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A).
  Parameter Inline ty_eq_dsubst_conv : forall phi Gamma A sigma,
      wf_ty phi Gamma A -> entails_unifier phi sigma -> ty_eq phi Gamma A (ty_dsubst sigma A).
  Parameter Inline wf_ty_incl : forall phi psi Gamma A,
      wf_ty phi Gamma A -> incl phi psi -> wf_ty psi Gamma A.
  Parameter Inline tm_eq_cof_le : forall phi psi Gamma t u A,
      tm_eq phi Gamma t u A -> cof_le psi phi -> tm_eq psi Gamma t u A.
  Parameter Inline wf_path_inv : forall phi Gamma A a0 a1, wf_ty phi Gamma (TPath A a0 a1) ->
      wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
      has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
  Parameter Inline split3_eq : forall psi Gamma al e A' D t' a0' a1',
      wf_ty psi Gamma A' -> ty_dsubst1 e D = A' ->
      (forall psi', incl psi psi' -> entails psi' (ceq e d0) ->
        ty_eq psi' Gamma (ty_dsubst1 d0 D) A') ->
      (forall psi', incl psi psi' -> entails psi' (ceq e d1) ->
        ty_eq psi' Gamma (ty_dsubst1 d1 D) A') ->
      has_ty (al :: psi) Gamma t' (TPath D a0' a1') ->
      has_ty psi Gamma a0' (ty_dsubst1 d0 D) -> has_ty psi Gamma a1' (ty_dsubst1 d1 D) ->
      forall b', has_ty psi Gamma b' (TPath D a0' a1') ->
      tm_eq (al :: psi) Gamma t' b' (TPath D a0' a1') ->
      tm_eq (cor al (cor (ceq e d0) (ceq e d1)) :: psi) Gamma
        (tsplit al (papp t' e) (cor (ceq e d0) (ceq e d1))
           (tsplit (ceq e d0) a0' (ceq e d1) a1')) (papp b' e) A'.
  Parameter Inline has_ty_kan : forall phi Gamma A r r' a t b,
      kan_ok phi Gamma A r r' a t b ->
      has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline ctx_dsubst_shift2 : forall sigma rho phi Gamma,
      (forall n, sigma (S (S n)) = rho n) ->
      map (csubst sigma) (cshift_ctx (cshift_ctx phi)) = map (csubst rho) phi /\
      map (ty_dsubst sigma) (dshift_ctx (dshift_ctx Gamma)) = map (ty_dsubst rho) Gamma.
  Parameter Inline com_path_parts : forall A a0 a1 r r' a t b,
      com_path A a0 a1 r r' a t b
      = plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
                (com_path_cof a) (com_path_tube a0 a1 a t) (com_path_base b)).
  Parameter Inline com_path_tube_typed : forall phi Gamma A a0 a1 a t,
      wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TPath A a0 a1) ->
      has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPath A a0 a1) ->
      wf_ty (cshift_ctx (cshift_ctx phi)) (dshift_ctx (dshift_ctx Gamma))
        (ty_dsubst dswap A) /\
      has_ty (cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
        (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (ty_dsubst dswap A) /\
      tm_eq (ceq (dvar 1) d0 :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
        (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 a0)
        (ty_dsubst dswap A) /\
      tm_eq (ceq (dvar 1) d1 :: cshift (com_path_cof a) :: cshift_ctx (cshift_ctx phi))
        (dshift_ctx (dshift_ctx Gamma)) (com_path_tube a0 a1 a t) (tm_dsubst dins1 a1)
        (ty_dsubst dswap A).
End ComPathJudgments.

Module Make (Import R : ComPathJudgments).

(** [gen x] applies the library's [x] to the row's fields, so that each
    theorem below has the row's statement. *)
Local Notation gen x := (x dim cof dvar d0 d1 dsubst dscons dshift dup
  dshift_dim dins1 dswap csubst cshift cshift_ctx csubst1 ceq cor entails
  cof_le entails_unifier ty tm ty_dsubst tm_dsubst ty_dshift tm_dshift
  ty_dsubst1 tm_dsubst1 dshift_ctx TPath papp plam tsplit com com_path wf_ty
  has_ty ty_eq tm_eq kan_ok com_path_cof com_path_tube com_path_base
  dsubst_dvar dsubst_d0 dsubst_d1 dscons_0 dscons_S cshift_def
  cshift_ctx_def csubst1_def csubst_ceq csubst_cor cof_le_intro
  dsubst_shift_dim csubst1_shift map_csubst_id E_hyp entails_refl E_or_l
  E_or_r unifier_pin0 dswap_dscons_shift dins1_dscons_shift dvar0_dup_dshift
  dup_dshift_dscons dshift_dscons dup_dscons_swap dup_dscons2 dins1_dscons2
  ty_dshift_def tm_dshift_def ty_dsubst1_def tm_dsubst1_def dshift_ctx_def
  ty_dsubst_path tm_dsubst_com kan_ok_def com_path_cof_def
  cshift_com_path_cof csubst1_com_path_cof com_path_tube_dsubst1
  com_path_base_def ty_dsubst_ext tm_dsubst_ext ty_dsubst_comp
  tm_dsubst_comp dctx_id ty_dsubst_dsubst1 ty_dsubst_id T_papp T_plam_wf
  TE_sym E_trans E_com_tube wf_ty_dsubst1 has_ty_dsubst1 has_ty_dshift
  tm_eq_dsubst ty_eq_dsubst_conv wf_ty_incl tm_eq_cof_le wf_path_inv
  split3_eq has_ty_kan ctx_dsubst_shift2 com_path_parts com_path_tube_typed).

(** * The [com] under [Λx] and the type of [com_path] *)

Theorem kan_ok_path_body phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst dswap A)
    (dshift_dim r) (dshift_dim r') (com_path_cof a)
    (com_path_tube a0 a1 a t) (com_path_base b).
Proof. apply (gen Loquat.LibCubical.ComPathTyping.kan_ok_path_body). Qed.

Theorem has_ty_com_path phi Gamma A a0 a1 r r' a t b :
  kan_ok phi Gamma (TPath A a0 a1) r r' a t b ->
  has_ty phi Gamma (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof. apply (gen Loquat.LibCubical.ComPathTyping.has_ty_com_path). Qed.

End Make.
