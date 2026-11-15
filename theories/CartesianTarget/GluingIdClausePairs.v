(** The tube of a composition at an identity type in C5's gluing
    family, at the consistent clauses of its cofibration, for part
    (n5d5c6c2) of C5's Norm (docs/plans/c5-norm.md): where the tube
    reads a pair at a clause, at the clause's unifier it is the pair of a
    cofibration and a path typed at the line's path type, constant under
    the cofibration and glued there ([gip_clause], from GluingIdPart.v's
    [gip_tube]); and over the list of clauses, those cofibrations and
    paths as functions of the clause ([gip_clauses]), by a choice at each
    clause of a finite list ([clause_choice]), as GluingComIdClauses.v's
    [com_id_pair_clauses] takes them.

    Source: Written here, following C5's GluingIdPart.v and
    GluingComIdClauses.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingIdPart.
Import ListNotations.

(** * A choice at each clause of a list *)

Lemma clause_eq_dec (C C' : list Normal.eqn) : {C = C'} + {C <> C'}.
Proof. repeat decide equality. Qed.

Lemma clause_choice {B : Type} (d : B) (P : list Normal.eqn -> B -> Prop) Cs :
  (forall C, In C Cs -> exists v, P C v) -> exists f, forall C, In C Cs -> P C (f C).
Proof.
  induction Cs as [| C0 Cs IH]; intros H; [exists (fun _ => d); intros _ [] |].
  destruct (H C0 (or_introl eq_refl)) as (v & Hv).
  destruct (IH (fun C HC => H C (or_intror HC))) as (f & Hf).
  exists (fun C => if clause_eq_dec C C0 then v else f C).
  intros C HC; destruct (clause_eq_dec C C0) as [-> | Hne]; [exact Hv |].
  destruct HC as [<- | HC]; [contradiction | exact (Hf C HC)].
Qed.

Section Clauses.
Variables (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TId A a0 a1) rho delta Delta A' r r' a t b T Bm).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (L : ty) (e0 e1 : tm) (PA PP : (nat -> nat) -> stage -> gtype) (EA EP : (nat -> nat) -> stage -> gterm).
Hypotheses (DA : forall xi s, glu l A (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DP : forall xi s, glu l (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PP xi s) (EP xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TId L e0 e1))
  (Hs : gid_parts A a0 a1 Eg Dg PA EA PP (dshift_ctx Delta) L e0 e1).

Local Notation Y := (TPath (ty_dshift A) a0 a1).
Local Notation X := (TPath (ty_dshift L) e0 e1).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).

Let gip_tube := gip_tube l A a0 a1 rho delta Delta A' r r' a t b T Bm G H L e0 e1 PA PP EA EP DA DP QL Hs.

(** * At the clauses of the cofibration *)

Local Notation W th := (dctx th (dshift_ctx Delta)).
Local Notation Cs := (stuck_clauses (csubst delta a)).
Local Notation tc C := (ctube T rho delta (NbeStageCases.face_stage C dvar) (face_mgu C 0)).

Lemma clause_dscons C : forall n, dscons (face_mgu C 0) (NbeStageCases.face_stage C dvar) n = face_mgu C n.
Proof. intros [| i]; [reflexivity | exact (dcomp_id_r _ i)]. Qed.

(** The tube at a consistent clause, where it reads a pair, at the
    clause's unifier. *)
Lemma gip_clause C cf' : In C Cs -> clause_ok C = true -> cidp (tc C) cf' ->
  exists cf p, entails [cf] cf' /\ entails [cf'] cf /\
    has_ty [] (W (face_mgu C)) p (ty_dsubst (face_mgu C) X) /\
    tm_eq [] (W (face_mgu C)) (tm_dsubst (face_mgu C) t) (idpair cf p) (ty_dsubst (face_mgu C) (TId L e0 e1)) /\
    tm_eq [cf] (W (face_mgu C)) p (tm_dsubst (face_mgu C) (plam (tm_dshift e0))) (ty_dsubst (face_mgu C) X) /\
    gl l Y (Es (NbeStageCases.face_stage C dvar)) (Dp (NbeStageCases.face_stage C dvar) (face_mgu C 0))
      (W (face_mgu C)) (ty_dsubst (face_mgu C) X) p (cidpath (tc C)).
Proof.
  intros HC Hok Hp.
  assert (HC' : In C (stuck_clauses (csubst (dcomp dvar delta) a)))
    by (rewrite (csubst_ext _ _ _ (dcomp_id_l delta)); exact HC).
  destruct (gip_tube _ _ cf' (NbeStageCases.face_stage_sat a delta dvar C HC' Hok) Hp)
    as (cf & p & H1 & H2 & Eu & Ep & Hg).
  pose proof (clause_dscons C) as Eth.
  assert (Ec : dctx (NbeStageCases.face_stage C dvar) Delta = W (face_mgu C)).
  { rewrite <- (dctx_dscons_dshift (face_mgu C 0)); apply map_ext; intros Z.
    exact (proj1 dsubst_ext_all Z _ _ Eth). }
  rewrite Ec, !(proj1 dsubst_ext_all _ _ _ Eth), !(proj2 dsubst_ext_all _ _ _ Eth) in *.
  exists cf, p; split; [exact H1 | split; [exact H2 | split; [exact (gl_typed _ _ _ _ _ _ _ _ Hg) |]]].
  split; [exact Eu | split; [exact Ep | exact Hg]].
Qed.

(** At every consistent clause where the tube reads a pair, the
    cofibrations and paths of the pairs, as functions of the clause. *)
Theorem gip_clauses : (forall C, In C Cs -> clause_ok C = true -> exists cf', cidp (tc C) cf') ->
  exists (c : list Normal.eqn -> cof) (p : list Normal.eqn -> tm), forall C, In C Cs -> clause_ok C = true ->
    (exists cf', cidp (tc C) cf' /\ entails [c C] cf' /\ entails [cf'] (c C)) /\
    has_ty [] (W (face_mgu C)) (p C) (ty_dsubst (face_mgu C) X) /\
    tm_eq [] (W (face_mgu C)) (tm_dsubst (face_mgu C) t) (idpair (c C) (p C)) (ty_dsubst (face_mgu C) (TId L e0 e1)) /\
    tm_eq [c C] (W (face_mgu C)) (p C) (tm_dsubst (face_mgu C) (plam (tm_dshift e0))) (ty_dsubst (face_mgu C) X) /\
    gl l Y (Es (NbeStageCases.face_stage C dvar)) (Dp (NbeStageCases.face_stage C dvar) (face_mgu C 0))
      (W (face_mgu C)) (ty_dsubst (face_mgu C) X) (p C) (cidpath (tc C)).
Proof.
  intros Hp.
  destruct (clause_choice (cbot, var 0) (fun C v => clause_ok C = true ->
    (exists cf', cidp (tc C) cf' /\ entails [Datatypes.fst v] cf' /\ entails [cf'] (Datatypes.fst v)) /\
    has_ty [] (W (face_mgu C)) (Datatypes.snd v) (ty_dsubst (face_mgu C) X) /\
    tm_eq [] (W (face_mgu C)) (tm_dsubst (face_mgu C) t) (idpair (Datatypes.fst v) (Datatypes.snd v)) (ty_dsubst (face_mgu C) (TId L e0 e1)) /\
    tm_eq [Datatypes.fst v] (W (face_mgu C)) (Datatypes.snd v) (tm_dsubst (face_mgu C) (plam (tm_dshift e0))) (ty_dsubst (face_mgu C) X) /\
    gl l Y (Es (NbeStageCases.face_stage C dvar)) (Dp (NbeStageCases.face_stage C dvar) (face_mgu C 0))
      (W (face_mgu C)) (ty_dsubst (face_mgu C) X) (Datatypes.snd v) (cidpath (tc C))) Cs) as (f & Hf).
  - intros C HC; destruct (clause_ok C) eqn:Hok; [| exists (cbot, var 0); discriminate].
    destruct (Hp C HC Hok) as (cf' & Hc).
    destruct (gip_clause C cf' HC Hok Hc) as (cf & p & H1 & H2 & Hp' & Eu & Ep & Hg).
    exists (cf, p); intros _; cbn [Datatypes.fst Datatypes.snd].
    split; [exists cf'; split; [exact Hc | split; [exact H1 | exact H2]] |].
    split; [exact Hp' | split; [exact Eu | split; [exact Ep | exact Hg]]].
  - exists (fun C => Datatypes.fst (f C)), (fun C => Datatypes.snd (f C)); intros C HC Hok; exact (Hf C HC Hok).
Qed.
End Clauses.
