(** Parts (t1) and (t2) of docs/plans/d4-d5-cons.md: the translation
    of D5's terms into C5's types ([tr_ty]) and terms ([tr_tm]), and
    its commutation with renaming ([tr_ren]) and with substitution
    ([tr_subst]), the substitution translated pointwise, for a
    substitution none of whose terms is a type former ([not_type]). Every former goes to its
    namesake, the codes to C5's codes, and the annotations of D5's
    terms are dropped. D5's identity type [Id A x y] goes to C5's
    [TId A y x], ends swapped, so that D5's J, based at [x] with its
    motive over [y] and [e : Id A x y], is C5's J, based at the right
    end with its motive over the singleton type, the motive's two
    variables read off the singleton's pair ([sing_subst]). D5's
    [natrec] step, a function, is applied to the two variables of C5's
    ([step_app]). A term in the place of a type goes to [TUnit], and a
    type in the place of a term to [tstar], cases that typing rules out.
    Source: Written here, by the route of the owner's decision of
    2026-11-16 (docs/process/decisions-archive.md): D4's and D5's Cons
    under univalence by a translation into C5.
    System: MLTTTarget_to_CartesianTarget. Layer: syntax.
    License: MIT. *)
From Loquat.MLTTTarget Require Import AutoSubst.Ast AutoSubst.AstSubst.
From Loquat.CartesianTarget Require Syntax SyntaxLaws SubstLaws KanEquations.

Module C := Loquat.CartesianTarget.Syntax.

(** Two variables from one of a Σ type: [P]'s [y] and [e] as the first
    and second components of the variable of the singleton type. *)
Definition sing_subst : nat -> C.tm :=
  fun n => match n with 0 => C.snd (C.var 0) | 1 => C.fst (C.var 0) | S (S k) => C.var (S k) end.

(** A function [hs] applied to the two variables of C5's [natrec] step. *)
Definition step_app (hs : C.tm) : C.tm :=
  C.app (C.app (C.tm_ren S (C.tm_ren S hs)) (C.var 1)) (C.var 0).

Fixpoint tr_ty (t : term) : C.ty :=
  match t with
  | tSort l => C.TU l
  | tProd A B => C.TPi (tr_ty A) (tr_ty B)
  | tNat => C.TNat
  | tEmpty => C.TEmpty
  | tSig A B => C.TSigma (tr_ty A) (tr_ty B)
  | tId A x y => C.TId (tr_ty A) (tr_tm y) (tr_tm x)
  | tUnit => C.TUnit
  | tBool => C.TBool
  | tSum A B => C.TSum (tr_ty A) (tr_ty B)
  | tEl a => C.TEl (tr_tm a)
  | _ => C.TUnit
  end
with tr_tm (t : term) : C.tm :=
  match t with
  | tRel n => C.var n
  | tLambda _ u => C.lam (tr_tm u)
  | tApp u v => C.app (tr_tm u) (tr_tm v)
  | tZero => C.tzero
  | tSucc n => C.tsucc (tr_tm n)
  | tNatElim P hz hs n => C.natrec (tr_ty P) (tr_tm hz) (step_app (tr_tm hs)) (tr_tm n)
  | tEmptyElim P e => C.emptyrec (tr_ty P) (tr_tm e)
  | tPair _ _ a b => C.pair (tr_tm a) (tr_tm b)
  | tFst u => C.fst (tr_tm u)
  | tSnd u => C.snd (tr_tm u)
  | tRefl _ x => KanEquations.trefl (tr_tm x)
  | tIdElim A _ P hr _ e => C.idJ (tr_ty A) (C.ty_subst sing_subst (tr_ty P)) (tr_tm hr) (tr_tm e)
  | tTt => C.tstar
  | tTrue => C.ttrue
  | tFalse => C.tfalse
  | tBoolElim P ht hf b => C.tif (tr_ty P) (tr_tm b) (tr_tm ht) (tr_tm hf)
  | tInl _ _ a => C.tinl (tr_tm a)
  | tInr _ _ b => C.tinr (tr_tm b)
  | tSumElim _ _ P hl hr s => C.sumrec (tr_ty P) (tr_tm hl) (tr_tm hr) (tr_tm s)
  | cU l j => C.cU l j
  | cNat l => C.cnat l
  | cEmpty l => C.cempty l
  | cProd a b => C.cpi (tr_tm a) (tr_tm b)
  | cSig a b => C.csigma (tr_tm a) (tr_tm b)
  | cId a x y => C.cid (tr_tm a) (tr_tm y) (tr_tm x)
  | cUnit l => C.cunit l
  | cBool l => C.cbool l
  | cSum a b => C.csum (tr_tm a) (tr_tm b)
  | cLift a => C.clift (tr_tm a)
  | _ => C.tstar
  end.

Lemma up_ren_pointwise xi zeta : (forall n, zeta n = xi n) -> forall n, Renamings.up_ren zeta n = upRen_term_term xi n.
Proof. intros H [|n]; cbn; [reflexivity | now rewrite H]. Qed.

Lemma step_app_ren zeta h :
  C.tm_ren (Renamings.up_ren (Renamings.up_ren zeta)) (step_app h) = step_app (C.tm_ren zeta h).
Proof.
  unfold step_app; cbn [C.tm_ren].
  rewrite !(proj2 SyntaxLaws.ren_comp_all); f_equal; f_equal; apply (proj2 SyntaxLaws.ren_ext_all); reflexivity.
Qed.

Lemma sing_subst_ren zeta P :
  C.ty_ren (Renamings.up_ren zeta) (C.ty_subst sing_subst P)
  = C.ty_subst sing_subst (C.ty_ren (Renamings.up_ren (Renamings.up_ren zeta)) P).
Proof.
  rewrite (proj1 SubstLaws.ren_subst_all), (proj1 SubstLaws.subst_ren_all).
  apply (proj1 SubstLaws.subst_ext_all); intros [|[|n]]; reflexivity.
Qed.

Lemma trefl_ren zeta a : C.tm_ren zeta (KanEquations.trefl a) = KanEquations.trefl (C.tm_ren zeta a).
Proof.
  unfold KanEquations.trefl, C.tm_dshift; cbn [C.tm_ren].
  rewrite (proj2 SyntaxLaws.dsubst_ren_all); reflexivity.
Qed.

(** The translation commutes with renaming. *)
Theorem tr_ren t : forall xi zeta, (forall n, zeta n = xi n) ->
  tr_ty (ren_term xi t) = C.ty_ren zeta (tr_ty t) /\ tr_tm (ren_term xi t) = C.tm_ren zeta (tr_tm t).
Proof.
  induction t; intros xi zeta H; cbn [ren_term tr_ty tr_tm C.ty_ren C.tm_ren]; split; try reflexivity.
  all: rewrite ?step_app_ren, ?sing_subst_ren, ?trefl_ren, ?H.
  all: repeat match goal with
    | IH : forall xi zeta, (forall n, zeta n = xi n) -> _ /\ _ |- _ =>
        let H1 := fresh in let H2 := fresh in let H3 := fresh in let H4 := fresh in let H5 := fresh in
        pose proof (IH _ _ H) as [H1 H2];
        pose proof (IH _ _ (up_ren_pointwise _ _ H)) as [H3 H4];
        pose proof (IH _ _ (up_ren_pointwise _ _ (up_ren_pointwise _ _ H))) as [H5 _];
        clear IH; rewrite ?H1, ?H2, ?H3, ?H4, ?H5
    end.
  all: reflexivity.
Qed.

Corollary tr_ty_ren xi A : tr_ty (ren_term xi A) = C.ty_ren xi (tr_ty A).
Proof. exact (proj1 (tr_ren A xi xi (fun _ => eq_refl))). Qed.

Corollary tr_tm_ren xi t : tr_tm (ren_term xi t) = C.tm_ren xi (tr_tm t).
Proof. exact (proj2 (tr_ren t xi xi (fun _ => eq_refl))). Qed.

(** D5's identity type of [A] from [x] to [y] is C5's from [y] to [x]. *)
Example tr_id A x y : tr_ty (tId A x y) = C.TId (tr_ty A) (tr_tm y) (tr_tm x).
Proof. reflexivity. Qed.

(** * Substitution *)

Lemma up_subst_pointwise sigma tau : (forall n, tau n = tr_tm (sigma n)) ->
  forall n, C.up tau n = tr_tm (up_term_term sigma n).
Proof. intros H [|n]; [reflexivity |]; cbn; rewrite H; symmetry; apply tr_tm_ren. Qed.

Lemma tm_subst_var_ren xi t : C.tm_subst (fun n => C.var (xi n)) t = C.tm_ren xi t.
Proof. rewrite <- (SubstLaws.tm_subst_id (C.tm_ren xi t)), SubstLaws.tm_subst_ren; reflexivity. Qed.

Lemma step_app_subst tau h :
  C.tm_subst (C.up (C.up tau)) (step_app h) = step_app (C.tm_subst tau h).
Proof.
  unfold step_app; cbn [C.tm_subst].
  rewrite !SubstLaws.tm_subst_ren, !SubstLaws.tm_ren_subst; reflexivity.
Qed.

Lemma sing_subst_subst tau P :
  C.ty_subst (C.up tau) (C.ty_subst sing_subst P)
  = C.ty_subst sing_subst (C.ty_subst (C.up (C.up tau)) P).
Proof.
  rewrite !SubstLaws.ty_subst_comp; apply SubstLaws.ty_subst_ext; intros [|[|n]]; try reflexivity.
  cbn; unfold C.up; cbn; rewrite !SubstLaws.tm_subst_ren; symmetry; exact (tm_subst_var_ren S (tau n)).
Qed.

Lemma trefl_subst tau a : C.tm_subst tau (KanEquations.trefl a) = KanEquations.trefl (C.tm_subst tau a).
Proof. unfold KanEquations.trefl; cbn [C.tm_subst]; now rewrite SubstLaws.tm_subst_dshift. Qed.

(** No term of a substitution is a type former, as no well-typed term
    of D5 is one: a variable in the place of a type, which goes to
    [TUnit], then stays there under the substitution. *)
Definition not_type (u : term) : Prop := tr_ty u = C.TUnit.

Lemma up_not_type sigma : (forall n, not_type (sigma n)) ->
  forall n, not_type (up_term_term sigma n).
Proof.
  unfold not_type; intros H [|n]; [reflexivity |]; cbn; unfold core.funcomp.
  now rewrite tr_ty_ren, H.
Qed.

(** The translation commutes with substitution. *)
Theorem tr_subst t : forall sigma tau, (forall k, not_type (sigma k)) ->
  (forall k, tau k = tr_tm (sigma k)) ->
  tr_ty (subst_term sigma t) = C.ty_subst tau (tr_ty t) /\ tr_tm (subst_term sigma t) = C.tm_subst tau (tr_tm t).
Proof.
  induction t; intros sigma tau N H; cbn [subst_term tr_ty tr_tm C.ty_subst C.tm_subst]; split; try reflexivity.
  all: rewrite ?step_app_subst, ?sing_subst_subst, ?trefl_subst, ?H; try apply N.
  all: repeat match goal with
    | IH : forall sigma tau, (forall k, not_type (sigma k)) -> (forall j, tau j = tr_tm (sigma j)) -> _ /\ _ |- _ =>
        let H1 := fresh in let H2 := fresh in let H3 := fresh in let H4 := fresh in let H5 := fresh in
        pose proof (IH _ _ N H) as [H1 H2];
        pose proof (IH _ _ (up_not_type _ N) (up_subst_pointwise _ _ H)) as [H3 H4];
        pose proof (IH _ _ (up_not_type _ (up_not_type _ N))
          (up_subst_pointwise _ _ (up_subst_pointwise _ _ H))) as [H5 _];
        clear IH; rewrite ?H1, ?H2, ?H3, ?H4, ?H5
    end.
  all: reflexivity.
Qed.

Corollary tr_ty_subst sigma A : (forall n, not_type (sigma n)) ->
  tr_ty (subst_term sigma A) = C.ty_subst (fun n => tr_tm (sigma n)) (tr_ty A).
Proof. intros N; exact (proj1 (tr_subst A sigma _ N (fun _ => eq_refl))). Qed.

Corollary tr_tm_subst sigma t : (forall n, not_type (sigma n)) ->
  tr_tm (subst_term sigma t) = C.tm_subst (fun n => tr_tm (sigma n)) (tr_tm t).
Proof. intros N; exact (proj2 (tr_subst t sigma _ N (fun _ => eq_refl))). Qed.
