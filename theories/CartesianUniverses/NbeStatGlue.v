(** The motive of C4's completeness model at path types, Glue types off
    their cofibration and neutral codes (C4's Norm, part (n3d7b3d3c),
    docs/plans/c4-norm.md): the statements at such a type ([cstat])
    from the statements at the premises of [teq_path], [teq_glue] or
    [teq_ne]. Readback at a second derivation from the type takes the
    derivation's premises by inversion at its right closure's head;
    the readback lemmas at these types read its relations directly, so
    no relation is moved by [teq_irrel].

    Source: Written here, after NbeStat.v; no external source.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Equivalences, CartesianUniverses.NbeStat, CartesianUniverses.NbeGluePath,
    CartesianUniverses.NbeNePath, CartesianUniverses.NbeReflectGlue,
    CartesianUniverses.NbeGlueGlue, CartesianUniverses.NbeReflectNe,
    CartesianUniverses.NbePerIrrel, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerCof,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbePerIrrel NbePerSym NbePerExt NbePerCof
  NbeGluePath NbeNePath NbeReflectGlue NbeGlueGlue NbeReflectNe.
From Loquat.CartesianUniverses Require Import Equivalences.
From Loquat.CartesianUniverses Require Export NbeStat.
Import ListNotations.

Section StatGlue.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * The motive at path types *)

Lemma cstat_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA : stage -> dim -> crel)
  (RA0 RA1 : crel) R : cereg rho -> cereg rho' ->
  teq_ l U A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
  teq_ l U A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
  RA0 (ceval a0 rho delta) (ceval a0' rho' delta') ->
  RA1 (ceval a1 rho delta) (ceval a1' rho' delta') ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  (forall sigma r, cstat l U A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (RA sigma r)) ->
  cstat l U A rho (dscons d0 delta) RA0 -> cstat l U A rho (dscons d1 delta) RA1 ->
  cstat l U (TPath A a0 a1) rho delta R.
Proof.
  intros Gr Gr' DA0 DA1 E0 E1 HR SA (FA0 & GA0 & CA0 & BA0) (FA1 & GA1 & CA1 & BA1).
  split; [refine (crefl_path l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ RA RA0 RA1 R
                    Gr Gr' DA0 DA1 E0 E1 HR _ GA0 GA1) |].
  { intros sigma r; exact (proj1 (SA sigma r)). }
  split; [refine (cglue_path l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ RA RA0 RA1 R
                    Gr Gr' DA0 DA1 E0 E1 HR _ GA0 GA1) |].
  { intros sigma r; exact (proj1 (proj2 (SA sigma r))). }
  split; [exact (cdef_path _ _ _ _ RA RA0 RA1 R HR CA0) |].
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  destruct (teq_path_head l U _ _ _ _ _ _ _ _ _ D Hh) as (A2 & b0 & b1 & ->).
  inversion D as [| | | | | ? ? ? ? ? ? ? ? ? ? RA2 RA02 RA12 ? DA2 DA02 DA12 E02 E12 HR2 | | | | | |];
    subst.
  split.
  - refine (crb_path _ _ _ _ _ _ _ _ _ _ RA2 RA02 RA12 RY Gr G HR2 _).
    intros sigma r.
    exact (proj1 (proj2 (proj2 (proj2 (SA sigma r))) _ _ _ _ (DA2 sigma r) ltac:(apply cereg_shift, G))).
  - refine (crbty_path _ _ _ _ _ _ _ _ _ _ RA02 RA12 Gr G _ E02 E12
              (proj1 (BA0 _ _ _ _ DA02 G)) (proj1 (BA1 _ _ _ _ DA12 G))).
    exact (proj2 (proj2 (proj2 (proj2 (SA dshift (dvar 0)))) _ _ _ _ (DA2 dshift (dvar 0))
             ltac:(apply cereg_shift, G))).
Qed.

(** * The motive at Glue types off their cofibration *)

Lemma cstat_glue a T f B rho delta T' f' B' rho' delta' (RB0 : crel) (RB RT RE : stage -> crel) R :
  cereg rho -> cereg rho' -> decide [] (csubst delta a) = false ->
  (forall sigma,
     teq_ l U B (cenv_shift sigma rho) (dcomp sigma delta)
       B' (cenv_shift sigma rho') (dcomp sigma delta') (RB sigma)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     teq_ l U T (cenv_shift sigma rho) (dcomp sigma delta)
       T' (cenv_shift sigma rho') (dcomp sigma delta') (RT sigma)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     RT sigma x x' ->
     RB sigma (capp (cfst (ceval f (cenv_shift sigma rho) (dcomp sigma delta))) x)
       (capp (cfst (ceval f' (cenv_shift sigma rho') (dcomp sigma delta'))) x')) ->
  releq R (fun c c' => creg c /\ creg c' /\
    RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') /\
    forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      RT sigma (comp_shift sigma c) (comp_shift sigma c')) ->
  cstat l U B rho delta RB0 ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cstat l U T (cenv_shift sigma rho) (dcomp sigma delta) (RT sigma)) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     cstat l U (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta) (RE sigma)) ->
  cstat l U (TGlue a T f B) rho delta R.
Proof.
  intros Gr Gr' Ha DB DT Hf HR (FB0 & GB0 & CB0 & BB0) ST SE.
  split; [refine (crefl_glue l U U_creg U_per U_ext U_cof _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT R
                    Gr Gr' DB DT Hf HR FB0 _) |].
  { intros sigma Hs; exact (proj1 (ST sigma Hs)). }
  split; [refine (cglue_glue l U U_creg U_per U_ext U_cof _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT R
                    Gr Gr' DB DT Hf HR GB0 _) |].
  { intros sigma Hs; exact (proj1 (proj2 (ST sigma Hs))). }
  split; [refine (cdef_glue _ _ _ _ RB0 RT R HR CB0 _) |].
  { intros sigma Hs; exact (proj1 (proj2 (proj2 (ST sigma Hs)))). }
  apply (crb_every_head l U U_creg); [exact Ha |]; intros Y rY dY RY D G Hh.
  inversion D as [| | | | | | ? ? ? ? ? ? ? ? ? ? ? ? RB02 RB2 RT2 RT22 ? RE2 Ha2 Ha2' Hd2 DB02 _ DT2 _ _
                  Hu2 _ _ _ HR2 DE2 Hf2 | | | | |]; subst; try lhead_contra Hh; try congruence.
  split.
  - refine (crb_glue _ _ _ _ _ _ _ _ _ _ _ _ RB02 RT2 RY Gr G Ha2 Ha2' Hd2 Hu2 HR2
              (proj1 (BB0 _ _ _ _ DB02 G)) _).
    intros sigma Hs.
    exact (proj1 (proj2 (proj2 (proj2 (ST sigma Hs))) _ _ _ _ (DT2 sigma Hs) ltac:(apply cereg_shift, G))).
  - refine (crbty_glue _ _ _ _ _ _ _ _ _ _ _ _ Gr G Ha2 Ha2' Hd2 (proj2 (BB0 _ _ _ _ DB02 G)) _ _).
    + intros sigma Hs.
      exact (proj2 (proj2 (proj2 (proj2 (ST sigma Hs))) _ _ _ _ (DT2 sigma Hs) ltac:(apply cereg_shift, G))).
    + intros sigma Hs.
      exact (proj1 (proj2 (proj2 (proj2 (SE sigma Hs))) _ _ _ _ (DE2 sigma Hs) ltac:(apply cereg_shift, G))
               _ _ (Hf2 sigma Hs)).
Qed.

(** * The motive at neutral codes *)

Lemma cstat_ne t rho delta t' rho' delta' (Rs : stage -> crel) R : cereg rho -> cereg rho' ->
  teq_ l U (TEl t) rho delta (TEl t') rho' delta' R ->
  (exists e e', ccne (ceval t rho delta) dvar e /\ ccne (ceval t' rho' delta') dvar e' /\
                unlift e = unlift e') ->
  (forall sigma,
     (exists e e', ccne (ceval t rho delta) sigma e /\ ccne (ceval t' rho' delta') sigma e' /\
                   unlift e = unlift e') \/
     (exists A1 delta1 A1' delta1', ccode (ceval t rho delta) sigma A1 delta1 /\
                                    ccode (ceval t' rho' delta') sigma A1' delta1')) ->
  releq R (fun c c' => creg c /\ creg c' /\ forall sigma,
    ((exists e, ccne (ceval t rho delta) sigma e) -> exists x, cnf c sigma x /\ cnf c' sigma x) /\
    ((exists A1 delta1, ccode (ceval t rho delta) sigma A1 delta1) ->
       Rs sigma (comp_shift sigma c) (comp_shift sigma c'))) ->
  (forall sigma A1 delta1 A1' delta1', ccode (ceval t rho delta) sigma A1 delta1 ->
     ccode (ceval t' rho' delta') sigma A1' delta1' ->
     cstat l U A1 (ccode_env (ceval t rho delta) sigma) delta1 (Rs sigma)) ->
  cstat l U (TEl t) rho delta R.
Proof.
  intros Gr Gr' D (e & e' & He & _) Hn HR SS.
  assert (S1 : forall sigma A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 ->
                 cstat l U A1 (ccode_env (ceval t rho delta) sigma) delta1 (Rs sigma)).
  { intros sigma A1 delta1 Hc.
    destruct (Hn sigma) as [(e1 & e1' & He1 & _) | (A2 & delta2 & A2' & delta2' & _ & Hc')].
    - exfalso; apply (ccne_ccode (ceval t rho delta) sigma e1 A1 delta1); [apply cmono_eval, cereg_mono, Gr | exact He1 | exact Hc].
    - exact (SS _ _ _ _ _ Hc Hc'). }
  split; [refine (crefl_ne l U U_creg U_per U_ext U_shift _ _ _ _ _ _ Rs R Gr Gr' D HR _) |].
  { intros sigma A1 delta1 Hc; exact (proj1 (S1 _ _ _ Hc)). }
  split; [refine (cglue_ne l U U_creg U_per U_ext U_shift _ _ _ _ _ _ Rs R Gr Gr' D HR _) |].
  { intros sigma A1 delta1 Hc; exact (proj1 (proj2 (S1 _ _ _ Hc))). }
  split; [refine (cdef_ne _ _ _ Rs R HR _ _) |].
  { intros sigma; destruct (Hn sigma) as [(e1 & _ & He1 & _) | (A1 & delta1 & _ & _ & Hc & _)];
      [left; exists e1; exact He1 | right; exists A1, delta1; exact Hc]. }
  { intros sigma (A1 & delta1 & Hc); exact (proj1 (proj2 (proj2 (S1 _ _ _ Hc)))). }
  pose proof (lhead_ne _ _ _ e (cereg_mono _ Gr) He) as Hl.
  apply (crb_every_head l U U_creg); [exact Hl |]; intros Y rY dY RY DY G Hh.
  inversion DY as [| | | | | | | | | | | ? ? ? ? ? ? Rs2 ? ? ? (e2 & e2' & He2 & He2' & Hu2) _ _ HR2 _ _ _ _];
    subst; try lhead_contra Hh; try lhead_contra Hl.
  split.
  - exact (crb_ne _ _ _ _ _ _ e2 e2' Rs2 RY Gr G He2 He2' HR2).
  - exact (crbty_ne _ _ _ _ _ _ e2 e2' Gr G He2 He2' Hu2).
Qed.

End StatGlue.
