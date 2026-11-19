(** The branch type of D5-Ind's eliminator as an instance, generic over
    the terms: the branch type for a constructor at parameters [ps] and
    motive [P] is the iterated Π-type of one telescope, the
    constructor's arguments then the induction hypotheses
    ([branch_tele]), and a codomain ([branch_cod]), both under the
    motive and the parameters, the motive outermost, instantiated by
    [P :: ps] ([branch_ty_tele]), so that LogRelMotiveApp.v's
    [PisRel_inst] applies to it; the telescope's entries are an
    argument's type, a recursive argument's type or an induction
    hypothesis's ([branch_tele_cases]), an argument's type at its own
    position ([branch_tele_arg]). With the instances these need:
    by a list with the motive before the parameters, and by the
    variables themselves ([upn_inst_vars], [inst_tele_vars]). Their
    instances at a prefix are BranchInst.v's. Part (i6b3b) of
    docs/plans/d5-families.md.

    Source: Written here, for the branch types of Families/Schema.v,
    after MotiveInst.v's motive type as an instance.

    System: MLTTTarget (row D5-Ind). Layer: syntax.

    License: MIT. *)


From Stdlib Require Import List Lia PeanoNat.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws Lifts.
From Loquat.MLTTTarget.Families Require Import Schema Scoping SchemaLaws MotiveInst.

(** * Instances with the motive before the parameters *)

Section Inst.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

(** Below the length of [ts], an instance by [pre ++ ts] is one by
    [ts]. *)
Lemma inst_app_low pre ts i : i < length ts -> inst (pre ++ ts) i = inst ts i.
Proof.
  intros h; unfold inst; rewrite (inst_from_app_low 0 pre ts i h).
  pose proof (inst_from_app_low 0 nil ts i h) as e; cbn [app] in e; rewrite e; reflexivity.
Qed.

(** The variable past [ts] is instantiated by the entry before them. *)
Lemma inst_cons_top (P : term) ts : inst (P :: ts) (length ts) = P.
Proof.
  unfold inst; change (P :: ts) with ((P :: nil) ++ ts).
  rewrite <- (Nat.add_0_r (length ts)), inst_from_app_high; reflexivity.
Qed.

Lemma subst_inst_cons (P : term) ts t : scoped (length ts) t ->
  subst1 (inst (P :: ts)) t = subst1 (inst ts) t.
Proof.
  intros h; apply h; intros i hi; change (P :: ts) with ((P :: nil) ++ ts).
  exact (inst_app_low _ ts i hi).
Qed.

(** A term lifted past the last [b] of [a + b] instances is
    instantiated by the first [a]. *)
Lemma inst_lift_firstn pre xs a b t : length xs = a + b ->
  subst1 (inst (pre ++ xs)) (lift_by b t) = subst1 (inst (pre ++ firstn a xs)) t.
Proof.
  intros h; rewrite <- (firstn_skipn a xs) at 1; rewrite app_assoc.
  replace b with (length (skipn a xs)) by (rewrite length_skipn; lia).
  apply inst_app_lift.
Qed.

(** Past the last [b] of [a + b] instances, an instance by the first
    [a]. *)
Lemma inst_skip pre xs a b i : length xs = a + b ->
  inst (pre ++ xs) (b + i) = inst (pre ++ firstn a xs) i.
Proof.
  intros h; rewrite <- (firstn_skipn a xs) at 1; rewrite app_assoc.
  replace b with (length (skipn a xs)) by (rewrite length_skipn; lia).
  unfold inst; apply inst_from_app_high.
Qed.

Lemma lift_by_add a b t : lift_by a (lift_by b t) = lift_by (a + b) t.
Proof.
  rewrite !lift_by_as_subst, subst_comp; apply subst_ext; intros i.
  unfold funcomp; rewrite subst_var; f_equal; lia.
Qed.

Lemma nth_vars n k : k < n -> nth k (vars n) fam_dflt = ids (n - S k).
Proof.
  intros h; unfold vars.
  rewrite (nth_indep _ fam_dflt (ids (n - S 0))) by (rewrite length_map, length_seq; exact h).
  rewrite (map_nth (fun i => ids (n - S i))), seq_nth by exact h; reflexivity.
Qed.

Lemma length_vars n : length (vars n) = n.
Proof. unfold vars; rewrite length_map, length_seq; reflexivity. Qed.

(** The variables instantiated by themselves. *)
Lemma upn_inst_vars j n t : scoped (j + n) t -> subst1 (upn_subst j (inst (vars n))) t = t.
Proof.
  intros h; rewrite <- (subst_ids t) at 2; apply h; intros i hi.
  destruct (Nat.lt_ge_cases i j) as [hj|hj]; [apply upn_subst_low; exact hj|].
  replace i with (j + (i - j)) by lia; rewrite upn_subst_high.
  unfold inst; pose proof (inst_from_app_low 0 nil (vars n) (i - j)) as e; cbn [app] in e.
  rewrite e by (rewrite length_vars; lia).
  rewrite length_vars, nth_vars by lia; rewrite lift_by_ids; f_equal; lia.
Qed.

Lemma inst_tele_vars_gen n Dl : forall k, tele_scoped (k + n) Dl ->
  mapi (fun j A => subst1 (upn_subst j (inst (vars n))) A) k Dl = Dl.
Proof.
  induction Dl as [|A Dl IH]; intros k h; cbn in *; [reflexivity|].
  rewrite upn_inst_vars by exact (proj1 h); f_equal; apply IH; exact (proj2 h).
Qed.

Lemma inst_tele_vars n Dl : tele_scoped n Dl -> inst_tele (vars n) Dl = Dl.
Proof. intros h; exact (inst_tele_vars_gen n Dl 0 h). Qed.

Lemma nth_error_mapi {A B : Type} (f : nat -> A -> B) l : forall k r,
  nth_error (mapi f k l) r = option_map (f (k + r)) (nth_error l r).
Proof.
  induction l as [|x l IH]; intros k [|r]; cbn; try reflexivity.
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite IH, Nat.add_succ_r; reflexivity.
Qed.

End Inst.

(** * The branch type as an instance *)

Section BranchTy.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}
  `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
  `{App : HasApp term} `{Sort : HasSort term} `{El : HasEl term}
  `{Lift : HasLift term}
  `{Ind : HasInd term} `{Con : HasCon term} `{Elim : HasElim term}
  {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
  {SoLaws : FormerLaws (Sort := Sort)} {ElLaws : LiftLaws (Lift := Lift) (El := El)}
  {FLaws : FamilyLaws (Ind := Ind) (Con := Con) (Elim := Elim)}.

Variables (d : nat) (D : decl term).

Local Notation np := (length (d_pars D)).

(** The telescope of the branch for [c], under the motive and the
    parameters, the motive outermost: the constructor's arguments,
    then the induction hypotheses. *)
Definition branch_tele (c : ctor term) : list term :=
  arg_tele d D c ++ ih_tele (vars np) (ids np) c.

(** The branch's codomain under the motive, the parameters and the
    telescope. *)
Definition branch_cod (k : nat) (c : ctor term) : term :=
  let n := length (c_args c) in
  let m := length (c_recs c) in
  motive_at (lift_by (n + (m + m)) (ids np))
    (map (fun t => lift_by (m + m) (subst1 (upn_subst n (inst (vars np))) t)) (c_ret c))
    (Con d k (map (lift_by (n + (m + m))) (vars np)) (map (lift_by m) (vars (n + m)))).

Lemma length_branch_tele c :
  length (branch_tele c) = length (c_args c) + (length (c_recs c) + length (c_recs c)).
Proof.
  unfold branch_tele, arg_tele, ih_tele; rewrite !length_app, !length_mapi; lia.
Qed.

(** The branch type at the parameters [ps] and the motive [P]: the
    iterated Π-type of the telescope and the codomain, instantiated by
    [P :: ps]. *)
Lemma branch_ty_tele ps P k c : length ps = np -> ctor_scoped np c ->
  branch_ty d D ps P k c =
  Pis (inst_tele (P :: ps) (branch_tele c))
    (subst1 (upn_subst (length (branch_tele c)) (inst (P :: ps))) (branch_cod k c)).
Proof.
  intros hp hc.
  assert (e1 : map (subst1 (inst (P :: ps))) (vars np) = ps)
    by (rewrite <- hp; exact (inst_vars (P :: nil) ps)).
  assert (e2 : subst1 (inst (P :: ps)) (ids np) = P)
    by (rewrite subst_var, <- hp; apply inst_cons_top).
  transitivity (subst1 (inst (P :: ps)) (branch_ty d D (vars np) (ids np) k c)).
  { rewrite branch_ty_subst by (rewrite ?length_vars; first [reflexivity | assumption]). rewrite e1, e2; reflexivity. }
  unfold branch_ty, branch_tele, branch_cod; cbv zeta.
  rewrite (inst_tele_vars np (arg_tele d D c) (arg_tele_scoped d D c hc)).
  unfold Pis at 1 2; rewrite <- fold_right_app; fold (Pis (arg_tele d D c ++ ih_tele (vars np) (ids np) c)).
  apply Pis_subst.
Qed.

(** The entries of the branch's telescope: an argument's type, a
    recursive argument's type, or an induction hypothesis's. *)
Lemma branch_tele_cases c j T : nth_error (branch_tele c) j = Some T ->
  nth_error (c_args c) j = Some T \/
  (exists r ra, j = length (c_args c) + r /\ nth_error (c_recs c) r = Some ra /\
    T = lift_by r (rec_ty d D (length (c_args c)) ra)) \/
  (exists r ra, j = length (c_args c) + length (c_recs c) + r /\ nth_error (c_recs c) r = Some ra /\
    T = ih_ty (vars np) (ids np) (length (c_args c)) (length (c_recs c)) r ra).
Proof.
  unfold branch_tele, arg_tele, ih_tele; cbv zeta; intros h.
  set (n := length (c_args c)) in *; set (m := length (c_recs c)) in *.
  assert (hl : length (c_args c ++ mapi (fun r ra => lift_by r (rec_ty d D n ra)) 0 (c_recs c)) = n + m)
    by (rewrite length_app, length_mapi; reflexivity).
  destruct (Nat.lt_ge_cases j n) as [h1|h1].
  - left; rewrite nth_error_app1 in h by lia; rewrite nth_error_app1 in h by exact h1; exact h.
  - destruct (Nat.lt_ge_cases j (n + m)) as [h2|h2].
    + right; left; rewrite nth_error_app1 in h by lia.
      rewrite nth_error_app2, nth_error_mapi in h by exact h1; fold n in h.
      exists (j - n); destruct (nth_error (c_recs c) (j - n)) as [ra|] eqn:e; cbn in h; [|discriminate].
      injection h as <-; exists ra; split; [lia|]; split; reflexivity.
    + right; right; rewrite nth_error_app2, hl, nth_error_mapi in h by lia; fold n m in h.
      exists (j - (n + m)); destruct (nth_error (c_recs c) (j - (n + m))) as [ra|] eqn:e;
        cbn in h; [|discriminate].
      injection h as <-; exists ra; split; [lia|]; split; reflexivity.
Qed.

(** An argument's type is the entry of the branch's telescope at its
    position. *)
Lemma branch_tele_arg c j T : nth_error (c_args c) j = Some T -> nth_error (branch_tele c) j = Some T.
Proof.
  intros h; pose proof (nth_error_Some (c_args c) j) as e; rewrite h in e.
  assert (hj : j < length (c_args c)) by (apply e; discriminate).
  unfold branch_tele, arg_tele; cbv zeta; rewrite <- app_assoc, nth_error_app1 by exact hj; exact h.
Qed.

(** A recursive argument's type is the entry of the branch's telescope
    after the arguments and the recursive arguments before it. *)
Lemma branch_tele_rec c r ra : nth_error (c_recs c) r = Some ra ->
  nth_error (branch_tele c) (length (c_args c) + r) = Some (lift_by r (rec_ty d D (length (c_args c)) ra)).
Proof.
  intros h; pose proof (nth_error_Some (c_recs c) r) as e; rewrite h in e.
  assert (hr : r < length (c_recs c)) by (apply e; discriminate).
  unfold branch_tele, arg_tele; cbv zeta.
  rewrite nth_error_app1 by (rewrite length_app, length_mapi; lia).
  rewrite nth_error_app2, Nat.add_comm, Nat.add_sub, nth_error_mapi, h by lia; reflexivity.
Qed.

End BranchTy.
