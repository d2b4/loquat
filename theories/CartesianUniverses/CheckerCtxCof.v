(** Contexts of closures under cofibration hypotheses, and the closures
    of variables, for C4's checker, which reads types as closures of the
    completeness model (decisions.md, 2026-11-07, part (e3c)). A
    variable's closure is its closure in the context, renamed into the
    whole context, and is related to the variable's type in every
    related context ([crel_lookup]). Under the hypotheses [φ], closures
    are related to a context of types face by face: as many, with
    regular environments, and on each face of [φ] that unification
    solves, their instances at its unifier related to the context's
    ([crel_ctx_cof]); a variable's closure is then related to its type
    face by face ([crel_lookup_cof]). Under no hypotheses, a closure is
    related to a type face by face exactly when it is related to it
    ([crel_ty_cof_nil]), and likewise a context ([crel_ctx_cof_nil]). Part (e3d3a) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after C3's CheckerCases.v
    (CartesianCircle), whose [lookup] reads a variable's type off a
    context of types, and C4's FaceDecision.v for the faces.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbeFiberEq NbeUnatOfTeq NbeRenLaws NbeSemDsubst
  NbeSemComplete ContextLaws CheckerCtx CheckerConv CheckerConvFaces.
Import ListNotations.

(** * Closures of variables *)

(** A closure whose environment is renamed. *)
Definition clo_ren (xi : nat -> nat) (C : clo) : clo :=
  let '(A, rho, delta) := C in (A, cenv_ren xi rho, delta).

(** The closure of the variable [n] of a context of closures, renamed
    into the whole context, as [in_ctx] renames the type of a variable. *)
Fixpoint clo_lookup (D : list clo) (n : nat) : option clo :=
  match D, n with
  | [], _ => None
  | C :: _, 0 => Some (clo_ren S C)
  | _ :: D, S n => option_map (clo_ren S) (clo_lookup D n)
  end.

(** A closure related to a type stays related once its environment and
    stage are replaced by equal ones, the environment regular. *)
Lemma crel_ty_eenv Gamma T A rho rho' delta delta' : cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  crel_ty Gamma T (A, rho, delta) -> crel_ty Gamma T (A, rho', delta').
Proof.
  intros Gr' E Q (Gr & l & HP); split; [exact Gr' |]; exists l; intros xi.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) (cereg_ren _ _ Gr) (cereg_cenv_ctx _ _)
    (cereg_ren _ _ Gr') (fun k => comp_eq_refl _) (seq_refl _) (ceenv_ren _ _ _ E) Q (HP xi)).
Qed.

(** Weakening: a closure related to [T] at [Γ], renamed past one more
    variable, is related to [T] renamed at [B :: Γ]. *)
Lemma crel_ty_wk Gamma B T C : crel_ty Gamma T C -> crel_ty (B :: Gamma) (ty_ren S T) (clo_ren S C).
Proof.
  destruct C as [[A rho] delta]; intros (Gr & l & HP); split; [exact (cereg_ren _ _ Gr) |].
  exists l; intros xi; apply (proj2 (cteq_ty_ren_l _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _)
    (cereg_ren _ _ (cereg_ren _ _ Gr)))).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) (cereg_ren _ _ Gr) (cereg_cenv_ctx _ _)
    (cereg_ren _ _ (cereg_ren _ _ Gr)) (fun k => comp_eq_refl _) (seq_refl _)
    (ceenv_sym _ _ (ceenv_ren_comp _ _ _)) (seq_refl _) (HP (fun k => xi (S k)))).
Qed.

(** A variable of a context of types related to one of closures has its
    type related to the variable's closure. *)
Theorem crel_lookup Gamma D n T : crel_ctx Gamma D -> in_ctx Gamma n T ->
  exists C, clo_lookup D n = Some C /\ crel_ty Gamma T C.
Proof.
  intros H Hn; revert D H; induction Hn as [Gamma A | Gamma A B n Hn IH];
    intros [| C D] H; try contradiction; destruct H as [H HC].
  - exists (clo_ren S C); split; [reflexivity | exact (crel_ty_wk _ _ _ _ HC)].
  - destruct (IH D H) as (C' & E & HC'); exists (clo_ren S C'); cbn; rewrite E.
    split; [reflexivity | exact (crel_ty_wk _ _ _ _ HC')].
Qed.

Lemma crel_ctx_length Gamma D : crel_ctx Gamma D -> length D = length Gamma.
Proof.
  revert D; induction Gamma as [| A Gamma IH]; intros [| C D] H; try contradiction.
  - reflexivity.
  - cbn; f_equal; exact (IH _ (proj1 H)).
Qed.

Lemma clo_lookup_none D n : clo_lookup D n = None -> length D <= n.
Proof.
  revert n; induction D as [| C D IH]; intros n E; [apply le_0_n |].
  destruct n as [| n]; cbn in E; [discriminate |].
  destruct (clo_lookup D n) eqn:E'; [discriminate |]; cbn; apply le_n_S, IH, E'.
Qed.

Lemma clo_lookup_some D n C : clo_lookup D n = Some C -> n < length D.
Proof.
  revert n C; induction D as [| C0 D IH]; intros n C E; [destruct n; discriminate |].
  destruct n as [| n]; cbn in E |- *; [apply le_n_S, le_0_n |].
  destruct (clo_lookup D n) eqn:E'; [| discriminate]; apply le_n_S, (IH _ _ E').
Qed.

Lemma in_ctx_lt Gamma n : n < length Gamma -> exists T, in_ctx Gamma n T.
Proof.
  revert n; induction Gamma as [| A Gamma IH]; intros [| n] H; cbn in H; [inversion H | inversion H | |].
  - exists (ty_ren S A); constructor.
  - destruct (IH n (le_S_n _ _ H)) as (T & HT); exists (ty_ren S T); constructor; exact HT.
Qed.

(** * Contexts under hypotheses *)

(** The closures [D] related to the context [Γ] under [φ]: as many, with
    regular environments, and on each face of [φ] that unification
    solves, their instances at its unifier related to [Γ]'s. *)
Definition crel_ctx_face Gamma D (F : list eqn) : Prop :=
  match solve dvar F with
  | Some theta => crel_ctx (dctx theta Gamma) (map (clo_at theta) D)
  | None => True
  end.

Definition crel_ctx_cof phi Gamma D : Prop :=
  length D = length Gamma /\ Forall clo_reg D /\ Forall (crel_ctx_face Gamma D) (choices (map nf phi)).

(** A variable's closure, read off the instances of the context at a
    stage, is the instance of its closure there. *)
Lemma clo_lookup_at s D n :
  match clo_lookup (map (clo_at s) D) n, clo_lookup D n with
  | Some (A', r', d'), Some (A, r, d) => A' = A /\ ceenv r' (cenv_shift s r) /\ d' = dcomp s d
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert n; induction D as [| [[A rho] delta] D IH]; intros [| n]; cbn; try exact I.
  - split; [reflexivity | split; [exact (ceenv_sym _ _ (ceenv_shift_ren _ _ _)) | reflexivity]].
  - specialize (IH n); destruct (clo_lookup (map (clo_at s) D) n) as [[[A' r'] d'] |],
      (clo_lookup D n) as [[[A1 r1] d1] |]; cbn; try contradiction; [| exact I].
    destruct IH as (-> & E & ->); split; [reflexivity | split; [| reflexivity]].
    exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ E) (ceenv_sym _ _ (ceenv_shift_ren _ _ _))).
Qed.

Lemma clo_reg_lookup D n C : Forall clo_reg D -> clo_lookup D n = Some C -> clo_reg C.
Proof.
  revert n C; induction D as [| [[A rho] delta] D IH]; intros [| n] C HD E; cbn in E; try discriminate.
  - injection E as <-; exact (cereg_ren _ _ (Forall_inv HD)).
  - destruct (clo_lookup D n) as [[[A1 r1] d1] |] eqn:E1; [| discriminate]; injection E as <-.
    exact (cereg_ren _ _ (IH _ _ (Forall_inv_tail HD) E1)).
Qed.

(** Under [φ], a variable's type is related to its closure. *)
Theorem crel_lookup_cof phi Gamma D n T : crel_ctx_cof phi Gamma D -> in_ctx Gamma n T ->
  exists C, clo_lookup D n = Some C /\ crel_ty_cof phi Gamma T C.
Proof.
  intros (HL & HR & HF) Hn.
  destruct (clo_lookup D n) as [C |] eqn:E.
  - exists C; split; [reflexivity | split; [exact (clo_reg_lookup _ _ _ HR E) |]]; rewrite Forall_forall in HF |- *.
    intros F HFi; specialize (HF F HFi); unfold crel_ctx_face, crel_face in *.
    destruct (solve dvar F) as [theta |]; [| exact I].
    destruct (crel_lookup _ _ _ _ HF (in_ctx_dsubst theta _ _ _ Hn)) as (C' & E' & HC').
    pose proof (clo_lookup_at theta D n) as Hat; rewrite E', E in Hat.
    pose proof (clo_reg_lookup _ _ _ HR E) as GC.
    destruct C as [[A r] d], C' as [[A' r'] d']; destruct Hat as (-> & Er & ->); cbn.
    exact (crel_ty_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GC) Er (seq_refl _) HC').
  - exfalso; apply clo_lookup_none in E; rewrite HL in E.
    clear -Hn E; induction Hn; cbn in E; [inversion E | apply IHHn, le_S_n, E].
Qed.

(** * Under no hypotheses *)

(** Under no hypotheses, a closure is related to a type face by face
    exactly when it is related to it. *)
Lemma crel_ty_cof_nil Gamma T C : crel_ty Gamma T C -> crel_ty_cof [] Gamma T C.
Proof.
  destruct C as [[A rho] delta]; intros HC; split; [exact (proj1 HC) |]; constructor; [| constructor].
  unfold crel_face; cbn [solve]; rewrite dctx_id, ty_dsubst_id.
  exact (crel_ty_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (proj1 HC)) (ceenv_sym _ _ (ceenv_shift_dvar _ (proj1 HC)))
    (seq_sym _ _ (dcomp_id_l _)) HC).
Qed.

Lemma crel_ty_of_cof_nil Gamma T C : crel_ty_cof [] Gamma T C -> crel_ty Gamma T C.
Proof.
  destruct C as [[A rho] delta]; intros (_ & HC); apply Forall_inv in HC.
  unfold crel_face in HC; cbn [solve] in HC; rewrite dctx_id, ty_dsubst_id in HC.
  assert (G : cereg rho) by exact (proj1 HC).
  exact (crel_ty_eenv _ _ _ _ _ _ _ G (ceenv_shift_dvar _ G) (dcomp_id_l _) HC).
Qed.

(** Under no hypotheses, contexts related to closures are related face
    by face. *)
Theorem crel_ctx_cof_nil Gamma D : crel_ctx Gamma D -> crel_ctx_cof [] Gamma D.
Proof.
  intros H; split; [exact (crel_ctx_length _ _ H) | split].
  - exact (crel_ctx_reg _ _ H).
  - constructor; [| constructor]; unfold crel_ctx_face; cbn [solve]; rewrite dctx_id.
    revert D H; induction Gamma as [| A Gamma IH]; intros [| [[B rho] delta] D] H; try contradiction;
      [exact I |]; destruct H as [H HC]; split; [exact (IH _ H) |].
    pose proof (Forall_inv (proj2 (crel_ty_cof_nil _ _ _ HC))) as HF; unfold crel_face in HF; cbn [solve] in HF.
    rewrite dctx_id, ty_dsubst_id in HF; exact HF.
Qed.

(** And conversely. *)
Theorem crel_ctx_of_cof_nil Gamma D : crel_ctx_cof [] Gamma D -> crel_ctx Gamma D.
Proof.
  intros (_ & HR & HF); apply Forall_inv in HF; unfold crel_ctx_face in HF; cbn [solve] in HF; rewrite dctx_id in HF.
  revert D HR HF; induction Gamma as [| A Gamma IH]; intros [| [[B rho] delta] D] HR HF; try contradiction; [exact I |].
  destruct HF as [HF HC]; inversion HR as [| ? ? G HR']; split; [exact (IH _ HR' HF) |].
  exact (crel_ty_eenv _ _ _ _ _ _ _ G (ceenv_shift_dvar _ G) (dcomp_id_l _) HC).
Qed.

(** * Examples *)

(** The closures of a context of one boolean are related to it under no
    hypotheses, face by face. *)
Example crel_ctx_cof_bool : crel_ctx_cof [] [TBool] (ctx_clo [TBool]).
Proof. apply crel_ctx_cof_nil, crel_ctx_bool. Qed.
