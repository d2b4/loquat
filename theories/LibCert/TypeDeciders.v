(** Certificates of the Dec cells of dependent type theories: a bundle
    of one [Decider] for each judgment, the well-formedness of contexts
    and of types, typing, and the conversion of types and of terms,
    each judgment taken up to [inhabited] so that its derivations, which
    live in [Type], need not be compared. The domain of each decider
    holds what its procedure presupposes: a well-formed context, and a
    well-formed type for typing. A conversion's inputs carry the
    derivations of its two sides, since a procedure may need them as
    data, while a decision of well-formedness may give them only up to
    [inhabited]. A builder makes a bundle from decision procedures in
    the shape D1 to D5 state them, each returning a derivation or a
    refutation of a judgment, or of its [inhabited].

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/backlog.md), after the shape of LogRel-Coq's
    [theories/Decidability.v] at commit 9ca549d, whose one procedure,
    [check], decides typing given derivations of a well-formed context
    and type and returns a derivation or a refutation. D1 restates it
    and writes its other procedures, for well-formedness and
    conversion, to return a derivation or a refutation as it does.

    System: LibCert. Layer: algorithms.

    License: MIT. *)

From Loquat.LibCert Require Export Decider.

(** * The inputs of conversion *)

(** Two types, each well-formed in a context. *)
Record ConvTyIn {ctx term : Type} (WfTy : ctx -> term -> Type) : Type := {
  cty_ctx : ctx; cty_l : term; cty_r : term;
  cty_wf_l : WfTy cty_ctx cty_l; cty_wf_r : WfTy cty_ctx cty_r
}.

(** Two terms, each typed at one type in a context. *)
Record ConvTmIn {ctx term : Type} (Ty : ctx -> term -> term -> Type) : Type := {
  ctm_ctx : ctx; ctm_ty : term; ctm_l : term; ctm_r : term;
  ctm_ty_l : Ty ctm_ctx ctm_l ctm_ty; ctm_ty_r : Ty ctm_ctx ctm_r ctm_ty
}.

Arguments cty_ctx {ctx term WfTy} _.
Arguments cty_l {ctx term WfTy} _.
Arguments cty_r {ctx term WfTy} _.
Arguments cty_wf_l {ctx term WfTy} _.
Arguments cty_wf_r {ctx term WfTy} _.
Arguments ctm_ctx {ctx term Ty} _.
Arguments ctm_ty {ctx term Ty} _.
Arguments ctm_l {ctx term Ty} _.
Arguments ctm_r {ctx term Ty} _.
Arguments ctm_ty_l {ctx term Ty} _.
Arguments ctm_ty_r {ctx term Ty} _.

(** * The bundle *)

(** [ConvTm Γ A t u] is the conversion of [t] and [u] at [A]. *)
Record TypeDeciders {ctx term : Type}
  (WfCtx : ctx -> Type) (WfTy : ctx -> term -> Type) (Ty : ctx -> term -> term -> Type)
  (ConvTy : ctx -> term -> term -> Type) (ConvTm : ctx -> term -> term -> term -> Type) :
  Type := {
  dec_wf_ctx : Decider (fun _ => True) (fun G => inhabited (WfCtx G));
  dec_wf_ty : Decider (fun '(G, _) => inhabited (WfCtx G))
    (fun '(G, A) => inhabited (WfTy G A));
  dec_typing : Decider (fun '(G, _, A) => inhabited (WfCtx G) /\ inhabited (WfTy G A))
    (fun '(G, t, A) => inhabited (Ty G t A));
  dec_conv_ty : Decider (I := ConvTyIn WfTy) (fun _ => True)
    (fun i => inhabited (ConvTy (cty_ctx i) (cty_l i) (cty_r i)));
  dec_conv_tm : Decider (I := ConvTmIn Ty) (fun _ => True)
    (fun i => inhabited (ConvTm (ctm_ctx i) (ctm_ty i) (ctm_l i) (ctm_r i)))
}.

(** * Building a bundle *)

(** The answer of a decision. *)
Definition sum_bool {X Y : Type} (s : X + Y) : bool :=
  match s with inl _ => true | inr _ => false end.

Lemma sum_bool_correct {X : Type} {P : Prop} (s : X + (X -> False)) :
  (inhabited X <-> P) -> (sum_bool s = true <-> P).
Proof.
  intros HX; destruct s as [x | n]; cbn; split; intros H; try discriminate.
  - exact (proj1 HX (inhabits x)).
  - reflexivity.
  - destruct (proj2 HX H) as [x]; destruct (n x).
Qed.

(** A refuted judgment that holds. *)
Lemma refuted {X : Type} {P : Prop} : (inhabited X <-> P) -> (X -> False) -> P -> False.
Proof. intros HX n H; destruct (proj2 HX H) as [x]; exact (n x). Qed.

(** The two forms of a decided judgment: itself, or its [inhabited]. *)
Lemma inh_self (X : Type) : inhabited X <-> inhabited X.
Proof. split; exact (fun x => x). Qed.

Lemma inh_inh (X : Type) : inhabited (inhabited X) <-> inhabited X.
Proof. split; intros [x]; [exact x | exact (inhabits (inhabits x))]. Qed.

Section Build.

Context {ctx term : Type}
  {WfCtx : ctx -> Type} {WfTy : ctx -> term -> Type} {Ty : ctx -> term -> term -> Type}
  {ConvTy : ctx -> term -> term -> Type} {ConvTm : ctx -> term -> term -> term -> Type}.

(** What each procedure decides: the judgment, or its [inhabited]. *)
Context (EWfCtx : ctx -> Type) (EWfTy : ctx -> term -> Type)
  (ETy : ctx -> term -> term -> Type) (EConvTy : ctx -> term -> term -> Type)
  (EConvTm : ctx -> term -> term -> term -> Type).
Context (ewf_ctx : forall G, inhabited (EWfCtx G) <-> inhabited (WfCtx G))
  (ewf_ty : forall G A, inhabited (EWfTy G A) <-> inhabited (WfTy G A))
  (ety : forall G t A, inhabited (ETy G t A) <-> inhabited (Ty G t A))
  (econv_ty : forall G A B, inhabited (EConvTy G A B) <-> inhabited (ConvTy G A B))
  (econv_tm : forall G A t u, inhabited (EConvTm G A t u) <-> inhabited (ConvTm G A t u)).

Context (pwf_ctx : forall G, EWfCtx G + (EWfCtx G -> False))
  (pwf_ty : forall G A, EWfCtx G -> EWfTy G A + (EWfTy G A -> False))
  (pty : forall G t A, EWfCtx G -> EWfTy G A -> ETy G t A + (ETy G t A -> False))
  (pconv_ty : forall G A B, WfTy G A -> WfTy G B -> EConvTy G A B + (EConvTy G A B -> False))
  (pconv_tm : forall G A t u, Ty G t A -> Ty G u A ->
     EConvTm G A t u + (EConvTm G A t u -> False)).

Definition build_deciders : TypeDeciders WfCtx WfTy Ty ConvTy ConvTm.
Proof.
  split.
  - refine {| decide G := sum_bool (pwf_ctx G) |}.
    intros G _; exact (sum_bool_correct _ (ewf_ctx G)).
  - refine {| decide '(G, A) := match pwf_ctx G with
                                | inl e => sum_bool (pwf_ty G A e)
                                | inr _ => false end |}.
    intros [G A] HG; destruct (pwf_ctx G) as [e | n].
    + exact (sum_bool_correct _ (ewf_ty G A)).
    + exfalso; exact (refuted (ewf_ctx G) n HG).
  - refine {| decide '(G, t, A) := match pwf_ctx G with
                                   | inl e => match pwf_ty G A e with
                                              | inl e' => sum_bool (pty G t A e e')
                                              | inr _ => false end
                                   | inr _ => false end |}.
    intros [[G t] A] [HG HA]; destruct (pwf_ctx G) as [e | n].
    + destruct (pwf_ty G A e) as [e' | n'].
      * exact (sum_bool_correct _ (ety G t A)).
      * exfalso; exact (refuted (ewf_ty G A) n' HA).
    + exfalso; exact (refuted (ewf_ctx G) n HG).
  - refine {| decide i := sum_bool (pconv_ty _ _ _ (cty_wf_l i) (cty_wf_r i)) |}.
    intros i _; exact (sum_bool_correct _ (econv_ty _ _ _)).
  - refine {| decide i := sum_bool (pconv_tm _ _ _ _ (ctm_ty_l i) (ctm_ty_r i)) |}.
    intros i _; exact (sum_bool_correct _ (econv_tm _ _ _ _)).
Defined. (* transparent: its deciders run the procedures by reduction *)

End Build.
