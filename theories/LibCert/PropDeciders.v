(** Certificates of the Dec cells of type theories whose judgments are
    propositions and whose types and terms are of separate sorts, as in
    the cubical rows: a bundle of one [Decider] for each judgment, the
    well-formedness of contexts and of types, typing, and the
    conversion of types and of terms. The domain of each decider holds
    the fragment of the syntax its procedure reads, given by one
    predicate on contexts, types and terms each ([True] for the whole
    syntax), and the presuppositions: a well-formed context, and a
    well-formed type for typing. As in [TypeDeciders.v], a conversion's
    inputs carry the derivations of its two sides, and for terms that
    of their type, since a procedure may need them as arguments.
    [PropDecidersOn] gives the domains of its procedures: a fragment
    that may depend on the context, and the inputs of conversion.

    Source: Written here (owner request of 2026-10-22, recorded in
    docs/process/backlog.md), after LibCert's [TypeDeciders.v].

    System: LibCert. Layer: algorithms.
    Dependencies: LibCert.TypeDeciders.

    License: MIT. *)

From Loquat.LibCert Require Export TypeDeciders.

(** * The inputs of the conversion of terms *)

(** Two terms of a type, the type well-formed, all in a context. *)
Record ConvTmWfIn {ctx ty tm : Type} (WfTy : ctx -> ty -> Prop)
  (Ty : ctx -> tm -> ty -> Prop) : Type := {
  cwt_ctx : ctx; cwt_ty : ty; cwt_l : tm; cwt_r : tm;
  cwt_wf : WfTy cwt_ctx cwt_ty;
  cwt_ty_l : Ty cwt_ctx cwt_l cwt_ty; cwt_ty_r : Ty cwt_ctx cwt_r cwt_ty
}.

Arguments cwt_ctx {ctx ty tm WfTy Ty} _.
Arguments cwt_ty {ctx ty tm WfTy Ty} _.
Arguments cwt_l {ctx ty tm WfTy Ty} _.
Arguments cwt_r {ctx ty tm WfTy Ty} _.
Arguments cwt_wf {ctx ty tm WfTy Ty} _.
Arguments cwt_ty_l {ctx ty tm WfTy Ty} _.
Arguments cwt_ty_r {ctx ty tm WfTy Ty} _.

(** * The bundle *)

(** [FCtx], [FTy] and [FTm] give the fragment; [ConvTm Γ A t u] is the
    conversion of [t] and [u] at [A]. *)
Record PropDeciders {ctx ty tm : Type}
  (FCtx : ctx -> Prop) (FTy : ty -> Prop) (FTm : tm -> Prop)
  (WfCtx : ctx -> Prop) (WfTy : ctx -> ty -> Prop) (Ty : ctx -> tm -> ty -> Prop)
  (ConvTy : ctx -> ty -> ty -> Prop) (ConvTm : ctx -> ty -> tm -> tm -> Prop) :
  Type := {
  pdec_wf_ctx : Decider FCtx WfCtx;
  pdec_wf_ty : Decider (fun '(G, A) => FCtx G /\ FTy A /\ WfCtx G)
    (fun '(G, A) => WfTy G A);
  pdec_typing : Decider
    (fun '(G, t, A) => FCtx G /\ FTy A /\ FTm t /\ WfCtx G /\ WfTy G A)
    (fun '(G, t, A) => Ty G t A);
  pdec_conv_ty : Decider (I := ConvTyIn WfTy) (fun _ => True)
    (fun i => ConvTy (cty_ctx i) (cty_l i) (cty_r i));
  pdec_conv_tm : Decider (I := ConvTmWfIn WfTy Ty) (fun _ => True)
    (fun i => ConvTm (cwt_ctx i) (cwt_ty i) (cwt_l i) (cwt_r i))
}.

(** * The bundle on given domains *)

(** As [PropDeciders], for a procedure whose fragment depends on the
    context, as C2's depends on its cofibration hypotheses, and whose
    conversions are decided on a domain of their inputs, [FConvTy] and
    [FConvTm], read off their context, sides and type, as C2's are
    decided on plain ones. *)
Record PropDecidersOn {ctx ty tm : Type}
  (FCtx : ctx -> Prop) (FTy : ctx -> ty -> Prop) (FTm : ctx -> tm -> Prop)
  (WfCtx : ctx -> Prop) (WfTy : ctx -> ty -> Prop) (Ty : ctx -> tm -> ty -> Prop)
  (FConvTy : ctx -> ty -> ty -> Prop) (FConvTm : ctx -> ty -> tm -> tm -> Prop)
  (ConvTy : ctx -> ty -> ty -> Prop) (ConvTm : ctx -> ty -> tm -> tm -> Prop) :
  Type := {
  pdon_wf_ctx : Decider FCtx WfCtx;
  pdon_wf_ty : Decider (fun '(G, A) => FCtx G /\ FTy G A /\ WfCtx G)
    (fun '(G, A) => WfTy G A);
  pdon_typing : Decider
    (fun '(G, t, A) => FCtx G /\ FTy G A /\ FTm G t /\ WfCtx G /\ WfTy G A)
    (fun '(G, t, A) => Ty G t A);
  pdon_conv_ty : Decider (I := ConvTyIn WfTy)
    (fun i => FConvTy (cty_ctx i) (cty_l i) (cty_r i))
    (fun i => ConvTy (cty_ctx i) (cty_l i) (cty_r i));
  pdon_conv_tm : Decider (I := ConvTmWfIn WfTy Ty)
    (fun i => FConvTm (cwt_ctx i) (cwt_ty i) (cwt_l i) (cwt_r i))
    (fun i => ConvTm (cwt_ctx i) (cwt_ty i) (cwt_l i) (cwt_r i))
}.

(** [PropDeciders] is the case of a fragment that does not see the
    context and of conversions decided on all their inputs. *)
Definition prop_deciders_on {ctx ty tm : Type}
  {FCtx : ctx -> Prop} {FTy : ty -> Prop} {FTm : tm -> Prop}
  {WfCtx : ctx -> Prop} {WfTy : ctx -> ty -> Prop} {Ty : ctx -> tm -> ty -> Prop}
  {ConvTy : ctx -> ty -> ty -> Prop} {ConvTm : ctx -> ty -> tm -> tm -> Prop}
  (d : PropDeciders FCtx FTy FTm WfCtx WfTy Ty ConvTy ConvTm) :
  PropDecidersOn FCtx (fun _ => FTy) (fun _ => FTm) WfCtx WfTy Ty
    (fun _ _ _ => True) (fun _ _ _ _ => True) ConvTy ConvTm :=
  {| pdon_wf_ctx := pdec_wf_ctx _ _ _ _ _ _ _ _ d;
     pdon_wf_ty := pdec_wf_ty _ _ _ _ _ _ _ _ d;
     pdon_typing := pdec_typing _ _ _ _ _ _ _ _ d;
     pdon_conv_ty := pdec_conv_ty _ _ _ _ _ _ _ _ d;
     pdon_conv_tm := pdec_conv_tm _ _ _ _ _ _ _ _ d |}.

(** * Building deciders *)

(** The answer of a decision. *)
Definition sumbool_bool {P Q : Prop} (s : {P} + {Q}) : bool :=
  if s then true else false.

Lemma sumbool_bool_correct {P : Prop} (s : {P} + {~ P}) : sumbool_bool s = true <-> P.
Proof. destruct s as [p | n]; cbn; split; intros H; easy. Qed.

(** A boolean answer when [b] holds, [false] otherwise, so that a
    procedure that asks for [b = true] can run on any input. *)
Definition when_true (b : bool) (k : b = true -> bool) : bool :=
  (if b as b' return b = b' -> bool then fun H => k H else fun _ => false) eq_refl.

Lemma when_true_correct {P : Prop} (b : bool) (k : b = true -> bool) :
  (forall H, k H = true <-> P) -> b = true -> (when_true b k = true <-> P).
Proof. intros Hk Hb; subst b; exact (Hk eq_refl). Qed.
