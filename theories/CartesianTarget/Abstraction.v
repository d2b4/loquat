(** The abstraction of a decoding for C5's evaluation: a type with each
    of its term parts replaced by a variable applied to a dimension and
    to the variables bound above the part ([ty_abs]), and the parts,
    closed over those binders ([ty_parts]); Evaluation.v's [vcom_el]
    composes at a code's decoding through it, the parts valuing the
    variables along the line, so that it evaluates no term of the
    decoding under a changed environment. A renaming changes the parts
    alike and the abstraction not at all.

    Source: Written here, following C4's Abstraction.v
    (CartesianUniverses), with the parts of sums and identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Syntax.
Import ListNotations.

(** * The abstraction *)

(** A context of binders, the innermost first: [true] for a term
    variable, [false] for a dimension. [close_ctx Δ t] closes [t] over
    [Δ] by [lam] and [plam]; [open_ctx Δ f] applies [f], a term of the
    context before [Δ], to [Δ]'s variables, the outermost first. *)
Fixpoint close_ctx (ctx : list bool) (t : tm) : tm :=
  match ctx with
  | [] => t
  | b :: ctx => close_ctx ctx (if b then lam t else plam t)
  end.

Fixpoint open_ctx (ctx : list bool) (f : tm) : tm :=
  match ctx with
  | [] => f
  | true :: ctx => app (tm_ren S (open_ctx ctx f)) (var 0)
  | false :: ctx => papp (tm_dshift (open_ctx ctx f)) (dvar 0)
  end.

(** The term parts of [A] under [Δ], each closed over the binders of
    [A] above it and [Δ], in the order [ty_abs] numbers them. *)
Fixpoint ty_parts (ctx : list bool) (A : ty) : list tm :=
  match A with
  | TPi A B | TSigma A B => ty_parts ctx A ++ ty_parts (true :: ctx) B
  | TPath A a0 a1 => ty_parts (false :: ctx) A ++ [close_ctx ctx a0; close_ctx ctx a1]
  | TGlue a T f B => ty_parts ctx T ++ close_ctx ctx f :: ty_parts ctx B
  | TSum A B => ty_parts ctx A ++ ty_parts ctx B
  | TId A a0 a1 => ty_parts ctx A ++ [close_ctx ctx a0; close_ctx ctx a1]
  | TEl t => [close_ctx ctx t]
  | _ => []
  end.

(** The slot [j] under [Δ]: the term variable [j] before [Δ], a path
    along the dimension [0] before [Δ], applied to that dimension and
    to [Δ]'s variables. *)
Definition tslot (ctx : list bool) (j : nat) : tm := open_ctx ctx (papp (var j) (dvar 0)).

(** [A] under [Δ] with its term parts replaced by the slots from [j]
    on: the type at which [vcom_el] composes at a code (Evaluation.v),
    whose term parts, read along the line, value the slots. *)
Fixpoint ty_abs (ctx : list bool) (j : nat) (A : ty) : ty :=
  match A with
  | TPi A B => TPi (ty_abs ctx j A) (ty_abs (true :: ctx) (j + length (ty_parts ctx A)) B)
  | TSigma A B =>
      TSigma (ty_abs ctx j A) (ty_abs (true :: ctx) (j + length (ty_parts ctx A)) B)
  | TPath A a0 a1 =>
      TPath (ty_abs (false :: ctx) j A) (tslot ctx (j + length (ty_parts (false :: ctx) A)))
        (tslot ctx (S (j + length (ty_parts (false :: ctx) A))))
  | TGlue a T f B =>
      TGlue a (ty_abs ctx j T) (tslot ctx (j + length (ty_parts ctx T)))
        (ty_abs ctx (S (j + length (ty_parts ctx T))) B)
  | TEl t => TEl (tslot ctx j)
  | TSum A B => TSum (ty_abs ctx j A) (ty_abs ctx (j + length (ty_parts ctx A)) B)
  | TId A a0 a1 =>
      TId (ty_abs ctx j A) (tslot ctx (j + length (ty_parts ctx A)))
        (tslot ctx (S (j + length (ty_parts ctx A))))
  | A => A
  end.

(** A renaming of the variables before [Δ], lifted past its term
    binders. *)
Fixpoint upc (ctx : list bool) (xi : nat -> nat) : nat -> nat :=
  match ctx with
  | [] => xi
  | true :: ctx => up_ren (upc ctx xi)
  | false :: ctx => upc ctx xi
  end.

Lemma tm_ren_close_ctx ctx xi t :
  tm_ren xi (close_ctx ctx t) = close_ctx ctx (tm_ren (upc ctx xi) t).
Proof.
  revert t; induction ctx as [| [|] ctx IH]; intros t; simpl; [reflexivity | |];
    rewrite IH; reflexivity.
Qed.

Lemma ty_parts_ren ctx xi A :
  ty_parts ctx (ty_ren (upc ctx xi) A) = map (tm_ren xi) (ty_parts ctx A).
Proof.
  revert ctx; induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | l | t | | | |
      A IHA B IHB | A IHA a0 a1];
    intros ctx; simpl; try reflexivity.
  - rewrite map_app, IHA; f_equal; exact (IHB (true :: ctx)).
  - rewrite map_app, IHA; f_equal; exact (IHB (true :: ctx)).
  - rewrite map_app; f_equal; [exact (IHA (false :: ctx)) |].
    cbn [map]; rewrite !tm_ren_close_ctx; reflexivity.
  - rewrite map_app; cbn [map]; rewrite IHT, IHB, tm_ren_close_ctx; reflexivity.
  - rewrite tm_ren_close_ctx; reflexivity.
  - rewrite map_app, IHA, IHB; reflexivity.
  - rewrite map_app, IHA; cbn [map]; rewrite !tm_ren_close_ctx; reflexivity.
Qed.

Lemma ty_parts_ren_length ctx xi A : length (ty_parts ctx (ty_ren xi A)) = length (ty_parts ctx A).
Proof.
  revert ctx xi; induction A; intros ctx xi; simpl; try reflexivity;
    rewrite ?length_app; cbn [length]; rewrite ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.

(** The abstraction forgets the term parts, so a renaming. *)
Lemma ty_abs_ren ctx j xi A : ty_abs ctx j (ty_ren xi A) = ty_abs ctx j A.
Proof.
  revert ctx j xi; induction A; intros ctx j xi; simpl; try reflexivity;
    rewrite ?ty_parts_ren_length, ?IHA1, ?IHA2, ?IHA; reflexivity.
Qed.