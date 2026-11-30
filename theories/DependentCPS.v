(******************************************************************************)
(*   Copyright (c) 2019--2025 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import List.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Syntax.
Require Import Local.Context.
Require Import Local.Intuitionistic.
Require Local.Constructions.

Import ListNotations.

Module TT := Local.Constructions.

(* Let's start with CBV; after that, lets split the file in two, of course. *)

(*

  Some musings (TODO: rewrite or move later)...

  Consider a source term:

    |-
      (let f: (forall T: Type, T -> T) :=
         fun (T: Type) (x: T) =>
           x
       in fun (x: f Set bool) =>
         f bool x) : bool -> bool

  How should this be CPS-translated? We notice we're using f both in type-level
  and in term-level! It's CBV translation (as CBV is the standard one) would be
  as follows:

      k: ~~(bool, ~bool)
    |-k
      k<f>
      { f<T: Type, k: ~~(x: T, ~T)> =
        k<v>
        { v<x: T, k: ~T> =
          k<x>
        }
      }
      { k<f: ~(T: Type, k: ~~(x: T, k: ~T))> =
        k<v>
        { v<x: El(f Set bool), k: ~El(f Set bool)> =
          [f nat x]
        }
      }

  TODO: elaborate on the above! Prove it if possible.
*)

(* -------------------------------------------------------------------------- *)

Local Notation V := void.

(* Quick sketch to help debugging; I will need a proper notation library later
   on. *)

Local Notation "b '{' ts '=' c '}'" :=
  (bind b ts c)
  (at level 200,
   b at level 200,
   format "'[v' b '/' '{'  ts  '=' '/  ' '[' c ']' '/' '}' ']'",
   only printing).

Local Notation "x xs" :=
  (jump x xs)
  (at level 199,
   format "'[v' x xs ']'",
   only printing).

(*
  The dependent CPS language makes a more strict distinction between commands,
  type schemes and arities than the calculus of constructions does. Also, as we
  wish to use negation for small types rather than (as Kennedy does) interpret
  arrow types, we use codes and an interpretation function (à la Tarski). Codes
  may be erased at runtime if so desired, but they could carry information to
  allow for type cases such as done in Idris.

  We start with the a simple CPS translation, unoptimized, based on Plotkin's
  CBV translation, extending it as required with thunks and coproducts.

  TODO: doc! Doc! Doc!
*)

(*
  Grammar:

    K ::= Pi x: K.K | Pi x: U.K | S

    U ::= El(t) | ~(x: U, k: F) | ~F | ~(k: ~(), j: ~())
    F ::= ~U | ~(x: U, x: U) | ~()

    t ::= \x: K.t | t t | s | ...

    v ::= x | t

    T ::= U | F

    b ::= x<v...> | b { x<x: T, ...> = b }

    G ::= . | G, x: U

    D ::= . | D, k: F

  Judgements:

    G |- b : D

  CBV translation, acting on judgements:

    (1) [G |- x : A term] =
      k<x>

    (2) [G |- \x: A.e : (x: A) -> B term] =
      k<f>
      { f<x: El([G |- A : s1 type]), k: ~El([G, x: A |- B : s2 type])> =
        [G, x: A |- e : B term]
      }

    (3) [G |- f e : B[e/x] term] =
      [G |- f : (x: A) -> B term]
      { k<f: El([G |- A -> B : s1 type])> =
        [G |- e : A term]
        { k<v: El([G |- A : s2 type])> =
          f<v, k>
        }
      }

    (4) [G |- iset : type 0 type] =
      iset

    (5) [G |- type n : type (1 + n) type] =
      type n

  Type system:




*)

Axiom code_iset: pseudoterm.
Axiom code_type: nat -> pseudoterm.

Axiom ISET: nat -> pseudoterm.
Axiom TYPE: nat -> pseudoterm.

(* -------------------------------------------------------------------------- *)

Definition PIVOT: pseudoterm :=
  jump 1 [bound 2; bound 0].

Definition CBV_VAR n: pseudoterm :=
  (jump 0 [bound (S n)]).

Definition CBV_ABS b kt vt: pseudoterm :=
  (bind (jump 1 [bound 0]) [kt; vt] b).

Definition CBV_APP b c ft vt: pseudoterm :=
  (bind b [ft] (bind c [vt] PIVOT)).

Inductive cbv_dcps: TT.env -> TT.term -> TT.term -> pseudoterm -> Prop :=
  | cbv_dcps_term_var:
    forall g d n t,
    TT.infer TT.std (TT.valid_env g) ->
    item (d, t) g n ->
    (* TODO: restrict to terms, please! *)
    cbv_dcps g (TT.bound n) (lift (1 + n) 0 t)
      (CBV_VAR n)

  | cbv_dcps_term_abs:
    (* TODO: restrict to terms, please! *)
    forall g t e u b,
    cbv_dcps (TT.decl_var t :: g) e u b ->
    (* TODO: review and fix types. *)
    cbv_dcps g (TT.abstraction t e) (TT.pi t u)
      (CBV_ABS (lift 1 2 b) V V)

  | cbv_dcps_term_app:
    (* TODO: restrict to terms, please! *)
    forall g f e t u v b c,
    cbv_dcps g f (TT.pi t u) b ->
    cbv_dcps g e t c ->
    v = subst e 0 u ->
    (* TODO: review and fix types. *)
    cbv_dcps g (TT.application f e) v
      (CBV_APP (lift 1 1 b) (lift 2 1 c) void void)

  (* ------------------------------------------ *)

  | cbv_dcps_type_iset:
    forall g,
    TT.infer TT.std (TT.valid_env g) ->
    cbv_dcps g (TT.sort_term (TT.iset)) (TT.sort_term (TT.type 0))
      code_iset

  | cbv_dcps_type_type:
    forall g n,
    TT.infer TT.std (TT.valid_env g) ->
    cbv_dcps g (TT.sort_term (TT.type n)) (TT.sort_term (TT.type (1 + n)))
      (code_type n)
.

Lemma cbv_dcps_domain_is_valid:
  forall g e t b,
  cbv_dcps g e t b ->
  TT.infer TT.std (TT.typing g e t).
Proof.
  induction 1.
  - now apply TT.typing_bound with (d, t) t.
  - apply TT.typing_abs.
    assumption.
  - apply TT.typing_app with t u.
    + assumption.
    + assumption.
    + assumption.
  - now apply TT.typing_iset.
  - now apply TT.typing_type.
Qed.

(* -------------------------------------------------------------------------- *)

Inductive env: Set :=
  | env_nil: env
  (* TODO *).

Variant typing_judgement: Set :=
  | valid_env (g: env)
  (* | valid_subst (s: @substitution pseudoterm) (g: env) (g: env) *)
  | typing_val (g: env) (v: pseudoterm) (t: pseudoterm)
  | typing_coval (g: env) (v: pseudoterm) (t: pseudoterm)
  | typing_cmd (g: env) (b: pseudoterm)
  | typing_type (g: env) (t: pseudoterm)
  | typing_cotype (g: env) (t: pseudoterm)
  | typing_kind (g: env) (t: pseudoterm).

Inductive has_type: env -> nat -> pseudoterm -> Prop :=
  .

Inductive has_cotype: env -> nat -> pseudoterm -> Prop :=
  .

Inductive infer: typing_judgement -> Prop :=
  (*
      D |- k : U     G |- x : U
    -----------------------------
           G |- k<x> : D
  *)
  | typing_cmd_f_intro:
    forall g k x f,
    infer (valid_env g) ->
    infer (typing_coval g (bound k) (negation [f])) ->
    infer (typing_val g x f) ->
    infer (typing_cmd g (jump (bound k) [x]))
  (*
      G |- b : (D, k: U)     G, x := @(k: ~U).b |- c : D
    ------------------------------------------------------
                 G |- b { k<x: U> = c } : D
  *)
  | typing_cmd_f_elim:
    forall g b t c,
    (* TODO *)
    infer (typing_cmd g (bind b [t] c))

  | typing_val_bound:
    forall g n u,
    infer (valid_env g) ->
    has_type g n u ->
    infer (typing_val g (bound n) u)
  | typing_coval_bound:
    forall g n f,
    infer (valid_env g) ->
    has_cotype g n f ->
    infer (typing_coval g (bound n) f)

  | valid_env_nil:
    infer (valid_env env_nil).

(* Lets check some stuff for typing preservation... *)

Inductive dcps_cbv_env: TT.env -> TT.term -> env -> Prop :=
  .

Goal
  forall g e t b,
  cbv_dcps g e t b ->
  forall g',
  dcps_cbv_env g t g' ->
  infer (typing_cmd g' b).
Proof.
  induction 1; intros.
  - unfold CBV_VAR.
    admit.
  - unfold CBV_ABS.
    admit.
  - unfold CBV_APP.
    admit.
  - admit.
  - admit.
Admitted.
