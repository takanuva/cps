(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import List.
Require Import Relations.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Conversion.

Import ListNotations.

Section CTS.

  Context {S: Set}.

  Structure CTS: Type := {
    cts_ax: S -> S -> Prop;
    cts_rule: S -> S -> S -> Prop;
    cts_cumul: S -> S -> Prop
  }.

  Local Notation A := cts_ax.
  Local Notation R := cts_rule.
  Local Notation C := cts_cumul.

  (* TODO: are we using this...? *)

  Structure subsystem (X: CTS) (Y: CTS): Prop := {
    subsystem_ax:
      forall s1 s2,
      A X s1 s2 -> A Y s1 s2;
    subsystme_rule:
      forall s1 s2 s3,
      R X s1 s2 s3 -> R Y s1 s2 s3;
    subsystem_cumul:
      forall s1 s2,
      C X s1 s2 -> C Y s1 s2
  }.

  (* TODO: do we need this closure...? *)

  Definition cumul_closure (X: CTS): CTS := {|
    A s1 s2 :=
      exists2 s2',
      A X s1 s2' & rt(C X) s2' s2;
    R s1 s2 s3 :=
      exists2 s1',
      rt(C X) s1 s1' & exists2 s2',
        rt(C X) s2 s2' & exists2 s3',
          rt(C X) s3 s3' & R X s1' s2' s3';
    C :=
      C X
  |}.

  Structure minimum_ax X r1 r2 s2 s2': Prop := {
    minimum_ax1:
      A X r1 r2;
    minimum_ax2:
      rt(C X) r2 s2;
    minimum_ax3:
      rt(C X) r2 s2'
  }.

  Structure minimum_rule X r1 r2 r3 s3 s3': Prop := {
    minimum_rule1:
      R X r1 r2 r3;
    minimum_rule2:
      rt(C X) r3 s3;
    minimum_ruel3:
      rt(C X) r3 s3'
  }.

  Structure local_minimum (X: CTS): Prop := {
    local_minimum_ax:
      forall s1 s2,
      A X s1 s2 ->
      forall s1' s2',
      A X s1' s2' ->
      forall r1,
      rt(C X) r1 s1 ->
      rt(C X) r1 s1' ->
      exists r2,
      minimum_ax X r1 r2 s2 s2';
    local_minimum_rule:
      forall s1 s2 s3,
      R X s1 s2 s3 ->
      forall s1' s2' s3',
      R X s1' s2' s3' ->
      forall r1,
      rt(C X) r1 s1 ->
      rt(C X) r1 s1' ->
      forall r2,
      rt(C X) r2 s2 ->
      rt(C X) r2 s2' ->
      exists r3,
      minimum_rule X r1 r2 r3 s3 s3'
  }.

End CTS.

Global Arguments CTS S: clear implicits.

(* -------------------------------------------------------------------------- *)

Section Cumulativity.

  Variable R: typing_equivalence.

  (* As Luo defines it, the smallest partial order over terms with regard to
     conversion (here R) such that:
     - iset <= type 0 <= type 1 <= ...;
     - if U1 <= U2, Pi x: T.U1 <= Pi x: T.U2;   (pi types are covariant!)
     - if T1 <= T2 and U1 <= U2, Sigma x: T1.U1 <= Sigma x: T2.U2.

     TODO: please check that A <= A' and B <= B' implies A + B <= A' + B'...
     this means that we have to relax rules on branches of matches, we can check
     how the MetaCoq project does that! I do believe, though, that it should be
     admissible.

     TODO: I really wanna tweak this definition so that I do not allow reduction
     in it, separating the concerns... but still, this is the one given by Luo,
     Bowman, and Assaf (the latter on the "A calculus of Constructions with
     Explicit Subtyping" paper). *)

  Inductive cumul: env -> relation term :=
    | cumul_refl:
      forall g e1 e2,
      R g e1 e2 ->
      cumul g e1 e2
    | cumul_trans:
      forall g e1 e2 e3,
      cumul g e1 e2 ->
      cumul g e2 e3 ->
      cumul g e1 e3
    | cumul_iset:
      forall g n,
      cumul g iset (type n)
    | cumul_type:
      forall g n m,
      n < m ->
      cumul g (type n) (type m)
    | cumul_pi:
      forall g t u1 u2,
      cumul (decl_var t g) u1 u2 ->
      cumul g (pi t u1) (pi t u2)
    (* TODO: cumulativity for sigma, plus check coproducts. *).

  Hypothesis R_is_equiv: forall g, equivalence (R g).

  Lemma cumul_pi_inv:
    forall g t u1 u2,
    cumul g (pi t u1) (pi t u2) ->
    cumul (decl_var t g) u1 u2.
  Proof.
    intros.
    admit.
  Admitted.

  Lemma cumul_antisym:
    forall g e1 e2,
    cumul g e1 e2 ->
    cumul g e2 e1 ->
    R g e1 e2.
  Proof.
    induction 1; intros.
    - assumption.
    - apply equiv_trans with e2.
      + apply R_is_equiv.
      + apply IHcumul1.
        now apply cumul_trans with e3.
      + apply IHcumul2.
        now apply cumul_trans with e1.
    - (* Of course H can't happen. *)
      exfalso.
      admit.
    - (* Ditto! *)
      exfalso.
      admit.
    - apply cumul_pi_inv in H0.
      specialize (IHcumul H0).
      (* Now by congruence, great. *)
      admit.
  Admitted.

End Cumulativity.

Definition std: typing_equivalence :=
  cumul conv.
