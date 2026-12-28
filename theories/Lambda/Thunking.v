(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import Lia.
Require Import List.
Require Import Arith.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.AbstractRewriting.
Require Import Local.Substitution.
Require Import Local.Lambda.Calculus.

Import ListNotations.

(* Contents (TODO: properly document):
   - The IS4 calculus (see "On an intuitionistic modal logic");
   - A Hilbert-style proof system for intuitionistic S4;
   - Proof that IS4 is sound and complete for the Hilbert system;
   - Girard's translation from the STLC into IS4 (thunking translation);
   - Proof that Girard's translation allows us to simulate CBN in IS4 (CBV);
   - Proof that Girard's translation preserves and reflects types.

   TODO: we should make a CPS translation from IS4 into the CPS-calculus, and
   show that we can decompose the CBN translation into thunking, CBV and some
   simplification through reduction.
*)


(* TODO: might wanna move this lemma, I think. *)

Lemma forall2_pointwise:
  forall T U,
  forall P: T -> U -> Prop,
  forall ts us,
  length ts = length us ->
  (forall n t u,
   item t ts n ->
   item u us n ->
   P t u) ->
  Forall2 P ts us.
Proof.
  induction ts; intros.
  - destruct us.
    + constructor.
    + exfalso.
      inversion H.
  - destruct us.
    + exfalso.
      inversion H.
    + constructor.
      * apply H0 with 0.
        --- constructor.
        --- constructor.
      * apply IHts; intros.
        --- simpl in H.
            now inversion H.
        --- apply H0 with (S n).
            +++ now constructor 2.
            +++ now constructor 2.
Qed.

(* TODO: this one too!!! Also, rename, please? *)

Lemma forall2_into_pointwise:
  forall T U,
  forall P: T -> U -> Prop,
  forall ts us,
  Forall2 P ts us ->
  forall n t u,
  item t ts n ->
  item u us n ->
  P t u.
Proof.
  induction 1; simpl; intros.
  - exfalso.
    inversion H.
  - dependent destruction H1.
    + dependent destruction H2.
      assumption.
    + dependent destruction H2.
      now apply IHForall2 with n.
Qed.

Module IS4.

  Inductive type: Set :=
    | base
    | arrow (a: type) (b: type)
    | box (a: type).

  Inductive term: Set :=
    | bound (n: nat)
    | abstraction (t: type) (b: term)
    | application (f: term) (x: term)
    | cobind (es: list term) (f: term)
    | epsilon (e: term).

  Coercion bound: nat >-> term.

  Lemma term_deepind:
    forall P: term -> Prop,
    forall f1: (forall n, P (bound n)),
    forall f2: (forall t b,
                P b -> P (abstraction t b)),
    forall f3: (forall f x,
                P f ->
                P x ->
                P (application f x)),
    forall f4: (forall es f,
                Forall P es ->
                P f ->
                P (cobind es f)),
    forall f5: (forall e,
                P e ->
                P (epsilon e)),
    forall t,
    P t.
  Proof.
    do 6 intro.
    fix IH 1.
    destruct t.
    - apply f1.
    - now apply f2.
    - now apply f3.
    - apply f4.
      + clear - IH.
        induction es.
        * constructor.
        * now constructor.
      + apply IH.
    - now apply f5.
  Qed.

  Fixpoint traverse g k e: term :=
    match e with
    | bound n =>
      g k n
    | abstraction t b =>
      abstraction t (traverse g (S k) b)
    | application f x =>
      application (traverse g k f) (traverse g k x)
    | cobind es f =>
      cobind (map (traverse g k) es) (traverse g (k + length es) f)
    | epsilon e =>
      epsilon (traverse g k e)
    end.

  Global Instance is4_dbVar: dbVar term :=
    bound.

  Global Instance is4_dbTraverse: dbTraverse term term :=
    traverse.

  Global Instance is4_dbVarLaws: dbVarLaws term.
  Proof.
    split; auto.
  Qed.

  Global Instance is4_dbTraverseLaws: dbTraverseLaws term term.
  Proof.
    split; intros.
    - unfold Substitution.traverse, is4_dbTraverse.
      generalize dependent k.
      induction x using term_deepind; simpl; intros.
      + apply H.
      + f_equal.
        apply IHx.
      + f_equal.
        * apply IHx1.
        * apply IHx2.
      + f_equal.
        * clear H IHx x.
          induction H0; simpl; auto.
          now f_equal.
        * apply IHx.
      + f_equal.
        apply IHx.
    - specialize (H k (bound n)).
      assumption.
    - unfold Substitution.traverse, is4_dbTraverse.
      generalize dependent j.
      generalize dependent k.
      induction x using term_deepind; simpl; intros.
      + now specialize (H 0 n).
      + f_equal.
        apply IHx; intros.
        replace (l + S k) with (S l + k) by lia.
        replace (l + S j) with (S l + j) by lia.
        apply H.
      + f_equal.
        * now apply IHx1.
        * now apply IHx2.
      + f_equal.
        * clear IHx x.
          induction H; simpl; auto.
          f_equal; auto.
        * apply IHx; intros.
          replace (l + (k + length es)) with ((length es + l) + k) by lia.
          replace (l + (j + length es)) with ((length es + l) + j) by lia.
          apply H0.
      + f_equal.
        now apply IHx.
    - unfold Substitution.traverse, is4_dbTraverse.
      generalize dependent k.
      induction x using term_deepind; simpl; intros.
      + reflexivity.
      + f_equal.
        apply IHx.
      + f_equal.
        * apply IHx1.
        * apply IHx2.
      + f_equal.
        * clear IHx x.
          induction H; simpl; auto.
          f_equal; auto.
        * rewrite map_length.
          apply IHx.
      + f_equal.
        apply IHx.
  Qed.

  Definition env: Set :=
    list type.

  Inductive boxed: type -> Prop :=
    | is_box:
      forall t,
      boxed (box t).

  Inductive typing: env -> term -> type -> Prop :=
    | typing_bound:
      forall g n t,
      item t g n ->
      typing g n t
    | typing_abstraction:
      forall g t b s,
      typing (t :: g) b s ->
      typing g (abstraction t b) (arrow t s)
    | typing_application:
      forall g t s f x,
      typing g f (arrow t s) ->
      typing g x t ->
      typing g (application f x) s
    | typing_cobind:
      forall g d es f t,
      typing d f t ->
      Forall2 (fun t f => typing g f t /\ boxed t) d es ->
      typing g (cobind es f) (box t)
    | typing_epsilon:
      forall g e t,
      typing g e (box t) ->
      typing g (epsilon e) t.

  Inductive subst_typing: substitution -> env -> env -> Prop :=
    | subst_typing_ids:
      forall g,
      subst_typing subst_ids g g
    | subst_typing_lift:
      forall t g,
      subst_typing (subst_lift 1) (t :: g) g
    | subst_typing_comp:
      forall g g1 g2 g3 f,
      subst_typing f g2 g3 ->
      subst_typing g g1 g2 ->
      subst_typing (subst_comp f g) g1 g3
    | subst_typing_cons:
      forall g1 g2 f e t,
      subst_typing f g1 g2 ->
      typing g1 e t ->
      subst_typing (subst_cons e f) g1 (t :: g2)
    | subst_typing_extensional:
      forall g1 g2 f g, 
      subst_typing f g1 g2 ->
      subst_equiv f g ->
      subst_typing g g1 g2.

  Fixpoint size (x: term): nat :=
    match x with
    | bound n =>
      1
    | abstraction t e =>
      1 + size e
    | application f e =>
      1 + size f + size e
    | cobind es f =>
      1 + fold_right Nat.add (size f) (map size es)
    | epsilon e =>
      1 + size e
    end.

  Lemma typing_inst:
    forall g1 e t,
    typing g1 e t ->
    forall g2 f,
    subst_typing f g2 g1 ->
    typing g2 (inst f e) t.
  Proof.
    intros.
    (* Let us prepare, the induction follows by the size of e[f]... *)
    remember (size (inst f e)) as n.
    generalize dependent f.
    generalize dependent g2.
    generalize dependent t.
    generalize dependent e.
    generalize dependent g1.
    (* There we go. *)
    induction n using lt_wf_ind; intros.
    (* Now, case analysis on the proof tree. *)
    destruct H0.
    - admit.
    - generalize dependent Heqn.
      change (inst f (abstraction t b)) with
        (abstraction t (f 1 b)); sigma; simpl.
      intros; subst.
      constructor.
      eapply H; try reflexivity.
      + lia.
      + eassumption.
      + admit.
    - generalize dependent Heqn.
      change (inst f (application f0 x)) with
        (application (inst f f0) (inst f x)); simpl.
      intros; subst.
      econstructor.
      + eapply H; try reflexivity.
        * lia.
        * eassumption.
        * assumption.
      + eapply H; try reflexivity.
        * lia.
        * eassumption.
        * assumption.
    - generalize dependent Heqn.
      change (inst f (cobind es f0)) with
        (cobind (map (inst f) es) (f (length es) f0)); simpl.
      intros; subst.
      econstructor.
      + sigma.
        eapply H; try reflexivity.
        * clear; sigma.
          generalize (inst (subst_upn (length es) f) f0); intros.
          induction es; simpl; lia.
        * eassumption.
        * admit.
      + admit.
    - generalize dependent Heqn.
      change (inst f (epsilon e)) with
        (epsilon (inst f e)); simpl.
      intros; subst.
      constructor.
      eapply H; try reflexivity.
      + lia.
      + eassumption.
      + assumption.
  Admitted.

  Inductive value: term -> Prop :=
    | value_bound:
      forall n,
      value (bound n)
    | value_abstraction:
      forall t e,
      value (abstraction t e)
    | value_cobind:
      forall vs f,
      Forall value vs ->
      value (cobind vs f).

  Inductive not_free: nat -> term -> Prop :=
    | not_free_bound:
      forall n m,
      n <> m -> not_free n m
    | not_free_abstraction:
      forall t b n,
      not_free (S n) b ->
      not_free n (abstraction t b)
    | not_free_application:
      forall f x n,
      not_free n f ->
      not_free n x ->
      not_free n (application f x)
    | not_free_cobind:
      forall es f n,
      Forall (not_free n) es ->
      not_free (length es + n) f ->
      not_free n (cobind es f)
    | not_free_epsilon:
      forall e n,
      not_free n e ->
      not_free n (epsilon e).

  Definition free (n: nat) (e: term): Prop :=
    ~not_free n e.

  Inductive step: term -> term -> Prop :=
    | step_beta:
      forall t e v,
      value v ->
      step (application (abstraction t e) v) (subst v 0 e)
    | step_force:
      forall vs f,
      Forall value vs ->
      step (epsilon (cobind vs f)) (subst_app vs subst_ids 0 f)
    | step_abstraction:
      forall t e1 e2,
      step e1 e2 ->
      step (abstraction t e1) (abstraction t e2)
    | step_application_left:
      forall f1 f2 e,
      step f1 f2 ->
      step (application f1 e) (application f2 e)
    | step_application_right:
      forall f e1 e2,
      step e1 e2 ->
      step (application f e1) (application f e2)
    | step_cobind_args:
      forall es1 es2 f,
      step_in_list step es1 es2 ->
      step (cobind es1 f) (cobind es2 f)
    | step_cobind_body:
      forall es f1 f2,
      step f1 f2 ->
      step (cobind es f1) (cobind es f2)
    | step_epsilon:
      forall e1 e2,
      step e1 e2 ->
      step (epsilon e1) (epsilon e2).

  Lemma t_step_abstraction:
    forall t e1 e2,
    t(step) e1 e2 ->
    t(step) (abstraction t e1) (abstraction t e2).
  Proof.
    induction 1.
    - apply t_step.
      now constructor.
    - eapply t_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma t_step_application_left:
    forall f1 f2 e,
    t(step) f1 f2 ->
    t(step) (application f1 e) (application f2 e).
  Proof.
    induction 1.
    - apply t_step.
      now constructor.
    - eapply t_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma t_step_application_right:
    forall f e1 e2,
    t(step) e1 e2 ->
    t(step) (application f e1) (application f e2).
  Proof.
    induction 1.
    - apply t_step.
      now constructor.
    - eapply t_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma t_step_cobind_body:
    forall es f1 f2,
    t(step) f1 f2 ->
    t(step) (cobind es f1) (cobind es f2).
  Proof.
    induction 1.
    - apply t_step.
      now constructor.
    - eapply t_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma rt_step_abstraction:
    forall t e1 e2,
    rt(step) e1 e2 ->
    rt(step) (abstraction t e1) (abstraction t e2).
  Proof.
    induction 1.
    - apply rt_step.
      now constructor.
    - apply rt_refl.
    - eapply rt_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma rt_step_application_left:
    forall f1 f2 e,
    rt(step) f1 f2 ->
    rt(step) (application f1 e) (application f2 e).
  Proof.
    induction 1.
    - apply rt_step.
      now constructor.
    - apply rt_refl.
    - eapply rt_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma rt_step_application_right:
    forall f e1 e2,
    rt(step) e1 e2 ->
    rt(step) (application f e1) (application f e2).
  Proof.
    induction 1.
    - apply rt_step.
      now constructor.
    - apply rt_refl.
    - eapply rt_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma rt_step_cobind_body:
    forall es f1 f2,
    rt(step) f1 f2 ->
    rt(step) (cobind es f1) (cobind es f2).
  Proof.
    induction 1.
    - apply rt_step.
      now constructor.
    - apply rt_refl.
    - eapply rt_trans.
      + eassumption.
      + eassumption.
  Qed.

  Lemma box_subst_typing:
    forall es g g',
    Forall2 (fun t f => typing g f t /\ boxed t) g' es ->
    subst_typing (subst_app es subst_ids) g (g' ++ g).
  Proof.
    intros.
    pose proof forall2_into_pointwise.
    specialize (H0 _ _ _ _ _ H).
    apply Forall2_length in H.
    generalize dependent g'.
    generalize dependent g.
    induction es; simpl; intros.
    - destruct g'.
      + clear H; simpl.
        apply IS4.subst_typing_extensional with subst_ids.
        * constructor.
        * now sigma.
      + exfalso.
        inversion H.
    - destruct g'.
      + exfalso.
        inversion H.
      + simpl in H |- *.
        apply IS4.subst_typing_extensional with
          (subst_cons a (subst_app es subst_ids)).
        * constructor.
          --- apply IHes; auto; intros.
              apply H0 with (S n).
              +++ now constructor.
              +++ now constructor.
          --- apply H0 with 0.
              +++ constructor.
              +++ constructor.
        * now sigma.
  Qed.

  Lemma typing_step:
    forall e f,
    step e f ->
    forall g t,
    typing g e t ->
    typing g f t.
  Proof.
    fix IH 3.
    destruct 1; intros.
    - dependent destruction H0.
      dependent destruction H0_.
      sigma.
      apply typing_inst with (t0 :: g).
      + assumption.
      + constructor.
        * constructor.
        * assumption.
    - dependent destruction H0.
      dependent destruction H0.
      sigma.
      apply box_subst_typing in H1.
      apply typing_inst with (d ++ g).
      + admit.
      + assumption.
    - dependent destruction H0.
      constructor.
      now apply IH with e1.
    - dependent destruction H0.
      constructor 3 with t.
      + now apply IH with f1.
      + assumption.
    - dependent destruction H0.
      constructor 3 with t.
      + assumption.
      + now apply IH with e1.
    - dependent destruction H0.
      constructor 4 with d.
      + assumption.
      + clear H0 t f.
        generalize dependent d.
        generalize dependent g.
        induction H; intros.
        * dependent destruction H1.
          destruct H0.
          constructor; auto.
          split; auto.
          now apply IH with t.
        * dependent destruction H1.
          destruct H0.
          specialize (IHstep_in_list _ _ H1).
          now constructor.
    - dependent destruction H0.
      constructor 4 with d.
      + now apply IH with f1.
      + assumption.
    - dependent destruction H0.
      constructor.
      now apply IH with e1.
  Admitted.

End IS4.

Module HS.

  (* Hilbert-style deduction system for IS4. This formulation is based on an
     earlier work I have done with some of my students at UDESC, which can be
     found in here https://github.com/funcao/LML. *)

  Notation formula := IS4.type.
  Notation theory := IS4.env.
  Notation base := IS4.base.
  Notation arrow := IS4.arrow.
  Notation box := IS4.box.

  Inductive axiom: Set :=
    | ax1: formula -> formula -> axiom
    | ax2: formula -> formula -> formula -> axiom
    | axK: formula -> formula -> axiom
    | axT: formula -> axiom
    | axK4: formula -> axiom.

  Definition instantiate (a: axiom): formula :=
    match a with
    | ax1 x y =>
      (* x -> (y -> x) *)
      arrow x (arrow y x)
    | ax2 x y z =>
      (* (x -> (y -> z)) -> ((x -> y) -> (x -> z)) *)
      arrow (arrow x (arrow y z)) (arrow (arrow x y) (arrow x z))
    | axK x y =>
      (* [](x -> y) -> ([]x -> []y) *)
      arrow (box (arrow x y)) (arrow (box x) (box y))
    | axT x =>
      (* []x -> x *)
      arrow (box x) x
    | axK4 x =>
      (* []x -> [][]x *)
      arrow (box x) (box (box x))
    end.

  Inductive deduction: theory -> formula -> Prop :=
    | deduction_premise:
      forall t f,
      In f t ->
      deduction t f
    | deduction_axiom:
      forall t a,
      deduction t (instantiate a)
    | deduction_modus_ponens:
      forall t f g,
      deduction t (arrow f g) ->
      deduction t f ->
      deduction t g
    | deduction_necessity:
      forall t f,
      deduction [] f ->
      deduction t (box f).

  (* Helper lemmas cause Hilbert-style proof systems are a pain. *)

  Lemma deduction_ax1:
    forall g p q,
    deduction g p ->
    deduction g (arrow q p).
  Proof.
    intros.
    apply deduction_modus_ponens with p.
    - apply deduction_axiom with (a := ax1 p q).
    - assumption.
  Qed.

  Lemma deduction_ax2:
    forall g p q r,
    deduction g (arrow p (arrow q r)) ->
    deduction g (arrow p q) ->
    deduction g (arrow p r).
  Proof.
    intros.
    assert (deduction g (instantiate (ax2 p q r))).
    - apply deduction_axiom.
    - assert (deduction g (arrow (arrow p q) (arrow p r))).
      + now apply deduction_modus_ponens with (arrow p (arrow q r)).
      + now apply deduction_modus_ponens with (arrow p q).
  Qed.

  Lemma deduction_axK:
    forall g p q,
    deduction g (box (arrow p q)) ->
    deduction g (box p) ->
    deduction g (box q).
  Proof.
    intros.
    apply deduction_modus_ponens with (box p).
    - apply deduction_modus_ponens with (box (arrow p q)).
      + apply deduction_axiom with (a := axK p q).
      + assumption.
    - assumption.
  Qed.

  Lemma deduction_axT:
    forall g p,
    deduction g (box p) ->
    deduction g p.
  Proof.
    intros.
    apply deduction_modus_ponens with (box p).
    - apply deduction_axiom with (a := axT p).
    - assumption.
  Qed.

  Lemma deduction_axK4:
    forall g p,
    deduction g (box p) ->
    deduction g (box (box p)).
  Proof.
    intros.
    apply deduction_modus_ponens with (box p).
    - apply deduction_axiom with (a := axK4 p).
    - assumption.
  Qed.

  Lemma deduction_identity:
    forall g p,
    deduction g (arrow p p).
  Proof.
    intros.
    apply deduction_modus_ponens with (arrow p (arrow p p)).
    - apply deduction_modus_ponens with (arrow p (arrow (arrow p p) p)).
      + apply deduction_axiom with (a := ax2 p (arrow p p) p).
      + apply deduction_axiom with (a := ax1 p (arrow p p)).
    - apply deduction_axiom with (a := ax1 p p).
  Qed.

  Lemma classical_deduction:
    forall g p q,
    deduction (p :: g) q ->
    deduction g (arrow p q).
  Proof.
    intros.
    dependent induction H.
    - destruct H.
      + subst.
        apply deduction_identity.
      + apply deduction_ax1.
        apply deduction_premise.
        assumption.
    - apply deduction_ax1.
      apply deduction_axiom.
    - rename f into q, g0 into r.
      apply deduction_ax2 with q.
      + now apply IHdeduction1.
      + now apply IHdeduction2.
    - clear IHdeduction.
      apply deduction_ax1.
      apply deduction_necessity.
      assumption.
  Qed.

  (* Proof of soundness: IS4 -> HS. *)

  Lemma deduction_generalized_necessity:
    forall g d,
    Forall (fun p => deduction g p /\ IS4.boxed p) d ->
    forall t,
    deduction d t ->
    deduction g (box t).
  Proof.
    induction 1; simpl; intros.
    - now apply deduction_necessity.
    - destruct H.
      dependent destruction H2.
      rename t0 into p, t into q.
      apply classical_deduction in H1.
      apply deduction_axK with (box q).
      + now apply IHForall.
      + now apply deduction_axK4.
  Qed.

  Lemma is4_is_sound:
    forall g e t,
    IS4.typing g e t ->
    deduction g t.
  Proof.
    do 2 intro; generalize dependent g.
    induction e using IS4.term_deepind; intros.
    - dependent destruction H.
      apply deduction_premise.
      now apply In_item with n.
    - dependent destruction H.
      apply classical_deduction.
      now apply IHe.
    - dependent destruction H.
      apply deduction_modus_ponens with t.
      + now apply IHe1.
      + now apply IHe2.
    - dependent destruction H0.
      apply deduction_generalized_necessity with d.
      + clear - H H1.
        generalize dependent d.
        induction H; intros.
        * dependent destruction H1.
          constructor.
        * dependent destruction H1.
          destruct H1.
          apply H in H1.
          specialize (IHForall _ H2).
          now constructor.
      + now apply IHe.
    - dependent destruction H.
      apply deduction_axT.
      now apply IHe.
  Qed.

  (* Proof of completeness: HS -> IS4. *)

  Definition is4_axiom_realization (a: axiom): IS4.term :=
    match a with
    | ax1 p q =>
      IS4.abstraction p (IS4.abstraction q (IS4.bound 1))
    | ax2 p q r =>
      IS4.abstraction (arrow p (arrow q r))
        (IS4.abstraction (arrow p q)
          (IS4.abstraction p
            (IS4.application
              (IS4.application (IS4.bound 2) (IS4.bound 0))
              (IS4.application (IS4.bound 1) (IS4.bound 0)))))
    | axK p q =>
      IS4.abstraction (box (arrow p q))
        (IS4.abstraction (box p)
          (IS4.cobind [IS4.bound 0; IS4.bound 1]
            (IS4.application
              (IS4.epsilon (IS4.bound 1))
              (IS4.epsilon (IS4.bound 0)))))
    | axT p =>
      IS4.abstraction (box p)
        (IS4.epsilon (IS4.bound 0))
    | axK4 p =>
      IS4.abstraction (box p)
        (IS4.cobind [IS4.bound 0]
          (IS4.bound 0))
    end.

  Lemma is4_axiom_typing:
    forall g a,
    IS4.typing g (is4_axiom_realization a) (instantiate a).
  Proof.
    destruct a; simpl.
    - repeat econstructor.
    - repeat econstructor.
    - repeat econstructor.
    - repeat econstructor.
    - repeat econstructor.
  Qed.

  Lemma is4_is_complete:
    forall g t,
    deduction g t ->
    (* Ideally I'd like to have this computationally, but anyways... *)
    exists e,
    IS4.typing g e t.
  Proof.
    induction 1.
    - apply item_In in H as (k, ?H).
      exists (IS4.bound k).
      now constructor.
    - exists (is4_axiom_realization a).
      apply is4_axiom_typing.
    - rename f into p, g into q.
      destruct IHdeduction1 as (f, ?H).
      destruct IHdeduction2 as (e, ?H).
      exists (IS4.application f e).
      econstructor.
      + eassumption.
      + assumption.
    - rename f into p.
      destruct IHdeduction as (e, ?H).
      exists (IS4.cobind [] e).
      econstructor.
      + eassumption.
      + constructor.
  Qed.

End HS.

Fixpoint is4_type (t: type): IS4.type :=
  match t with
  | base =>
    IS4.base
  | arrow a b =>
    IS4.arrow (IS4.box (is4_type a)) (is4_type b)
  end.

Definition copy_env (n: nat): list IS4.term :=
  map IS4.bound (seq 0 n).

Fixpoint is4_term (e: term) (k: nat): IS4.term :=
  match e with
  | bound n =>
    IS4.epsilon (IS4.bound n)
  | abstraction t b =>
    IS4.abstraction (IS4.box (is4_type t)) (is4_term b (1 + k))
  | application f x =>
    IS4.application (is4_term f k) (IS4.cobind (copy_env k) (is4_term x k))
  end.

(* TODO: might wanna move this to Calculus.v...? *)

Fixpoint fvar_count (e: term): nat :=
  match e with
  | bound n => 1 + n
  | abstraction t e => (fvar_count e) - 1
  | application e f => max (fvar_count e) (fvar_count f)
  end.

Lemma fvar_count_sound:
  forall e n,
  n >= fvar_count e ->
  not_free n e.
Proof.
  induction e; simpl; intros.
  - constructor.
    lia.
  - constructor.
    apply IHe.
    lia.
  - constructor.
    + apply IHe1.
      lia.
    + apply IHe2.
      lia.
Qed.

Lemma fvar_count_least:
  forall e,
  match fvar_count e with
  | 0 => closed e
  | S n => free n e
  end.
Proof.
  induction e; simpl; intros.
  - intro.
    dependent destruction H.
    contradiction.
  - remember (fvar_count e) as n.
    destruct n; simpl.
    + constructor.
      apply IHe.
    + destruct n; simpl.
      * constructor.
        apply fvar_count_sound.
        lia.
      * intro.
        dependent destruction H.
        contradiction.
  - remember (fvar_count e1) as n.
    remember (fvar_count e2) as m.
    destruct n, m; simpl.
    + intro.
      constructor.
      * apply IHe1.
      * apply IHe2.
    + intro.
      dependent destruction H.
      contradiction.
    + intro.
      dependent destruction H.
      contradiction.
    + intro.
      dependent destruction H.
      destruct (le_gt_dec n m).
      * rewrite max_r in H0; auto.
      * rewrite max_l in H; auto.
        lia.
Qed.

Lemma env_all_values:
  forall n,
  Forall IS4.value (copy_env n).
Proof.
  intros.
  unfold copy_env.
  generalize O as k.
  induction n; simpl; intros.
  - constructor.
  - constructor.
    + constructor.
    + apply IHn.
Qed.

Lemma is4_simulation:
  forall e f,
  full e f ->
  forall n,
  n >= fvar_count e ->
  t(IS4.step) (is4_term e n) (is4_term f n).
Proof.
  induction 1; simpl; intros.
  - (* I should be able to use free_count_is_decidable, free_usage, etc. *)
    assert (rt(IS4.step)
      (subst (IS4.cobind (copy_env n) (is4_term x n)) 0
        (is4_term b (S n))) (is4_term (subst x 0 b) n)) by admit.
    apply rt_characterization in H0.
    dependent destruction H0.
    + eapply t_trans.
      * apply t_step.
        constructor.
        constructor.
        apply env_all_values.
      * assumption.
    + rewrite <- x.
      apply t_step.
      constructor.
      constructor.
      apply env_all_values.
  - apply IS4.t_step_abstraction.
    apply IHfull.
    lia.
  - apply IS4.t_step_application_left.
    apply IHfull.
    lia.
  - apply IS4.t_step_application_right.
    apply IS4.t_step_cobind_body.
    apply IHfull.
    lia.
Admitted.

Fixpoint is4_env (g: env): IS4.env :=
  match g with
  | [] =>
    []
  | t :: ts =>
    IS4.box (is4_type t) :: is4_env ts
  end.

Lemma is4_type_is_injective:
  forall t u,
  is4_type t = is4_type u ->
  t = u.
Proof.
  induction t; intros.
  - destruct u; simpl in H.
    + reflexivity.
    + exfalso.
      inversion H.
  - destruct u; simpl in H.
    + exfalso.
      inversion H.
    + inversion H; f_equal.
      * now apply IHt1.
      * now apply IHt2.
Qed.

Lemma is4_env_boxed:
  forall t g n,
  item t g n <-> item (IS4.box (is4_type t)) (is4_env g) n.
Proof.
  split.
  - generalize dependent n.
    induction g; simpl; intros.
    + exfalso.
      inversion H.
    + dependent destruction H.
      * constructor.
      * constructor.
        now apply IHg.
  - generalize dependent n.
    induction g; simpl; intros.
    + exfalso.
      inversion H.
    + dependent destruction H.
      * apply is4_type_is_injective in x; subst.
        constructor.
      * constructor.
        now apply IHg.
Qed.

Lemma copy_env_inversion:
  forall u k n,
  item u (copy_env k) n ->
  u = IS4.bound n.
Proof.
  intros.
  unfold copy_env in H.
  change n with (0 + n).
  generalize dependent n.
  generalize O as m.
  induction k; simpl; intros.
  - exfalso.
    inversion H.
  - destruct n.
    + dependent destruction H.
      replace (m + 0) with m by lia.
      reflexivity.
    + replace (m + S n) with (S m + n) by lia.
      apply IHk.
      dependent destruction H.
      assumption.
Qed.

Lemma typing_is4_closure:
  forall g,
  Forall2 (fun t f => IS4.typing (is4_env g) f t /\ IS4.boxed t)
    (is4_env g) (copy_env (length g)).
Proof.
  intros.
  apply forall2_pointwise; intros.
  - unfold copy_env.
    generalize O.
    induction g; intros; simpl.
    + reflexivity.
    + now f_equal.
  - split.
    + apply copy_env_inversion in H0; subst.
      now constructor.
    + clear - H.
      generalize dependent n.
      induction g; simpl; intros.
      * exfalso.
        inversion H.
      * dependent destruction H.
        --- constructor.
        --- now apply IHg with n.
Qed.

Lemma typing_is4_sound:
  forall g e t,
  typing g e t ->
  IS4.typing (is4_env g) (is4_term e (length g)) (is4_type t).
Proof.
  induction 1.
  - simpl.
    apply IS4.typing_epsilon.
    apply IS4.typing_bound.
    now apply is4_env_boxed.
  - simpl.
    apply IS4.typing_abstraction.
    assumption.
  - simpl in *.
    eapply IS4.typing_application.
    + eassumption.
    + apply IS4.typing_cobind with (is4_env g).
      * assumption.
      * apply typing_is4_closure.
Qed.

Lemma typing_is4_complete:
  forall e g t,
  IS4.typing (is4_env g) (is4_term e (length g)) (is4_type t) ->
  typing g e t.
Proof.
  induction e; simpl; intros.
  - dependent destruction H.
    dependent destruction H.
    apply typing_bound.
    now apply is4_env_boxed.
  - dependent destruction H.
    destruct t0.
    + exfalso.
      inversion x.
    + simpl in x.
      inversion x.
      apply is4_type_is_injective in H1; subst.
      apply typing_abstraction.
      now apply IHe.
  - dependent destruction H.
    dependent destruction H0.
    admit.
Admitted.
