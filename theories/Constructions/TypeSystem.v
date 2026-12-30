(******************************************************************************)
(*   Copyright (c) 2019--2026 - Paulo Torrens <paulotorrens AT gnu DOT org>   *)
(******************************************************************************)

Require Import List.
Require Import Relations.
Require Import Equality.
Require Import Local.Prelude.
Require Import Local.Substitution.
Require Import Local.AbstractRewriting.
Require Import Local.Constructions.Calculus.
Require Import Local.Constructions.Conversion.
Require Import Local.Constructions.Cumulativity.
Require Import Local.Constructions.SortSystem.

Import ListNotations.

Definition std: typing_equivalence :=
  cumul conv spec.

Section TypeSystem.

  Variant typing_judgement: Set :=
    | valid_env (g: env)
    | valid_subst (s: @substitution term) (g: env) (g: env)
    | typing (g: env) (e: term) (t: term).

  Variable R: typing_equivalence.

  Inductive infer: typing_judgement -> Prop :=
    (*
        |- G     (s1, s2) in A
      --------------------------
             G |- s1 : s2
    *)
    | typing_axiom:
      forall g s1 s2,
      infer (valid_env g) ->
      cts_ax spec s1 s2 ->
      infer (typing g (univ s1) (univ s2))

    (*
        |- G     (x: T) in G
      ------------------------
             G |- x : T
    *)
    | typing_var:
      forall (g: env) t n u,
      infer (valid_env g) ->
      item (decl_var t) g n ->
      u = lift (1 + n) 0 t ->
      infer (typing g (bound n) u)

    (*
        |- G     (x = e: T) in G
      ----------------------------
               G |- x : T
    *)
    | typing_ref:
      forall g e t n u,
      infer (valid_env g) ->
      item (decl_def e t) g n ->
      u = lift (1 + n) 0 t ->
      infer (typing g (bound n) u)

    (*
        G |- T : s1     G, x: T |- U : s2     (s1, s2, s3) in R
      -----------------------------------------------------------
                          G |- Pi x: T.U : s3
    *)
    | typing_pi:
      forall g t u s1 s2 s3,
      infer (typing g t (univ s1)) ->
      infer (typing (decl_var t g) u (univ s2)) ->
      cts_rule spec s1 s2 s3 ->
      infer (typing g (pi t u) (univ s3))

    (*
            G, x: T |- e : U
      ----------------------------
        G |- \x: T.e : Pi x: T.U
    *)
    | typing_abs:
      forall g t e u,
      infer (typing (decl_var t g) e u) ->
      infer (typing g (abstraction t e) (pi t u))

    (*
        G |- f : Pi x: T.U     G |- e : T
      -------------------------------------
                G |- f e : U[e/x]
    *)
    | typing_app:
      forall g f e t u v,
      infer (typing g f (pi t u)) ->
      infer (typing g e t) ->
      v = subst e 0 u ->
      infer (typing g (application f e) v)

    (*
        G |- e : T     G, x = e: T |- f : U
      ---------------------------------------
          G |- let x = e: T in f : U[e/x]
    *)
    | typing_def:
      forall g e f t u v,
      infer (typing g e t) ->
      infer (typing (decl_def e t g) f u) ->
      v = subst e 0 u ->
      infer (typing g (definition e t f) v)

    (*
        G |- T : s1     G, x: T |- U : s2
      -------------------------------------
          G |- Sigma x: T.U : s1 \/ s2
    *)
    | typing_sigma:
      forall g t u s1 s2,
      infer (typing g t (univ s1)) ->
      infer (typing (decl_var t g) u (univ s2)) ->
      infer (typing g (sigma t u) (univ (sort_max s1 s2)))

    (*
               G |- e : T     G |- f : U[e/x]
      ------------------------------------------------
        G |- (e, f) as (Sigma x: T.U) : Sigma x: T.U
    *)
    | typing_pair:
      (* Notice we require the typing annotation in the pair to keep the type
         unique; this is similar to how it's encoded in Coq and how it was done
         by Luo. The "x" used in the hypothesis would come from there. *)
      forall g e f t u,
      infer (typing g e t) ->
      infer (typing g f (subst e 0 u)) ->
      infer (typing g (pair e f (sigma t u)) (sigma t u))

    (*
        G |- e : Sigma x: T.U
      -------------------------
           G |- proj1 e : T
    *)
    | typing_proj1:
      forall g e t u,
      infer (typing g e (sigma t u)) ->
      infer (typing g (proj1 e) t)

    (*
           G |- e : Sigma x: T.U
      -------------------------------
        G |- proj2 e : U[proj1 e/x]
    *)
    | typing_proj2:
      forall g e t u,
      infer (typing g e (sigma t u)) ->
      infer (typing g (proj2 e) (subst (proj1 e) 0 u))

    (*
             |- G
      -------------------
        G |- bool: ISet
    *)
    | typing_bool:
      forall g,
      infer (valid_env g) ->
      infer (typing g boolean iset)

    (*
            |- G
      -----------------
        G |- tt: bool
    *)
    | typing_true:
      forall g,
      infer (valid_env g) ->
      infer (typing g bool_tt boolean)

    (*
            |- G
      -----------------
        G |- ff: bool
    *)
    | typing_false:
      forall g,
      infer (valid_env g) ->
      infer (typing g bool_ff boolean)

    (*
             G |- e : bool        G, x: bool |- T : s
          G |- f1 : T[true/x]     G |- f2 : T[false/x]
      ----------------------------------------------------
        G |- if e as x return T then f1 else f2 : T[e/x]
    *)
    | typing_if:
      forall g e t s f1 f2,
      infer (typing g e boolean) ->
      infer (typing (decl_var boolean g) t (univ s)) ->
      infer (typing g f1 (subst bool_tt 0 t)) ->
      infer (typing g f2 (subst bool_ff 0 t)) ->
      infer (typing g (bool_if e t f1 f2) (subst e 0 t))

    (*
        G; . |- t : s
      -----------------
         G |- []t : s
    *)
    | typing_thunk:
      forall g t s,
      infer (typing (env_lock g) t (univ s)) ->
      infer (typing g (thunk t) (univ s))

    (*
          G; . |- e : t
      ----------------------
        G |- delay e : []t
    *)
    | typing_delay:
      forall g e t,
      infer (typing (env_lock g) e t) ->
      infer (typing g (delay e) (thunk t))

    (*
          G' |- e : []t
      --------------------
        G |- force e : t
    *)
    | typing_force:
      forall g e t,
      infer (typing (env_unlock g) e (thunk t)) ->
      infer (typing g (force e) t)

    (*
        G |- e : T     G |- U : s     G |- T <= U
      ---------------------------------------------
                        G |- e : U
    *)
    | typing_conv:
      forall g e t u s,
      infer (typing g e t) ->
      infer (typing g u (univ s)) ->
      R g t u ->
      infer (typing g e u)

    (*
      --------
        |- .
    *)
    | valid_env_nil:
      infer (valid_env env_nil)

    (*
        G |- T : s
      --------------
        |- G, x: T
    *)
    | valid_env_var:
      forall g t s,
      infer (typing g t (univ s)) ->
      infer (valid_env (decl_var t g))

    (*
        G |- e : T     G |- T : s
      -----------------------------
            |- G, x = e: T

      TODO: can we remove the second hypothesis...?
    *)
    | valid_env_def:
      forall g e t s,
      infer (typing g e t) ->
      infer (typing g t (univ s)) ->
      infer (valid_env (decl_def e t g))

    (*
         |- G
      -----------
        |- G; .
    *)
    | valid_env_lock:
      forall g,
      infer (valid_env g) ->
      infer (valid_env (env_lock g))

    (*
           |- G
      ----------------
        G |- ids : G
    *)
    | valid_subst_ids:
      forall g,
      infer (valid_env g) ->
      infer (valid_subst subst_ids g g)

    (*
             G |- T : s
      -----------------------
        G, x: T |- lift : G
    *)
    | valid_subst_lift_var:
      forall g t s,
      infer (typing g t (univ s)) ->
      infer (valid_subst (subst_lift 1) (decl_var t g) g)

    (*
        G |- e : T     G |- T : s
      -----------------------------
         G, x = e: T |- lift : G

      TODO: can we remove the second hypothesis...?
    *)
    | valid_subst_lift_def:
      forall g e t s,
      infer (typing g e t) ->
      infer (typing g t (univ s)) ->
      infer (valid_subst (subst_lift 1) (decl_def e t g) g)

    (*
        G2 |- f : G3     G1 |- g : G2
      ---------------------------------
             G1 |- (f o g) : G3
    *)
    | valid_subst_comp:
      forall g1 g2 g3 f g,
      infer (valid_subst f g2 g3) ->
      infer (valid_subst g g1 g2) ->
      infer (valid_subst (subst_comp  f g) g1 g3)

    (*
        G1 |- f : G2     G2 |- T : s     G1 |- e : T[f]
      ---------------------------------------------------
                G1 |- (e/x, f) : (G2, x: T)
    *)
    | valid_subst_cons_var:
      forall g1 g2 f t s e,
      infer (valid_subst f g1 g2) ->
      infer (typing g2 t (univ s)) ->
      infer (typing g1 e (inst f t)) ->
      infer (valid_subst (subst_cons e f) g1 (decl_var t g2))

    (*
        G1 |- f : G2     G2 |- T : s     G1 |- e : T[f]
      ---------------------------------------------------
                G1 |- (e/x, f) : (G2, x = e: T)
    *)
    | valid_subst_cons_def:
      forall g1 g2 f t s e,
      infer (valid_subst f g1 g2) ->
      infer (typing g2 t (univ s)) ->
      infer (typing g1 e (inst f t)) ->
      infer (valid_subst (subst_cons e f) g1 (decl_def e t g2)).

  Lemma typing_bound:
    forall g n d t u,
    infer (valid_env g) ->
    item d g n ->
    decl_type d = t ->
    u = lift (1 + n) 0 t ->
    infer (typing g (bound n) u).
  Proof.
    intros.
    destruct d.
    - simpl in H1; subst.
      now apply typing_var with t.
    - simpl in H1; subst.
      now apply typing_ref with e t.
  Qed.

  Lemma typing_pi_closed:
    forall g t u s,
    infer (typing g t (univ s)) ->
    infer (typing (decl_var t g) u (univ s)) ->
    infer (typing g (pi t u) (univ s)).
  Proof.
    intros.
    apply typing_pi with s s.
    - assumption.
    - assumption.
    - apply spec_rule_refl.
  Qed.

  Lemma typing_sigma_closed:
    forall g t u s,
    infer (typing g t (univ s)) ->
    infer (typing (decl_var t g) u (univ s)) ->
    infer (typing g (sigma t u) (univ s)).
  Proof.
    intros.
    replace s with (sort_max s s).
    - now apply typing_sigma.
    - apply sort_max_is_refl.
  Qed.

  Lemma typing_type_hierarchy:
    forall n l,
    n <= l ->
    forall g,
    infer (valid_env g) ->
    forall t,
    infer (typing g t (type n)) ->
    infer (typing g t (type l)).
  Proof.
    admit.
  Admitted.

  Lemma typing_kind_hierarchy:
    forall n l,
    n <= l ->
    forall g,
    infer (valid_env g) ->
    forall t,
    infer (typing g t (type n)) ->
    infer (typing g t (type l)).
  Proof.
    admit.
  Admitted.

  Example polymorphic_id_term: term :=
    (* Coq term: \X: Prop.\x: X.x. *)
    abstraction iset (abstraction (bound 0) (bound 0)).

  Example polymorphic_id_type: term :=
    (* Coq term: (X: Prop) -> X -> X. *)
    pi iset (pi (bound 0) (bound 1)).

  (* Let's check typeability. *)
  Example polymorphic_id_is_well_typed:
    infer (typing env_nil polymorphic_id_term polymorphic_id_type).
  Proof.
    repeat econstructor.
    (* Of course! *)
    now vm_compute.
  Qed.

  (* (* Are we safe with higher sigma types? *)
  Local Goal
    infer (typing [] (sigma iset (bound 0)) (type 0)).
  Proof.
    (* TODO: assert that this CAN'T live in iset! *)
    repeat econstructor.
    - now vm_compute.
    - now vm_compute.
  Qed. *)

  Example axiom_K_term: term :=
    (* Coq term: \A.\B.\f.\x.delay (force f (force x)) *)
    abstraction (thunk iset)
      (abstraction (thunk iset)
        (abstraction (thunk (pi (force (bound 1)) (force (bound 1))))
          (abstraction (thunk (force (bound 2)))
            (delay (application (force (bound 1)) (force (bound 0))))))).

  Example axiom_K_type: term :=
    (* Coq term: (A: []ISet) ->
                 (B: []ISet) ->
                 [](force A -> force B) ->
                 [](force A) ->
                 [](force B) *)
    pi (thunk iset)
      (pi (thunk iset)
        (pi (thunk (pi (force (bound 1)) (force (bound 1))))
          (pi (thunk (force (bound 2)))
            (thunk (force (bound 2)))))).

  Example axiom_K_is_well_typed:
    infer (typing env_nil axiom_K_term axiom_K_type).
  Proof.
    repeat econstructor.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
    - now vm_compute.
  Qed.

  Example axiom_T_term: term :=
    (* Coq term: \A.\x.force x *)
    abstraction (thunk iset)
      (abstraction (thunk (force (bound 0)))
        (force (bound 0))).

  Example axiom_T_type: term :=
    (* Coq term: (A: []ISet) -> thunk (force A) -> A *)
    pi (thunk iset)
      (pi (thunk (force (bound 0)))
        (force (bound 1))).

  Example axiom_T_is_well_typed:
    infer (typing env_nil axiom_T_term axiom_T_type).
  Proof.
    repeat econstructor.
    now vm_compute.
  Qed.

  Example bool_necessary_term: term :=
    abstraction boolean
      (bool_if
        (bound 0)
        (thunk boolean)
        (delay bool_tt)
        (delay bool_ff)).

  Example bool_necessary_type: term :=
    pi boolean (thunk boolean).

  Example bool_necessary_is_well_typed:
    infer (typing env_nil bool_necessary_term bool_necessary_type).
  Proof.
    unfold bool_necessary_term, bool_necessary_type.
    apply typing_abs.
    change (thunk boolean) with (subst (bound 0) 0 (thunk boolean)).
    eapply typing_if.
    - repeat econstructor.
    - repeat econstructor.
    - vm_compute.
      repeat econstructor.
    - vm_compute.
      repeat econstructor.
  Qed.

End TypeSystem.

Definition lift_judgement (j: typing_judgement): typing_equivalence -> Prop :=
  fun R => infer R j.

Global Coercion lift_judgement: typing_judgement >-> Funclass.

Definition get_environment (j: typing_judgement): env :=
  match j with
  | valid_env g => g
  | valid_subst _ g _ => g
  | typing g _ _ => g
  end.

Lemma valid_env_infer:
  forall R j,
  infer R j ->
  valid_env (get_environment j) R.
Proof.
  (* TODO: since we changed the definition of env, which is no longer a list
     simply, we need to be a bit smarter here... but this is of course true
     nevertheless!

  (* Because the case for definitions doesn't have a subterm with the same
     environment, we need to slightly generalize the inductive hypothesis to
     say that every tail is valid instead. *)
  intros.
  change (get_environment j) with (skipn 0 (get_environment j)).
  generalize O.
  (* Now we can proceed... *)
  induction H; simpl in *; intros; auto.
  (* Case: definition. *)
  - (* Now the trick is to decrease a bit more from the hypothesis. *)
    apply IHinfer with (n := 1 + n).
  (* Case: empty env. *)
  - destruct n.
    + constructor.
    + constructor.
  (* Case: env var. *)
  - destruct n; simpl.
    + now apply valid_env_var with s.
    + apply IHinfer.
  (* Case: env def. *)
  - destruct n; simpl.
    + now apply valid_env_def with s.
    + (* Either one of the hypotheses work... *)
      apply IHinfer1.
  (* Case: subst cons (var). *)
  - destruct n; simpl.
    + now apply valid_env_var with s.
    + apply IHinfer.
  (* Case: subst cons (def). *)
  - destruct n; simpl.
    + now apply valid_env_def with s.
    + (* Either one of the hypotheses work... *)
      apply IHinfer1.
  *)
Admitted.

Lemma valid_env_typing:
  forall R g e t,
  typing g e t R ->
  valid_env g R.
Proof.
  intros.
  apply valid_env_infer in H.
  assumption.
Qed.

Section Locks.

  Inductive weaken_lock: env -> env -> Prop :=
    | weaken_lock_now:
      forall g,
      weaken_lock g (env_lock g)
    | weaken_lock_later:
      forall d g1 g2,
      weaken_lock g1 g2 ->
      weaken_lock (env_cons d g1) (env_cons d g2)
    | weaken_lock_next:
      forall g1 g2,
      weaken_lock g1 g2 ->
      weaken_lock (env_lock g1) (env_lock g2).

  Lemma rt_weaken_lock_now:
    forall g,
    rt(weaken_lock) g (env_lock g).
  Proof.
    intros.
    apply rt_step.
    constructor.
  Qed.

  Lemma rt_weaken_lock_later:
    forall d g1 g2,
    rt(weaken_lock) g1 g2 ->
    rt(weaken_lock) (env_cons d g1) (env_cons d g2).
  Proof.
    induction 1.
    - apply rt_step.
      now constructor.
    - apply rt_refl.
    - now apply rt_trans with (d y).
  Qed.

  Lemma rt_weaken_lock_next:
    forall g1 g2,
    rt(weaken_lock) g1 g2 ->
    rt(weaken_lock) (env_lock g1) (env_lock g2).
  Proof.
    induction 1.
    - apply rt_step.
      now constructor.
    - apply rt_refl.
    - now apply rt_trans with (env_lock y).
  Qed.

  Lemma weaken_lock_unlock:
    forall g,
    rt(weaken_lock) (env_unlock g) g.
  Proof.
    induction g; simpl.
    - apply rt_refl.
    - now apply rt_weaken_lock_later.
    - apply rt_trans with g.
      + assumption.
      + apply rt_weaken_lock_now.
  Qed.

  Lemma rt_weaken_lock_clear:
    forall g1 g2,
    rt(weaken_lock) g1 g2 ->
    rt(weaken_lock) (env_unlock g1) (env_unlock g2).
  Proof.
    intros.
    dependent induction H.
    - induction H; simpl.
      + apply rt_refl.
      + now apply rt_weaken_lock_later.
      + assumption.
    - apply rt_refl.
    - now apply rt_trans with (env_unlock y).
  Qed.

  Lemma item_env_weakened_lock:
    forall g1 g2,
    weaken_lock g1 g2 ->
    forall d n,
    item d g2 n ->
    item d g1 n.
  Proof.
    induction 1; intros.
    - exfalso.
      inversion H.
    - simpl in H0 |- *.
      dependent destruction H0.
      + constructor.
      + constructor.
        now apply IHweaken_lock.
    - exfalso.
      inversion H0.
  Qed.

  Lemma item_env_rt_weakened_lock:
    forall g1 g2,
    rt(weaken_lock) g1 g2 ->
    forall d n,
    item d g2 n ->
    item d g1 n.
  Proof.
    induction 1; intros.
    - now apply item_env_weakened_lock with y.
    - assumption.
    - firstorder.
  Qed.

  Lemma item_env_unlock:
    forall d (g: env) n,
    item d g n ->
    item d (env_unlock g) n.
  Proof.
    intros.
    apply item_env_rt_weakened_lock with g.
    - apply weaken_lock_unlock.
    - assumption.
  Qed.

  Lemma weaken_lock_decl_inversion:
    forall g1 d g2,
    weaken_lock g1 (env_cons d g2) ->
    exists2 g3,
    g1 = env_cons d g3 & weaken_lock g3 g2.
  Proof.
    intros.
    dependent destruction H.
    now exists g1.
  Qed.

  Lemma rt_weaken_lock_decl_inversion:
    forall g1 d g2,
    rt(weaken_lock) g1 (env_cons d g2) ->
    exists2 g3,
    g1 = env_cons d g3 & rt(weaken_lock) g3 g2.
  Proof.
    intros.
    dependent induction H.
    - apply weaken_lock_decl_inversion in H.
      destruct H as (g3, ?H, ?H).
      exists g3.
      + assumption.
      + now apply rt_step.
    - exists g2.
      + reflexivity.
      + apply rt_refl.
    - specialize (IHclos_refl_trans2 _ _ eq_refl).
      destruct IHclos_refl_trans2 as (z, ?H, ?H).
      specialize (IHclos_refl_trans1 _ _ H1).
      destruct IHclos_refl_trans1 as (w, ?H, ?H).
      exists w.
      + assumption.
      + now apply rt_trans with z.
  Qed.

  Lemma rt_weaken_lock_now_inversion:
    forall g1 g2,
    rt(weaken_lock) g1 (env_lock g2) ->
    (* Either we keep this lock... *)
    (exists2 g3, g1 = env_lock g3 & rt(weaken_lock) g3 g2) \/
      (* Or we remove it... *)
      (rt(weaken_lock) g1 g2).
  Proof.
    intros.
    dependent induction H.
    - dependent destruction H.
      + right.
        apply rt_refl.
      + left.
        exists g1.
        * reflexivity.
        * now apply rt_step.
    - left.
      exists g2.
      + reflexivity.
      + apply rt_refl.
    - specialize (IHclos_refl_trans2 _ eq_refl) as [ (g3, ?H, ?H) | ?H ].
      + specialize (IHclos_refl_trans1 _ H1) as [ (g4, ?H, ?H) | ?H ].
        * subst; left.
          eexists g4; eauto with cps.
        * subst; right.
          eauto with cps.
      + right.
        eauto with cps.
  Qed.

  Variable R: typing_equivalence.

  Hypothesis R_weaken_lock:
    forall g1 g2, weaken_lock g1 g2 ->
    forall t u, R g2 t u -> R g1 t u.

  Lemma infer_unlock:
    forall j,
    infer R j ->
    match j with
    | valid_env g =>
      forall g',
      rt(weaken_lock) g' g ->
      valid_env g' R
    | valid_subst s g d =>
      (* TODO: fix me later? Will I need this? Probably... *)
      True
    | typing g e t =>
      forall g',
      rt(weaken_lock) g' g ->
      typing g' e t R
    end.
  Proof.
    induction 1; simpl in *; intros.
    (* Case: axiom. *)
    - apply typing_axiom; auto.
      now apply IHinfer.
    (* Case: var. *)
    - apply typing_var with t.
      + now apply IHinfer.
      + now apply item_env_rt_weakened_lock with g.
      + assumption.
    (* Case: ref. *)
    - apply typing_ref with e t.
      + now apply IHinfer.
      + now apply item_env_rt_weakened_lock with g.
      + assumption.
    (* Case: pi. *)
    - apply typing_pi with s1 s2.
      + now apply IHinfer1.
      + apply IHinfer2.
        now apply rt_weaken_lock_later.
      + assumption.
    (* Case: abstraction. *)
    - apply typing_abs.
      apply IHinfer.
      now apply rt_weaken_lock_later.
    (* Case: application. *)
    - apply typing_app with t u.
      + now apply IHinfer1.
      + now apply IHinfer2.
      + assumption.
    (* Case: definition. *)
    - apply typing_def with u.
      + now apply IHinfer1.
      + apply IHinfer2.
        now apply rt_weaken_lock_later.
      + assumption.
    (* Case: sigma. *)
    - apply typing_sigma.
      + now apply IHinfer1.
      + apply IHinfer2.
        now apply rt_weaken_lock_later.
    (* Case: pair. *)
    - apply typing_pair.
      + now apply IHinfer1.
      + now apply IHinfer2.
    (* Case: projection 1. *)
    - apply typing_proj1 with u.
      now apply IHinfer.
    (* Case: projection 2. *)
    - apply typing_proj2 with t.
      now apply IHinfer.
    (* Case: bool. *)
    - apply typing_bool.
      now apply IHinfer.
    (* Case: true. *)
    - apply typing_true.
      now apply IHinfer.
    (* Case: false. *)
    - apply typing_false.
      now apply IHinfer.
    (* Case: if. *)
    - apply typing_if with s.
      + now apply IHinfer1.
      + apply IHinfer2.
        now apply rt_weaken_lock_later.
      + now apply IHinfer3.
      + now apply IHinfer4.
    (* Case: thunk. *)
    - apply typing_thunk.
      apply IHinfer.
      now apply rt_weaken_lock_next.
    (* Case: delay. *)
    - apply typing_delay.
      apply IHinfer.
      now apply rt_weaken_lock_next.
    (* Case: force. *)
    - apply typing_force.
      apply IHinfer.
      now apply rt_weaken_lock_clear.
    (* Case: conv. *)
    - apply typing_conv with t s.
      + now apply IHinfer1.
      + now apply IHinfer2.
      + clear - R_weaken_lock H1 H2.
        dependent induction H2.
        * now apply R_weaken_lock with y.
        * assumption.
        * firstorder.
    (* Case: empty env. *)
    - enough (g' = env_nil); subst.
      + constructor.
      + dependent induction H.
        * exfalso.
          inversion H.
        * reflexivity.
        * firstorder.
    (* Case: env var. *)
    - apply rt_weaken_lock_decl_inversion in H0.
      destruct H0 as (d, ?H, ?H); subst.
      apply valid_env_var with s.
      now apply IHinfer.
    (* Case: env def. *)
    - apply rt_weaken_lock_decl_inversion in H1.
      destruct H1 as (d, ?H, ?H); subst.
      apply valid_env_def with s.
      + now apply IHinfer1.
      + now apply IHinfer2.
    (* Case: env lock. *)
    - apply rt_weaken_lock_now_inversion in H0.
      (* Are we removing this lock...? *)
      destruct H0 as [ (d, ?H, ?H) | ?H ].
      + (* We're not removing this lock! So we add a constructor. *)
        subst.
        apply valid_env_lock.
        now apply IHinfer.
      + (* We are removing this lock now, so we're done! *)
        now apply IHinfer.
    (* Case: id substitution. *)
    - trivial.
    (* Case: lift substitution (with var). *)
    - trivial.
    (* Case: lift substitution (with def). *)
    - trivial.
    (* Case: comp substitution. *)
    - trivial.
    (* Case: cons substitution (var). *)
    - trivial.
    (* Case: cons substitution (def). *)
    - trivial.
  Qed.

  Lemma typing_unlock:
    forall g e t,
    typing g e t R ->
    typing (env_unlock g) e t R.
  Proof.
    intros.
    pose proof infer_unlock.
    specialize (H0 (typing g e t)).
    simpl in H0; apply H0.
    - assumption.
    - apply weaken_lock_unlock.
  Qed.

  Lemma valid_env_unlock:
    forall d,
    valid_env d R ->
    valid_env (env_unlock d) R.
  Proof.
    intros.
    pose proof infer_unlock.
    specialize (H0 (valid_env d)).
    simpl in H0; apply H0.
    - assumption.
    - apply weaken_lock_unlock.
  Qed.

End Locks.

Lemma cumul_subset:
  forall R S X,
  (forall g, inclusion (R g) (S g)) ->
  forall g e1 e2,
  cumul R X g e1 e2 ->
  cumul S X g e1 e2.
Proof.
  induction 2.
  - apply cumul_refl.
    now apply H.
  - now apply cumul_trans with e2.
  - now apply cumul_inc.
Qed.

Lemma infer_subset:
  forall R S,
  (forall g, inclusion (R g) (S g)) ->
  forall j,
  infer R j ->
  infer S j.
Proof.
  (* We simply reconstruct the proof tree, judgement by judgement. *)
  induction 2.
  (* Case: axiom. *)
  - now apply typing_axiom.
  (* Case: var. *)
  - now apply typing_var with t.
  (* Case: ref. *)
  - now apply typing_ref with e t.
  (* Case: pi. *)
  - now apply typing_pi with s1 s2.
  (* Case: abstraction. *)
  - now apply typing_abs.
  (* Case: application. *)
  - now apply typing_app with t u.
  (* Case: definition. *)
  - now apply typing_def with u.
  (* Case: sigma. *)
  - now apply typing_sigma.
  (* Case: pair. *)
  - now apply typing_pair.
  (* Case: projection 1. *)
  - now apply typing_proj1 with u.
  (* Case: projection 2. *)
  - now apply typing_proj2 with t.
  (* Case: bool. *)
  - now apply typing_bool.
  (* Case: true. *)
  - now apply typing_true.
  (* Case: false. *)
  - now apply typing_false.
  (* Case: if. *)
  - now apply typing_if with s.
  (* Case: thunk. *)
  - now apply typing_thunk.
  (* Case: delay. *)
  - now apply typing_delay.
  (* Case: force. *)
  - now apply typing_force.
  (* Case: conv. *)
  - (* The only difference in the structure is on the (CONV) rule, which will
       require us to show that [t] and [u] are still convertible under the new
       rule. *)
    apply typing_conv with t s.
    + assumption.
    + assumption.
    + now apply H.
  (* Case: empty env. *)
  - apply valid_env_nil.
  (* Case: env var. *)
  - now apply valid_env_var with s.
  (* Case: env def. *)
  - now apply valid_env_def with s.
  (* Case: env lock. *)
  - now apply valid_env_lock.
  (* Case: id substitution. *)
  - now apply valid_subst_ids.
  (* Case: lift substitution (with var). *)
  - now apply valid_subst_lift_var with s.
  (* Case: lift substitution (with def). *)
  - now apply valid_subst_lift_def with s.
  (* Case: comp substitution. *)
  - now apply valid_subst_comp with g2.
  (* Case: cons substitution (var). *)
  - now apply valid_subst_cons_var with s.
  (* Case: cons substitution (def). *)
  - now apply valid_subst_cons_def with s.
Qed.

Conjecture subject_reduction:
  (* TODO: prove this later. TODO: generalize to other equivalences.

     Note to self: Coquand shows how to derive this from the model. *)
  forall g e t,
  typing g e t std ->
  forall f,
  rt(step g) e f ->
  typing g f t std.

(* We want to check that the beta-lift rule from ANF is type-preserving. This is
   a generalization of the sigma-1 and sigma-3 reduction rules from [...].

   TODO: move to its own file; test beta-flat et al. *)

Inductive cbv_eval_context: context -> Prop :=
  | cbv_eval_context_hole:
    cbv_eval_context context_hole
  | cbv_eval_context_app_left:
    forall h f,
    cbv_eval_context h ->
    cbv_eval_context (context_app_left h f)
  | cbv_eval_context_app_right:
    forall v h,
    value v ->
    cbv_eval_context h ->
    cbv_eval_context (context_app_right v h)
  (* TODO: remaining cases. *).

(* TODO: need I say anything? *)

Axiom context_lift: nat -> nat -> context -> context.

Axiom context_lift_simpl1:
  forall i k,
  context_lift i k context_hole = context_hole.

Axiom context_lift_simpl2:
  forall i k h f,
  context_lift i k (context_app_left h f) =
    context_app_left (context_lift i k h) (lift i k f).

Axiom context_lift_simpl3:
  forall i k e h,
  context_lift i k (context_app_right e h) =
    context_app_right (lift i k e) (context_lift i k h).

Lemma beta_lift:
  forall R h,
  cbv_eval_context h ->
  forall g t e f u,
  (* G |- E[(\x: t.e) f] : u *)
  typing g (h (application (abstraction t e) f)) u R ->
  (* G |- (\x: t.E[e]) f *)
  typing g (application (abstraction t (context_lift 1 0 h e)) f) u R.
Proof.
  induction 1; intros.
  - simpl.
    rewrite context_lift_simpl1; simpl.
    assumption.
  - rewrite context_lift_simpl2; simpl in H0 |- *.
    (* We need inversion on H0 for this... *)
    admit.
  - rewrite context_lift_simpl3; simpl in H0 |- *.
    (* We need inversion on H1 as well... *)
    admit.
Admitted.

(* -------------------------------------------------------------------------- *)

Lemma inst_univ_simpl:
  forall f s,
  inst f (univ s) = univ s.
Proof.
  intros.
  reflexivity.
Qed.

Lemma typing_uplift:
  forall f g1 g2 R,
  valid_subst f g2 g1 R ->
  forall t s1 s2,
  typing g1 t (univ s1) R ->
  typing g2 (inst f t) (univ s2) R ->
  valid_subst
    (subst_cons (var 0) (subst_comp f (subst_lift 1)))
    (decl_var (inst f t) g2) (decl_var t g1) R.
Proof.
  intros.
  apply valid_subst_cons_var with s1.
  - apply valid_subst_comp with g2.
    + assumption.
    + apply valid_subst_lift_var with s2.
      assumption.
  - assumption.
  - apply typing_var with (inst f t).
    + apply valid_env_var with s2.
      assumption.
    + constructor.
    + now sigma.
Qed.

Lemma typing_inst:
  forall R g1 e t,
  typing g1 e t R ->
  forall g2 f,
  valid_subst f g2 g1 R ->
  typing g2 (inst f e) (inst f t) R.
Proof.
  admit.
Admitted.

Lemma weakening:
  forall g e t R,
  typing g e t R ->
  forall d: decl,
  valid_env (d g) R ->
  typing (d g) (lift 1 0 e) (lift 1 0 t) R.
Proof.
  intros; sigma.
  apply typing_inst with g.
  - assumption.
  - destruct d.
    + dependent destruction H0.
      now apply valid_subst_lift_var with s.
    + dependent destruction H0.
      now apply valid_subst_lift_def with s.
Qed.
