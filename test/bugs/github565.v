(** * A contradiction from the missing universe bound on [Wtil] (#565) *)

(** With univalence, the old [Wtil] gives small codes for arbitrarily large types. We use these codes to build a well-founded tree containing its own unfolding as a child. The key step is to recognize the child relation by a small type, without assuming propositional resizing or excluded middle. *)

Require Import HoTT.Basics HoTT.Types HoTT.Universes.TruncType.
Require Import HoTT.Metatheory.ImpredicativeTruncation HoTT.Sets.Ordinals.
Require Import HoTT.HIT.Flattening.
Require HoTT.Axioms.Univalence.

Local Open Scope path_scope.

(** ** Constructive cancellation of one proposition from an injection *)

Definition Inj (A B : Type) := {f : A -> B & IsInjective f}.

Definition add_prop (P A B : Type) : Inj A B -> Inj (P + A) (P + B).
Proof.
  intros [f Hf].
  exists (fun z => match z with inl p => inl p | inr a => inr (f a) end).
  intros [p|a] [q|b] e; cbn in e.
  - exact (ap inl (path_sum_inl _ e)).
  - exact (Empty_rec (inl_ne_inr _ _ e)).
  - exact (Empty_rec (inr_ne_inl _ _ e)).
  - exact (ap inr (Hf a b (path_sum_inr _ e))).
Defined.

Definition cancel_prop (P : HProp) (A B : Type)
  : Inj (P + A) (P + B) -> Inj A B.
Proof.
  intros [f Hf].
  (** If [a] lands in [P], follow the injection once more. *)
  pose (D := fun a b => (f (inr a) = inr b)
    + {p : P & (f (inr a) = inl p) * (f (inl p) = inr b)}).
  assert (g : forall a, {b : B & D a b}).
  { intro a.
    destruct (exist (fun z => f (inr a) = z) _ 1) as [[p|b] e].
    - destruct (exist (fun z => f (inl p) = z) _ 1) as [[q|b] d].
      + apply Empty_rec, (inr_ne_inl a p), Hf.
        exact (e @ ap inl (path_ishprop p q) @ d^).
      + exact (b; inr (p; (e,d))).
    - exact (b; inl e). }
  exists (fun a => (g a).1).
  intros a a' e.
  destruct (g a) as [b d], (g a') as [b' d']; cbn in e.
  destruct e.
  destruct d as [h|[p [h k]]], d' as [h'|[p' [h' k']]].
  - exact (path_sum_inr _ (Hf _ _ (h @ h'^))).
  - exact (Empty_rec (inr_ne_inl _ _ (Hf _ _ (h @ k'^)))).
  - exact (Empty_rec (inl_ne_inr _ _ (Hf _ _ (k @ h'^)))).
  - exact (path_sum_inr _ (Hf _ _ (h @ ap inl (path_ishprop p p') @ h'^))).
Defined.

(** ** Encoding propositions by permutations, without excluded middle *)

Section Permutations.
  Context `{Univalence}.
  Universes i j.
  Constraint i < j.

  (** Think of [(A,B)] as a formal difference of types. Adding a proposition on both sides must not change the value of a test. *)
  Definition Tests :=
    {F : Type@{i} -> Type@{i} -> HProp@{j}
    & forall (P : HProp@{i}) A B, F (P + A) (P + B) = F A B}.

  Definition commute (P Q A : Type@{i})
    : (P + (Q + A)) = (Q + (P + A)) :> Type@{i}.
  Proof.
    apply path_universe_uncurried.
    exact (equiv_sum_assoc _ _ _ oE (equiv_sum_symm P Q +E 1)
      oE (equiv_sum_assoc _ _ _)^-1).
  Defined.

  Definition shift_l (P : HProp@{i}) (t : Tests) : Tests.
  Proof.
    exists (fun A B => t.1 (P + A) B).
    intros Q A B; cbn.
    rewrite (commute P Q A).
    apply t.2.
  Defined.

  Definition shift_r (P : HProp@{i}) (t : Tests) : Tests.
  Proof.
    exists (fun A B => t.1 A (P + B)).
    intros Q A B; cbn.
    rewrite (commute P Q B).
    apply t.2.
  Defined.

  Definition shift (P : HProp@{i}) : Tests <~> Tests.
  Proof.
    refine (equiv_adjointify (shift_r P) (shift_l P) _ _);
      intro t; apply path_sigma_hprop; cbn;
      apply path_forall; intro A; apply path_forall; intro B; apply t.2.
  Defined.

  Definition test_inj : Tests.
  Proof.
    exists (fun A B => Build_HProp (Trm@{i i} (Inj A B))).
    intros P A B.
    apply path_iff_hprop.
    - intros t Q h k. exact (t Q h (k o cancel_prop P A B)).
    - intros t Q h k. exact (t Q h (k o add_prop P A B)).
  Defined.

  (** Applying the shifted test to [(Unit, Empty)] asks whether [Unit] injects into [P + Empty]. *)
  Definition detect (P : HProp@{i})
    : shift P = shift (Build_HProp Unit) -> P.
  Proof.
    intro e.
    assert (t : (shift P test_inj).1 Unit Empty).
    { rewrite e. apply trm.
      exists (fun _ => inl tt).
      intros x y _. apply path_ishprop. }
    exact (t P _ (fun f => match f.1 tt with
                            | inl p => p | inr z => Empty_rec z end)).
  Defined.
End Permutations.

(** ** A small bouquet with a loop for each element of an arbitrary type *)

(** This is where the proof fails once [Wtil] accounts for the universe of [B]. *)

Definition Bouquet@{j | } (B : Type@{j}) : Type0
  := Wtil@{Set j Set} Unit B (fun _ => tt) (fun _ => tt)
       (fun _ => Unit) (fun _ => @equiv_idmap@{Set} Unit).

Definition vertex (B : Type) : Bouquet B := cct tt tt.
Definition Code (B : Type) : Type0 := vertex B = vertex B.
Definition letter {B : Type} (b : B) : Code B
  := @ppt Unit B (fun _ => tt) (fun _ => tt)
       (fun _ => Unit) (fun _ => @equiv_idmap Unit) b tt.

Section Extend.
  Context {B Q : Type} (q : Q) (f : B -> q = q).

  Definition extend_loop (p : Code B) : q = q
    := ap (@Wtil_rec Unit B (fun _ => tt) (fun _ => tt)
             (fun _ => Unit) (fun _ => @equiv_idmap Unit)
             Q (fun _ _ => q) (fun b _ => f b)) p.

  Definition extend_loop_beta (b : B)
    : extend_loop (letter b) = f b
    := @Wtil_rec_beta_ppt Unit B (fun _ => tt) (fun _ => tt)
         (fun _ => Unit) (fun _ => @equiv_idmap Unit)
         Q (fun _ _ => q) (fun b _ => f b) b tt.
End Extend.

Section TestsOnCodes.
  Context `{Univalence}.
  Universe i.

  (** By univalence, the permutations [shift] give loops in a universe. The computation rule for [Wtil] therefore lets us distinguish the code for truth. *)
  Definition reflect_truth (P : HProp@{i})
    : letter P = letter (Build_HProp Unit) -> P.
  Proof.
    intro e.
    apply detect.
    pose (t := fun Q : HProp@{i} => path_universe_uncurried (shift Q)).
    refine ((equiv_path_path_universe_uncurried _)^ @ _
      @ equiv_path_path_universe_uncurried _).
    apply (ap (equiv_path _ _)).
    exact ((extend_loop_beta _ t P)^ @ ap (extend_loop _ t) e
      @ extend_loop_beta _ t _).
  Defined.

  (** Every predicate on a large [B] extends, up to logical equivalence, to a small-valued relation on [Code B]. The relation need not itself be proof-irrelevant. *)
  Context {B : Type} (f : B -> HProp@{i}).

  Definition test (r : Code B) : Type0
    := extend_loop (vertex HProp@{i}) (letter o f) r
       = letter (Build_HProp Unit).

  Definition test_beta (b : B) : test (letter b) <-> f b.
  Proof.
    unfold test. rewrite extend_loop_beta.
    split.
    - apply reflect_truth.
    - intro u. apply ap, path_iff_hprop.
      + exact (fun _ => tt).
      + exact (fun _ => u).
  Defined.
End TestsOnCodes.

(** ** A well-founded tree that contains its own unfolding *)

Section Trees.
  Context `{Univalence}.
  Universe t.
  Constraint Set < t.

  Let Tree := W@{t Set} Type0 idmap.
  Let node := w_sup@{t Set} Type0 idmap.
  Let R := Code@{t} Tree.
  Let s : Tree -> R := @letter Tree.

  (** This Church encoding of mere existence only has to eliminate into small propositions. *)
  Let child (r : R) (w : Tree) : HProp@{t}
    := Build_HProp (Trm@{Set Set}
         {a : w_label w & s (w_arg w a) = r}).

  Let below (r z : R) : Type0 := test (child r) z.

  Lemma below_node (A : Type0) (f : A -> Tree) (a : A)
    : below (s (f a)) (s (node A f)).
  Proof.
    apply (snd (test_beta (child _) _)).
    exact (trm (a; 1)).
  Defined.

  (** Every tree gives an accessible code. *)
  Lemma accessible_code (w : Tree) : Accessible below (s w).
  Proof.
    induction w as [A f IH].
    apply acc. intros r e.
    apply (fst (test_beta (child r) (node A f))) in e.
    refine (e _ _ _).
    intros [a p]. exact (transport (Accessible below) p (IH a)).
  Defined.

  (** Conversely every accessible code unfolds to a tree, since the type of predecessors is small. *)
  Fixpoint decode (r : R) (h : Accessible below r) : Tree
    := match h with
       | acc k => node {z : R & below z r}
           (fun p => decode p.1 (k p.1 p.2))
       end.

  (** If the code of the unfolding is a predecessor of [r], the same is true one step down, contradicting accessibility. *)
  Lemma no_descent (r : R) (h : Accessible below r)
    : below (s (decode r h)) r -> Empty.
  Proof.
    induction h as [r k IH].
    intro e. refine (IH _ e _).
    exact (below_node {z : R & below z r}
      (fun p => decode p.1 (k p.1 p.2)) (s (decode r (acc below r k)); e)).
  Defined.

  (** Take all accessible codes as branches. The code of this very tree is accessible, so its unfolding is one of the branches. *)
  Theorem wtil_false : Empty.
  Proof.
    pose (u := node {r : R & Accessible below r}
      (fun p => decode p.1 p.2)).
    pose (h := accessible_code u).
    exact (no_descent (s u) h (below_node {r : R & Accessible below r}
      (fun p => decode p.1 p.2) (s u; h))).
  Defined.
End Trees.

Definition contradiction : Empty
  := @wtil_false HoTT.Axioms.Univalence.univalence_axiom.

Print Assumptions contradiction.
