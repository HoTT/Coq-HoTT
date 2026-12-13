(** * Directed-complete partial orders *)

From HoTT Require Import Basics Types TruncType Truncations.Core.
From HoTT.Classes.interfaces Require Import canonical_names orders.
From HoTT.Spaces Require Import Nat.Core.

(** We develop domain theory following de Jong and Escardó, "Domain theory in constructive and predicative univalent foundations" (CSL 2021), and its formalization in the [DomainTheory] directory of the TypeTopology library. Suprema are taken of families [x : I -> A] rather than of subsets of [A]. Without propositional resizing it matters which universe the index types [I] live in: for a universe [v], a _[v]-dcpo_ is a partial order in which every directed family indexed by a type in [Type@{v}] has a supremum. The carrier and the order may live in other universes. The universe parameters of [IsDcpo@{v u t s}] are the index universe [v], the universe [u] of the carrier, the universe [t] of the order, and a universe [s] containing the other three, in which the statements about directed families live. *)

(** ** Suprema and directed families *)

(** The universe parameters are [u] for the carrier, [t] for the order, [w] for the index type of a family, and [s], containing the other three, for the statements that a family is directed or has a given supremum. *)

Definition IsUpperBound@{u t w} {A : Type@{u}} {Ale : Le@{u t} A}
  {I : Type@{w}} (x : I -> A) (a : A)
  := forall i, x i ≤ a.

Section Sup.
  Universes u t w s.
  Constraint u <= s, t <= s, w <= s.
  Context {A : Type@{u}} {Ale : Le@{u t} A}.

  Definition IsSup {I : Type@{w}} (x : I -> A) (a : A)
    := prod@{s s} (IsUpperBound x a) (forall b, IsUpperBound x b -> a ≤ b).

  Definition IsSemidirected {I : Type@{w}} (x : I -> A)
    := forall i j, merely@{s}
      (sig@{w t} (fun k => prod@{t t} (x i ≤ x k) (x j ≤ x k))).

  Definition IsDirected {I : Type@{w}} (x : I -> A)
    := prod@{w s} (merely@{w} I) (IsSemidirected x).
End Sup.

(** Assuming [Funext], [IsSemidirected x] and [IsDirected x] are propositions. If the order is a mere relation, so are [IsUpperBound x a] and [IsSup x a]. *)

Definition path_issup {A : Type} {Ale : Le A} `{!AntiSymmetric Ale}
  {I : Type} (x : I -> A) {a b : A} (p : IsSup x a) (q : IsSup x b)
  : a = b
  := antisymmetry Ale a b (snd p b (fst q)) (snd q a (fst p)).

Instance ishprop_hassup `{Funext} {A : Type} {Ale : Le A}
  `{!is_mere_relation A Ale} `{!AntiSymmetric Ale} {I : Type} (x : I -> A)
  : IsHProp {a : A & IsSup x a}.
Proof.
  apply hprop_allpath.
  intros [a p] [b q].
  apply path_sigma_hprop.
  exact (path_issup x p q).
Defined.

(** ** Dcpos *)

(** By [ishprop_hassup], assuming [Funext], the choice of a supremum is a property. *)
Class IsDcpo@{v u t s} {A : Type@{u}} (Ale : Le@{u t} A) := {
  isdcpo_partialorder :: PartialOrder Ale ;
  dcpo_hassup : forall (I : Type@{v}) (x : I -> A),
    IsDirected@{u t v s} x -> sig@{u s} (fun a => IsSup@{u t v s} x a)
}.

Arguments dcpo_hassup {A Ale _} I x _.

Section DcpoSup.
  Universes v u t s.
  Context {A : Type@{u}} {Ale : Le@{u t} A} `{!IsDcpo@{v u t s} Ale}.

  Definition dcpo_sup {I : Type@{v}} (x : I -> A) (d : IsDirected x) : A
    := (dcpo_hassup I x d).1.

  Definition issup_dcpo_sup {I : Type@{v}} (x : I -> A) (d : IsDirected x)
    : IsSup x (dcpo_sup x d)
    := (dcpo_hassup I x d).2.

  Definition path_dcpo_sup {I : Type@{v}} (x : I -> A) (d : IsDirected x)
    {a : A} (p : IsSup x a)
    : dcpo_sup x d = a
    := path_issup x (issup_dcpo_sup x d) p.
End DcpoSup.

(** ** Directed families *)

Definition isdirected_compose@{u t u' t' w s s'}
  {A : Type@{u}} {Ale : Le@{u t} A} {B : Type@{u'}} {Ble : Le@{u' t'} B}
  (f : A -> B) `{!OrderPreserving f} {I : Type@{w}} (x : I -> A)
  (d : IsDirected@{u t w s} x)
  : IsDirected@{u' t' w s'} (f o x).
Proof.
  split.
  - exact (fst d).
  - intros i j.
    refine (Trunc_rec@{s s'} _ (snd d i j)).
    intros [k [p q]].
    apply tr.
    exists k.
    split.
    + exact (order_preserving f _ _ p).
    + exact (order_preserving f _ _ q).
Defined.

Definition le_increasing_sequence {A : Type} {Ale : Le A} `{!PreOrder Ale}
  (x : nat -> A) (c : forall n, x n ≤ x n.+1%nat) {n m : nat}
  : (n <= m)%nat -> x n ≤ x m.
Proof.
  intro p.
  induction p as [|m p IH].
  - reflexivity.
  - exact (transitivity IH (c m)).
Defined.

Definition isdirected_increasing_sequence {A : Type} {Ale : Le A}
  `{!PreOrder Ale} (x : nat -> A) (c : forall n, x n ≤ x n.+1%nat)
  : IsDirected x.
Proof.
  split.
  - exact (tr 0%nat).
  - intros n m.
    apply tr.
    exists (nat_max n m).
    split.
    + exact (le_increasing_sequence x c (leq_nat_max_l n m)).
    + exact (le_increasing_sequence x c (leq_nat_max_r n m)).
Defined.

(** ** Monotone and Scott continuous maps *)

(** Monotone maps are the [OrderPreserving] maps of [Classes.interfaces.orders]. *)
Class IsScottContinuous@{v u t s u' t' s'} {A : Type@{u}} {B : Type@{u'}}
  {Ale : Le@{u t} A} {Ble : Le@{u' t'} B} `{!IsDcpo@{v u t s} Ale} (f : A -> B)
  := scott_continuous : forall (I : Type@{v}) (x : I -> A) (d : IsDirected x),
      IsSup@{u' t' v s'} (f o x) (f (dcpo_sup x d)).

Arguments scott_continuous {A B Ale Ble _} f {_} I x d.

Section ScottContinuous.
  Universes v u t s u' t' s'.
  Context {A : Type@{u}} {Ale : Le@{u t} A} `{!IsDcpo@{v u t s} Ale}.

  Local Definition isdirected_bool_family (x y : A) (p : x ≤ y)
    : IsDirected (Bool_rec A y x).
  Proof.
    split.
    - exact (tr true).
    - intros i j.
      apply tr.
      exists true.
      split.
      + destruct i; [reflexivity | exact p].
      + destruct j; [reflexivity | exact p].
  Defined.

  Local Definition issup_bool_family (x y : A) (p : x ≤ y)
    : IsSup (Bool_rec A y x) y.
  Proof.
    split.
    - intros [|]; [reflexivity | exact p].
    - intros t ub.
      exact (ub true).
  Defined.

  Context {B : Type@{u'}} {Ble : Le@{u' t'} B}.

  #[export] Instance ishprop_isscottcontinuous `{Funext}
    `{!is_mere_relation B Ble} (f : A -> B)
    : IsHProp (IsScottContinuous@{v u t s u' t' s'} f).
  Proof.
    unfold IsScottContinuous; exact _.
  Defined.

  (** For [x ≤ y], [y] is the supremum of the directed pair [x, y], so [f y] is an upper bound of [f x] and [f y]. *)
  #[export] Instance orderpreserving_isscottcontinuous (f : A -> B)
    `{!IsScottContinuous@{v u t s u' t' s'} f}
    : OrderPreserving f.
  Proof.
    intros x y p.
    pose (d := isdirected_bool_family x y p).
    refine (transport (fun a => f x ≤ f a)
      (path_dcpo_sup _ d (issup_bool_family x y p)) _).
    exact (fst (scott_continuous f Bool (Bool_rec A y x) d) false).
  Defined.
End ScottContinuous.

(** ** Pointed dcpos *)

Class IsPointedDcpo@{v u t s} {A : Type@{u}} (Ale : Le@{u t} A) `{Bottom A} := {
  ispointeddcpo_isdcpo :: IsDcpo@{v u t s} Ale ;
  bottom_least : forall x, ⊥ ≤ x
}.

Arguments bottom_least {A Ale _ _} x.

Definition path_bottom {A : Type} {Ale : Le A} `{Bottom A}
  `{!IsPointedDcpo Ale} (a : A) (p : forall x, a ≤ x)
  : a = ⊥
  := antisymmetry Ale a ⊥ (p ⊥) (bottom_least a).

(** ** Subdcpos *)

(** A subdcpo is a subtype closed under directed suprema. This is [is-closed-under-directed-sups] and the construction [subdcpo] in TypeTopology, [DomainTheory.Basics.Miscelanea]. *)
Section Subdcpo.
  Universes v u t s.
  Context {A : Type@{u}} {Ale : Le@{u t} A} `{!IsDcpo@{v u t s} Ale}.

  Class IsSubdcpo (B : A -> HProp) :=
    issubdcpo : forall (I : Type@{v}) (x : I -> A) (d : IsDirected x),
      (forall i, B (x i)) -> B (dcpo_sup x d).
End Subdcpo.

Arguments IsSubdcpo {A} Ale {_} B.
Arguments issubdcpo {A Ale _} B {_} I x d _.

Definition le_sig {A : Type} {Ale : Le A} (B : A -> Type) : Le (sig B)
  := fun a b => a.1 ≤ b.1.

Instance partialorder_sig {A : Type} {Ale : Le A} `{!PartialOrder Ale}
  (B : A -> HProp) : PartialOrder (le_sig B).
Proof.
  split.
  - exact _.
  - intros a b. exact (po_hprop a.1 b.1).
  - split.
    + intro a. exact (reflexivity a.1).
    + intros a b c. unfold le, le_sig. apply transitivity.
  - intros a b p q.
    apply path_sigma_hprop.
    exact (antisymmetry Ale a.1 b.1 p q).
Defined.

Section SubdcpoInclusion.
  Universes v u t s.
  Context {A : Type@{u}} {Ale : Le@{u t} A} `{!IsDcpo@{v u t s} Ale}
    (B : A -> HProp) `{!IsSubdcpo Ale B}.

  Local Existing Instance le_sig.
  Local Instance orderpreserving_pr1_sig : OrderPreserving (@pr1 A B)
    := fun _ _ => idmap.

  #[export] Instance isdcpo_sig : IsDcpo@{v _ t _} (le_sig B).
  Proof.
    split.
    - exact _.
    - intros I x d.
      pose (d' := isdirected_compose pr1 x d).
      exists (dcpo_sup (pr1 o x) d'; issubdcpo B I (pr1 o x) d' (fun i => (x i).2)).
      split.
      + exact (fst (issup_dcpo_sup (pr1 o x) d')).
      + intros b ub.
        exact (snd (issup_dcpo_sup (pr1 o x) d') b.1 ub).
  Defined.

  #[export] Instance isscottcontinuous_pr1_sig : IsScottContinuous (@pr1 A B).
  Proof.
    intros I x d.
    exact (issup_dcpo_sup (pr1 o x) (isdirected_compose pr1 x d)).
  Defined.
End SubdcpoInclusion.
