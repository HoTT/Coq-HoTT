Require Import HoTT.Basics HoTT.Types.
Require Import Homotopy.IdentitySystems.

Local Set Polymorphic Inductive Cumulativity.

Local Open Scope path_scope.

Generalizable Variables A B f.

(** * Relational equivalences *)

(** This definition is due to Peter LeFanu Lumsdaine on the HoTT mailing list.  This definition gives more judgmental properties, though has the downside of jumping universe levels. *)
Class IsRelEquiv {A B : Type} (R : A -> B -> Type) := {
  relequiv_contr_f :: forall a, Contr {b : B & R a b};
  relequiv_contr_g :: forall b, Contr {a : A & R a b};
}.

Record RelEquiv A B := {
  equiv_rel : A -> B -> Type;
  rel_isrelequiv :: IsRelEquiv equiv_rel;
}.

Arguments equiv_rel {A B} _ _ _.

Definition issig_relequiv (A B : Type)
  : Equiv@{t t} (sig@{t t} IsRelEquiv) (RelEquiv A B)
  := ltac:(issig).

Definition issig_isrelequiv {A B : Type} (R : A -> B -> Type)
  : sig@{t t} _ <~> IsRelEquiv R
  := ltac:(issig).

(** Relation of the graph of a function *)
Definition rel_arrow {A : Type} {B : Type@{j}} (f : A -> B)
  : A -> B -> Type@{j}
  := fun a b => f a = b.

Abbreviation RelIsEquiv f := (IsRelEquiv (rel_arrow f)).

Local Instance ishprop_isrelequiv `{Funext} {A B : Type} (R : A -> B -> Type)
  : IsHProp (IsRelEquiv R)
  := istrunc_equiv_istrunc _ (issig_isrelequiv R).

Definition isequiv_relisequiv {A B : Type} (f : A -> B) `{RelIsEquiv f}
  : IsEquiv f.
Proof.
  apply isequiv_contr_map.
  exact (@relequiv_contr_g _ _ (rel_arrow f) _).
Defined.

Local Instance relisequiv_isequiv {A B : Type} (f : A -> B) `{IsEquiv _ _ f}
  : RelIsEquiv f.
Proof.
  rapply Build_IsRelEquiv.
Defined.

Definition iff_relisequiv_isequiv {A B : Type} (f : A -> B)
  : RelIsEquiv f <-> IsEquiv f.
Proof.
  split.
  - apply isequiv_relisequiv.
  - apply relisequiv_isequiv.
Defined.

Definition equiv_relisequiv_isequiv `{Funext} {A B : Type} (f : A -> B)
  : RelIsEquiv f <~> IsEquiv f.
Proof.
  apply equiv_iff_hprop_uncurried, iff_relisequiv_isequiv.
Defined.

Definition relequiv_equiv {A B : Type} (e : A <~> B) : RelEquiv A B
  := {| equiv_rel := rel_arrow e |}.

Definition equiv_relequiv {A B : Type} (e : RelEquiv A B) : A <~> B.
Proof.
  snapply equiv_adjointify.
  - exact (fun a => (center {b : B & equiv_rel e a b}).1).
  - exact (fun b => (center {a : A & equiv_rel e a b}).1).
  - intro x.
    napply (ap pr1 (contr (x; _))).
    exact (center {a : A & equiv_rel e a x}).2.
  - intro x.
    napply (ap pr1 (contr (x; _))).
    exact (center {b : B & equiv_rel e x b}).2.
Defined.

Definition equiv_path_relequiv `{Funext} {A B : Type} (e f : RelEquiv A B)
  : equiv_rel e = equiv_rel f <~> e = f.
Proof.
  equiv_via ((issig_relequiv _ _)^-1 e = (issig_relequiv _ _)^-1 f).
  - exact (equiv_path_sigma_hprop
      ((issig_relequiv A B)^-1 e) ((issig_relequiv A B)^-1 f)).
  - exact (equiv_inverse (equiv_ap _ _ _)).
Defined.

Local Instance isequiv_equiv_relequiv `{Univalence} (A B : Type)
  : IsEquiv@{t q} (@equiv_relequiv@{_ _ k p q} A B).
Proof.
  snapply (isequiv_adjointify _ relequiv_equiv).
  - intro e.
    apply path_equiv.
    reflexivity.
  - intros [R [contr_f contr_g]].
    apply equiv_path_relequiv; simpl.
    unfold rel_arrow; simpl.
    apply path_arrow; intro a.
    apply (path_arrow@{_ t t}); intro b.
    apply path_universe_uncurried, equiv_inverse.
    exact (equiv_path_from_contr _ _ (center {b : B & R a b}).2 _ b).
Defined.

Definition equiv_relequiv_equiv `{Univalence} {A B : Type}
  : RelEquiv@{_ _ k p q} A B <~> (A <~> B)
  := Build_Equiv _ _ equiv_relequiv _.

(** * Inverses and identities *)
Definition inverse_relequiv {A B : Type} (e : RelEquiv A B) : RelEquiv B A
  := {| equiv_rel b a := equiv_rel e a b;
    rel_isrelequiv := Build_IsRelEquiv _ _ _ _ _|}.

Definition reinv_V {A B : Type} (e : RelEquiv A B)
  : inverse_relequiv (inverse_relequiv e) = e
  := 1.

Definition relequiv_idmap (A : Type) : RelEquiv A A
  := {| equiv_rel a b := a = b |}.

(** If [relequiv_idmap] were judgmentally symmetric, path induction would imply that every loop is its own inverse.  However, assuming univalence, we can prove that it is propositionally symmetric. *)
Definition inverse_relequiv_idmap `{Univalence} (A : Type)
  : inverse_relequiv (relequiv_idmap A) = relequiv_idmap A.
Proof.
  apply equiv_path_relequiv; simpl.
  apply path_arrow; intro a.
  apply path_arrow; intro b.
  exact (path_universe_uncurried (equiv_path_inverse b a)).
Defined.

(** * Composition *)

(** Relational equivalences compose without truncation, since each fiber of the composite is equivalent to a sigma-type with a contractible base and contractible fibers. *)
Definition relequiv_compose {A B C : Type} (e1 : RelEquiv A B) (e2 : RelEquiv B C)
  : RelEquiv A C.
Proof.
  apply (Build_RelEquiv A C
    (fun a c => {b : B & equiv_rel e1 a b * equiv_rel e2 b c})).
  napply Build_IsRelEquiv.
  - intro a.
    rapply (contr_equiv'
      {br : {b : B & equiv_rel e1 a b} & {c : C & equiv_rel e2 br.1 c}}).
    make_equiv.
  - intro c.
    rapply (contr_equiv'
      {br : {b : B & equiv_rel e2 b c} & {a : A & equiv_rel e1 a br.1}}).
    make_equiv.
Defined.
