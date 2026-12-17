From HoTT Require Import Basics.
Require Import Colimits.Pushout Limits.Pullback Homotopy.Join.Core.

(** * Fiberwise joins *)

(** The fiberwise join of two maps to [X] is the pushout of the projections from their pullback. *)
Section FiberwiseJoin.
  Universes i j k u.
  Constraint i <= u, j <= u, k <= u.
  Context {A : Type@{i}} {B : Type@{j}} {X : Type@{k}} (f : A -> X) (g : B -> X).

  Definition FiberwiseJoin@{|} : Type@{u}
    := Pushout@{u i j u} (pullback_pr1@{i k j u} (f:=f) (g:=g)) pullback_pr2.

  Definition fiberwise_join_map@{|} : FiberwiseJoin -> X
    := Pushout_rec X f g (pullback_commsq f g).
End FiberwiseJoin.

(** The total space of a family of joins is the fiberwise join of the two projections. *)
Definition equiv_sigma_join@{k i j l u | i <= l, j <= l, k <= u, l <= u}
  {X : Type@{k}} (P : X -> Type@{i}) (Q : X -> Type@{j})
  : sig@{k u} (fun x => Join@{i j l} (P x) (Q x))
    <~> FiberwiseJoin@{u u k u} (@pr1 X P) (@pr1 X Q).
Proof.
  refine (_ oE equiv_sigma_pushout@{k l i j u u u u u l} _ P Q (fun _ => fst) (fun _ => snd)).
  snapply (equiv_pushout (equiv_sigprod_pullback P Q) equiv_idmap equiv_idmap).
  1,2: reflexivity.
Defined.
