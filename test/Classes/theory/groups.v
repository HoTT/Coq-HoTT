From HoTT Require Import Basics.Overture.
From HoTT.Classes Require Import
  interfaces.canonical_names interfaces.abstract_algebra theory.groups.

Generalizable Variables R.

(** [rewrite] with lemmas stated using [sg_op] and [inv] works on ring operations, thanks to the equivalent keys declared in [canonical_names.v]. *)

(** [sg_op] and [plus] *)
Goal forall `{IsCRing R} (a b c d : R),
    (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros. rewrite swap_middle. reflexivity.
Defined.

(** [sg_op] and [mult] *)
Goal forall `{IsCRing R} (a b c d : R),
    (a * b) * (c * d) = (a * c) * (b * d).
Proof.
  intros. rewrite swap_middle. reflexivity.
Defined.

(** [inv] and [negate] *)
Goal forall `{IsRing R}, - 0 = 0 :> R.
Proof.
  intros. rewrite inverse_mon_unit. reflexivity.
Defined.
