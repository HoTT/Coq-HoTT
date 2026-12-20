Require Import Basics.Overture Types.Sigma.
Require Import Algebra.Groups.Group.
Require Import Algebra.Rings.Ring Algebra.Rings.Matrix.

(** * General linear groups *)

(** The general linear group [GL R n] is the group of units of the ring of [n] by [n] matrices over [R]: the matrices [M] for which there exists [N] such that [N M = I] and [M N = I]. *)
Definition GL (R : Ring) (n : nat) : Group
  := rng_unit_group (matrix_ring R n).

(** The inverse of [M : GL R n]: the matrix [N] such that [N M = I] and [M N = I]. *)
Definition matrix_GL_inv {R : Ring} {n : nat} (M : GL R n)
  : Matrix R n n
  := @inverse_elem (matrix_ring R n) M.1 M.2.

(** Elements of [GL R n] are equal if their matrices are. *)
Definition path_GL {R : Ring} {n : nat} (M N : GL R n)
  (p : M.1 = N.1)
  : M = N
  := path_sigma_hprop _ _ p.

(** If [N M = I] and [M N = I], then [M] is an element of [GL R n] with inverse [N]. *)
Definition Build_GL {R : Ring} {n : nat} (M N : Matrix R n n)
  (l : matrix_mult N M = identity_matrix R n)
  (r : matrix_mult M N = identity_matrix R n)
  : GL R n
  := (M; Build_IsInvertible (R:=matrix_ring R n) M N l r).

(** For every [M : GL R n], the inverse [N] of [M] satisfies [N M = I]. *)
Lemma matrix_GL_inv_l {R : Ring} {n : nat} (M : GL R n)
  : matrix_mult (matrix_GL_inv M) M.1 = identity_matrix R n.
Proof.
  exact (rng_inv_l (R:=matrix_ring R n) M.1).
Qed.

(** For every [M : GL R n], the inverse [N] of [M] satisfies [M N = I]. *)
Lemma matrix_GL_inv_r {R : Ring} {n : nat} (M : GL R n)
  : matrix_mult M.1 (matrix_GL_inv M) = identity_matrix R n.
Proof.
  exact (rng_inv_r (R:=matrix_ring R n) M.1).
Qed.
