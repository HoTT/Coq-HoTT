From HoTT Require Import Basics.Overture Basics.Tactics.
From HoTT.WildCat Require Import Core Opposite MonicEpic.

(** * Tests for monomorphisms and epimorphisms *)

Section Tests.

  Context {A : Type} `{Is1Cat A} {a b : A}.

  (** Applying a proof of [Epic f] produces a goal stated in [A], not in [A^op]. *)
  Goal forall (f : a $-> b) `{!Epic f} {c : A} (g h : b $-> c),
      g $o f $== h $o f -> g $== h.
  Proof.
    intros f ef c g h p.
    apply ef.
    lazymatch goal with
    | |- @GpdHom _ _ _ _ (@cat_comp A _ _ a b c g f) (@cat_comp A _ _ a b c h f) => idtac
    end.
    exact p.
  Defined.

  (** The same holds when going through [isepic]. *)
  Goal forall (f : a $-> b) `{!Epic f} {c : A} (g h : b $-> c),
      g $o f $== h $o f -> g $== h.
  Proof.
    intros f ef c g h p.
    apply (isepic f).
    lazymatch goal with
    | |- @GpdHom _ _ _ _ (@cat_comp A _ _ a b c g f) (@cat_comp A _ _ a b c h f) => idtac
    end.
    exact p.
  Defined.

  (** Epimorphisms are monomorphisms in the opposite category and vice versa, and typeclass search knows this without looping on unknown categories. *)
  Goal forall (f : a $-> b) `{!Epic f}, Monic (A:=A^op) (b:=b) f.
  Proof. exact _. Defined.

  Goal forall (f : a $-> b) `{!Monic f}, Epic (A:=A^op) (a:=b) f.
  Proof. exact _. Defined.

  Goal forall (f : a $-> b), Monic (A:=A^op) (b:=b) f.
  Proof. intro f. Fail exact _. Abort.

  Goal forall (f : a $-> b), Epic (A:=A^op) (a:=b) f.
  Proof. intro f. Fail exact _. Abort.

  (** Bundling and unbundling are definitionally inverse, and [Epi] in [A^op] is definitionally [Mono] in [A]. *)
  Goal forall (f : a $-> b) `{ef : !Epic f},
      hom_epi (f; ef) = f.
  Proof. reflexivity. Defined.

  Goal forall (f : a $-> b) `{mf : !Monic f},
      hom_mono (f; mf) = f.
  Proof. reflexivity. Defined.

  Goal Epi (A:=A^op) b a = Mono a b.
  Proof. reflexivity. Defined.

End Tests.
