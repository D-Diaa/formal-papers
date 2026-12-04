/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Diagonal Tensor-Power Extensions of Algebra Morphisms

This module constructs the diagonal $2$-fold and $3$-fold tensor-power extensions of
$\Bbbk$-algebra homomorphisms and $\Bbbk$-algebra equivalences over a commutative semiring $\Bbbk$,
together with their evaluation rules, linear-map and algebra-homomorphism bridges, functoriality,
inverse cancellation, $\mathbb{N}$- and $\mathbb{Z}$-power laws in the automorphism group, and
structural compatibilities with canonical tensor-product morphisms. All results are proved
unconditionally under standard Lean axioms.

1. Diagonal tensor-power extensions of $\Bbbk$-algebra homomorphisms (`PaperLib.AlgHom.tensorTwo`,
   `PaperLib.AlgHom.tensorThree`), pure and semi-pure tensor evaluation, underlying linear-map
   bridges, identity and composition functoriality, compatibility with canonical inclusions,
   symmetry (`Algebra.TensorProduct.comm`) and left-commutativity
   (`Algebra.TensorProduct.leftComm`), and preservation of surjectivity.
2. Diagonal tensor-power extensions of $\Bbbk$-algebra equivalences (`PaperLib.AlgEquiv.tensorTwo`,
   `PaperLib.AlgEquiv.tensorThree`), underlying `AlgHom`, `LinearEquiv`, and `LinearMap` bridges,
   symmetry and two-sided inverse cancellation, reflexivity and transitivity,
   symmetry/left-commutativity intertwiners, and bundled automorphism group homomorphisms
   (`PaperLib.AlgEquiv.tensorTwoHom`, `PaperLib.AlgEquiv.tensorThreeHom`) with $\mathbb{N}$- and
   $\mathbb{Z}$-power laws.
3. Compatibility with commutative algebra multiplication (`Algebra.TensorProduct.lmul'`) and the
   difference linear map (`Algebra.TensorProduct.includeLeftSubRight`), together with a nontrivial
   polynomial shift automorphism witness on `Polynomial ℤ`.

## Main definitions

- `PaperLib.AlgHom.tensorTwo`, `PaperLib.AlgHom.tensorThree`: diagonal $2$-fold and $3$-fold
  tensor-power extensions of $\Bbbk$-algebra homomorphisms.
- `PaperLib.AlgEquiv.tensorTwo`, `PaperLib.AlgEquiv.tensorTwoHom`,
  `PaperLib.AlgEquiv.tensorThree`, `PaperLib.AlgEquiv.tensorThreeHom`: diagonal $2$-fold and
  $3$-fold tensor-power extensions of $\Bbbk$-algebra equivalences and bundled automorphism group
  homomorphisms.

## Main results

- `PaperLib.AlgHom.tensorTwo_comp`, `PaperLib.AlgHom.tensorThree_comp`,
  `PaperLib.AlgEquiv.tensorTwo_trans`, `PaperLib.AlgEquiv.tensorThree_trans`,
  `PaperLib.AlgEquiv.tensorTwo_pow`, `PaperLib.AlgEquiv.tensorTwo_zpow`,
  `PaperLib.AlgEquiv.tensorThree_pow`, `PaperLib.AlgEquiv.tensorThree_zpow`: functoriality and
  $\mathbb{N}$- and $\mathbb{Z}$-power laws for diagonal tensor extensions.
- `PaperLib.AlgHom.comm_comp_tensorTwo`, `PaperLib.AlgHom.leftComm_comp_tensorThree`,
  `PaperLib.AlgEquiv.tensorTwo_trans_comm`, `PaperLib.AlgEquiv.commute_comm_tensorTwo`,
  `PaperLib.AlgEquiv.tensorThree_trans_leftComm`: symmetry and left-commutativity intertwiners.
- `PaperLib.AlgHom.tensorTwo_surjective`, `PaperLib.AlgHom.tensorThree_surjective`: preservation
  of surjectivity.
- `PaperLib.AlgHom.lmul'_comp_tensorTwo`, `PaperLib.AlgHom.lmul'_tensorTwo_apply`,
  `PaperLib.AlgEquiv.lmul'_tensorTwo_apply`, `PaperLib.AlgEquiv.lmul'_tensorTwo_pow_apply`,
  `PaperLib.AlgEquiv.lmul'_tensorTwo_zpow_apply`: compatibility with commutative multiplication
  `lmul'`.
- `PaperLib.AlgHom.tensorTwo_comp_includeLeftSubRight`,
  `PaperLib.AlgHom.tensorTwo_includeLeftSubRight_apply`: compatibility with
  `Algebra.TensorProduct.includeLeftSubRight`.
- `PaperLib.AlgEquiv.tensorTwo_and_tensorThree_algEquivAevalXAddC_one_ne_one`,
  `PaperLib.AlgEquiv.exists_nontrivial_tensorTwo_and_tensorThree_ne_one`: nontriviality witnesses
  for the shift automorphism on `Polynomial ℤ`.

## References

* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Springer-Verlag, New York, Ch. II, Section II.4,
  doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  Section 4, ISBN 3-540-64243-9, Zbl 0904.00001.

## Tags

tensor product, diagonal extension, algebra homomorphism, algebra equivalence, automorphism group
-/

public section

section ExtendingHomomorphisms

open TensorProduct

namespace PaperLib.AlgHom

variable {𝕜 : Type*} [CommSemiring 𝕜]
variable {V : Type*} [Semiring V] [Algebra 𝕜 V]
variable {W : Type*} [Semiring W] [Algebra 𝕜 W]
variable {Y : Type*} [Semiring Y] [Algebra 𝕜 Y]

/-- Diagonal extension $f \otimes f \colon V \otimes_{\Bbbk} V \to W \otimes_{\Bbbk} W$ of a
$\Bbbk$-algebra homomorphism $f \colon V \to W$ to the $2$-fold tensor power over a commutative
semiring $\Bbbk$. -/
@[expose]
def tensorTwo (f : V →ₐ[𝕜] W) : V ⊗[𝕜] V →ₐ[𝕜] W ⊗[𝕜] W :=
  Algebra.TensorProduct.map f f

/-- Equational unfolding of `PaperLib.AlgHom.tensorTwo` in terms of
`Algebra.TensorProduct.map`. -/
theorem tensorTwo_def (f : V →ₐ[𝕜] W) :
    tensorTwo f = Algebra.TensorProduct.map f f := rfl

/-- Pointwise unfolding of `PaperLib.AlgHom.tensorTwo` in terms of
`Algebra.TensorProduct.map`. -/
theorem tensorTwo_apply (f : V →ₐ[𝕜] W) (x : V ⊗[𝕜] V) :
    tensorTwo f x = Algebra.TensorProduct.map f f x := rfl

/-- Evaluating `PaperLib.AlgHom.tensorTwo` of $f \colon V \to W$ on a pure tensor $a \otimes b$
yields $f(a) \otimes f(b)$. -/
@[simp, grind =]
theorem tensorTwo_tmul (f : V →ₐ[𝕜] W) (a b : V) :
    tensorTwo f (a ⊗ₜ[𝕜] b) = f a ⊗ₜ[𝕜] f b := rfl

/-- The underlying $\Bbbk$-linear map of `PaperLib.AlgHom.tensorTwo` of $f \colon V \to W$
coincides with the diagonal module tensor map of the underlying linear map of $f$. -/
@[simp, grind =]
theorem toLinearMap_tensorTwo (f : V →ₐ[𝕜] W) :
    (tensorTwo f).toLinearMap =
      TensorProduct.AlgebraTensorModule.map f.toLinearMap f.toLinearMap := rfl

/-- Diagonal extension of the identity $\Bbbk$-algebra homomorphism to $V \otimes_{\Bbbk} V$ is the
identity $\Bbbk$-algebra homomorphism. -/
@[simp, grind =]
theorem tensorTwo_id : tensorTwo (AlgHom.id 𝕜 V) = AlgHom.id 𝕜 (V ⊗[𝕜] V) :=
  Algebra.TensorProduct.map_id

/-- Pointwise evaluation of `PaperLib.AlgHom.tensorTwo` applied to `AlgHom.id` acts as the
identity on $V \otimes_{\Bbbk} V$. -/
@[grind =]
theorem tensorTwo_id_apply (x : V ⊗[𝕜] V) :
    tensorTwo (AlgHom.id 𝕜 V) x = x := by
  simp

/-- Diagonal extension to the $2$-fold tensor power commutes with composition of $\Bbbk$-algebra
homomorphisms. -/
@[simp, grind =]
theorem tensorTwo_comp (g : W →ₐ[𝕜] Y) (f : V →ₐ[𝕜] W) :
    tensorTwo (g.comp f) = (tensorTwo g).comp (tensorTwo f) :=
  Algebra.TensorProduct.map_comp g f g f

/-- Pointwise evaluation of `PaperLib.AlgHom.tensorTwo` on `AlgHom.comp` of $g$ and $f$ at
$x \in V \otimes_{\Bbbk} V$ equals $g^{\otimes 2}(f^{\otimes 2}(x))$. -/
@[grind =]
theorem tensorTwo_comp_apply (g : W →ₐ[𝕜] Y) (f : V →ₐ[𝕜] W) (x : V ⊗[𝕜] V) :
    tensorTwo (g.comp f) x = tensorTwo g (tensorTwo f x) := by
  simp

/-- Diagonal extension $f \otimes (f \otimes f) \colon V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V) \to
W \otimes_{\Bbbk} (W \otimes_{\Bbbk} W)$ of a $\Bbbk$-algebra homomorphism $f \colon V \to W$ to
the $3$-fold tensor power. -/
@[expose]
def tensorThree (f : V →ₐ[𝕜] W) : V ⊗[𝕜] (V ⊗[𝕜] V) →ₐ[𝕜] W ⊗[𝕜] (W ⊗[𝕜] W) :=
  Algebra.TensorProduct.map f (tensorTwo f)

/-- Equational unfolding of `PaperLib.AlgHom.tensorThree` in terms of `Algebra.TensorProduct.map`
and `PaperLib.AlgHom.tensorTwo`. -/
theorem tensorThree_def (f : V →ₐ[𝕜] W) :
    tensorThree f = Algebra.TensorProduct.map f (tensorTwo f) := rfl

/-- Pointwise unfolding of `PaperLib.AlgHom.tensorThree` in terms of `Algebra.TensorProduct.map`
and `PaperLib.AlgHom.tensorTwo`. -/
theorem tensorThree_apply (f : V →ₐ[𝕜] W) (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    tensorThree f x = Algebra.TensorProduct.map f (tensorTwo f) x := rfl

/-- Evaluating `PaperLib.AlgHom.tensorThree` of $f \colon V \to W$ on $a \otimes A$ with
$A \in V \otimes_{\Bbbk} V$ yields $f(a) \otimes f^{\otimes 2}(A)$. -/
@[simp, grind =]
theorem tensorThree_tmul_tensorTwo (f : V →ₐ[𝕜] W) (a : V) (A : V ⊗[𝕜] V) :
    tensorThree f (a ⊗ₜ[𝕜] A) = f a ⊗ₜ[𝕜] tensorTwo f A := rfl

/-- Evaluating `PaperLib.AlgHom.tensorThree` of $f \colon V \to W$ on $a \otimes (b \otimes c)$
yields $f(a) \otimes (f(b) \otimes f(c))$. -/
@[grind =]
theorem tensorThree_tmul (f : V →ₐ[𝕜] W) (a b c : V) :
    tensorThree f (a ⊗ₜ[𝕜] (b ⊗ₜ[𝕜] c)) = f a ⊗ₜ[𝕜] (f b ⊗ₜ[𝕜] f c) := rfl

/-- The underlying $\Bbbk$-linear map of `PaperLib.AlgHom.tensorThree` of $f \colon V \to W$
coincides with the iterated module tensor map of the underlying linear map of $f$. -/
@[simp, grind =]
theorem toLinearMap_tensorThree (f : V →ₐ[𝕜] W) :
    (tensorThree f).toLinearMap =
      TensorProduct.AlgebraTensorModule.map f.toLinearMap
        (TensorProduct.AlgebraTensorModule.map f.toLinearMap f.toLinearMap) := rfl

/-- Diagonal extension of the identity $\Bbbk$-algebra homomorphism to
$V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ is the identity $\Bbbk$-algebra homomorphism. -/
@[simp, grind =]
theorem tensorThree_id : tensorThree (AlgHom.id 𝕜 V) = AlgHom.id 𝕜 (V ⊗[𝕜] (V ⊗[𝕜] V)) := by
  simp only [tensorThree_def, tensorTwo_id, Algebra.TensorProduct.map_id]

/-- Pointwise evaluation of `PaperLib.AlgHom.tensorThree` applied to `AlgHom.id` acts as the
identity on $V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$. -/
@[grind =]
theorem tensorThree_id_apply (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    tensorThree (AlgHom.id 𝕜 V) x = x := by
  simp

/-- Diagonal extension to the $3$-fold tensor power commutes with composition of $\Bbbk$-algebra
homomorphisms. -/
@[simp, grind =]
theorem tensorThree_comp (g : W →ₐ[𝕜] Y) (f : V →ₐ[𝕜] W) :
    tensorThree (g.comp f) = (tensorThree g).comp (tensorThree f) := by
  simp only [tensorThree_def, tensorTwo_comp, Algebra.TensorProduct.map_comp]

/-- Pointwise evaluation of `PaperLib.AlgHom.tensorThree` on `AlgHom.comp` of $g$ and $f$ at
$x \in V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ equals $g^{\otimes 3}(f^{\otimes 3}(x))$. -/
@[grind =]
theorem tensorThree_comp_apply (g : W →ₐ[𝕜] Y) (f : V →ₐ[𝕜] W) (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    tensorThree (g.comp f) x = tensorThree g (tensorThree f x) := by
  simp

/-- Composing `PaperLib.AlgHom.tensorTwo` of $f \colon V \to W$ with the left canonical inclusion
`Algebra.TensorProduct.includeLeft` equals `includeLeft` composed with $f$. -/
@[simp, grind =]
theorem tensorTwo_comp_includeLeft (f : V →ₐ[𝕜] W) :
    (tensorTwo f).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft.comp f :=
  Algebra.TensorProduct.map_comp_includeLeft f f

/-- Composing `PaperLib.AlgHom.tensorTwo` of $f \colon V \to W$ with the right canonical inclusion
`Algebra.TensorProduct.includeRight` equals `includeRight` composed with $f$. -/
@[simp, grind =]
theorem tensorTwo_comp_includeRight (f : V →ₐ[𝕜] W) :
    (tensorTwo f).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight.comp f :=
  Algebra.TensorProduct.map_comp_includeRight f f

/-- Pointwise evaluation of `PaperLib.AlgHom.tensorTwo` on `Algebra.TensorProduct.includeLeft`
commutes with $f \colon V \to W$. -/
@[grind =]
theorem tensorTwo_includeLeft_apply (f : V →ₐ[𝕜] W) (a : V) :
    tensorTwo f (Algebra.TensorProduct.includeLeft (S := 𝕜) a) =
      Algebra.TensorProduct.includeLeft (S := 𝕜) (f a) :=
  DFunLike.congr_fun (tensorTwo_comp_includeLeft f) a

/-- Pointwise evaluation of `PaperLib.AlgHom.tensorTwo` on `Algebra.TensorProduct.includeRight`
commutes with $f \colon V \to W$. -/
@[grind =]
theorem tensorTwo_includeRight_apply (f : V →ₐ[𝕜] W) (a : V) :
    tensorTwo f (Algebra.TensorProduct.includeRight a) =
      Algebra.TensorProduct.includeRight (f a) :=
  DFunLike.congr_fun (tensorTwo_comp_includeRight f) a

/-- Diagonal $2$-fold tensor extension of $f \colon V \to W$ intertwines the factor-swap symmetry
`Algebra.TensorProduct.comm`. -/
theorem comm_comp_tensorTwo (f : V →ₐ[𝕜] W) :
    (Algebra.TensorProduct.comm 𝕜 W W).toAlgHom.comp (tensorTwo f) =
      (tensorTwo f).comp (Algebra.TensorProduct.comm 𝕜 V V).toAlgHom :=
  Algebra.TensorProduct.comm_comp_map f f

/-- Pointwise equivariance of `PaperLib.AlgHom.tensorTwo` of $f \colon V \to W$ with respect to the
factor-swap symmetry `Algebra.TensorProduct.comm`. -/
@[grind =]
theorem comm_tensorTwo_apply (f : V →ₐ[𝕜] W) (x : V ⊗[𝕜] V) :
    Algebra.TensorProduct.comm 𝕜 W W (tensorTwo f x) =
      tensorTwo f (Algebra.TensorProduct.comm 𝕜 V V x) :=
  DFunLike.congr_fun (comm_comp_tensorTwo f) x

/-- Diagonal $3$-fold tensor extension of $f \colon V \to W$ intertwines the left-commutativity
isomorphism `Algebra.TensorProduct.leftComm`. -/
theorem leftComm_comp_tensorThree (f : V →ₐ[𝕜] W) :
    (Algebra.TensorProduct.leftComm 𝕜 W W W).toAlgHom.comp (tensorThree f) =
      (tensorThree f).comp (Algebra.TensorProduct.leftComm 𝕜 V V V).toAlgHom :=
  AlgHom.toLinearMap_injective (TensorProduct.ext_threefold' fun _ _ _ ↦ rfl)

/-- If a $\Bbbk$-algebra homomorphism $f \colon V \to W$ is surjective, then its diagonal $2$-fold
tensor extension $f^{\otimes 2}$ is surjective. -/
theorem tensorTwo_surjective {f : V →ₐ[𝕜] W} (hf : Function.Surjective f) :
    Function.Surjective (tensorTwo f) :=
  _root_.TensorProduct.map_surjective (g := f.toLinearMap) (g' := f.toLinearMap) hf hf

/-- If a $\Bbbk$-algebra homomorphism $f \colon V \to W$ is surjective, then its diagonal $3$-fold
tensor extension $f^{\otimes 3}$ is surjective. -/
theorem tensorThree_surjective {f : V →ₐ[𝕜] W} (hf : Function.Surjective f) :
    Function.Surjective (tensorThree f) :=
  _root_.TensorProduct.map_surjective (g := f.toLinearMap) (g' := (tensorTwo f).toLinearMap)
    hf (tensorTwo_surjective hf)

end PaperLib.AlgHom

end ExtendingHomomorphisms

section ExtendingEquivalences

open TensorProduct

namespace PaperLib.AlgEquiv

variable {𝕜 : Type*} [CommSemiring 𝕜]
variable {V : Type*} [Semiring V] [Algebra 𝕜 V]
variable {W : Type*} [Semiring W] [Algebra 𝕜 W]
variable {Y : Type*} [Semiring Y] [Algebra 𝕜 Y]

/-- Diagonal extension $S \otimes S \colon V \otimes_{\Bbbk} V \simeq_{\Bbbk} W \otimes_{\Bbbk} W$
of a $\Bbbk$-algebra equivalence $S \colon V \simeq_{\Bbbk} W$ to the $2$-fold tensor power. -/
@[expose]
def tensorTwo (S : V ≃ₐ[𝕜] W) : V ⊗[𝕜] V ≃ₐ[𝕜] W ⊗[𝕜] W :=
  Algebra.TensorProduct.congr S S

/-- Equational unfolding of `PaperLib.AlgEquiv.tensorTwo` in terms of
`Algebra.TensorProduct.congr`. -/
theorem tensorTwo_def (S : V ≃ₐ[𝕜] W) :
    tensorTwo S = Algebra.TensorProduct.congr S S := rfl

/-- Pointwise evaluation of `PaperLib.AlgEquiv.tensorTwo` agrees with `PaperLib.AlgHom.tensorTwo`
of the underlying $\Bbbk$-algebra homomorphism of $S$. -/
theorem tensorTwo_apply (S : V ≃ₐ[𝕜] W) (x : V ⊗[𝕜] V) :
    tensorTwo S x = AlgHom.tensorTwo S.toAlgHom x := rfl

/-- Evaluating `PaperLib.AlgEquiv.tensorTwo` of $S \colon V \simeq_{\Bbbk} W$ on a pure tensor
$a \otimes b$ yields $S(a) \otimes S(b)$. -/
@[simp, grind =]
theorem tensorTwo_tmul (S : V ≃ₐ[𝕜] W) (a b : V) :
    tensorTwo S (a ⊗ₜ[𝕜] b) = S a ⊗ₜ[𝕜] S b := rfl

/-- Under `PaperLib.AlgEquiv.tensorTwo` and `AlgEquiv.symm`, the inverse $(S^{\otimes 2})^{-1}$
coincides with $(S^{-1})^{\otimes 2}$. -/
@[simp, grind =]
theorem tensorTwo_symm (S : V ≃ₐ[𝕜] W) : (tensorTwo S).symm = tensorTwo S.symm := rfl

/-- Pointwise evaluation of `AlgEquiv.symm` of $S^{\otimes 2}$ (`PaperLib.AlgEquiv.tensorTwo`)
equals $(S^{-1})^{\otimes 2}$ on $W \otimes_{\Bbbk} W$. -/
@[grind =]
theorem tensorTwo_symm_apply (S : V ≃ₐ[𝕜] W) (y : W ⊗[𝕜] W) :
    (tensorTwo S).symm y = tensorTwo S.symm y := rfl

/-- Evaluating the inverse of $S^{\otimes 2}$ (`PaperLib.AlgEquiv.tensorTwo`) on a pure tensor
$a \otimes b$ yields $S^{-1}(a) \otimes S^{-1}(b)$. -/
@[grind =]
theorem tensorTwo_symm_tmul (S : V ≃ₐ[𝕜] W) (a b : W) :
    (tensorTwo S).symm (a ⊗ₜ[𝕜] b) = S.symm a ⊗ₜ[𝕜] S.symm b := rfl

/-- Left cancellation of $(S^{-1})^{\otimes 2}$ (`PaperLib.AlgEquiv.tensorTwo` on `AlgEquiv.symm`)
against $S^{\otimes 2}$ on $V \otimes_{\Bbbk} V$. -/
@[simp, grind =]
theorem symm_tensorTwo_tensorTwo_apply (S : V ≃ₐ[𝕜] W) (x : V ⊗[𝕜] V) :
    tensorTwo S.symm (tensorTwo S x) = x :=
  (tensorTwo S).symm_apply_apply x

/-- Right cancellation of $S^{\otimes 2}$ (`PaperLib.AlgEquiv.tensorTwo`) against
$(S^{-1})^{\otimes 2}$ on $W \otimes_{\Bbbk} W$. -/
@[simp, grind =]
theorem tensorTwo_symm_tensorTwo_apply (S : V ≃ₐ[𝕜] W) (y : W ⊗[𝕜] W) :
    tensorTwo S (tensorTwo S.symm y) = y :=
  (tensorTwo S).apply_symm_apply y

/-- Coercing $S^{\otimes 2}$ (`PaperLib.AlgEquiv.tensorTwo`) to an `AlgHom` via `AlgEquiv.toAlgHom`
yields `PaperLib.AlgHom.tensorTwo` on the underlying homomorphism of $S$. -/
@[simp, grind =]
theorem toAlgHom_tensorTwo (S : V ≃ₐ[𝕜] W) :
    (tensorTwo S).toAlgHom = AlgHom.tensorTwo S.toAlgHom := rfl

/-- Evaluating `PaperLib.AlgHom.tensorTwo` of `AlgEquiv.toAlgHom` of $S$ at
$x \in V \otimes_{\Bbbk} V$ simplifies to `PaperLib.AlgEquiv.tensorTwo` of $S$ at $x$. -/
@[simp, grind =]
theorem tensorTwo_toAlgHom_apply (S : V ≃ₐ[𝕜] W) (x : V ⊗[𝕜] V) :
    AlgHom.tensorTwo S.toAlgHom x = tensorTwo S x := rfl

/-- Coercing `PaperLib.AlgEquiv.tensorTwo` of $S \colon V \simeq_{\Bbbk} W$ to a $\Bbbk$-linear
equivalence yields the diagonal module tensor equivalence of the underlying linear equivalence of
$S$. -/
@[simp, grind =]
theorem toLinearEquiv_tensorTwo (S : V ≃ₐ[𝕜] W) :
    (tensorTwo S).toLinearEquiv =
      TensorProduct.AlgebraTensorModule.congr S.toLinearEquiv S.toLinearEquiv := rfl

/-- Coercing `PaperLib.AlgEquiv.tensorTwo` of $S \colon V \simeq_{\Bbbk} W$ to a $\Bbbk$-linear map
yields the diagonal module tensor map of the underlying linear map of $S$. -/
@[simp, grind =]
theorem toLinearMap_tensorTwo (S : V ≃ₐ[𝕜] W) :
    (tensorTwo S).toLinearMap =
      TensorProduct.AlgebraTensorModule.map S.toLinearMap S.toLinearMap := rfl

/-- Diagonal extension of `AlgEquiv.refl` to $V \otimes_{\Bbbk} V$ is `AlgEquiv.refl`. -/
@[simp, grind =]
theorem tensorTwo_refl : tensorTwo (AlgEquiv.refl : V ≃ₐ[𝕜] V) = AlgEquiv.refl := by
  ext x
  exact DFunLike.congr_fun AlgHom.tensorTwo_id x

/-- Pointwise evaluation of `PaperLib.AlgEquiv.tensorTwo` applied to `AlgEquiv.refl` acts as the
identity on $V \otimes_{\Bbbk} V$. -/
@[grind =]
theorem tensorTwo_refl_apply (x : V ⊗[𝕜] V) :
    tensorTwo (AlgEquiv.refl : V ≃ₐ[𝕜] V) x = x := by
  simp

/-- Diagonal extension to $V \otimes_{\Bbbk} V$ commutes with `AlgEquiv.trans`. -/
@[simp, grind =]
theorem tensorTwo_trans (S₁ : V ≃ₐ[𝕜] W) (S₂ : W ≃ₐ[𝕜] Y) :
    tensorTwo (S₁.trans S₂) = (tensorTwo S₁).trans (tensorTwo S₂) := by
  ext x
  exact DFunLike.congr_fun (AlgHom.tensorTwo_comp S₂.toAlgHom S₁.toAlgHom) x

/-- Pointwise evaluation of `PaperLib.AlgEquiv.tensorTwo` on `AlgEquiv.trans` of $S_1$ and $S_2$
at $x \in V \otimes_{\Bbbk} V$ equals $S_2^{\otimes 2}(S_1^{\otimes 2}(x))$. -/
@[grind =]
theorem tensorTwo_trans_apply (S₁ : V ≃ₐ[𝕜] W) (S₂ : W ≃ₐ[𝕜] Y) (x : V ⊗[𝕜] V) :
    tensorTwo (S₁.trans S₂) x = tensorTwo S₂ (tensorTwo S₁ x) := by
  simp

variable (𝕜 V) in
/-- Bundled `MonoidHom` sending a $\Bbbk$-algebra automorphism
$S \in \mathrm{Aut}_{\Bbbk\text{-}\mathrm{Alg}}(V)$ to $S^{\otimes 2}$. -/
@[expose]
def tensorTwoHom : (V ≃ₐ[𝕜] V) →* (V ⊗[𝕜] V ≃ₐ[𝕜] V ⊗[𝕜] V) where
  toFun := tensorTwo
  map_one' := tensorTwo_refl
  map_mul' S₁ S₂ := tensorTwo_trans S₂ S₁

/-- Equational unfolding of `PaperLib.AlgEquiv.tensorTwoHom`. -/
theorem tensorTwoHom_def :
    tensorTwoHom 𝕜 V =
      { toFun := tensorTwo
        map_one' := tensorTwo_refl
        map_mul' := fun S₁ S₂ ↦ tensorTwo_trans S₂ S₁ } := rfl

/-- Evaluating `PaperLib.AlgEquiv.tensorTwoHom` at
$S \in \mathrm{Aut}_{\Bbbk\text{-}\mathrm{Alg}}(V)$ returns `PaperLib.AlgEquiv.tensorTwo` applied
to $S$. -/
@[simp, grind =]
theorem tensorTwoHom_apply (S : V ≃ₐ[𝕜] V) : tensorTwoHom 𝕜 V S = tensorTwo S := rfl

/-- Diagonal extension `PaperLib.AlgEquiv.tensorTwo` sends the identity automorphism $1$ of $V$ to
$1$. -/
@[simp, grind =]
theorem tensorTwo_one : tensorTwo (1 : V ≃ₐ[𝕜] V) = 1 :=
  map_one (tensorTwoHom 𝕜 V)

/-- Diagonal extension `PaperLib.AlgEquiv.tensorTwo` preserves multiplication in the automorphism
group of $V$. -/
@[simp, grind =]
theorem tensorTwo_mul (S₁ S₂ : V ≃ₐ[𝕜] V) :
    tensorTwo (S₁ * S₂) = tensorTwo S₁ * tensorTwo S₂ :=
  map_mul (tensorTwoHom 𝕜 V) S₁ S₂

/-- Diagonal extension `PaperLib.AlgEquiv.tensorTwo` commutes with group inversion in the
automorphism group of $V$. -/
@[simp, grind =]
theorem tensorTwo_inv (S : V ≃ₐ[𝕜] V) : tensorTwo S⁻¹ = (tensorTwo S)⁻¹ :=
  map_inv (tensorTwoHom 𝕜 V) S

/-- Diagonal extension to $V \otimes_{\Bbbk} V$ commutes with natural powers $S^n$. -/
@[simp, grind =]
theorem tensorTwo_pow (S : V ≃ₐ[𝕜] V) (n : ℕ) : tensorTwo (S ^ n) = tensorTwo S ^ n :=
  map_pow (tensorTwoHom 𝕜 V) S n

/-- Diagonal extension to $V \otimes_{\Bbbk} V$ commutes with integer powers $S^n$. -/
@[simp, grind =]
theorem tensorTwo_zpow (S : V ≃ₐ[𝕜] V) (n : ℤ) : tensorTwo (S ^ n) = tensorTwo S ^ n :=
  map_zpow (tensorTwoHom 𝕜 V) S n

/-- Action of $(S^{\otimes 2})^n$ (`PaperLib.AlgEquiv.tensorTwo`, $n \in \mathbb{N}$) on a pure
tensor $a \otimes b$ equals $S^n(a) \otimes S^n(b)$. -/
@[grind =]
theorem tensorTwo_pow_tmul (S : V ≃ₐ[𝕜] V) (n : ℕ) (a b : V) :
    (tensorTwo S ^ n) (a ⊗ₜ[𝕜] b) = (S ^ n) a ⊗ₜ[𝕜] (S ^ n) b := by
  rw [← tensorTwo_pow, tensorTwo_tmul]

/-- Action of $(S^{\otimes 2})^n$ (`PaperLib.AlgEquiv.tensorTwo`, $n \in \mathbb{Z}$) on a pure
tensor $a \otimes b$ equals $S^n(a) \otimes S^n(b)$. -/
@[simp, grind =]
theorem tensorTwo_zpow_tmul (S : V ≃ₐ[𝕜] V) (n : ℤ) (a b : V) :
    (tensorTwo S ^ n) (a ⊗ₜ[𝕜] b) = (S ^ n) a ⊗ₜ[𝕜] (S ^ n) b := by
  rw [← tensorTwo_zpow, tensorTwo_tmul]

/-- Diagonal extension $S \otimes (S \otimes S)$ of a $\Bbbk$-algebra equivalence
$S \colon V \simeq_{\Bbbk} W$ to the $3$-fold tensor power. -/
@[expose]
def tensorThree (S : V ≃ₐ[𝕜] W) : V ⊗[𝕜] (V ⊗[𝕜] V) ≃ₐ[𝕜] W ⊗[𝕜] (W ⊗[𝕜] W) :=
  Algebra.TensorProduct.congr S (tensorTwo S)

/-- Equational unfolding of `PaperLib.AlgEquiv.tensorThree` in terms of
`Algebra.TensorProduct.congr` and `PaperLib.AlgEquiv.tensorTwo`. -/
theorem tensorThree_def (S : V ≃ₐ[𝕜] W) :
    tensorThree S = Algebra.TensorProduct.congr S (tensorTwo S) := rfl

/-- Pointwise evaluation of `PaperLib.AlgEquiv.tensorThree` agrees with
`PaperLib.AlgHom.tensorThree` of the underlying $\Bbbk$-algebra homomorphism of $S$. -/
theorem tensorThree_apply (S : V ≃ₐ[𝕜] W) (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    tensorThree S x = AlgHom.tensorThree S.toAlgHom x := rfl

/-- Evaluating `PaperLib.AlgEquiv.tensorThree` of $S \colon V \simeq_{\Bbbk} W$ on $a \otimes A$
with $A \in V \otimes_{\Bbbk} V$ yields $S(a) \otimes S^{\otimes 2}(A)$. -/
@[simp, grind =]
theorem tensorThree_tmul_tensorTwo (S : V ≃ₐ[𝕜] W) (a : V) (A : V ⊗[𝕜] V) :
    tensorThree S (a ⊗ₜ[𝕜] A) = S a ⊗ₜ[𝕜] tensorTwo S A := rfl

/-- Evaluating `PaperLib.AlgEquiv.tensorThree` of $S \colon V \simeq_{\Bbbk} W$ on
$a \otimes (b \otimes c)$ yields $S(a) \otimes (S(b) \otimes S(c))$. -/
@[grind =]
theorem tensorThree_tmul (S : V ≃ₐ[𝕜] W) (a b c : V) :
    tensorThree S (a ⊗ₜ[𝕜] (b ⊗ₜ[𝕜] c)) = S a ⊗ₜ[𝕜] (S b ⊗ₜ[𝕜] S c) := rfl

/-- Under `PaperLib.AlgEquiv.tensorThree` and `AlgEquiv.symm`, the inverse $(S^{\otimes 3})^{-1}$
coincides with $(S^{-1})^{\otimes 3}$. -/
@[simp, grind =]
theorem tensorThree_symm (S : V ≃ₐ[𝕜] W) : (tensorThree S).symm = tensorThree S.symm := rfl

/-- Pointwise evaluation of `AlgEquiv.symm` of $S^{\otimes 3}$ (`PaperLib.AlgEquiv.tensorThree`)
equals $(S^{-1})^{\otimes 3}$ on $W \otimes_{\Bbbk} (W \otimes_{\Bbbk} W)$. -/
@[grind =]
theorem tensorThree_symm_apply (S : V ≃ₐ[𝕜] W) (y : W ⊗[𝕜] (W ⊗[𝕜] W)) :
    (tensorThree S).symm y = tensorThree S.symm y := rfl

/-- Evaluating the inverse of $S^{\otimes 3}$ (`PaperLib.AlgEquiv.tensorThree`) on
$a \otimes (b \otimes c)$ yields $S^{-1}(a) \otimes (S^{-1}(b) \otimes S^{-1}(c))$. -/
@[grind =]
theorem tensorThree_symm_tmul (S : V ≃ₐ[𝕜] W) (a b c : W) :
    (tensorThree S).symm (a ⊗ₜ[𝕜] (b ⊗ₜ[𝕜] c)) = S.symm a ⊗ₜ[𝕜] (S.symm b ⊗ₜ[𝕜] S.symm c) := rfl

/-- Left cancellation of $(S^{-1})^{\otimes 3}$ (`PaperLib.AlgEquiv.tensorThree` on
`AlgEquiv.symm`) against $S^{\otimes 3}$ on $V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$. -/
@[simp, grind =]
theorem symm_tensorThree_tensorThree_apply (S : V ≃ₐ[𝕜] W) (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    tensorThree S.symm (tensorThree S x) = x :=
  (tensorThree S).symm_apply_apply x

/-- Right cancellation of $S^{\otimes 3}$ (`PaperLib.AlgEquiv.tensorThree`) against
$(S^{-1})^{\otimes 3}$ on $W \otimes_{\Bbbk} (W \otimes_{\Bbbk} W)$. -/
@[simp, grind =]
theorem tensorThree_symm_tensorThree_apply (S : V ≃ₐ[𝕜] W) (y : W ⊗[𝕜] (W ⊗[𝕜] W)) :
    tensorThree S (tensorThree S.symm y) = y :=
  (tensorThree S).apply_symm_apply y

/-- Coercing $S^{\otimes 3}$ (`PaperLib.AlgEquiv.tensorThree`) to an `AlgHom` via
`AlgEquiv.toAlgHom` yields `PaperLib.AlgHom.tensorThree` on the underlying homomorphism of $S$. -/
@[simp, grind =]
theorem toAlgHom_tensorThree (S : V ≃ₐ[𝕜] W) :
    (tensorThree S).toAlgHom = AlgHom.tensorThree S.toAlgHom := rfl

/-- Evaluating `PaperLib.AlgHom.tensorThree` of `AlgEquiv.toAlgHom` of $S$ at
$x \in V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ simplifies to `PaperLib.AlgEquiv.tensorThree` of
$S$ at $x$. -/
@[simp, grind =]
theorem tensorThree_toAlgHom_apply (S : V ≃ₐ[𝕜] W) (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    AlgHom.tensorThree S.toAlgHom x = tensorThree S x := rfl

/-- Coercing `PaperLib.AlgEquiv.tensorThree` of $S \colon V \simeq_{\Bbbk} W$ to a $\Bbbk$-linear
equivalence yields the iterated module tensor equivalence of the underlying linear equivalence of
$S$. -/
@[simp, grind =]
theorem toLinearEquiv_tensorThree (S : V ≃ₐ[𝕜] W) :
    (tensorThree S).toLinearEquiv =
      TensorProduct.AlgebraTensorModule.congr S.toLinearEquiv
        (TensorProduct.AlgebraTensorModule.congr S.toLinearEquiv S.toLinearEquiv) := rfl

/-- Coercing `PaperLib.AlgEquiv.tensorThree` of $S \colon V \simeq_{\Bbbk} W$ to a $\Bbbk$-linear
map yields the iterated module tensor map of the underlying linear map of $S$. -/
@[simp, grind =]
theorem toLinearMap_tensorThree (S : V ≃ₐ[𝕜] W) :
    (tensorThree S).toLinearMap =
      TensorProduct.AlgebraTensorModule.map S.toLinearMap
        (TensorProduct.AlgebraTensorModule.map S.toLinearMap S.toLinearMap) := rfl

/-- Diagonal extension of `AlgEquiv.refl` to $V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ is
`AlgEquiv.refl`. -/
@[simp, grind =]
theorem tensorThree_refl : tensorThree (AlgEquiv.refl : V ≃ₐ[𝕜] V) = AlgEquiv.refl := by
  ext x
  exact DFunLike.congr_fun AlgHom.tensorThree_id x

/-- Pointwise evaluation of `PaperLib.AlgEquiv.tensorThree` applied to `AlgEquiv.refl` acts as the
identity on $V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$. -/
@[grind =]
theorem tensorThree_refl_apply (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    tensorThree (AlgEquiv.refl : V ≃ₐ[𝕜] V) x = x := by
  simp

/-- Diagonal extension to $V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ commutes with
`AlgEquiv.trans`. -/
@[simp, grind =]
theorem tensorThree_trans (S₁ : V ≃ₐ[𝕜] W) (S₂ : W ≃ₐ[𝕜] Y) :
    tensorThree (S₁.trans S₂) = (tensorThree S₁).trans (tensorThree S₂) := by
  ext x
  exact DFunLike.congr_fun (AlgHom.tensorThree_comp S₂.toAlgHom S₁.toAlgHom) x

/-- Pointwise evaluation of `PaperLib.AlgEquiv.tensorThree` on `AlgEquiv.trans` of $S_1$ and $S_2$
at $x \in V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ equals $S_2^{\otimes 3}(S_1^{\otimes 3}(x))$.
-/
@[grind =]
theorem tensorThree_trans_apply (S₁ : V ≃ₐ[𝕜] W) (S₂ : W ≃ₐ[𝕜] Y) (x : V ⊗[𝕜] (V ⊗[𝕜] V)) :
    tensorThree (S₁.trans S₂) x = tensorThree S₂ (tensorThree S₁ x) := by
  simp

variable (𝕜 V) in
/-- Bundled group homomorphism sending a $\Bbbk$-algebra automorphism $S$ to $S^{\otimes 3}$. -/
@[expose]
def tensorThreeHom :
    (V ≃ₐ[𝕜] V) →* (V ⊗[𝕜] (V ⊗[𝕜] V) ≃ₐ[𝕜] V ⊗[𝕜] (V ⊗[𝕜] V)) where
  toFun := tensorThree
  map_one' := tensorThree_refl
  map_mul' S₁ S₂ := tensorThree_trans S₂ S₁

/-- Equational unfolding of `PaperLib.AlgEquiv.tensorThreeHom`. -/
theorem tensorThreeHom_def :
    tensorThreeHom 𝕜 V =
      { toFun := tensorThree
        map_one' := tensorThree_refl
        map_mul' := fun S₁ S₂ ↦ tensorThree_trans S₂ S₁ } := rfl

/-- Evaluating `PaperLib.AlgEquiv.tensorThreeHom` at
$S \in \mathrm{Aut}_{\Bbbk\text{-}\mathrm{Alg}}(V)$ returns `PaperLib.AlgEquiv.tensorThree`
applied to $S$. -/
@[simp, grind =]
theorem tensorThreeHom_apply (S : V ≃ₐ[𝕜] V) : tensorThreeHom 𝕜 V S = tensorThree S := rfl

/-- Diagonal extension `PaperLib.AlgEquiv.tensorThree` sends the identity automorphism $1$ of $V$
to $1$. -/
@[simp, grind =]
theorem tensorThree_one : tensorThree (1 : V ≃ₐ[𝕜] V) = 1 :=
  map_one (tensorThreeHom 𝕜 V)

/-- Diagonal extension `PaperLib.AlgEquiv.tensorThree` preserves multiplication in the automorphism
group of $V$. -/
@[simp, grind =]
theorem tensorThree_mul (S₁ S₂ : V ≃ₐ[𝕜] V) :
    tensorThree (S₁ * S₂) = tensorThree S₁ * tensorThree S₂ :=
  map_mul (tensorThreeHom 𝕜 V) S₁ S₂

/-- Diagonal extension `PaperLib.AlgEquiv.tensorThree` commutes with group inversion in the
automorphism group of $V$. -/
@[simp, grind =]
theorem tensorThree_inv (S : V ≃ₐ[𝕜] V) : tensorThree S⁻¹ = (tensorThree S)⁻¹ :=
  map_inv (tensorThreeHom 𝕜 V) S

/-- Diagonal extension to $V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ commutes with natural powers. -/
@[simp, grind =]
theorem tensorThree_pow (S : V ≃ₐ[𝕜] V) (n : ℕ) : tensorThree (S ^ n) = tensorThree S ^ n :=
  map_pow (tensorThreeHom 𝕜 V) S n

/-- Diagonal extension to $V \otimes_{\Bbbk} (V \otimes_{\Bbbk} V)$ commutes with integer powers. -/
@[simp, grind =]
theorem tensorThree_zpow (S : V ≃ₐ[𝕜] V) (n : ℤ) : tensorThree (S ^ n) = tensorThree S ^ n :=
  map_zpow (tensorThreeHom 𝕜 V) S n

/-- Action of $(S^{\otimes 3})^n$ (`PaperLib.AlgEquiv.tensorThree`, $n \in \mathbb{N}$) on
$a \otimes A$ with $A \in V \otimes_{\Bbbk} V$ equals $S^n(a) \otimes (S^{\otimes 2})^n(A)$. -/
@[grind =]
theorem tensorThree_pow_tmul_tensorTwo (S : V ≃ₐ[𝕜] V) (n : ℕ) (a : V) (A : V ⊗[𝕜] V) :
    (tensorThree S ^ n) (a ⊗ₜ[𝕜] A) = (S ^ n) a ⊗ₜ[𝕜] (tensorTwo S ^ n) A := by
  rw [← tensorThree_pow, tensorThree_tmul_tensorTwo, tensorTwo_pow]

/-- Action of $(S^{\otimes 3})^n$ (`PaperLib.AlgEquiv.tensorThree`, $n \in \mathbb{Z}$) on
$a \otimes A$ with $A \in V \otimes_{\Bbbk} V$ equals $S^n(a) \otimes (S^{\otimes 2})^n(A)$. -/
@[simp, grind =]
theorem tensorThree_zpow_tmul_tensorTwo (S : V ≃ₐ[𝕜] V) (n : ℤ) (a : V) (A : V ⊗[𝕜] V) :
    (tensorThree S ^ n) (a ⊗ₜ[𝕜] A) = (S ^ n) a ⊗ₜ[𝕜] (tensorTwo S ^ n) A := by
  rw [← tensorThree_zpow, tensorThree_tmul_tensorTwo, tensorTwo_zpow]

/-- Action of $(S^{\otimes 3})^n$ (`PaperLib.AlgEquiv.tensorThree`, $n \in \mathbb{N}$) on
$a \otimes (b \otimes c)$ equals $S^n(a) \otimes (S^n(b) \otimes S^n(c))$. -/
@[grind =]
theorem tensorThree_pow_tmul (S : V ≃ₐ[𝕜] V) (n : ℕ) (a b c : V) :
    (tensorThree S ^ n) (a ⊗ₜ[𝕜] (b ⊗ₜ[𝕜] c)) =
      (S ^ n) a ⊗ₜ[𝕜] ((S ^ n) b ⊗ₜ[𝕜] (S ^ n) c) := by
  rw [← tensorThree_pow, tensorThree_tmul]

/-- Action of $(S^{\otimes 3})^n$ (`PaperLib.AlgEquiv.tensorThree`, $n \in \mathbb{Z}$) on
$a \otimes (b \otimes c)$ equals $S^n(a) \otimes (S^n(b) \otimes S^n(c))$. -/
@[grind =]
theorem tensorThree_zpow_tmul (S : V ≃ₐ[𝕜] V) (n : ℤ) (a b c : V) :
    (tensorThree S ^ n) (a ⊗ₜ[𝕜] (b ⊗ₜ[𝕜] c)) =
      (S ^ n) a ⊗ₜ[𝕜] ((S ^ n) b ⊗ₜ[𝕜] (S ^ n) c) := by
  rw [← tensorThree_zpow, tensorThree_tmul]

/-- Evaluating an integer power $S^{m + n}$ of a $\Bbbk$-algebra automorphism $S$ at $x \in V$
equals $S^m(S^n(x))$. -/
@[grind =]
theorem zpow_add_apply (S : V ≃ₐ[𝕜] V) (m n : ℤ) (x : V) :
    (S ^ (m + n)) x = (S ^ m) ((S ^ n) x) := by
  rw [zpow_add]
  rfl

/-- Applying $S^{-n}$ to $S^n(x)$ recovers $x$ for every $\Bbbk$-algebra automorphism $S$ and
$n \in \mathbb{Z}$. -/
@[grind =]
theorem zpow_neg_apply_zpow_self (S : V ≃ₐ[𝕜] V) (n : ℤ) (x : V) :
    (S ^ (-n)) ((S ^ n) x) = x := by
  rw [← zpow_add_apply, neg_add_cancel, zpow_zero, AlgEquiv.one_apply]

/-- Applying $S^n$ to $S^{-n}(x)$ recovers $x$ for every $\Bbbk$-algebra automorphism $S$ and
$n \in \mathbb{Z}$. -/
@[grind =]
theorem zpow_apply_zpow_neg_self (S : V ≃ₐ[𝕜] V) (n : ℤ) (x : V) :
    (S ^ n) ((S ^ (-n)) x) = x := by
  rw [← zpow_add_apply, add_neg_cancel, zpow_zero, AlgEquiv.one_apply]

/-- Diagonal $2$-fold tensor extension of $S \colon V \simeq_{\Bbbk} W$ intertwines the factor-swap
symmetry `Algebra.TensorProduct.comm` under `AlgEquiv.trans`. -/
theorem tensorTwo_trans_comm (S : V ≃ₐ[𝕜] W) :
    (tensorTwo S).trans (Algebra.TensorProduct.comm 𝕜 W W) =
      (Algebra.TensorProduct.comm 𝕜 V V).trans (tensorTwo S) :=
  AlgEquiv.ext (AlgHom.comm_tensorTwo_apply S.toAlgHom)

/-- For every $\Bbbk$-algebra automorphism $S$ of $V$, its diagonal $2$-fold tensor extension
$S^{\otimes 2}$ commutes with `Algebra.TensorProduct.comm` in the automorphism group of
$V \otimes_{\Bbbk} V$. -/
theorem commute_comm_tensorTwo (S : V ≃ₐ[𝕜] V) :
    Commute (Algebra.TensorProduct.comm 𝕜 V V) (tensorTwo S) :=
  show (tensorTwo S).trans (Algebra.TensorProduct.comm 𝕜 V V) =
    (Algebra.TensorProduct.comm 𝕜 V V).trans (tensorTwo S) from tensorTwo_trans_comm S

/-- Diagonal $3$-fold tensor extension of $S \colon V \simeq_{\Bbbk} W$ intertwines the
left-commutativity equivalence `Algebra.TensorProduct.leftComm` under `AlgEquiv.trans`. -/
theorem tensorThree_trans_leftComm (S : V ≃ₐ[𝕜] W) :
    (tensorThree S).trans (Algebra.TensorProduct.leftComm 𝕜 W W W) =
      (Algebra.TensorProduct.leftComm 𝕜 V V V).trans (tensorThree S) :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (AlgHom.leftComm_comp_tensorThree S.toAlgHom) x

end PaperLib.AlgEquiv

end ExtendingEquivalences

section CommutativeMultiplication

open TensorProduct

variable {𝕜 : Type*} [CommSemiring 𝕜]
variable {A : Type*} [CommSemiring A] [Algebra 𝕜 A]
variable {B : Type*} [CommSemiring B] [Algebra 𝕜 B]

namespace PaperLib.AlgHom

/-- Pointwise compatibility of `PaperLib.AlgHom.tensorTwo` of a homomorphism $f \colon A \to B$
between commutative $\Bbbk$-algebras with the multiplication map `Algebra.TensorProduct.lmul'`. -/
@[simp, grind =]
theorem lmul'_tensorTwo_apply (f : A →ₐ[𝕜] B) (x : A ⊗[𝕜] A) :
    Algebra.TensorProduct.lmul' 𝕜 (tensorTwo f x) = f (Algebra.TensorProduct.lmul' 𝕜 x) :=
  Algebra.TensorProduct.lmul'_map_self f x

/-- Composing the multiplication homomorphism `Algebra.TensorProduct.lmul'` with
`PaperLib.AlgHom.tensorTwo` of $f \colon A \to B$ between commutative $\Bbbk$-algebras equals $f$
composed with `lmul'`. -/
theorem lmul'_comp_tensorTwo (f : A →ₐ[𝕜] B) :
    (Algebra.TensorProduct.lmul' 𝕜).comp (tensorTwo f) =
      f.comp (Algebra.TensorProduct.lmul' 𝕜) :=
  AlgHom.ext (lmul'_tensorTwo_apply f)

end PaperLib.AlgHom

namespace PaperLib.AlgEquiv

/-- Pointwise compatibility of `PaperLib.AlgEquiv.tensorTwo` of an equivalence
$S \colon A \simeq_{\Bbbk} B$ between commutative $\Bbbk$-algebras with
`Algebra.TensorProduct.lmul'`. -/
@[simp, grind =]
theorem lmul'_tensorTwo_apply (S : A ≃ₐ[𝕜] B) (x : A ⊗[𝕜] A) :
    Algebra.TensorProduct.lmul' 𝕜 (tensorTwo S x) = S (Algebra.TensorProduct.lmul' 𝕜 x) :=
  AlgHom.lmul'_tensorTwo_apply S.toAlgHom x

/-- Applying `Algebra.TensorProduct.lmul'` after $(S^{\otimes 2})^n$ ($n \in \mathbb{N}$) for an
automorphism $S$ of a commutative $\Bbbk$-algebra $A$ equals applying $S^n$ after `lmul'`. -/
@[grind =]
theorem lmul'_tensorTwo_pow_apply (S : A ≃ₐ[𝕜] A) (n : ℕ) (x : A ⊗[𝕜] A) :
    Algebra.TensorProduct.lmul' 𝕜 ((tensorTwo S ^ n) x) =
      (S ^ n) (Algebra.TensorProduct.lmul' 𝕜 x) := by
  rw [← tensorTwo_pow, lmul'_tensorTwo_apply]

/-- Applying `Algebra.TensorProduct.lmul'` after $(S^{\otimes 2})^n$ ($n \in \mathbb{Z}$) for an
automorphism $S$ of a commutative $\Bbbk$-algebra $A$ equals applying $S^n$ after `lmul'`. -/
@[grind =]
theorem lmul'_tensorTwo_zpow_apply (S : A ≃ₐ[𝕜] A) (n : ℤ) (x : A ⊗[𝕜] A) :
    Algebra.TensorProduct.lmul' 𝕜 ((tensorTwo S ^ n) x) =
      (S ^ n) (Algebra.TensorProduct.lmul' 𝕜 x) := by
  rw [← tensorTwo_zpow, lmul'_tensorTwo_apply]

end PaperLib.AlgEquiv

end CommutativeMultiplication

section IncludeLeftSubRight

open TensorProduct

namespace PaperLib.AlgHom

variable {𝕜 : Type*} [CommSemiring 𝕜]
variable {R₁ : Type*} [Ring R₁] [Algebra 𝕜 R₁]
variable {R₂ : Type*} [Ring R₂] [Algebra 𝕜 R₂]

/-- Pointwise compatibility of `PaperLib.AlgHom.tensorTwo` of $f \colon R_1 \to R_2$ between
$\Bbbk$-algebra rings with the difference map `Algebra.TensorProduct.includeLeftSubRight`. -/
@[grind =]
theorem tensorTwo_includeLeftSubRight_apply (f : R₁ →ₐ[𝕜] R₂) (r : R₁) :
    tensorTwo f (Algebra.TensorProduct.includeLeftSubRight 𝕜 R₁ r) =
      Algebra.TensorProduct.includeLeftSubRight 𝕜 R₂ (f r) := by
  simp

/-- Linear-map composition compatibility of `PaperLib.AlgHom.tensorTwo` of $f \colon R_1 \to R_2$
between $\Bbbk$-algebra rings with `Algebra.TensorProduct.includeLeftSubRight`. -/
theorem tensorTwo_comp_includeLeftSubRight (f : R₁ →ₐ[𝕜] R₂) :
    (tensorTwo f).toLinearMap ∘ₗ Algebra.TensorProduct.includeLeftSubRight 𝕜 R₁ =
      Algebra.TensorProduct.includeLeftSubRight 𝕜 R₂ ∘ₗ f.toLinearMap :=
  LinearMap.ext (tensorTwo_includeLeftSubRight_apply f)

end PaperLib.AlgHom

end IncludeLeftSubRight

section NontrivialWitness

open TensorProduct

namespace PaperLib.AlgEquiv

/-- Concrete nontriviality witness on `Polynomial ℤ`: the shift $\mathbb{Z}$-algebra
automorphism `Polynomial.algEquivAevalXAddC (1 : ℤ)` ($X \mapsto X + 1$) has nontrivial
diagonal $2$-fold and $3$-fold tensor-power extensions. -/
theorem tensorTwo_and_tensorThree_algEquivAevalXAddC_one_ne_one :
    tensorTwo (Polynomial.algEquivAevalXAddC (1 : ℤ)) ≠ 1 ∧
      tensorThree (Polynomial.algEquivAevalXAddC (1 : ℤ)) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · intro h₂
    have h := DFunLike.congr_fun h₂ (Polynomial.X ⊗ₜ[ℤ] 1)
    have h' := congrArg (fun z ↦ (Algebra.TensorProduct.lmul' ℤ z).eval 0) h
    simp at h'
  · intro h₃
    have h := DFunLike.congr_fun h₃ (Polynomial.X ⊗ₜ[ℤ] (1 ⊗ₜ[ℤ] 1))
    have h' := congrArg
      (fun z ↦ (Algebra.TensorProduct.lmul' ℤ
        (LinearMap.lTensor (Polynomial ℤ) (Algebra.TensorProduct.lmul' ℤ).toLinearMap z)).eval 0)
      h
    simp at h'

/-- Non-vacuity witness on `Polynomial ℤ`: there exists a $\mathbb{Z}$-algebra automorphism whose
diagonal $2$-fold and $3$-fold tensor-power extensions are both nontrivial. -/
theorem exists_nontrivial_tensorTwo_and_tensorThree_ne_one :
    ∃ S : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ, tensorTwo S ≠ 1 ∧ tensorThree S ≠ 1 :=
  ⟨Polynomial.algEquivAevalXAddC 1, tensorTwo_and_tensorThree_algEquivAevalXAddC_one_ne_one⟩

end PaperLib.AlgEquiv

end NontrivialWitness

section Examples

open PaperLib TensorProduct

-- Sanity check verifying `open PaperLib` access on pure tensors under the shift automorphism
-- `X ↦ X + 1` on `Polynomial ℤ`.
example :
    AlgEquiv.tensorTwo (Polynomial.algEquivAevalXAddC (1 : ℤ))
      (Polynomial.X ⊗ₜ[ℤ] Polynomial.X) =
      (Polynomial.X + 1) ⊗ₜ[ℤ] (Polynomial.X + 1) := by
  simp

end Examples

end
