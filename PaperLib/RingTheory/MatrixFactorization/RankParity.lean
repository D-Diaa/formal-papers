module

public import TauCeti.CommutativeAlgebra.MatrixFactorization.Dual.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Biproduct
public import PaperLib.RingTheory.GradedAlgebra.BackelinChain

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Dual
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Homology.Curved.Duplex
import TauCeti.Algebra.Homology.Curved.Dual
import TauCeti.Algebra.Homology.Curved.Tensor
import TauCeti.Algebra.Homology.Curved.Biproduct
import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

/-!
# Matrix Factorization Rank Parity and Backelin Chain Bridge

This module develops graded-rank invariants (`freeRankPair`, `totalRank`, and `eulerRankDiff`,
defined via `Module.finrank` for arbitrary matrix factorizations) over commutative rings, together
with monomial matrix factorizations arising from Backelin chains in multivariate polynomial rings.

Over any commutative ring, dualization of finitely generated free modules preserves freeness; under
the strong rank condition it also preserves rank, so the graded rank pair `(rank X₀, rank X₁)`,
total rank, and Euler rank difference of a free matrix factorization are invariant under duality
and transform according to the $\mathbb{Z}/2\mathbb{Z}$-graded tensor product formulas under the
Knörrer tensor product. Over an integral domain, every free matrix factorization of a nonzero
potential has balanced even and odd ranks (`rank X₀ = rank X₁`), proven via base change to the
fraction field.

For any positive-length Backelin chain `b` relative to a monomial order and ideal of a
multivariate polynomial ring over a field, splitting off the head variable produces an explicit
rank-1 matrix factorization of the chain monomial. Taking Knörrer tensor products yields rank-2
matrix factorizations of sums of chain monomials, instantiated concretely on the quadratic
complete-intersection ideal `(X₀², X₁²) ⊆ ℚ[X₀, X₁]`.

## Main declarations

* `PaperLib.RingTheory.MatrixFactorization.moduleFree_dual_of_free_finite`,
  `PaperLib.RingTheory.MatrixFactorization.finrank_dual_eq_of_free_finite`.
* `PaperLib.RingTheory.MatrixFactorization.freeRankPair`,
  `PaperLib.RingTheory.MatrixFactorization.totalRank`,
  `PaperLib.RingTheory.MatrixFactorization.eulerRankDiff`.
* `PaperLib.RingTheory.MatrixFactorization.matFact_dual_preserves_freeRankPair`,
  `PaperLib.RingTheory.MatrixFactorization.matFact_tensorObj_gradedRank_formula`,
  `PaperLib.RingTheory.MatrixFactorization.matFact_finrank_X₀_eq_X₁_of_ne_zero`.
* `PaperLib.RingTheory.MatrixFactorization.chainMonomial_factorization_eq`,
  `PaperLib.RingTheory.MatrixFactorization.backelinChainMonomialFactorization`,
  `PaperLib.RingTheory.MatrixFactorization.backelinChainOfNonStdPair`,
  `PaperLib.RingTheory.MatrixFactorization.backelinChainTensorPair`.
* `PaperLib.RingTheory.MatrixFactorization.quadraticSum_rankTwo_freeRankPair`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti
open scoped MonomialOrder

namespace PaperLib.RingTheory.MatrixFactorization

universe u v

/-! ### Section 1: Invariant-Basis-Number Free-Module Dual and Graded Rank Invariants -/

section FreeDualAndRankInvariants

/-- The dual of a finitely generated free module over a commutative ring is free, via the dual
basis attached to a finite basis of `M`. -/
theorem moduleFree_dual_of_free_finite {S : Type u} [CommRing S]
    {M : Type v} [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M] :
    Module.Free S (Module.Dual S M) :=
  Module.Free.of_basis (Module.Free.chooseBasis S M).dualBasis

/-- Under the strong rank condition, a finitely generated free module and its linear dual have
the same rank. -/
theorem finrank_dual_eq_of_free_finite {S : Type u} [CommRing S] [StrongRankCondition S]
    {M : Type v} [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M] :
    Module.finrank S (Module.Dual S M) = Module.finrank S M := by
  let b := Module.Free.chooseBasis S M
  rw [Module.finrank_eq_card_basis b.dualBasis, Module.finrank_eq_card_basis b]

/-- Under the strong rank condition, the double dual of a finitely generated free module has the
same rank as the original module. -/
theorem finrank_doubleDual_eq_of_free_finite {S : Type u} [CommRing S] [StrongRankCondition S]
    {M : Type v} [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M] :
    Module.finrank S (Module.Dual S (Module.Dual S M)) = Module.finrank S M := by
  have : Module.Free S (Module.Dual S M) := moduleFree_dual_of_free_finite
  have : Module.Finite S (Module.Dual S M) :=
    Module.Finite.of_basis (Module.Free.chooseBasis S M).dualBasis
  rw [finrank_dual_eq_of_free_finite, finrank_dual_eq_of_free_finite]

private noncomputable def linearEquivOfFGModuleCatIso {S : Type u} [CommRing S]
    {M N : FGModuleCat.{v} S} (e : M ≅ N) : M ≃ₗ[S] N :=
  LinearEquiv.ofLinearMap e.hom.hom.hom e.inv.hom.hom
    (by
      ext x
      exact congrArg (fun g : N ⟶ N ↦ g.hom.hom x) e.inv_hom_id)
    (by
      ext x
      exact congrArg (fun g : M ⟶ M ↦ g.hom.hom x) e.hom_inv_id)

/-- Isomorphic finitely generated modules in `FGModuleCat S` have equal `finrank`. -/
theorem finrank_eq_of_fgModuleCatIso {S : Type u} [CommRing S]
    {M N : FGModuleCat.{v} S} (e : M ≅ N) :
    Module.finrank S M = Module.finrank S N :=
  (linearEquivOfFGModuleCatIso e).finrank_eq

/-- The graded rank pair `(Module.finrank S X.obj.X₀, Module.finrank S X.obj.X₁)` of a matrix
factorization `X`. Defined for arbitrary (not necessarily free) matrix factorizations; when `X`
has free components over a ring with the strong rank condition, this gives its pair of free
ranks. -/
noncomputable def freeRankPair {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) : ℕ × ℕ :=
  (Module.finrank S X.obj.X₀, Module.finrank S X.obj.X₁)

/-- Definitional expansion of `freeRankPair`. -/
theorem freeRankPair_def {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    freeRankPair X = (Module.finrank S X.obj.X₀, Module.finrank S X.obj.X₁) := by
  rfl

/-- The first component of `freeRankPair X` is the rank of `X.obj.X₀`. -/
@[simp]
theorem freeRankPair_fst {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    (freeRankPair X).1 = Module.finrank S X.obj.X₀ := by
  rfl

/-- The second component of `freeRankPair X` is the rank of `X.obj.X₁`. -/
@[simp]
theorem freeRankPair_snd {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    (freeRankPair X).2 = Module.finrank S X.obj.X₁ := by
  rfl

/-- The total rank `rank X₀ + rank X₁` of a matrix factorization `X`. -/
noncomputable def totalRank {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) : ℕ :=
  Module.finrank S X.obj.X₀ + Module.finrank S X.obj.X₁

/-- Definitional expansion of `totalRank`. -/
theorem totalRank_def {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    totalRank X = Module.finrank S X.obj.X₀ + Module.finrank S X.obj.X₁ := by
  rfl

/-- `totalRank X` is the sum of the two components of `freeRankPair X`. -/
theorem totalRank_eq_fst_add_snd {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    totalRank X = (freeRankPair X).1 + (freeRankPair X).2 := by
  rfl

/-- The Euler rank difference `(rank X₀ : ℤ) - (rank X₁ : ℤ)` of a matrix factorization `X`. -/
noncomputable def eulerRankDiff {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) : ℤ :=
  (Module.finrank S X.obj.X₀ : ℤ) - (Module.finrank S X.obj.X₁ : ℤ)

/-- Definitional expansion of `eulerRankDiff`. -/
theorem eulerRankDiff_def {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    eulerRankDiff X = (Module.finrank S X.obj.X₀ : ℤ) - (Module.finrank S X.obj.X₁ : ℤ) := by
  rfl

/-- `eulerRankDiff X` is the signed difference of the two components of `freeRankPair X`. -/
theorem eulerRankDiff_eq_fst_sub_snd {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    eulerRankDiff X = ((freeRankPair X).1 : ℤ) - ((freeRankPair X).2 : ℤ) := by
  rfl

/-- The Euler rank difference vanishes if and only if the even and odd components have equal
rank. -/
theorem eulerRankDiff_eq_zero_iff {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    eulerRankDiff X = 0 ↔ Module.finrank S X.obj.X₀ = Module.finrank S X.obj.X₁ := by
  rw [eulerRankDiff_def, sub_eq_zero, Int.ofNat_inj]

/-- Isomorphic matrix factorizations have equal `freeRankPair`. -/
theorem freeRankPair_eq_of_iso {S : Type u} [CommRing S] {w : S}
    {X Y : MatrixFactorization S w} (e : X ≅ Y) :
    freeRankPair X = freeRankPair Y := by
  let e₀ : X.obj.X₀ ≅ Y.obj.X₀ :=
    { hom := e.hom.hom.f₀
      inv := e.inv.hom.f₀
      hom_inv_id := congrArg (fun g : X ⟶ X ↦ g.hom.f₀) e.hom_inv_id
      inv_hom_id := congrArg (fun g : Y ⟶ Y ↦ g.hom.f₀) e.inv_hom_id }
  let e₁ : X.obj.X₁ ≅ Y.obj.X₁ :=
    { hom := e.hom.hom.f₁
      inv := e.inv.hom.f₁
      hom_inv_id := congrArg (fun g : X ⟶ X ↦ g.hom.f₁) e.hom_inv_id
      inv_hom_id := congrArg (fun g : Y ⟶ Y ↦ g.hom.f₁) e.inv_hom_id }
  exact Prod.ext (finrank_eq_of_fgModuleCatIso e₀) (finrank_eq_of_fgModuleCatIso e₁)

/-- Isomorphic matrix factorizations have equal `totalRank`. -/
theorem totalRank_eq_of_iso {S : Type u} [CommRing S] {w : S}
    {X Y : MatrixFactorization S w} (e : X ≅ Y) :
    totalRank X = totalRank Y := by
  have h := freeRankPair_eq_of_iso e
  rw [totalRank_eq_fst_add_snd, totalRank_eq_fst_add_snd, h]

/-- Isomorphic matrix factorizations have equal `eulerRankDiff`. -/
theorem eulerRankDiff_eq_of_iso {S : Type u} [CommRing S] {w : S}
    {X Y : MatrixFactorization S w} (e : X ≅ Y) :
    eulerRankDiff X = eulerRankDiff Y := by
  have h := freeRankPair_eq_of_iso e
  rw [eulerRankDiff_eq_fst_sub_snd, eulerRankDiff_eq_fst_sub_snd, h]

end FreeDualAndRankInvariants

/-! ### Section 2: Duality, Knörrer Tensor, Biproduct, Shift, and IBN Rank Balance -/

section DualityTensorAndBalance

private theorem moduleFree_fgBiprod {S : Type u} [CommRing S]
    (M N : FGModuleCat.{v} S) [Module.Free S M] [Module.Free S N] :
    Module.Free S ((M ⊞ N : FGModuleCat.{v} S) : Type v) :=
  Module.Free.of_equiv (linearEquivOfFGModuleCatIso (FGModuleCat.biprodIsoProd M N).symm)

private theorem moduleFree_fgTensor {S : Type u} [CommRing S]
    (M N : FGModuleCat.{u} S) [Module.Free S M] [Module.Free S N] :
    Module.Free S ((M ⊗ N : FGModuleCat.{u} S) : Type u) :=
  inferInstanceAs (Module.Free S (TensorProduct S M N))

/-- The even component of the dual of a free matrix factorization is free. -/
theorem moduleFree_dual_X₀ {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) [Module.Free S X.obj.X₀] :
    Module.Free S (MatrixFactorization.dual X).obj.X₀ := by
  rw [MatrixFactorization.dual_obj_X₀]
  exact moduleFree_dual_of_free_finite (S := S) (M := X.obj.X₀)

/-- The odd component of the dual of a free matrix factorization is free. -/
theorem moduleFree_dual_X₁ {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) [Module.Free S X.obj.X₁] :
    Module.Free S (MatrixFactorization.dual X).obj.X₁ := by
  rw [MatrixFactorization.dual_obj_X₁]
  exact moduleFree_dual_of_free_finite (S := S) (M := X.obj.X₁)

/-- The even component of the Knörrer tensor product of free matrix factorizations is free. -/
theorem moduleFree_tensorObj_X₀ {S : Type u} [CommRing S] {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    Module.Free S (MatrixFactorization.tensorObj X Y).obj.X₀ := by
  rw [MatrixFactorization.tensorObj_obj, CurvedDuplex.tensorObj_X₀]
  have : Module.Free S ((X.obj.X₀ ⊗ Y.obj.X₀ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₀ Y.obj.X₀
  have : Module.Free S ((X.obj.X₁ ⊗ Y.obj.X₁ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₁ Y.obj.X₁
  exact moduleFree_fgBiprod (X.obj.X₀ ⊗ Y.obj.X₀) (X.obj.X₁ ⊗ Y.obj.X₁)

/-- The odd component of the Knörrer tensor product of free matrix factorizations is free. -/
theorem moduleFree_tensorObj_X₁ {S : Type u} [CommRing S] {v w : S}
    (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    Module.Free S (MatrixFactorization.tensorObj X Y).obj.X₁ := by
  rw [MatrixFactorization.tensorObj_obj, CurvedDuplex.tensorObj_X₁]
  have : Module.Free S ((X.obj.X₁ ⊗ Y.obj.X₀ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₁ Y.obj.X₀
  have : Module.Free S ((X.obj.X₀ ⊗ Y.obj.X₁ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₀ Y.obj.X₁
  exact moduleFree_fgBiprod (X.obj.X₁ ⊗ Y.obj.X₀) (X.obj.X₀ ⊗ Y.obj.X₁)

/-- The even component of the biproduct of free matrix factorizations is free. -/
theorem moduleFree_biprod_X₀ {S : Type u} [CommRing S] {w : S}
    (X Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S Y.obj.X₀] :
    Module.Free S (MatrixFactorization.biprod X Y).obj.X₀ := by
  rw [MatrixFactorization.biprod_X₀]
  exact moduleFree_fgBiprod X.obj.X₀ Y.obj.X₀

/-- The odd component of the biproduct of free matrix factorizations is free. -/
theorem moduleFree_biprod_X₁ {S : Type u} [CommRing S] {w : S}
    (X Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₁] [Module.Free S Y.obj.X₁] :
    Module.Free S (MatrixFactorization.biprod X Y).obj.X₁ := by
  rw [MatrixFactorization.biprod_X₁]
  exact moduleFree_fgBiprod X.obj.X₁ Y.obj.X₁

/-- Under the strong rank condition, dualization preserves the even rank of a free matrix
factorization. -/
theorem matFact_dual_finrank_X₀ {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (X : MatrixFactorization S w) [Module.Free S X.obj.X₀] :
    Module.finrank S (MatrixFactorization.dual X).obj.X₀ = Module.finrank S X.obj.X₀ := by
  rw [MatrixFactorization.dual_obj_X₀]
  exact finrank_dual_eq_of_free_finite (S := S) (M := X.obj.X₀)

/-- Under the strong rank condition, dualization preserves the odd rank of a free matrix
factorization. -/
theorem matFact_dual_finrank_X₁ {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (X : MatrixFactorization S w) [Module.Free S X.obj.X₁] :
    Module.finrank S (MatrixFactorization.dual X).obj.X₁ = Module.finrank S X.obj.X₁ := by
  rw [MatrixFactorization.dual_obj_X₁]
  exact finrank_dual_eq_of_free_finite (S := S) (M := X.obj.X₁)

/-- Under the strong rank condition, dualization preserves the graded rank pair of any free
matrix factorization. -/
theorem matFact_dual_preserves_freeRankPair {S : Type u} [CommRing S] [StrongRankCondition S]
    {w : S} (X : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    freeRankPair (MatrixFactorization.dual X) = freeRankPair X :=
  Prod.ext (matFact_dual_finrank_X₀ X) (matFact_dual_finrank_X₁ X)

/-- Double dualization preserves the graded rank pair of any matrix factorization via the
canonical double-dual isomorphism. -/
theorem matFact_doubleDual_preserves_freeRankPair {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    freeRankPair (MatrixFactorization.doubleDual X) = freeRankPair X :=
  freeRankPair_eq_of_iso (MatrixFactorization.doubleDualIso X)

/-- Under the strong rank condition, dualization preserves the total rank of a free matrix
factorization. -/
theorem totalRank_dual {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (X : MatrixFactorization S w) [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    totalRank (MatrixFactorization.dual X) = totalRank X := by
  rw [totalRank_eq_fst_add_snd, matFact_dual_preserves_freeRankPair, totalRank_eq_fst_add_snd]

/-- Under the strong rank condition, dualization preserves the Euler rank difference of a free
matrix factorization. -/
theorem eulerRankDiff_dual {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (X : MatrixFactorization S w) [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    eulerRankDiff (MatrixFactorization.dual X) = eulerRankDiff X := by
  rw [eulerRankDiff_eq_fst_sub_snd, matFact_dual_preserves_freeRankPair,
    eulerRankDiff_eq_fst_sub_snd]

/-- Double dualization preserves the total rank of any matrix factorization. -/
theorem totalRank_doubleDual {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    totalRank (MatrixFactorization.doubleDual X) = totalRank X :=
  totalRank_eq_of_iso (MatrixFactorization.doubleDualIso X)

/-- Double dualization preserves the Euler rank difference of any matrix factorization. -/
theorem eulerRankDiff_doubleDual {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    eulerRankDiff (MatrixFactorization.doubleDual X) = eulerRankDiff X :=
  eulerRankDiff_eq_of_iso (MatrixFactorization.doubleDualIso X)

/-- Even-rank formula for the Knörrer tensor product of two free matrix factorizations. -/
theorem matFact_tensorObj_finrank_X₀ {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    Module.finrank S (MatrixFactorization.tensorObj X Y).obj.X₀ =
      Module.finrank S X.obj.X₀ * Module.finrank S Y.obj.X₀ +
        Module.finrank S X.obj.X₁ * Module.finrank S Y.obj.X₁ := by
  rw [MatrixFactorization.tensorObj_obj, CurvedDuplex.tensorObj_X₀]
  have : Module.Free S ((X.obj.X₀ ⊗ Y.obj.X₀ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₀ Y.obj.X₀
  have : Module.Free S ((X.obj.X₁ ⊗ Y.obj.X₁ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₁ Y.obj.X₁
  rw [FGModuleCat.finrank_biprod S (X.obj.X₀ ⊗ Y.obj.X₀) (X.obj.X₁ ⊗ Y.obj.X₁)]
  change Module.finrank S (TensorProduct S X.obj.X₀ Y.obj.X₀) +
    Module.finrank S (TensorProduct S X.obj.X₁ Y.obj.X₁) = _
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct]

/-- Odd-rank formula for the Knörrer tensor product of two free matrix factorizations. -/
theorem matFact_tensorObj_finrank_X₁ {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    Module.finrank S (MatrixFactorization.tensorObj X Y).obj.X₁ =
      Module.finrank S X.obj.X₁ * Module.finrank S Y.obj.X₀ +
        Module.finrank S X.obj.X₀ * Module.finrank S Y.obj.X₁ := by
  rw [MatrixFactorization.tensorObj_obj, CurvedDuplex.tensorObj_X₁]
  have : Module.Free S ((X.obj.X₁ ⊗ Y.obj.X₀ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₁ Y.obj.X₀
  have : Module.Free S ((X.obj.X₀ ⊗ Y.obj.X₁ : FGModuleCat.{u} S) : Type u) :=
    moduleFree_fgTensor X.obj.X₀ Y.obj.X₁
  rw [FGModuleCat.finrank_biprod S (X.obj.X₁ ⊗ Y.obj.X₀) (X.obj.X₀ ⊗ Y.obj.X₁)]
  change Module.finrank S (TensorProduct S X.obj.X₁ Y.obj.X₀) +
    Module.finrank S (TensorProduct S X.obj.X₀ Y.obj.X₁) = _
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct]

/-- Graded-rank formula for the Knörrer tensor product of two free matrix factorizations. -/
theorem matFact_tensorObj_gradedRank_formula {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    freeRankPair (MatrixFactorization.tensorObj X Y) =
      (Module.finrank S X.obj.X₀ * Module.finrank S Y.obj.X₀ +
          Module.finrank S X.obj.X₁ * Module.finrank S Y.obj.X₁,
        Module.finrank S X.obj.X₁ * Module.finrank S Y.obj.X₀ +
          Module.finrank S X.obj.X₀ * Module.finrank S Y.obj.X₁) :=
  Prod.ext (matFact_tensorObj_finrank_X₀ X Y) (matFact_tensorObj_finrank_X₁ X Y)

/-- Total rank is multiplicative under the Knörrer tensor product of free matrix
factorizations. -/
theorem totalRank_tensorObj {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    totalRank (MatrixFactorization.tensorObj X Y) = totalRank X * totalRank Y := by
  rw [totalRank_def, totalRank_def, totalRank_def,
    matFact_tensorObj_finrank_X₀ X Y, matFact_tensorObj_finrank_X₁ X Y]
  ring

/-- The Euler rank difference is multiplicative under the Knörrer tensor product of free matrix
factorizations. -/
theorem eulerRankDiff_tensorObj {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    eulerRankDiff (MatrixFactorization.tensorObj X Y) = eulerRankDiff X * eulerRankDiff Y := by
  rw [eulerRankDiff_def, eulerRankDiff_def, eulerRankDiff_def,
    matFact_tensorObj_finrank_X₀ X Y, matFact_tensorObj_finrank_X₁ X Y]
  push_cast
  ring

/-- The graded rank pair of the dual of a Knörrer tensor product agrees with that of the tensor
product itself. -/
theorem freeRankPair_dual_tensorObj {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    freeRankPair (MatrixFactorization.dual (MatrixFactorization.tensorObj X Y)) =
      freeRankPair (MatrixFactorization.tensorObj X Y) := by
  have : Module.Free S (MatrixFactorization.tensorObj X Y).obj.X₀ :=
    moduleFree_tensorObj_X₀ X Y
  have : Module.Free S (MatrixFactorization.tensorObj X Y).obj.X₁ :=
    moduleFree_tensorObj_X₁ X Y
  exact matFact_dual_preserves_freeRankPair (MatrixFactorization.tensorObj X Y)

/-- Total rank of the dual of a Knörrer tensor product of free matrix factorizations. -/
theorem totalRank_dual_tensorObj {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    totalRank (MatrixFactorization.dual (MatrixFactorization.tensorObj X Y)) =
      totalRank X * totalRank Y := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_dual_tensorObj, ← totalRank_eq_fst_add_snd,
    totalRank_tensorObj]

/-- Euler rank difference of the dual of a Knörrer tensor product of free matrix
factorizations. -/
theorem eulerRankDiff_dual_tensorObj {S : Type u} [CommRing S] [StrongRankCondition S]
    {v w : S} (X : MatrixFactorization S v) (Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    eulerRankDiff (MatrixFactorization.dual (MatrixFactorization.tensorObj X Y)) =
      eulerRankDiff X * eulerRankDiff Y := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_dual_tensorObj, ← eulerRankDiff_eq_fst_sub_snd,
    eulerRankDiff_tensorObj]

/-- Graded rank pair of a biproduct of free matrix factorizations. -/
theorem freeRankPair_biprod {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (X Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    freeRankPair (MatrixFactorization.biprod X Y) =
      (Module.finrank S X.obj.X₀ + Module.finrank S Y.obj.X₀,
        Module.finrank S X.obj.X₁ + Module.finrank S Y.obj.X₁) := by
  apply Prod.ext
  · simp only [freeRankPair_fst, MatrixFactorization.biprod_X₀]
    exact FGModuleCat.finrank_biprod S X.obj.X₀ Y.obj.X₀
  · simp only [freeRankPair_snd, MatrixFactorization.biprod_X₁]
    exact FGModuleCat.finrank_biprod S X.obj.X₁ Y.obj.X₁

/-- Total rank is additive under biproducts of free matrix factorizations. -/
theorem totalRank_biprod {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (X Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    totalRank (MatrixFactorization.biprod X Y) = totalRank X + totalRank Y := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_biprod, totalRank_def, totalRank_def]
  ring

/-- The Euler rank difference is additive under biproducts of free matrix factorizations. -/
theorem eulerRankDiff_biprod {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (X Y : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁]
    [Module.Free S Y.obj.X₀] [Module.Free S Y.obj.X₁] :
    eulerRankDiff (MatrixFactorization.biprod X Y) = eulerRankDiff X + eulerRankDiff Y := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_biprod, eulerRankDiff_def, eulerRankDiff_def]
  push_cast
  ring

/-- Parity shift swaps the two entries of `freeRankPair`. -/
@[simp]
theorem freeRankPair_parityShift {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    freeRankPair ((MatrixFactorization.parityShift (S := S) (w := w)).obj X) =
      (Module.finrank S X.obj.X₁, Module.finrank S X.obj.X₀) := by
  simp [freeRankPair_def]

/-- Parity shift preserves the total rank of a matrix factorization. -/
@[simp]
theorem totalRank_parityShift {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    totalRank ((MatrixFactorization.parityShift (S := S) (w := w)).obj X) = totalRank X := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_parityShift, totalRank_def, add_comm]

/-- Parity shift negates the Euler rank difference of a matrix factorization. -/
@[simp]
theorem eulerRankDiff_parityShift {S : Type u} [CommRing S] {w : S}
    (X : MatrixFactorization S w) :
    eulerRankDiff ((MatrixFactorization.parityShift (S := S) (w := w)).obj X) =
      -eulerRankDiff X := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_parityShift, eulerRankDiff_def]
  ring

/-- Every rank-1 matrix factorization over a ring satisfying the strong rank condition has
graded rank pair `(1, 1)`. -/
@[simp]
theorem freeRankPair_rankOne {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (a b : S) (h : a * b = w) :
    freeRankPair (MatrixFactorization.rankOne a b h) = (1, 1) := by
  rw [freeRankPair_def, MatrixFactorization.rankOne_X₀, MatrixFactorization.rankOne_X₁]
  exact Prod.ext (Module.finrank_self S) (Module.finrank_self S)

/-- Every rank-1 matrix factorization over a ring satisfying the strong rank condition has total
rank `2`. -/
@[simp]
theorem totalRank_rankOne {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (a b : S) (h : a * b = w) :
    totalRank (MatrixFactorization.rankOne a b h) = 2 := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_rankOne]
  rfl

/-- Every rank-1 matrix factorization over a ring satisfying the strong rank condition has zero
Euler rank difference. -/
@[simp]
theorem eulerRankDiff_rankOne {S : Type u} [CommRing S] [StrongRankCondition S] {w : S}
    (a b : S) (h : a * b = w) :
    eulerRankDiff (MatrixFactorization.rankOne a b h) = 0 := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_rankOne]
  simp

/-- The zero matrix factorization over a nontrivial ring has graded rank pair `(0, 0)`. -/
@[simp]
theorem freeRankPair_zero {S : Type u} [CommRing S] [Nontrivial S] {w : S} :
    freeRankPair (MatrixFactorization.zero (S := S) (w := w)) = (0, 0) := by
  rw [freeRankPair_def, MatrixFactorization.zero_X₀, MatrixFactorization.zero_X₁]
  exact Prod.ext Module.finrank_zero_of_subsingleton Module.finrank_zero_of_subsingleton

/-- The zero matrix factorization over a nontrivial ring has total rank `0`. -/
@[simp]
theorem totalRank_zero {S : Type u} [CommRing S] [Nontrivial S] {w : S} :
    totalRank (MatrixFactorization.zero (S := S) (w := w)) = 0 := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_zero]
  rfl

/-- The zero matrix factorization over a nontrivial ring has Euler rank difference `0`. -/
@[simp]
theorem eulerRankDiff_zero {S : Type u} [CommRing S] [Nontrivial S] {w : S} :
    eulerRankDiff (MatrixFactorization.zero (S := S) (w := w)) = 0 := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_zero]
  simp

/-- The disk matrix factorization on a projective finitely generated module `P` has equal even
and odd ranks `(rank P, rank P)`. -/
@[simp]
theorem freeRankPair_disk {S : Type u} [CommRing S] {w : S}
    (P : FGModuleCat.{u} S) [Module.Projective S P] :
    freeRankPair (MatrixFactorization.disk (w := w) P) =
      (Module.finrank S P, Module.finrank S P) := by
  rw [freeRankPair_def, MatrixFactorization.disk_obj]
  rfl

/-- The total rank of `disk P` is `2 * rank P`. -/
@[simp]
theorem totalRank_disk {S : Type u} [CommRing S] {w : S}
    (P : FGModuleCat.{u} S) [Module.Projective S P] :
    totalRank (MatrixFactorization.disk (w := w) P) = 2 * Module.finrank S P := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_disk, two_mul]

/-- Every disk matrix factorization has Euler rank difference `0`. -/
@[simp]
theorem eulerRankDiff_disk {S : Type u} [CommRing S] {w : S}
    (P : FGModuleCat.{u} S) [Module.Projective S P] :
    eulerRankDiff (MatrixFactorization.disk (w := w) P) = 0 := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_disk]
  simp

/-- When the potential `w` is a non-zero-divisor, the odd differential `d₁` of any matrix
factorization is injective. -/
theorem matFact_d₁_injective {S : Type u} [CommRing S] {w : S}
    (hw : w ∈ nonZeroDivisors S) (X : MatrixFactorization S w) :
    Function.Injective X.obj.d₁.hom.hom := by
  have hshift := MatrixFactorization.d₀_injective hw
    ((MatrixFactorization.parityShift (S := S) (w := w)).obj X)
  intro y₁ y₂ hy
  apply hshift
  simp only [MatrixFactorization.parityShift_obj_d₀]
  change -(X.obj.d₁.hom.hom y₁) = -(X.obj.d₁.hom.hom y₂)
  rw [hy]

private theorem finrank_le_of_injective_free_domain {S : Type u} [CommRing S] [IsDomain S]
    {M N : Type u} [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Free S N] [Module.Finite S N]
    (f : M →ₗ[S] N) (hf : Function.Injective f) :
    Module.finrank S M ≤ Module.finrank S N := by
  let K := FractionRing S
  have hflat : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
  have hmap : (f.baseChange K).restrictScalars S = f.lTensor K := by
    ext k m
    simp
  have hlinj : Function.Injective (f.baseChange K) := by
    have h1 : Function.Injective (f.lTensor K) :=
      Module.Flat.lTensor_preserves_injective_linearMap (R := S) (M := K) f hf
    rwa [← hmap] at h1
  let bM := Module.Free.chooseBasis S M
  let bN := Module.Free.chooseBasis S N
  let bMK := bM.baseChange K
  let bNK := bN.baseChange K
  have : Module.Finite K (TensorProduct S K N) := Module.Finite.of_basis bNK
  have hle : Module.finrank K (TensorProduct S K M) ≤ Module.finrank K (TensorProduct S K N) :=
    LinearMap.finrank_le_finrank_of_injective hlinj
  rw [Module.finrank_eq_card_basis bMK, Module.finrank_eq_card_basis bNK] at hle
  rwa [Module.finrank_eq_card_basis bM, Module.finrank_eq_card_basis bN]

/-- **IBN regular-potential rank balance theorem**: over an integral domain `S`, every free
matrix factorization of a nonzero potential `w ≠ 0` has equal even and odd ranks. -/
theorem matFact_finrank_X₀_eq_X₁_of_ne_zero {S : Type u} [CommRing S] [IsDomain S]
    {w : S} (hw : w ≠ 0) (X : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    Module.finrank S X.obj.X₀ = Module.finrank S X.obj.X₁ := by
  have hw' : w ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero hw
  have hle₀ : Module.finrank S X.obj.X₀ ≤ Module.finrank S X.obj.X₁ :=
    finrank_le_of_injective_free_domain X.obj.d₀.hom.hom
      (MatrixFactorization.d₀_injective hw' X)
  have hle₁ : Module.finrank S X.obj.X₁ ≤ Module.finrank S X.obj.X₀ :=
    finrank_le_of_injective_free_domain X.obj.d₁.hom.hom
      (matFact_d₁_injective hw' X)
  exact le_antisymm hle₀ hle₁

/-- Over an integral domain, every free matrix factorization of a nonzero potential has vanishing
Euler rank difference. -/
theorem eulerRankDiff_eq_zero_of_ne_zero {S : Type u} [CommRing S] [IsDomain S]
    {w : S} (hw : w ≠ 0) (X : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    eulerRankDiff X = 0 :=
  (eulerRankDiff_eq_zero_iff X).mpr (matFact_finrank_X₀_eq_X₁_of_ne_zero hw X)

/-- Over an integral domain, the graded rank pair of a free matrix factorization of a nonzero
potential is diagonal. -/
theorem freeRankPair_eq_diag_of_ne_zero {S : Type u} [CommRing S] [IsDomain S]
    {w : S} (hw : w ≠ 0) (X : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    freeRankPair X = (Module.finrank S X.obj.X₀, Module.finrank S X.obj.X₀) := by
  rw [freeRankPair_def, matFact_finrank_X₀_eq_X₁_of_ne_zero hw X]

/-- Over an integral domain, the total rank of a free matrix factorization of a nonzero potential
is even. -/
theorem totalRank_eq_two_mul_of_ne_zero {S : Type u} [CommRing S] [IsDomain S]
    {w : S} (hw : w ≠ 0) (X : MatrixFactorization S w)
    [Module.Free S X.obj.X₀] [Module.Free S X.obj.X₁] :
    totalRank X = 2 * Module.finrank S X.obj.X₀ := by
  rw [totalRank_def, matFact_finrank_X₀_eq_X₁_of_ne_zero hw X, two_mul]

end DualityTensorAndBalance

/-! ### Section 3: Explicit Rank-1 Monomial Matrix Factorizations along Backelin Chains -/

section BackelinChainFactorizations

variable {k : Type u} [Field k] {σ : Type v} [Fintype σ]
variable {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}

section WithEquiv

variable {eσ : σ ≃ Fin (Fintype.card σ)}

/-- Splitting off the leading variable `chainHead b` of a positive-length Backelin chain
factorizes its chain monomial as a product of a degree-1 variable and the tail monomial. -/
theorem chainMonomial_factorization_eq {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    MvPolynomial.X (MvPolynomial.Backelin.chainHead b) *
        MvPolynomial.monomial
          (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k) =
      MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b) (1 : k) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    ← MvPolynomial.Backelin.chainMonomial_eq_single_add_tail]

/-- Canonical rank-1 matrix factorization attached to a positive-length Backelin chain `b`,
splitting the chain monomial into `X (chainHead b)` and the tail monomial. -/
@[expose]
noncomputable def backelinChainMonomialFactorization {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    MatrixFactorization (MvPolynomial σ k)
      (MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b) (1 : k)) :=
  MatrixFactorization.rankOne
    (MvPolynomial.X (MvPolynomial.Backelin.chainHead b))
    (MvPolynomial.monomial
      (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k))
    (chainMonomial_factorization_eq b)

/-- Definitional expansion of `backelinChainMonomialFactorization`. -/
theorem backelinChainMonomialFactorization_def {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    backelinChainMonomialFactorization b =
      MatrixFactorization.rankOne
        (MvPolynomial.X (MvPolynomial.Backelin.chainHead b))
        (MvPolynomial.monomial
          (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k))
        (chainMonomial_factorization_eq b) := by
  rfl

/-- The even component of `backelinChainMonomialFactorization b` is the free rank-1
polynomial module `MvPolynomial σ k`. -/
@[simp]
theorem backelinChainMonomialFactorization_X₀ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    (backelinChainMonomialFactorization b).obj.X₀ =
      FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k) :=
  MatrixFactorization.rankOne_X₀ _ _ _

/-- The odd component of `backelinChainMonomialFactorization b` is the free rank-1
polynomial module `MvPolynomial σ k`. -/
@[simp]
theorem backelinChainMonomialFactorization_X₁ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    (backelinChainMonomialFactorization b).obj.X₁ =
      FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k) :=
  MatrixFactorization.rankOne_X₁ _ _ _

/-- The even differential of `backelinChainMonomialFactorization b` is scalar
multiplication by `X (chainHead b)`. -/
@[simp]
theorem backelinChainMonomialFactorization_d₀ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    (backelinChainMonomialFactorization b).obj.d₀ =
      (MvPolynomial.X (MvPolynomial.Backelin.chainHead b) : MvPolynomial σ k) •
        𝟙 (FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) :=
  MatrixFactorization.rankOne_d₀ _ _ _

/-- The odd differential of `backelinChainMonomialFactorization b` is scalar
multiplication by the tail chain monomial. -/
@[simp]
theorem backelinChainMonomialFactorization_d₁ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    (backelinChainMonomialFactorization b).obj.d₁ =
      MvPolynomial.monomial
        (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k) •
        𝟙 (FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) :=
  MatrixFactorization.rankOne_d₁ _ _ _

/-- The even component of `backelinChainMonomialFactorization b` is a free module. -/
theorem moduleFree_backelinChain_pair_X₀ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    Module.Free (MvPolynomial σ k) (backelinChainMonomialFactorization b).obj.X₀ := by
  rw [backelinChainMonomialFactorization_X₀]
  exact inferInstanceAs (Module.Free (MvPolynomial σ k) (MvPolynomial σ k))

/-- The odd component of `backelinChainMonomialFactorization b` is a free module. -/
theorem moduleFree_backelinChain_pair_X₁ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    Module.Free (MvPolynomial σ k) (backelinChainMonomialFactorization b).obj.X₁ := by
  rw [backelinChainMonomialFactorization_X₁]
  exact inferInstanceAs (Module.Free (MvPolynomial σ k) (MvPolynomial σ k))

/-- Every Backelin-chain monomial factorization has graded rank pair `(1, 1)`. -/
@[simp]
theorem freeRankPair_backelinChainMonomialFactorization {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    freeRankPair (backelinChainMonomialFactorization b) = (1, 1) :=
  freeRankPair_rankOne _ _ _

/-- Every Backelin-chain monomial factorization has total rank `2`. -/
@[simp]
theorem totalRank_backelinChainMonomialFactorization {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    totalRank (backelinChainMonomialFactorization b) = 2 :=
  totalRank_rankOne _ _ _

/-- Every Backelin-chain monomial factorization has Euler rank difference `0`. -/
@[simp]
theorem eulerRankDiff_backelinChainMonomialFactorization {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    eulerRankDiff (backelinChainMonomialFactorization b) = 0 :=
  eulerRankDiff_rankOne _ _ _

/-- The dual of a Backelin-chain monomial factorization has graded rank pair `(1, 1)`. -/
@[simp]
theorem freeRankPair_dual_backelinChainMonomialFactorization {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    freeRankPair (MatrixFactorization.dual (backelinChainMonomialFactorization b)) =
      (1, 1) := by
  have : Module.Free (MvPolynomial σ k) (backelinChainMonomialFactorization b).obj.X₀ :=
    moduleFree_backelinChain_pair_X₀ b
  have : Module.Free (MvPolynomial σ k) (backelinChainMonomialFactorization b).obj.X₁ :=
    moduleFree_backelinChain_pair_X₁ b
  rw [matFact_dual_preserves_freeRankPair, freeRankPair_backelinChainMonomialFactorization]

/-- Parity shift swaps the head variable and tail monomial in a Backelin-chain monomial
factorization. -/
noncomputable def backelinChainParityShiftIso {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    (MatrixFactorization.parityShift).obj (backelinChainMonomialFactorization b) ≅
      MatrixFactorization.rankOne
        (MvPolynomial.monomial
          (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k))
        (MvPolynomial.X (MvPolynomial.Backelin.chainHead b))
        (by rw [mul_comm, chainMonomial_factorization_eq]) :=
  MatrixFactorization.parityShiftRankOneIso
    (MvPolynomial.X (MvPolynomial.Backelin.chainHead b))
    (MvPolynomial.monomial
      (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k))
    (chainMonomial_factorization_eq b)

/-- Definitional expansion of `backelinChainParityShiftIso`. -/
theorem backelinChainParityShiftIso_def {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    backelinChainParityShiftIso b =
      MatrixFactorization.parityShiftRankOneIso
        (MvPolynomial.X (MvPolynomial.Backelin.chainHead b))
        (MvPolynomial.monomial
          (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k))
        (chainMonomial_factorization_eq b) := by
  rfl

/-- The even component of `backelinChainParityShiftIso` is the identity. -/
@[simp]
theorem backelinChainParityShiftIso_hom_f₀ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    (backelinChainParityShiftIso b).hom.hom.f₀ =
      𝟙 (FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) :=
  MatrixFactorization.parityShiftRankOneIso_hom_f₀ _ _ _

/-- The odd component of `backelinChainParityShiftIso` is `-1`. -/
@[simp]
theorem backelinChainParityShiftIso_hom_f₁ {i : ℕ}
    (b : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1)) :
    (backelinChainParityShiftIso b).hom.hom.f₁ =
      -𝟙 (FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) :=
  MatrixFactorization.parityShiftRankOneIso_hom_f₁ _ _ _

/-- The monomial of a length-1 Backelin chain is the single variable `X (eσ.symm (b.1 0))`. -/
theorem chainMonomial_lengthOne (b : MvPolynomial.Backelin.BackelinChain m I eσ 1) :
    MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b) (1 : k) =
      MvPolynomial.X (eσ.symm (b.1 0)) := by
  have h := chainMonomial_factorization_eq b
  have htail :
      MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b) = 0 :=
    MvPolynomial.Backelin.chainMonomial_zero _
  rw [htail, MvPolynomial.monomial_zero', map_one, mul_one,
    MvPolynomial.Backelin.chainHead_def] at h
  exact h.symm

/-- For a length-1 Backelin chain, the odd differential of
`backelinChainMonomialFactorization b` is the identity map. -/
theorem backelinChain_lengthOne_d₁ (b : MvPolynomial.Backelin.BackelinChain m I eσ 1) :
    (backelinChainMonomialFactorization b).obj.d₁ =
      𝟙 (FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) := by
  have h1 :
      MvPolynomial.monomial
        (MvPolynomial.Backelin.chainMonomial (MvPolynomial.Backelin.chainTail b)) (1 : k) = 1 := by
    rw [MvPolynomial.Backelin.chainMonomial_zero, MvPolynomial.monomial_zero', map_one]
  rw [backelinChainMonomialFactorization_d₁, h1, one_smul]

/-- For a length-2 Backelin chain `b`, the chain monomial is the quadratic product
`X (eσ.symm (b.1 0)) * X (eσ.symm (b.1 1))`. -/
theorem chainMonomial_lengthTwo (b : MvPolynomial.Backelin.BackelinChain m I eσ 2) :
    MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b) (1 : k) =
      MvPolynomial.X (eσ.symm (b.1 0)) * MvPolynomial.X (eσ.symm (b.1 1)) := by
  have h := chainMonomial_factorization_eq b
  rw [MvPolynomial.Backelin.chainHead_def,
    chainMonomial_lengthOne (MvPolynomial.Backelin.chainTail b)] at h
  simpa [MvPolynomial.Backelin.chainTail_succ] using h.symm

/-- For a length-2 Backelin chain `b`, the even differential of
`backelinChainMonomialFactorization b` is multiplication by `X (eσ.symm (b.1 0))`. -/
theorem backelinChain_lengthTwo_d₀ (b : MvPolynomial.Backelin.BackelinChain m I eσ 2) :
    (backelinChainMonomialFactorization b).obj.d₀ =
      (MvPolynomial.X (eσ.symm (b.1 0)) : MvPolynomial σ k) •
        𝟙 (FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) := by
  rw [backelinChainMonomialFactorization_d₀, MvPolynomial.Backelin.chainHead_def]

/-- For a length-2 Backelin chain `b`, the odd differential of
`backelinChainMonomialFactorization b` is multiplication by `X (eσ.symm (b.1 1))`. -/
theorem backelinChain_lengthTwo_d₁ (b : MvPolynomial.Backelin.BackelinChain m I eσ 2) :
    (backelinChainMonomialFactorization b).obj.d₁ =
      (MvPolynomial.X (eσ.symm (b.1 1)) : MvPolynomial σ k) •
        𝟙 (FGModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) := by
  rw [backelinChainMonomialFactorization_d₁,
    chainMonomial_lengthOne (MvPolynomial.Backelin.chainTail b)]
  rfl

end WithEquiv

/-- Construct a length-2 Backelin chain from a pair `(x₀, x₁)` satisfying the Backelin
admissibility condition `x₀ < x₁ ∨ x₀ x₁ ∉ m.standardMonomials I`. -/
def backelinChainOfNonStdPair (eσ : σ ≃ Fin (Fintype.card σ)) (x₀ x₁ : Fin (Fintype.card σ))
    (h : x₀ < x₁ ∨
      Finsupp.single (eσ.symm x₀) 1 + Finsupp.single (eσ.symm x₁) 1 ∉ m.standardMonomials I) :
    MvPolynomial.Backelin.BackelinChain m I eσ 2 :=
  ⟨![x₀, x₁], ⟨trivial, h, fun _ ↦ trivial⟩⟩

/-- Definitional expansion of `backelinChainOfNonStdPair`. -/
theorem backelinChainOfNonStdPair_def (eσ : σ ≃ Fin (Fintype.card σ))
    (x₀ x₁ : Fin (Fintype.card σ))
    (h : x₀ < x₁ ∨
      Finsupp.single (eσ.symm x₀) 1 + Finsupp.single (eσ.symm x₁) 1 ∉ m.standardMonomials I) :
    backelinChainOfNonStdPair (m := m) (I := I) eσ x₀ x₁ h =
      ⟨![x₀, x₁], ⟨trivial, h, fun _ ↦ trivial⟩⟩ := by
  rfl

/-- The leading variable of `backelinChainOfNonStdPair eσ x₀ x₁ h` is `eσ.symm x₀`. -/
@[simp]
theorem backelinChainOfNonStdPair_head (eσ : σ ≃ Fin (Fintype.card σ))
    (x₀ x₁ : Fin (Fintype.card σ))
    (h : x₀ < x₁ ∨
      Finsupp.single (eσ.symm x₀) 1 + Finsupp.single (eσ.symm x₁) 1 ∉ m.standardMonomials I) :
    MvPolynomial.Backelin.chainHead (backelinChainOfNonStdPair (m := m) (I := I) eσ x₀ x₁ h) =
      eσ.symm x₀ := by
  rfl

/-- The chain monomial of `backelinChainOfNonStdPair eσ x₀ x₁ h` is the quadratic product
`X (eσ.symm x₀) * X (eσ.symm x₁)`. -/
@[simp]
theorem monomial_chainMonomial_backelinChainOfNonStdPair (eσ : σ ≃ Fin (Fintype.card σ))
    (x₀ x₁ : Fin (Fintype.card σ))
    (h : x₀ < x₁ ∨
      Finsupp.single (eσ.symm x₀) 1 + Finsupp.single (eσ.symm x₁) 1 ∉ m.standardMonomials I) :
    MvPolynomial.monomial
        (MvPolynomial.Backelin.chainMonomial
          (backelinChainOfNonStdPair (m := m) (I := I) eσ x₀ x₁ h)) (1 : k) =
      MvPolynomial.X (eσ.symm x₀) * MvPolynomial.X (eσ.symm x₁) :=
  chainMonomial_lengthTwo (backelinChainOfNonStdPair (m := m) (I := I) eσ x₀ x₁ h)

section TensorPairs

variable {eσ : σ ≃ Fin (Fintype.card σ)}

/-- The Knörrer tensor product of two Backelin-chain monomial factorizations, giving a rank-2
matrix factorization of the sum of the two chain monomials. -/
noncomputable def backelinChainTensorPair {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    MatrixFactorization (MvPolynomial σ k)
      (MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b₁) (1 : k) +
        MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b₂) (1 : k)) :=
  MatrixFactorization.tensorObj
    (backelinChainMonomialFactorization b₁)
    (backelinChainMonomialFactorization b₂)

/-- Definitional expansion of `backelinChainTensorPair`. -/
theorem backelinChainTensorPair_def {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    backelinChainTensorPair b₁ b₂ =
      MatrixFactorization.tensorObj
        (backelinChainMonomialFactorization b₁)
        (backelinChainMonomialFactorization b₂) := by
  rfl

/-- The even component of `backelinChainTensorPair b₁ b₂` is a free module. -/
theorem moduleFree_backelinChainTensorPair_X₀ {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    Module.Free (MvPolynomial σ k) (backelinChainTensorPair b₁ b₂).obj.X₀ := by
  have := moduleFree_backelinChain_pair_X₀ b₁
  have := moduleFree_backelinChain_pair_X₁ b₁
  have := moduleFree_backelinChain_pair_X₀ b₂
  have := moduleFree_backelinChain_pair_X₁ b₂
  exact moduleFree_tensorObj_X₀
    (backelinChainMonomialFactorization b₁)
    (backelinChainMonomialFactorization b₂)

/-- The odd component of `backelinChainTensorPair b₁ b₂` is a free module. -/
theorem moduleFree_backelinChainTensorPair_X₁ {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    Module.Free (MvPolynomial σ k) (backelinChainTensorPair b₁ b₂).obj.X₁ := by
  have := moduleFree_backelinChain_pair_X₀ b₁
  have := moduleFree_backelinChain_pair_X₁ b₁
  have := moduleFree_backelinChain_pair_X₀ b₂
  have := moduleFree_backelinChain_pair_X₁ b₂
  exact moduleFree_tensorObj_X₁
    (backelinChainMonomialFactorization b₁)
    (backelinChainMonomialFactorization b₂)

/-- The Knörrer tensor product of two Backelin-chain monomial factorizations has graded rank
pair `(2, 2)`. -/
@[simp]
theorem freeRankPair_backelinChainTensorPair {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    freeRankPair (backelinChainTensorPair b₁ b₂) = (2, 2) := by
  have := moduleFree_backelinChain_pair_X₀ b₁
  have := moduleFree_backelinChain_pair_X₁ b₁
  have := moduleFree_backelinChain_pair_X₀ b₂
  have := moduleFree_backelinChain_pair_X₁ b₂
  rw [backelinChainTensorPair_def, matFact_tensorObj_gradedRank_formula]
  have h₁ := freeRankPair_backelinChainMonomialFactorization b₁
  have h₂ := freeRankPair_backelinChainMonomialFactorization b₂
  simp only [freeRankPair_def, Prod.mk.injEq] at h₁ h₂
  rw [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The Knörrer tensor product of two Backelin-chain monomial factorizations has total rank
`4`. -/
@[simp]
theorem totalRank_backelinChainTensorPair {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    totalRank (backelinChainTensorPair b₁ b₂) = 4 := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_backelinChainTensorPair]
  rfl

/-- The Knörrer tensor product of two Backelin-chain monomial factorizations has Euler rank
difference `0`. -/
@[simp]
theorem eulerRankDiff_backelinChainTensorPair {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    eulerRankDiff (backelinChainTensorPair b₁ b₂) = 0 := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_backelinChainTensorPair]
  simp

/-- The dual of `backelinChainTensorPair b₁ b₂` has graded rank pair `(2, 2)`. -/
@[simp]
theorem freeRankPair_dual_backelinChainTensorPair {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    freeRankPair (MatrixFactorization.dual (backelinChainTensorPair b₁ b₂)) = (2, 2) := by
  have := moduleFree_backelinChainTensorPair_X₀ b₁ b₂
  have := moduleFree_backelinChainTensorPair_X₁ b₁ b₂
  rw [matFact_dual_preserves_freeRankPair, freeRankPair_backelinChainTensorPair]

/-- The dual of `backelinChainTensorPair b₁ b₂` has total rank `4`. -/
@[simp]
theorem totalRank_dual_backelinChainTensorPair {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    totalRank (MatrixFactorization.dual (backelinChainTensorPair b₁ b₂)) = 4 := by
  rw [totalRank_eq_fst_add_snd, freeRankPair_dual_backelinChainTensorPair]
  rfl

/-- The dual of `backelinChainTensorPair b₁ b₂` has Euler rank difference `0`. -/
@[simp]
theorem eulerRankDiff_dual_backelinChainTensorPair {i j : ℕ}
    (b₁ : MvPolynomial.Backelin.BackelinChain m I eσ (i + 1))
    (b₂ : MvPolynomial.Backelin.BackelinChain m I eσ (j + 1)) :
    eulerRankDiff (MatrixFactorization.dual (backelinChainTensorPair b₁ b₂)) = 0 := by
  rw [eulerRankDiff_eq_fst_sub_snd, freeRankPair_dual_backelinChainTensorPair]
  simp

end TensorPairs

end BackelinChainFactorizations

/-! ### Section 4: Concrete Quadratic-Sum Example -/

section QuadraticSumWitness

/-- Over any nontrivial commutative ring `S`, the Knörrer tensor product of the two rank-1
square factorizations `x * x = x²` and `y * y = y²`, together with its dual of potential
`-(x² + y²)`, both have graded rank pair `(2, 2)`. -/
theorem quadraticSum_rankTwo_freeRankPair {S : Type u} [CommRing S] [Nontrivial S] (x y : S) :
    let E := MatrixFactorization.rankOne x x (sq x).symm
    let F := MatrixFactorization.rankOne y y (sq y).symm
    freeRankPair (MatrixFactorization.tensorObj E F) = (2, 2) ∧
      freeRankPair (MatrixFactorization.dual (MatrixFactorization.tensorObj E F)) = (2, 2) := by
  intro E F
  have hE₀ : Module.Free S E.obj.X₀ := by
    rw [MatrixFactorization.rankOne_X₀]
    exact inferInstanceAs (Module.Free S S)
  have hE₁ : Module.Free S E.obj.X₁ := by
    rw [MatrixFactorization.rankOne_X₁]
    exact inferInstanceAs (Module.Free S S)
  have hF₀ : Module.Free S F.obj.X₀ := by
    rw [MatrixFactorization.rankOne_X₀]
    exact inferInstanceAs (Module.Free S S)
  have hF₁ : Module.Free S F.obj.X₁ := by
    rw [MatrixFactorization.rankOne_X₁]
    exact inferInstanceAs (Module.Free S S)
  have hT : freeRankPair (MatrixFactorization.tensorObj E F) = (2, 2) := by
    rw [matFact_tensorObj_gradedRank_formula]
    have hE := freeRankPair_rankOne x x (sq x).symm
    have hF := freeRankPair_rankOne y y (sq y).symm
    simp only [freeRankPair_def, Prod.mk.injEq] at hE hF
    rw [hE.1, hE.2, hF.1, hF.2]
  refine ⟨hT, ?_⟩
  rw [freeRankPair_dual_tensorObj, hT]

/-- Both the quadratic-sum tensor factorization and its dual have vanishing Euler rank
difference over any nontrivial commutative ring. -/
theorem quadraticSum_rankTwo_eulerRankDiff {S : Type u} [CommRing S] [Nontrivial S] (x y : S) :
    let E := MatrixFactorization.rankOne x x (sq x).symm
    let F := MatrixFactorization.rankOne y y (sq y).symm
    eulerRankDiff (MatrixFactorization.tensorObj E F) = 0 ∧
      eulerRankDiff (MatrixFactorization.dual (MatrixFactorization.tensorObj E F)) = 0 := by
  intro E F
  obtain ⟨h₁, h₂⟩ := quadraticSum_rankTwo_freeRankPair x y
  constructor
  · rw [eulerRankDiff_eq_fst_sub_snd, h₁]; simp
  · rw [eulerRankDiff_eq_fst_sub_snd, h₂]; simp

private theorem not_mem_standardMonomials_sq_gen (j : Fin 2) :
    Finsupp.single j 1 + Finsupp.single j 1 ∉
      MonomialOrder.lex.standardMonomials
        (Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} :
          Set (MvPolynomial (Fin 2) ℚ))) := by
  rw [MonomialOrder.mem_standardMonomials_iff]
  push Not
  refine ⟨MvPolynomial.X j ^ 2, ?_, ?_, ?_⟩
  · apply Ideal.subset_span
    fin_cases j <;> simp
  · exact pow_ne_zero 2 (MvPolynomial.X_ne_zero j)
  · have hsq : (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) ^ 2 =
        MvPolynomial.monomial (Finsupp.single j 2) (1 : ℚ) := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [hsq, MonomialOrder.degree_monomial]
    simp only [one_ne_zero, ↓reduceIte]
    rw [← Finsupp.single_add]

/- Concrete non-degenerate quadratic-sum tensor-dual example in `ℚ[X₀, X₁]`: for the
lexicographic order and the complete-intersection ideal `(X₀², X₁²)`, there exist length-2
Backelin chains `b₀, b₁` realizing `X₀²` and `X₁²` whose Knörrer tensor product and its dual
both have graded rank pair `(2, 2)` and Euler rank difference `0`. -/
example :
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    let eσ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Equiv.refl (Fin 2)
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}
    ∃ (b₀ b₁ : MvPolynomial.Backelin.BackelinChain m I eσ 2),
      MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b₀) (1 : ℚ) =
        MvPolynomial.X 0 ^ 2 ∧
      MvPolynomial.monomial (MvPolynomial.Backelin.chainMonomial b₁) (1 : ℚ) =
        MvPolynomial.X 1 ^ 2 ∧
      freeRankPair
        (MatrixFactorization.tensorObj
          (backelinChainMonomialFactorization b₀)
          (backelinChainMonomialFactorization b₁)) = (2, 2) ∧
      freeRankPair
        (MatrixFactorization.dual
          (MatrixFactorization.tensorObj
            (backelinChainMonomialFactorization b₀)
            (backelinChainMonomialFactorization b₁))) = (2, 2) ∧
      eulerRankDiff
        (MatrixFactorization.dual
          (MatrixFactorization.tensorObj
            (backelinChainMonomialFactorization b₀)
            (backelinChainMonomialFactorization b₁))) = 0 := by
  intro m eσ I
  let b₀ : MvPolynomial.Backelin.BackelinChain m I eσ 2 :=
    backelinChainOfNonStdPair (m := m) (I := I) eσ 0 0
      (Or.inr (not_mem_standardMonomials_sq_gen 0))
  let b₁ : MvPolynomial.Backelin.BackelinChain m I eσ 2 :=
    backelinChainOfNonStdPair (m := m) (I := I) eσ 1 1
      (Or.inr (not_mem_standardMonomials_sq_gen 1))
  refine ⟨b₀, b₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [monomial_chainMonomial_backelinChainOfNonStdPair, sq]; rfl
  · rw [monomial_chainMonomial_backelinChainOfNonStdPair, sq]; rfl
  · exact freeRankPair_backelinChainTensorPair b₀ b₁
  · exact freeRankPair_dual_backelinChainTensorPair b₀ b₁
  · exact eulerRankDiff_dual_backelinChainTensorPair b₀ b₁

end QuadraticSumWitness

end PaperLib.RingTheory.MatrixFactorization
