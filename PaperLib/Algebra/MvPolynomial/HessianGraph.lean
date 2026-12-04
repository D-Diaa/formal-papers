module

public import PaperLib.Algebra.MvPolynomial.PolynomialPotential
public import PaperLib.LinearAlgebra.QuadraticForm.QuadraticPotential
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pointwise Linearization and Hasse–Taylor Quadratic Potentials

Linearizing a polynomial covector field `F : σ → MvPolynomial σ R` at a basepoint `x : σ → R`
produces an `R`-bilinear form `PaperLib.MvPolynomial.jacobianBilin F x` on `σ → R` whose
cotangent graph lies in `(σ → R) × Module.Dual R (σ → R)`. Naive second-order Taylor potentials
require `2` to be invertible in `R`; replacing iterated partial derivatives by second-order
divided-power Hasse derivatives (`MvPolynomial.hasseDeriv`) eliminates all denominators and yields
a canonical quadratic form `PaperLib.MvPolynomial.hasseTaylorQuadPotential Φ x` in arbitrary
characteristic whose polar bilinear form is
`PaperLib.MvPolynomial.jacobianBilin (PaperLib.MvPolynomial.gradient Φ) x`.

This module develops evaluated Jacobian bilinear forms, the degree-`2` multi-index finset
`PaperLib.MvPolynomial.degreeTwoMultiIndices`, second-order Hasse–Taylor quadratic potentials, the
pointwise cotangent-graph characterization of Lagrangian polynomial fields over infinite integral
domains, universal quadratic potentiality of linearized gradients over arbitrary commutative rings,
the linearized arithmetic obstruction over `ℤ`, and sharpness counterexamples over finite fields
and in odd positive characteristic.

## Main declarations

- `PaperLib.MvPolynomial.jacobianBilin`: evaluated Jacobian bilinear form
  `(u, v) ↦ ∑ i, ∑ j, u i * v j * eval x (pderiv j (F i))` on `σ → R` at `x : σ → R`.
- `PaperLib.MvPolynomial.degreeTwoMultiIndices`: `Finset (σ →₀ ℕ)` of all multi-indices of
  total degree `2` on `[Fintype σ]`, characterized without `[DecidableEq σ]` by
  `mem_degreeTwoMultiIndices_iff`.
- `PaperLib.MvPolynomial.hasseTaylorQuadPotential`: second-order Hasse–Taylor quadratic form
  `u ↦ ∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i, u i ^ d i` on `σ → R`.
- `PaperLib.MvPolynomial.eq_zero_of_forall_eval_eq_zero`: identity principle for multivariate
  polynomials over infinite integral domains.
- `PaperLib.MvPolynomial.isSymm_jacobianBilin_iff`,
  `PaperLib.MvPolynomial.IsLagrangianField.isSymm_jacobianBilin`,
  `PaperLib.MvPolynomial.IsLagrangianField.isLagrangian_graph_jacobianBilin`,
  `PaperLib.MvPolynomial.isLagrangianField_iff_forall_isLagrangian_graph_jacobianBilin`:
  pointwise symmetry and cotangent-graph Lagrangian criteria for polynomial vector fields.
- `PaperLib.MvPolynomial.polarBilin_hasseTaylorQuadPotential`,
  `PaperLib.MvPolynomial.potentialGraph_hasseTaylorQuadPotential`,
  `PaperLib.MvPolynomial.IsPotentialFor.isQuadraticPotentialFor_hasseTaylorQuadPotential`,
  `PaperLib.MvPolynomial.IsPotentialLagrangianField.hasQuadraticPotential_jacobianBilin`,
  `PaperLib.MvPolynomial.IsPotentialLagrangianField.isPotentialLagrangian_graph_jacobianBilin`:
  exact polarization identity
  `(hasseTaylorQuadPotential Φ x).polarBilin = jacobianBilin (gradient Φ) x` and potential
  Lagrangianity of linearized gradients in arbitrary characteristic.
- `PaperLib.MvPolynomial.isLagrangianField_and_not_isPotentialLagrangian_fin_one_int`,
  `PaperLib.MvPolynomial.not_isLagrangianField_and_forall_isLagrangian_finiteField`,
  `PaperLib.MvPolynomial.not_isPotentialLagrangianField_and_isPotentialLagrangian_odd_char`:
  arithmetic (`ℤ`), finite-field (`𝔽_q`), and odd-characteristic (`p ≥ 3`) obstruction and
  sharpness examples.
-/

public section

noncomputable section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open PaperLib.LinearMap.BilinForm
open PaperLib.QuadraticMap

/-! ### Part A: Evaluated Jacobian Bilinear Form -/

section JacobianSemiring

variable {R σ : Type*} [CommSemiring R] [Fintype σ]

/-- Given a polynomial covector field `F : σ → MvPolynomial σ R` and a basepoint `x : σ → R`,
the evaluated Jacobian bilinear form at `x` is the `R`-bilinear form on `σ → R` sending `(u, v)`
to `∑ i : σ, ∑ j : σ, u i * v j * eval x (pderiv j (F i))`. -/
@[expose] def jacobianBilin (F : σ → MvPolynomial σ R) (x : σ → R) :
    LinearMap.BilinForm R (σ → R) :=
  ∑ i : σ, ∑ j : σ,
    eval x (pderiv j (F i)) •
      (LinearMap.mul R R).compl₁₂ (LinearMap.proj i) (LinearMap.proj j)

/-- Definitional expansion of `PaperLib.MvPolynomial.jacobianBilin` into rank-one coordinate
projections. -/
lemma jacobianBilin_def (F : σ → MvPolynomial σ R) (x : σ → R) :
    jacobianBilin F x =
      ∑ i : σ, ∑ j : σ,
        eval x (pderiv j (F i)) •
          (LinearMap.mul R R).compl₁₂ (LinearMap.proj i) (LinearMap.proj j) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MvPolynomial.jacobianBilin`. -/
@[simp, grind =]
lemma jacobianBilin_apply (F : σ → MvPolynomial σ R) (x u v : σ → R) :
    jacobianBilin F x u v = ∑ i : σ, ∑ j : σ, u i * v j * eval x (pderiv j (F i)) := by
  rw [jacobianBilin_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Evaluating `jacobianBilin F x` on standard basis vectors `Pi.single i 1` and `Pi.single j 1`
extracts the `(i, j)` partial derivative `eval x (pderiv j (F i))`. -/
@[simp high]
lemma jacobianBilin_single_single [DecidableEq σ] (F : σ → MvPolynomial σ R) (x : σ → R)
    (i j : σ) :
    jacobianBilin F x (Pi.single i 1) (Pi.single j 1) = eval x (pderiv j (F i)) := by
  rw [jacobianBilin_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The evaluated Jacobian bilinear form of the zero polynomial field is `0`. -/
@[simp]
lemma jacobianBilin_zero (x : σ → R) : jacobianBilin (0 : σ → MvPolynomial σ R) x = 0 := by
  ext u v
  simp

/-- Addition of polynomial vector fields commutes with `jacobianBilin`. -/
lemma jacobianBilin_add (F G : σ → MvPolynomial σ R) (x : σ → R) :
    jacobianBilin (F + G) x = jacobianBilin F x + jacobianBilin G x := by
  ext u v
  simp only [jacobianBilin_apply, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
    LinearMap.add_apply]

/-- Scalar multiplication of polynomial vector fields commutes with `jacobianBilin`. -/
lemma jacobianBilin_smul (c : R) (F : σ → MvPolynomial σ R) (x : σ → R) :
    jacobianBilin (c • F) x = c • jacobianBilin F x := by
  ext u v
  have hsmul : ∀ i j : σ, eval x (pderiv j ((c • F) i)) = c * eval x (pderiv j (F i)) :=
    fun i j ↦ by rw [Pi.smul_apply, (pderiv j).map_smul, smul_eq_C_mul, map_mul, eval_C]
  simp only [jacobianBilin_apply, hsmul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `jacobianBilin F x` is symmetric if and only if its evaluated partial derivatives satisfy
`eval x (pderiv j (F i)) = eval x (pderiv i (F j))` for all `i, j : σ`. -/
theorem isSymm_jacobianBilin_iff {F : σ → MvPolynomial σ R} {x : σ → R} :
    (jacobianBilin F x).IsSymm ↔
      ∀ i j : σ, eval x (pderiv j (F i)) = eval x (pderiv i (F j)) := by
  classical
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · rw [← jacobianBilin_single_single F x i j, h.eq (Pi.single i 1) (Pi.single j 1),
      jacobianBilin_single_single]
  · rw [jacobianBilin_apply, jacobianBilin_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h i j]
    ring

namespace IsLagrangianField

/-- At every basepoint `x : σ → R`, the evaluated Jacobian bilinear form of a Lagrangian
polynomial vector field is symmetric. -/
theorem isSymm_jacobianBilin {F : σ → MvPolynomial σ R}
    (hF : IsLagrangianField F) (x : σ → R) : (jacobianBilin F x).IsSymm :=
  isSymm_jacobianBilin_iff.mpr fun i j ↦ by rw [isLagrangianField_iff.mp hF i j]

end IsLagrangianField

end JacobianSemiring

section JacobianRing

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- Negation of a polynomial vector field commutes with `jacobianBilin`. -/
@[simp]
lemma jacobianBilin_neg (F : σ → MvPolynomial σ R) (x : σ → R) :
    jacobianBilin (-F) x = -jacobianBilin F x := by
  ext u v
  simp [Finset.sum_neg_distrib]

/-- Subtraction of polynomial vector fields commutes with `jacobianBilin`. -/
lemma jacobianBilin_sub (F G : σ → MvPolynomial σ R) (x : σ → R) :
    jacobianBilin (F - G) x = jacobianBilin F x - jacobianBilin G x := by
  rw [sub_eq_add_neg, jacobianBilin_add, jacobianBilin_neg]
  abel

namespace IsLagrangianField

/-- At every basepoint `x : σ → R`, the cotangent graph `LinearMap.graph (jacobianBilin F x)` of a
Lagrangian polynomial vector field `F` is Lagrangian for
`PaperLib.LinearMap.BilinForm.cotangent R (σ → R)`. -/
theorem isLagrangian_graph_jacobianBilin {F : σ → MvPolynomial σ R}
    (hF : IsLagrangianField F) (x : σ → R) :
    IsLagrangian (cotangent R (σ → R)) (LinearMap.graph (jacobianBilin F x)) :=
  isLagrangian_cotangent_graph_iff.mpr (hF.isSymm_jacobianBilin x)

end IsLagrangianField

/-- For every polynomial vector field `F` and basepoint `x : σ → R`, the cotangent graph
`LinearMap.graph (jacobianBilin F x)` is complementary to `cotangentFiber R (σ → R)`. -/
theorem isCompl_graph_jacobianBilin_cotangentFiber (F : σ → MvPolynomial σ R) (x : σ → R) :
    IsCompl (LinearMap.graph (jacobianBilin F x)) (cotangentFiber R (σ → R)) :=
  isCompl_graph_cotangentFiber (jacobianBilin F x)

end JacobianRing

/-! ### Part B: Identity Principle and Pointwise Cotangent-Graph Criterion -/

section InfiniteDomain

/-- **Identity principle for multivariate polynomials over infinite integral domains**: if
`P : MvPolynomial σ R` over an infinite integral domain `R` evaluates to `0` at every `x : σ → R`,
then `P = 0`. -/
theorem eq_zero_of_forall_eval_eq_zero {R σ : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {P : MvPolynomial σ R} (h : ∀ x : σ → R, eval x P = 0) : P = 0 :=
  _root_.MvPolynomial.funext fun x ↦ by rw [h x, map_zero]

variable {R σ : Type*} [CommRing R] [IsDomain R] [Infinite R] [Fintype σ]

/-- Over an infinite integral domain `R`, a polynomial vector field `F : σ → MvPolynomial σ R` is
Lagrangian if and only if `jacobianBilin F x` is symmetric at every basepoint `x : σ → R`. -/
theorem isLagrangianField_iff_forall_isSymm_jacobianBilin {F : σ → MvPolynomial σ R} :
    IsLagrangianField F ↔ ∀ x : σ → R, (jacobianBilin F x).IsSymm :=
  ⟨fun hF x ↦ hF.isSymm_jacobianBilin x, fun h ↦
    isLagrangianField_iff.mpr fun i j ↦
      _root_.MvPolynomial.funext fun x ↦ isSymm_jacobianBilin_iff.mp (h x) i j⟩

/-- **Pointwise cotangent-graph criterion**: over an infinite integral domain `R`, a polynomial
vector field `F : σ → MvPolynomial σ R` is a Lagrangian field if and only if the cotangent graph
`LinearMap.graph (jacobianBilin F x)` is Lagrangian for `cotangent R (σ → R)` at every
`x : σ → R`. -/
theorem isLagrangianField_iff_forall_isLagrangian_graph_jacobianBilin
    {F : σ → MvPolynomial σ R} :
    IsLagrangianField F ↔
      ∀ x : σ → R, IsLagrangian (cotangent R (σ → R)) (LinearMap.graph (jacobianBilin F x)) := by
  simp_rw [isLagrangian_cotangent_graph_iff]
  exact isLagrangianField_iff_forall_isSymm_jacobianBilin

end InfiniteDomain

/-! ### Part C: Degree-Two Multi-Indices and Second-Order Hasse–Taylor Quadratic Potential -/

section DegreeTwoMultiIndices

/-- The finite set of all multi-indices `d : σ →₀ ℕ` of total degree `2` on `[Fintype σ]`. -/
@[expose] def degreeTwoMultiIndices (σ : Type*) [Fintype σ] : Finset (σ →₀ ℕ) :=
  let _ := Classical.decEq σ
  (Finset.univ ×ˢ Finset.univ).image fun p : σ × σ ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1

/-- Definitional construction of `PaperLib.MvPolynomial.degreeTwoMultiIndices` as the image of
unordered pairs of unit basis multi-indices. -/
lemma degreeTwoMultiIndices_def (σ : Type*) [Fintype σ] :
    degreeTwoMultiIndices σ =
      let _ := Classical.decEq σ
      (Finset.univ ×ˢ Finset.univ).image
        fun p : σ × σ ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1 :=
  rfl

/-- A multi-index `d : σ →₀ ℕ` belongs to `degreeTwoMultiIndices σ` iff `d.degree = 2`. -/
@[simp, grind =]
theorem mem_degreeTwoMultiIndices_iff {σ : Type*} [Fintype σ] {d : σ →₀ ℕ} :
    d ∈ degreeTwoMultiIndices σ ↔ d.degree = 2 := by
  rw [degreeTwoMultiIndices_def]
  let _ := Classical.decEq σ
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self, true_and, Prod.exists]
  refine ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨i, j, rfl⟩
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  · have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hle : Finsupp.single i 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
    have hdeg1 : (d - Finsupp.single i 1).degree = 1 := by
      have := congrArg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single, hd] at this
      omega
    have hmem : d - Finsupp.single i 1 ∈ Set.range (fun j : σ ↦ Finsupp.single j 1) := by
      rw [Finsupp.range_single_one]
      exact hdeg1
    obtain ⟨j, hj⟩ := hmem
    dsimp only at hj
    exact ⟨j, i, by rw [hj, hadd]⟩

end DegreeTwoMultiIndices

section HasseDerivOrderTwoHelpers

variable {R σ : Type*} [CommSemiring R]

private lemma hasseDeriv_single_one (i : σ) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single i 1) P = pderiv i P := by
  simpa using factorial_smul_hasseDeriv_single i 1 P

private lemma two_smul_hasseDeriv_single_two (i : σ) (P : MvPolynomial σ R) :
    2 • hasseDeriv (Finsupp.single i 2) P = pderiv i (pderiv i P) := by
  simpa [Function.iterate_succ_apply'] using factorial_smul_hasseDeriv_single i 2 P

private lemma hasseDeriv_single_add_single {i j : σ} (h : i ≠ j) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) P = pderiv i (pderiv j P) := by
  have hc := LinearMap.congr_fun
    (hasseDeriv_comp (R := R) (Finsupp.single i 1) (Finsupp.single j 1)) P
  rw [LinearMap.comp_apply, hasseDeriv_single_one, hasseDeriv_single_one,
    LinearMap.smul_apply, Finsupp.prod_single_index (by simp),
    Finsupp.single_eq_of_ne h] at hc
  simpa using hc.symm

end HasseDerivOrderTwoHelpers

section HasseTaylorHelpers

variable {R σ : Type*} [CommRing R] [Fintype σ]

private lemma prod_pow_single_two (u : σ → R) (i : σ) :
    (∏ k : σ, u k ^ (Finsupp.single i 2 : σ →₀ ℕ) k) = u i ^ 2 := by
  rw [Finset.prod_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro k _ hki
    rw [Finsupp.single_eq_of_ne hki, pow_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma prod_pow_single_one (u : σ → R) (i : σ) :
    (∏ k : σ, u k ^ (Finsupp.single i 1 : σ →₀ ℕ) k) = u i := by
  rw [Finset.prod_eq_single i]
  · rw [Finsupp.single_eq_same, pow_one]
  · intro k _ hki
    rw [Finsupp.single_eq_of_ne hki, pow_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma prod_pow_single_add_single (u : σ → R) (i j : σ) :
    (∏ k : σ, u k ^ (Finsupp.single i 1 + Finsupp.single j 1 : σ →₀ ℕ) k) = u i * u j := by
  have hpow : ∀ k : σ, u k ^ (Finsupp.single i 1 + Finsupp.single j 1 : σ →₀ ℕ) k =
      u k ^ (Finsupp.single i 1 : σ →₀ ℕ) k * u k ^ (Finsupp.single j 1 : σ →₀ ℕ) k :=
    fun k ↦ by rw [Finsupp.add_apply, pow_add]
  simp_rw [hpow, Finset.prod_mul_distrib, prod_pow_single_one]

private lemma hasseTaylorQuadFun_smul (Φ : MvPolynomial σ R) (x : σ → R) (r : R) (u : σ → R) :
    (∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, (r • u) i ^ d i) =
      (r * r) • ∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, u i ^ d i := by
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hsum : ∑ i : σ, d i = 2 := by
    rw [← Finsupp.degree_eq_sum]
    exact mem_degreeTwoMultiIndices_iff.mp hd
  have hprod : (∏ i : σ, (r • u) i ^ d i) = (r * r) * ∏ i : σ, u i ^ d i := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hsum, sq]
  rw [hprod]
  ring

private lemma degreeTwoMultiIndices_sum_decomp {n : ℕ} (e : σ ≃ Fin n)
    (g : (σ →₀ ℕ) → R) :
    (∑ d ∈ degreeTwoMultiIndices σ, g d) =
      (∑ i : σ, g (Finsupp.single i 2)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : σ × σ ↦ e p.1 < e p.2),
          g (Finsupp.single p.1 1 + Finsupp.single p.2 1) := by
  classical
  let offDiag : Finset (σ × σ) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : σ × σ ↦ e p.1 < e p.2
  let diagSet : Finset (σ →₀ ℕ) := Finset.univ.image fun i : σ ↦ Finsupp.single i 2
  let offSet : Finset (σ →₀ ℕ) :=
    offDiag.image fun p : σ × σ ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1
  have hunion : degreeTwoMultiIndices σ = diagSet ∪ offSet := by
    ext d
    simp only [mem_degreeTwoMultiIndices_iff, Finset.mem_union, diagSet, offSet, Finset.mem_image,
      Finset.mem_univ, true_and, offDiag, Finset.mem_filter, Finset.mem_product, and_self,
      Prod.exists]
    refine ⟨fun hd ↦ ?_, ?_⟩
    · obtain ⟨a, b, hab⟩ := by
        have hm := mem_degreeTwoMultiIndices_iff.mpr hd
        rw [degreeTwoMultiIndices_def] at hm
        simpa [Prod.exists] using hm
      rcases lt_trichotomy (e a) (e b) with hlt | heq | hgt
      · exact Or.inr ⟨a, b, hlt, hab⟩
      · have hab_eq : a = b := e.injective heq
        subst hab_eq
        exact Or.inl ⟨a, by rwa [← Finsupp.single_add] at hab⟩
      · exact Or.inr ⟨b, a, hgt, by rwa [add_comm] at hab⟩
    · rintro (⟨i, rfl⟩ | ⟨i, j, _, rfl⟩)
      · exact Finsupp.degree_single i 2
      · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have hdisj : Disjoint diagSet offSet := by
    rw [Finset.disjoint_left]
    intro d hdiag hoff
    simp only [diagSet, Finset.mem_image, Finset.mem_univ, true_and] at hdiag
    simp only [offSet, Finset.mem_image, offDiag, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_self, true_and, Prod.exists] at hoff
    obtain ⟨k, rfl⟩ := hdiag
    obtain ⟨i, j, hij_lt, heq⟩ := hoff
    have hij : i ≠ j := fun h ↦ by simp [h] at hij_lt
    have hk := congrArg (fun f : σ →₀ ℕ ↦ f k) heq
    simp only [Finsupp.single_eq_same, Finsupp.add_apply] at hk
    by_cases hik : k = i
    · subst hik
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at hk
      omega
    · rw [Finsupp.single_eq_of_ne hik] at hk
      by_cases hjk : k = j
      · subst hjk
        rw [Finsupp.single_eq_same] at hk
        omega
      · rw [Finsupp.single_eq_of_ne hjk] at hk
        omega
  have hinj_diag :
      Set.InjOn (fun i : σ ↦ (Finsupp.single i 2 : σ →₀ ℕ)) ↑(Finset.univ : Finset σ) :=
    fun i _ j _ hij ↦ Finsupp.single_left_injective (by decide : (2 : ℕ) ≠ 0) hij
  have hinj_off :
      Set.InjOn (fun p : σ × σ ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1) ↑offDiag := by
    rintro ⟨i, j⟩ hp ⟨k, l⟩ hq heq
    simp only [Finset.mem_coe, offDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_self, true_and] at hp hq
    have hij : i ≠ j := fun h ↦ by simp [h] at hp
    have hi_eval := congrArg (fun f : σ →₀ ℕ ↦ f i) heq
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij] at hi_eval
    have hik_or_hil : i = k ∨ i = l := by
      by_contra! hne
      rw [Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2] at hi_eval
      omega
    have hj_eval := congrArg (fun f : σ →₀ ℕ ↦ f j) heq
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hij.symm,
      Finsupp.single_eq_same] at hj_eval
    have hjk_or_hjl : j = k ∨ j = l := by
      by_contra! hne
      rw [Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2] at hj_eval
      omega
    rcases hik_or_hil with rfl | rfl <;> rcases hjk_or_hjl with rfl | rfl
    · exact False.elim (hij rfl)
    · rfl
    · exact False.elim (lt_asymm hp hq)
    · exact False.elim (hij rfl)
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj_diag, Finset.sum_image hinj_off]

private lemma sum_univ_prod_decomp {n : ℕ} (e : σ ≃ Fin n) (G : σ → σ → R) :
    (∑ i : σ, ∑ j : σ, G i j) =
      (∑ i : σ, G i i) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : σ × σ ↦ e p.1 < e p.2),
          (G p.1 p.2 + G p.2 p.1) := by
  classical
  let offDiag : Finset (σ × σ) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : σ × σ ↦ e p.1 < e p.2
  rw [← Finset.sum_product']
  have hsplit : ∀ p : σ × σ, G p.1 p.2 =
      (if p.1 = p.2 then G p.1 p.1 else 0) +
        ((if e p.1 < e p.2 then G p.1 p.2 else 0) +
          if e p.2 < e p.1 then G p.1 p.2 else 0) := by
    rintro ⟨i, j⟩
    rcases lt_trichotomy (e i) (e j) with hlt | heq | hgt
    · have hij : i ≠ j := fun h ↦ by simp [h] at hlt
      rw [ite_eq_right hij, ite_eq_left hlt, ite_eq_right (lt_asymm hlt), zero_add, add_zero]
    · have hij : i = j := e.injective heq
      subst hij
      have hirr : ¬ e i < e i := lt_irrefl (e i)
      rw [ite_eq_left rfl, ite_eq_right hirr, add_zero, add_zero]
    · have hij : i ≠ j := fun h ↦ by simp [h] at hgt
      rw [ite_eq_right hij, ite_eq_right (lt_asymm hgt), ite_eq_left hgt, zero_add, zero_add]
  rw [Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  · have hupper :
        (∑ x ∈ Finset.univ ×ˢ Finset.univ, if e x.1 < e x.2 then G x.1 x.2 else 0) =
          ∑ p ∈ offDiag, G p.1 p.2 := by
      rw [← Finset.sum_filter]
    have hlower :
        (∑ x ∈ Finset.univ ×ˢ Finset.univ, if e x.2 < e x.1 then G x.1 x.2 else 0) =
          ∑ p ∈ offDiag, G p.2 p.1 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_equiv (Equiv.prodComm σ σ) ?_ ?_
      · rintro ⟨i, j⟩
        simp [offDiag]
      · rintro ⟨i, j⟩ _
        rfl
    rw [hupper, hlower, ← Finset.sum_add_distrib]

private lemma polar_hasseTaylorQuadFun (Φ : MvPolynomial σ R) (x u v : σ → R) :
    _root_.QuadraticMap.polar
        (fun w : σ → R ↦
          ∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, w i ^ d i) u v =
      jacobianBilin (gradient Φ) x u v := by
  let e := Fintype.equivFin σ
  let f : (σ → R) → R := fun w ↦
    ∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, w i ^ d i
  have hf : ∀ w : σ → R, f w =
      (∑ i : σ, eval x (hasseDeriv (Finsupp.single i 2) Φ) * w i ^ 2) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : σ × σ ↦ e p.1 < e p.2),
          eval x (hasseDeriv (Finsupp.single p.1 1 + Finsupp.single p.2 1) Φ) *
            (w p.1 * w p.2) := by
    intro w
    dsimp only [f]
    rw [degreeTwoMultiIndices_sum_decomp e]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prod_pow_single_two]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [prod_pow_single_add_single]
  change f (u + v) - f u - f v = jacobianBilin (gradient Φ) x u v
  rw [hf (u + v), hf u, hf v, jacobianBilin_apply,
    sum_univ_prod_decomp e (fun i j ↦ u i * v j * eval x (pderiv j (gradient Φ i)))]
  have h_rearrange :
      ∀ a₁ b₁ a₂ b₂ a₃ b₃ : R, (a₁ + b₁) - (a₂ + b₂) - (a₃ + b₃) =
        (a₁ - a₂ - a₃) + (b₁ - b₂ - b₃) := fun _ _ _ _ _ _ ↦ by ring
  rw [h_rearrange]
  congr 1
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : 2 * eval x (hasseDeriv (Finsupp.single i 2) Φ) =
        eval x (pderiv i (gradient Φ i)) := by
      rw [gradient_apply, ← two_smul_hasseDeriv_single_two, two_smul, map_add, two_mul]
    calc
      eval x (hasseDeriv (Finsupp.single i 2) Φ) * (u + v) i ^ 2 -
            eval x (hasseDeriv (Finsupp.single i 2) Φ) * u i ^ 2 -
          eval x (hasseDeriv (Finsupp.single i 2) Φ) * v i ^ 2
          = u i * v i * (2 * eval x (hasseDeriv (Finsupp.single i 2) Φ)) := by
            simp only [Pi.add_apply]
            ring
      _ = u i * v i * eval x (pderiv i (gradient Φ i)) := by rw [hdiag]
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp
    have hij : i ≠ j := fun h ↦ by simp [h] at hp
    have hoff₁ : eval x (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) Φ) =
        eval x (pderiv j (gradient Φ i)) := by
      rw [add_comm, hasseDeriv_single_add_single hij.symm, gradient_apply]
    have hoff₂ : eval x (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) Φ) =
        eval x (pderiv i (gradient Φ j)) := by
      rw [hasseDeriv_single_add_single hij, gradient_apply]
    calc
      eval x (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) Φ) *
              ((u + v) i * (u + v) j) -
            eval x (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) Φ) * (u i * u j) -
          eval x (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) Φ) * (v i * v j)
          = u i * v j * eval x (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) Φ) +
              u j * v i * eval x (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) Φ) := by
            simp only [Pi.add_apply]
            ring
      _ = u i * v j * eval x (pderiv j (gradient Φ i)) +
            u j * v i * eval x (pderiv i (gradient Φ j)) := by
          rw [← hoff₁, ← hoff₂]

end HasseTaylorHelpers

section HasseTaylorPotential

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- Given a multivariate polynomial `Φ : MvPolynomial σ R` and a basepoint `x : σ → R`, the
second-order Hasse–Taylor quadratic form on `σ → R` sends `u` to
`∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, u i ^ d i`. -/
@[expose] def hasseTaylorQuadPotential (Φ : MvPolynomial σ R) (x : σ → R) :
    QuadraticForm R (σ → R) :=
  _root_.QuadraticMap.ofPolar
    (fun u ↦ ∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, u i ^ d i)
    (fun r u ↦ by exact hasseTaylorQuadFun_smul Φ x r u)
    (fun u u' v ↦ by
      rw [polar_hasseTaylorQuadFun, polar_hasseTaylorQuadFun, polar_hasseTaylorQuadFun, map_add,
        LinearMap.add_apply])
    (fun a u v ↦ by
      rw [polar_hasseTaylorQuadFun, polar_hasseTaylorQuadFun, map_smul, LinearMap.smul_apply,
        smul_eq_mul])

/-- Definitional function coercion of `PaperLib.MvPolynomial.hasseTaylorQuadPotential`. -/
lemma hasseTaylorQuadPotential_def (Φ : MvPolynomial σ R) (x : σ → R) :
    ⇑(hasseTaylorQuadPotential Φ x) =
      fun u ↦ ∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, u i ^ d i :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MvPolynomial.hasseTaylorQuadPotential`. -/
@[simp, grind =]
lemma hasseTaylorQuadPotential_apply (Φ : MvPolynomial σ R) (x u : σ → R) :
    hasseTaylorQuadPotential Φ x u =
      ∑ d ∈ degreeTwoMultiIndices σ, eval x (hasseDeriv d Φ) * ∏ i : σ, u i ^ d i :=
  rfl

/-- The second-order Hasse–Taylor quadratic potential of `0` is `0`. -/
@[simp]
lemma hasseTaylorQuadPotential_zero (x : σ → R) :
    hasseTaylorQuadPotential (0 : MvPolynomial σ R) x = 0 := by
  ext u
  simp

/-- The second-order Hasse–Taylor quadratic potential of any constant polynomial `C a` is `0`. -/
@[simp]
lemma hasseTaylorQuadPotential_C (a : R) (x : σ → R) :
    hasseTaylorQuadPotential (C a : MvPolynomial σ R) x = 0 := by
  ext u
  rw [hasseTaylorQuadPotential_apply, zero_apply]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by
    rintro rfl
    have := mem_degreeTwoMultiIndices_iff.mp hd
    simp at this
  simp [hd0]

/-- The second-order Hasse–Taylor quadratic potential of any coordinate variable `X i` is `0`. -/
@[simp]
lemma hasseTaylorQuadPotential_X (i : σ) (x : σ → R) :
    hasseTaylorQuadPotential (X i : MvPolynomial σ R) x = 0 := by
  classical
  ext u
  rw [hasseTaylorQuadPotential_apply, zero_apply]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdeg := mem_degreeTwoMultiIndices_iff.mp hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hdeg
  have hd1 : d ≠ Finsupp.single i 1 := by rintro rfl; simp at hdeg
  simp [hd0, hd1]

/-- Addition of polynomials commutes with `hasseTaylorQuadPotential`. -/
lemma hasseTaylorQuadPotential_add (Φ Ψ : MvPolynomial σ R) (x : σ → R) :
    hasseTaylorQuadPotential (Φ + Ψ) x =
      hasseTaylorQuadPotential Φ x + hasseTaylorQuadPotential Ψ x := by
  ext u
  simp only [hasseTaylorQuadPotential_apply, map_add, add_mul, Finset.sum_add_distrib, add_apply]

/-- Scalar multiplication of polynomials commutes with `hasseTaylorQuadPotential`. -/
lemma hasseTaylorQuadPotential_smul (c : R) (Φ : MvPolynomial σ R) (x : σ → R) :
    hasseTaylorQuadPotential (c • Φ) x = c • hasseTaylorQuadPotential Φ x := by
  ext u
  have hsmul : ∀ d : σ →₀ ℕ, eval x (hasseDeriv d (c • Φ)) = c * eval x (hasseDeriv d Φ) :=
    fun d ↦ by rw [map_smul, smul_eq_C_mul, map_mul, eval_C]
  simp only [hasseTaylorQuadPotential_apply, hsmul, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Negation of a polynomial commutes with `hasseTaylorQuadPotential`. -/
@[simp]
lemma hasseTaylorQuadPotential_neg (Φ : MvPolynomial σ R) (x : σ → R) :
    hasseTaylorQuadPotential (-Φ) x = -hasseTaylorQuadPotential Φ x := by
  ext u
  simp [Finset.sum_neg_distrib]

/-- Subtraction of polynomials commutes with `hasseTaylorQuadPotential`. -/
lemma hasseTaylorQuadPotential_sub (Φ Ψ : MvPolynomial σ R) (x : σ → R) :
    hasseTaylorQuadPotential (Φ - Ψ) x =
      hasseTaylorQuadPotential Φ x - hasseTaylorQuadPotential Ψ x := by
  rw [sub_eq_add_neg, hasseTaylorQuadPotential_add, hasseTaylorQuadPotential_neg]
  abel

/-- **Hasse–Taylor polarization identity**: over an arbitrary commutative ring `R` (without any
invertibility assumption on `2`), the polar bilinear form of `hasseTaylorQuadPotential Φ x` equals
the evaluated Jacobian `jacobianBilin (gradient Φ) x`. -/
@[simp]
theorem polarBilin_hasseTaylorQuadPotential (Φ : MvPolynomial σ R) (x : σ → R) :
    (hasseTaylorQuadPotential Φ x).polarBilin = jacobianBilin (gradient Φ) x :=
  LinearMap.ext₂ fun u v ↦
    (_root_.QuadraticMap.polarBilin_apply_apply (hasseTaylorQuadPotential Φ x) u v).trans
      (polar_hasseTaylorQuadFun Φ x u v)

/-- The cotangent potential graph of `hasseTaylorQuadPotential Φ x` equals
`LinearMap.graph (jacobianBilin (gradient Φ) x)`. -/
@[simp]
theorem potentialGraph_hasseTaylorQuadPotential (Φ : MvPolynomial σ R) (x : σ → R) :
    potentialGraph (hasseTaylorQuadPotential Φ x) =
      LinearMap.graph (jacobianBilin (gradient Φ) x) := by
  rw [potentialGraph_def, polarBilin_hasseTaylorQuadPotential]

namespace IsPotentialFor

/-- If `Φ` is a polynomial potential for `F`, then at every basepoint `x : σ → R` the Hasse–Taylor
quadratic form `hasseTaylorQuadPotential Φ x` is a quadratic potential for `jacobianBilin F x`. -/
theorem isQuadraticPotentialFor_hasseTaylorQuadPotential
    {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R} (h : IsPotentialFor Φ F) (x : σ → R) :
    IsQuadraticPotentialFor (hasseTaylorQuadPotential Φ x) (jacobianBilin F x) := by
  rw [isQuadraticPotentialFor_iff, polarBilin_hasseTaylorQuadPotential, h.gradient_eq]

/-- If `Φ` is a polynomial potential for `F`, then at every basepoint `x : σ → R` the potential
graph of `hasseTaylorQuadPotential Φ x` equals `LinearMap.graph (jacobianBilin F x)`. -/
theorem potentialGraph_hasseTaylorQuadPotential
    {Φ : MvPolynomial σ R} {F : σ → MvPolynomial σ R} (h : IsPotentialFor Φ F) (x : σ → R) :
    potentialGraph (hasseTaylorQuadPotential Φ x) = LinearMap.graph (jacobianBilin F x) := by
  rw [PaperLib.MvPolynomial.potentialGraph_hasseTaylorQuadPotential, h.gradient_eq]

end IsPotentialFor

namespace IsPotentialLagrangianField

/-- Over an arbitrary commutative ring `R`, the evaluated Jacobian bilinear form of any potential
Lagrangian polynomial field admits a quadratic potential at every basepoint `x : σ → R`. -/
theorem hasQuadraticPotential_jacobianBilin
    {F : σ → MvPolynomial σ R} (hF : IsPotentialLagrangianField F) (x : σ → R) :
    HasQuadraticPotential (jacobianBilin F x) := by
  obtain ⟨Φ, hΦ⟩ := isPotentialLagrangianField_iff.mp hF
  exact (hΦ.isQuadraticPotentialFor_hasseTaylorQuadPotential x).hasQuadraticPotential

/-- Over an arbitrary commutative ring `R`, the linearized cotangent graph
`LinearMap.graph (jacobianBilin F x)` of any potential Lagrangian polynomial field `F` is a
potential Lagrangian submodule at every basepoint `x : σ → R`. -/
theorem isPotentialLagrangian_graph_jacobianBilin
    {F : σ → MvPolynomial σ R} (hF : IsPotentialLagrangianField F) (x : σ → R) :
    IsPotentialLagrangian (LinearMap.graph (jacobianBilin F x)) :=
  isPotentialLagrangian_graph_iff.mpr (hF.hasQuadraticPotential_jacobianBilin x)

end IsPotentialLagrangianField

/-- Diagonal parity necessary condition on linearized Jacobians: if `jacobianBilin F x` admits a
quadratic potential, then every diagonal partial derivative `eval x (pderiv i (F i))` lies in
`2 * R`. -/
theorem exists_eval_pderiv_self_eq_two_mul_of_hasQuadraticPotential
    {F : σ → MvPolynomial σ R} {x : σ → R} (h : HasQuadraticPotential (jacobianBilin F x))
    (i : σ) : ∃ r : R, eval x (pderiv i (F i)) = 2 * r := by
  classical
  obtain ⟨r, hr⟩ := h.exists_apply_self_eq_two_mul (Pi.single i 1)
  rw [jacobianBilin_single_single] at hr
  exact ⟨r, hr⟩

end HasseTaylorPotential

/-! ### Part D: Linearized Arithmetic Obstruction and Finite-Field / Odd-Char Sharpness -/

section ArithmeticObstruction

/-- Over `ℤ`, at every coordinate `i : σ` of a finite variable type `σ`, the linearized cotangent
graph of `Pi.single i (X i)` at `0` is Lagrangian yet is not a potential Lagrangian submodule. -/
theorem not_isPotentialLagrangian_graph_jacobianBilin_piSingle_X_int
    {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ) :
    ¬ IsPotentialLagrangian
        (LinearMap.graph (jacobianBilin (Pi.single i (X i : MvPolynomial σ ℤ)) 0)) := by
  intro h
  obtain ⟨r, hr⟩ := exists_eval_pderiv_self_eq_two_mul_of_hasQuadraticPotential
    (isPotentialLagrangian_graph_iff.mp h) i
  simp only [Pi.single_eq_same, pderiv_X_self, map_one] at hr
  omega

/-- **Linearized arithmetic obstruction over `ℤ` on `Fin 1`**: for `F := fun _ ↦ X 0`, `F` is a
Lagrangian polynomial field whose linearized cotangent graph at `0` is Lagrangian for
`cotangent ℤ (Fin 1 → ℤ)`, yet is not a potential Lagrangian submodule (immediately implying
`¬ IsPotentialLagrangianField F`). -/
theorem isLagrangianField_and_not_isPotentialLagrangian_fin_one_int :
    let F : Fin 1 → MvPolynomial (Fin 1) ℤ := fun _ ↦ X 0
    IsLagrangianField F ∧
      IsLagrangian (cotangent ℤ (Fin 1 → ℤ)) (LinearMap.graph (jacobianBilin F 0)) ∧
      ¬ IsPotentialLagrangian (LinearMap.graph (jacobianBilin F 0)) ∧
      ¬ IsPotentialLagrangianField F := by
  intro F
  have hLagField : IsLagrangianField F :=
    isLagrangianField_iff.mpr fun i j ↦ by fin_cases i; fin_cases j; rfl
  have hNotPotLag : ¬ IsPotentialLagrangian (LinearMap.graph (jacobianBilin F 0)) := by
    intro h
    obtain ⟨r, hr⟩ := exists_eval_pderiv_self_eq_two_mul_of_hasQuadraticPotential
      (isPotentialLagrangian_graph_iff.mp h) 0
    have h1 : eval (0 : Fin 1 → ℤ) (pderiv 0 (F 0)) = 1 := by simp [F]
    rw [h1] at hr
    omega
  exact ⟨hLagField, hLagField.isLagrangian_graph_jacobianBilin 0, hNotPotLag,
    fun hPot ↦ hNotPotLag (hPot.isPotentialLagrangian_graph_jacobianBilin 0)⟩

end ArithmeticObstruction

section FiniteFieldAndOddCharSharpness

/-- **Finite-field sharpness witness**: over any finite field `K`, the two-variable polynomial
vector field `F = ![X 1 * (X 0 ^ Fintype.card K - X 0), 0]` is not a Lagrangian field, yet at
every basepoint `x : Fin 2 → K` its linearized cotangent graph
`LinearMap.graph (jacobianBilin F x)` is Lagrangian for `cotangent K (Fin 2 → K)`. -/
theorem not_isLagrangianField_and_forall_isLagrangian_finiteField
    {K : Type*} [Field K] [Fintype K] :
    let F : Fin 2 → MvPolynomial (Fin 2) K := ![X 1 * (X 0 ^ Fintype.card K - X 0), 0]
    ¬ IsLagrangianField F ∧
      ∀ x : Fin 2 → K,
        IsLagrangian (cotangent K (Fin 2 → K)) (LinearMap.graph (jacobianBilin F x)) := by
  intro F
  have hp01 : pderiv (1 : Fin 2) (F 0) = X 0 ^ Fintype.card K - X 0 := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp [F, pderiv_X_of_ne hne]
  refine ⟨fun hF ↦ ?_, fun x ↦ ?_⟩
  · have heq := isLagrangianField_iff.mp hF 0 1
    rw [hp01] at heq
    have h10 : pderiv (0 : Fin 2) (F 1) = 0 := by simp [F]
    rw [h10, sub_eq_zero] at heq
    have hcoeff := congrArg (fun p ↦ p.coeff (Finsupp.single (0 : Fin 2) 1)) heq
    have hcard_ne : Fintype.card K ≠ 1 := (Fintype.one_lt_card (α := K)).ne'
    have hsingle_ne :
        (Finsupp.single (0 : Fin 2) (Fintype.card K) : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro hs
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hs
      simp [hcard_ne] at h0
    rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right hsingle_ne, coeff_X,
      ite_eq_left rfl] at hcoeff
    exact zero_ne_one hcoeff
  · rw [isLagrangian_cotangent_graph_iff, isSymm_jacobianBilin_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · simp [FiniteField.pow_card (x 0), F]
    · simp [FiniteField.pow_card (x 0), F]
    · rfl

/-- Existential finite-field sharpness witness (with `[Finite K]`): over any finite field `K`,
there exists a non-Lagrangian polynomial field on `Fin 2` whose linearized cotangent graph is
Lagrangian at every point of `Fin 2 → K`. -/
theorem exists_not_isLagrangianField_and_forall_isLagrangian_jacobianBilin
    (K : Type*) [Field K] [Finite K] :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) K,
      ¬ IsLagrangianField F ∧
        ∀ x : Fin 2 → K,
          IsLagrangian (cotangent K (Fin 2 → K)) (LinearMap.graph (jacobianBilin F x)) := by
  let _ : Fintype K := Fintype.ofFinite K
  exact ⟨![X 1 * (X 0 ^ Fintype.card K - X 0), 0],
    not_isLagrangianField_and_forall_isLagrangian_finiteField⟩

/-- **Odd-characteristic converse failure**: over any field `K` of characteristic `p ≥ 3` and any
coordinate `i : σ` on `[Fintype σ] [DecidableEq σ]`, the polynomial field
`F = Pi.single i (X i ^ (p - 1))` is Lagrangian and its linearized cotangent graph is a potential
Lagrangian submodule at every `x : σ → K`, yet `F` admits no global polynomial potential. -/
theorem not_isPotentialLagrangianField_and_isPotentialLagrangian_odd_char
    {K σ : Type*} [Field K] {p : ℕ} [CharP K p] [Fintype σ] [DecidableEq σ]
    (hp : 3 ≤ p) (i : σ) :
    let F : σ → MvPolynomial σ K := Pi.single i (X i ^ (p - 1))
    IsLagrangianField F ∧
      ¬ IsPotentialLagrangianField F ∧
      ∀ x : σ → K, IsPotentialLagrangian (LinearMap.graph (jacobianBilin F x)) := by
  intro F
  have h2_ne : (2 : K) ≠ 0 := by
    intro h2
    have hcast : ((2 : ℕ) : K) = 0 := by exact_mod_cast h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp hcast
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hLag : IsLagrangianField F := isLagrangianField_piSingle_X_pow i (p - 1)
  refine ⟨hLag, not_isPotentialLagrangianField_piSingle_X_pow_char_sub_one (by omega) i,
    fun x ↦ ?_⟩
  rw [isPotentialLagrangian_iff_of_isUnit_two (isUnit_iff_ne_zero.mpr h2_ne)]
  exact ⟨hLag.isLagrangian_graph_jacobianBilin x, isCompl_graph_jacobianBilin_cotangentFiber F x⟩

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, `hasseTaylorQuadPotential` on
`Fin 2` at `Φ = X 0 * X 1` is nonzero and produces a potential Lagrangian cotangent graph distinct
from `cotangentZeroSection R (Fin 2 → R)`. -/
theorem exists_hasseTaylorQuadPotential_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ Φ : MvPolynomial (Fin 2) R,
      hasseTaylorQuadPotential Φ 0 ≠ 0 ∧
        potentialGraph (hasseTaylorQuadPotential Φ 0) ≠
          cotangentZeroSection R (Fin 2 → R) := by
  refine ⟨X 0 * X 1, fun hQ ↦ ?_, fun hG ↦ ?_⟩
  · have hpolar :
        (hasseTaylorQuadPotential (X 0 * X 1 : MvPolynomial (Fin 2) R) 0).polarBilin = 0 := by
      rw [hQ, polarBilin_zero]
    rw [polarBilin_hasseTaylorQuadPotential] at hpolar
    have h01 := LinearMap.congr_fun₂ hpolar (Pi.single 0 1) (Pi.single 1 1)
    simp [gradient_apply] at h01
  · have hmem :
        (Pi.single 0 1,
            jacobianBilin (gradient (X 0 * X 1 : MvPolynomial (Fin 2) R)) 0 (Pi.single 0 1)) ∈
          cotangentZeroSection R (Fin 2 → R) := by
      rw [← hG, potentialGraph_hasseTaylorQuadPotential]
      exact rfl
    have h0 :
        jacobianBilin (gradient (X 0 * X 1 : MvPolynomial (Fin 2) R)) 0 (Pi.single 0 1) = 0 :=
      mem_cotangentZeroSection_iff.mp hmem
    have h01 := DFunLike.congr_fun h0 (Pi.single 1 1)
    simp [gradient_apply] at h01

end FiniteFieldAndOddCharSharpness

end PaperLib.MvPolynomial

end
