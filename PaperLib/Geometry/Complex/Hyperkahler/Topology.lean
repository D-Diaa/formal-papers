/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarChernCurvature
public import PaperLib.Geometry.Complex.Hyperkahler.Basic
public import PaperLib.Geometry.IndexTheory.DolbeaultInvariants
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Geometry.Manifold.Complex.Euclidean
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Topological, Hodge-Type, and Line-Bundle Invariants on Hyper-Kähler Manifolds

Cohomological and intersection tools on compact complex and hyper-Kähler manifolds:
(1) de Rham top integration and truncated exponential splitting, (2) symplectic real/imaginary
forms and Hodge bidegrees, (3) integral cohomology cup powers and canonical fundamental class
evaluation, and (4) line bundle Chern two-forms and holomorphic Euler characteristic.

## Main declarations
- §1: `deRhamTopIntegral`, `deRhamAlgebraTopIntegral`, `deRhamTwoPow`, `truncatedExp`,
  `deRhamAlgebraTopIntegral_truncatedExp_add_two`.
- §2: `symplecticRealSumClass`, `symplecticWedgeConjClass`, `IsComplexDeRhamHodgeType`,
  `IsRealDeRhamHodgeType`, `isRealDeRhamHodgeType_symplecticWedgeConjClass`.
- §3: `h2CupTopPow`, `evalFundamentalIntClass`, `integralH2TopPow`, `integralH2CupProd`,
  `integralH2TopPow_zsmul_add`.
- §4: `lineBundleChernTwoForm`, `lineBundleChernDR`, `holomorphicLineBundleEulerChar`,
  `holomorphicLineBundleEulerChar_trivial`.
-/

public section
noncomputable section

open CategoryTheory Filter Function Module Set TauCeti TauCeti.SmoothAlmostComplexStructure
open AlgebraicGeometry.Kollar
open scoped ContDiff DirectSum Manifold Topology TauCeti.ComplexManifold

namespace ComplexManifold

/-! ### 1. De Rham top integration and truncated exponential -/

section DeRhamTopIntegral
section CompactIntegration
variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

private def deRhamCompactEquiv :
    compactlySupportedDeRhamCohomology 𝓘(ℝ, E) X (2 * finrank ℂ E) ≃ₗ[ℝ]
      deRhamCohomology 𝓘(ℝ, E) X (2 * finrank ℂ E) :=
  LinearEquiv.ofBijective _ (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective
    (I := 𝓘(ℝ, E)) (M := X) (2 * finrank ℂ E))

/-- Canonical top-degree de Rham integral $\int_X : H^{2d}_{\mathrm{dR}}(X) \to \mathbb{R}$. -/
def deRhamTopIntegral : deRhamCohomology 𝓘(ℝ, E) X (2 * finrank ℂ E) →ₗ[ℝ] ℝ :=
  (compactlySupportedDeRhamCohomology.integral (complexManifoldOrientation E X)).comp
    (deRhamCompactEquiv E X).symm.toLinearMap
/-- Top-degree de Rham integration on a closed form class equals `integralTopForm`. -/
theorem deRhamTopIntegral_mk (φ : closedForms 𝓘(ℝ, E) X (2 * finrank ℂ E)) :
    deRhamTopIntegral E X (deRhamCohomology.mk 𝓘(ℝ, E) _ φ) =
      integralTopForm (complexManifoldOrientation E X) φ.1 := by
  let φc : compactlySupportedClosedForms 𝓘(ℝ, E) X (2 * finrank ℂ E) :=
    ⟨φ.1, (mem_compactlySupportedClosedForms 𝓘(ℝ, E)).mpr ⟨by simp, φ.2⟩⟩
  have hto : deRhamCompactEquiv E X (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ, E) _ φc) =
      deRhamCohomology.mk 𝓘(ℝ, E) _ φ :=
    compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk 𝓘(ℝ, E) _ φc
  rw [deRhamTopIntegral, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hto,
    LinearEquiv.symm_apply_apply, compactlySupportedDeRhamCohomology.integral_mk]
/-- Top-degree projection followed by `deRhamTopIntegral` on the graded de Rham algebra. -/
def deRhamAlgebraTopIntegral : deRhamAlgebra 𝓘(ℝ, E) X →ₗ[ℝ] ℝ :=
  (deRhamTopIntegral E X).comp
    (DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (2 * finrank ℂ E))
/-- Definitional formula for `deRhamAlgebraTopIntegral`. -/
theorem deRhamAlgebraTopIntegral_def : deRhamAlgebraTopIntegral E X = (deRhamTopIntegral E X).comp
    (DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (2 * finrank ℂ E)) := (rfl)
/-- Evaluating `deRhamAlgebraTopIntegral` on a homogeneous top-degree class. -/
@[simp] theorem deRhamAlgebraTopIntegral_of_eq
    (a : deRhamCohomology 𝓘(ℝ, E) X (2 * finrank ℂ E)) :
    deRhamAlgebraTopIntegral E X (DirectSum.of _ (2 * finrank ℂ E) a) =
      deRhamTopIntegral E X a := by
  rw [deRhamAlgebraTopIntegral_def, LinearMap.comp_apply, ← DirectSum.lof_eq_of ℝ,
    DirectSum.component.lof_self]
/-- Evaluating `deRhamAlgebraTopIntegral` on a homogeneous class of non-top degree gives `0`. -/
@[simp] theorem deRhamAlgebraTopIntegral_of_ne {k : ℕ} (hk : k ≠ 2 * finrank ℂ E)
    (a : deRhamCohomology 𝓘(ℝ, E) X k) :
    deRhamAlgebraTopIntegral E X (DirectSum.of _ k a) = 0 := by
  rw [deRhamAlgebraTopIntegral_def, LinearMap.comp_apply, ← DirectSum.lof_eq_of ℝ,
    DirectSum.component.of, dite_eq_right hk, map_zero]
/-- Evaluating `deRhamAlgebraTopIntegral` on a homogeneous class of degree `2 * finrank ℂ E`. -/
theorem deRhamAlgebraTopIntegral_of_top {k : ℕ} (hk : k = 2 * finrank ℂ E)
    (a : deRhamCohomology 𝓘(ℝ, E) X k) :
    deRhamAlgebraTopIntegral E X (DirectSum.of _ k a) = deRhamTopIntegral E X (hk ▸ a) := by
  subst hk; exact deRhamAlgebraTopIntegral_of_eq E X a
end CompactIntegration

/-- Top-degree de Rham integration is invariant under biholomorphic pullback. -/
theorem deRhamTopIntegral_map_diffeomorph {E X₁ X₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X₁] [ChartedSpace E X₁]
    [IsManifold 𝓘(ℂ, E) ∞ X₁] [T2Space X₁] [CompactSpace X₁] [TopologicalSpace X₂]
    [ChartedSpace E X₂] [IsManifold 𝓘(ℂ, E) ∞ X₂] [T2Space X₂] [CompactSpace X₂]
    (Φ : X₁ ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ X₂) (c : deRhamCohomology 𝓘(ℝ, E) X₂ (2 * finrank ℂ E)) :
    deRhamTopIntegral E X₁ (deRhamCohomology.map Φ
        (by simpa using Φ.contMDiff.restrictScalars ℝ) _ c) = deRhamTopIntegral E X₂ c := by
  let Φℝ : X₁ ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X₂ := ⟨Φ.toEquiv,
    by simpa using Φ.contMDiff.restrictScalars ℝ, by simpa using Φ.symm.contMDiff.restrictScalars ℝ⟩
  let xc := (deRhamCompactEquiv E X₂).symm c
  have hprop : IsProperMap (Φℝ : X₁ → X₂) :=
    by simpa only [Diffeomorph.coe_toHomeomorph] using Φℝ.toHomeomorph.isProperMap
  have hmap : deRhamCompactEquiv E X₁ (compactlySupportedDeRhamCohomology.map Φℝ Φℝ.contMDiff
      hprop _ xc) = deRhamCohomology.map Φℝ Φℝ.contMDiff _ c :=
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_map Φℝ Φℝ.contMDiff hprop _ xc).trans
      (congrArg _ ((deRhamCompactEquiv E X₂).apply_symm_apply c))
  change deRhamTopIntegral E X₁ (deRhamCohomology.map Φℝ Φℝ.contMDiff _ c) = _
  rw [deRhamTopIntegral, deRhamTopIntegral, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, ← hmap, LinearEquiv.symm_apply_apply]
  exact compactlySupportedDeRhamCohomology.integral_map_diffeomorph
    (complexManifoldOrientation E X₁) (complexManifoldOrientation E X₂) Φℝ
    (fun x ↦ Φ.isOrientationPreservingAt_complexManifoldOrientation ∞ x) xc

section DeRhamTwoPow
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Iterated wedge power of a degree-$2$ de Rham cohomology class. -/
def deRhamTwoPow (α : deRhamCohomology 𝓘(ℝ, E) X 2) :
    (m : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (2 * m)
  | 0 => deRhamCohomology.const 𝓘(ℝ, E) X 1
  | m + 1 => deRhamCohomology.wedge 𝓘(ℝ, E) X (2 * m) 2 (deRhamTwoPow α m) α
/-- The zeroth wedge power of a degree-$2$ class is the unit class. -/
@[simp] theorem deRhamTwoPow_zero (α : deRhamCohomology 𝓘(ℝ, E) X 2) :
    deRhamTwoPow α 0 = deRhamCohomology.const 𝓘(ℝ, E) X 1 := (rfl)
/-- Recursive successor formula for `deRhamTwoPow`. -/
theorem deRhamTwoPow_succ (α : deRhamCohomology 𝓘(ℝ, E) X 2) (m : ℕ) : deRhamTwoPow α (m + 1) =
    deRhamCohomology.wedge 𝓘(ℝ, E) X (2 * m) 2 (deRhamTwoPow α m) α := (rfl)
/-- Powers of a degree-$2$ element in `deRhamAlgebra` match `deRhamTwoPow`. -/
theorem of_deRhamTwoPow (α : deRhamCohomology 𝓘(ℝ, E) X 2) (m : ℕ) :
    (DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) 2 α) ^ m =
      DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) (2 * m) (deRhamTwoPow α m) := by
  induction m with
  | zero => rw [pow_zero, deRhamTwoPow_zero]; rfl
  | succ m ih => rw [pow_succ, ih, DirectSum.of_mul_of]; rfl
/-- The first wedge power of a degree-$2$ class is the class itself. -/
@[simp] theorem deRhamTwoPow_one (α : deRhamCohomology 𝓘(ℝ, E) X 2) : deRhamTwoPow α 1 = α := by
  refine DirectSum.of_injective (β := deRhamCohomology 𝓘(ℝ, E) X) 2 ?_
  change DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) (2 * 1) (deRhamTwoPow α 1) = _
  rw [← of_deRhamTwoPow, pow_one]

private theorem directSum_of_cast {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] {a b : ι} (hab : a = b) (x : M b) :
    DirectSum.of M b x = DirectSum.of M a (hab ▸ x) := by cases hab; rfl

/-- Additivity in the exponent for `deRhamTwoPow` via graded multiplication. -/
theorem deRhamTwoPow_add (α : deRhamCohomology 𝓘(ℝ, E) X 2) (m n : ℕ) :
    deRhamCohomology.wedge 𝓘(ℝ, E) X (2 * m) (2 * n) (deRhamTwoPow α m) (deRhamTwoPow α n) =
      (show 2 * m + 2 * n = 2 * (m + n) by omega) ▸ deRhamTwoPow α (m + n) := by
  apply DirectSum.of_injective (2 * m + 2 * n)
  rw [← directSum_of_cast _ (show 2 * m + 2 * n = 2 * (m + n) by omega),
    ← deRhamAlgebra.gMul_mul, ← DirectSum.of_mul_of, ← of_deRhamTwoPow, ← of_deRhamTwoPow,
    ← pow_add, of_deRhamTwoPow]
/-- Real scalar homogeneity of `deRhamTwoPow`. -/
theorem deRhamTwoPow_smul (r : ℝ) (α : deRhamCohomology 𝓘(ℝ, E) X 2) (m : ℕ) :
    deRhamTwoPow (r • α) m = r ^ m • deRhamTwoPow α m := by
  apply DirectSum.of_injective (2 * m)
  rw [← of_deRhamTwoPow, DirectSum.of_smul, smul_pow, DirectSum.of_smul, ← of_deRhamTwoPow]
end DeRhamTwoPow

/-- The degree-$N$ truncated exponential $\sum_{m=0}^N \frac{a^m}{m!}$ in a real algebra. -/
def truncatedExp (N : ℕ) {A : Type*} [Ring A] [Algebra ℝ A] (a : A) : A :=
  ∑ m ∈ Finset.range (N + 1), (m.factorial : ℝ)⁻¹ • a ^ m
/-- Definitional formula for `truncatedExp`. -/
theorem truncatedExp_def (N : ℕ) {A : Type*} [Ring A] [Algebra ℝ A] (a : A) :
    truncatedExp N a = ∑ m ∈ Finset.range (N + 1), (m.factorial : ℝ)⁻¹ • a ^ m := (rfl)
/-- The degree-$0$ truncated exponential of any element is `1`. -/
@[simp] theorem truncatedExp_zero {A : Type*} [Ring A] [Algebra ℝ A] (a : A) :
    truncatedExp 0 a = 1 := by simp [truncatedExp]
/-- The truncated exponential at `0` is `1`. -/
@[simp] theorem truncatedExp_at_zero (N : ℕ) {A : Type*} [Ring A] [Algebra ℝ A] :
    truncatedExp N (0 : A) = 1 := by rw [truncatedExp_def, Finset.sum_range_succ']; simp

private theorem sum_range_binomial_exp {A : Type*} [Ring A] [Algebra ℝ A]
    (N : ℕ) {a b : A} (hab : Commute a b) : truncatedExp N (a + b) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N),
        ((p.1.factorial : ℝ)⁻¹ • a ^ p.1) * ((p.2.factorial : ℝ)⁻¹ • b ^ p.2) := by
  rw [truncatedExp_def, Finset.sum_congr rfl fun m _ ↦ show (m.factorial : ℝ)⁻¹ • (a + b) ^ m =
      ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹ • a ^ j) *
        (((m - j).factorial : ℝ)⁻¹ • b ^ (m - j)) from by
    rw [hab.add_pow, Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat : (m.factorial : ℝ) = (m.choose j : ℝ) * j.factorial * (m - j).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjm).symm
    have hfact : (m.factorial : ℝ)⁻¹ * m.choose j =
        (j.factorial : ℝ)⁻¹ * ((m - j).factorial : ℝ)⁻¹ := by
      rw [hnat]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j)),
        Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne']
    rw [(Nat.commute_cast _ _).eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hfact,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]]
  refine (Finset.sum_sigma' _ _ _).trans (Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    (fun _ hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_sigma] at hp ⊢; omega)
    (fun _ _ _ _ h ↦ by simp only [Sigma.ext_iff, heq_eq_eq] at h; ext <;> omega)
    (fun ⟨m, j⟩ hm ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hm; exact ⟨(j, m - j),
      by simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega,
      by simp [show j + (m - j) = m by omega]⟩)
    (fun _ _ ↦ by simp only [Nat.add_sub_cancel_left])).symm

/-- Real-linear maps vanishing on monomials `a^i * b^j` with `i + j > N` split `truncatedExp`. -/
theorem linearMap_truncatedExp_add_of_vanish {A B : Type*} [Ring A] [Algebra ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (N : ℕ) {a b : A} (hab : Commute a b)
    (hvan : ∀ i j : ℕ, N < i + j → f (a ^ i * b ^ j) = 0) :
    f (truncatedExp N (a + b)) = f (truncatedExp N a * truncatedExp N b) := by
  rw [sum_range_binomial_exp N hab, truncatedExp_def, truncatedExp_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_product']
  rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p ↦ p.1 + p.2 ≤ N)]
  suffices h0 : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p ↦ ¬ p.1 + p.2 ≤ N),
      f (((p.1.factorial : ℝ)⁻¹ • a ^ p.1) * ((p.2.factorial : ℝ)⁻¹ • b ^ p.2)) = 0 by
    rw [h0, add_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul,
    hvan p.1 p.2 (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2), smul_zero, smul_zero]

/-- Multiplicativity of `truncatedExp` for commuting nilpotent elements of order `> N`. -/
theorem truncatedExp_add_of_nilpotent {A : Type*} [Ring A] [Algebra ℝ A] (N : ℕ) {a b : A}
    (hab : Commute a b) (hvan : ∀ i j : ℕ, N < i + j → a ^ i * b ^ j = 0) :
    truncatedExp N (a + b) = truncatedExp N a * truncatedExp N b :=
  linearMap_truncatedExp_add_of_vanish LinearMap.id N hab hvan

/-- Top-degree de Rham integral of `truncatedExp` splits additively when `finrank ℂ E ≤ N`. -/
theorem deRhamAlgebraTopIntegral_truncatedExp_add_two {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X] {N : ℕ}
    (hN : finrank ℂ E ≤ N) (α β : deRhamCohomology 𝓘(ℝ, E) X 2) :
    deRhamAlgebraTopIntegral E X (truncatedExp N (DirectSum.of _ 2 α + DirectSum.of _ 2 β)) =
      deRhamAlgebraTopIntegral E X
        (truncatedExp N (DirectSum.of _ 2 α) * truncatedExp N (DirectSum.of _ 2 β)) := by
  have hab : Commute (DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) 2 α)
      (DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) 2 β) := by
    rw [Commute, SemiconjBy, deRhamAlgebra.of_mul_of_comm]; norm_num
  refine linearMap_truncatedExp_add_of_vanish (deRhamAlgebraTopIntegral E X) N hab fun i j hij ↦ ?_
  rw [of_deRhamTwoPow, of_deRhamTwoPow, DirectSum.of_mul_of]
  exact deRhamAlgebraTopIntegral_of_ne E X (by omega) _
end DeRhamTopIntegral

/-! ### 2. Symplectic real/imaginary forms and Hodge bidegrees -/

section SymplecticHodge
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Real part $\mathrm{Re}(\sigma)$ of a $d$-closed holomorphic $2$-form. -/
def symplecticReClosedForm (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    closedForms 𝓘(ℝ, E) X 2 :=
  ⟨SmoothForm.mapCoeff Complex.reCLM σ.1.1,
    ((mem_complexClosedForms_iff_realPart_imaginaryPart (I := 𝓘(ℝ, E)) σ.1.1).mp
      ((mem_complexClosedForms (I := 𝓘(ℝ, E)) σ.1.1).mpr
        ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ.1.1).mp hσ))).1⟩
/-- Underlying smooth form of `symplecticReClosedForm`. -/
@[simp] theorem coe_symplecticReClosedForm (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    (symplecticReClosedForm σ hσ).1 = SmoothForm.mapCoeff Complex.reCLM σ.1.1 := (rfl)
/-- Imaginary part $\mathrm{Im}(\sigma)$ of a $d$-closed holomorphic $2$-form. -/
def symplecticImClosedForm (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    closedForms 𝓘(ℝ, E) X 2 :=
  ⟨SmoothForm.mapCoeff Complex.imCLM σ.1.1,
    ((mem_complexClosedForms_iff_realPart_imaginaryPart (I := 𝓘(ℝ, E)) σ.1.1).mp
      ((mem_complexClosedForms (I := 𝓘(ℝ, E)) σ.1.1).mpr
        ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ.1.1).mp hσ))).2⟩
/-- Underlying smooth form of `symplecticImClosedForm`. -/
@[simp] theorem coe_symplecticImClosedForm (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    (symplecticImClosedForm σ hσ).1 = SmoothForm.mapCoeff Complex.imCLM σ.1.1 := (rfl)

/-- The real class $[\sigma + \bar{\sigma}] = 2\,[\mathrm{Re}(\sigma)] \in H^2_{\mathrm{dR}}$. -/
def symplecticRealSumClass (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    deRhamCohomology 𝓘(ℝ, E) X 2 :=
  (2 : ℝ) • deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticReClosedForm σ hσ)
/-- Definitional formula for `symplecticRealSumClass`. -/
theorem symplecticRealSumClass_def (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    symplecticRealSumClass σ hσ =
      (2 : ℝ) • deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticReClosedForm σ hσ) := (rfl)
/-- Real scaling law for `symplecticRealSumClass`. -/
theorem symplecticRealSumClass_smul_real (t : ℝ) (σ : HolomorphicTwoForm E X)
    (hσ : σ.1.1.IsClosed) :
    symplecticRealSumClass ((t : ℂ) • σ) (hσ.smul (t : ℂ)) = t • symplecticRealSumClass σ hσ := by
  have hre : symplecticReClosedForm ((t : ℂ) • σ) (hσ.smul (t : ℂ)) =
      t • symplecticReClosedForm σ hσ :=
    Subtype.ext <| by ext x v; simp [coe_symplecticReClosedForm, SmoothForm.coe_mapCoeff]
  rw [symplecticRealSumClass_def, symplecticRealSumClass_def, hre, map_smul, smul_comm]

/-- The real class $[\sigma \wedge \bar{\sigma}] = [\mathrm{Re}(\sigma)]^2 +
[\mathrm{Im}(\sigma)]^2 \in H^4_{\mathrm{dR}}(X; \mathbb{R})$. -/
def symplecticWedgeConjClass (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    deRhamCohomology 𝓘(ℝ, E) X 4 :=
  deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2
      (symplecticReClosedForm σ hσ)) (deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticReClosedForm σ hσ)) +
    deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2
      (symplecticImClosedForm σ hσ)) (deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticImClosedForm σ hσ))
/-- Definitional formula for `symplecticWedgeConjClass`. -/
theorem symplecticWedgeConjClass_def (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    symplecticWedgeConjClass σ hσ = deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2
        (deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticReClosedForm σ hσ))
        (deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticReClosedForm σ hσ)) +
      deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2
        (deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticImClosedForm σ hσ))
        (deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticImClosedForm σ hσ)) := (rfl)
/-- Multiplying $\sigma$ by $z \in \mathbb{C}$ scales $[\sigma \wedge \bar{\sigma}]$ by $|z|^2$. -/
theorem symplecticWedgeConjClass_smul (z : ℂ) (σ : HolomorphicTwoForm E X)
    (hσ : σ.1.1.IsClosed) : symplecticWedgeConjClass (z • σ) (hσ.smul z) =
      Complex.normSq z • symplecticWedgeConjClass σ hσ := by
  have hre : symplecticReClosedForm (z • σ) (hσ.smul z) =
      z.re • symplecticReClosedForm σ hσ + (-z.im) • symplecticImClosedForm σ hσ :=
    Subtype.ext <| by ext x v; simp [SmoothForm.coe_mapCoeff, Complex.mul_re, sub_eq_add_neg]
  have him : symplecticImClosedForm (z • σ) (hσ.smul z) =
      z.im • symplecticReClosedForm σ hσ + z.re • symplecticImClosedForm σ hσ :=
    Subtype.ext <| by ext x v; simp [SmoothForm.coe_mapCoeff, Complex.mul_im]; ring
  let cR := deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticReClosedForm σ hσ)
  let cI := deRhamCohomology.mk 𝓘(ℝ, E) 2 (symplecticImClosedForm σ hσ)
  have hcomm : deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 cI cR =
      deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 cR cI := by
    have hc := deRhamCohomology.wedge_comm cI cR
    rw [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul] at hc
    exact eq_of_heq (Sigma.ext_iff.mp hc).2
  rw [symplecticWedgeConjClass_def, symplecticWedgeConjClass_def, hre, him]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  change _ = Complex.normSq z •
    (deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 cR cR + deRhamCohomology.wedge 𝓘(ℝ, E) X 2 2 cI cI)
  rw [hcomm, Complex.normSq_apply]; module

variable (E X) in
/-- A complex de Rham class in degree $p + q$ has **Hodge type $(p, q)$** if represented by a
$d$-closed smooth $(p, q)$-form. -/
def IsComplexDeRhamHodgeType (p q : ℕ) (c : complexDeRhamCohomology 𝓘(ℝ, E) X (p + q)) : Prop :=
  ∃ φ : (ofComplexManifold E X).typeForms (F := ℂ) p q,
    ∃ hcl : φ.1 ∈ complexClosedForms 𝓘(ℝ, E) X (p + q),
      c = complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) ⟨φ.1, hcl⟩
/-- Unfolding characterization of `IsComplexDeRhamHodgeType`. -/
@[simp, grind =] theorem isComplexDeRhamHodgeType_iff (p q : ℕ)
    (c : complexDeRhamCohomology 𝓘(ℝ, E) X (p + q)) :
    IsComplexDeRhamHodgeType E X p q c ↔
      ∃ φ : (ofComplexManifold E X).typeForms (F := ℂ) p q,
        ∃ hcl : φ.1 ∈ complexClosedForms 𝓘(ℝ, E) X (p + q),
          c = complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) ⟨φ.1, hcl⟩ := Iff.rfl
/-- The zero complex de Rham class has Hodge type $(p, q)$ for every $(p, q)$. -/
theorem isComplexDeRhamHodgeType_zero (p q : ℕ) : IsComplexDeRhamHodgeType E X p q 0 :=
  ⟨0, zero_mem _, by rw [show (⟨(0 : (ofComplexManifold E X).typeForms (F := ℂ) p q).1,
    zero_mem _⟩ : complexClosedForms 𝓘(ℝ, E) X (p + q)) = 0 from rfl, map_zero]⟩
/-- The complex de Rham class of a $d$-closed holomorphic $2$-form has Hodge type $(2, 0)$. -/
theorem isComplexDeRhamHodgeType_symplectic (σ : HolomorphicTwoForm E X) (hσ : σ.1.1.IsClosed) :
    IsComplexDeRhamHodgeType E X 2 0 (complexDeRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ.1.1, (mem_complexClosedForms (I := 𝓘(ℝ, E)) σ.1.1).mpr
        ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ.1.1).mp hσ)⟩) := ⟨σ.1, _, rfl⟩

variable (E X) in
/-- A real de Rham class in degree $p + q$ has **Hodge type $(p, q)$** if its complexification
lies in `IsComplexDeRhamHodgeType E X p q`. -/
def IsRealDeRhamHodgeType (p q : ℕ) (c : deRhamCohomology 𝓘(ℝ, E) X (p + q)) : Prop :=
  IsComplexDeRhamHodgeType E X p q (complexDeRhamCohomology.ofReal 𝓘(ℝ, E) (p + q) c)
/-- Unfolding characterization of `IsRealDeRhamHodgeType`. -/
@[simp, grind =] theorem isRealDeRhamHodgeType_iff (p q : ℕ)
    (c : deRhamCohomology 𝓘(ℝ, E) X (p + q)) : IsRealDeRhamHodgeType E X p q c ↔
      IsComplexDeRhamHodgeType E X p q (complexDeRhamCohomology.ofReal 𝓘(ℝ, E) (p + q) c) :=
  Iff.rfl
/-- The zero real de Rham class has Hodge type $(p, q)$ for every $(p, q)$. -/
theorem isRealDeRhamHodgeType_zero (p q : ℕ) : IsRealDeRhamHodgeType E X p q 0 := by
  rw [isRealDeRhamHodgeType_iff, map_zero]; exact isComplexDeRhamHodgeType_zero p q
/-- The real class $[\sigma \wedge \bar{\sigma}]$ of a $d$-closed holomorphic $2$-form has
Hodge type $(2, 2)$. -/
theorem isRealDeRhamHodgeType_symplecticWedgeConjClass (σ : HolomorphicTwoForm E X)
    (hσ : σ.1.1.IsClosed) : IsRealDeRhamHodgeType E X 2 2 (symplecticWedgeConjClass σ hσ) := by
  let μ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
  let σbar := SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) σ.1.1
  let ω₂₂ := SmoothForm.wedgeWith μ σ.1.1 σbar
  have htype_σ := ((ofComplexManifold E X).mem_typeForms 2 0 _).mp σ.1.2
  have htype_22 : ω₂₂ ∈ (ofComplexManifold E X).typeForms (F := ℂ) 2 2 :=
    ((ofComplexManifold E X).mem_typeForms 2 2 _).mpr (htype_σ.wedgeWith (fun _ _ _ ↦ by
      simp [μ, mul_assoc]) (fun _ _ _ ↦ by simp [μ, mul_left_comm])
      (htype_σ.mapCoeff_of_map_smul_conj fun _ _ ↦ by simp))
  let σr := (symplecticReClosedForm σ hσ).1; let σi := (symplecticImClosedForm σ hσ).1
  have hbarsplit : σbar = SmoothForm.mapCoeff Complex.ofRealCLM σr - Complex.I •
      SmoothForm.mapCoeff Complex.ofRealCLM σi := Subtype.ext <| funext fun _ ↦
    ContinuousAlternatingMap.ext fun _ ↦ by apply Complex.ext <;> simp [σbar, σr, σi]
  have hcommRI : SmoothForm.wedge σi σr = SmoothForm.wedge σr σi := Subtype.ext <| funext fun y ↦
    ContinuousAlternatingMap.ext fun w ↦ by
      simpa [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num] using SmoothForm.wedge_comm σi σr y w
  have hofR (α β : SmoothForm 𝓘(ℝ, E) X ℝ 2) : SmoothForm.wedgeWith μ
      (SmoothForm.mapCoeff Complex.ofRealCLM α) (SmoothForm.mapCoeff Complex.ofRealCLM β) =
      SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge α β) := by
    rw [SmoothForm.wedge_def, SmoothForm.mapCoeff_wedgeWith_mapCoeff,
      SmoothForm.mapCoeff_wedgeWith_eq_postcomp]
    exact congrArg (fun ν ↦ SmoothForm.wedgeWith ν α β) (by ext : 2; simp [μ])
  have hform : ω₂₂ = SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.wedge σr σr + SmoothForm.wedge σi σi) := by
    change SmoothForm.wedgeWith μ σ.1.1 σbar = _
    conv_lhs => rw [show σ.1.1 = SmoothForm.mapCoeff Complex.ofRealCLM σr + Complex.I •
      SmoothForm.mapCoeff Complex.ofRealCLM σi from
      (SmoothForm.ofReal_realPart_add_I_smul_ofReal_imaginaryPart σ.1.1).symm, hbarsplit]
    rw [LinearMap.map_add₂, map_sub, map_sub]
    simp only [μ, SmoothForm.wedgeWith_bilinearRestrictScalars_smul_left,
      SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add]
    rw [hofR, hofR, hofR, hofR, hcommRI, map_add]; abel
  have hcl : ω₂₂ ∈ complexClosedForms 𝓘(ℝ, E) X (2 + 2) := by
    rw [hform]; exact mapCoeff_ofRealCLM_mem_complexClosedForms (I := 𝓘(ℝ, E)) <| add_mem
      (SmoothForm.wedge_mem_closedForms (symplecticReClosedForm σ hσ).2
        (symplecticReClosedForm σ hσ).2)
      (SmoothForm.wedge_mem_closedForms (symplecticImClosedForm σ hσ).2
        (symplecticImClosedForm σ hσ).2)
  refine ⟨⟨ω₂₂, htype_22⟩, hcl, ?_⟩
  rw [symplecticWedgeConjClass_def, deRhamCohomology.wedge_mk, deRhamCohomology.wedge_mk,
    ← map_add, complexDeRhamCohomology.ofReal_mk]
  congr 1; exact Subtype.ext (by simpa [σr, σi] using hform.symm)
end SymplecticHodge

/-! ### 3. Integral singular cohomology cup powers and canonical fundamental class -/

section IntegralCohomology
section CupPowers
variable (X : Type) [TopologicalSpace X]

/-- Iterated cup power $\alpha^k \in H^{2k}(X; \mathbb{Z})$ of a degree-$2$ integral class. -/
def h2CupTopPow :
    (k : ℕ) → (TopCat.of X).integralCohomology 2 → (TopCat.of X).integralCohomology (2 * k)
  | 0, _ => (TopCat.of X).integralCohomologyOne
  | k + 1, α => (TopCat.of X).integralCup (2 * k) 2 (2 * (k + 1)) (by omega) (h2CupTopPow k α) α
/-- The zeroth cup power of a degree-$2$ integral class is `integralCohomologyOne`. -/
@[simp] theorem h2CupTopPow_zero (α : (TopCat.of X).integralCohomology 2) :
    h2CupTopPow X 0 α = (TopCat.of X).integralCohomologyOne := (rfl)
/-- Recursive successor formula for `h2CupTopPow`. -/
theorem h2CupTopPow_succ (k : ℕ) (α : (TopCat.of X).integralCohomology 2) :
    h2CupTopPow X (k + 1) α =
      (TopCat.of X).integralCup (2 * k) 2 (2 * (k + 1)) (by omega) (h2CupTopPow X k α) α := (rfl)
/-- The first cup power of a degree-$2$ integral class is the class itself. -/
@[simp] theorem h2CupTopPow_one (α : (TopCat.of X).integralCohomology 2) : h2CupTopPow X 1 α = α :=
  (TopCat.of X).integralCup_integralCohomologyOne 2 α
/-- Any positive cup power of `0` vanishes. -/
theorem h2CupTopPow_zero_of_pos {k : ℕ} (hk : 0 < k) : h2CupTopPow X k 0 = 0 := by
  cases k with | zero => contradiction | succ k => rw [h2CupTopPow_succ, map_zero]

private theorem integralCup_zsmul_left {p q n : ℕ} (h : p + q = n) (z : ℤ)
    (a : (TopCat.of X).integralCohomology p) (b : (TopCat.of X).integralCohomology q) :
    (TopCat.of X).integralCup p q n h (z • a) b = z • (TopCat.of X).integralCup p q n h a b := by
  let ev : (↥((TopCat.of X).integralCohomology q) →ₗ[ℤ]
      ↥((TopCat.of X).integralCohomology n)) →+ ↥((TopCat.of X).integralCohomology n) :=
    { toFun := fun g ↦ g b, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  rw [map_zsmul]; exact ev.map_zsmul z ((TopCat.of X).integralCup p q n h a)

/-- Integer scalar homogeneity for `h2CupTopPow`. -/
theorem h2CupTopPow_zsmul (k : ℕ) (t : ℤ) (α : (TopCat.of X).integralCohomology 2) :
    h2CupTopPow X k (t • α) = t ^ k • h2CupTopPow X k α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h2CupTopPow_succ, ih, map_zsmul, integralCup_zsmul_left, smul_smul, ← pow_succ']; rfl

/-- Degree-$2$ classes commute with all classes under `integralCup`. -/
theorem integralCup_h2CupTopPow_comm {q n : ℕ} (h1 : 2 + q = n) (h2 : q + 2 = n)
    (α : (TopCat.of X).integralCohomology 2) (b : (TopCat.of X).integralCohomology q) :
    (TopCat.of X).integralCup 2 q n h1 α b = (TopCat.of X).integralCup q 2 n h2 b α := by
  rw [(TopCat.of X).integralCup_gradedComm h2 h1 b α,
    show (-1 : ℤ) ^ (q * 2) = 1 by rw [mul_comm, pow_mul]; norm_num, one_zsmul]

private theorem h2CupTopPow_left_succ (j : ℕ) (α : (TopCat.of X).integralCohomology 2) :
    h2CupTopPow X (j + 1) α =
      (TopCat.of X).integralCup 2 (2 * j) (2 * (j + 1)) (by omega) α (h2CupTopPow X j α) :=
  (integralCup_h2CupTopPow_comm X (by omega) (by omega) α (h2CupTopPow X j α)).symm

private noncomputable def h2BinomTerm (n : ℕ) (α β : (TopCat.of X).integralCohomology 2)
    (j : Fin (n + 1)) : (TopCat.of X).integralCohomology (2 * n) :=
  (TopCat.of X).integralCup (2 * j) (2 * (n - j)) (2 * n) (by have := j.isLt; omega)
    (h2CupTopPow X j α) (h2CupTopPow X (n - j) β)

private theorem h2BinomTerm_eq {p₁ p₂ q₁ q₂ n : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h1 : 2 * p₁ + 2 * q₁ = 2 * n) (h2 : 2 * p₂ + 2 * q₂ = 2 * n)
    (α β : (TopCat.of X).integralCohomology 2) :
    (TopCat.of X).integralCup (2 * p₁) (2 * q₁) (2 * n) h1 (h2CupTopPow X p₁ α)
        (h2CupTopPow X q₁ β) = (TopCat.of X).integralCup (2 * p₂) (2 * q₂) (2 * n) h2
        (h2CupTopPow X p₂ α) (h2CupTopPow X q₂ β) := by subst hp hq; rfl

/-- Binomial expansion for `h2CupTopPow X n (α + β)`. -/
theorem h2CupTopPow_add (n : ℕ) (α β : (TopCat.of X).integralCohomology 2) :
    h2CupTopPow X n (α + β) = ∑ j : Fin (n + 1), (n.choose j : ℤ) •
      (TopCat.of X).integralCup (2 * j) (2 * (n - j)) (2 * n) (by have := j.isLt; omega)
        (h2CupTopPow X j α) (h2CupTopPow X (n - j) β) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change h2CupTopPow X n (α + β) = ∑ j : Fin (n + 1), (n.choose j : ℤ) •
      h2BinomTerm X n α β j at ih
    change _ = ∑ j : Fin (n + 2), ((n + 1).choose j : ℤ) • h2BinomTerm X (n + 1) α β j
    rw [h2CupTopPow_left_succ, ih, map_add, LinearMap.add_apply, map_sum, map_sum]
    let C := (TopCat.of X).integralCup 2 (2 * n) (2 * (n + 1)) (by omega)
    have hA : (∑ j : Fin (n + 1), C α ((n.choose j : ℤ) • h2BinomTerm X n α β j)) =
        ∑ j : Fin (n + 1), (n.choose j : ℤ) • h2BinomTerm X (n + 1) α β j.succ :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj := j.isLt
        rw [map_zsmul, h2BinomTerm, h2BinomTerm, ← (TopCat.of X).integralCup_assoc
          (m := 2 * (↑j + 1)) (by omega) (by omega) (by omega) (by omega), ← h2CupTopPow_left_succ]
        exact congrArg _
          (by simp only [Fin.val_succ]; exact h2BinomTerm_eq X rfl (by omega) _ _ α β)
    have hB : (∑ j : Fin (n + 1), C β ((n.choose j : ℤ) • h2BinomTerm X n α β j)) =
        ∑ j : Fin (n + 1), (n.choose j : ℤ) • h2BinomTerm X (n + 1) α β j.castSucc :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        rw [map_zsmul, h2BinomTerm, h2BinomTerm, ← (TopCat.of X).integralCup_assoc
          (m := 2 * (↑j + 1)) (by omega) (by omega) (by omega) (by omega),
          integralCup_h2CupTopPow_comm X (by omega) (by omega) β (h2CupTopPow X j α),
          (TopCat.of X).integralCup_assoc (m' := 2 * (n - ↑j + 1)) (by omega) (by omega) (by omega)
            (by omega), integralCup_h2CupTopPow_comm X (by omega) (by omega) β _,
          ← h2CupTopPow_succ]
        exact congrArg _
          (by simp only [Fin.val_castSucc]; exact h2BinomTerm_eq X rfl (by omega) _ _ α β)
    have hS1 : ∑ j : Fin (n + 1), (n.choose j : ℤ) • h2BinomTerm X (n + 1) α β j.succ =
        ∑ j : Fin (n + 2), (if j = 0 then (0 : ℤ) else (n.choose (j - 1) : ℤ)) •
          h2BinomTerm X (n + 1) α β j := by symm; rw [Fin.sum_univ_succ]; simp
    have hS2 : ∑ j : Fin (n + 1), (n.choose j : ℤ) • h2BinomTerm X (n + 1) α β j.castSucc =
        ∑ j : Fin (n + 2), (n.choose j : ℤ) • h2BinomTerm X (n + 1) α β j := by
      symm; rw [Fin.sum_univ_castSucc, Fin.val_last,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
    change (∑ j : Fin (n + 1), C α ((n.choose j : ℤ) • h2BinomTerm X n α β j)) +
        ∑ j : Fin (n + 1), C β ((n.choose j : ℤ) • h2BinomTerm X n α β j) = _
    rw [hA, hB, hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← add_zsmul]
    cases j using Fin.cases with | zero => simp | succ j =>
      simp [Fin.succ_ne_zero, Nat.choose_succ_succ', Nat.cast_add]
end CupPowers

section RealRechart
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def rechartRealModelEquiv
    (e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E))) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * finrank ℂ E)) :=
  (e.restrictScalars' ℝ).trans
    (complexEuclideanRealLinearIsometryEquiv (finrank ℂ E)).toContinuousLinearEquiv
@[instance_reducible]
private def realEuclideanChartedSpace [TopologicalSpace X] [ChartedSpace E X]
    (e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E))) :
    ChartedSpace (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) X :=
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) E :=
    (rechartRealModelEquiv e).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  ChartedSpace.comp (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) E X
private theorem realEuclidean_isManifold [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] (e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E))) :
    @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) _ _
      (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) _
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) ∞ X _
      (realEuclideanChartedSpace (X := X) e) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) E :=
    (rechartRealModelEquiv e).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  have _ : IsManifold 𝓘(ℝ, E) ∞ X := IsManifold.restrictScalars ℝ (by assumption)
  exact (rechartRealModelEquiv e).toDiffeomorph.isManifold_chartedSpaceComp X

private theorem realEuclidean_hasGroupoid_orientation [FiniteDimensional ℂ E] [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E))) :
    @HasGroupoid (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) _ X _
      (realEuclideanChartedSpace (X := X) e)
      (orientationPreservingGroupoid 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * finrank ℂ E)))) := by
  let Eℝ := EuclideanSpace ℝ (Fin (2 * finrank ℂ E))
  let φ := rechartRealModelEquiv e; let φ₀ := φ.toHomeomorph.toOpenPartialHomeomorph
  let _ : ChartedSpace Eℝ E := φ₀.singletonChartedSpace (by dsimp [φ₀]; simp)
  let _ : ChartedSpace Eℝ X := ChartedSpace.comp Eℝ E X
  refine { compatible := ?_ }; rintro _ _ ⟨c₁, hc₁, ψ₁, hψ₁, rfl⟩ ⟨c₂, hc₂, ψ₂, hψ₂, rfl⟩
  obtain rfl := OpenPartialHomeomorph.singletonChartedSpace_mem_atlas_eq _ _ ψ₁ hψ₁
  obtain rfl := OpenPartialHomeomorph.singletonChartedSpace_mem_atlas_eq _ _ ψ₂ hψ₂
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc c₁.symm]
  have h12 : c₁.symm ≫ₕ c₂ ∈ contDiffGroupoid ∞ 𝓘(ℂ, E) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℂ, E)) hc₁ hc₂
  have horig (f : OpenPartialHomeomorph E E) (hf : f ∈ contDiffGroupoid ∞ 𝓘(ℂ, E)) :
      OrientationPreservingOn 𝓘(ℝ, Eℝ) (φ₀.symm ≫ₕ (f ≫ₕ φ₀))
        (φ₀.symm ≫ₕ (f ≫ₕ φ₀)).source := by
    have hfor := (mem_orientationPreservingGroupoid_iff.mp
      (contDiffGroupoid_complex_le_orientationPreservingGroupoid ∞ hf)).1
    rw [orientationPreservingOn_iff] at hfor ⊢
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, range_id, fderivWithin_univ, differentiableWithinAt_univ, id_eq] at hfor ⊢
    intro y hy; obtain ⟨hf_diff, hdet_pos⟩ := hfor (φ.symm y)
      (by simpa [φ₀, OpenPartialHomeomorph.trans_source] using hy)
    have hderiv : HasFDerivAt (φ₀.symm ≫ₕ (f ≫ₕ φ₀)) ((φ : E →L[ℝ] Eℝ).comp
        ((fderiv ℝ f (φ.symm y)).comp (φ.symm : Eℝ →L[ℝ] E))) y := (φ.hasFDerivAt.comp y
      (hf_diff.hasFDerivAt.comp y φ.symm.hasFDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine ⟨hderiv.differentiableAt, ?_⟩; rw [hderiv.fderiv]
    exact (LinearMap.det_conj (fderiv ℝ f (φ.symm y) : E →ₗ[ℝ] E) φ.toLinearEquiv).symm ▸ hdet_pos
  refine mem_orientationPreservingGroupoid_iff.mpr ⟨horig (c₁.symm ≫ₕ c₂) h12, ?_⟩
  rw [← OpenPartialHomeomorph.symm_source, show (φ₀.symm ≫ₕ ((c₁.symm ≫ₕ c₂) ≫ₕ φ₀)).symm =
    φ₀.symm ≫ₕ ((c₁.symm ≫ₕ c₂).symm ≫ₕ φ₀) by
      simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]]
  exact horig (c₁.symm ≫ₕ c₂).symm ((contDiffGroupoid ∞ 𝓘(ℂ, E)).symm h12)
end RealRechart

private noncomputable def stdRealEuclideanOrientation (d : ℕ) :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (2 * d))) (Fin (2 * d)) :=
  _root_.Orientation.reindex ℝ _ (finCongr (by simp))
    (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).toBasis.orientation
private theorem finrank_realEuclidean {d : ℕ} (hd : 0 < d) :
    finrank ℝ (EuclideanSpace ℝ (Fin (2 * d))) = 2 * d - 1 + 1 := by
  rw [finrank_euclideanSpace_fin]; omega

section SmoothCharted
variable (X : Type) [TopologicalSpace X] (d : ℕ)
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))) ∞ X]
  [HasGroupoid X (orientationPreservingGroupoid 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))))]
  [T2Space X] (hd : 0 < d)
private noncomputable def hoOfCharted :
    HomologicalOrientation X (EuclideanSpace ℝ (Fin (2 * d))) (2 * d - 1 + 1) :=
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))) 1 X :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  (Manifold.Orientation.mk (Manifold.OrientationLift.ofHasGroupoid
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d)))) (M := X)
    (stdRealEuclideanOrientation d) (by simp)) |>.reindex (finCongr (by omega)))
    |>.toHomologicalOrientation (finrank_realEuclidean hd)
private theorem hoOfCharted_apply (x : X) : hoOfCharted X d hd x =
    (chartAt (EuclideanSpace ℝ (Fin (2 * d))) x).localOrientationOfOrientedChart
      (mem_chart_source _ x) (_root_.Orientation.reindex ℝ _ (finCongr (by omega))
        (stdRealEuclideanOrientation d)) (finrank_realEuclidean hd) := by
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d))) 1 X :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  rw [hoOfCharted, Manifold.Orientation.toHomologicalOrientation_apply,
    localOrientationOfManifoldOrientation_eq]
  congr 1; rw [Manifold.Orientation.orientationAt_reindex, Manifold.Orientation.orientationAt_mk,
    Manifold.OrientationLift.orientationAt_ofHasGroupoid]; rfl
private noncomputable def evalFundOfCharted [CompactSpace X] {k : ℕ} (hk : k = 2 * d - 1 + 1) :
    (TopCat.of X).integralCohomology k →ₗ[ℤ] ℤ := by
  subst hk; exact (hoOfCharted X d hd).evalFundamentalClass (finrank_realEuclidean hd)
    (ModuleCat.of ℤ ℤ) (ContinuousMap.id X)
private theorem evalFundOfCharted_apply [CompactSpace X] {k : ℕ} (hk : k = 2 * d - 1 + 1)
    (c : (TopCat.of X).integralCohomology k) : evalFundOfCharted X d hd hk c =
      ((TopCat.of X).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ)
        ℤ (2 * d - 1 + 1) (hk ▸ c)).hom
        ((hoOfCharted X d hd).fundamentalClass (finrank_realEuclidean hd)) := by
  subst hk; exact ((hoOfCharted X d hd).evalFundamentalClass_apply _ (ModuleCat.of ℤ ℤ)
    (ContinuousMap.id X) c).trans (by rw [HomologicalOrientation.mapFundamentalClass_id])
end SmoothCharted

section EvalOfEquiv
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- Top-degree integral fundamental class evaluation induced by `e : E ≃L[ℂ] ℂ^d`. -/
def evalFundamentalIntClassOfEquiv (hE : 0 < finrank ℂ E)
    (e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E))) :
    (TopCat.of X).integralCohomology (2 * finrank ℂ E) →ₗ[ℤ] ℤ :=
  let : ChartedSpace (EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) X :=
    realEuclideanChartedSpace (X := X) e
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * finrank ℂ E))) ∞ X :=
    realEuclidean_isManifold (X := X) e
  have : HasGroupoid X (orientationPreservingGroupoid
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * finrank ℂ E)))) :=
    realEuclidean_hasGroupoid_orientation (X := X) e
  evalFundOfCharted X (finrank ℂ E) hE (by omega)

private theorem evalFundamentalIntClassOfEquiv_eq (hE : 0 < finrank ℂ E)
    (e₁ e₂ : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E))) :
    evalFundamentalIntClassOfEquiv (X := X) hE e₁ =
      evalFundamentalIntClassOfEquiv (X := X) hE e₂ := by
  let d := finrank ℂ E; let m := 2 * d - 1; have hm : m + 1 = 2 * d := by omega
  let Eℝ := EuclideanSpace ℝ (Fin (2 * d)); have hE' : finrank ℝ Eℝ = m + 1 := by simp [Eℝ, hm]
  let oModel := _root_.Orientation.reindex ℝ Eℝ (finCongr hm.symm) (stdRealEuclideanOrientation d)
  let C₁ := realEuclideanChartedSpace (X := X) e₁; let C₂ := realEuclideanChartedSpace (X := X) e₂
  let M₁ := realEuclidean_isManifold (X := X) e₁; let M₂ := realEuclidean_isManifold (X := X) e₂
  let G₁ := realEuclidean_hasGroupoid_orientation (X := X) e₁
  let G₂ := realEuclidean_hasGroupoid_orientation (X := X) e₂
  let ho₁ := @hoOfCharted X _ d C₁ M₁ G₁ _ hE; let ho₂ := @hoOfCharted X _ d C₂ M₂ G₂ _ hE
  have hloc : ∀ x : X, (ho₁ x).val = (ho₂ x).val := fun x ↦ by
    let χ₁ := C₁.chartAt x; let χ₂ := C₂.chartAt x
    let φ₁ := rechartRealModelEquiv e₁; let φ₂ := rechartRealModelEquiv e₂
    let L : Eℝ →L[ℝ] Eℝ := (φ₂ : E →L[ℝ] Eℝ).comp (φ₁.symm : Eℝ →L[ℝ] E)
    have hev : (χ₂ ∘ χ₁.symm) =ᶠ[𝓝 (χ₁ x)] L := by
      filter_upwards [χ₁.open_target.mem_nhds (χ₁.map_source (C₁.mem_chart_source x))] with y hy
      have hyE : φ₁.symm y ∈ (chartAt E x).target := by
        change y ∈ ((chartAt E x).trans (φ₁.toHomeomorph.toOpenPartialHomeomorph)).target at hy
        rw [OpenPartialHomeomorph.trans_target] at hy; exact hy.2
      exact congrArg φ₂ ((chartAt E x).right_inv hyE)
    have hdet_pos : 0 < L.det := by
      let C := (complexEuclideanRealLinearIsometryEquiv d).toContinuousLinearEquiv
      let e₁₂ : EuclideanSpace ℂ (Fin d) ≃L[ℂ] EuclideanSpace ℂ (Fin d) := e₁.symm.trans e₂
      have hL_eq : (L : Eℝ →ₗ[ℝ] Eℝ) = C.toLinearEquiv.toLinearMap ∘ₗ
          ((e₁₂.toLinearEquiv.restrictScalars ℝ).toLinearMap ∘ₗ C.toLinearEquiv.symm.toLinearMap) :=
        by ext v; simp [L, φ₁, φ₂, rechartRealModelEquiv, e₁₂, C, d]
      rw [ContinuousLinearMap.det, hL_eq, LinearMap.det_conj _ C.toLinearEquiv]
      exact e₁₂.toLinearEquiv.det_restrictScalars_pos
    have hchg := OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_sign_det_smul
      oModel hE' χ₁ χ₂ (C₁.mem_chart_source x) (C₂.mem_chart_source x)
      (L.hasFDerivAt.congr_of_eventuallyEq hev) hdet_pos.ne'
    rw [sign_pos hdet_pos, SignType.coe_one, one_zsmul] at hchg
    rw [@hoOfCharted_apply X _ d C₁ M₁ G₁ _ hE x, @hoOfCharted_apply X _ d C₂ M₂ G₂ _ hE x, hchg]
  let γ₁ := @HomologicalOrientation.fundamentalClass X Eℝ _ _ _ _ _ C₁ _ ho₁
    (finrank_realEuclidean hE) _
  have hfund : γ₁ = @HomologicalOrientation.fundamentalClass X Eℝ _ _ _ _ _ C₂ _ ho₂
      (finrank_realEuclidean hE) _ := @HomologicalOrientation.eq_fundamentalClass X Eℝ _ _ _ _ _
    C₂ _ ho₂ (finrank_realEuclidean hE) _ (γ := γ₁) fun x ↦
      (@HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass X Eℝ
        _ _ _ _ _ C₁ _ ho₁ (finrank_realEuclidean hE) _ x).trans (hloc x)
  ext c; rw [show evalFundamentalIntClassOfEquiv (X := X) hE e₁ c =
    @evalFundOfCharted X _ d C₁ M₁ G₁ _ hE _ (2 * d) (by omega) c from rfl,
    show evalFundamentalIntClassOfEquiv (X := X) hE e₂ c =
    @evalFundOfCharted X _ d C₂ M₂ G₂ _ hE _ (2 * d) (by omega) c from rfl,
    @evalFundOfCharted_apply X _ d C₁ M₁ G₁ _ hE _ (2 * d) (by omega) c,
    @evalFundOfCharted_apply X _ d C₂ M₂ G₂ _ hE _ (2 * d) (by omega) c, ← hfund]
end EvalOfEquiv

section IntersectionNumbers
variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- Canonical evaluation $H^{2d}(X; \mathbb{Z}) \to \mathbb{Z}$ on the fundamental class of
`X`, without an ambient inner-product assumption. -/
def evalFundamentalIntClass (hE : 0 < finrank ℂ E) :
    (TopCat.of X).integralCohomology (2 * finrank ℂ E) →ₗ[ℤ] ℤ :=
  evalFundamentalIntClassOfEquiv hE
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by simp : finrank ℂ E = finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℂ E))))).some
/-- Evaluation on the integral fundamental class is independent of the choice of `ℂ^d` model. -/
theorem evalFundamentalIntClass_eq_of_equiv (hE : 0 < finrank ℂ E)
    (e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ E))) :
    evalFundamentalIntClass E X hE = evalFundamentalIntClassOfEquiv hE e :=
  evalFundamentalIntClassOfEquiv_eq hE _ e
/-- The top intersection number $\int_X \alpha^d \in \mathbb{Z}$ of $\alpha \in
H^2(X; \mathbb{Z})$. -/
def integralH2TopPow (hE : 0 < finrank ℂ E) (α : (TopCat.of X).integralCohomology 2) : ℤ :=
  evalFundamentalIntClass E X hE (h2CupTopPow X (finrank ℂ E) α)
/-- Definitional formula for `integralH2TopPow`. -/
theorem integralH2TopPow_def (hE : 0 < finrank ℂ E) (α : (TopCat.of X).integralCohomology 2) :
    integralH2TopPow E X hE α =
      evalFundamentalIntClass E X hE (h2CupTopPow X (finrank ℂ E) α) := (rfl)
/-- The top intersection number of `0` vanishes. -/
@[simp] theorem integralH2TopPow_zero (hE : 0 < finrank ℂ E) : integralH2TopPow E X hE 0 = 0 := by
  rw [integralH2TopPow_def, h2CupTopPow_zero_of_pos X hE, map_zero]
/-- Scaling homogeneity for `integralH2TopPow`. -/
theorem integralH2TopPow_zsmul (hE : 0 < finrank ℂ E) (t : ℤ)
    (α : (TopCat.of X).integralCohomology 2) :
    integralH2TopPow E X hE (t • α) = t ^ finrank ℂ E * integralH2TopPow E X hE α := by
  rw [integralH2TopPow_def, integralH2TopPow_def, h2CupTopPow_zsmul, map_zsmul, smul_eq_mul]
/-- Mixed intersection number $\int_X \alpha^a \smile \beta^b \in \mathbb{Z}$ for $a + b = d$. -/
def integralH2CupProd (hE : 0 < finrank ℂ E) {a b : ℕ} (hab : a + b = finrank ℂ E)
    (α β : (TopCat.of X).integralCohomology 2) : ℤ := evalFundamentalIntClass E X hE
  ((TopCat.of X).integralCup (2 * a) (2 * b) (2 * finrank ℂ E) (by omega)
    (h2CupTopPow X a α) (h2CupTopPow X b β))
/-- Definitional formula for `integralH2CupProd`. -/
theorem integralH2CupProd_def (hE : 0 < finrank ℂ E) {a b : ℕ} (hab : a + b = finrank ℂ E)
    (α β : (TopCat.of X).integralCohomology 2) : integralH2CupProd E X hE hab α β =
      evalFundamentalIntClass E X hE ((TopCat.of X).integralCup (2 * a) (2 * b) (2 * finrank ℂ E)
        (by omega) (h2CupTopPow X a α) (h2CupTopPow X b β)) := (rfl)
/-- Binomial expansion for $\int_X (t\,\alpha + \beta)^d$ in terms of mixed intersections. -/
theorem integralH2TopPow_zsmul_add (hE : 0 < finrank ℂ E) (t : ℤ)
    (α β : (TopCat.of X).integralCohomology 2) : integralH2TopPow E X hE (t • α + β) =
      ∑ j : Fin (finrank ℂ E + 1), ((finrank ℂ E).choose j : ℤ) * t ^ (j : ℕ) *
        integralH2CupProd E X hE (show (j : ℕ) + (finrank ℂ E - j) = finrank ℂ E by
          have := j.isLt; omega) α β := by
  rw [integralH2TopPow_def, h2CupTopPow_add, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, h2CupTopPow_zsmul, integralCup_zsmul_left, map_zsmul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, integralH2CupProd_def]
end IntersectionNumbers
end IntegralCohomology

/-! ### 4. Line bundle Chern two-forms and holomorphic Euler characteristic -/

section LineBundleChern
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- The real Chern curvature $2$-form $\frac{1}{2\pi}\mathrm{Re}(i\,\Theta(L, h))$ of a
Hermitian holomorphic line bundle $(L, h)$ as a $d$-closed real $2$-form. -/
def lineBundleChernTwoForm {L : HolomorphicLineBundle E X} (h : HermitianLineMetric L) :
    closedForms 𝓘(ℝ, E) X 2 :=
  ⟨SmoothForm.mapCoeff Complex.reCLM ((Complex.I / (2 * Real.pi : ℂ)) • (chernCurvature h).1),
    ((mem_complexClosedForms_iff_realPart_imaginaryPart (I := 𝓘(ℝ, E)) _).mp
      ((complexClosedForms 𝓘(ℝ, E) X 2).smul_mem _
        ((mem_complexClosedForms (I := 𝓘(ℝ, E)) (chernCurvature h).1).mpr
          (chernCurvature_closed h)))).1⟩
/-- Underlying smooth form of `lineBundleChernTwoForm`. -/
@[simp] theorem coe_lineBundleChernTwoForm {L : HolomorphicLineBundle E X}
    (h : HermitianLineMetric L) : (lineBundleChernTwoForm h).1 = SmoothForm.mapCoeff Complex.reCLM
      ((Complex.I / (2 * Real.pi : ℂ)) • (chernCurvature h).1) := (rfl)
/-- Real de Rham Chern class $c_1^{\mathrm{dR}}(L, h) \in H^2_{\mathrm{dR}}(X; \mathbb{R})$. -/
def lineBundleChernDR {L : HolomorphicLineBundle E X} (h : HermitianLineMetric L) :
    deRhamCohomology 𝓘(ℝ, E) X 2 := deRhamCohomology.mk 𝓘(ℝ, E) 2 (lineBundleChernTwoForm h)
/-- Definitional formula for `lineBundleChernDR`. -/
theorem lineBundleChernDR_def {L : HolomorphicLineBundle E X} (h : HermitianLineMetric L) :
    lineBundleChernDR h = deRhamCohomology.mk 𝓘(ℝ, E) 2 (lineBundleChernTwoForm h) := (rfl)
/-- The de Rham Chern class of the trivial Hermitian metric vanishes. -/
@[simp] theorem lineBundleChernDR_trivial :
    lineBundleChernDR (HermitianLineMetric.trivial E X) = 0 := by
  rw [lineBundleChernDR_def, show lineBundleChernTwoForm (HermitianLineMetric.trivial E X) = 0 from
    Subtype.ext <| by ext x v; simp [coe_lineBundleChernTwoForm, chernCurvature_trivial], map_zero]
/-- The de Rham Chern class of the dual Hermitian metric is the negation. -/
@[simp] theorem lineBundleChernDR_dual {L : HolomorphicLineBundle E X}
    (h : HermitianLineMetric L) : lineBundleChernDR h.dual = -lineBundleChernDR h := by
  rw [lineBundleChernDR_def, lineBundleChernDR_def, ← map_neg]
  congr 1; exact Subtype.ext <| by ext x v; simp [coe_lineBundleChernTwoForm, chernCurvature_dual]
/-- Additivity of the de Rham Chern class under tensor products of Hermitian line bundles. -/
theorem lineBundleChernDR_tensor {L₁ L₂ : HolomorphicLineBundle E X}
    (h₁ : HermitianLineMetric L₁) (h₂ : HermitianLineMetric L₂) :
    lineBundleChernDR (h₁.tensor h₂) = lineBundleChernDR h₁ + lineBundleChernDR h₂ := by
  rw [lineBundleChernDR_def, lineBundleChernDR_def, lineBundleChernDR_def, ← map_add]
  congr 1; exact Subtype.ext <| by
    ext x v; simp [coe_lineBundleChernTwoForm, chernCurvature_tensor, smul_add, map_add]
/-- Scaling law for the de Rham Chern class under tensor powers. -/
theorem lineBundleChernDR_npow {L : HolomorphicLineBundle E X} (h : HermitianLineMetric L)
    (m : ℕ) : lineBundleChernDR (h.npow m) = (m : ℝ) • lineBundleChernDR h := by
  rw [lineBundleChernDR_def, lineBundleChernDR_def, ← map_smul]
  congr 1; exact Subtype.ext <| by
    ext x v; simp [coe_lineBundleChernTwoForm, chernCurvature_npow, SmoothForm.coe_mapCoeff]; ring

variable (E X) in
/-- Holomorphic Euler characteristic $\chi(X, L) = \sum_{q=0}^{\dim_{\mathbb{C}} E} (-1)^q
\dim_{\mathbb{C}} H^{0, q}_{\bar{\partial}}(X, L)$ of a holomorphic line bundle `L`. -/
def holomorphicLineBundleEulerChar (L : HolomorphicLineBundle E X) : ℤ :=
  ∑ q ∈ Finset.range (finrank ℂ E + 1),
    (-1 : ℤ) ^ q * (finrank ℂ (dolbeaultBundleCohomology L 0 q) : ℤ)
/-- Definitional formula for `holomorphicLineBundleEulerChar`. -/
theorem holomorphicLineBundleEulerChar_def (L : HolomorphicLineBundle E X) :
    holomorphicLineBundleEulerChar E X L = ∑ q ∈ Finset.range (finrank ℂ E + 1),
      (-1 : ℤ) ^ q * (finrank ℂ (dolbeaultBundleCohomology L 0 q) : ℤ) := (rfl)
/-- The holomorphic Euler characteristic of the trivial holomorphic line bundle equals
`holomorphicEulerChar E X ℂ`. -/
theorem holomorphicLineBundleEulerChar_trivial :
    holomorphicLineBundleEulerChar E X (HolomorphicLineBundle.trivial E X) =
      holomorphicEulerChar E X ℂ := by
  rw [holomorphicLineBundleEulerChar_def, holomorphicEulerChar_def, dolbeaultEulerChar_def]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [(dolbeaultBundleCohomologyTrivialEquiv E X 0 q).finrank_eq]
end LineBundleChern

end ComplexManifold
