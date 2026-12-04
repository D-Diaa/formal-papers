module

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.BoundaryAlgebra

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Multivariate Poisson Integrals and Rudin's Characterization of RP-Measures

This module develops the Poisson integral and real-part (pluriharmonic) Borel measure theory on the
distinguished boundary polytorus $\mathbb{T}^n = \mathrm{Fin}\,n \to \mathrm{Circle}$ of the unit
polydisc $\mathbb{D}^n = B_{\mathbb{C}^n}(0, 1)$:
* the multivariate Poisson kernel `PaperLib.PolydiscBoundary.polydiscPoissonKernel`, mixed and
  unmixed multi-index
  predicates `PaperLib.PolydiscBoundary.IsMixedMultiIndex` and
`PaperLib.PolydiscBoundary.IsUnmixedMultiIndex`, and the involutive
  last-coordinate conjugation isometry `PaperLib.PolydiscBoundary.polytorusLastConj`;
* the Poisson integral `PaperLib.PolydiscBoundary.polydiscPoissonIntegral` of signed Borel measures,
  the
  Fourier--Stieltjes coefficient `PaperLib.PolydiscBoundary.polytorusFourierCoeff`, real-part
measures
  `PaperLib.PolydiscBoundary.IsRPMeasure` and `PaperLib.PolydiscBoundary.IsPosRPMeasure`, and signed
annihilating measures
  `PaperLib.PolydiscBoundary.IsSignedAnnihilatingMeasure`;
* Rudin's Fourier--Stieltjes characterization of RP-measures by vanishing of all mixed-sign modes,
  its explicit two-variable specialization, the last-coordinate conjugation correspondence into
  $A_{\vec{0}}(\mathbb{T}^n)^\perp$ for $n \ge 2$ (an equivalence for $n = 2$), and the $n = 1$
  sharpness witness $\delta_1$.

## Main declarations

* `PaperLib.PolydiscBoundary.polydiscPoissonKernel`,
  `PaperLib.PolydiscBoundary.polydiscPoissonKernel_pos`,
  `PaperLib.PolydiscBoundary.continuous_polydiscPoissonKernel`,
`PaperLib.PolydiscBoundary.IsMixedMultiIndex`,
  `PaperLib.PolydiscBoundary.IsUnmixedMultiIndex`,
`PaperLib.PolydiscBoundary.not_isMixedMultiIndex_iff`,
  `PaperLib.PolydiscBoundary.not_isUnmixedMultiIndex_iff`,
`PaperLib.PolydiscBoundary.polytorusLastConj`.
* `PaperLib.PolydiscBoundary.polydiscPoissonIntegral`,
  `PaperLib.PolydiscBoundary.polydiscPoissonIntegral_toSignedMeasure`,
  `PaperLib.PolydiscBoundary.polytorusFourierCoeff`, `PaperLib.PolydiscBoundary.IsRPMeasure`,
  `PaperLib.PolydiscBoundary.IsPosRPMeasure`,
`PaperLib.PolydiscBoundary.IsSignedAnnihilatingMeasure`.
* `PaperLib.PolydiscBoundary.polytorusFourierCoeff_neg_scalarMeasureOfReal`,
  `PaperLib.PolydiscBoundary.isRPMeasure_iff_forall_isMixedMultiIndex`,
  `PaperLib.PolydiscBoundary.isPosRPMeasure_iff_forall_isMixedMultiIndex`,
  `PaperLib.PolydiscBoundary.isRPMeasure_two_iff`,
`PaperLib.PolydiscBoundary.isRPMeasure_two_iff_integral`,
  `PaperLib.PolydiscBoundary.isPosRPMeasure_two_iff`.
* `PaperLib.PolydiscBoundary.variation_map_polytorusLastConj`,
  `PaperLib.PolydiscBoundary.toSignedMeasure_map_polytorusLastConj`,
  `PaperLib.PolydiscBoundary.isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure`,
  `PaperLib.PolydiscBoundary.isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure`,
  `PaperLib.PolydiscBoundary.isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map`,
  `PaperLib.PolydiscBoundary.isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map`,
  `PaperLib.PolydiscBoundary.isRPMeasure_one`, `PaperLib.PolydiscBoundary.isPosRPMeasure_dirac_one`,
  `PaperLib.PolydiscBoundary.not_isPosAnnihilatingMeasure_map_polytorusLastConj_dirac_one`.

## References

* W. Rudin, *Function Theory in Polydisks*, W. A. Benjamin, New York, 1969, Theorem 2.4.1.
* W. Rudin, *Function Theory in the Unit Ball of C^n*, Springer-Verlag, New York, 1980,
  doi:10.1007/978-1-4613-8098-6.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.PolydiscBoundary

open Complex

/-! ### Multivariate Poisson Kernel, Multi-Index Cones, and Last-Coordinate Conjugation -/

section PoissonKernelAndCones

/-- The multivariate Poisson kernel
$P_n(z, \zeta) = \prod_{j=1}^n \frac{1 - |z_j|^2}{|\zeta_j - z_j|^2}$ for $z \in \mathbb{C}^n$ and
$\zeta \in \mathbb{T}^n$. -/
@[expose] def polydiscPoissonKernel {n : ℕ} (z : Fin n → ℂ) (ζ : Fin n → Circle) : ℝ :=
  ∏ j : Fin n, (1 - ‖z j‖ ^ 2) / ‖(ζ j : ℂ) - z j‖ ^ 2

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.polydiscPoissonKernel`. -/
lemma polydiscPoissonKernel_def {n : ℕ} (z : Fin n → ℂ) :
    polydiscPoissonKernel z =
      fun ζ : Fin n → Circle ↦ ∏ j : Fin n, (1 - ‖z j‖ ^ 2) / ‖(ζ j : ℂ) - z j‖ ^ 2 := rfl

/-- Evaluation of `PaperLib.PolydiscBoundary.polydiscPoissonKernel`. -/
@[simp, grind =] lemma polydiscPoissonKernel_apply {n : ℕ} (z : Fin n → ℂ) (ζ : Fin n → Circle) :
    polydiscPoissonKernel z ζ = ∏ j : Fin n, (1 - ‖z j‖ ^ 2) / ‖(ζ j : ℂ) - z j‖ ^ 2 := rfl

/-- At the origin $z = 0 \in \mathbb{D}^n$, the polydisc Poisson kernel evaluates identically to
$1$. -/
theorem polydiscPoissonKernel_zero {n : ℕ} (ζ : Fin n → Circle) :
    polydiscPoissonKernel (0 : Fin n → ℂ) ζ = 1 := by simp

private lemma norm_coord_lt_one_of_mem_ball {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) (j : Fin n) : ‖z j‖ < 1 :=
  (norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.mp hz)

private lemma coe_sub_coord_ne_zero_of_mem_ball {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) (ζ : Fin n → Circle) (j : Fin n) :
    (ζ j : ℂ) - z j ≠ 0 := fun h ↦ by
  have hnorm : (1 : ℝ) = ‖z j‖ := by rw [← Circle.norm_coe (ζ j), sub_eq_zero.mp h]
  linarith [norm_coord_lt_one_of_mem_ball hz j]

/-- For every $z \in \mathbb{D}^n$ and $\zeta \in \mathbb{T}^n$, the polydisc Poisson kernel is
strictly positive. -/
theorem polydiscPoissonKernel_pos {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) (ζ : Fin n → Circle) :
    0 < polydiscPoissonKernel z ζ := by
  rw [polydiscPoissonKernel_apply]
  refine Finset.prod_pos fun j _ ↦ div_pos ?_
    (pow_pos (norm_pos_iff.mpr (coe_sub_coord_ne_zero_of_mem_ball hz ζ j)) 2)
  have hlt := norm_coord_lt_one_of_mem_ball hz j
  nlinarith [norm_nonneg (z j)]

/-- For every $z \in \mathbb{D}^n$, the boundary Poisson kernel $\zeta \mapsto P_n(z, \zeta)$ is
continuous on $\mathbb{T}^n$. -/
@[fun_prop]
theorem continuous_polydiscPoissonKernel {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    Continuous (polydiscPoissonKernel z) := by
  have hf (j : Fin n) :
      Continuous fun ζ : Fin n → Circle ↦ (1 - ‖z j‖ ^ 2) / ‖(ζ j : ℂ) - z j‖ ^ 2 :=
    continuous_const.div (by fun_prop) fun ζ ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (coe_sub_coord_ne_zero_of_mem_ball hz ζ j))
  rw [polydiscPoissonKernel_def]
  fun_prop

/-- A multi-index $k \in \mathbb{Z}^n$ is mixed if it has both a strictly positive coordinate and a
strictly negative coordinate. -/
@[expose] def IsMixedMultiIndex {n : ℕ} (k : Fin n → ℤ) : Prop :=
  (∃ i, 0 < k i) ∧ (∃ j, k j < 0)

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.IsMixedMultiIndex`. -/
lemma isMixedMultiIndex_def {n : ℕ} (k : Fin n → ℤ) :
    IsMixedMultiIndex k = ((∃ i, 0 < k i) ∧ (∃ j, k j < 0)) := rfl

/-- Equivalence characterization of `PaperLib.PolydiscBoundary.IsMixedMultiIndex`. -/
@[grind =] lemma isMixedMultiIndex_iff {n : ℕ} {k : Fin n → ℤ} :
    IsMixedMultiIndex k ↔ (∃ i, 0 < k i) ∧ (∃ j, k j < 0) := Iff.rfl

/-- A multi-index $k \in \mathbb{Z}^n$ is unmixed if either all coordinates are nonnegative or all
coordinates are nonpositive. -/
@[expose] def IsUnmixedMultiIndex {n : ℕ} (k : Fin n → ℤ) : Prop :=
  (∀ i, 0 ≤ k i) ∨ (∀ i, k i ≤ 0)

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.IsUnmixedMultiIndex`. -/
lemma isUnmixedMultiIndex_def {n : ℕ} (k : Fin n → ℤ) :
    IsUnmixedMultiIndex k = ((∀ i, 0 ≤ k i) ∨ (∀ i, k i ≤ 0)) := rfl

/-- Equivalence characterization of `PaperLib.PolydiscBoundary.IsUnmixedMultiIndex`. -/
@[grind =] lemma isUnmixedMultiIndex_iff {n : ℕ} {k : Fin n → ℤ} :
    IsUnmixedMultiIndex k ↔ (∀ i, 0 ≤ k i) ∨ (∀ i, k i ≤ 0) := Iff.rfl

/-- A multi-index $k \in \mathbb{Z}^n$ is not mixed if and only if it is unmixed. -/
theorem not_isMixedMultiIndex_iff {n : ℕ} {k : Fin n → ℤ} :
    ¬ IsMixedMultiIndex k ↔ IsUnmixedMultiIndex k := by
  rw [isMixedMultiIndex_iff, isUnmixedMultiIndex_iff, not_and_or, or_comm]
  push Not; rfl

/-- A multi-index $k \in \mathbb{Z}^n$ is not unmixed if and only if it is mixed. -/
theorem not_isUnmixedMultiIndex_iff {n : ℕ} {k : Fin n → ℤ} :
    ¬ IsUnmixedMultiIndex k ↔ IsMixedMultiIndex k := by
  rw [← not_isMixedMultiIndex_iff, not_not]

private lemma dist_circle_inv (u v : Circle) : dist u⁻¹ v⁻¹ = dist u v := by
  have hu : (u⁻¹ : ℂ) = starRingEnd ℂ (u : ℂ) := Circle.coe_inv_eq_conj u
  have hv : (v⁻¹ : ℂ) = starRingEnd ℂ (v : ℂ) := Circle.coe_inv_eq_conj v
  have hnorm : ‖(u⁻¹ : ℂ) - (v⁻¹ : ℂ)‖ = ‖(u : ℂ) - (v : ℂ)‖ := by
    rw [hu, hv, ← map_sub, RCLike.norm_conj]
  calc dist u⁻¹ v⁻¹ = dist (u⁻¹ : ℂ) (v⁻¹ : ℂ) := rfl
    _ = ‖(u⁻¹ : ℂ) - (v⁻¹ : ℂ)‖ := dist_eq_norm (u⁻¹ : ℂ) (v⁻¹ : ℂ)
    _ = ‖(u : ℂ) - (v : ℂ)‖ := hnorm
    _ = dist (u : ℂ) (v : ℂ) := (dist_eq_norm (u : ℂ) (v : ℂ)).symm
    _ = dist u v := rfl

/-- Involutive isometry $T_n \colon \mathbb{T}^n \to \mathbb{T}^n$ conjugating the last coordinate
when $n \ge 1$ (and equal to the identity when $n = 0$). -/
@[expose] def polytorusLastConj (n : ℕ) : (Fin n → Circle) ≃ᵢ (Fin n → Circle) where
  toFun ζ i := if i.1 + 1 = n then (ζ i)⁻¹ else ζ i
  invFun ζ i := if i.1 + 1 = n then (ζ i)⁻¹ else ζ i
  left_inv ζ := by ext i; dsimp only; split_ifs <;> simp
  right_inv ζ := by ext i; dsimp only; split_ifs <;> simp
  isometry_toFun := Isometry.of_dist_eq fun ζ₁ ζ₂ ↦ by
    simp only [dist_pi_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    split_ifs
    · exact NNReal.eq (dist_circle_inv (ζ₁ i) (ζ₂ i))
    · rfl

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.polytorusLastConj`. -/
lemma polytorusLastConj_def (n : ℕ) (ζ : Fin n → Circle) :
    polytorusLastConj n ζ = fun i ↦ if i.1 + 1 = n then (ζ i)⁻¹ else ζ i := rfl

/-- Coordinate evaluation of `PaperLib.PolydiscBoundary.polytorusLastConj`. -/
@[simp, grind =] lemma polytorusLastConj_apply (n : ℕ) (ζ : Fin n → Circle) (i : Fin n) :
    polytorusLastConj n ζ i = if i.1 + 1 = n then (ζ i)⁻¹ else ζ i := rfl

/-- `PaperLib.PolydiscBoundary.polytorusLastConj` is symmetric as an isometric equivalence. -/
@[simp]
theorem polytorusLastConj_symm (n : ℕ) : (polytorusLastConj n).symm = polytorusLastConj n := by
  ext ζ i; rfl

/-- `PaperLib.PolydiscBoundary.polytorusLastConj` is an involution on $\mathbb{T}^n$. -/
@[simp]
theorem polytorusLastConj_apply_polytorusLastConj (n : ℕ) (ζ : Fin n → Circle) :
    polytorusLastConj n (polytorusLastConj n ζ) = ζ :=
  (polytorusLastConj n).left_inv ζ

/-- On the last coordinate of $\mathbb{T}^{m+1}$, `PaperLib.PolydiscBoundary.polytorusLastConj` acts
as complex
conjugation. -/
theorem coe_polytorusLastConj_last {m : ℕ} (ζ : Fin (m + 1) → Circle) :
    ((polytorusLastConj (m + 1) ζ (Fin.last m) : Circle) : ℂ) = star (ζ (Fin.last m) : ℂ) := by
  have h : polytorusLastConj (m + 1) ζ (Fin.last m) = (ζ (Fin.last m))⁻¹ := by simp
  rw [h, Circle.coe_inv_eq_conj, Complex.star_def]

/-- On the first $m$ coordinates of $\mathbb{T}^{m+1}$,
`PaperLib.PolydiscBoundary.polytorusLastConj` acts as the
identity. -/
theorem coe_polytorusLastConj_castSucc {m : ℕ} (ζ : Fin (m + 1) → Circle) (i : Fin m) :
    ((polytorusLastConj (m + 1) ζ i.castSucc : Circle) : ℂ) = (ζ i.castSucc : ℂ) := by
  have hne : (i : ℕ) ≠ m := i.isLt.ne
  have h : polytorusLastConj (m + 1) ζ i.castSucc = ζ i.castSucc := by simp [hne]
  rw [h]

end PoissonKernelAndCones

/-! ### Poisson Integrals, Fourier--Stieltjes Coefficients, and RP-Measures -/

section DefinitionsAndBasicAPI

/-- The Poisson integral $P[d\mu](z) = \int_{\mathbb{T}^n} P_n(z, \zeta) \, d\mu(\zeta)$ of a signed
Borel measure $\mu$ on $\mathbb{T}^n$. -/
@[expose] def polydiscPoissonIntegral {n : ℕ} (μ : SignedMeasure (Fin n → Circle))
    (z : Fin n → ℂ) : ℝ :=
  ∫ᵛ ζ, polydiscPoissonKernel z ζ ∂[ContinuousLinearMap.mul ℝ ℝ; μ]

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.polydiscPoissonIntegral`. -/
lemma polydiscPoissonIntegral_def {n : ℕ} (μ : SignedMeasure (Fin n → Circle)) (z : Fin n → ℂ) :
    polydiscPoissonIntegral μ z =
      ∫ᵛ ζ, polydiscPoissonKernel z ζ ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := rfl

/-- The Poisson integral of the zero signed measure is identically zero. -/
@[simp]
theorem polydiscPoissonIntegral_zero {n : ℕ} (z : Fin n → ℂ) :
    polydiscPoissonIntegral (0 : SignedMeasure (Fin n → Circle)) z = 0 := by
  simp [polydiscPoissonIntegral_def]

/-- The Poisson integral commutes with negation of signed measures. -/
@[simp]
theorem polydiscPoissonIntegral_neg {n : ℕ} (μ : SignedMeasure (Fin n → Circle)) (z : Fin n → ℂ) :
    polydiscPoissonIntegral (-μ) z = -polydiscPoissonIntegral μ z := by
  rw [polydiscPoissonIntegral_def, VectorMeasure.integral_neg_vectorMeasure]; rfl

/-- The Poisson integral is $\mathbb{R}$-homogeneous in the signed measure. -/
@[simp]
theorem polydiscPoissonIntegral_smul {n : ℕ} (c : ℝ) (μ : SignedMeasure (Fin n → Circle))
    (z : Fin n → ℂ) :
    polydiscPoissonIntegral (c • μ) z = c * polydiscPoissonIntegral μ z := by
  rw [polydiscPoissonIntegral_def, VectorMeasure.integral_smul_vectorMeasure_mul]; rfl

private lemma integrable_of_continuous_polytorus {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (ν : Measure (Fin n → Circle)) [IsFiniteMeasure ν] {f : (Fin n → Circle) → E}
    (hf : Continuous f) : Integrable f ν :=
  let g : C(Fin n → Circle, E) := ⟨f, hf⟩
  Integrable.of_bound hf.aestronglyMeasurable ‖g‖ (ae_of_all _ fun ζ ↦ g.norm_coe_le_norm ζ)

private lemma integrable_polydiscPoissonKernel {n : ℕ} (μ : SignedMeasure (Fin n → Circle))
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    μ.Integrable (polydiscPoissonKernel z) :=
  integrable_of_continuous_polytorus μ.variation (continuous_polydiscPoissonKernel hz)

/-- For $z \in \mathbb{D}^n$, the Poisson integral is additive in the signed measure. -/
theorem polydiscPoissonIntegral_add {n : ℕ} (μ ν : SignedMeasure (Fin n → Circle))
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    polydiscPoissonIntegral (μ + ν) z =
      polydiscPoissonIntegral μ z + polydiscPoissonIntegral ν z :=
  VectorMeasure.integral_add_vectorMeasure (integrable_polydiscPoissonKernel μ hz)
    (integrable_polydiscPoissonKernel ν hz)

/-- For $z \in \mathbb{D}^n$, the Poisson integral preserves differences of signed measures. -/
theorem polydiscPoissonIntegral_sub {n : ℕ} (μ ν : SignedMeasure (Fin n → Circle))
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    polydiscPoissonIntegral (μ - ν) z =
      polydiscPoissonIntegral μ z - polydiscPoissonIntegral ν z :=
  VectorMeasure.integral_sub_vectorMeasure (integrable_polydiscPoissonKernel μ hz)
    (integrable_polydiscPoissonKernel ν hz)

/-- For a finite positive Borel measure $\mu$ on $\mathbb{T}^n$, the Poisson integral of its
canonical signed measure agrees with the Bochner integral against $\mu$. -/
@[simp]
theorem polydiscPoissonIntegral_toSignedMeasure {n : ℕ} (μ : Measure (Fin n → Circle))
    [IsFiniteMeasure μ] (z : Fin n → ℂ) :
    polydiscPoissonIntegral μ.toSignedMeasure z = ∫ ζ, polydiscPoissonKernel z ζ ∂μ :=
  VectorMeasure.integral_mul_toSignedMeasure _

/-- The Fourier--Stieltjes coefficient
$\widehat{\mu}(k) = \int_{\mathbb{T}^n} \prod_{j=1}^n \zeta_j^{k_j} \, d\mu(\zeta)$ of a complex
Borel measure $\mu$ on $\mathbb{T}^n$ at $k \in \mathbb{Z}^n$. -/
@[expose] def polytorusFourierCoeff {n : ℕ} (μ : ComplexMeasure (Fin n → Circle))
    (k : Fin n → ℤ) : ℂ :=
  ∫ᵛ ζ, polytorusMonomial k ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.polytorusFourierCoeff`. -/
lemma polytorusFourierCoeff_def {n : ℕ} (μ : ComplexMeasure (Fin n → Circle)) (k : Fin n → ℤ) :
    polytorusFourierCoeff μ k =
      ∫ᵛ ζ, polytorusMonomial k ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

/-- Every Fourier--Stieltjes coefficient of the zero complex measure vanishes. -/
@[simp]
theorem polytorusFourierCoeff_zero_measure {n : ℕ} (k : Fin n → ℤ) :
    polytorusFourierCoeff (0 : ComplexMeasure (Fin n → Circle)) k = 0 := by
  simp [polytorusFourierCoeff_def]

/-- Scalar homogeneity of `PaperLib.PolydiscBoundary.polytorusFourierCoeff` in the complex measure.
-/
@[simp]
theorem polytorusFourierCoeff_smul {n : ℕ} (c : ℂ) (μ : ComplexMeasure (Fin n → Circle))
    (k : Fin n → ℤ) :
    polytorusFourierCoeff (c • μ) k = c * polytorusFourierCoeff μ k := by
  rw [polytorusFourierCoeff_def, VectorMeasure.integral_smul_vectorMeasure_mul]; rfl

/-- Additivity of `PaperLib.PolydiscBoundary.polytorusFourierCoeff` in the complex measure. -/
theorem polytorusFourierCoeff_add {n : ℕ} (μ ν : ComplexMeasure (Fin n → Circle))
    (k : Fin n → ℤ) :
    polytorusFourierCoeff (μ + ν) k = polytorusFourierCoeff μ k + polytorusFourierCoeff ν k :=
  VectorMeasure.integral_add_vectorMeasure
    (integrable_of_continuous_polytorus μ.variation (polytorusMonomial k).continuous)
    (integrable_of_continuous_polytorus ν.variation (polytorusMonomial k).continuous)

private lemma opNorm_mul_real_complex_le_one : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ (norm_mul x y).le

private lemma norm_polytorusMonomial_apply {n : ℕ} (k : Fin n → ℤ) (ζ : Fin n → Circle) :
    ‖polytorusMonomial k ζ‖ = 1 := by simp [polytorusMonomial_apply]

/-- Every Fourier--Stieltjes coefficient is bounded in modulus by the total variation
$|\mu|(\mathbb{T}^n)$. -/
theorem norm_polytorusFourierCoeff_le {n : ℕ} (μ : ComplexMeasure (Fin n → Circle))
    (k : Fin n → ℤ) :
    ‖polytorusFourierCoeff μ k‖ ≤ μ.variation.real Set.univ := by
  have hb := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun ζ ↦ polytorusMonomial k ζ) (C := 1)
    (ae_of_all _ fun ζ ↦ (norm_polytorusMonomial_apply k ζ).le)
  rw [one_mul] at hb
  exact hb.trans (mul_le_of_le_one_left measureReal_nonneg opNorm_mul_real_complex_le_one)

/-- Decomposition of the Fourier--Stieltjes coefficient of a real signed measure into real and
imaginary signed-measure integrals. -/
theorem polytorusFourierCoeff_scalarMeasureOfReal {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) (k : Fin n → ℤ) :
    polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) k =
      ((∫ᵛ ζ, (polytorusMonomial k ζ).re ∂[ContinuousLinearMap.mul ℝ ℝ; σ] : ℝ) : ℂ) +
        Complex.I *
          ((∫ᵛ ζ, (polytorusMonomial k ζ).im
            ∂[ContinuousLinearMap.mul ℝ ℝ; σ] : ℝ) : ℂ) := by
  set μ : ComplexMeasure (Fin n → Circle) := VectorMeasure.scalarMeasureOfReal σ
  have hre : μ.Integrable (fun ζ ↦ ((polytorusMonomial k ζ).re : ℂ)) :=
    integrable_of_continuous_polytorus μ.variation
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (polytorusMonomial k).continuous))
  have him : μ.Integrable (fun ζ ↦ Complex.I * ((polytorusMonomial k ζ).im : ℂ)) :=
    integrable_of_continuous_polytorus μ.variation
      (continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp
        (polytorusMonomial k).continuous)))
  have hsplit : (fun ζ : Fin n → Circle ↦ polytorusMonomial k ζ) =
      (fun ζ ↦ ((polytorusMonomial k ζ).re : ℂ)) +
        (fun ζ ↦ Complex.I * ((polytorusMonomial k ζ).im : ℂ)) := by
    ext ζ; simp only [Pi.add_apply]; rw [mul_comm Complex.I, Complex.re_add_im]
  rw [polytorusFourierCoeff_def, hsplit, VectorMeasure.integral_add hre him,
    VectorMeasure.integral_const_mul]
  have hre_eq : ∫ᵛ ζ, ((polytorusMonomial k ζ).re : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ((∫ᵛ ζ, (polytorusMonomial k ζ).re ∂[ContinuousLinearMap.mul ℝ ℝ; σ] : ℝ) : ℂ) :=
    VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ) (σ := σ)
      (f := fun ζ ↦ (polytorusMonomial k ζ).re)
  have him_eq : ∫ᵛ ζ, ((polytorusMonomial k ζ).im : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ((∫ᵛ ζ, (polytorusMonomial k ζ).im ∂[ContinuousLinearMap.mul ℝ ℝ; σ] : ℝ) : ℂ) :=
    VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ) (σ := σ)
      (f := fun ζ ↦ (polytorusMonomial k ζ).im)
  rw [hre_eq, him_eq]

/-- At $k = 0$, the Fourier--Stieltjes coefficient of a real signed measure $\sigma$ equals
$\sigma(\mathbb{T}^n)$. -/
@[simp]
theorem polytorusFourierCoeff_scalarMeasureOfReal_zero {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) :
    polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) 0 = σ Set.univ := by
  rw [polytorusFourierCoeff_scalarMeasureOfReal]
  simp only [polytorusMonomial_zero, ContinuousMap.one_apply, Complex.one_re,
    Complex.one_im, VectorMeasure.integral_zero, Complex.ofReal_zero, mul_zero, add_zero]
  have hB : ContinuousLinearMap.mul ℝ ℝ 1 = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ one_mul x
  rw [VectorMeasure.integral_const, hB, ContinuousLinearMap.id_apply]

/-- For a finite positive Borel measure $\nu$ on $\mathbb{T}^n$, the Fourier--Stieltjes coefficient
of its canonically associated complex measure agrees with the Bochner integral of $\chi^k$ against
$\nu$. -/
@[simp]
theorem polytorusFourierCoeff_scalarMeasureOfReal_toSignedMeasure {n : ℕ}
    (ν : Measure (Fin n → Circle)) [IsFiniteMeasure ν] (k : Fin n → ℤ) :
    polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) k =
      ∫ ζ, polytorusMonomial k ζ ∂ν := by
  have hd : (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
      ComplexMeasure (Fin n → Circle)) = ν.withDensityᵥ fun _ ↦ (1 : ℂ) := by
    have h1 : ν.toSignedMeasure = ν.withDensityᵥ fun _ ↦ (1 : ℝ) := by
      ext s hs; simp [Measure.toSignedMeasure_apply_measurable hs, withDensityᵥ_one_apply hs]
    rw [h1, VectorMeasure.scalarMeasureOfReal_withDensityᵥ]; simp
  rw [polytorusFourierCoeff_def, hd, VectorMeasure.integral_mul_withDensityᵥ_one]

/-- A signed Borel measure $\mu$ on $\mathbb{T}^n$ is an RP-measure (real-part measure,
$\mu \in RP(\mathbb{T}^n)$) if its Poisson integral on $\mathbb{D}^n$ is the real part of a
holomorphic function on $\mathbb{D}^n$. -/
@[expose] def IsRPMeasure {n : ℕ} (μ : SignedMeasure (Fin n → Circle)) : Prop :=
  ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
    ∀ z ∈ ball (0 : Fin n → ℂ) 1, polydiscPoissonIntegral μ z = (F z).re

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.IsRPMeasure`. -/
lemma isRPMeasure_def {n : ℕ} (μ : SignedMeasure (Fin n → Circle)) :
    IsRPMeasure μ =
      (∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ z ∈ ball (0 : Fin n → ℂ) 1, polydiscPoissonIntegral μ z = (F z).re) := rfl

/-- Equivalence characterization of `PaperLib.PolydiscBoundary.IsRPMeasure`. -/
@[grind =] lemma isRPMeasure_iff {n : ℕ} {μ : SignedMeasure (Fin n → Circle)} :
    IsRPMeasure μ ↔
      ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ z ∈ ball (0 : Fin n → ℂ) 1, polydiscPoissonIntegral μ z = (F z).re := Iff.rfl

/-- A positive Borel measure $\mu$ on $\mathbb{T}^n$ is a positive RP-measure if $\mu$ is finite
and its associated signed measure belongs to $RP(\mathbb{T}^n)$. -/
@[expose] def IsPosRPMeasure {n : ℕ} (μ : Measure (Fin n → Circle)) : Prop :=
  ∃ h : IsFiniteMeasure μ, @IsRPMeasure n (@Measure.toSignedMeasure _ _ μ h)

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.IsPosRPMeasure`. -/
lemma isPosRPMeasure_def {n : ℕ} (μ : Measure (Fin n → Circle)) :
    IsPosRPMeasure μ =
      ∃ h : IsFiniteMeasure μ, @IsRPMeasure n (@Measure.toSignedMeasure _ _ μ h) := rfl

/-- Every positive RP-measure on $\mathbb{T}^n$ is a finite measure. -/
theorem IsPosRPMeasure.isFiniteMeasure {n : ℕ} {μ : Measure (Fin n → Circle)}
    (h : IsPosRPMeasure μ) : IsFiniteMeasure μ := h.1

/-- Equivalence characterization of `PaperLib.PolydiscBoundary.IsPosRPMeasure` for finite measures.
-/
@[simp, grind =] lemma isPosRPMeasure_iff_of_isFiniteMeasure {n : ℕ}
    {μ : Measure (Fin n → Circle)} [hμ : IsFiniteMeasure μ] :
    IsPosRPMeasure μ ↔ IsRPMeasure μ.toSignedMeasure :=
  ⟨fun ⟨h, hrp⟩ ↦ Subsingleton.elim h hμ ▸ hrp, fun hrp ↦ ⟨hμ, hrp⟩⟩

/-- A signed Borel measure $\sigma$ on $\mathbb{T}^n$ annihilates $X \subseteq C(\mathbb{T}^n,
\mathbb{C})$ if its canonically associated complex Borel measure belongs to $X^\perp$. -/
@[expose] def IsSignedAnnihilatingMeasure {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (σ : SignedMeasure (Fin n → Circle)) : Prop :=
  IsAnnihilatingMeasure X (VectorMeasure.scalarMeasureOfReal σ)

/-- Definitional unfolding of `PaperLib.PolydiscBoundary.IsSignedAnnihilatingMeasure`. -/
lemma isSignedAnnihilatingMeasure_def {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (σ : SignedMeasure (Fin n → Circle)) :
    IsSignedAnnihilatingMeasure X σ =
      IsAnnihilatingMeasure X (VectorMeasure.scalarMeasureOfReal σ) := rfl

/-- Equivalence characterization of `PaperLib.PolydiscBoundary.IsSignedAnnihilatingMeasure`. -/
@[simp, grind =] lemma isSignedAnnihilatingMeasure_iff {n : ℕ} {X : Set C(Fin n → Circle, ℂ)}
    {σ : SignedMeasure (Fin n → Circle)} :
    IsSignedAnnihilatingMeasure X σ ↔
      IsAnnihilatingMeasure X (VectorMeasure.scalarMeasureOfReal σ) := Iff.rfl

/-- A finite positive Borel measure $\mu$ on $\mathbb{T}^n$ annihilates $X$ if and only if its
associated signed measure annihilates $X$. -/
theorem isPosAnnihilatingMeasure_iff_isSignedAnnihilatingMeasure {n : ℕ}
    (X : Set C(Fin n → Circle, ℂ)) (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] :
    IsPosAnnihilatingMeasure X μ ↔ IsSignedAnnihilatingMeasure X μ.toSignedMeasure :=
  isPosAnnihilatingMeasure_iff_isAnnihilatingMeasure X μ

end DefinitionsAndBasicAPI

/-! ### Real-Measure Conjugate Symmetry -/

section ConjugateSymmetry

private lemma polytorusMonomial_neg_apply {n : ℕ} (k : Fin n → ℤ) (ζ : Fin n → Circle) :
    polytorusMonomial (-k) ζ = star (polytorusMonomial k ζ) := by
  simp only [polytorusMonomial_apply, Pi.neg_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Circle.coe_zpow, zpow_neg, Circle.coe_inv_eq_conj, Circle.coe_zpow]

/-- Conjugate symmetry of Fourier--Stieltjes coefficients of a signed Borel measure:
$\widehat{\sigma}(-k) = \overline{\widehat{\sigma}(k)}$. -/
theorem polytorusFourierCoeff_neg_scalarMeasureOfReal {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) (k : Fin n → ℤ) :
    polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) (-k) =
      star (polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) k) := by
  rw [polytorusFourierCoeff_scalarMeasureOfReal, polytorusFourierCoeff_scalarMeasureOfReal]
  simp_rw [polytorusMonomial_neg_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
  have hneg : (fun ζ : Fin n → Circle ↦ -(polytorusMonomial k ζ).im) =
      -(fun ζ ↦ (polytorusMonomial k ζ).im) := rfl
  rw [hneg, VectorMeasure.integral_neg]
  push_cast
  simp

/-- For a signed Borel measure $\sigma$ on $\mathbb{T}^n$, $\widehat{\sigma}(-k) = 0$ if and only if
$\widehat{\sigma}(k) = 0$. -/
theorem polytorusFourierCoeff_neg_scalarMeasureOfReal_eq_zero_iff {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) (k : Fin n → ℤ) :
    polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) (-k) = 0 ↔
      polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) k = 0 := by
  rw [polytorusFourierCoeff_neg_scalarMeasureOfReal, star_eq_zero]

end ConjugateSymmetry

/-! ### Rudin's Fourier--Stieltjes Characterization of RP-Measures -/

section RudinCharacterization

private def poissonMode (w : ℂ) (l : ℤ) : ℂ :=
  if 0 ≤ l then star w ^ l.natAbs else w ^ l.natAbs

private lemma poissonMode_zero (w : ℂ) : poissonMode w 0 = 1 := by simp [poissonMode]

private lemma poissonMode_natCast (w : ℂ) (m : ℕ) : poissonMode w (m : ℤ) = star w ^ m := by
  simp [poissonMode]

private lemma poissonMode_neg_natCast (w : ℂ) (m : ℕ) : poissonMode w (-(m : ℤ)) = w ^ m := by
  dsimp only [poissonMode]
  split_ifs with h
  · obtain rfl : m = 0 := by omega
    simp
  · simp

private lemma poissonMode_neg (w : ℂ) (l : ℤ) : poissonMode w (-l) = star (poissonMode w l) := by
  dsimp only [poissonMode]
  split_ifs with h1 h2 h2
  · obtain rfl : l = 0 := by omega
    simp
  · simp
  · simp
  · omega

private lemma norm_poissonMode (w : ℂ) (l : ℤ) : ‖poissonMode w l‖ = ‖w‖ ^ l.natAbs := by
  unfold poissonMode; split_ifs <;> simp

private lemma poissonMode_half_mul_circle (ξ : Circle) (l : ℤ) :
    poissonMode ((2⁻¹ : ℂ) * (ξ : ℂ)) l = (2⁻¹ : ℂ) ^ l.natAbs * (ξ : ℂ) ^ (-l) := by
  rcases le_or_gt 0 l with hl | hl
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    rw [poissonMode_natCast, star_mul', star_inv₀, star_ofNat, mul_pow, Int.natAbs_natCast,
      zpow_neg, zpow_natCast, ← inv_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj,
      Complex.star_def]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -l by omega)
    have hl_eq : l = -(m : ℤ) := by omega
    rw [hl_eq, poissonMode_neg_natCast, mul_pow, Int.natAbs_neg, Int.natAbs_natCast, neg_neg,
      zpow_natCast]

private lemma summable_pow_natAbs {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun l : ℤ ↦ r ^ l.natAbs) :=
  Summable.of_nat_of_neg (summable_geometric_of_lt_one hr₀ hr₁)
    (by simpa using summable_geometric_of_lt_one hr₀ hr₁)

private lemma summable_prod_pow_natAbs {n : ℕ} {r : Fin n → ℝ}
    (hr₀ : ∀ j, 0 ≤ r j) (hr₁ : ∀ j, r j < 1) :
    Summable (fun k : Fin n → ℤ ↦ ∏ j, r j ^ (k j).natAbs) :=
  (TauCeti.hasSum_prod_of_summable_norm (fun j ↦ (summable_pow_natAbs (hr₀ j) (hr₁ j)).hasSum)
    fun j ↦ by
      simpa only [Real.norm_of_nonneg (pow_nonneg (hr₀ j) _)] using
        summable_pow_natAbs (hr₀ j) (hr₁ j)).summable

private lemma hasSum_poissonMode_one {w : ℂ} (hw : ‖w‖ < 1) (ξ : Circle) :
    HasSum (fun l : ℤ ↦ poissonMode w l * (ξ : ℂ) ^ l)
      (((1 - ‖w‖ ^ 2) / ‖(ξ : ℂ) - w‖ ^ 2 : ℝ) : ℂ) := by
  set u : ℂ := (ξ : ℂ)
  have hu_norm : ‖u‖ = 1 := Circle.norm_coe ξ
  have hu_conj : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
      Complex.ofReal_one]
  have h1 : HasSum (fun m : ℕ ↦ poissonMode w (m : ℤ) * u ^ (m : ℤ)) (1 - star w * u)⁻¹ := by
    have hlt : ‖star w * u‖ < 1 := by rw [norm_mul, norm_star, hu_norm, mul_one]; exact hw
    exact (hasSum_geometric_of_norm_lt_one hlt).congr_fun fun m ↦ by
      rw [poissonMode_natCast, zpow_natCast, mul_pow]
  have h2 : HasSum (fun m : ℕ ↦ poissonMode w (-(m : ℤ)) * u ^ (-(m : ℤ))) (1 - w * star u)⁻¹ := by
    have hlt : ‖w * star u‖ < 1 := by rw [norm_mul, norm_star, hu_norm, mul_one]; exact hw
    have hu_inv : u⁻¹ = star u := by rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.star_def]
    exact (hasSum_geometric_of_norm_lt_one hlt).congr_fun fun m ↦ by
      rw [poissonMode_neg_natCast, zpow_neg, zpow_natCast, ← inv_pow, hu_inv, mul_pow]
  have hsum := HasSum.of_nat_of_neg (f := fun l : ℤ ↦ poissonMode w l * u ^ l) h1 h2
  simp only [poissonMode_zero, zpow_zero, mul_one] at hsum
  have hne₁ : 1 - star w * u ≠ 0 := fun h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, norm_star, hu_norm, mul_one] at this; linarith
  have hne₂ : 1 - w * star u ≠ 0 := fun h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, norm_star, hu_norm, mul_one] at this; linarith
  have hprod : (u - w) * star (u - w) = (‖u - w‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hw_conj : star w * w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
  have hden : (1 - star w * u) * (1 - w * star u) = (‖u - w‖ : ℂ) ^ 2 := by
    calc (1 - star w * u) * (1 - w * star u)
        = 1 - w * star u - star w * u + (star w * w) * (u * star u) := by ring
      _ = u * star u - w * star u - u * star w + w * star w := by rw [hu_conj]; ring
      _ = (u - w) * star (u - w) := by rw [star_sub]; ring
      _ = (‖u - w‖ : ℂ) ^ 2 := hprod
  have hnum : (1 - w * star u) + (1 - star w * u) -
      (1 - star w * u) * (1 - w * star u) = 1 - (‖w‖ : ℂ) ^ 2 := by
    calc (1 - w * star u) + (1 - star w * u) - (1 - star w * u) * (1 - w * star u)
        = 1 - (star w * w) * (u * star u) := by ring
      _ = 1 - (‖w‖ : ℂ) ^ 2 := by rw [hw_conj, hu_conj, mul_one]
  have halg : (1 - star w * u)⁻¹ + (1 - w * star u)⁻¹ - 1 =
      (((1 - ‖w‖ ^ 2) / ‖u - w‖ ^ 2 : ℝ) : ℂ) := by
    calc (1 - star w * u)⁻¹ + (1 - w * star u)⁻¹ - 1
        = ((1 - w * star u) + (1 - star w * u) - (1 - star w * u) * (1 - w * star u)) /
            ((1 - star w * u) * (1 - w * star u)) := by field_simp [hne₁, hne₂]
      _ = (1 - (‖w‖ : ℂ) ^ 2) / (‖u - w‖ : ℂ) ^ 2 := by rw [hnum, hden]
      _ = (((1 - ‖w‖ ^ 2) / ‖u - w‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rwa [halg] at hsum

private lemma hasSum_polydiscPoissonKernel {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) (ζ : Fin n → Circle) :
    HasSum (fun k : Fin n → ℤ ↦
        (∏ j, poissonMode (z j) (k j)) * polytorusMonomial k ζ)
      (polydiscPoissonKernel z ζ : ℂ) := by
  have hzj (j : Fin n) : ‖z j‖ < 1 := (norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.mp hz)
  have hp := TauCeti.hasSum_prod_of_summable_norm
    (f := fun j (l : ℤ) ↦ poissonMode (z j) l * (ζ j : ℂ) ^ l)
    (fun j ↦ hasSum_poissonMode_one (hzj j) (ζ j))
    (fun j ↦ (summable_pow_natAbs (norm_nonneg (z j)) (hzj j)).congr fun l ↦ by
      rw [norm_mul, norm_poissonMode, ← Circle.coe_zpow, Circle.norm_coe, mul_one])
  rw [polydiscPoissonKernel_apply, Complex.ofReal_prod]
  exact hp.congr_fun fun k ↦ by rw [Finset.prod_mul_distrib]; rfl

private def integralComplexMeasureCLM {n : ℕ} (μ : ComplexMeasure (Fin n → Circle)) :
    C(Fin n → Circle, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ᵛ ζ, f ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      map_add' := fun f g ↦ VectorMeasure.integral_add
        (integrable_of_continuous_polytorus μ.variation f.continuous)
        (integrable_of_continuous_polytorus μ.variation g.continuous)
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
        exact VectorMeasure.integral_const_mul μ (c : ℂ) f }
    (‖ContinuousLinearMap.mul ℝ ℂ‖ * μ.variation.real Set.univ)
    fun f ↦ (VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ)
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun ζ ↦ f ζ) (C := ‖f‖)
      (ae_of_all _ fun ζ ↦ f.norm_coe_le_norm ζ)).trans_eq (by ring)

private lemma hasSum_polydiscPoissonIntegral_fourier {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    HasSum (fun k : Fin n → ℤ ↦
        (∏ j, poissonMode (z j) (k j)) *
          polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) k)
      (polydiscPoissonIntegral σ z : ℂ) := by
  set μ : ComplexMeasure (Fin n → Circle) := VectorMeasure.scalarMeasureOfReal σ
  have hzj (j : Fin n) : ‖z j‖ < 1 := (norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.mp hz)
  let g : (Fin n → ℤ) → C(Fin n → Circle, ℂ) :=
    fun k ↦ (∏ j, poissonMode (z j) (k j)) • polytorusMonomial k
  have hg_sum : Summable g :=
    Summable.of_norm_bounded (summable_prod_pow_natAbs (fun j ↦ norm_nonneg (z j)) hzj) fun k ↦
      (ContinuousMap.norm_le _ (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)).mpr
        fun ζ ↦ by
          simp only [g, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
            norm_polytorusMonomial_apply, mul_one, norm_prod, norm_poissonMode]
          exact le_rfl
  let S : C(Fin n → Circle, ℂ) := ∑' k, g k
  have hS_eq : S = ⟨fun ζ ↦ (polydiscPoissonKernel z ζ : ℂ),
      Complex.continuous_ofReal.comp (continuous_polydiscPoissonKernel hz)⟩ := by
    ext ζ
    exact (hg_sum.hasSum.mapL (ContinuousMap.evalCLM ℝ ζ)).unique
      (hasSum_polydiscPoissonKernel hz ζ)
  have hint := hg_sum.hasSum.mapL (integralComplexMeasureCLM μ)
  have hker_eq : integralComplexMeasureCLM μ S = (polydiscPoissonIntegral σ z : ℂ) := by
    rw [hS_eq]; exact VectorMeasure.integral_ofReal_scalarMeasureOfReal
  rw [hker_eq] at hint
  refine hint.congr_fun fun k ↦ ?_
  symm
  change ∫ᵛ ζ, (∏ j, poissonMode (z j) (k j)) * polytorusMonomial k ζ
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = _
  rw [VectorMeasure.integral_const_mul]; rfl

private lemma isRPMeasure_of_forall_isMixedMultiIndex {n : ℕ}
    {σ : SignedMeasure (Fin n → Circle)}
    (hmix : ∀ k : Fin n → ℤ, IsMixedMultiIndex k →
      polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) k = 0) :
    IsRPMeasure σ := by
  classical
  set μ : ComplexMeasure (Fin n → Circle) := VectorMeasure.scalarMeasureOfReal σ
  let c : (Fin n → ℕ) → ℂ := fun α ↦
    if α = 0 then polytorusFourierCoeff μ 0
    else 2 * polytorusFourierCoeff μ (fun i ↦ -(α i : ℤ))
  let F : (Fin n → ℂ) → ℂ := fun z ↦ ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • c α
  have hc_bdd (α : Fin n → ℕ) :
      ‖(∏ j : Fin n, (1 : ℂ) ^ α j) • c α‖ ≤ 2 * μ.variation.real Set.univ := by
    simp only [one_pow, Finset.prod_const_one, one_smul, c]
    split_ifs
    · linarith [norm_polytorusFourierCoeff_le μ 0, @measureReal_nonneg _ _ μ.variation Set.univ]
    · rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_polytorusFourierCoeff_le μ _) zero_le_two
  have hF_diff : DifferentiableOn ℂ F (ball (0 : Fin n → ℂ) 1) := by
    have hd := Complex.differentiableOn_monomial_tsum_of_norm_smul_le hc_bdd
    dsimp only [F]; rw [ball_pi (0 : Fin n → ℂ) zero_lt_one]
    simpa only [Pi.zero_apply, norm_one] using hd
  refine ⟨F, hF_diff, fun z hz ↦ ?_⟩
  have hzj (j : Fin n) : ‖z j‖ < ‖(1 : ℂ)‖ := by
    rw [norm_one]; exact (norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.mp hz)
  have hF_sum : Summable (fun α : Fin n → ℕ ↦ (∏ j, z j ^ α j) • c α) :=
    (Complex.summable_norm_monomial_of_norm_smul_le hc_bdd hzj).of_norm
  have hF_re : HasSum (fun α : Fin n → ℕ ↦ ((∏ j, z j ^ α j) * c α).re) (F z).re := by
    dsimp only [F]
    simpa only [Complex.reCLM_apply, smul_eq_mul] using hF_sum.hasSum.mapL Complex.reCLM
  let term : (Fin n → ℤ) → ℝ :=
    fun k ↦ ((∏ j, poissonMode (z j) (k j)) * polytorusFourierCoeff μ k).re
  have hP_sum : HasSum term (polydiscPoissonIntegral σ z) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      (hasSum_polydiscPoissonIntegral_fourier σ hz).mapL Complex.reCLM
  have hterm_neg (k : Fin n → ℤ) : term (-k) = term k := by
    have hp : (∏ j, poissonMode (z j) (-k j)) * polytorusFourierCoeff μ (-k) =
        star ((∏ j, poissonMode (z j) (k j)) * polytorusFourierCoeff μ k) := by
      rw [polytorusFourierCoeff_neg_scalarMeasureOfReal, star_mul', Complex.star_def, map_prod]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [poissonMode_neg, Complex.star_def]
    change ((∏ j, poissonMode (z j) (-k j)) * polytorusFourierCoeff μ (-k)).re = _
    rw [hp, Complex.star_def, Complex.conj_re]
  let Sneg := {α : Fin n → ℕ // α ≠ 0}
  let emb : (Fin n → ℕ) ⊕ Sneg → (Fin n → ℤ) :=
    Sum.elim (fun α i ↦ (α i : ℤ)) (fun α i ↦ -(α.1 i : ℤ))
  have hemb_inj : Function.Injective emb := by
    rintro (α₁ | ⟨α₁, hα₁⟩) (α₂ | ⟨α₂, hα₂⟩) h
    · congr 1; ext i; exact Int.ofNat.inj (congr_fun h i)
    · exfalso; refine hα₂ (funext fun i ↦ ?_)
      have hi := congr_fun h i
      simp only [emb, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hi ⊢; omega
    · exfalso; refine hα₁ (funext fun i ↦ ?_)
      have hi := congr_fun h i
      simp only [emb, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hi ⊢; omega
    · congr 1; refine Subtype.ext (funext fun i ↦ ?_)
      have hi := congr_fun h i
      simp only [emb, Sum.elim_inr, neg_inj, Nat.cast_inj] at hi; exact hi
  have hterm_out (k : Fin n → ℤ) (hk : k ∉ Set.range emb) : term k = 0 := by
    have hnot_unmix : ¬ IsUnmixedMultiIndex k := by
      rw [isUnmixedMultiIndex_iff]
      rintro (hpos | hneg)
      · exact hk ⟨Sum.inl (fun i ↦ (k i).natAbs), funext fun i ↦ by
          dsimp only [emb, Sum.elim_inl]; have := hpos i; omega⟩
      · by_cases hk0 : k = 0
        · exact hk ⟨Sum.inl 0, funext fun i ↦ by simp [emb, hk0]⟩
        · refine hk ⟨Sum.inr ⟨fun i ↦ (k i).natAbs, fun h0 ↦ hk0 (funext fun i ↦ ?_)⟩,
            funext fun i ↦ ?_⟩
          · have h0i : (k i).natAbs = 0 := congr_fun h0 i
            simp only [Pi.zero_apply]; have := hneg i; omega
          · dsimp only [emb, Sum.elim_inr]; have := hneg i; omega
    rw [not_isUnmixedMultiIndex_iff] at hnot_unmix
    simp [term, hmix k hnot_unmix]
  have hemb_sum : HasSum (term ∘ emb) (polydiscPoissonIntegral σ z) :=
    (hemb_inj.hasSum_iff hterm_out).mpr hP_sum
  have hsum_pos : Summable ((term ∘ emb) ∘ Sum.inl) :=
    hemb_sum.summable.comp_injective Sum.inl_injective
  have hsum_neg_sub : Summable ((term ∘ emb) ∘ Sum.inr) :=
    hemb_sum.summable.comp_injective Sum.inr_injective
  let g₂ : (Fin n → ℕ) → ℝ := fun α ↦ if α = 0 then 0 else term (fun i ↦ -(α i : ℤ))
  have hg₂_sum : HasSum g₂ (∑' β : Sneg, ((term ∘ emb) ∘ Sum.inr) β) := by
    refine ((Subtype.val_injective (p := fun α : Fin n → ℕ ↦ α ≠ 0)).hasSum_iff fun α hα ↦
      ?_).mp ?_
    · have h0 : α = 0 := not_not.mp fun hne ↦ hα ⟨⟨α, hne⟩, rfl⟩
      simp [g₂, h0]
    · exact hsum_neg_sub.hasSum.congr_fun fun ⟨α, hα⟩ ↦ by simp [g₂, hα, emb]
  have htot : HasSum (fun α : Fin n → ℕ ↦ term (fun i ↦ (α i : ℤ)) + g₂ α)
      (polydiscPoissonIntegral σ z) := by
    have h1 := hsum_pos.hasSum.add hg₂_sum
    rw [← hemb_sum.unique (hsum_pos.hasSum.sum hsum_neg_sub.hasSum)] at h1
    exact h1.congr_fun fun _ ↦ rfl
  refine (htot.congr_fun fun α ↦ ?_).unique hF_re
  by_cases hα : α = 0
  · subst hα
    simp only [g₂, ↓reduceIte, add_zero, c, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    simp only [term, Nat.cast_zero, poissonMode_zero, Finset.prod_const_one, one_mul]; rfl
  · have hneg_eq : term (fun i ↦ (α i : ℤ)) = term (fun i ↦ -(α i : ℤ)) :=
      (hterm_neg (fun i ↦ (α i : ℤ))).symm
    have hmode_prod : (∏ j, poissonMode (z j) (-(α j : ℤ))) = ∏ j, z j ^ α j :=
      Finset.prod_congr rfl fun j _ ↦ poissonMode_neg_natCast (z j) (α j)
    simp only [g₂, hα, ↓reduceIte, hneg_eq, c]; dsimp only [term]; rw [hmode_prod]
    have hre2 : ((∏ j, z j ^ α j) * (2 * polytorusFourierCoeff μ (fun i ↦ -(α i : ℤ)))).re =
        2 * ((∏ j, z j ^ α j) * polytorusFourierCoeff μ (fun i ↦ -(α i : ℤ))).re := by
      have : (∏ j, z j ^ α j) * (2 * polytorusFourierCoeff μ (fun i ↦ -(α i : ℤ))) =
          (2 : ℝ) • ((∏ j, z j ^ α j) * polytorusFourierCoeff μ (fun i ↦ -(α i : ℤ))) := by
        rw [Complex.real_smul]; push_cast; ring
      rw [this, Complex.smul_re, smul_eq_mul]
    linarith

private lemma integral_haar_polytorusMonomial {n : ℕ} (γ : Fin n → ℤ) :
    let mG := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin n → Circle))
    ∫ η, polytorusMonomial γ η ∂mG = if γ = 0 then 1 else 0 := by
  classical
  intro mG
  have hmG_prob : IsProbabilityMeasure mG := ⟨Measure.haarMeasure_self⟩
  by_cases hγ : γ = 0
  · subst hγ; simp [integral_const, measureReal_def, hmG_prob.measure_univ]
  · simp only [hγ, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hγ
    let ξ : Circle := Circle.exp (Real.pi / (γ j : ℝ))
    have hξ_pow : (ξ : ℂ) ^ γ j = -1 := by
      rw [← Circle.coe_zpow]
      have hexp : ξ ^ γ j = Circle.exp Real.pi := by
        dsimp only [ξ]; rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hj)]
      rw [hexp, Circle.coe_exp, Complex.exp_pi_mul_I]
    let g : Fin n → Circle := Function.update 1 j ξ
    refine integral_eq_zero_of_mul_left_eq_neg (g := g) fun η ↦ ?_
    simp only [polytorusMonomial_apply, Pi.mul_apply]
    have hmul : (∏ i : Fin n, ((g i * η i : Circle) : ℂ) ^ γ i) =
        (∏ i : Fin n, (g i : ℂ) ^ γ i) * ∏ i : Fin n, (η i : ℂ) ^ γ i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Circle.coe_zpow, mul_zpow, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow]
    have hg_prod : (∏ i : Fin n, (g i : ℂ) ^ γ i) = -1 := by
      rw [Finset.prod_eq_single j]
      · simp [g, hξ_pow]
      · intro i _ hij; simp [g, Function.update_of_ne hij]
      · intro hj_mem; exact (hj_mem (Finset.mem_univ j)).elim
    rw [hmul, hg_prod, neg_one_mul]

private def haarMonomialPairingCLM (n : ℕ) (k : Fin n → ℤ) : C(Fin n → Circle, ℂ) →L[ℝ] ℂ :=
  let mG := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin n → Circle))
  have hmG : IsProbabilityMeasure mG := ⟨Measure.haarMeasure_self⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ η, f η * polytorusMonomial k η ∂mG
      map_add' := fun f g ↦ by
        have hadd : (fun η ↦ (f + g) η * polytorusMonomial k η) =
            fun η ↦ f η * polytorusMonomial k η +
              g η * polytorusMonomial k η := funext fun _ ↦ add_mul _ _ _
        rw [hadd]
        exact integral_add
          (integrable_of_continuous_polytorus mG
            (f.continuous.mul (polytorusMonomial k).continuous))
          (integrable_of_continuous_polytorus mG
            (g.continuous.mul (polytorusMonomial k).continuous))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_mul_assoc,
          integral_smul] }
    1
    fun f ↦ by
      rw [one_mul]
      have hb := norm_integral_le_of_norm_le_const (μ := mG) (C := ‖f‖)
        (f := fun η ↦ f η * polytorusMonomial k η)
        (ae_of_all _ fun η ↦ by
          rw [norm_mul, norm_polytorusMonomial_apply, mul_one]; exact f.norm_coe_le_norm η)
      simpa [measureReal_def, hmG.measure_univ] using hb

private lemma summable_taylorReHalf {n : ℕ} (cF : (Fin n → ℕ) → ℂ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hcF_le : ∀ α : Fin n → ℕ, ‖cF α‖ ≤ M * ∏ j : Fin n, (3 / 4 : ℝ)⁻¹ ^ α j) :
    Summable fun α : Fin n → ℕ ↦
      (2⁻¹ : ℂ) • ((cF α * ∏ j, (2⁻¹ : ℂ) ^ α j) • polytorusMonomial (fun j ↦ (α j : ℤ)) +
        (star (cF α) * ∏ j, (2⁻¹ : ℂ) ^ α j) •
          polytorusMonomial (fun j ↦ -(α j : ℤ))) := by
  have ht_maj : Summable (fun α : Fin n → ℕ ↦ M * ∏ j : Fin n, (2 / 3 : ℝ) ^ α j) :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun _ ↦ by norm_num).summable.mul_left M
  refine Summable.of_norm_bounded ht_maj fun α ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hM_nn (Finset.prod_nonneg fun _ _ ↦
    pow_nonneg (by positivity) _))).mpr fun η ↦ ?_
  let a₁ : ℂ := cF α * ∏ j, (2⁻¹ : ℂ) ^ α j
  let a₂ : ℂ := star (cF α) * ∏ j, (2⁻¹ : ℂ) ^ α j
  have hb₁ : ‖a₁‖ ≤ M * ∏ j : Fin n, (2 / 3 : ℝ) ^ α j := by
    dsimp only [a₁]; rw [norm_mul, norm_prod]
    calc ‖cF α‖ * ∏ j, ‖(2⁻¹ : ℂ) ^ α j‖
        ≤ (M * ∏ j : Fin n, (3 / 4 : ℝ)⁻¹ ^ α j) * ∏ j : Fin n, (2⁻¹ : ℝ) ^ α j :=
          mul_le_mul (hcF_le α) (le_of_eq (Finset.prod_congr rfl fun _ _ ↦ by simp))
            (by positivity) (mul_nonneg hM_nn (Finset.prod_nonneg fun _ _ ↦
              pow_nonneg (by positivity) _))
      _ = M * ∏ j : Fin n, (2 / 3 : ℝ) ^ α j := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by rw [← mul_pow]; norm_num
  have hb₂ : ‖a₂‖ ≤ M * ∏ j : Fin n, (2 / 3 : ℝ) ^ α j := by
    simpa only [a₂, a₁, norm_mul, norm_star] using hb₁
  change ‖(2⁻¹ : ℂ) * (a₁ * polytorusMonomial (fun j ↦ (α j : ℤ)) η +
    a₂ * polytorusMonomial (fun j ↦ -(α j : ℤ)) η)‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  have htri := norm_add_le (a₁ * polytorusMonomial (fun j ↦ (α j : ℤ)) η)
    (a₂ * polytorusMonomial (fun j ↦ -(α j : ℤ)) η)
  have hn₁ : ‖a₁ * polytorusMonomial (fun j ↦ (α j : ℤ)) η‖ = ‖a₁‖ := by
    rw [norm_mul, norm_polytorusMonomial_apply, mul_one]
  have hn₂ : ‖a₂ * polytorusMonomial (fun j ↦ -(α j : ℤ)) η‖ = ‖a₂‖ := by
    rw [norm_mul, norm_polytorusMonomial_apply, mul_one]
  rw [hn₁, hn₂] at htri; linarith

private lemma tsum_poissonHalf_eq_tsum_taylorReHalf {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) {F : (Fin n → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hPF : ∀ z ∈ ball (0 : Fin n → ℂ) 1, polydiscPoissonIntegral σ z = (F z).re)
    (ht_sum : Summable fun α : Fin n → ℕ ↦
      (2⁻¹ : ℂ) • ((Complex.holomorphicTaylorCoeff F 0 α * ∏ j, (2⁻¹ : ℂ) ^ α j) •
        polytorusMonomial (fun j ↦ (α j : ℤ)) +
        (star (Complex.holomorphicTaylorCoeff F 0 α) * ∏ j, (2⁻¹ : ℂ) ^ α j) •
          polytorusMonomial (fun j ↦ -(α j : ℤ))))
    (hp_sum : Summable fun m : Fin n → ℤ ↦
      (polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) m *
        ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) • polytorusMonomial (-m)) :
    (∑' m : Fin n → ℤ, (polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) m *
        ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) • polytorusMonomial (-m)) =
      ∑' α : Fin n → ℕ, (2⁻¹ : ℂ) •
        ((Complex.holomorphicTaylorCoeff F 0 α * ∏ j, (2⁻¹ : ℂ) ^ α j) •
          polytorusMonomial (fun j ↦ (α j : ℤ)) +
          (star (Complex.holomorphicTaylorCoeff F 0 α) * ∏ j, (2⁻¹ : ℂ) ^ α j) •
            polytorusMonomial (fun j ↦ -(α j : ℤ))) := by
  let R : Fin n → ℝ := fun _ ↦ 3 / 4
  have hR_pos (j : Fin n) : 0 < R j := by dsimp [R]; norm_num
  have hsub : (univ.pi fun j : Fin n ↦ closedBall (0 : ℂ) (R j)) ⊆ ball (0 : Fin n → ℂ) 1 :=
    fun w hw ↦ mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun j ↦
      (mem_closedBall_zero_iff.mp (hw j trivial)).trans_lt (by dsimp [R]; norm_num))
  let cF : (Fin n → ℕ) → ℂ := Complex.holomorphicTaylorCoeff F 0
  let halfEta (η : Fin n → Circle) : Fin n → ℂ := (2⁻¹ : ℂ) • polytorusCoe n η
  have hhalf_ball (η : Fin n → Circle) : halfEta η ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro j; simp [halfEta]; norm_num
  have hhalf_pi (η : Fin n → Circle) : halfEta η ∈ univ.pi fun j : Fin n ↦ ball (0 : ℂ) (R j) :=
    fun j _ ↦ by rw [mem_ball_zero_iff]; simp [halfEta, R]; norm_num
  ext η
  have hP_pt : HasSum (fun m : Fin n → ℤ ↦
      ((polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) m *
        ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) • polytorusMonomial (-m)) η)
      (polydiscPoissonIntegral σ (halfEta η) : ℂ) :=
    (hasSum_polydiscPoissonIntegral_fourier σ (hhalf_ball η)).congr_fun fun m ↦ by
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        polytorusMonomial_apply, Pi.neg_apply]
      have hmode : (∏ j, poissonMode (halfEta η j) (m j)) =
          (∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) * ∏ j, (η j : ℂ) ^ (-m j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ poissonMode_half_mul_circle (η j) (m j)
      rw [hmode]; ring
  have hF_tay : HasSum (fun α : Fin n → ℕ ↦ (∏ j, halfEta η j ^ α j) • cF α) (F (halfEta η)) := by
    simpa only [Pi.zero_apply, sub_zero] using
      Complex.hasSum_holomorphicTaylorCoeff (c := 0) isOpen_ball hF_diff hR_pos hsub (hhalf_pi η)
  have hT_pt : HasSum (fun α : Fin n → ℕ ↦
      ((2⁻¹ : ℂ) • ((cF α * ∏ j, (2⁻¹ : ℂ) ^ α j) •
        polytorusMonomial (fun j ↦ (α j : ℤ)) +
        (star (cF α) * ∏ j, (2⁻¹ : ℂ) ^ α j) •
          polytorusMonomial (fun j ↦ -(α j : ℤ)))) η)
      ((F (halfEta η)).re : ℂ) := by
    refine ((hF_tay.mapL Complex.reCLM).mapL Complex.ofRealCLM).congr_fun fun α ↦ ?_
    have hprod : (∏ j, halfEta η j ^ α j) =
        (∏ j, (2⁻¹ : ℂ) ^ α j) * polytorusMonomial (fun j ↦ (α j : ℤ)) η := by
      simp only [halfEta, Pi.smul_apply, polytorusCoe_apply, smul_eq_mul, mul_pow,
        Finset.prod_mul_distrib, polytorusMonomial_apply, zpow_natCast]
    set w : ℂ := cF α * ((∏ j, (2⁻¹ : ℂ) ^ α j) *
      polytorusMonomial (fun j ↦ (α j : ℤ)) η)
    have hneg_mon : polytorusMonomial (fun j ↦ -(α j : ℤ)) η =
        star (polytorusMonomial (fun j ↦ (α j : ℤ)) η) :=
      polytorusMonomial_neg_apply (fun j ↦ (α j : ℤ)) η
    have hw_star : star w = star (cF α) * (∏ j, (2⁻¹ : ℂ) ^ α j) *
        polytorusMonomial (fun j ↦ -(α j : ℤ)) η := by
      rw [hneg_mon]
      simp only [w, star_mul', Complex.star_def, map_prod, map_pow, map_inv₀, map_ofNat]; ring
    change (2⁻¹ : ℂ) * ((cF α * ∏ j, (2⁻¹ : ℂ) ^ α j) *
        polytorusMonomial (fun j ↦ (α j : ℤ)) η +
        (star (cF α) * ∏ j, (2⁻¹ : ℂ) ^ α j) *
        polytorusMonomial (fun j ↦ -(α j : ℤ)) η) =
      (((∏ j, halfEta η j ^ α j) * cF α).re : ℂ)
    rw [hprod, show (∏ j, (2⁻¹ : ℂ) ^ α j) * polytorusMonomial (fun j ↦ (α j : ℤ)) η *
        cF α = w by ring, ← hw_star, show (cF α * ∏ j, (2⁻¹ : ℂ) ^ α j) *
        polytorusMonomial (fun j ↦ (α j : ℤ)) η = w by ring]
    simp only [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat, Complex.add_re, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> ring
  have hev_p : (∑' m : Fin n → ℤ, (polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) m *
        ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) • polytorusMonomial (-m)) η =
      (polydiscPoissonIntegral σ (halfEta η) : ℂ) :=
    (hp_sum.hasSum.mapL (ContinuousMap.evalCLM ℝ η)).unique hP_pt
  have hev_t : (∑' α : Fin n → ℕ, (2⁻¹ : ℂ) • ((cF α * ∏ j, (2⁻¹ : ℂ) ^ α j) •
        polytorusMonomial (fun j ↦ (α j : ℤ)) +
        (star (cF α) * ∏ j, (2⁻¹ : ℂ) ^ α j) •
          polytorusMonomial (fun j ↦ -(α j : ℤ)))) η =
      ((F (halfEta η)).re : ℂ) :=
    (ht_sum.hasSum.mapL (ContinuousMap.evalCLM ℝ η)).unique hT_pt
  rw [hev_p, hev_t, hPF (halfEta η) (hhalf_ball η)]

/-- **Rudin's Fourier--Stieltjes Characterization of RP-Measures.** A signed Borel measure $\sigma$
on $\mathbb{T}^n$ belongs to $RP(\mathbb{T}^n)$ if and only if $\widehat{\sigma}(k) = 0$ for every
mixed multi-index $k \in \mathbb{Z}^n$. -/
theorem isRPMeasure_iff_forall_isMixedMultiIndex {n : ℕ}
    {σ : SignedMeasure (Fin n → Circle)} :
    IsRPMeasure σ ↔
      ∀ k : Fin n → ℤ, IsMixedMultiIndex k →
        polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) k = 0 := by
  refine ⟨fun ⟨F, hF_diff, hPF⟩ k hk ↦ ?_, isRPMeasure_of_forall_isMixedMultiIndex⟩
  set μ : ComplexMeasure (Fin n → Circle) := VectorMeasure.scalarMeasureOfReal σ
  let R : Fin n → ℝ := fun _ ↦ 3 / 4
  have hR_pos (j : Fin n) : 0 < R j := by dsimp [R]; norm_num
  have hsub : (univ.pi fun j : Fin n ↦ closedBall (0 : ℂ) (R j)) ⊆ ball (0 : Fin n → ℂ) 1 :=
    fun w hw ↦ mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun j ↦
      (mem_closedBall_zero_iff.mp (hw j trivial)).trans_lt (by dsimp [R]; norm_num))
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun j ↦ isCompact_sphere (0 : ℂ) (R j))
    |>.exists_bound_of_continuousOn
      (hF_diff.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hsub))
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (F fun j ↦ (R j : ℂ))).trans (hM _ fun j _ ↦ by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (hR_pos j).le])
  let cF : (Fin n → ℕ) → ℂ := Complex.holomorphicTaylorCoeff F 0
  let tTerm (α : Fin n → ℕ) : C(Fin n → Circle, ℂ) :=
    (2⁻¹ : ℂ) • ((cF α * ∏ j, (2⁻¹ : ℂ) ^ α j) • polytorusMonomial (fun j ↦ (α j : ℤ)) +
      (star (cF α) * ∏ j, (2⁻¹ : ℂ) ^ α j) • polytorusMonomial (fun j ↦ -(α j : ℤ)))
  have ht_sum : Summable tTerm := summable_taylorReHalf cF hM_nn fun α ↦
    Complex.norm_holomorphicTaylorCoeff_le isOpen_ball hF_diff hR_pos hsub hM α
  let pTerm (m : Fin n → ℤ) : C(Fin n → Circle, ℂ) :=
    (polytorusFourierCoeff μ m * ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) • polytorusMonomial (-m)
  have hp_sum : Summable pTerm :=
    Summable.of_norm_bounded ((summable_prod_pow_natAbs (r := fun _ : Fin n ↦ (2⁻¹ : ℝ))
        (fun _ ↦ by positivity) (fun _ ↦ by norm_num)).mul_left (μ.variation.real Set.univ))
      fun m ↦ (ContinuousMap.norm_le _ (mul_nonneg measureReal_nonneg
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _))).mpr fun η ↦ by
          simp only [pTerm, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
            norm_polytorusMonomial_apply, mul_one, norm_prod, norm_pow, norm_inv,
            Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_right (norm_polytorusFourierCoeff_le μ m)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)
  have hsum_eq : (∑' m : Fin n → ℤ, pTerm m) = ∑' α : Fin n → ℕ, tTerm α :=
    tsum_poissonHalf_eq_tsum_taylorReHalf σ hF_diff hPF ht_sum hp_sum
  let J := haarMonomialPairingCLM n k
  obtain ⟨⟨i_pos, hi_pos⟩, ⟨j_neg, hj_neg⟩⟩ := isMixedMultiIndex_iff.mp hk
  have hJ_t_zero (α : Fin n → ℕ) : (0 : ℂ) = J (tTerm α) := by
    symm
    have hne₁ : (fun j ↦ (α j : ℤ)) + k ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 i_pos; simp at this; omega
    have hne₂ : (fun j ↦ -(α j : ℤ)) + k ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 j_neg; simp at this; omega
    let mG := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin n → Circle))
    have hmG : IsFiniteMeasure mG :=
      have : IsProbabilityMeasure mG := ⟨Measure.haarMeasure_self⟩
      inferInstance
    change ∫ η, tTerm α η * polytorusMonomial k η ∂mG = 0
    have hfun : (fun η ↦ tTerm α η * polytorusMonomial k η) =
        fun η ↦ ((2⁻¹ : ℂ) * (cF α * ∏ j, (2⁻¹ : ℂ) ^ α j)) *
            polytorusMonomial ((fun j ↦ (α j : ℤ)) + k) η +
          ((2⁻¹ : ℂ) * (star (cF α) * ∏ j, (2⁻¹ : ℂ) ^ α j)) *
            polytorusMonomial ((fun j ↦ -(α j : ℤ)) + k) η := by
      ext η; rw [polytorusMonomial_add, polytorusMonomial_add]
      simp only [tTerm, ContinuousMap.coe_smul, ContinuousMap.coe_add, Pi.smul_apply,
        Pi.add_apply, ContinuousMap.mul_apply, smul_eq_mul]; ring
    rw [hfun, integral_add
      ((integrable_of_continuous_polytorus mG
        (polytorusMonomial _).continuous).const_mul _)
      ((integrable_of_continuous_polytorus mG
        (polytorusMonomial _).continuous).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_haar_polytorusMonomial ((fun j ↦ (α j : ℤ)) + k),
      integral_haar_polytorusMonomial ((fun j ↦ -(α j : ℤ)) + k)]
    simp [hne₁, hne₂]
  have hRHS_zero : J (∑' α, tTerm α) = 0 :=
    ((ht_sum.hasSum.mapL J).congr_fun hJ_t_zero).unique hasSum_zero
  have hJ_p_eval (m : Fin n → ℤ) :
      (if m = k then polytorusFourierCoeff μ k * ∏ j, (2⁻¹ : ℂ) ^ (k j).natAbs else 0) =
        J (pTerm m) := by
    symm
    let mG := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Fin n → Circle))
    change ∫ η, ((polytorusFourierCoeff μ m * ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) *
        polytorusMonomial (-m) η) * polytorusMonomial k η ∂mG = _
    have hfun : (fun η ↦ ((polytorusFourierCoeff μ m * ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) *
        polytorusMonomial (-m) η) * polytorusMonomial k η) =
        fun η ↦ (polytorusFourierCoeff μ m * ∏ j, (2⁻¹ : ℂ) ^ (m j).natAbs) *
          polytorusMonomial (-m + k) η := by
      ext η; rw [polytorusMonomial_add, ContinuousMap.mul_apply, mul_assoc]
    rw [hfun, integral_const_mul, integral_haar_polytorusMonomial (-m + k)]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : -m + k ≠ 0 := fun h0 ↦ hmk (funext fun i ↦ by
        have hi := congr_fun h0 i; simp at hi; omega)
      simp [hmk, hne]
  have hLHS_eval : J (∑' m, pTerm m) =
      polytorusFourierCoeff μ k * ∏ j, (2⁻¹ : ℂ) ^ (k j).natAbs :=
    ((hp_sum.hasSum.mapL J).congr_fun hJ_p_eval).unique
      (hasSum_ite_eq k (polytorusFourierCoeff μ k * ∏ j, (2⁻¹ : ℂ) ^ (k j).natAbs))
  have hprod_eq_zero : polytorusFourierCoeff μ k * ∏ j, (2⁻¹ : ℂ) ^ (k j).natAbs = 0 := by
    rw [← hLHS_eval, hsum_eq, hRHS_zero]
  exact (mul_eq_zero.mp hprod_eq_zero).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (inv_ne_zero two_ne_zero))

/-- A finite positive Borel measure $\mu$ on $\mathbb{T}^n$ is a positive RP-measure if and only if
$\int_{\mathbb{T}^n} \chi^k \, d\mu = 0$ for every mixed multi-index $k \in \mathbb{Z}^n$. -/
theorem isPosRPMeasure_iff_forall_isMixedMultiIndex {n : ℕ}
    {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ] :
    IsPosRPMeasure μ ↔
      ∀ k : Fin n → ℤ, IsMixedMultiIndex k →
        ∫ ζ, polytorusMonomial k ζ ∂μ = 0 := by
  rw [isPosRPMeasure_iff_of_isFiniteMeasure, isRPMeasure_iff_forall_isMixedMultiIndex]
  simp_rw [polytorusFourierCoeff_scalarMeasureOfReal_toSignedMeasure]

end RudinCharacterization

/-! ### Dimension $n = 2$ Criterion -/

section DimensionTwo

private lemma polytorusMonomial_two_pos_neg (m₁ m₂ : ℕ) (ζ : Fin 2 → Circle) :
    polytorusMonomial ![(m₁ : ℤ), -(m₂ : ℤ)] ζ =
      (ζ 0 : ℂ) ^ m₁ * star (ζ 1 : ℂ) ^ m₂ := by
  rw [polytorusMonomial_apply, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zpow_natCast,
    zpow_neg, ← inv_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- In dimension $n = 2$, a signed Borel measure $\sigma$ on $\mathbb{T}^2$ belongs to
$RP(\mathbb{T}^2)$ if and only if $\widehat{\sigma}(m_1, -m_2) = 0$ for all integers
$m_1, m_2 \ge 1$. -/
theorem isRPMeasure_two_iff {σ : SignedMeasure (Fin 2 → Circle)} :
    IsRPMeasure σ ↔
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
        polytorusFourierCoeff (VectorMeasure.scalarMeasureOfReal σ) ![↑m₁, -(↑m₂ : ℤ)] = 0 := by
  rw [isRPMeasure_iff_forall_isMixedMultiIndex]
  refine ⟨fun h m₁ m₂ hm₁ hm₂ ↦ h ![↑m₁, -(↑m₂ : ℤ)]
    ⟨⟨0, by simp; omega⟩, ⟨1, by simp; omega⟩⟩, fun h k ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · omega
  · simp only [Fin.zero_eta, Fin.mk_one] at hi hj
    have hk_eq : k = ![((k 0).natAbs : ℤ), -((k 1).natAbs : ℤ)] := by
      ext x; fin_cases x
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega
    rw [hk_eq]; exact h (k 0).natAbs (k 1).natAbs (by omega) (by omega)
  · simp only [Fin.mk_one, Fin.zero_eta] at hi hj
    rw [← polytorusFourierCoeff_neg_scalarMeasureOfReal_eq_zero_iff]
    have hnk_eq : -k = ![((k 0).natAbs : ℤ), -((k 1).natAbs : ℤ)] := by
      ext x; fin_cases x
      · simp only [Fin.zero_eta, Pi.neg_apply, Matrix.cons_val_zero]; omega
      · simp only [Fin.mk_one, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega
    rw [hnk_eq]; exact h (k 0).natAbs (k 1).natAbs (by omega) (by omega)
  · omega

/-- Integral form of the $n = 2$ RP-measure characterization: $\sigma \in RP(\mathbb{T}^2)$ if and
only if $\int_{\mathbb{T}^2} \zeta_1^{m_1} \overline{\zeta_2}^{m_2} \, d\sigma(\zeta_1, \zeta_2) =
0$ for all $m_1, m_2 \ge 1$. -/
theorem isRPMeasure_two_iff_integral {σ : SignedMeasure (Fin 2 → Circle)} :
    IsRPMeasure σ ↔
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
        ∫ᵛ ζ, (ζ 0 : ℂ) ^ m₁ * star (ζ 1 : ℂ) ^ m₂
          ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ] = 0 := by
  rw [isRPMeasure_two_iff]
  simp_rw [polytorusFourierCoeff_def, polytorusMonomial_two_pos_neg]

/-- Positive-measure $n = 2$ criterion: a finite Borel measure $\mu$ on $\mathbb{T}^2$ is a
positive RP-measure if and only if $\int_{\mathbb{T}^2} \zeta_1^{m_1} \overline{\zeta_2}^{m_2} \,
d\mu(\zeta_1, \zeta_2) = 0$ for all $m_1, m_2 \ge 1$. -/
theorem isPosRPMeasure_two_iff {μ : Measure (Fin 2 → Circle)} [IsFiniteMeasure μ] :
    IsPosRPMeasure μ ↔
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
        ∫ ζ, (ζ 0 : ℂ) ^ m₁ * star (ζ 1 : ℂ) ^ m₂ ∂μ = 0 := by
  rw [isPosRPMeasure_iff_of_isFiniteMeasure, isRPMeasure_two_iff]
  simp_rw [polytorusFourierCoeff_scalarMeasureOfReal_toSignedMeasure, polytorusMonomial_two_pos_neg]

end DimensionTwo

/-! ### Last-Coordinate Conjugation Correspondence and $n = 1$ Sharpness -/

section ConjugationCorrespondence

/-- Total variation commutes with pushforward along `PaperLib.PolydiscBoundary.polytorusLastConj`:
$|((T_n)_*\sigma)| = (T_n)_*|\sigma|$. -/
theorem variation_map_polytorusLastConj {n : ℕ} {V : Type*} [TopologicalSpace V]
    [ENormedAddCommMonoid V] [T2Space V] (σ : VectorMeasure (Fin n → Circle) V) :
    (σ.map (polytorusLastConj n)).variation =
      Measure.map (polytorusLastConj n) σ.variation :=
  (polytorusLastConj n).toHomeomorph.isClosedEmbedding.measurableEmbedding.variation_map

/-- Converting a finite positive Borel measure on $\mathbb{T}^n$ to a signed measure commutes with
pushforward along `PaperLib.PolydiscBoundary.polytorusLastConj`. -/
theorem toSignedMeasure_map_polytorusLastConj {n : ℕ} (μ : Measure (Fin n → Circle))
    [IsFiniteMeasure μ] :
    (Measure.map (polytorusLastConj n) μ).toSignedMeasure =
      VectorMeasure.map μ.toSignedMeasure (polytorusLastConj n) := by
  have hm : Measurable (polytorusLastConj n) :=
    (polytorusLastConj n).continuous.measurable
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, VectorMeasure.map_apply _ hm hs,
    Measure.toSignedMeasure_apply_measurable (hm hs), map_measureReal_apply hm hs]

/-- Embedding a signed measure into complex measures commutes with pushforward along
`PaperLib.PolydiscBoundary.polytorusLastConj`. -/
theorem scalarMeasureOfReal_map_polytorusLastConj {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) :
    (VectorMeasure.scalarMeasureOfReal (VectorMeasure.map σ (polytorusLastConj n)) :
      ComplexMeasure (Fin n → Circle)) =
      VectorMeasure.map (VectorMeasure.scalarMeasureOfReal σ) (polytorusLastConj n) := by
  have hm : Measurable (polytorusLastConj n) :=
    (polytorusLastConj n).continuous.measurable
  ext s hs; simp [VectorMeasure.map_apply _ hm hs]

private lemma polytorusMonomial_comp_polytorusLastConj {n : ℕ} (k : Fin n → ℤ)
    (ζ : Fin n → Circle) :
    polytorusMonomial k (polytorusLastConj n ζ) =
      polytorusMonomial (fun i ↦ if i.1 + 1 = n then -k i else k i) ζ := by
  rw [polytorusMonomial_apply, polytorusMonomial_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 + 1 = n
  · have hc : polytorusLastConj n ζ i = (ζ i)⁻¹ := by simp [hi]
    rw [hc, Circle.coe_inv, inv_zpow, ← zpow_neg]; simp [hi]
  · have hc : polytorusLastConj n ζ i = ζ i := by simp [hi]
    rw [hc]; simp [hi]

/-- Fourier--Stieltjes coefficients of the pushforward along
`PaperLib.PolydiscBoundary.polytorusLastConj` flip the
sign of the last frequency coordinate. -/
theorem polytorusFourierCoeff_map_polytorusLastConj {n : ℕ}
    (μ : ComplexMeasure (Fin n → Circle)) (k : Fin n → ℤ) :
    polytorusFourierCoeff (VectorMeasure.map μ (polytorusLastConj n)) k =
      polytorusFourierCoeff μ (fun i ↦ if i.1 + 1 = n then -k i else k i) := by
  rw [polytorusFourierCoeff_def,
    (polytorusLastConj n).isometry.isClosedEmbedding.integral_map_vectorMeasure]
  simp_rw [polytorusMonomial_comp_polytorusLastConj]; rfl

/-- For $n \ge 2$, pushing any signed RP-measure $\sigma \in RP(\mathbb{T}^n)$ forward along
`PaperLib.PolydiscBoundary.polytorusLastConj` produces a signed measure annihilating
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {σ : SignedMeasure (Fin n → Circle)} (hσ : IsRPMeasure σ) :
    IsSignedAnnihilatingMeasure (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ))
      (VectorMeasure.map σ (polytorusLastConj n)) := by
  rw [isSignedAnnihilatingMeasure_iff, scalarMeasureOfReal_map_polytorusLastConj,
    isAnnihilatingMeasure_polydiscZeroAxesSubmodule_iff]
  intro α hα
  change polytorusFourierCoeff
    (VectorMeasure.map (VectorMeasure.scalarMeasureOfReal σ) (polytorusLastConj n))
    (fun i ↦ (α i : ℤ)) = 0
  rw [polytorusFourierCoeff_map_polytorusLastConj]
  refine isRPMeasure_iff_forall_isMixedMultiIndex.mp hσ _ ⟨⟨⟨0, by omega⟩, ?_⟩,
    ⟨⟨n - 1, by omega⟩, ?_⟩⟩
  · have h0 : (0 : ℕ) + 1 ≠ n := by omega
    have := hα ⟨0, by omega⟩; simp [h0]; omega
  · have hlast : n - 1 + 1 = n := by omega
    have := hα ⟨n - 1, by omega⟩; simp [hlast]; omega

/-- For $n \ge 2$, pushing any positive RP-measure $\mu$ on $\mathbb{T}^n$ forward along
`PaperLib.PolydiscBoundary.polytorusLastConj` produces a positive measure annihilating
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → Circle)} (hμ : IsPosRPMeasure μ) :
    IsPosAnnihilatingMeasure (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ))
      (Measure.map (polytorusLastConj n) μ) := by
  have := hμ.isFiniteMeasure
  rw [isPosAnnihilatingMeasure_iff_isSignedAnnihilatingMeasure,
    toSignedMeasure_map_polytorusLastConj]
  exact isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure hn
    (isPosRPMeasure_iff_of_isFiniteMeasure.mp hμ)

/-- In dimension $n = 2$, a signed Borel measure $\sigma$ on $\mathbb{T}^2$ belongs to
$RP(\mathbb{T}^2)$ if and only if $(T_2)_*\sigma$ annihilates $A_{\vec{0}}(\mathbb{T}^2)$. -/
theorem isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map
    {σ : SignedMeasure (Fin 2 → Circle)} :
    IsRPMeasure σ ↔
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ))
        (VectorMeasure.map σ (polytorusLastConj 2)) := by
  refine ⟨isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure (by decide), fun h ↦ ?_⟩
  rw [isSignedAnnihilatingMeasure_iff, scalarMeasureOfReal_map_polytorusLastConj,
    isAnnihilatingMeasure_polydiscZeroAxesSubmodule_iff] at h
  rw [isRPMeasure_two_iff]
  intro m₁ m₂ hm₁ hm₂
  have h0 : polytorusFourierCoeff
      (VectorMeasure.map (VectorMeasure.scalarMeasureOfReal σ) (polytorusLastConj 2))
      (fun i ↦ (![m₁, m₂] i : ℤ)) = 0 :=
    h ![m₁, m₂] fun i ↦ by fin_cases i <;> simp [hm₁, hm₂]
  rw [polytorusFourierCoeff_map_polytorusLastConj] at h0
  convert h0 using 2; ext i; fin_cases i <;> simp

/-- In dimension $n = 2$, a Borel measure $\mu$ on $\mathbb{T}^2$ is a positive RP-measure if and
only if $(T_2)_*\mu$ is a positive measure annihilating $A_{\vec{0}}(\mathbb{T}^2)$. -/
theorem isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map {μ : Measure (Fin 2 → Circle)} :
    IsPosRPMeasure μ ↔
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ))
        (Measure.map (polytorusLastConj 2) μ) := by
  refine ⟨isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure (by decide), fun h ↦ ?_⟩
  have hfin_map : IsFiniteMeasure (Measure.map (polytorusLastConj 2) μ) := h.1
  have hfin : IsFiniteMeasure μ := ⟨by
    have hm := (polytorusLastConj 2).continuous.measurable
    have huniv : (Measure.map (polytorusLastConj 2) μ) Set.univ = μ Set.univ := by
      rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact huniv ▸ hfin_map.measure_univ_lt_top⟩
  rw [isPosRPMeasure_iff_of_isFiniteMeasure, isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map,
    ← toSignedMeasure_map_polytorusLastConj,
    ← isPosAnnihilatingMeasure_iff_isSignedAnnihilatingMeasure]
  exact h

/-- In dimension $n = 1$, every signed Borel measure on $\mathbb{T}$ belongs to $RP(\mathbb{T})$. -/
theorem isRPMeasure_one (σ : SignedMeasure (Fin 1 → Circle)) : IsRPMeasure σ := by
  rw [isRPMeasure_iff_forall_isMixedMultiIndex]
  rintro k ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [Subsingleton.elim i j] at hi; omega

/-- The unit point mass $\delta_1$ on $\mathbb{T}^1$ is a positive RP-measure. -/
theorem isPosRPMeasure_dirac_one :
    IsPosRPMeasure (Measure.dirac (1 : Fin 1 → Circle)) :=
  isPosRPMeasure_iff_of_isFiniteMeasure.mpr (isRPMeasure_one _)

/-- Pushing the unit point mass $\delta_1$ on $\mathbb{T}^1$ forward along
`PaperLib.PolydiscBoundary.polytorusLastConj 1` fixes $\delta_1$. -/
theorem map_polytorusLastConj_dirac_one :
    Measure.map (polytorusLastConj 1) (Measure.dirac (1 : Fin 1 → Circle)) =
      Measure.dirac (1 : Fin 1 → Circle) := by
  rw [Measure.map_dirac' (polytorusLastConj 1).continuous.measurable]
  congr 1; ext i; simp

/-- Dimension-sharpness of the conjugation correspondence: on $\mathbb{T}^1$, the pushforward
$(T_1)_*\delta_1 = \delta_1$ of the positive RP-measure $\delta_1$ does not annihilate
$A_{\vec{0}}(\mathbb{T}^1)$. -/
theorem not_isPosAnnihilatingMeasure_map_polytorusLastConj_dirac_one :
    ¬ IsPosAnnihilatingMeasure
      (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ))
      (Measure.map (polytorusLastConj 1) (Measure.dirac (1 : Fin 1 → Circle))) := by
  intro h
  have hmem : polytorusDiagChar 1 ∈ polydiscZeroAxesSubmodule 1 :=
    ⟨1, (polydiscBoundaryAlg 1).one_mem, (mul_one _).symm⟩
  have h0 := h.2 (polytorusDiagChar 1) hmem
  rw [map_polytorusLastConj_dirac_one, integral_dirac] at h0
  simp at h0

end ConjugationCorrespondence

end PaperLib.PolydiscBoundary
