/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Bergman Kernel Asymptotic Expansion

This module formalizes orthonormal $L^2$-bases of finite-dimensional spaces of holomorphic sections
$H^0(X, L^{\otimes k})$, the diagonal and off-diagonal Bergman kernels $B_k(x)$, their unitary
basis-independence and extremal characterization $B_k(x) = \sup_{\|s\|_{L^2} = 1} |s(x)|_{h^k}^2$,
exact Bargmann–Fock ($\mathbb{C}^d$) and projective space ($\mathbb{P}^d(\mathbb{C})$) Bergman
kernels, the weighted polydisc sub-mean-value inequality, and the Tian–Zelditch expansion
$B_k(x) = k^d / \pi^d + O(k^{d - 1})$ with explicit leading constant and remainder control (under
the Kähler volume normalization $\omega = \frac{i}{2}\partial\bar\partial\varphi = \pi c_1(L, h)$).

## References

* G. Tian, *On a set of polarized Kähler metrics on algebraic manifolds*, J. Diff. Geom. **32**
  (1990), 99–130.
* S. Zelditch, *Szegő kernels and a theorem of Tian*, Internat. Math. Res. Notices **1998** (1998),
  317–331.
* X. Ma and G. Marinescu, *Holomorphic Morse Inequalities and Bergman Kernels*, Progress in
  Mathematics **254**, Birkhäuser, Basel, 2007.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ENNReal Topology

namespace PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing

/-! ### Section 1. Orthonormal $L^2$-Bases, Bergman Kernel, and Extremal Characterization -/

section AbstractBergman

section PointwiseNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise Hermitian squared norm `‖ev s‖ ^ 2 * w` of a section `s : H`. -/
@[expose] def sectionPointwiseNormSq (ev : H →ₗ[ℂ] ℂ) (w : ℝ) (s : H) : ℝ := ‖ev s‖ ^ 2 * w

/-- Nonnegativity of `sectionPointwiseNormSq` when `0 ≤ w`. -/
theorem sectionPointwiseNormSq_nonneg (ev : H →ₗ[ℂ] ℂ) {w : ℝ} (hw : 0 ≤ w) (s : H) :
    0 ≤ sectionPointwiseNormSq ev w s := mul_nonneg (sq_nonneg _) hw

/-- Quadratic scaling of `sectionPointwiseNormSq` under complex scalars. -/
theorem sectionPointwiseNormSq_smul (ev : H →ₗ[ℂ] ℂ) (w : ℝ) (c : ℂ) (s : H) :
    sectionPointwiseNormSq ev w (c • s) = ‖c‖ ^ 2 * sectionPointwiseNormSq ev w s := by
  simp only [sectionPointwiseNormSq, map_smul, smul_eq_mul, norm_mul, mul_pow]; ring

/-- Diagonal Bergman kernel `∑ i, |s_i(x)|_{h^k}^2` in an orthonormal $L^2$-basis `b`. -/
@[expose] def bergmanKernelOnBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (ev : H →ₗ[ℂ] ℂ) (w : ℝ) : ℝ := ∑ i : ι, sectionPointwiseNormSq ev w (b i)

/-- Off-diagonal Bergman kernel `(∑ i, s_i(x) * conj (s_i(y))) * √(w₁ * w₂)` in basis `b`. -/
@[expose] def bergmanOffDiagOnBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (ev₁ ev₂ : H →ₗ[ℂ] ℂ) (w₁ w₂ : ℝ) : ℂ :=
  (∑ i : ι, ev₁ (b i) * conj (ev₂ (b i))) * (Real.sqrt (w₁ * w₂) : ℂ)

/-- **Global Riemann–Roch trace identity**: integrating the diagonal Bergman kernel of an
$L^2$-orthonormal basis yields `Fintype.card ι`. -/
theorem integral_bergmanKernelOnBasis_eq_card {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (b : OrthonormalBasis ι ℂ H) (ev : X → H →ₗ[ℂ] ℂ) (w : X → ℝ)
    (hint : ∀ i : ι, Integrable (fun x ↦ sectionPointwiseNormSq (ev x) (w x) (b i)) μ)
    (hunit : ∀ i : ι, ∫ x, sectionPointwiseNormSq (ev x) (w x) (b i) ∂μ = 1) :
    ∫ x, bergmanKernelOnBasis b (ev x) (w x) ∂μ = (Fintype.card ι : ℝ) := by
  simp_rw [bergmanKernelOnBasis]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]; simp [hunit]

end PointwiseNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Riesz representing peak vector `K_x ∈ H` satisfying `⟪K_x, s⟫_ℂ = ev s`. -/
@[expose] def bergmanRieszRep (ev : H →ₗ[ℂ] ℂ) : H :=
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  (InnerProductSpace.toDual ℂ H).symm ev.toContinuousLinearMap

/-- Reproducing property of `bergmanRieszRep`: `⟪bergmanRieszRep ev, s⟫_ℂ = ev s`. -/
@[simp] theorem inner_bergmanRieszRep (ev : H →ₗ[ℂ] ℂ) (s : H) :
    inner ℂ (bergmanRieszRep ev) s = ev s := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  unfold bergmanRieszRep; rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- `bergmanRieszRep ev = 0` if and only if `ev = 0`. -/
theorem bergmanRieszRep_eq_zero_iff (ev : H →ₗ[ℂ] ℂ) : bergmanRieszRep ev = 0 ↔ ev = 0 :=
  ⟨fun h ↦ LinearMap.ext fun s ↦ by rw [← inner_bergmanRieszRep, h, inner_zero_left]; rfl,
   fun h ↦ h ▸ inner_self_eq_zero (𝕜 := ℂ).mp (by rw [inner_bergmanRieszRep]; rfl)⟩

/-- Basis-independent diagonal Bergman kernel `B(x) = ‖K_x‖² * w`. -/
@[expose] def bergmanKernel (ev : H →ₗ[ℂ] ℂ) (w : ℝ) : ℝ := ‖bergmanRieszRep ev‖ ^ 2 * w

private lemma bergmanKernel_eq_zero_of_ev_zero {ev : H →ₗ[ℂ] ℂ} (h : ev = 0) (w : ℝ) :
    bergmanKernel ev w = 0 := by simp [bergmanKernel, (bergmanRieszRep_eq_zero_iff ev).mpr h]

/-- **Parseval / basis-independence theorem**: for every orthonormal $L^2$-basis `b` of `H`,
`bergmanKernelOnBasis b ev w = bergmanKernel ev w`. -/
@[simp] theorem bergmanKernelOnBasis_eq_bergmanKernel {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (ev : H →ₗ[ℂ] ℂ) (w : ℝ) :
    bergmanKernelOnBasis b ev w = bergmanKernel ev w := by
  rw [bergmanKernelOnBasis, bergmanKernel]
  simp_rw [sectionPointwiseNormSq, ← Finset.sum_mul, ← inner_bergmanRieszRep]
  congr 1; simpa only [norm_inner_symm] using b.sum_sq_norm_inner_right (bergmanRieszRep ev)

/-- Orthonormal-basis sum expansion `bergmanKernel ev w = (∑ i, ‖ev (b i)‖²) * w`. -/
theorem bergmanKernel_eq_sum_mul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (ev : H →ₗ[ℂ] ℂ) (w : ℝ) :
    bergmanKernel ev w = (∑ i : ι, ‖ev (b i)‖ ^ 2) * w := by
  rw [← bergmanKernelOnBasis_eq_bergmanKernel b, bergmanKernelOnBasis, Finset.sum_mul]; rfl

/-- **Unitary basis-independence**: any two orthonormal $L^2$-bases give the same Bergman kernel. -/
theorem bergmanKernelOnBasis_eq_of_orthonormalBasis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H) (b₂ : OrthonormalBasis ι₂ ℂ H) (ev : H →ₗ[ℂ] ℂ) (w : ℝ) :
    bergmanKernelOnBasis b₁ ev w = bergmanKernelOnBasis b₂ ev w := by
  rw [bergmanKernelOnBasis_eq_bergmanKernel, bergmanKernelOnBasis_eq_bergmanKernel]

/-- **Off-diagonal reproducing identity**:
`bergmanOffDiagOnBasis b ev₁ ev₂ w₁ w₂ = ⟪K₁, K₂⟫_ℂ * √(w₁ * w₂)`. -/
theorem bergmanOffDiagOnBasis_eq_inner_riesz {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (ev₁ ev₂ : H →ₗ[ℂ] ℂ) (w₁ w₂ : ℝ) :
    bergmanOffDiagOnBasis b ev₁ ev₂ w₁ w₂ =
      inner ℂ (bergmanRieszRep ev₁) (bergmanRieszRep ev₂) * (Real.sqrt (w₁ * w₂) : ℂ) := by
  rw [bergmanOffDiagOnBasis]; congr 1
  simp_rw [← inner_bergmanRieszRep ev₁, ← inner_bergmanRieszRep ev₂, inner_conj_symm]
  exact b.sum_inner_mul_inner (bergmanRieszRep ev₁) (bergmanRieszRep ev₂)

/-- Hermitian conjugate symmetry of the off-diagonal Bergman kernel. -/
theorem bergmanOffDiagOnBasis_conj_symm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (ev₁ ev₂ : H →ₗ[ℂ] ℂ) (w₁ w₂ : ℝ) :
    conj (bergmanOffDiagOnBasis b ev₁ ev₂ w₁ w₂) = bergmanOffDiagOnBasis b ev₂ ev₁ w₂ w₁ := by
  rw [bergmanOffDiagOnBasis_eq_inner_riesz, bergmanOffDiagOnBasis_eq_inner_riesz,
    map_mul, inner_conj_symm, Complex.conj_ofReal, mul_comm w₁ w₂]

/-- Off-diagonal Cauchy–Schwarz bound `‖B(x, y)‖² ≤ B(x) * B(y)` for `0 ≤ w₁, 0 ≤ w₂`. -/
theorem norm_sq_bergmanOffDiagOnBasis_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (ev₁ ev₂ : H →ₗ[ℂ] ℂ) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    ‖bergmanOffDiagOnBasis b ev₁ ev₂ w₁ w₂‖ ^ 2 ≤ bergmanKernel ev₁ w₁ * bergmanKernel ev₂ w₂ := by
  rw [bergmanOffDiagOnBasis_eq_inner_riesz, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hw₁ hw₂),
    bergmanKernel, bergmanKernel]
  have hcs : ‖inner ℂ (bergmanRieszRep ev₁) (bergmanRieszRep ev₂)‖ ^ 2 ≤
      ‖bergmanRieszRep ev₁‖ ^ 2 * ‖bergmanRieszRep ev₂‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  nlinarith [mul_nonneg hw₁ hw₂]

/-- Nonnegativity of `bergmanKernel ev w` when `0 ≤ w`. -/
theorem bergmanKernel_nonneg (ev : H →ₗ[ℂ] ℂ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ bergmanKernel ev w := mul_nonneg (sq_nonneg _) hw

/-- Positivity criterion: for `0 ≤ w`, `0 < bergmanKernel ev w ↔ ev ≠ 0 ∧ 0 < w`. -/
theorem bergmanKernel_pos_iff (ev : H →ₗ[ℂ] ℂ) {w : ℝ} (hw : 0 ≤ w) :
    0 < bergmanKernel ev w ↔ ev ≠ 0 ∧ 0 < w := by
  rw [bergmanKernel, mul_pos_iff]
  refine ⟨?_, fun ⟨hev, hwpos⟩ ↦ Or.inl ⟨sq_pos_of_pos (norm_pos_iff.mpr
    (mt (bergmanRieszRep_eq_zero_iff ev).mp hev)), hwpos⟩⟩
  rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
  · exact ⟨fun hev ↦ by rw [(bergmanRieszRep_eq_zero_iff ev).mpr hev] at h1; norm_num at h1, h2⟩
  · linarith

/-- **Pointwise Cauchy–Schwarz evaluation bound**: `|s(x)|_{h^k}² ≤ B_k(x) * ‖s‖_{L²}²`. -/
theorem sectionPointwiseNormSq_le_bergmanKernel_mul (ev : H →ₗ[ℂ] ℂ) {w : ℝ} (hw : 0 ≤ w)
    (s : H) : sectionPointwiseNormSq ev w s ≤ bergmanKernel ev w * ‖s‖ ^ 2 := by
  rw [sectionPointwiseNormSq, bergmanKernel, ← inner_bergmanRieszRep]
  have hcs : ‖inner ℂ (bergmanRieszRep ev) s‖ ^ 2 ≤ ‖bergmanRieszRep ev‖ ^ 2 * ‖s‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  nlinarith

/-- **Peak section existence**: if `ev ≠ 0`, there exists a unit-norm peak section `s` (witnessed
by `‖K_x‖⁻¹ • K_x`) attaining `|s(x)|_{h^k}² = B_k(x)`. -/
theorem exists_unit_peakSection {ev : H →ₗ[ℂ] ℂ} (hev : ev ≠ 0) (w : ℝ) :
    ∃ s : H, ‖s‖ = 1 ∧ sectionPointwiseNormSq ev w s = bergmanKernel ev w := by
  set K := bergmanRieszRep ev
  have hKn : 0 < ‖K‖ := norm_pos_iff.mpr (mt (bergmanRieszRep_eq_zero_iff ev).mp hev)
  refine ⟨((‖K‖⁻¹ : ℝ) : ℂ) • K, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hKn.le),
      inv_mul_cancel₀ hKn.ne']
  · rw [sectionPointwiseNormSq, bergmanKernel, ← inner_bergmanRieszRep]
    change ‖inner ℂ K (((‖K‖⁻¹ : ℝ) : ℂ) • K)‖ ^ 2 * w = ‖K‖ ^ 2 * w
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hKn.le), abs_of_pos hKn,
      show ‖K‖⁻¹ * ‖K‖ ^ 2 = ‖K‖ by field_simp [hKn.ne']]

/-- **Extremal characterization on the $L^2$ unit sphere**: for nontrivial `H` and `0 ≤ w`,
`B_k(x) = sup_{‖s‖ = 1} |s(x)|_{h^k}²`. -/
theorem bergmanKernel_eq_sSup_unitSphere [Nontrivial H] (ev : H →ₗ[ℂ] ℂ) {w : ℝ} (hw : 0 ≤ w) :
    bergmanKernel ev w =
      sSup {r : ℝ | ∃ s : H, ‖s‖ = 1 ∧ r = sectionPointwiseNormSq ev w s} := by
  set S : Set ℝ := {r : ℝ | ∃ s : H, ‖s‖ = 1 ∧ r = sectionPointwiseNormSq ev w s}
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    exact ⟨_, ((‖v‖⁻¹ : ℝ) : ℂ) • v, by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne'], rfl⟩
  have hle : ∀ r ∈ S, r ≤ bergmanKernel ev w := fun _ ⟨s, hs, hr⟩ ↦ hr ▸ by
    simpa [hs] using sectionPointwiseNormSq_le_bergmanKernel_mul ev hw s
  refine le_antisymm ?_ (csSup_le hne hle)
  by_cases hev : ev = 0
  · obtain ⟨_, ⟨s, hs, rfl⟩⟩ := hne; rw [bergmanKernel_eq_zero_of_ev_zero hev]
    exact (sectionPointwiseNormSq_nonneg ev hw s).trans (le_csSup ⟨_, hle⟩ ⟨s, hs, rfl⟩)
  · obtain ⟨s, hs, hp⟩ := exists_unit_peakSection hev w; exact hp ▸ le_csSup ⟨_, hle⟩ ⟨s, hs, rfl⟩

/-- **Extremal characterization on the $L^2$ closed unit ball**:
`B_k(x) = sup_{‖s‖ ≤ 1} |s(x)|_{h^k}²` for every `H` and `0 ≤ w`. -/
theorem bergmanKernel_eq_sSup_unitBall (ev : H →ₗ[ℂ] ℂ) {w : ℝ} (hw : 0 ≤ w) :
    bergmanKernel ev w =
      sSup {r : ℝ | ∃ s : H, ‖s‖ ≤ 1 ∧ r = sectionPointwiseNormSq ev w s} := by
  set S : Set ℝ := {r : ℝ | ∃ s : H, ‖s‖ ≤ 1 ∧ r = sectionPointwiseNormSq ev w s}
  have hne : S.Nonempty := ⟨0, 0, by simp, by simp [sectionPointwiseNormSq]⟩
  have hle : ∀ r ∈ S, r ≤ bergmanKernel ev w := fun _ ⟨s, hs, hr⟩ ↦ hr ▸
    (sectionPointwiseNormSq_le_bergmanKernel_mul ev hw s).trans
      (mul_le_of_le_one_right (bergmanKernel_nonneg ev hw) (by nlinarith [norm_nonneg s]))
  refine le_antisymm ?_ (csSup_le hne hle)
  by_cases hev : ev = 0
  · rw [bergmanKernel_eq_zero_of_ev_zero hev]
    exact le_csSup ⟨_, hle⟩ ⟨0, by simp, by simp [sectionPointwiseNormSq]⟩
  · obtain ⟨s, hs, hp⟩ := exists_unit_peakSection hev w
    exact hp ▸ le_csSup ⟨_, hle⟩ ⟨s, hs.le, rfl⟩

/-- **Subspace monotonicity**: restricting to `V ≤ H` can only decrease the Bergman kernel. -/
theorem bergmanKernel_mono_submodule (V : Submodule ℂ H) (ev : H →ₗ[ℂ] ℂ) {w : ℝ} (hw : 0 ≤ w) :
    bergmanKernel (ev.comp V.subtype) w ≤ bergmanKernel ev w := by
  by_cases hev : ev.comp V.subtype = 0
  · rw [bergmanKernel_eq_zero_of_ev_zero hev]; exact bergmanKernel_nonneg ev hw
  · obtain ⟨s, hs, hpeak⟩ := exists_unit_peakSection hev w; rw [← hpeak]
    simpa [sectionPointwiseNormSq, show ‖(s : H)‖ = 1 by simpa using hs] using
      sectionPointwiseNormSq_le_bergmanKernel_mul ev hw (s : H)

/-- **Metric distortion comparison**: if `T : H₁ ≃ₗ[ℂ] H₂` intertwines `ev₂ (T s) = ev₁ s` and
satisfies `c * ‖s‖² ≤ ‖T s‖²` (`0 < c`), then `bergmanKernel ev₂ w ≤ c⁻¹ * bergmanKernel ev₁ w`. -/
theorem bergmanKernel_le_of_norm_sq_comparison
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (T : H₁ ≃ₗ[ℂ] H₂) (ev₁ : H₁ →ₗ[ℂ] ℂ) (ev₂ : H₂ →ₗ[ℂ] ℂ)
    (hev : ∀ s : H₁, ev₂ (T s) = ev₁ s) {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w)
    (hnorm : ∀ s : H₁, c * ‖s‖ ^ 2 ≤ ‖T s‖ ^ 2) :
    bergmanKernel ev₂ w ≤ c⁻¹ * bergmanKernel ev₁ w := by
  by_cases h2 : ev₂ = 0
  · rw [bergmanKernel_eq_zero_of_ev_zero h2]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (bergmanKernel_nonneg ev₁ hw)
  · obtain ⟨s₂, hs₂, hpeak⟩ := exists_unit_peakSection h2 w; set s₁ : H₁ := T.symm s₂
    have hs₁ : ‖s₁‖ ^ 2 ≤ c⁻¹ := by
      have h1 := hnorm s₁; rw [LinearEquiv.apply_symm_apply, hs₂, one_pow] at h1
      rw [← one_div, le_div_iff₀ hc]; linarith
    rw [← hpeak, sectionPointwiseNormSq, show ev₂ s₂ = ev₁ s₁ by simpa [s₁] using hev s₁]
    exact ((sectionPointwiseNormSq_le_bergmanKernel_mul ev₁ hw s₁).trans
      (mul_le_mul_of_nonneg_left hs₁ (bergmanKernel_nonneg ev₁ hw))).trans_eq (mul_comm _ _)

end AbstractBergman

/-! ### Section 2. Exact Bargmann–Fock and Projective Space $\mathbb{P}^d$ Bergman Kernels -/

section ExactModels

/-- Squared Euclidean norm `∑ j : Fin d, ‖z j‖²` on `ℂ^d`. -/
@[expose] def euclidNormSq (d : ℕ) (z : Fin d → ℂ) : ℝ := ∑ j : Fin d, ‖z j‖ ^ 2

/-- Nonnegativity of `euclidNormSq d z`. -/
theorem euclidNormSq_nonneg (d : ℕ) (z : Fin d → ℂ) : 0 ≤ euclidNormSq d z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `euclidNormSq d 0 = 0`. -/
@[simp] theorem euclidNormSq_zero (d : ℕ) : euclidNormSq d 0 = 0 := by simp [euclidNormSq]

/-- Coordinate split `euclidNormSq (d + 1) (Fin.cons c z) = ‖c‖² + ∑ j, ‖z j‖²`. -/
theorem euclidNormSq_cons (d : ℕ) (c : ℂ) (z : Fin d → ℂ) :
    euclidNormSq (d + 1) (Fin.cons c z) = ‖c‖ ^ 2 + ∑ j : Fin d, ‖z j‖ ^ 2 := by
  simp [euclidNormSq, Fin.sum_univ_succ]

/-- Scalar scaling `euclidNormSq d (c • z) = ‖c‖² * euclidNormSq d z`. -/
theorem euclidNormSq_smul (d : ℕ) (c : ℂ) (z : Fin d → ℂ) :
    euclidNormSq d (c • z) = ‖c‖ ^ 2 * euclidNormSq d z := by
  simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma radial_gaussian_moment (a : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ r : ℝ in Ioi (0 : ℝ), 2 * r ^ (2 * a + 1) * Real.exp (-t * r ^ 2) =
      (a.factorial : ℝ) / t ^ (a + 1) := by
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ y ^ a * Real.exp (-(t * y))) (p := (2 : ℝ)) zero_lt_two
  rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi a ht] at hsub
  exact (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
    rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, ← pow_mul,
      neg_mul]; ring).trans hsub

private lemma angular_cexp_integral_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ θ : ℝ in Ioo (-Real.pi) Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hmC : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
        (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (m : ℂ) * (s : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * Complex.I)
    simpa [hmC] using h1.cexp.div_const ((m : ℂ) * Complex.I)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi),
    show Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
      Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) from by
        rw [Complex.ofReal_neg, Complex.exp_eq_exp_iff_exists_int]; exact ⟨m, by ring⟩, sub_self]

/-- Integrability of `‖w‖ ^ m * exp (-t * ‖w‖²)` on `ℂ` for `0 < t`. -/
theorem integrable_complex_pow_mul_exp_neg_sq (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ m * Real.exp (-t * ‖w‖ ^ 2)) volume := by
  have h1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ m * Real.exp (-t * x ^ 2)) volume := by
    simp_rw [show ∀ x : ℝ, (1 + x ^ 2) ^ m * Real.exp (-t * x ^ 2) =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (x ^ (2 * j) * Real.exp (-t * x ^ 2))
      from fun x ↦ by
        rw [add_comm 1 (x ^ 2), add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, ← pow_mul]; ring]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hr := integrable_rpow_mul_exp_neg_mul_sq ht (s := ((2 * j : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * j)])
    simp_rw [Real.rpow_natCast] at hr; exact hr.const_mul _
  refine ((Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr (by
      rw [Measure.volume_eq_prod]; exact h1.mul_prod h1)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun w ↦ ?_)
  have hle : ‖w‖ ≤ (1 + w.re ^ 2) * (1 + w.im ^ 2) := le_of_sq_le_sq (by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg (w.re * w.im)]) (by positivity)
  dsimp only [Function.comp_apply, Complex.measurableEquivRealProd_apply]
  rw [Real.norm_of_nonneg (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    show -t * (w.re * w.re + w.im * w.im) = -t * w.re ^ 2 + -t * w.im ^ 2 by ring, Real.exp_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hle m)
    (by positivity)).trans_eq (by rw [mul_pow]; ring)

private lemma integral_conj_pow_mul_pow_exp_neg_sq (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ w : ℂ, conj (w ^ a) * w ^ b * (Real.exp (-t * ‖w‖ ^ 2) : ℂ) =
      if a = b then ((Real.pi * (a.factorial : ℝ) / t ^ (a + 1) : ℝ) : ℂ) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 • (conj (Complex.polarCoord.symm p ^ a) *
      Complex.polarCoord.symm p ^ b * (Real.exp (-t * ‖Complex.polarCoord.symm p‖ ^ 2) : ℂ)))
      (fun p : ℝ × ℝ ↦ ((p.1 ^ (a + b + 1) * Real.exp (-t * p.1 ^ 2) : ℝ) : ℂ) *
        Complex.exp ((((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := fun ⟨r, θ⟩ hp ↦ by
    have hp_eq : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    dsimp only
    rw [Complex.real_smul, Complex.norm_polarCoord_symm, abs_of_pos hp.1, hp_eq, mul_pow, mul_pow,
      map_mul, map_pow, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, show conj ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) by simp]
    have hexp : Complex.exp ((a : ℂ) * -((θ : ℂ) * Complex.I)) *
        Complex.exp ((b : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp ((((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; push_cast; rw [pow_add, pow_add, pow_one]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul
      (fun r : ℝ ↦ ((r ^ (a + b + 1) * Real.exp (-t * r ^ 2) : ℝ) : ℂ))
      (fun θ : ℝ ↦ Complex.exp ((((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, sub_self, Int.cast_zero]
    simp only [zero_mul, Complex.exp_zero, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), Complex.real_smul, mul_one]
    have hc : (∫ r : ℝ in Ioi (0 : ℝ), ((r ^ (2 * a + 1) * Real.exp (-t * r ^ 2) : ℝ) : ℂ)) =
        ((∫ r : ℝ in Ioi (0 : ℝ), r ^ (2 * a + 1) * Real.exp (-t * r ^ 2) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
    rw [hc]; simp_rw [show ∀ r : ℝ, r ^ (2 * a + 1) * Real.exp (-t * r ^ 2) =
      (1 / 2 : ℝ) * (2 * r ^ (2 * a + 1) * Real.exp (-t * r ^ 2)) from fun _ ↦ by ring]
    rw [integral_const_mul, radial_gaussian_moment a ht]; push_cast; ring
  · rw [ite_eq_right hab, angular_cexp_integral_eq_zero (sub_ne_zero.mpr (by omega)), mul_zero]

/-- **Exact 1D complex Gaussian monomial integral**:
`∫ w : ℂ, ‖w‖ ^ (2 * a) * exp (-t * ‖w‖²) = π * a! / t ^ (a + 1)`. -/
theorem integral_complex_pow_mul_exp_neg_sq (a : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ w : ℂ, ‖w‖ ^ (2 * a) * Real.exp (-t * ‖w‖ ^ 2) =
      Real.pi * (a.factorial : ℝ) / t ^ (a + 1) := by
  have h := integral_conj_pow_mul_pow_exp_neg_sq a a ht; rw [ite_eq_left rfl] at h
  simp_rw [show ∀ w : ℂ, conj (w ^ a) * w ^ a * (Real.exp (-t * ‖w‖ ^ 2) : ℂ) =
    ((‖w‖ ^ (2 * a) * Real.exp (-t * ‖w‖ ^ 2) : ℝ) : ℂ) from fun w ↦ by
      rw [mul_comm (conj (w ^ a)), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
        mul_comm a 2]; push_cast; rfl] at h
  exact Complex.ofReal_injective ((integral_ofReal (𝕜 := ℂ) :
    (∫ w : ℂ, ((‖w‖ ^ (2 * a) * Real.exp (-t * ‖w‖ ^ 2) : ℝ) : ℂ)) = _).symm.trans h)

/-- **Exact 1D complex Gaussian integral on a disc**:
`∫ w in ball 0 r, exp (-t * ‖w‖²) = (π / t) * (1 - exp (-t * r²))`. -/
theorem integral_ball_exp_neg_sq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫ w in Metric.ball (0 : ℂ) r, Real.exp (-t * ‖w‖ ^ 2) =
      (Real.pi / t) * (1 - Real.exp (-t * r ^ 2)) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) r).indicator
      (fun z ↦ Real.exp (-t * ‖z‖ ^ 2)) (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ ((Ioo (0 : ℝ) r).indicator (fun s ↦ s * Real.exp (-t * s ^ 2)) p.1) * 1)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := fun ⟨s, θ⟩ hp ↦ by
    dsimp only; have hn : ‖(Complex.polarCoord.symm (s, θ) : ℂ)‖ = s := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    by_cases hsr : s < r
    · rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr (hn.trans_lt hsr)),
        Set.indicator_of_mem (⟨hp.1, hsr⟩ : s ∈ Ioo 0 r), smul_eq_mul, mul_one, hn]
    · rw [Set.indicator_of_notMem (fun hm ↦ hsr (hn ▸ mem_ball_zero_iff.mp hm)),
        Set.indicator_of_notMem (fun hm : s ∈ Ioo 0 r ↦ hsr hm.2), smul_zero, zero_mul]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul (fun s : ℝ ↦
      (Ioo (0 : ℝ) r).indicator (fun u ↦ u * Real.exp (-t * u ^ 2)) s) (fun _ : ℝ ↦ (1 : ℝ))]
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),
    smul_eq_mul, mul_one]
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -(2 * t)⁻¹ * Real.exp (-t * s ^ 2)) (fun u _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ -t * s ^ 2) (-2 * t * u) u := by
          convert (hasDerivAt_pow 2 u).const_mul (-t) using 1; ring
        convert h1.exp.const_mul (-(2 * t)⁻¹) using 1; field_simp [ht.ne'])
      (Continuous.intervalIntegrable (by fun_prop) 0 r)]
  simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]; field_simp [ht.ne']; ring

/-- **Exact $d$-dimensional Bargmann–Fock Gaussian monomial orthogonality and norm formula**:
`∫ z : ℂ^d, conj (z^α) * z^β * exp (-t ‖z‖²) = δ_{α,β} * π^d * (∏ α_j!) / t^(|α| + d)`. -/
theorem integral_fock_monomial_orth (d : ℕ) (α β : Fin d → ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ z : Fin d → ℂ, (conj (∏ j, z j ^ α j) * (∏ j, z j ^ β j)) *
        (Real.exp (-t * euclidNormSq d z) : ℂ) =
      if α = β then
        ((Real.pi ^ d * (∏ j, ((α j).factorial : ℝ)) / t ^ ((∑ j, α j) + d) : ℝ) : ℂ)
      else 0 := by
  simp_rw [show ∀ z : Fin d → ℂ,
    (conj (∏ j, z j ^ α j) * (∏ j, z j ^ β j)) * (Real.exp (-t * euclidNormSq d z) : ℂ) =
      ∏ j : Fin d, (conj (z j ^ α j) * z j ^ β j * (Real.exp (-t * ‖z j‖ ^ 2) : ℂ)) from fun z ↦ by
        rw [euclidNormSq, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, map_prod,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun (j : Fin d) (w : ℂ) ↦ conj (w ^ α j) * w ^ β j * (Real.exp (-t * ‖w‖ ^ 2) : ℂ))]
  simp_rw [integral_conj_pow_mul_pow_exp_neg_sq _ _ ht]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte, ← Complex.ofReal_prod]; congr 1
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · rw [ite_eq_right hαβ]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hαβ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- **Exact $d$-dimensional Bargmann–Fock real monomial $L^2$-norm squared**:
`∫ z : ℂ^d, (∏ j, ‖z j‖^(2 α_j)) * exp (-t ‖z‖²) = π^d * (∏ α_j!) / t^(|α| + d)`. -/
theorem integral_fock_monomial_norm_sq (d : ℕ) (α : Fin d → ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ z : Fin d → ℂ, (∏ j : Fin d, ‖z j‖ ^ (2 * α j)) * Real.exp (-t * euclidNormSq d z) =
      Real.pi ^ d * (∏ j : Fin d, ((α j).factorial : ℝ)) / t ^ ((∑ j : Fin d, α j) + d) := by
  have h := integral_fock_monomial_orth d α α ht
  rw [ite_eq_left rfl] at h
  simp_rw [show ∀ z : Fin d → ℂ,
    (conj (∏ j, z j ^ α j) * (∏ j, z j ^ α j)) * (Real.exp (-t * euclidNormSq d z) : ℂ) =
      (((∏ j : Fin d, ‖z j‖ ^ (2 * α j)) * Real.exp (-t * euclidNormSq d z) : ℝ) : ℂ)
    from fun z ↦ by
      rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prod,
        ← Finset.prod_pow]
      simp_rw [norm_pow, ← pow_mul, mul_comm _ 2]; push_cast; rfl] at h
  exact Complex.ofReal_injective ((integral_ofReal (𝕜 := ℂ) :
    (∫ z : Fin d → ℂ, (((∏ j : Fin d, ‖z j‖ ^ (2 * α j)) *
      Real.exp (-t * euclidNormSq d z) : ℝ) : ℂ)) = _).symm.trans h)

/-- Truncated Bargmann–Fock diagonal Bergman kernel on `ℂ^d` summing orthonormal monomials with
coordinate degrees `< N`. -/
@[expose] def fockTruncatedBergmanKernel (d N : ℕ) (k : ℝ) (z : Fin d → ℂ) : ℝ :=
  ∏ j : Fin d, ((k / Real.pi) * Real.exp (-k * ‖z j‖ ^ 2) *
    ∑ m ∈ Finset.range N, (k * ‖z j‖ ^ 2) ^ m / (m.factorial : ℝ))

/-- At `z = 0`, `fockTruncatedBergmanKernel d N k 0 = (k / π) ^ d` for every `N ≥ 1`. -/
theorem fockTruncatedBergmanKernel_zero (d : ℕ) {N : ℕ} (hN : 1 ≤ N) (k : ℝ) :
    fockTruncatedBergmanKernel d N k 0 = (k / Real.pi) ^ d := by
  unfold fockTruncatedBergmanKernel
  have hsum : ∑ m ∈ Finset.range N, (0 : ℝ) ^ m / (m.factorial : ℝ) = 1 :=
    (Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [zero_pow hm])
      (fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr hN)))).trans (by simp)
  simp [hsum, div_pow]

/-- Uniform upper bound: `fockTruncatedBergmanKernel d N k z ≤ (k / π) ^ d` for all `k ≥ 0`. -/
theorem fockTruncatedBergmanKernel_le (d N : ℕ) {k : ℝ} (hk : 0 ≤ k) (z : Fin d → ℂ) :
    fockTruncatedBergmanKernel d N k z ≤ (k / Real.pi) ^ d := by
  unfold fockTruncatedBergmanKernel
  refine (Finset.prod_le_prod₀ (g := fun _ ↦ k / Real.pi) (fun j _ ↦ mul_nonneg (mul_nonneg
    (div_nonneg hk Real.pi_pos.le) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun m _ ↦ by positivity)) fun j _ ↦
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) N)
        (mul_nonneg (div_nonneg hk Real.pi_pos.le) (Real.exp_pos _).le)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; simp)).trans_eq (by simp [div_pow])

/-- **Exact Bargmann–Fock convergence**: as `N → ∞`, `fockTruncatedBergmanKernel d N k z`
converges to `(k / π) ^ d` at every point `z : Fin d → ℂ`. -/
theorem tendsto_fockTruncatedBergmanKernel (d : ℕ) (k : ℝ) (z : Fin d → ℂ) :
    Tendsto (fun N : ℕ ↦ fockTruncatedBergmanKernel d N k z) atTop (𝓝 ((k / Real.pi) ^ d)) := by
  unfold fockTruncatedBergmanKernel
  have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin d))
    (f := fun j N ↦ (k / Real.pi) * Real.exp (-k * ‖z j‖ ^ 2) *
      ∑ m ∈ Finset.range N, (k * ‖z j‖ ^ 2) ^ m / (m.factorial : ℝ))
    (a := fun j ↦ (k / Real.pi) * Real.exp (-k * ‖z j‖ ^ 2) * Real.exp (k * ‖z j‖ ^ 2))
    fun j _ ↦ tendsto_const_nhds.mul (by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (k * ‖z j‖ ^ 2)).tendsto_sum_nat)
  exact (show ∏ j : Fin d, ((k / Real.pi) * Real.exp (-k * ‖z j‖ ^ 2) * Real.exp (k * ‖z j‖ ^ 2)) =
    (k / Real.pi) ^ d by simp_rw [mul_assoc, ← Real.exp_add]; simp [div_pow]) ▸ hprod

/-- Full-space Bargmann–Fock off-diagonal Bergman kernel (holomorphic in `z`, anti-holomorphic in
`w`, matching `bergmanOffDiagOnBasis`):
`P_k^{Fock}(z, w) = (k / π)^d * exp (k ∑ j, z j * conj (w j) - (k / 2)(‖z‖² + ‖w‖²))`. -/
@[expose] def fockOffDiagKernel (d : ℕ) (k : ℝ) (z w : Fin d → ℂ) : ℂ :=
  (((k / Real.pi) ^ d : ℝ) : ℂ) *
    Complex.exp ((k : ℂ) * (∑ j : Fin d, z j * conj (w j)) -
      ((k / 2 : ℝ) : ℂ) * ((euclidNormSq d z + euclidNormSq d w : ℝ) : ℂ))

/-- On the diagonal `w = z`, `fockOffDiagKernel d k z z = (k / π) ^ d`. -/
@[simp] theorem fockOffDiagKernel_diag (d : ℕ) (k : ℝ) (z : Fin d → ℂ) :
    fockOffDiagKernel d k z z = (((k / Real.pi) ^ d : ℝ) : ℂ) := by
  unfold fockOffDiagKernel euclidNormSq
  have hsum : ∑ j : Fin d, z j * conj (z j) = ((∑ j : Fin d, ‖z j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  rw [hsum, show (k : ℂ) * ((∑ j : Fin d, ‖z j‖ ^ 2 : ℝ) : ℂ) -
    ((k / 2 : ℝ) : ℂ) * (((∑ j : Fin d, ‖z j‖ ^ 2) + ∑ j : Fin d, ‖z j‖ ^ 2 : ℝ) : ℂ) = 0
    by push_cast; ring, Complex.exp_zero, mul_one]

/-- **Exact Gaussian off-diagonal Agmon decay**:
`‖P_k^{Fock}(z, w)‖ = (k / π)^d * exp (-(k / 2) * ‖z - w‖²)` for `0 ≤ k`. -/
theorem norm_fockOffDiagKernel (d : ℕ) {k : ℝ} (hk : 0 ≤ k) (z w : Fin d → ℂ) :
    ‖fockOffDiagKernel d k z w‖ =
      (k / Real.pi) ^ d * Real.exp (-(k / 2) * euclidNormSq d (z - w)) := by
  unfold fockOffDiagKernel
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (div_nonneg hk Real.pi_pos.le) d), Complex.norm_exp]
  congr 2
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.re_sum]
  have hdiff : ∀ j : Fin d, ‖(z - w) j‖ ^ 2 =
      ‖z j‖ ^ 2 + ‖w j‖ ^ 2 - 2 * (z j * conj (w j)).re := fun j ↦ by
    simp only [Pi.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  unfold euclidNormSq; simp_rw [hdiff]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Multi-index factorial product `∏ i, (α i)!` on `Fin (d + 1) →₀ ℕ`. -/
@[expose] def multiFactorialProd (d : ℕ) (α : Fin (d + 1) →₀ ℕ) : ℕ :=
  ∏ i : Fin (d + 1), (α i).factorial

/-- $L^2(\mathbb{P}^d, (\omega_{\mathrm{FS}}^{\mathrm{Kähler}})^d / d!)$-orthonormal monomial
section `s_α(Z) = √((k + d)! / (π^d ∏ α_i!)) * Z^α` of `H^0(ℙ^d, O(k))`, where
`ω_FS^{Kähler} = (i / 2) ∂∂̄ log (1 + ‖z‖²) = π c₁(O(1), h_FS)`. -/
@[expose] def projMonomialOrthonormal (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) (Z : Fin (d + 1) → ℂ) : ℂ :=
  (Real.sqrt (((k + d).factorial : ℝ) /
    (Real.pi ^ d * (multiFactorialProd d α : ℝ))) : ℂ) * ∏ i : Fin (d + 1), Z i ^ α i

/-- Diagonal Bergman kernel of `(ℙ^d, O(k), h_FS^k)` at homogeneous coordinates `Z`. -/
@[expose] def projBergmanKernel (d k : ℕ) (Z : Fin (d + 1) → ℂ) : ℝ :=
  (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    ‖projMonomialOrthonormal d k α Z‖ ^ 2) / (euclidNormSq (d + 1) Z) ^ k

private lemma sum_multinomial_prod_finsuppAntidiag (d k : ℕ) (f : Fin (d + 1) → ℝ) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      (Nat.multinomial Finset.univ α : ℝ) * ∏ i : Fin (d + 1), f i ^ α i =
      (∑ i : Fin (d + 1), f i) ^ k := by
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ f k]
  refine Finset.sum_bij (fun (α : Fin (d + 1) →₀ ℕ) _ ↦ (α : Fin (d + 1) → ℕ))
    (fun α hα ↦ Finset.mem_piAntidiag.mpr ⟨(Finset.mem_finsuppAntidiag.mp hα).1,
      fun i _ ↦ Finset.mem_univ i⟩)
    (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
    (fun β hβ ↦ ⟨Finsupp.equivFunOnFinite.symm β,
      Finset.mem_finsuppAntidiag.mpr ⟨(Finset.mem_piAntidiag.mp hβ).1, Finset.subset_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Unweighted projective Veronese monomial sum identity**:
for every `Z : Fin (d + 1) → ℂ`,
`∑ α, ‖projMonomialOrthonormal d k α Z‖² = ((k + d)! / (π^d * k!)) * (euclidNormSq (d + 1) Z)^k`. -/
theorem sum_norm_sq_projMonomialOrthonormal_eq (d k : ℕ) (Z : Fin (d + 1) → ℂ) :
    ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      ‖projMonomialOrthonormal d k α Z‖ ^ 2 =
      (((k + d).factorial : ℝ) / (Real.pi ^ d * (k.factorial : ℝ))) *
        (euclidNormSq (d + 1) Z) ^ k := by
  have hpi : 0 < Real.pi ^ d := pow_pos Real.pi_pos d
  have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hterm : ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
      ‖projMonomialOrthonormal d k α Z‖ ^ 2 = (((k + d).factorial : ℝ) /
        (Real.pi ^ d * (k.factorial : ℝ))) *
          ((Nat.multinomial Finset.univ α : ℝ) * ∏ i : Fin (d + 1), (‖Z i‖ ^ 2) ^ α i) := by
    intro α hα
    have hmf : (0 : ℝ) < (multiFactorialProd d α : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i))
    have hmul : (multiFactorialProd d α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast (Nat.multinomial_spec Finset.univ α).trans
        (by rw [(Finset.mem_finsuppAntidiag.mp hα).1])
    unfold projMonomialOrthonormal
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hpi.le hmf.le)), norm_prod,
      ← Finset.prod_pow]
    simp_rw [norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    rw [show ((k + d).factorial : ℝ) / (Real.pi ^ d * (multiFactorialProd d α : ℝ)) =
        (((k + d).factorial : ℝ) / (Real.pi ^ d * (k.factorial : ℝ))) *
          (Nat.multinomial Finset.univ α : ℝ) by
      field_simp [hpi.ne', hk.ne', hmf.ne']; nlinarith [hmul], mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_multinomial_prod_finsuppAntidiag d k (fun i ↦ ‖Z i‖ ^ 2)]; rfl

/-- **Exact projective space $\mathbb{P}^d$ diagonal Bergman kernel**:
for every `Z ≠ 0`, `projBergmanKernel d k Z = (k + d)! / (π^d * k!)`. -/
theorem projBergmanKernel_eq (d k : ℕ) {Z : Fin (d + 1) → ℂ} (hZ : Z ≠ 0) :
    projBergmanKernel d k Z = ((k + d).factorial : ℝ) / (Real.pi ^ d * (k.factorial : ℝ)) := by
  have hnorm_pos : 0 < euclidNormSq (d + 1) Z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hZ
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Z j‖) (Finset.mem_univ i))
  rw [projBergmanKernel, sum_norm_sq_projMonomialOrthonormal_eq]
  exact mul_div_cancel_right₀ _ (pow_pos hnorm_pos k).ne'

private lemma factorial_add_eq_mul_prod (d k : ℕ) :
    ((k + d).factorial : ℝ) =
      (k.factorial : ℝ) * ∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, show k + (d + 1) = (k + d) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul]; ring

/-- Rising-factorial product form:
`projBergmanKernel d k Z = (∏ j ∈ range d, (k + j + 1)) / π^d`. -/
theorem projBergmanKernel_eq_rising_prod (d k : ℕ) {Z : Fin (d + 1) → ℂ} (hZ : Z ≠ 0) :
    projBergmanKernel d k Z =
      (∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ)) / Real.pi ^ d := by
  rw [projBergmanKernel_eq d k hZ, factorial_add_eq_mul_prod]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), (pow_pos Real.pi_pos d).ne']

private lemma rising_prod_ge_pow (d k : ℕ) :
    (k : ℝ) ^ d ≤ ∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (by exact_mod_cast (by omega : k ≤ k + d + 1)) (Nat.cast_nonneg k)
      (by positivity)

private lemma rising_prod_sub_pow_le (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ)) - (k : ℝ) ^ d ≤
      ((d + 1) ^ d : ℝ) * (k : ℝ) ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, pow_succ, Nat.add_sub_cancel]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hprod_le : ∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℝ) * (k : ℝ)) ^ d :=
      (Finset.prod_le_prod₀ (g := fun _ ↦ (d + 1 : ℝ) * (k : ℝ)) (fun _ _ ↦ by positivity)
        fun j hj ↦ by have : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
                      push_cast; nlinarith).trans_eq (by simp)
    have ht1 : ((∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ)) - (k : ℝ) ^ d) * (k : ℝ) ≤
        ((d + 1) ^ d : ℝ) * (k : ℝ) ^ d := by
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      · exact (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg k)).trans_eq (by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)])
    have ht2 : (∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) ≤
        ((d + 1) ^ (d + 1) : ℝ) * (k : ℝ) ^ d :=
      (mul_le_mul_of_nonneg_right hprod_le (by positivity)).trans_eq
        (by rw [mul_pow, pow_succ]; push_cast; ring)
    have hcomb : ((d + 1) ^ d : ℝ) + ((d + 1) ^ (d + 1) : ℝ) ≤
        ((((d + 1 : ℕ) : ℝ) + 1) ^ (d + 1)) := by
      rw [show ((d + 1) ^ d : ℝ) + ((d + 1) ^ (d + 1) : ℝ) =
        (((d + 1 : ℕ) : ℝ) + 1) * ((d + 1 : ℝ) ^ d) by rw [pow_succ]; push_cast; ring, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d)
        (by positivity)
    rw [show (∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ)) * ((k + d + 1 : ℕ) : ℝ) -
        (k : ℝ) ^ d * (k : ℝ) = ((∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ)) - (k : ℝ) ^ d) *
          (k : ℝ) + (∏ j ∈ Finset.range d, ((k + j + 1 : ℕ) : ℝ)) * ((d + 1 : ℕ) : ℝ) by
        push_cast; ring]
    exact (by linarith : _ ≤ (((d + 1) ^ d : ℝ) + ((d + 1) ^ (d + 1) : ℝ)) * (k : ℝ) ^ d).trans
      (mul_le_mul_of_nonneg_right hcomb (pow_nonneg (Nat.cast_nonneg k) d))

/-- **Explicit Tian–Zelditch asymptotic bound on $\mathbb{P}^d(\mathbb{C})$**:
for all `Z ≠ 0` and `k ≥ 1`,
`|B_k^{ℙ^d}(Z) - k^d / π^d| ≤ ((d + 1)^d / π^d) * k^(d - 1)`. -/
theorem projBergmanKernel_expansion_bound (d : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {Z : Fin (d + 1) → ℂ} (hZ : Z ≠ 0) :
    |projBergmanKernel d k Z - (k : ℝ) ^ d / Real.pi ^ d| ≤
      (((d + 1) ^ d : ℝ) / Real.pi ^ d) * (k : ℝ) ^ (d - 1) := by
  rw [projBergmanKernel_eq_rising_prod d k hZ, ← sub_div,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr (rising_prod_ge_pow d k)) (pow_pos Real.pi_pos d).le),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (rising_prod_sub_pow_le d hk) (pow_pos Real.pi_pos d).le

end ExactModels

/-! ### Section 3. Polydisc Weighted Mean-Value Inequality and General Tian–Zelditch Expansion -/

section TianZelditchGeneral

/-- The open polydisc `P(0, r) = {z : Fin d → ℂ | ‖z‖ < r}` in `ℂ^d`. -/
@[expose] def polydisc (d : ℕ) (r : ℝ) : Set (Fin d → ℂ) := Metric.ball (0 : Fin d → ℂ) r

/-- Characterization of `polydisc d r` as a product of 1D open discs for `0 < r`. -/
theorem polydisc_eq_univ_pi (d : ℕ) {r : ℝ} (hr : 0 < r) :
    polydisc d r = Set.univ.pi (fun _ : Fin d ↦ Metric.ball (0 : ℂ) r) := by
  ext z; simp only [polydisc, mem_ball_zero_iff, pi_norm_lt_iff hr, Set.mem_univ_pi]

private lemma integrableOn_polydisc_of_continuous {d : ℕ} {r : ℝ} {f : (Fin d → ℂ) → ℝ}
    (hf : Continuous f) : IntegrableOn f (polydisc d r) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

private def circleRot (d : ℕ) (θ : ℝ) : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (Complex.exp ((θ : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ (Fin d → ℂ))
    (Complex.exp (-(θ : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ (Fin d → ℂ))
    (fun z ↦ by simp [smul_smul, ← Complex.exp_add])
    (fun z ↦ by simp [smul_smul, ← Complex.exp_add])

private lemma measurePreserving_circleRot_polydisc (d : ℕ) (r θ : ℝ) :
    MeasurePreserving (circleRot d θ)
      ((volume : Measure (Fin d → ℂ)).restrict (polydisc d r))
      ((volume : Measure (Fin d → ℂ)).restrict (polydisc d r)) := by
  have : FiniteDimensional ℝ (Fin d → ℂ) := Module.Finite.trans ℂ (Fin d → ℂ)
  let Lc : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := Complex.exp ((θ : ℂ) * Complex.I) • LinearMap.id
  have hdet : LinearMap.det (Lc.restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq]
    simp [Lc, LinearMap.det_smul, Complex.norm_exp_ofReal_mul_I]
  have hmp : MeasurePreserving (circleRot d θ) (volume : Measure (Fin d → ℂ)) volume :=
    ⟨(circleRot d θ).continuous.measurable, by
      rw [show (circleRot d θ : (Fin d → ℂ) → (Fin d → ℂ)) = ⇑(Lc.restrictScalars ℝ) from rfl,
        Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero),
        hdet]; simp⟩
  have hpre : circleRot d θ ⁻¹' polydisc d r = polydisc d r := by
    ext z; simp [polydisc, circleRot, norm_smul, Complex.norm_exp_ofReal_mul_I]
  refine ⟨(circleRot d θ).continuous.measurable, Measure.ext fun u hu ↦ ?_⟩
  rw [Measure.map_apply (circleRot d θ).continuous.measurable hu,
    Measure.restrict_apply ((circleRot d θ).continuous.measurable hu),
    Measure.restrict_apply hu, ← hpre, ← Set.preimage_inter, hpre]
  exact hmp.measure_preimage (hu.inter isOpen_ball.measurableSet).nullMeasurableSet

private lemma norm_integral_sq_le_Ioc {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    ‖∫ θ in Ioc a b, g θ‖ ^ 2 ≤ (b - a) * ∫ θ in Ioc a b, ‖g θ‖ ^ 2 := by
  have h1 : IntegrableOn (fun θ ↦ ‖g θ‖) (Ioc a b) volume :=
    (hg.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun θ ↦ ‖g θ‖ ^ 2) (Ioc a b) volume :=
    ((hg.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlen : 0 < b - a := sub_pos.mpr hab
  set c : ℝ := (b - a)⁻¹ * ∫ θ in Ioc a b, ‖g θ‖
  have hnn : 0 ≤ ∫ θ in Ioc a b, (‖g θ‖ - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hsub : IntegrableOn (fun θ ↦ ‖g θ‖ ^ 2 - 2 * c * ‖g θ‖) (Ioc a b) volume :=
    h2.sub (h1.const_mul (2 * c))
  simp_rw [show ∀ θ : ℝ, (‖g θ‖ - c) ^ 2 = (‖g θ‖ ^ 2 - 2 * c * ‖g θ‖) + c ^ 2 from
    fun _ ↦ by ring] at hnn
  rw [integral_add hsub (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)),
    integral_sub h2 (h1.const_mul (2 * c)), integral_const_mul, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hab.le] at hnn
  have hc : (b - a) * c = ∫ θ in Ioc a b, ‖g θ‖ := by dsimp only [c]; field_simp [hlen.ne']
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    (by nlinarith [mul_nonneg hlen.le hnn, hc])

/-- **Weighted polydisc sub-mean-value inequality**: for any holomorphic `f : (Fin d → ℂ) → ℂ`
on `polydisc d r` and nonnegative continuous circle-invariant weight `W`,
`‖f 0‖² * ∫_{P(0,r)} W ≤ ∫_{P(0,r)} ‖f z‖² * W z`. -/
theorem norm_sq_zero_mul_integral_le_of_radial {d : ℕ} {r : ℝ}
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (polydisc d r))
    {W : (Fin d → ℂ) → ℝ} (hW_cont : ContinuousOn W (polydisc d r))
    (hW_nonneg : ∀ z ∈ polydisc d r, 0 ≤ W z)
    (hW_rot : ∀ (θ : ℝ) (z : Fin d → ℂ), z ∈ polydisc d r →
      W (Complex.exp ((θ : ℂ) * Complex.I) • z) = W z)
    (hW_int : IntegrableOn W (polydisc d r) volume)
    (hfW_int : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * W z) (polydisc d r) volume) :
    ‖f 0‖ ^ 2 * (∫ z in polydisc d r, W z) ≤ ∫ z in polydisc d r, ‖f z‖ ^ 2 * W z := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × (Fin d → ℂ) → ℝ := fun p ↦ ‖f (circleRot d p.1 p.2)‖ ^ 2 * W (circleRot d p.1 p.2)
  have hrc : Continuous (fun p : ℝ × (Fin d → ℂ) ↦ circleRot d p.1 p.2) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).smul continuous_snd
  have hrm (θ : ℝ) {z : Fin d → ℂ} (hz : z ∈ polydisc d r) : circleRot d θ z ∈ polydisc d r := by
    simpa [polydisc, circleRot, norm_smul, Complex.norm_exp_ofReal_mul_I] using hz
  have hmp (θ : ℝ) := measurePreserving_circleRot_polydisc d r θ
  have hsl (θ : ℝ) : ∫ z, F (θ, z) ∂(volume.restrict (polydisc d r)) =
      ∫ z in polydisc d r, ‖f z‖ ^ 2 * W z :=
    (hmp θ).integral_comp (circleRot d θ).toHomeomorph.measurableEmbedding (fun z ↦ ‖f z‖ ^ 2 * W z)
  have hF_int : Integrable F (ν.prod (volume.restrict (polydisc d r))) := by
    rw [integrable_prod_iff (by
      rw [Measure.prod_restrict]
      exact (((hf.continuousOn.norm.pow 2).mul hW_cont).comp (s := Ioc 0 (2 * Real.pi) ×ˢ
        polydisc d r) hrc.continuousOn fun p hp ↦ hrm p.1 hp.2).aestronglyMeasurable
        (measurableSet_Ioc.prod isOpen_ball.measurableSet))]
    refine ⟨Eventually.of_forall fun θ ↦ ((hmp θ).integrable_comp_emb
      (circleRot d θ).toHomeomorph.measurableEmbedding).mpr hfW_int, ?_⟩
    simp_rw [show ∀ θ : ℝ, ∫ z, ‖F (θ, z)‖ ∂(volume.restrict (polydisc d r)) =
      ∫ z in polydisc d r, ‖f z‖ ^ 2 * W z from fun θ ↦ (setIntegral_congr_fun
        isOpen_ball.measurableSet fun z hz ↦ Real.norm_of_nonneg
          (mul_nonneg (sq_nonneg _) (hW_nonneg _ (hrm θ hz)))).trans (hsl θ)]
    exact integrable_const _
  have hpoint : ∀ z ∈ polydisc d r, ‖f 0‖ ^ 2 * W z ≤ (2 * Real.pi)⁻¹ * ∫ θ, F (θ, z) ∂ν := by
    intro z hz
    have hbal : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ • z ∈ polydisc d r := fun ζ hζ ↦ by
      rw [polydisc, mem_ball_zero_iff] at hz ⊢
      exact ((norm_smul ζ z).trans_le (mul_le_mul_of_nonneg_right hζ (norm_nonneg z))).trans_lt
        (by linarith)
    have hgd : DifferentiableOn ℂ (fun ζ : ℂ ↦ f (ζ • z)) (closure (Metric.ball (0 : ℂ) |1|)) :=
      fun ζ hζ ↦ ((hf.differentiableAt (isOpen_ball.mem_nhds (hbal ζ (by
        simpa using mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hζ))))).comp ζ
        (differentiableAt_id.smul_const z)).differentiableWithinAt
    have havg := hgd.diffContOnCl.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
    have havg' : f 0 = (2 * Real.pi)⁻¹ • ∫ θ in Ioc 0 (2 * Real.pi), f (circleRot d θ z) := by
      simpa [circleMap, circleRot] using havg.symm
    have hct : ContinuousOn (fun θ : ℝ ↦ f (circleRot d θ z)) (Icc 0 (2 * Real.pi)) :=
      hf.continuousOn.comp (hrc.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun θ _ ↦ hrm θ hz
    have hnorm0 : ‖f 0‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), ‖f (circleRot d θ z)‖ ^ 2 := by
      have hcs : ‖∫ θ in Ioc 0 (2 * Real.pi), f (circleRot d θ z)‖ ^ 2 ≤
          (2 * Real.pi) * ∫ θ in Ioc 0 (2 * Real.pi), ‖f (circleRot d θ z)‖ ^ 2 := by
        simpa only [sub_zero] using norm_integral_sq_le_Ioc Real.two_pi_pos hct
      rw [havg', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), mul_pow]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq
        (by field_simp [Real.two_pi_pos.ne'])
    rw [show ∫ θ, F (θ, z) ∂ν = (∫ θ in Ioc 0 (2 * Real.pi), ‖f (circleRot d θ z)‖ ^ 2) * W z by
      simp_rw [show ∀ θ : ℝ, F (θ, z) = ‖f (circleRot d θ z)‖ ^ 2 * W z from fun θ ↦ by
        dsimp only [F]; rw [show circleRot d θ z = Complex.exp (θ * I) • z from rfl, hW_rot θ z hz]]
      exact integral_mul_const _ _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnorm0 (hW_nonneg z hz)
  refine ((integral_const_mul _ _).symm.trans_le (setIntegral_mono_on (hW_int.const_mul _)
    (hF_int.integral_prod_right.const_mul _) isOpen_ball.measurableSet hpoint)).trans_eq ?_
  rw [integral_const_mul, ← integral_prod_symm F hF_int, integral_prod F hF_int]
  simp_rw [hsl]
  rw [integral_const, smul_eq_mul,
    show ν.real univ = 2 * Real.pi by simp [ν, Real.volume_real_Ioc_of_le Real.two_pi_pos.le]]
  field_simp [Real.two_pi_pos.ne']

/-- **Polydisc Gaussian integral**:
`∫_{P(0,r)} exp (-k ‖z‖²) = (π / k)^d * (1 - exp (-k r²))^d`. -/
theorem integral_polydisc_exp_neg_sq (d : ℕ) {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ∫ z in polydisc d r, Real.exp (-k * euclidNormSq d z) =
      (Real.pi / k) ^ d * (1 - Real.exp (-k * r ^ 2)) ^ d := by
  simp_rw [show ∀ z : Fin d → ℂ,
    Real.exp (-k * euclidNormSq d z) = ∏ j : Fin d, Real.exp (-k * ‖z j‖ ^ 2) from
    fun z ↦ by rw [euclidNormSq, Finset.mul_sum, Real.exp_sum]]
  rw [polydisc_eq_univ_pi d hr, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun (_ : Fin d) (w : ℂ) ↦ Real.exp (-k * ‖w‖ ^ 2))]
  simp_rw [integral_ball_exp_neg_sq hr hk]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

private lemma one_sub_pow_ge (d : ℕ) {a : ℝ} (ha1 : a ≤ 1) : 1 - (d : ℝ) * a ≤ (1 - a) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - a),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg a)]

private lemma integrable_monomial_exp (d : ℕ) (α : Fin d → ℕ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun z : Fin d → ℂ ↦
      (∏ j : Fin d, ‖z j‖ ^ (2 * α j)) * Real.exp (-k * euclidNormSq d z)) volume := by
  simp_rw [show ∀ z : Fin d → ℂ,
    (∏ j : Fin d, ‖z j‖ ^ (2 * α j)) * Real.exp (-k * euclidNormSq d z) =
      ∏ j : Fin d, (‖z j‖ ^ (2 * α j) * Real.exp (-k * ‖z j‖ ^ 2)) from
    fun z ↦ by rw [euclidNormSq, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]]
  rw [volume_pi]
  exact Integrable.fintype_prod fun j ↦ integrable_complex_pow_mul_exp_neg_sq _ hk

private lemma prod_pow_single (d m : ℕ) (i : Fin d) (z : Fin d → ℂ) :
    ∏ j : Fin d, ‖z j‖ ^ (2 * (Pi.single i m : Fin d → ℕ) j) = ‖z i‖ ^ (2 * m) :=
  (Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)

private lemma integral_coord_pow_exp (d m : ℕ) (i : Fin d) {k : ℝ} (hk : 0 < k) :
    ∫ z : Fin d → ℂ, ‖z i‖ ^ (2 * m) * Real.exp (-k * euclidNormSq d z) =
      (m.factorial : ℝ) * (Real.pi ^ d / k ^ (d + m)) := by
  simp_rw [← prod_pow_single d m i]; rw [integral_fock_monomial_norm_sq d (Pi.single i m) hk]
  have h1 : ∏ j : Fin d, (((Pi.single i m : Fin d → ℕ) j).factorial : ℝ) = (m.factorial : ℝ) :=
    (Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
  have h2 : ∑ j : Fin d, (Pi.single i m : Fin d → ℕ) j = m :=
    (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
  rw [h1, h2, add_comm m d]; ring

private lemma integrable_coord_pow_exp (d m : ℕ) (i : Fin d) {k : ℝ} (hk : 0 < k) :
    Integrable (fun z : Fin d → ℂ ↦ ‖z i‖ ^ (2 * m) * Real.exp (-k * euclidNormSq d z)) volume := by
  simpa only [prod_pow_single d m i] using integrable_monomial_exp d (Pi.single i m) hk

private lemma integrable_euclidNormSq_mul_exp (d : ℕ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun z : Fin d → ℂ ↦
      euclidNormSq d z * Real.exp (-k * euclidNormSq d z)) volume := by
  simp_rw [show ∀ z : Fin d → ℂ, euclidNormSq d z * Real.exp (-k * euclidNormSq d z) =
    ∑ i : Fin d, ‖z i‖ ^ (2 * 1) * Real.exp (-k * euclidNormSq d z) from fun z ↦ by
      rw [← Finset.sum_mul]; simp [euclidNormSq]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_coord_pow_exp d 1 i hk

private lemma integral_euclidNormSq_mul_exp (d : ℕ) {k : ℝ} (hk : 0 < k) :
    ∫ z : Fin d → ℂ, euclidNormSq d z * Real.exp (-k * euclidNormSq d z) =
      (d : ℝ) * (Real.pi ^ d / k ^ (d + 1)) := by
  simp_rw [show ∀ z : Fin d → ℂ, euclidNormSq d z * Real.exp (-k * euclidNormSq d z) =
    ∑ i : Fin d, ‖z i‖ ^ (2 * 1) * Real.exp (-k * euclidNormSq d z) from fun z ↦ by
      rw [← Finset.sum_mul]; simp [euclidNormSq]]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_pow_exp d 1 i hk]
  simp_rw [integral_coord_pow_exp d 1 _ hk]; simp

private lemma euclidNormSq_sq_mul_exp_le (d : ℕ) (k : ℝ) (z : Fin d → ℂ) :
    (euclidNormSq d z) ^ 2 * Real.exp (-k * euclidNormSq d z) ≤
      (d : ℝ) * ∑ i : Fin d, ‖z i‖ ^ (2 * 2) * Real.exp (-k * euclidNormSq d z) := by
  have hsq := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun i : Fin d ↦ ‖z i‖ ^ 2)
  have hcs : (euclidNormSq d z) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ‖z i‖ ^ (2 * 2) := by
    simp only [euclidNormSq, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hsq ⊢; exact hsq
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le

private lemma integrable_euclidNormSq_sq_mul_exp (d : ℕ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun z : Fin d → ℂ ↦
      (euclidNormSq d z) ^ 2 * Real.exp (-k * euclidNormSq d z)) volume :=
  ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_coord_pow_exp d 2 i hk).const_mul (d : ℝ)).mono'
    (Continuous.aestronglyMeasurable (by unfold euclidNormSq; fun_prop))
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact euclidNormSq_sq_mul_exp_le d k z)

private lemma integral_euclidNormSq_sq_mul_exp_le (d : ℕ) {k : ℝ} (hk : 0 < k) :
    ∫ z : Fin d → ℂ, (euclidNormSq d z) ^ 2 * Real.exp (-k * euclidNormSq d z) ≤
      2 * (d : ℝ) ^ 2 * (Real.pi ^ d / k ^ (d + 2)) := by
  refine (integral_mono (integrable_euclidNormSq_sq_mul_exp d hk)
    ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_coord_pow_exp d 2 i hk).const_mul (d : ℝ))
    (euclidNormSq_sq_mul_exp_le d k)).trans_eq ?_
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_pow_exp d 2 i hk]
  simp_rw [integral_coord_pow_exp d 2 _ hk]
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Explicit Kähler-normal polydisc mass lower bound**:
`∫_{P(0, r)} max 0 (1 - M_V ‖z‖²) * exp (-k ‖z‖² - k M ‖z‖⁴) ≥ (π^d / k^d) * (1 - C / k)`
where `C = d / r² + d M_V + 2 d² M`. -/
theorem integral_polydisc_kahlerNormal_lower_bound (d : ℕ) {r M M_V k : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hMV : 0 ≤ M_V) (hk : 0 < k) :
    (Real.pi ^ d / k ^ d) * (1 - ((d : ℝ) / r ^ 2 + (d : ℝ) * M_V + 2 * (d : ℝ) ^ 2 * M) / k) ≤
      ∫ z in polydisc d r, max 0 (1 - M_V * euclidNormSq d z) *
        Real.exp (-k * euclidNormSq d z - k * M * (euclidNormSq d z) ^ 2) := by
  have he : IntegrableOn (fun z : Fin d → ℂ ↦ Real.exp (-k * euclidNormSq d z))
      (polydisc d r) volume :=
    integrableOn_polydisc_of_continuous (by unfold euclidNormSq; fun_prop)
  have hW : IntegrableOn (fun z : Fin d → ℂ ↦ max 0 (1 - M_V * euclidNormSq d z) *
      Real.exp (-k * euclidNormSq d z - k * M * (euclidNormSq d z) ^ 2)) (polydisc d r) volume :=
    integrableOn_polydisc_of_continuous (by unfold euclidNormSq; fun_prop)
  have he1 := ((integrable_euclidNormSq_mul_exp d hk).const_mul M_V).integrableOn
    (s := polydisc d r)
  have he2 := ((integrable_euclidNormSq_sq_mul_exp d hk).const_mul (k * M)).integrableOn
    (s := polydisc d r)
  have hpt : ∀ z : Fin d → ℂ, (Real.exp (-k * euclidNormSq d z) -
      M_V * (euclidNormSq d z * Real.exp (-k * euclidNormSq d z))) -
      k * M * ((euclidNormSq d z) ^ 2 * Real.exp (-k * euclidNormSq d z)) ≤
      max 0 (1 - M_V * euclidNormSq d z) *
        Real.exp (-k * euclidNormSq d z - k * M * (euclidNormSq d z) ^ 2) := fun z ↦ by
    set u := euclidNormSq d z; have hu : 0 ≤ u := euclidNormSq_nonneg d z
    have hexp : 1 - k * M * u ^ 2 ≤ Real.exp (-(k * M * u ^ 2)) := by
      linarith [Real.add_one_le_exp (-(k * M * u ^ 2))]
    rw [show -k * u - k * M * u ^ 2 = -k * u + -(k * M * u ^ 2) by ring, Real.exp_add]
    have hprod : 1 - M_V * u - k * M * u ^ 2 ≤ max 0 (1 - M_V * u) * Real.exp (-(k * M * u ^ 2)) :=
      by
      have hkm : 0 ≤ k * M * u ^ 2 := by positivity
      by_cases h1 : 0 ≤ 1 - M_V * u
      · rw [max_eq_right h1]; have hmv : 0 ≤ M_V * u := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hexp h1]
      · rw [max_eq_left (le_of_not_ge h1), zero_mul]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-k * u)).le]
  have hs1 : IntegrableOn (fun z : Fin d → ℂ ↦ Real.exp (-k * euclidNormSq d z) -
      M_V * (euclidNormSq d z * Real.exp (-k * euclidNormSq d z))) (polydisc d r) volume :=
    he.sub he1
  have h1 := integral_mono (hs1.sub he2) hW hpt; dsimp only [Pi.sub_apply] at h1
  rw [integral_sub hs1 he2, integral_sub he he1, integral_const_mul, integral_const_mul] at h1
  have hmain : (Real.pi ^ d / k ^ d) * (1 - (d : ℝ) / (k * r ^ 2)) ≤
      ∫ z in polydisc d r, Real.exp (-k * euclidNormSq d z) := by
    rw [integral_polydisc_exp_neg_sq d hr hk, div_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he2 : Real.exp (-k * r ^ 2) ≤ (k * r ^ 2)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (mul_pos hk (sq_pos_of_pos hr))
        (by linarith [Real.add_one_le_exp (k * r ^ 2)])
    refine le_trans ?_ (one_sub_pow_ge d (Real.exp_le_one_iff.mpr (by nlinarith [sq_pos_of_pos hr])
      ))
    rw [div_eq_mul_inv]; linarith [mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg (α := ℝ) d)]
  have herr1 : ∫ z in polydisc d r, euclidNormSq d z * Real.exp (-k * euclidNormSq d z) ≤
      (d : ℝ) * (Real.pi ^ d / k ^ (d + 1)) :=
    (setIntegral_le_integral (integrable_euclidNormSq_mul_exp d hk) (Eventually.of_forall fun z ↦
      mul_nonneg (euclidNormSq_nonneg d z) (Real.exp_pos _).le)).trans_eq
      (integral_euclidNormSq_mul_exp d hk)
  have herr2 : ∫ z in polydisc d r, (euclidNormSq d z) ^ 2 * Real.exp (-k * euclidNormSq d z) ≤
      2 * (d : ℝ) ^ 2 * (Real.pi ^ d / k ^ (d + 2)) :=
    (setIntegral_le_integral (integrable_euclidNormSq_sq_mul_exp d hk) (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans
      (integral_euclidNormSq_sq_mul_exp_le d hk)
  rw [show (Real.pi ^ d / k ^ d) * (1 - ((d : ℝ) / r ^ 2 + (d : ℝ) * M_V +
      2 * (d : ℝ) ^ 2 * M) / k) = (Real.pi ^ d / k ^ d) * (1 - (d : ℝ) / (k * r ^ 2)) -
      M_V * ((d : ℝ) * (Real.pi ^ d / k ^ (d + 1))) -
      k * M * (2 * (d : ℝ) ^ 2 * (Real.pi ^ d / k ^ (d + 2))) by
    rw [pow_succ, pow_succ, pow_succ]
    field_simp [(sq_pos_of_pos hr).ne', hk.ne', (pow_pos hk d).ne']; ring]
  linarith [mul_le_mul_of_nonneg_left herr1 hMV,
    mul_le_mul_of_nonneg_left herr2 (mul_nonneg hk.le hM)]

/-- **Tian–Zelditch explicit upper bound for the diagonal Bergman kernel**:
in a Kähler-normal chart `polydisc d r`, for all `k ≥ 2 * (d / r² + d M_V + 2 d² M)` (`k > 0`):
`B_k(0) ≤ k^d / π^d + (2 C_up / π^d) * k^d / k`. -/
theorem tianZelditch_bergmanKernel_upper_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (d : ℕ) {r M M_V k : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hMV : 0 ≤ M_V) (hk : 0 < k)
    (hk_ge : 2 * ((d : ℝ) / r ^ 2 + (d : ℝ) * M_V + 2 * (d : ℝ) ^ 2 * M) ≤ k)
    (ev : H →ₗ[ℂ] ℂ) (rep : H → (Fin d → ℂ) → ℂ) (φ ρ : (Fin d → ℂ) → ℝ)
    (hrep_holo : ∀ s : H, DifferentiableOn ℂ (rep s) (polydisc d r))
    (hrep_zero : ∀ s : H, rep s 0 = ev s)
    (hφ_ub : ∀ z ∈ polydisc d r, φ z - φ 0 ≤ euclidNormSq d z + M * (euclidNormSq d z) ^ 2)
    (hρ_lb : ∀ z ∈ polydisc d r, 1 - M_V * euclidNormSq d z ≤ ρ z)
    (hρ_nonneg : ∀ z ∈ polydisc d r, 0 ≤ ρ z)
    (hint_loc : ∀ s : H, IntegrableOn (fun z ↦ ‖rep s z‖ ^ 2 * Real.exp (-k * φ z) * ρ z)
      (polydisc d r) volume)
    (hl2 : ∀ s : H, ∫ z in polydisc d r, ‖rep s z‖ ^ 2 * Real.exp (-k * φ z) * ρ z ≤ ‖s‖ ^ 2) :
    bergmanKernel ev (Real.exp (-k * φ 0)) ≤ k ^ d / Real.pi ^ d +
      (2 * ((d : ℝ) / r ^ 2 + (d : ℝ) * M_V + 2 * (d : ℝ) ^ 2 * M) / Real.pi ^ d) * k ^ d / k := by
  set C : ℝ := (d : ℝ) / r ^ 2 + (d : ℝ) * M_V + 2 * (d : ℝ) ^ 2 * M
  have hC : 0 ≤ C := by positivity
  by_cases hev : ev = 0
  · rw [bergmanKernel_eq_zero_of_ev_zero hev]; positivity
  obtain ⟨s, hs_norm, hpeak⟩ := exists_unit_peakSection hev (Real.exp (-k * φ 0))
  let W : (Fin d → ℂ) → ℝ := fun z ↦ max 0 (1 - M_V * euclidNormSq d z) *
      Real.exp (-k * euclidNormSq d z - k * M * (euclidNormSq d z) ^ 2)
  have hWc : Continuous W := by dsimp only [W]; unfold euclidNormSq; fun_prop
  have hWnn : ∀ z ∈ polydisc d r, 0 ≤ W z := fun _ _ ↦
    mul_nonneg (le_max_left _ _) (Real.exp_pos _).le
  have hpt : ∀ z ∈ polydisc d r,
      ‖rep s z‖ ^ 2 * W z ≤ Real.exp (k * φ 0) * (‖rep s z‖ ^ 2 * Real.exp (-k * φ z) * ρ z) :=
    fun z hz ↦ by
      have he : Real.exp (-k * euclidNormSq d z - k * M * (euclidNormSq d z) ^ 2) ≤
          Real.exp (k * φ 0) * Real.exp (-k * φ z) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hφ_ub z hz])
      dsimp only [W]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (max_le (hρ_nonneg z hz) (hρ_lb z hz)) he
        (Real.exp_pos _).le (hρ_nonneg z hz)) (sq_nonneg _)).trans_eq (by ring)
  have hdom := (hint_loc s).const_mul (Real.exp (k * φ 0))
  have hfW : IntegrableOn (fun z ↦ ‖rep s z‖ ^ 2 * W z) (polydisc d r) volume :=
    hdom.mono' ((((hrep_holo s).continuousOn.norm.pow 2).mul hWc.continuousOn).aestronglyMeasurable
      isOpen_ball.measurableSet) (by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hWnn z hz))]; exact hpt z hz)
  have hmv := norm_sq_zero_mul_integral_le_of_radial (hrep_holo s) hWc.continuousOn hWnn
    (fun θ z _ ↦ by dsimp only [W]; rw [euclidNormSq_smul, Complex.norm_exp_ofReal_mul_I, one_pow,
      one_mul]) (integrableOn_polydisc_of_continuous hWc) hfW
  have hub : ∫ z in polydisc d r, ‖rep s z‖ ^ 2 * W z ≤ Real.exp (k * φ 0) :=
    ((setIntegral_mono_on hfW hdom isOpen_ball.measurableSet hpt).trans_eq
      (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left
      (by simpa [hs_norm] using hl2 s) (Real.exp_pos _).le).trans_eq (mul_one _))
  have hck : C / k ≤ 1 / 2 := (div_le_iff₀ hk).mpr (by linarith)
  have hdp : 0 < 1 - C / k := by linarith
  have hprod_le : bergmanKernel ev (Real.exp (-k * φ 0)) *
      ((Real.pi ^ d / k ^ d) * (1 - C / k)) ≤ 1 := by
    rw [← hpeak, sectionPointwiseNormSq, ← hrep_zero s]
    have h2 : ‖rep s 0‖ ^ 2 * ((Real.pi ^ d / k ^ d) * (1 - C / k)) ≤ Real.exp (k * φ 0) :=
      (mul_le_mul_of_nonneg_left (integral_polydisc_kahlerNormal_lower_bound d hr hM hMV hk)
        (sq_nonneg _)).trans (hmv.trans hub)
    rw [show ‖rep s 0‖ ^ 2 * Real.exp (-k * φ 0) * ((Real.pi ^ d / k ^ d) * (1 - C / k)) =
      Real.exp (-k * φ 0) * (‖rep s 0‖ ^ 2 * ((Real.pi ^ d / k ^ d) * (1 - C / k))) by ring]
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
  have hinv : (1 - C / k)⁻¹ ≤ 1 + 2 * C / k := by
    rw [inv_le_iff_one_le_mul₀ hdp, show 2 * C / k = 2 * (C / k) by ring]
    nlinarith [div_nonneg hC hk.le]
  have hmain : bergmanKernel ev (Real.exp (-k * φ 0)) ≤ (k ^ d / Real.pi ^ d) * (1 - C / k)⁻¹ :=
    ((le_div_iff₀ (mul_pos (div_pos (pow_pos Real.pi_pos d) (pow_pos hk d)) hdp)).mpr
      hprod_le).trans_eq (by field_simp [(pow_pos Real.pi_pos d).ne', (pow_pos hk d).ne', hdp.ne'])
  exact (hmain.trans (mul_le_mul_of_nonneg_left hinv (by positivity))).trans_eq (by ring)

/-- **Tian–Zelditch explicit lower bound from a peak section**:
if `ev s = 1` and `‖s‖² ≤ exp (-k φ0) * (π^d / k^d) * (1 + C_lo / k)`, then
`k^d / π^d - (C_lo / π^d) * k^d / k ≤ B_k(0)`. -/
theorem tianZelditch_bergmanKernel_lower_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (d : ℕ) {C_lo k : ℝ} (hC : 0 ≤ C_lo) (hk : 0 < k) (ev : H →ₗ[ℂ] ℂ) (φ0 : ℝ) (s : H)
    (hev : ev s = 1)
    (hs_l2 : ‖s‖ ^ 2 ≤ Real.exp (-k * φ0) * (Real.pi ^ d / k ^ d) * (1 + C_lo / k)) :
    k ^ d / Real.pi ^ d - (C_lo / Real.pi ^ d) * k ^ d / k ≤
      bergmanKernel ev (Real.exp (-k * φ0)) := by
  have h1 : Real.exp (-k * φ0) ≤ bergmanKernel ev (Real.exp (-k * φ0)) * ‖s‖ ^ 2 := by
    simpa [sectionPointwiseNormSq, hev] using
      sectionPointwiseNormSq_le_bergmanKernel_mul ev (Real.exp_pos (-k * φ0)).le s
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hs_l2
    (bergmanKernel_nonneg ev (Real.exp_pos _).le))
  have h3 : 1 ≤ bergmanKernel ev (Real.exp (-k * φ0)) * ((Real.pi ^ d / k ^ d) * (1 + C_lo / k)) :=
    le_of_mul_le_mul_left (by linarith : Real.exp (-k * φ0) * 1 ≤ Real.exp (-k * φ0) * _)
      (Real.exp_pos _)
  have hdp : 0 < (Real.pi ^ d / k ^ d) * (1 + C_lo / k) :=
    mul_pos (div_pos (pow_pos Real.pi_pos d) (pow_pos hk d)) (by positivity)
  have h4 : (k ^ d / Real.pi ^ d) * (1 + C_lo / k)⁻¹ ≤ bergmanKernel ev (Real.exp (-k * φ0)) :=
    le_trans (le_of_eq (by field_simp [(pow_pos Real.pi_pos d).ne', (pow_pos hk d).ne',
      (by positivity : (0 : ℝ) < 1 + C_lo / k).ne'])) ((div_le_iff₀ hdp).mpr h3)
  have hinv : 1 - C_lo / k ≤ (1 + C_lo / k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 1 + C_lo / k)]; nlinarith [sq_nonneg (C_lo / k)]
  rw [show k ^ d / Real.pi ^ d - (C_lo / Real.pi ^ d) * k ^ d / k =
    (k ^ d / Real.pi ^ d) * (1 - C_lo / k) by ring]
  exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans h4

/-- **Unconditional peak-section mass upper bound on a coercive domain**:
on `Ω ⊇ P(0, r)` with `φ(z) - φ(0) ≥ ‖z‖² - M ‖z‖⁴` (`M d r² ≤ 1/2`),
`ρ(z) ≤ 1 + M_V ‖z‖²` inside `P(0, r)`, and `φ(z) - φ(0) ≥ δ₀` on `Ω \ P(0, r)`,
the constant section `1` satisfies the exact Tian–Zelditch $L^2$ upper bound. -/
theorem integral_domain_coercive_upper_bound (d : ℕ) {r M M_V δ₀ k : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hMV : 0 ≤ M_V) (hk : 1 ≤ k) (hMr : M * (d : ℝ) * r ^ 2 ≤ 1 / 2)
    {Ω : Set (Fin d → ℂ)} (hΩ_meas : MeasurableSet Ω) (hsub : polydisc d r ⊆ Ω)
    (φ ρ : (Fin d → ℂ) → ℝ)
    (hφ_lb : ∀ z ∈ polydisc d r, euclidNormSq d z - M * (euclidNormSq d z) ^ 2 ≤ φ z - φ 0)
    (hρ_ub : ∀ z ∈ polydisc d r, ρ z ≤ 1 + M_V * euclidNormSq d z)
    (hρ_nonneg : ∀ z ∈ Ω, 0 ≤ ρ z) (hφ_tail : ∀ z ∈ Ω \ polydisc d r, δ₀ ≤ φ z - φ 0)
    (hint_Ω : IntegrableOn (fun z ↦ Real.exp (-k * φ z) * ρ z) Ω volume)
    (hint_tail : IntegrableOn (fun z ↦ Real.exp (-(φ z - φ 0)) * ρ z) (Ω \ polydisc d r) volume) :
    ∫ z in Ω, Real.exp (-k * φ z) * ρ z ≤ Real.exp (-k * φ 0) * (Real.pi ^ d / k ^ d) *
        (1 + ((d : ℝ) * M_V +
          2 ^ (d + 3) * (d : ℝ) ^ 2 * M * (1 + M_V * (d : ℝ) * r ^ 2)) / k) +
      Real.exp (-k * φ 0) * Real.exp (-(k - 1) * δ₀) *
        ∫ z in Ω \ polydisc d r, Real.exp (-(φ z - φ 0)) * ρ z := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk; have hk2_pos : 0 < k / 2 := half_pos hk_pos
  rw [show ∫ z in Ω, Real.exp (-k * φ z) * ρ z = (∫ z in polydisc d r, Real.exp (-k * φ z) * ρ z) +
      (∫ z in Ω \ polydisc d r, Real.exp (-k * φ z) * ρ z) from by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    exact setIntegral_union disjoint_sdiff_self_right (hΩ_meas.diff isOpen_ball.measurableSet)
      (hint_Ω.mono_set hsub) (hint_Ω.mono_set Set.sdiff_subset)]
  refine add_le_add ?_ ?_
  · set K_rho : ℝ := 1 + M_V * (d : ℝ) * r ^ 2; have hKr : 0 ≤ K_rho := by positivity
    have hi0 : Integrable (fun z : Fin d → ℂ ↦ Real.exp (-k * euclidNormSq d z)) volume := by
      simpa using integrable_monomial_exp d (fun _ ↦ 0) hk_pos
    have hi1 := (integrable_euclidNormSq_mul_exp d hk_pos).const_mul M_V
    have hi2 := (integrable_euclidNormSq_sq_mul_exp d hk2_pos).const_mul (K_rho * k * M)
    let g0 : (Fin d → ℂ) → ℝ := fun z ↦ Real.exp (-k * euclidNormSq d z) +
      M_V * (euclidNormSq d z * Real.exp (-k * euclidNormSq d z)) +
      K_rho * k * M * ((euclidNormSq d z) ^ 2 * Real.exp (-(k / 2) * euclidNormSq d z))
    have hg0_int : Integrable g0 volume := (hi0.add hi1).add hi2
    have hpt : ∀ z ∈ polydisc d r, Real.exp (-k * φ z) * ρ z ≤ Real.exp (-k * φ 0) * g0 z := by
      intro z hz; set u := euclidNormSq d z; have hu : 0 ≤ u := euclidNormSq_nonneg d z
      have hu_ub : u ≤ (d : ℝ) * r ^ 2 :=
        (Finset.sum_le_sum fun j _ ↦ sq_le_sq' (by linarith [norm_nonneg (z j)])
          ((pi_norm_lt_iff hr).mp (mem_ball_zero_iff.mp hz) j).le).trans_eq (by simp)
      have hMu : M * u ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hu_ub hM).trans (by linarith)
      have h1Mu : 1 + M_V * u ≤ K_rho := by
        dsimp only [K_rho]; nlinarith [mul_le_mul_of_nonneg_left hu_ub hMV]
      have hexp_split : Real.exp (-k * φ z) ≤
          Real.exp (-k * φ 0) * Real.exp (-k * u + k * M * u ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hφ_lb z hz])
      have hexp_t : Real.exp (-k * u + k * M * u ^ 2) ≤
          Real.exp (-k * u) + k * M * u ^ 2 * Real.exp (-(k / 2) * u) := by
        have h1 : Real.exp (k * M * u ^ 2) - 1 ≤ k * M * u ^ 2 * Real.exp (k * M * u ^ 2) := by
          have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k * M * u ^ 2)))
            (Real.exp_pos (k * M * u ^ 2)).le
          rw [add_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith
        have hku := mul_le_mul_of_nonneg_right hMu (mul_nonneg hk_pos.le hu)
        have h3 : Real.exp (-k * u + k * M * u ^ 2) ≤ Real.exp (-(k / 2) * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
        rw [Real.exp_add] at h3 ⊢
        nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-k * u)).le,
          mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ k * M * u ^ 2)]
      have hprod : (1 + M_V * u) * (Real.exp (-k * u) + k * M * u ^ 2 * Real.exp (-(k / 2) * u)) ≤
          g0 z := by
        dsimp only [g0]; nlinarith [mul_le_mul_of_nonneg_right h1Mu
          (show 0 ≤ k * M * u ^ 2 * Real.exp (-(k / 2) * u) by positivity)]
      have hm1 := mul_le_mul hexp_split (hρ_ub z hz) (hρ_nonneg z (hsub hz)) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t
        (Real.exp_pos (-k * φ 0)).le) (by positivity : 0 ≤ 1 + M_V * u)
      nlinarith [mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-k * φ 0)).le]
    refine ((setIntegral_mono_on (hint_Ω.mono_set hsub) (hg0_int.const_mul _).integrableOn
      isOpen_ball.measurableSet hpt).trans (setIntegral_le_integral (hg0_int.const_mul _)
      (Eventually.of_forall fun z ↦ by dsimp only [g0]; have := euclidNormSq_nonneg d z; positivity)
      )).trans ?_
    rw [integral_const_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hi01 : Integrable (fun z : Fin d → ℂ ↦ Real.exp (-k * euclidNormSq d z) +
        M_V * (euclidNormSq d z * Real.exp (-k * euclidNormSq d z))) volume := hi0.add hi1
    rw [show ∫ z : Fin d → ℂ, g0 z = Real.pi ^ d / k ^ d +
        M_V * ((d : ℝ) * (Real.pi ^ d / k ^ (d + 1))) + K_rho * k * M *
          ∫ z : Fin d → ℂ, (euclidNormSq d z) ^ 2 * Real.exp (-(k / 2) * euclidNormSq d z) from by
      dsimp only [g0]
      rw [integral_add hi01 hi2, integral_add hi0 hi1, integral_const_mul,
        integral_const_mul, integral_euclidNormSq_mul_exp d hk_pos,
        show ∫ z : Fin d → ℂ, Real.exp (-k * euclidNormSq d z) = Real.pi ^ d / k ^ d by
          simpa using integral_fock_monomial_norm_sq d (fun _ ↦ 0) hk_pos]]
    have hv2 : ∫ z : Fin d → ℂ, (euclidNormSq d z) ^ 2 * Real.exp (-(k / 2) * euclidNormSq d z) ≤
        2 ^ (d + 3) * (d : ℝ) ^ 2 * (Real.pi ^ d / k ^ (d + 2)) :=
      (integral_euclidNormSq_sq_mul_exp_le d hk2_pos).trans_eq
        (by rw [div_pow, div_div_eq_mul_div, pow_succ]; ring)
    rw [show (Real.pi ^ d / k ^ d) * (1 + ((d : ℝ) * M_V +
          2 ^ (d + 3) * (d : ℝ) ^ 2 * M * K_rho) / k) =
        Real.pi ^ d / k ^ d + M_V * ((d : ℝ) * (Real.pi ^ d / k ^ (d + 1))) +
          K_rho * k * M * (2 ^ (d + 3) * (d : ℝ) ^ 2 * (Real.pi ^ d / k ^ (d + 2))) by
      rw [pow_succ, pow_succ, pow_succ]; field_simp [hk_pos.ne', (pow_pos hk_pos d).ne']; ring]
    linarith [mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ K_rho * k * M)]
  · refine (setIntegral_mono_on (hint_Ω.mono_set Set.sdiff_subset) (hint_tail.const_mul _)
      (hΩ_meas.diff isOpen_ball.measurableSet) fun z hz ↦ ?_).trans_eq (integral_const_mul _ _)
    have hexp : Real.exp (-k * φ z) ≤
        Real.exp (-k * φ 0) * Real.exp (-(k - 1) * δ₀) * Real.exp (-(φ z - φ 0)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hφ_tail z hz])
    exact (mul_le_mul_of_nonneg_right hexp (hρ_nonneg z hz.1)).trans_eq (by ring)

/-- **Master Tian–Zelditch asymptotic expansion theorem**:
combining the upper and lower bounds gives `|B_k - k^d / π^d| ≤ (C / π^d) * k^(d - 1)`. -/
theorem tianZelditch_asymptotic_expansion (d : ℕ) (hd : 1 ≤ d) {C_up C_lo : ℝ}
    (B : ℕ → ℝ) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hub : ∀ k : ℕ, k₀ ≤ k →
      B k ≤ (k : ℝ) ^ d / Real.pi ^ d + (C_up / Real.pi ^ d) * (k : ℝ) ^ d / (k : ℝ))
    (hlb : ∀ k : ℕ, k₀ ≤ k →
      (k : ℝ) ^ d / Real.pi ^ d - (C_lo / Real.pi ^ d) * (k : ℝ) ^ d / (k : ℝ) ≤ B k) :
    ∀ k : ℕ, k₀ ≤ k →
      |B k - (k : ℝ) ^ d / Real.pi ^ d| ≤ (max C_up C_lo / Real.pi ^ d) * (k : ℝ) ^ (d - 1) := by
  intro k hk; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast le_trans hk₀ hk
  have hpow : (k : ℝ) ^ d / (k : ℝ) = (k : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    exact mul_div_cancel_right₀ _ hk_pos.ne'
  have h1 := hub k hk; have h2 := hlb k hk; rw [mul_div_assoc, hpow] at h1 h2
  have hpi : 0 < Real.pi ^ d := pow_pos Real.pi_pos d
  have hm1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left C_up C_lo) hpi.le)
    (by positivity : 0 ≤ (k : ℝ) ^ (d - 1))
  have hm2 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right C_up C_lo) hpi.le)
    (by positivity : 0 ≤ (k : ℝ) ^ (d - 1))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Big-O Tian–Zelditch asymptotic form**: `B k - k^d / π^d = O(k^(d - 1))` as `k → ∞`. -/
theorem tianZelditch_isBigO (d : ℕ) (hd : 1 ≤ d) {C_up C_lo : ℝ}
    (B : ℕ → ℝ) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hub : ∀ k : ℕ, k₀ ≤ k →
      B k ≤ (k : ℝ) ^ d / Real.pi ^ d + (C_up / Real.pi ^ d) * (k : ℝ) ^ d / (k : ℝ))
    (hlb : ∀ k : ℕ, k₀ ≤ k →
      (k : ℝ) ^ d / Real.pi ^ d - (C_lo / Real.pi ^ d) * (k : ℝ) ^ d / (k : ℝ) ≤ B k) :
    (fun k : ℕ ↦ B k - (k : ℝ) ^ d / Real.pi ^ d) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (d - 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C_up C_lo / Real.pi ^ d, eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact tianZelditch_asymptotic_expansion d hd B k₀ hk₀ hub hlb k hk

/-- **Leading-order ratio convergence**: `B k / (k^d / π^d) → 1` as `k → ∞`. -/
theorem tianZelditch_tendsto_one (d : ℕ) (hd : 1 ≤ d) {C_up C_lo : ℝ}
    (B : ℕ → ℝ) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hub : ∀ k : ℕ, k₀ ≤ k →
      B k ≤ (k : ℝ) ^ d / Real.pi ^ d + (C_up / Real.pi ^ d) * (k : ℝ) ^ d / (k : ℝ))
    (hlb : ∀ k : ℕ, k₀ ≤ k →
      (k : ℝ) ^ d / Real.pi ^ d - (C_lo / Real.pi ^ d) * (k : ℝ) ^ d / (k : ℝ) ≤ B k) :
    Tendsto (fun k : ℕ ↦ B k / ((k : ℝ) ^ d / Real.pi ^ d)) atTop (𝓝 1) := by
  have hpi : 0 < Real.pi ^ d := pow_pos Real.pi_pos d
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖B k / ((k : ℝ) ^ d / Real.pi ^ d) - 1‖ ≤ max C_up C_lo / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast le_trans hk₀ hk
    have hlead : 0 < (k : ℝ) ^ d / Real.pi ^ d := div_pos (pow_pos hk_pos d) hpi
    have hpow : (k : ℝ) ^ d = (k : ℝ) ^ (d - 1) * (k : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [Real.norm_eq_abs, show B k / ((k : ℝ) ^ d / Real.pi ^ d) - 1 =
      (B k - (k : ℝ) ^ d / Real.pi ^ d) / ((k : ℝ) ^ d / Real.pi ^ d) by field_simp [hlead.ne'],
      abs_div, abs_of_pos hlead]
    exact (div_le_div_of_nonneg_right
      (tianZelditch_asymptotic_expansion d hd B k₀ hk₀ hub hlb k hk) hlead.le).trans_eq
      (by rw [hpow]; field_simp [hpi.ne', (pow_pos hk_pos (d - 1)).ne', hk_pos.ne'])
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))).add_const (1 : ℝ)

end TianZelditchGeneral

/-! ### Section 4. Concrete Ground Evaluations and Sharpness Checks -/

section ConcreteEvaluationsAndSharpness

/-- Closed ground evaluation on $\mathbb{P}^1(\mathbb{C})$ at `Z = ![1, 0]` and degrees
`k = 1, 2`: `B_1^{ℙ^1} = 2 / π` and `B_2^{ℙ^1} = 3 / π`. -/
theorem projBergmanKernel_p1_deg_one_two :
    projBergmanKernel 1 1 ![(1 : ℂ), 0] = 2 / Real.pi ∧
      projBergmanKernel 1 2 ![(1 : ℂ), 0] = 3 / Real.pi := by
  have hZ : ![(1 : ℂ), 0] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  exact ⟨by rw [projBergmanKernel_eq 1 1 hZ]; simp [Nat.factorial],
    by rw [projBergmanKernel_eq 1 2 hZ]; simp [Nat.factorial]; ring⟩

/-- Closed ground evaluation on $\mathbb{P}^2(\mathbb{C})$ at `Z = ![1, 0, 0]` and degrees
`k = 1, 2`: `B_1^{ℙ^2} = 6 / π²` and `B_2^{ℙ^2} = 12 / π²`. -/
theorem projBergmanKernel_p2_deg_one_two :
    projBergmanKernel 2 1 ![(1 : ℂ), 0, 0] = 6 / Real.pi ^ 2 ∧
      projBergmanKernel 2 2 ![(1 : ℂ), 0, 0] = 12 / Real.pi ^ 2 := by
  have hZ : ![(1 : ℂ), 0, 0] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  exact ⟨by rw [projBergmanKernel_eq 2 1 hZ]; simp [Nat.factorial],
    by rw [projBergmanKernel_eq 2 2 hZ]; simp [Nat.factorial]; ring⟩

/-- Closed Bargmann–Fock ground evaluation on $\mathbb{C}^1$ and $\mathbb{C}^2$ at `z = 0`,
plus exact off-diagonal Gaussian decay at `(0, ![1])` for `k = 1`. -/
theorem fockBergmanKernel_c1_c2_eval :
    fockTruncatedBergmanKernel 1 3 2 0 = 2 / Real.pi ∧
      fockTruncatedBergmanKernel 2 3 2 0 = 4 / Real.pi ^ 2 ∧
      ‖fockOffDiagKernel 1 1 0 ![(1 : ℂ)]‖ = (1 / Real.pi) * Real.exp (-(1 / 2)) :=
  ⟨by rw [fockTruncatedBergmanKernel_zero 1 (by norm_num) 2]; ring,
   by rw [fockTruncatedBergmanKernel_zero 2 (by norm_num) 2]; ring,
   by rw [norm_fockOffDiagKernel 1 zero_le_one]; simp [euclidNormSq]⟩

/-- **Sharpness of the $O(k^{d - 1})$ remainder**: on $\mathbb{P}^1(\mathbb{C})$, the
subleading term `B_k^{ℙ^1}(![1, 0]) - k / π` equals `1 / π ≠ 0` for every `k`. -/
theorem not_tendsto_projBergmanKernel_p1_sub_leading_zero :
    ¬ Tendsto (fun k : ℕ ↦ projBergmanKernel 1 k ![(1 : ℂ), 0] - (k : ℝ) / Real.pi)
        atTop (𝓝 0) := by
  have hZ : ![(1 : ℂ), 0] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hconst : ∀ k : ℕ, projBergmanKernel 1 k ![(1 : ℂ), 0] - (k : ℝ) / Real.pi = 1 / Real.pi := by
    intro k; rw [projBergmanKernel_eq_rising_prod 1 k hZ]
    simp only [Finset.prod_range_one, pow_one, Nat.cast_add, Nat.cast_one]; ring
  simp_rw [hconst]
  exact fun hlim ↦ (div_pos one_pos Real.pi_pos).ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Sharpness of the leading constant $1 / \pi^d$**: on $\mathbb{C}^1$ with rescaled
curvature `λ = 2 ≠ 1`, the ratio `B_{2 k}^{Fock}(0) / (k / π)` is identically `2 ≠ 1`. -/
theorem not_tendsto_fock_rescaled_ratio_one :
    ¬ Tendsto (fun k : ℕ ↦
        fockTruncatedBergmanKernel 1 1 (2 * (k : ℝ)) 0 / ((k : ℝ) / Real.pi))
      atTop (𝓝 1) := by
  have hev : (fun k : ℕ ↦
      fockTruncatedBergmanKernel 1 1 (2 * (k : ℝ)) 0 / ((k : ℝ) / Real.pi)) =ᶠ[atTop]
      fun _ ↦ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [fockTruncatedBergmanKernel_zero 1 le_rfl (2 * (k : ℝ)), pow_one]
    field_simp [hk_pos.ne', Real.pi_pos.ne']
  exact fun hlim ↦ by
    have heq : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)
    norm_num at heq

/-- **Sharpness of basepoint-freeness**: on `ℂ` with the zero evaluation functional (a basepoint),
the diagonal Bergman kernel vanishes identically even with a strictly positive metric weight. -/
theorem bergmanKernel_zero_at_basepoint :
    bergmanKernel (0 : ℂ →ₗ[ℂ] ℂ) (Real.exp (-1)) = 0 :=
  bergmanKernel_eq_zero_of_ev_zero rfl _

end ConcreteEvaluationsAndSharpness

end PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
