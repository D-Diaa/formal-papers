module

public import TauCeti.LowDimTopology.Heegaard.RelativeGrading

import Mathlib.Algebra.BigOperators.Field

/-!
# Unconditional Integrality of Combinatorial Lipshitz Maslov Indices

This module establishes the unconditional integrality of combinatorial Lipshitz disk Maslov indices
on finite Heegaard region systems (`TauCeti.HeegaardRegionSystem`): for every domain `D` connecting
generator `x` to generator `y` and every region Euler-characteristic assignment `χ`, the rational
Maslov index `H.maslovIndex χ x y D` lies in `AddSubgroup.zmultiples (1 : ℚ)` (`∈ ℤ`). The proof
reduces the quarter-integer point-measure term to a pointwise crossing-compatible modulo-`4`
telescoping identity on `α`- and `β`-arc boundaries. Consequently, every periodic Maslov index and
every singly pointed relative Maslov grading takes integer values.

## Main declarations

- `TauCeti.HeegaardRegionSystem.IsDomainBetween.maslovIndex_mem_zmultiples_one`: unconditional
  integrality of `H.maslovIndex χ x y D` for any domain `D` connecting `x` to `y`.
- `TauCeti.HeegaardRegionSystem.IsDomainBetween.exists_int_maslovIndex_eq`: existential integer
  formulation of `maslovIndex_mem_zmultiples_one`.
- `TauCeti.HeegaardRegionSystem.periodicMaslovIndices_le_zmultiples_one`: every periodic Maslov
  index at a generator `x` lies in `AddSubgroup.zmultiples (1 : ℚ)`.
- `TauCeti.HeegaardRegionSystem.IsDomainBetween.maslovIndex_sub_two_mul_mem_zmultiples_one`:
  integrality of `μ(D) - 2 n_z(D)`.
- `TauCeti.HeegaardRegionSystem.relativeGrading_mem_zmultiples_one`: integrality of singly pointed
  relative Maslov gradings when periodic Maslov indices vanish.
-/

@[expose] public section

namespace TauCeti.HeegaardRegionSystem

/-! ### Unconditional integrality of combinatorial Lipshitz Maslov indices -/

section MaslovIntegrality

variable {n : ℕ} {Point Region Basepoint : Type*}
  {H : HeegaardRegionSystem n Point Region Basepoint}

private theorem generatorChain_mul_sub_one (x : H.Generator) (p : Point) :
    H.generatorChain x p * (H.generatorChain x p - 1) = 0 := by
  classical
  rw [HeegaardIntersectionSystem.generatorChain_apply]
  split_ifs <;> norm_num

private theorem crossing_corner_sum_eq (D : Region → ℤ) (p : Point) :
    D (H.alphaLeft (H.alphaNext.symm p)) + D (H.alphaRight (H.alphaNext.symm p)) +
        D (H.alphaLeft p) + D (H.alphaRight p) =
      D (H.betaLeft (H.betaNext.symm p)) + D (H.betaRight (H.betaNext.symm p)) +
        D (H.betaLeft p) + D (H.betaRight p) := by
  rcases H.crossingCompatible p with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
    · rw [h₁, h₂, h₃, h₄]; ring

private theorem crossing_beta_prod_eq (D : Region → ℤ) (p : Point) :
    (D (H.betaLeft p) - D (H.betaRight p)) *
        (D (H.betaLeft (H.betaNext.symm p)) - D (H.betaRight (H.betaNext.symm p))) =
      (D (H.alphaLeft (H.alphaNext.symm p)) - D (H.alphaLeft p)) *
        (D (H.alphaRight (H.alphaNext.symm p)) - D (H.alphaRight p)) := by
  rcases H.crossingCompatible p with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · rw [h₁, h₂, h₃, h₄]
  · rw [h₁, h₂, h₃, h₄]; ring

private theorem pointwise_four_dvd_identity {x y u v up vp w z wp zp : ℤ}
    (hx : x * (x - 1) = 0) (hy : y * (y - 1) = 0)
    (ha : (u - v) - (up - vp) = y - x) (hb : (w - z) - (wp - zp) = x - y)
    (hsum : u + v + up + vp = w + z + wp + zp)
    (hprod : (wp - zp) * (w - z) = (u - up) * (v - vp)) :
    (x + y - 1) * (u + v + up + vp) =
      ((u ^ 2 - v ^ 2 - u + v - 2 * u * v) - (up ^ 2 - vp ^ 2 - up + vp - 2 * up * vp)) +
        (((w - z) ^ 2 - (w + z)) - ((wp - zp) ^ 2 - (wp + zp))) +
        2 * ((wp - zp) ^ 2 - (wp - zp)) +
        4 * (x * (v + up + y - 1) + u * vp - up * vp - zp) := by
  have hy' : y = x + (u - v) - (up - vp) := by omega
  have hsq : (w - z) ^ 2 + (wp - zp) ^ 2 = (x - y) ^ 2 + 2 * ((u - up) * (v - vp)) := by
    calc (w - z) ^ 2 + (wp - zp) ^ 2
        = ((w - z) - (wp - zp)) ^ 2 + 2 * ((wp - zp) * (w - z)) := by ring
      _ = (x - y) ^ 2 + 2 * ((u - up) * (v - vp)) := by rw [hb, hprod]
  have hlin : -(w + z) + (wp + zp) - 2 * (wp - zp) - 4 * zp = -(u + v + up + vp) := by omega
  calc (x + y - 1) * (u + v + up + vp)
      = (x + y - 1) * (u + v + up + vp) + 3 * (x * (x - 1)) + y * (y - 1) := by rw [hx, hy]; ring
    _ = ((u ^ 2 - v ^ 2 - u + v - 2 * u * v) - (up ^ 2 - vp ^ 2 - up + vp - 2 * up * vp)) +
          ((x - y) ^ 2 + 2 * ((u - up) * (v - vp))) - (u + v + up + vp) +
          4 * (x * (v + up + y - 1) + u * vp - up * vp) := by subst hy'; ring
    _ = ((u ^ 2 - v ^ 2 - u + v - 2 * u * v) - (up ^ 2 - vp ^ 2 - up + vp - 2 * up * vp)) +
          ((w - z) ^ 2 + (wp - zp) ^ 2) + (-(w + z) + (wp + zp) - 2 * (wp - zp) - 4 * zp) +
          4 * (x * (v + up + y - 1) + u * vp - up * vp) := by rw [← hsq, hlin]; ring
    _ = ((u ^ 2 - v ^ 2 - u + v - 2 * u * v) - (up ^ 2 - vp ^ 2 - up + vp - 2 * up * vp)) +
          (((w - z) ^ 2 - (w + z)) - ((wp - zp) ^ 2 - (wp + zp))) +
          2 * ((wp - zp) ^ 2 - (wp - zp)) +
          4 * (x * (v + up + y - 1) + u * vp - up * vp - zp) := by ring

/-- **Integrality of combinatorial Lipshitz Maslov indices**: for every domain `D` connecting
generator `x` to generator `y` and every region Euler-characteristic assignment `χ`, the rational
Maslov index `H.maslovIndex χ x y D` is an integer (`∈ AddSubgroup.zmultiples (1 : ℚ)`). -/
theorem IsDomainBetween.maslovIndex_mem_zmultiples_one [Fintype Point] [DecidableEq Region]
    [Fintype Region] (χ : Region → ℤ) {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) :
    H.maslovIndex χ x y D ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  have hdvd : 4 ∣ ∑ p : Point, (H.generatorChain x p + H.generatorChain y p - 1) *
      (D (H.alphaLeft (H.alphaNext.symm p)) + D (H.alphaRight (H.alphaNext.symm p)) +
        D (H.alphaLeft p) + D (H.alphaRight p)) := by
    let fα : Point → ℤ := fun p ↦
      D (H.alphaLeft p) ^ 2 - D (H.alphaRight p) ^ 2 - D (H.alphaLeft p) +
        D (H.alphaRight p) - 2 * D (H.alphaLeft p) * D (H.alphaRight p)
    let fβ : Point → ℤ := fun p ↦
      (D (H.betaLeft p) - D (H.betaRight p)) ^ 2 - (D (H.betaLeft p) + D (H.betaRight p))
    have hpt : ∀ p : Point,
        (H.generatorChain x p + H.generatorChain y p - 1) *
            (D (H.alphaLeft (H.alphaNext.symm p)) + D (H.alphaRight (H.alphaNext.symm p)) +
              D (H.alphaLeft p) + D (H.alphaRight p)) =
          (fα (H.alphaNext.symm p) - fα p) + (fβ (H.betaNext.symm p) - fβ p) +
            2 * ((D (H.betaLeft p) - D (H.betaRight p)) ^ 2 -
              (D (H.betaLeft p) - D (H.betaRight p))) +
            4 * (H.generatorChain x p *
                (D (H.alphaRight (H.alphaNext.symm p)) + D (H.alphaLeft p) +
                  H.generatorChain y p - 1) +
              D (H.alphaLeft (H.alphaNext.symm p)) * D (H.alphaRight p) -
              D (H.alphaLeft p) * D (H.alphaRight p) - D (H.betaRight p)) := fun p ↦ by
      have ha : (D (H.alphaLeft (H.alphaNext.symm p)) - D (H.alphaRight (H.alphaNext.symm p))) -
          (D (H.alphaLeft p) - D (H.alphaRight p)) =
            H.generatorChain y p - H.generatorChain x p := by
        simpa only [alphaArcBoundary_apply, alphaBoundary_apply, Pi.sub_apply] using
          congrFun (isDomainBetween_iff.mp hD).1 p
      have hb : (D (H.betaLeft (H.betaNext.symm p)) - D (H.betaRight (H.betaNext.symm p))) -
          (D (H.betaLeft p) - D (H.betaRight p)) =
            H.generatorChain x p - H.generatorChain y p := by
        simpa only [betaArcBoundary_apply, betaBoundary_apply, Pi.sub_apply] using
          congrFun (isDomainBetween_iff.mp hD).2 p
      exact pointwise_four_dvd_identity
        (generatorChain_mul_sub_one x p) (generatorChain_mul_sub_one y p)
        ha hb (crossing_corner_sum_eq D p) (crossing_beta_prod_eq D p)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp H.alphaNext.symm fα, Equiv.sum_comp H.betaNext.symm fβ, sub_self, zero_add]
    refine dvd_add (Finset.dvd_sum fun p _ ↦ ?_) (Finset.dvd_sum fun _ _ ↦ dvd_mul_right 4 _)
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (D (H.betaLeft p) - D (H.betaRight p))
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hdvd
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨∑ r, χ r * D r + k, ?_⟩
  rw [zsmul_eq_mul, mul_one, maslovIndex_apply, eulerMeasure_eq_sub_sum_pointMeasure]
  have hquarter : H.generatorPointMeasure x D + H.generatorPointMeasure y D -
      ∑ p, H.pointMeasure D p = (k : ℚ) := by
    rw [generatorPointMeasure_eq_sum_generatorChain, generatorPointMeasure_eq_sum_generatorChain]
    have hsum : (∑ p : Point, (H.generatorChain x p : ℚ) * H.pointMeasure D p +
        ∑ p : Point, (H.generatorChain y p : ℚ) * H.pointMeasure D p -
        ∑ p : Point, H.pointMeasure D p) =
        ((∑ p : Point, (H.generatorChain x p + H.generatorChain y p - 1) *
          (D (H.alphaLeft (H.alphaNext.symm p)) + D (H.alphaRight (H.alphaNext.symm p)) +
            D (H.alphaLeft p) + D (H.alphaRight p)) : ℤ) : ℚ) / 4 := by
      push_cast
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [pointMeasure_apply]; ring
    rw [hsum, hk]; push_cast; ring
  push_cast; linarith

/-- Equivalent existential integer formulation of `maslovIndex_mem_zmultiples_one`. -/
theorem IsDomainBetween.exists_int_maslovIndex_eq [Fintype Point] [DecidableEq Region]
    [Fintype Region] (χ : Region → ℤ) {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) :
    ∃ m : ℤ, H.maslovIndex χ x y D = m := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hD.maslovIndex_mem_zmultiples_one χ)
  exact ⟨m, by simpa [zsmul_eq_mul] using hm.symm⟩

/-- Every periodic Maslov index at a generator `x` is an integer (`≤ AddSubgroup.zmultiples 1`). -/
theorem periodicMaslovIndices_le_zmultiples_one [Fintype Point] [DecidableEq Region]
    [Fintype Region] (H : HeegaardRegionSystem n Point Region Basepoint)
    (χ : Region → ℤ) (x : H.Generator) :
    H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (1 : ℚ) := by
  rintro q hq
  obtain ⟨P, hP, rfl⟩ := mem_periodicMaslovIndices_iff.mp hq
  exact (isDomainBetween_self_iff.mpr hP).1.maslovIndex_mem_zmultiples_one χ

/-- For any domain `D` connecting `x` to `y` and any basepoint `z`, `μ(D) - 2 n_z(D)` is an
integer. -/
theorem IsDomainBetween.maslovIndex_sub_two_mul_mem_zmultiples_one [Fintype Point]
    [DecidableEq Region] [Fintype Region] (χ : Region → ℤ) (z : Basepoint)
    {x y : H.Generator} {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    H.maslovIndex χ x y D - 2 * D (H.basepoint z) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
  sub_mem (hD.maslovIndex_mem_zmultiples_one χ)
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨2 * D (H.basepoint z), by simp [zsmul_eq_mul]⟩)

/-- In a singly pointed genus-`n` diagram whose periodic domains have Maslov index zero at `x`,
`H.relativeGrading χ x y` is an integer for every generator `y`. -/
theorem relativeGrading_mem_zmultiples_one [Fintype Point] [DecidableEq Region] [Fintype Region]
    [Fintype Basepoint] [Subsingleton Basepoint]
    (H : HeegaardRegionSystem n Point Region Basepoint)
    {χ : Region → ℤ} (z : Basepoint) (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
    {x : H.Generator} (hP : ∀ P ∈ H.periodicDomains, H.maslovIndex χ x x P = 0)
    (y : H.Generator) :
    H.relativeGrading χ x y ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  by_cases hdom : ∃ D, H.IsDomainBetween x y D
  · obtain ⟨D, hD⟩ := hdom
    rw [hD.relativeGrading_eq
      (maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton z hχ) hP,
      Fintype.sum_subsingleton _ z]
    exact hD.maslovIndex_sub_two_mul_mem_zmultiples_one χ z
  · push Not at hdom
    rw [H.relativeGrading_of_forall_not_isDomainBetween hdom]
    exact zero_mem _

end MaslovIntegrality

end TauCeti.HeegaardRegionSystem
end
