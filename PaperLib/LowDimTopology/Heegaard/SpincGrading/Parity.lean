module

public import PaperLib.LowDimTopology.Heegaard.SpincGrading.Basic

import Mathlib.Algebra.BigOperators.Field

/-!
# `ZMod 2` Maslov Parity Grading and Combinatorial Hopf Euler Characteristic

This module constructs the relative `ZMod 2` Maslov parity grading `maslovParity` on singly pointed
genus-`n` Heegaard region systems (`TauCeti.HeegaardRegionSystem`) with even periodic Maslov
indices, splits each `Spin^c` chain summand and hat homology module into even and odd parity
pieces, and proves the combinatorial Hopf trace / Euler characteristic formula
`dim HF̂₀ - dim HF̂₁ = #even - #odd` together with the Euler-characteristic rank lower bound and
anchor independence.

## Main declarations

- `HeegaardRegionSystem.maslovParity`,
  `HeegaardRegionSystem.maslovParity_def`,
  `HeegaardRegionSystem.maslovParity_of_not_sameSpinc`,
  `HeegaardRegionSystem.IsDomainBetween.maslovParity_eq_intCast`,
  `HeegaardRegionSystem.maslovParity_self`,
  `HeegaardRegionSystem.maslovParity_add`,
  `HeegaardRegionSystem.maslovParity_comm`,
  `HeegaardRegionSystem.maslovParity_eq_add_one_of_hatCoefficient_ne_zero`: `ZMod 2` Maslov parity,
  domain independence, additivity, symmetry, and parity flip under `hatDifferential`.
- `HeegaardRegionSystem.spincParityChainPiece`,
  `HeegaardRegionSystem.finrank_spincParityChainPiece`,
  `HeegaardRegionSystem.spincParityChainProj`,
  `HeegaardRegionSystem.spincParityChainIncl`,
  `HeegaardRegionSystem.spincChainPieceEquivParityProd`: even/odd `Spin^c` chain summands and
  direct-sum splitting.
- `HeegaardRegionSystem.spincHatDifferentialEven`,
  `HeegaardRegionSystem.spincHatDifferentialOdd`,
  `HeegaardRegionSystem.spincHatHomologyEven`,
  `HeegaardRegionSystem.spincHatHomologyOdd`,
  `HeegaardRegionSystem.spincHatHomologyEquivEvenProdOdd`,
  `HeegaardRegionSystem.eulerChar_spincHatHomology`,
  `HeegaardRegionSystem.natAbs_eulerChar_le_finrank_spincHatHomology`,
  `HeegaardRegionSystem.natAbs_spincEulerChar_congr_anchor`: even/odd homology splitting,
  combinatorial Hopf Euler characteristic formula, rank lower bound, and anchor independence.
-/

@[expose] public section

open TauCeti
open TauCeti.HeegaardRegionSystem (coe_spincHatDifferential_apply
  hatCoefficient_ne_zero_imp_sameSpinc hatDifferential_apply mem_hatDomains_iff
  mem_spincChainPiece_iff nonempty_hatDomains_of_hatCoefficient_ne_zero
  sameSpinc_iff_exists_isDomainBetween spincHatHomologyMk_eq_zero_iff spincMk_eq_iff)

namespace HeegaardRegionSystem

/-! ### `ZMod 2` Maslov parity grading and combinatorial Hopf Euler characteristic -/

private theorem generatorChain_mul_sub_one {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint) (x : H.Generator) (p : Point) :
    H.generatorChain x p * (H.generatorChain x p - 1) = 0 := by
  classical
  rw [HeegaardIntersectionSystem.generatorChain_apply]
  split_ifs <;> norm_num

private theorem crossing_corner_sum_eq {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint) (D : Region → ℤ) (p : Point) :
    D (H.alphaLeft (H.alphaNext.symm p)) + D (H.alphaRight (H.alphaNext.symm p)) +
        D (H.alphaLeft p) + D (H.alphaRight p) =
      D (H.betaLeft (H.betaNext.symm p)) + D (H.betaRight (H.betaNext.symm p)) +
        D (H.betaLeft p) + D (H.betaRight p) := by
  rcases H.crossingCompatible p with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
    · rw [h₁, h₂, h₃, h₄]; ring

private theorem crossing_beta_prod_eq {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint) (D : Region → ℤ) (p : Point) :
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

private theorem maslovIndex_sub_two_mul_mem_zmultiples_one_of_isDomainBetween
    {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (z : Basepoint) {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) :
    H.maslovIndex χ x y D - 2 * D (H.basepoint z) ∈ AddSubgroup.zmultiples (1 : ℚ) := by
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
        simpa only [TauCeti.HeegaardRegionSystem.alphaArcBoundary_apply,
          TauCeti.HeegaardRegionSystem.alphaBoundary_apply, Pi.sub_apply] using
          congrFun (TauCeti.HeegaardRegionSystem.isDomainBetween_iff.mp hD).1 p
      have hb : (D (H.betaLeft (H.betaNext.symm p)) - D (H.betaRight (H.betaNext.symm p))) -
          (D (H.betaLeft p) - D (H.betaRight p)) =
            H.generatorChain x p - H.generatorChain y p := by
        simpa only [TauCeti.HeegaardRegionSystem.betaArcBoundary_apply,
          TauCeti.HeegaardRegionSystem.betaBoundary_apply, Pi.sub_apply] using
          congrFun (TauCeti.HeegaardRegionSystem.isDomainBetween_iff.mp hD).2 p
      exact pointwise_four_dvd_identity
        (generatorChain_mul_sub_one H x p) (generatorChain_mul_sub_one H y p)
        ha hb (crossing_corner_sum_eq H D p) (crossing_beta_prod_eq H D p)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp H.alphaNext.symm fα, Equiv.sum_comp H.betaNext.symm fβ, sub_self, zero_add]
    refine dvd_add (Finset.dvd_sum fun p _ ↦ ?_) (Finset.dvd_sum fun _ _ ↦ dvd_mul_right 4 _)
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (D (H.betaLeft p) - D (H.betaRight p))
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hdvd
  have hmaslov : H.maslovIndex χ x y D ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨∑ r, χ r * D r + k, ?_⟩
    rw [zsmul_eq_mul, mul_one, TauCeti.HeegaardRegionSystem.maslovIndex_apply,
      TauCeti.HeegaardRegionSystem.eulerMeasure_eq_sub_sum_pointMeasure]
    have hquarter : H.generatorPointMeasure x D + H.generatorPointMeasure y D -
        ∑ p, H.pointMeasure D p = (k : ℚ) := by
      rw [TauCeti.HeegaardRegionSystem.generatorPointMeasure_eq_sum_generatorChain,
        TauCeti.HeegaardRegionSystem.generatorPointMeasure_eq_sum_generatorChain]
      have hsum : (∑ p : Point, (H.generatorChain x p : ℚ) * H.pointMeasure D p +
          ∑ p : Point, (H.generatorChain y p : ℚ) * H.pointMeasure D p -
          ∑ p : Point, H.pointMeasure D p) =
          ((∑ p : Point, (H.generatorChain x p + H.generatorChain y p - 1) *
            (D (H.alphaLeft (H.alphaNext.symm p)) + D (H.alphaRight (H.alphaNext.symm p)) +
              D (H.alphaLeft p) + D (H.alphaRight p)) : ℤ) : ℚ) / 4 := by
        push_cast
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [TauCeti.HeegaardRegionSystem.pointMeasure_apply]; ring
      rw [hsum, hk]; push_cast; ring
    push_cast; linarith
  exact sub_mem hmaslov
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨2 * D (H.basepoint z), by simp [zsmul_eq_mul]⟩)

section MaslovParity

variable {n : ℕ} {Point Region Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

/-- Relative `ZMod 2` Maslov parity `gr₂(x, y)`: reduces the numerator of
`H.relativeGrading χ x y`
(`μ(D) - 2 ∑ z, n_z(D)`) modulo `2` when a domain `D` connects `x` to `y`, and equals `0`
otherwise. -/
noncomputable def maslovParity (χ : Region → ℤ) (x y : H.Generator) : ZMod 2 :=
  ((H.relativeGrading χ x y).num : ZMod 2)

/-- Defining formula for `HeegaardRegionSystem.maslovParity`. -/
theorem maslovParity_def (χ : Region → ℤ) (x y : H.Generator) :
    maslovParity H χ x y = ((H.relativeGrading χ x y).num : ZMod 2) := rfl

variable {H} in
/-- When no domain connects `x` to `y`, `maslovParity` vanishes. -/
theorem maslovParity_of_not_sameSpinc {χ : Region → ℤ} {x y : H.Generator}
    (h : ¬H.SameSpinc x y) : maslovParity H χ x y = 0 := by
  have hdom : ∀ D, ¬H.IsDomainBetween x y D := fun D hD ↦
    h (sameSpinc_iff_exists_isDomainBetween.mpr ⟨D, hD⟩)
  rw [maslovParity_def, H.relativeGrading_of_forall_not_isDomainBetween hdom]; simp

variable {H} in
/-- **Domain-independent characterization of `maslovParity`**: on a singly pointed genus-`n`
diagram (`∑ χ - #Point = 2 - 2n`) with even periodic Maslov indices at `x`, for any domain `D`
connecting `x` to `y` and integer `m` with `μ(D) - 2 n_z(D) = m`, `maslovParity H χ x y = m`. -/
theorem IsDomainBetween.maslovParity_eq_intCast [Subsingleton Basepoint]
    {χ : Region → ℤ} (z : Basepoint) (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
    {x y : H.Generator} (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ))
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D)
    {m : ℤ} (hm : H.maslovIndex χ x y D - 2 * D (H.basepoint z) = m) :
    maslovParity H χ x y = (m : ZMod 2) := by
  have hcoe := hD.coe_relativeGrading_eq
    (H.maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton z hχ)
  rw [Fintype.sum_subsingleton _ z] at hcoe
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hP (QuotientAddGroup.eq_iff_sub_mem.mp hcoe))
  have hrel : H.relativeGrading χ x y = (m + 2 * k : ℤ) := by
    have hk' : (k • (2 : ℚ)) = (2 * k : ℚ) := by rw [zsmul_eq_mul]; ring
    rw [hk'] at hk; push_cast; linarith
  rw [maslovParity_def, hrel, Rat.num_intCast]; push_cast; simp [(by decide : (2 : ZMod 2) = 0)]

section SinglyPointedParity

variable [Subsingleton Basepoint] {χ : Region → ℤ} (z : Basepoint)
  (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))

include z hχ in
/-- Self-parity vanishes when periodic Maslov indices at `x` are even. -/
theorem maslovParity_self {x : H.Generator}
    (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    maslovParity H χ x x = 0 := by
  simpa using
    IsDomainBetween.maslovParity_eq_intCast z hχ hP (H.isDomainBetween_zero x) (m := 0) (by simp)

include z hχ in
/-- Additivity of `maslovParity` along domains in the same `Spin^c` class. -/
theorem maslovParity_add {x y w : H.Generator}
    (hxy : H.SameSpinc x y) (hyw : H.SameSpinc y w)
    (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    maslovParity H χ x w = maslovParity H χ x y + maslovParity H χ y w := by
  obtain ⟨D₁, hD₁⟩ := sameSpinc_iff_exists_isDomainBetween.mp hxy
  obtain ⟨D₂, hD₂⟩ := sameSpinc_iff_exists_isDomainBetween.mp hyw
  have hPy : H.periodicMaslovIndices χ y ≤ AddSubgroup.zmultiples (2 : ℚ) :=
    hD₁.periodicMaslovIndices_eq ▸ hP
  obtain ⟨m₁, hm₁⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (maslovIndex_sub_two_mul_mem_zmultiples_one_of_isDomainBetween H χ z hD₁)
  obtain ⟨m₂, hm₂⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (maslovIndex_sub_two_mul_mem_zmultiples_one_of_isDomainBetween H χ z hD₂)
  have hm₁_eq : H.maslovIndex χ x y D₁ - 2 * D₁ (H.basepoint z) = (m₁ : ℚ) := by
    simpa [zsmul_eq_mul] using hm₁.symm
  have hm₂_eq : H.maslovIndex χ y w D₂ - 2 * D₂ (H.basepoint z) = (m₂ : ℚ) := by
    simpa [zsmul_eq_mul] using hm₂.symm
  have hm₁₂ : H.maslovIndex χ x w (D₁ + D₂) - 2 * (D₁ + D₂) (H.basepoint z) = (m₁ + m₂ : ℤ) := by
    rw [hD₁.maslovIndex_add χ hD₂]; push_cast [Pi.add_apply]; linarith
  rw [IsDomainBetween.maslovParity_eq_intCast z hχ hP (hD₁.add hD₂) hm₁₂,
    IsDomainBetween.maslovParity_eq_intCast z hχ hP hD₁ hm₁_eq,
    IsDomainBetween.maslovParity_eq_intCast z hχ hPy hD₂ hm₂_eq, Int.cast_add]

include z hχ in
/-- Symmetry of `maslovParity` in `ZMod 2`: `gr₂(y, x) = gr₂(x, y)`. -/
theorem maslovParity_comm {x y : H.Generator}
    (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    maslovParity H χ y x = maslovParity H χ x y := by
  by_cases hxy : H.SameSpinc x y
  · have hsum := maslovParity_add H z hχ hxy hxy.symm hP
    rw [maslovParity_self H z hχ hP, add_comm] at hsum
    exact CharTwo.add_eq_zero.mp hsum.symm
  · rw [maslovParity_of_not_sameSpinc (fun h ↦ hxy h.symm), maslovParity_of_not_sameSpinc hxy]

include z hχ in
/-- **Parity shift under `hatDifferential`**: if `H.hatCoefficient χ x y ≠ 0` and `x ∈ [x₀]`, then
`y ∈ [x₀]` and the anchored `ZMod 2` Maslov parity flips by `1`. -/
theorem maslovParity_eq_add_one_of_hatCoefficient_ne_zero
    {x₀ x y : H.Generator} (hx : H.SameSpinc x x₀) (hcoeff : H.hatCoefficient χ x y ≠ 0)
    (hP : H.periodicMaslovIndices χ x₀ ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    maslovParity H χ x x₀ = maslovParity H χ y x₀ + 1 := by
  obtain ⟨D, hDhat⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hcoeff
  obtain ⟨hD, hz, -, hμ⟩ := mem_hatDomains_iff.mp hDhat
  obtain ⟨D₀, hD₀⟩ := sameSpinc_iff_exists_isDomainBetween.mp hx.symm
  have hxy : H.SameSpinc x y := sameSpinc_iff_exists_isDomainBetween.mpr ⟨D, hD⟩
  have hPx : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ) :=
    hD₀.periodicMaslovIndices_eq ▸ hP
  have hpar_xy : maslovParity H χ x y = 1 := by
    simpa using IsDomainBetween.maslovParity_eq_intCast z hχ hPx hD (m := 1)
      (by rw [hμ, hz z]; norm_num)
  rw [maslovParity_add H z hχ hxy (hxy.symm.trans hx) hPx, hpar_xy, add_comm]

end SinglyPointedParity

/-- Homogeneous parity-`p` chain piece inside the `Spin^c` class of `x₀`
(`σ_{x₀}(x) = gr₂(x, x₀)`). -/
noncomputable def spincParityChainPiece (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) : Submodule (ZMod 2) (H.Generator →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x | H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p}

/-- Defining formula for `HeegaardRegionSystem.spincParityChainPiece`. -/
theorem spincParityChainPiece_def (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    spincParityChainPiece H χ x₀ p =
      Finsupp.supported (ZMod 2) (ZMod 2) {x | H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p} :=
  rfl

variable {H} in
/-- A chain `c` lies in `spincParityChainPiece H χ x₀ p` iff every generator in `c.support` is
in the `Spin^c` class of `x₀` and has Maslov parity `p` relative to `x₀`. -/
@[simp, grind =]
theorem mem_spincParityChainPiece_iff {χ : Region → ℤ} {x₀ : H.Generator}
    {p : ZMod 2} {c : H.Generator →₀ ZMod 2} :
    c ∈ spincParityChainPiece H χ x₀ p ↔
      ∀ x ∈ c.support, H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p := by
  simp [spincParityChainPiece, Finsupp.mem_supported, Set.subset_def]

/-- Dimension of the parity-`p` chain summand equals the count of generators in `[x₀]` of parity
`p`. -/
theorem finrank_spincParityChainPiece (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    Module.finrank (ZMod 2) (spincParityChainPiece H χ x₀ p) =
      by classical exact
        (Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p).card := by
  classical
  let S : Set H.Generator := {x | H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p}
  let e : spincParityChainPiece H χ x₀ p ≃ₗ[ZMod 2] (S →₀ ZMod 2) :=
    Finsupp.supportedEquivFinsupp (M := ZMod 2) (R := ZMod 2) S
  rw [e.finrank_eq, Module.finrank_finsupp_self]
  exact Fintype.card_of_subtype (Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧
    maslovParity H χ x x₀ = p) fun _ ↦ by simp [S]

/-- Projection from `spincChainPiece (H.spincMk x₀)` onto its parity-`p` summand. -/
noncomputable def spincParityChainProj (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    H.spincChainPiece (H.spincMk x₀) →ₗ[ZMod 2] spincParityChainPiece H χ x₀ p := by
  classical
  exact (Finsupp.restrictDom (ZMod 2) (ZMod 2)
    {x | H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p}).comp
    (H.spincChainPiece (H.spincMk x₀)).subtype

/-- Coordinate evaluation of `spincParityChainProj H χ x₀ p c` at a generator `x`. -/
theorem coe_spincParityChainProj_apply (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) (c : H.spincChainPiece (H.spincMk x₀)) (x : H.Generator) :
    (spincParityChainProj H χ x₀ p c : H.Generator →₀ ZMod 2) x =
      by classical exact
        if H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p then c.1 x else 0 := by
  classical
  change Finsupp.filter (fun y ↦ H.SameSpinc x₀ y ∧ maslovParity H χ y x₀ = p) c.1 x = _
  rw [Finsupp.filter_apply]

/-- Inclusion of `spincParityChainPiece H χ x₀ p` into `spincChainPiece (H.spincMk x₀)`. -/
noncomputable def spincParityChainIncl (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    spincParityChainPiece H χ x₀ p →ₗ[ZMod 2] H.spincChainPiece (H.spincMk x₀) :=
  (spincParityChainPiece H χ x₀ p).subtype.codRestrict (H.spincChainPiece (H.spincMk x₀))
    fun c ↦ mem_spincChainPiece_iff.mpr fun x hx ↦
      spincMk_eq_iff.mpr (mem_spincParityChainPiece_iff.mp c.2 x hx).1.symm

/-- Coercion of `spincParityChainIncl H χ x₀ p c` into the full chain module is `c.1`. -/
@[simp]
theorem coe_spincParityChainIncl_apply (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) (c : spincParityChainPiece H χ x₀ p) :
    (spincParityChainIncl H χ x₀ p c : H.Generator →₀ ZMod 2) = c.1 := rfl

private theorem spincParityChainProj_incl_same (χ : Region → ℤ)
    (x₀ : H.Generator) (p : ZMod 2) (c : spincParityChainPiece H χ x₀ p) :
    spincParityChainProj H χ x₀ p (spincParityChainIncl H χ x₀ p c) = c := by
  classical
  apply Subtype.ext; ext x
  rw [coe_spincParityChainProj_apply, coe_spincParityChainIncl_apply]
  split_ifs with hx
  · rfl
  · by_contra hne
    exact hx (mem_spincParityChainPiece_iff.mp c.2 x (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

private theorem spincParityChainProj_incl_ne (χ : Region → ℤ)
    (x₀ : H.Generator) {p q : ZMod 2} (hpq : p ≠ q) (c : spincParityChainPiece H χ x₀ p) :
    spincParityChainProj H χ x₀ q (spincParityChainIncl H χ x₀ p c) = 0 := by
  classical
  apply Subtype.ext; ext x
  rw [coe_spincParityChainProj_apply, coe_spincParityChainIncl_apply, ZeroMemClass.coe_zero,
    Finsupp.zero_apply]
  split_ifs with hx
  · by_contra hne
    exact hpq ((mem_spincParityChainPiece_iff.mp c.2 x
      (Finsupp.mem_support_iff.mpr hne)).2.symm.trans hx.2)
  · rfl

/-- Direct-sum splitting `CF̂(H, [x₀]) ≃ CF̂₀ × CF̂₁` across `ZMod 2` Maslov parity. -/
noncomputable def spincChainPieceEquivParityProd (χ : Region → ℤ)
    (x₀ : H.Generator) :
    H.spincChainPiece (H.spincMk x₀) ≃ₗ[ZMod 2]
      spincParityChainPiece H χ x₀ 0 × spincParityChainPiece H χ x₀ 1 :=
  LinearEquiv.ofLinearMap
    ((spincParityChainProj H χ x₀ 0).prod (spincParityChainProj H χ x₀ 1))
    ((spincParityChainIncl H χ x₀ 0).coprod (spincParityChainIncl H χ x₀ 1))
    (LinearMap.ext fun cv ↦ by
      rcases cv with ⟨c₀, c₁⟩
      refine Prod.ext ?_ ?_
      · change spincParityChainProj H χ x₀ 0
            (spincParityChainIncl H χ x₀ 0 c₀ + spincParityChainIncl H χ x₀ 1 c₁) = c₀
        rw [map_add, spincParityChainProj_incl_same,
          spincParityChainProj_incl_ne _ _ _ one_ne_zero, add_zero]
      · change spincParityChainProj H χ x₀ 1
            (spincParityChainIncl H χ x₀ 0 c₀ + spincParityChainIncl H χ x₀ 1 c₁) = c₁
        rw [map_add, spincParityChainProj_incl_ne _ _ _ zero_ne_one,
          spincParityChainProj_incl_same, zero_add])
    (LinearMap.ext fun c ↦ by
      classical
      apply Subtype.ext; ext x
      change (spincParityChainProj H χ x₀ 0 c).1 x +
        (spincParityChainProj H χ x₀ 1 c).1 x = c.1 x
      rw [coe_spincParityChainProj_apply, coe_spincParityChainProj_apply]
      by_cases hcx : c.1 x = 0
      · simp [hcx]
      · have hsame := (spincMk_eq_iff.mp
          (mem_spincChainPiece_iff.mp c.2 x (Finsupp.mem_support_iff.mpr hcx))).symm
        rcases (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) (maslovParity H χ x x₀) with hp | hp
        · rw [ite_eq_left ⟨hsame, hp⟩, ite_eq_right (fun h ↦ zero_ne_one (hp.symm.trans h.2)),
            add_zero]
        · rw [ite_eq_right (fun h ↦ one_ne_zero (hp.symm.trans h.2)), ite_eq_left ⟨hsame, hp⟩,
            zero_add])

section ParityHomologyAndEuler

variable [Subsingleton Basepoint] {χ : Region → ℤ} (z : Basepoint)
  (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
  {x₀ : H.Generator} (hP : H.periodicMaslovIndices χ x₀ ≤ AddSubgroup.zmultiples (2 : ℚ))

include z hχ hP

/-- `H.hatDifferential χ` maps the parity-`p` chain piece into the parity-`(p + 1)` chain piece. -/
theorem hatDifferential_mem_spincParityChainPiece_add_one (p : ZMod 2)
    {c : H.Generator →₀ ZMod 2} (hc : c ∈ spincParityChainPiece H χ x₀ p) :
    H.hatDifferential χ c ∈ spincParityChainPiece H χ x₀ (p + 1) := by
  rw [mem_spincParityChainPiece_iff] at hc ⊢
  intro y hy
  rw [Finsupp.mem_support_iff, hatDifferential_apply] at hy
  obtain ⟨x, hxc, hterm⟩ : ∃ x ∈ c.support, c x * H.hatCoefficient χ x y ≠ 0 := by
    by_contra h; push Not at h; exact hy (Finset.sum_eq_zero h)
  have hcoeff := right_ne_zero_of_mul hterm
  obtain ⟨hx_spinc, hx_par⟩ := hc x hxc
  have hflip := maslovParity_eq_add_one_of_hatCoefficient_ne_zero H z hχ hx_spinc.symm hcoeff hP
  refine ⟨hx_spinc.trans (hatCoefficient_ne_zero_imp_sameSpinc hcoeff), ?_⟩
  rw [hx_par] at hflip
  calc maslovParity H χ y x₀
      = maslovParity H χ y x₀ + (1 + 1) := by simp [(by decide : (1 + 1 : ZMod 2) = 0)]
    _ = (maslovParity H χ y x₀ + 1) + 1 := by ring
    _ = p + 1 := by rw [← hflip]

/-- Even-to-odd restricted hat differential `d₀ : CF̂₀(H, [x₀]) → CF̂₁(H, [x₀])`. -/
noncomputable def spincHatDifferentialEven :
    spincParityChainPiece H χ x₀ 0 →ₗ[ZMod 2] spincParityChainPiece H χ x₀ 1 :=
  ((H.hatDifferential χ).comp (spincParityChainPiece H χ x₀ 0).subtype).codRestrict
    (spincParityChainPiece H χ x₀ 1) fun c ↦ by
      simpa using hatDifferential_mem_spincParityChainPiece_add_one H z hχ hP 0 c.2

/-- Odd-to-even restricted hat differential `d₁ : CF̂₁(H, [x₀]) → CF̂₀(H, [x₀])`. -/
noncomputable def spincHatDifferentialOdd :
    spincParityChainPiece H χ x₀ 1 →ₗ[ZMod 2] spincParityChainPiece H χ x₀ 0 :=
  ((H.hatDifferential χ).comp (spincParityChainPiece H χ x₀ 1).subtype).codRestrict
    (spincParityChainPiece H χ x₀ 0) fun c ↦ by
      simpa [(by decide : (1 + 1 : ZMod 2) = 0)] using
        hatDifferential_mem_spincParityChainPiece_add_one H z hχ hP 1 c.2

/-- Coercion of `spincHatDifferentialEven H z hχ hP c` into the full chain module is
`H.hatDifferential χ c.1`. -/
@[simp]
theorem coe_spincHatDifferentialEven_apply (c : spincParityChainPiece H χ x₀ 0) :
    (spincHatDifferentialEven H z hχ hP c : H.Generator →₀ ZMod 2) = H.hatDifferential χ c.1 := rfl

/-- Coercion of `spincHatDifferentialOdd H z hχ hP c` into the full chain module is
`H.hatDifferential χ c.1`. -/
@[simp]
theorem coe_spincHatDifferentialOdd_apply (c : spincParityChainPiece H χ x₀ 1) :
    (spincHatDifferentialOdd H z hχ hP c : H.Generator →₀ ZMod 2) = H.hatDifferential χ c.1 := rfl

/-- Even hat cycles `ker d₀ ⊆ CF̂₀(H, [x₀])`. -/
noncomputable def spincHatCyclesEven : Submodule (ZMod 2) (spincParityChainPiece H χ x₀ 0) :=
  LinearMap.ker (spincHatDifferentialEven H z hχ hP)

/-- Odd hat cycles `ker d₁ ⊆ CF̂₁(H, [x₀])`. -/
noncomputable def spincHatCyclesOdd : Submodule (ZMod 2) (spincParityChainPiece H χ x₀ 1) :=
  LinearMap.ker (spincHatDifferentialOdd H z hχ hP)

/-- Even hat boundaries `range d₁ ⊆ CF̂₀(H, [x₀])`. -/
noncomputable def spincHatBoundariesEven : Submodule (ZMod 2) (spincParityChainPiece H χ x₀ 0) :=
  LinearMap.range (spincHatDifferentialOdd H z hχ hP)

/-- Odd hat boundaries `range d₀ ⊆ CF̂₁(H, [x₀])`. -/
noncomputable def spincHatBoundariesOdd : Submodule (ZMod 2) (spincParityChainPiece H χ x₀ 1) :=
  LinearMap.range (spincHatDifferentialEven H z hχ hP)

/-- Pullback of even hat boundaries inside even hat cycles. -/
noncomputable def spincHatBoundariesInCyclesEven :
    Submodule (ZMod 2) (spincHatCyclesEven H z hχ hP) :=
  (spincHatBoundariesEven H z hχ hP).comap (spincHatCyclesEven H z hχ hP).subtype

/-- Pullback of odd hat boundaries inside odd hat cycles. -/
noncomputable def spincHatBoundariesInCyclesOdd :
    Submodule (ZMod 2) (spincHatCyclesOdd H z hχ hP) :=
  (spincHatBoundariesOdd H z hχ hP).comap (spincHatCyclesOdd H z hχ hP).subtype

/-- Even combinatorial hat Heegaard Floer homology `HF̂₀(H, [x₀]; x₀)`. -/
def spincHatHomologyEven : Type _ :=
  spincHatCyclesEven H z hχ hP ⧸ spincHatBoundariesInCyclesEven H z hχ hP

/-- Odd combinatorial hat Heegaard Floer homology `HF̂₁(H, [x₀]; x₀)`. -/
def spincHatHomologyOdd : Type _ :=
  spincHatCyclesOdd H z hχ hP ⧸ spincHatBoundariesInCyclesOdd H z hχ hP

/-- Additive commutative group structure on `spincHatHomologyEven H z hχ hP`. -/
noncomputable instance instAddCommGroupSpincHatHomologyEven :
    AddCommGroup (spincHatHomologyEven H z hχ hP) :=
  Submodule.Quotient.addCommGroup (spincHatBoundariesInCyclesEven H z hχ hP)

/-- `ZMod 2`-module structure on `spincHatHomologyEven H z hχ hP`. -/
noncomputable instance instModuleSpincHatHomologyEven :
    Module (ZMod 2) (spincHatHomologyEven H z hχ hP) :=
  Submodule.Quotient.module' (spincHatBoundariesInCyclesEven H z hχ hP)

/-- Quotient projection onto `spincHatHomologyEven`. -/
noncomputable def spincHatHomologyEvenMk :
    spincHatCyclesEven H z hχ hP →ₗ[ZMod 2] spincHatHomologyEven H z hχ hP :=
  (spincHatBoundariesInCyclesEven H z hχ hP).mkQ

/-- An even hat cycle represents zero in `spincHatHomologyEven` iff it lies in
`spincHatBoundariesEven`. -/
@[simp]
theorem spincHatHomologyEvenMk_eq_zero_iff {u : spincHatCyclesEven H z hχ hP} :
    spincHatHomologyEvenMk H z hχ hP u = 0 ↔
      (u : spincParityChainPiece H χ x₀ 0) ∈ spincHatBoundariesEven H z hχ hP :=
  Submodule.Quotient.mk_eq_zero _

/-- Finite-dimensionality of `spincHatHomologyEven H z hχ hP` over `ZMod 2`. -/
noncomputable instance instModuleFiniteSpincHatHomologyEven :
    Module.Finite (ZMod 2) (spincHatHomologyEven H z hχ hP) :=
  Module.Finite.of_surjective (spincHatHomologyEvenMk H z hχ hP)
    (Submodule.Quotient.mk_surjective _)

/-- Additive commutative group structure on `spincHatHomologyOdd H z hχ hP`. -/
noncomputable instance instAddCommGroupSpincHatHomologyOdd :
    AddCommGroup (spincHatHomologyOdd H z hχ hP) :=
  Submodule.Quotient.addCommGroup (spincHatBoundariesInCyclesOdd H z hχ hP)

/-- `ZMod 2`-module structure on `spincHatHomologyOdd H z hχ hP`. -/
noncomputable instance instModuleSpincHatHomologyOdd :
    Module (ZMod 2) (spincHatHomologyOdd H z hχ hP) :=
  Submodule.Quotient.module' (spincHatBoundariesInCyclesOdd H z hχ hP)

/-- Quotient projection onto `spincHatHomologyOdd`. -/
noncomputable def spincHatHomologyOddMk :
    spincHatCyclesOdd H z hχ hP →ₗ[ZMod 2] spincHatHomologyOdd H z hχ hP :=
  (spincHatBoundariesInCyclesOdd H z hχ hP).mkQ

/-- An odd hat cycle represents zero in `spincHatHomologyOdd` iff it lies in
`spincHatBoundariesOdd`. -/
@[simp]
theorem spincHatHomologyOddMk_eq_zero_iff {u : spincHatCyclesOdd H z hχ hP} :
    spincHatHomologyOddMk H z hχ hP u = 0 ↔
      (u : spincParityChainPiece H χ x₀ 1) ∈ spincHatBoundariesOdd H z hχ hP :=
  Submodule.Quotient.mk_eq_zero _

/-- Finite-dimensionality of `spincHatHomologyOdd H z hχ hP` over `ZMod 2`. -/
noncomputable instance instModuleFiniteSpincHatHomologyOdd :
    Module.Finite (ZMod 2) (spincHatHomologyOdd H z hχ hP) :=
  Module.Finite.of_surjective (spincHatHomologyOddMk H z hχ hP) (Submodule.Quotient.mk_surjective _)

/-- `spincParityChainProj 0` intertwines `spincHatDifferential` with `spincHatDifferentialOdd`. -/
theorem spincParityChainProj_zero_spincHatDifferential
    (c : H.spincChainPiece (H.spincMk x₀)) :
    spincParityChainProj H χ x₀ 0 (H.spincHatDifferential χ (H.spincMk x₀) c) =
      spincHatDifferentialOdd H z hχ hP (spincParityChainProj H χ x₀ 1 c) := by
  classical
  have hdecomp : c = spincParityChainIncl H χ x₀ 0 (spincParityChainProj H χ x₀ 0 c) +
      spincParityChainIncl H χ x₀ 1 (spincParityChainProj H χ x₀ 1 c) :=
    ((spincChainPieceEquivParityProd H χ x₀).symm_apply_apply c).symm
  let d₀ := spincHatDifferentialEven H z hχ hP (spincParityChainProj H χ x₀ 0 c)
  let d₁ := spincHatDifferentialOdd H z hχ hP (spincParityChainProj H χ x₀ 1 c)
  have hd : H.spincHatDifferential χ (H.spincMk x₀) c =
      spincParityChainIncl H χ x₀ 1 d₀ + spincParityChainIncl H χ x₀ 0 d₁ := by
    apply Subtype.ext
    change H.hatDifferential χ c.1 =
      (H.hatDifferential χ (spincParityChainProj H χ x₀ 0 c).1 : H.Generator →₀ ZMod 2) +
        H.hatDifferential χ (spincParityChainProj H χ x₀ 1 c).1
    have hcval : c.1 = (spincParityChainProj H χ x₀ 0 c).1 +
        (spincParityChainProj H χ x₀ 1 c).1 := congrArg Subtype.val hdecomp
    rw [hcval, map_add]
  rw [hd, map_add, spincParityChainProj_incl_ne _ _ _ one_ne_zero,
    spincParityChainProj_incl_same, zero_add]

/-- `spincParityChainProj 1` intertwines `spincHatDifferential` with `spincHatDifferentialEven`. -/
theorem spincParityChainProj_one_spincHatDifferential
    (c : H.spincChainPiece (H.spincMk x₀)) :
    spincParityChainProj H χ x₀ 1 (H.spincHatDifferential χ (H.spincMk x₀) c) =
      spincHatDifferentialEven H z hχ hP (spincParityChainProj H χ x₀ 0 c) := by
  classical
  have hdecomp : c = spincParityChainIncl H χ x₀ 0 (spincParityChainProj H χ x₀ 0 c) +
      spincParityChainIncl H χ x₀ 1 (spincParityChainProj H χ x₀ 1 c) :=
    ((spincChainPieceEquivParityProd H χ x₀).symm_apply_apply c).symm
  let d₀ := spincHatDifferentialEven H z hχ hP (spincParityChainProj H χ x₀ 0 c)
  let d₁ := spincHatDifferentialOdd H z hχ hP (spincParityChainProj H χ x₀ 1 c)
  have hd : H.spincHatDifferential χ (H.spincMk x₀) c =
      spincParityChainIncl H χ x₀ 1 d₀ + spincParityChainIncl H χ x₀ 0 d₁ := by
    apply Subtype.ext
    change H.hatDifferential χ c.1 =
      (H.hatDifferential χ (spincParityChainProj H χ x₀ 0 c).1 : H.Generator →₀ ZMod 2) +
        H.hatDifferential χ (spincParityChainProj H χ x₀ 1 c).1
    have hcval : c.1 = (spincParityChainProj H χ x₀ 0 c).1 +
        (spincParityChainProj H χ x₀ 1 c).1 := congrArg Subtype.val hdecomp
    rw [hcval, map_add]
  rw [hd, map_add, spincParityChainProj_incl_same,
    spincParityChainProj_incl_ne _ _ _ zero_ne_one, add_zero]

/-- Even-odd direct-sum decomposition `HF̂(H, χ, [x₀]) ≃ HF̂₀ × HF̂₁`. -/
noncomputable def spincHatHomologyEquivEvenProdOdd :
    H.spincHatHomology χ (H.spincMk x₀) ≃ₗ[ZMod 2]
      spincHatHomologyEven H z hχ hP × spincHatHomologyOdd H z hχ hP :=
  let toEven : H.spincHatHomology χ (H.spincMk x₀) →ₗ[ZMod 2] spincHatHomologyEven H z hχ hP :=
    (H.spincHatBoundariesInCycles χ (H.spincMk x₀)).liftQ
      ((spincHatHomologyEvenMk H z hχ hP).comp
        (((spincParityChainProj H χ x₀ 0).comp
          (H.spincHatCycles χ (H.spincMk x₀)).subtype).codRestrict
          (spincHatCyclesEven H z hχ hP) fun u ↦ by
            change spincHatDifferentialEven H z hχ hP (spincParityChainProj H χ x₀ 0 u.1) = 0
            rw [← spincParityChainProj_one_spincHatDifferential H z hχ hP u.1,
              (show H.spincHatDifferential χ (H.spincMk x₀) u.1 = 0 from u.2), map_zero]))
      (by
        rintro u ⟨b, hb⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, spincHatHomologyEvenMk_eq_zero_iff]
        exact ⟨spincParityChainProj H χ x₀ 1 b,
          (spincParityChainProj_zero_spincHatDifferential H z hχ hP b).symm.trans
            (congrArg (spincParityChainProj H χ x₀ 0) hb)⟩)
  let toOdd : H.spincHatHomology χ (H.spincMk x₀) →ₗ[ZMod 2] spincHatHomologyOdd H z hχ hP :=
    (H.spincHatBoundariesInCycles χ (H.spincMk x₀)).liftQ
      ((spincHatHomologyOddMk H z hχ hP).comp
        (((spincParityChainProj H χ x₀ 1).comp
          (H.spincHatCycles χ (H.spincMk x₀)).subtype).codRestrict
          (spincHatCyclesOdd H z hχ hP) fun u ↦ by
            change spincHatDifferentialOdd H z hχ hP (spincParityChainProj H χ x₀ 1 u.1) = 0
            rw [← spincParityChainProj_zero_spincHatDifferential H z hχ hP u.1,
              (show H.spincHatDifferential χ (H.spincMk x₀) u.1 = 0 from u.2), map_zero]))
      (by
        rintro u ⟨b, hb⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, spincHatHomologyOddMk_eq_zero_iff]
        exact ⟨spincParityChainProj H χ x₀ 0 b,
          (spincParityChainProj_one_spincHatDifferential H z hχ hP b).symm.trans
            (congrArg (spincParityChainProj H χ x₀ 1) hb)⟩)
  let fromEven : spincHatHomologyEven H z hχ hP →ₗ[ZMod 2] H.spincHatHomology χ (H.spincMk x₀) :=
    (spincHatBoundariesInCyclesEven H z hχ hP).liftQ
      ((H.spincHatHomologyMk χ (H.spincMk x₀)).comp
        (((spincParityChainIncl H χ x₀ 0).comp
          (spincHatCyclesEven H z hχ hP).subtype).codRestrict
          (H.spincHatCycles χ (H.spincMk x₀)) fun u ↦ by
            apply Subtype.ext; change H.hatDifferential χ u.1.1 = 0
            exact congrArg Subtype.val
              (show spincHatDifferentialEven H z hχ hP u.1 = 0 from u.2)))
      (by
        rintro u ⟨b, hb⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, spincHatHomologyMk_eq_zero_iff]
        refine ⟨spincParityChainIncl H χ x₀ 1 b, Subtype.ext ?_⟩
        change H.hatDifferential χ b.1 = u.1.1
        exact congrArg Subtype.val hb)
  let fromOdd : spincHatHomologyOdd H z hχ hP →ₗ[ZMod 2] H.spincHatHomology χ (H.spincMk x₀) :=
    (spincHatBoundariesInCyclesOdd H z hχ hP).liftQ
      ((H.spincHatHomologyMk χ (H.spincMk x₀)).comp
        (((spincParityChainIncl H χ x₀ 1).comp
          (spincHatCyclesOdd H z hχ hP).subtype).codRestrict
          (H.spincHatCycles χ (H.spincMk x₀)) fun u ↦ by
            apply Subtype.ext; change H.hatDifferential χ u.1.1 = 0
            exact congrArg Subtype.val
              (show spincHatDifferentialOdd H z hχ hP u.1 = 0 from u.2)))
      (by
        rintro u ⟨b, hb⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, spincHatHomologyMk_eq_zero_iff]
        refine ⟨spincParityChainIncl H χ x₀ 0 b, Subtype.ext ?_⟩
        change H.hatDifferential χ b.1 = u.1.1
        exact congrArg Subtype.val hb)
  LinearEquiv.ofLinearMap (toEven.prod toOdd) (fromEven.coprod fromOdd)
    (LinearMap.ext fun qq ↦ by
      rcases qq with ⟨q₀, q₁⟩
      obtain ⟨u₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      have heq := (spincChainPieceEquivParityProd H χ x₀).apply_symm_apply (u₀.1, u₁.1)
      refine Prod.ext ?_ ?_
      · change spincHatHomologyEvenMk H z hχ hP _ = spincHatHomologyEvenMk H z hχ hP u₀
        congr 1; exact Subtype.ext (congrArg Prod.fst heq)
      · change spincHatHomologyOddMk H z hχ hP _ = spincHatHomologyOddMk H z hχ hP u₁
        congr 1; exact Subtype.ext (congrArg Prod.snd heq))
    (LinearMap.ext fun q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have heq := (spincChainPieceEquivParityProd H χ x₀).symm_apply_apply u.1
      let u0 : H.spincHatCycles χ (H.spincMk x₀) :=
        ⟨spincParityChainIncl H χ x₀ 0 (spincParityChainProj H χ x₀ 0 u.1), by
          apply Subtype.ext; rw [coe_spincHatDifferential_apply, coe_spincParityChainIncl_apply]
          have h := spincParityChainProj_one_spincHatDifferential H z hχ hP u.1
          rw [(show H.spincHatDifferential χ (H.spincMk x₀) u.1 = 0 from u.2), map_zero] at h
          exact congrArg Subtype.val h.symm⟩
      let u1 : H.spincHatCycles χ (H.spincMk x₀) :=
        ⟨spincParityChainIncl H χ x₀ 1 (spincParityChainProj H χ x₀ 1 u.1), by
          apply Subtype.ext; rw [coe_spincHatDifferential_apply, coe_spincParityChainIncl_apply]
          have h := spincParityChainProj_zero_spincHatDifferential H z hχ hP u.1
          rw [(show H.spincHatDifferential χ (H.spincMk x₀) u.1 = 0 from u.2), map_zero] at h
          exact congrArg Subtype.val h.symm⟩
      change H.spincHatHomologyMk χ (H.spincMk x₀) u0 +
          H.spincHatHomologyMk χ (H.spincMk x₀) u1 =
        H.spincHatHomologyMk χ (H.spincMk x₀) u
      rw [← map_add (H.spincHatHomologyMk χ (H.spincMk x₀)) u0 u1]
      congr 1; exact Subtype.ext heq)

/-- **Combinatorial Hopf trace / Euler characteristic formula on a `Spin^c` summand**: when the
restricted differential `(spincHatDifferential χ [x₀])² = 0`, `dim HF̂₀ - dim HF̂₁` equals the
signed generator count `#even - #odd` in `[x₀]`. -/
theorem eulerChar_spincHatHomology
    (hd : H.spincHatDifferential χ (H.spincMk x₀) ∘ₗ
      H.spincHatDifferential χ (H.spincMk x₀) = 0) :
    (Module.finrank (ZMod 2) (spincHatHomologyEven H z hχ hP) : ℤ) -
        Module.finrank (ZMod 2) (spincHatHomologyOdd H z hχ hP) =
      by classical exact
        ((Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = 0).card : ℤ) -
          (Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = 1).card := by
  classical
  have hle_even : spincHatBoundariesEven H z hχ hP ≤ spincHatCyclesEven H z hχ hP := by
    rintro _ ⟨c₁, rfl⟩; apply Subtype.ext
    rw [coe_spincHatDifferentialEven_apply, coe_spincHatDifferentialOdd_apply,
      ZeroMemClass.coe_zero]
    simpa only [LinearMap.coe_comp, Function.comp_apply, coe_spincHatDifferential_apply,
      coe_spincParityChainIncl_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero] using
      congrArg Subtype.val (LinearMap.congr_fun hd (spincParityChainIncl H χ x₀ 1 c₁))
  have hle_odd : spincHatBoundariesOdd H z hχ hP ≤ spincHatCyclesOdd H z hχ hP := by
    rintro _ ⟨c₀, rfl⟩; apply Subtype.ext
    rw [coe_spincHatDifferentialOdd_apply, coe_spincHatDifferentialEven_apply,
      ZeroMemClass.coe_zero]
    simpa only [LinearMap.coe_comp, Function.comp_apply, coe_spincHatDifferential_apply,
      coe_spincParityChainIncl_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero] using
      congrArg Subtype.val (LinearMap.congr_fun hd (spincParityChainIncl H χ x₀ 0 c₀))
  have hrk0 := LinearMap.finrank_range_add_finrank_ker (spincHatDifferentialEven H z hχ hP)
  have hrk1 := LinearMap.finrank_range_add_finrank_ker (spincHatDifferentialOdd H z hχ hP)
  have hq0 : Module.finrank (ZMod 2) (spincHatHomologyEven H z hχ hP) +
      Module.finrank (ZMod 2) (spincHatBoundariesInCyclesEven H z hχ hP) =
      Module.finrank (ZMod 2) (spincHatCyclesEven H z hχ hP) :=
    Submodule.finrank_quotient_add_finrank (spincHatBoundariesInCyclesEven H z hχ hP)
  have hq1 : Module.finrank (ZMod 2) (spincHatHomologyOdd H z hχ hP) +
      Module.finrank (ZMod 2) (spincHatBoundariesInCyclesOdd H z hχ hP) =
      Module.finrank (ZMod 2) (spincHatCyclesOdd H z hχ hP) :=
    Submodule.finrank_quotient_add_finrank (spincHatBoundariesInCyclesOdd H z hχ hP)
  have hb0 := (Submodule.comapSubtypeEquivOfLe hle_even).finrank_eq
  have hb1 := (Submodule.comapSubtypeEquivOfLe hle_odd).finrank_eq
  rw [finrank_spincParityChainPiece H χ x₀ 0] at hrk0
  rw [finrank_spincParityChainPiece H χ x₀ 1] at hrk1
  change (Module.finrank (ZMod 2) (spincHatHomologyEven H z hχ hP) : ℤ) - _ = _
  change Module.finrank (ZMod 2) (spincHatBoundariesOdd H z hχ hP) +
    Module.finrank (ZMod 2) (spincHatCyclesEven H z hχ hP) = _ at hrk0
  change Module.finrank (ZMod 2) (spincHatBoundariesEven H z hχ hP) +
    Module.finrank (ZMod 2) (spincHatCyclesOdd H z hχ hP) = _ at hrk1
  change Module.finrank (ZMod 2) (spincHatBoundariesInCyclesEven H z hχ hP) =
    Module.finrank (ZMod 2) (spincHatBoundariesEven H z hχ hP) at hb0
  change Module.finrank (ZMod 2) (spincHatBoundariesInCyclesOdd H z hχ hP) =
    Module.finrank (ZMod 2) (spincHatBoundariesOdd H z hχ hP) at hb1
  omega

/-- **Euler-characteristic rank lower bound**: when `(spincHatDifferential χ [x₀])² = 0`, the
`ZMod 2`-dimension of `H.spincHatHomology χ [x₀]` is at least `|#even - #odd|.natAbs`. -/
theorem natAbs_eulerChar_le_finrank_spincHatHomology
    (hd : H.spincHatDifferential χ (H.spincMk x₀) ∘ₗ
      H.spincHatDifferential χ (H.spincMk x₀) = 0) :
    (by classical exact
      (((Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = 0).card : ℤ) -
        (Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = 1).card).natAbs) ≤
      Module.finrank (ZMod 2) (H.spincHatHomology χ (H.spincMk x₀)) := by
  classical
  have hdim : Module.finrank (ZMod 2) (H.spincHatHomology χ (H.spincMk x₀)) =
      Module.finrank (ZMod 2) (spincHatHomologyEven H z hχ hP) +
        Module.finrank (ZMod 2) (spincHatHomologyOdd H z hχ hP) := by
    rw [(spincHatHomologyEquivEvenProdOdd H z hχ hP).finrank_eq, Module.finrank_prod]
  have heuler := eulerChar_spincHatHomology H z hχ hP hd
  omega

/-- **Anchor independence of the unsigned combinatorial `Spin^c` Euler characteristic**: replacing
the anchor `x₀` by any `x₀'` in the same `Spin^c` class either preserves or swaps the even and odd
generator subsets, leaving `|#even - #odd|.natAbs` unchanged. -/
theorem natAbs_spincEulerChar_congr_anchor {x₀' : H.Generator} (hs : H.SameSpinc x₀ x₀') :
    ((by classical exact
      (((Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = 0).card : ℤ) -
        (Finset.univ.filter fun x ↦
          H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = 1).card).natAbs) : ℕ) =
    (by classical exact
      (((Finset.univ.filter fun x ↦ H.SameSpinc x₀' x ∧ maslovParity H χ x x₀' = 0).card : ℤ) -
        (Finset.univ.filter fun x ↦ H.SameSpinc x₀' x ∧
          maslovParity H χ x x₀' = 1).card).natAbs) := by
  classical
  have hshift : ∀ {x : H.Generator}, H.SameSpinc x₀ x →
      maslovParity H χ x x₀' = maslovParity H χ x x₀ + maslovParity H χ x₀ x₀' := fun hx ↦ by
    obtain ⟨D, hD⟩ := sameSpinc_iff_exists_isDomainBetween.mp hx.symm
    exact maslovParity_add H z hχ hx.symm hs (hD.periodicMaslovIndices_eq ▸ hP)
  have hiff : ∀ x, H.SameSpinc x₀' x ↔ H.SameSpinc x₀ x :=
    fun _ ↦ ⟨hs.trans, hs.symm.trans⟩
  have hset : ∀ p : ZMod 2,
      (Finset.univ.filter fun x ↦ H.SameSpinc x₀' x ∧ maslovParity H χ x x₀' = p) =
      (Finset.univ.filter fun x ↦
        H.SameSpinc x₀ x ∧ maslovParity H χ x x₀ = p + maslovParity H χ x₀ x₀') := fun p ↦ by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    refine and_congr_right fun hx ↦ ?_
    rw [hshift hx, CharTwo.add_eq_iff_eq_add]
  rw [hset 0, hset 1]
  rcases (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) (maslovParity H χ x₀ x₀') with hp | hp
  · simp [hp]
  · rw [hp, (by decide : (0 + 1 : ZMod 2) = 1), (by decide : (1 + 1 : ZMod 2) = 0)]; omega

end ParityHomologyAndEuler

end MaslovParity

end HeegaardRegionSystem

namespace TauCeti.HeegaardRegionSystem

section MaslovParityCompat

variable {n : ℕ} {Point Region Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.maslovParity]
noncomputable abbrev maslovParity (χ : Region → ℤ) (x y : H.Generator) : ZMod 2 :=
  _root_.HeegaardRegionSystem.maslovParity H χ x y

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.maslovParity_def]
theorem maslovParity_def (χ : Region → ℤ) (x y : H.Generator) :
    H.maslovParity χ x y = ((H.relativeGrading χ x y).num : ZMod 2) :=
  _root_.HeegaardRegionSystem.maslovParity_def H χ x y

variable {H} in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.maslovParity_of_not_sameSpinc]
theorem maslovParity_of_not_sameSpinc {χ : Region → ℤ} {x y : H.Generator}
    (h : ¬H.SameSpinc x y) : H.maslovParity χ x y = 0 :=
  _root_.HeegaardRegionSystem.maslovParity_of_not_sameSpinc (H := H) h

variable {H} in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.IsDomainBetween.maslovParity_eq_intCast]
theorem IsDomainBetween.maslovParity_eq_intCast [Subsingleton Basepoint]
    {χ : Region → ℤ} (z : Basepoint) (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
    {x y : H.Generator} (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ))
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D)
    {m : ℤ} (hm : H.maslovIndex χ x y D - 2 * D (H.basepoint z) = m) :
    H.maslovParity χ x y = (m : ZMod 2) :=
  _root_.HeegaardRegionSystem.IsDomainBetween.maslovParity_eq_intCast (H := H) z hχ hP hD hm

section SinglyPointedParityCompat

variable [Subsingleton Basepoint] {χ : Region → ℤ} (z : Basepoint)
  (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))

include z hχ in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.maslovParity_self]
theorem maslovParity_self {x : H.Generator}
    (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    H.maslovParity χ x x = 0 :=
  _root_.HeegaardRegionSystem.maslovParity_self H z hχ hP

include z hχ in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.maslovParity_add]
theorem maslovParity_add {x y w : H.Generator}
    (hxy : H.SameSpinc x y) (hyw : H.SameSpinc y w)
    (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    H.maslovParity χ x w = H.maslovParity χ x y + H.maslovParity χ y w :=
  _root_.HeegaardRegionSystem.maslovParity_add H z hχ hxy hyw hP

include z hχ in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.maslovParity_comm]
theorem maslovParity_comm {x y : H.Generator}
    (hP : H.periodicMaslovIndices χ x ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    H.maslovParity χ y x = H.maslovParity χ x y :=
  _root_.HeegaardRegionSystem.maslovParity_comm H z hχ hP

include z hχ in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.maslovParity_eq_add_one_of_hatCoefficient_ne_zero]
theorem maslovParity_eq_add_one_of_hatCoefficient_ne_zero
    {x₀ x y : H.Generator} (hx : H.SameSpinc x x₀) (hcoeff : H.hatCoefficient χ x y ≠ 0)
    (hP : H.periodicMaslovIndices χ x₀ ≤ AddSubgroup.zmultiples (2 : ℚ)) :
    H.maslovParity χ x x₀ = H.maslovParity χ y x₀ + 1 :=
  _root_.HeegaardRegionSystem.maslovParity_eq_add_one_of_hatCoefficient_ne_zero H z hχ hx hcoeff hP

end SinglyPointedParityCompat

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincParityChainPiece]
noncomputable abbrev spincParityChainPiece (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) : Submodule (ZMod 2) (H.Generator →₀ ZMod 2) :=
  _root_.HeegaardRegionSystem.spincParityChainPiece H χ x₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincParityChainPiece_def]
theorem spincParityChainPiece_def (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    H.spincParityChainPiece χ x₀ p =
      Finsupp.supported (ZMod 2) (ZMod 2) {x | H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = p} :=
  _root_.HeegaardRegionSystem.spincParityChainPiece_def H χ x₀ p

variable {H} in
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.mem_spincParityChainPiece_iff]
theorem mem_spincParityChainPiece_iff {χ : Region → ℤ} {x₀ : H.Generator}
    {p : ZMod 2} {c : H.Generator →₀ ZMod 2} :
    c ∈ H.spincParityChainPiece χ x₀ p ↔
      ∀ x ∈ c.support, H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = p :=
  _root_.HeegaardRegionSystem.mem_spincParityChainPiece_iff (H := H)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.finrank_spincParityChainPiece]
theorem finrank_spincParityChainPiece (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    Module.finrank (ZMod 2) (H.spincParityChainPiece χ x₀ p) =
      by classical exact
        (Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = p).card :=
  _root_.HeegaardRegionSystem.finrank_spincParityChainPiece H χ x₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincParityChainProj]
noncomputable abbrev spincParityChainProj (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    H.spincChainPiece (H.spincMk x₀) →ₗ[ZMod 2] H.spincParityChainPiece χ x₀ p :=
  _root_.HeegaardRegionSystem.spincParityChainProj H χ x₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.coe_spincParityChainProj_apply]
theorem coe_spincParityChainProj_apply (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) (c : H.spincChainPiece (H.spincMk x₀)) (x : H.Generator) :
    (H.spincParityChainProj χ x₀ p c : H.Generator →₀ ZMod 2) x =
      by classical exact
        if H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = p then c.1 x else 0 :=
  _root_.HeegaardRegionSystem.coe_spincParityChainProj_apply H χ x₀ p c x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincParityChainIncl]
noncomputable abbrev spincParityChainIncl (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) :
    H.spincParityChainPiece χ x₀ p →ₗ[ZMod 2] H.spincChainPiece (H.spincMk x₀) :=
  _root_.HeegaardRegionSystem.spincParityChainIncl H χ x₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.coe_spincParityChainIncl_apply]
theorem coe_spincParityChainIncl_apply (χ : Region → ℤ) (x₀ : H.Generator)
    (p : ZMod 2) (c : H.spincParityChainPiece χ x₀ p) :
    (H.spincParityChainIncl χ x₀ p c : H.Generator →₀ ZMod 2) = c.1 :=
  _root_.HeegaardRegionSystem.coe_spincParityChainIncl_apply H χ x₀ p c

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincChainPieceEquivParityProd]
noncomputable abbrev spincChainPieceEquivParityProd (χ : Region → ℤ)
    (x₀ : H.Generator) :
    H.spincChainPiece (H.spincMk x₀) ≃ₗ[ZMod 2]
      H.spincParityChainPiece χ x₀ 0 × H.spincParityChainPiece χ x₀ 1 :=
  _root_.HeegaardRegionSystem.spincChainPieceEquivParityProd H χ x₀

section ParityHomologyAndEulerCompat

variable [Subsingleton Basepoint] {χ : Region → ℤ} (z : Basepoint)
  (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
  {x₀ : H.Generator} (hP : H.periodicMaslovIndices χ x₀ ≤ AddSubgroup.zmultiples (2 : ℚ))

include z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.hatDifferential_mem_spincParityChainPiece_add_one]
theorem hatDifferential_mem_spincParityChainPiece_add_one (p : ZMod 2)
    {c : H.Generator →₀ ZMod 2} (hc : c ∈ H.spincParityChainPiece χ x₀ p) :
    H.hatDifferential χ c ∈ H.spincParityChainPiece χ x₀ (p + 1) :=
  _root_.HeegaardRegionSystem.hatDifferential_mem_spincParityChainPiece_add_one H z hχ hP p hc

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatDifferentialEven]
noncomputable abbrev spincHatDifferentialEven :
    H.spincParityChainPiece χ x₀ 0 →ₗ[ZMod 2] H.spincParityChainPiece χ x₀ 1 :=
  _root_.HeegaardRegionSystem.spincHatDifferentialEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatDifferentialOdd]
noncomputable abbrev spincHatDifferentialOdd :
    H.spincParityChainPiece χ x₀ 1 →ₗ[ZMod 2] H.spincParityChainPiece χ x₀ 0 :=
  _root_.HeegaardRegionSystem.spincHatDifferentialOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.coe_spincHatDifferentialEven_apply]
theorem coe_spincHatDifferentialEven_apply (c : H.spincParityChainPiece χ x₀ 0) :
    (H.spincHatDifferentialEven z hχ hP c : H.Generator →₀ ZMod 2) = H.hatDifferential χ c.1 :=
  _root_.HeegaardRegionSystem.coe_spincHatDifferentialEven_apply H z hχ hP c

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.coe_spincHatDifferentialOdd_apply]
theorem coe_spincHatDifferentialOdd_apply (c : H.spincParityChainPiece χ x₀ 1) :
    (H.spincHatDifferentialOdd z hχ hP c : H.Generator →₀ ZMod 2) = H.hatDifferential χ c.1 :=
  _root_.HeegaardRegionSystem.coe_spincHatDifferentialOdd_apply H z hχ hP c

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatCyclesEven]
noncomputable abbrev spincHatCyclesEven : Submodule (ZMod 2) (H.spincParityChainPiece χ x₀ 0) :=
  _root_.HeegaardRegionSystem.spincHatCyclesEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatCyclesOdd]
noncomputable abbrev spincHatCyclesOdd : Submodule (ZMod 2) (H.spincParityChainPiece χ x₀ 1) :=
  _root_.HeegaardRegionSystem.spincHatCyclesOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatBoundariesEven]
noncomputable abbrev spincHatBoundariesEven :
    Submodule (ZMod 2) (H.spincParityChainPiece χ x₀ 0) :=
  _root_.HeegaardRegionSystem.spincHatBoundariesEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatBoundariesOdd]
noncomputable abbrev spincHatBoundariesOdd :
    Submodule (ZMod 2) (H.spincParityChainPiece χ x₀ 1) :=
  _root_.HeegaardRegionSystem.spincHatBoundariesOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatBoundariesInCyclesEven]
noncomputable abbrev spincHatBoundariesInCyclesEven :
    Submodule (ZMod 2) (H.spincHatCyclesEven z hχ hP) :=
  _root_.HeegaardRegionSystem.spincHatBoundariesInCyclesEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatBoundariesInCyclesOdd]
noncomputable abbrev spincHatBoundariesInCyclesOdd :
    Submodule (ZMod 2) (H.spincHatCyclesOdd z hχ hP) :=
  _root_.HeegaardRegionSystem.spincHatBoundariesInCyclesOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatHomologyEven]
abbrev spincHatHomologyEven : Type _ :=
  _root_.HeegaardRegionSystem.spincHatHomologyEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatHomologyOdd]
abbrev spincHatHomologyOdd : Type _ :=
  _root_.HeegaardRegionSystem.spincHatHomologyOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.instAddCommGroupSpincHatHomologyEven]
noncomputable abbrev instAddCommGroupSpincHatHomologyEven :
    AddCommGroup (H.spincHatHomologyEven z hχ hP) :=
  _root_.HeegaardRegionSystem.instAddCommGroupSpincHatHomologyEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.instModuleSpincHatHomologyEven]
noncomputable abbrev instModuleSpincHatHomologyEven :
    Module (ZMod 2) (H.spincHatHomologyEven z hχ hP) :=
  _root_.HeegaardRegionSystem.instModuleSpincHatHomologyEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatHomologyEvenMk]
noncomputable abbrev spincHatHomologyEvenMk :
    H.spincHatCyclesEven z hχ hP →ₗ[ZMod 2] H.spincHatHomologyEven z hχ hP :=
  _root_.HeegaardRegionSystem.spincHatHomologyEvenMk H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatHomologyEvenMk_eq_zero_iff]
theorem spincHatHomologyEvenMk_eq_zero_iff {u : H.spincHatCyclesEven z hχ hP} :
    H.spincHatHomologyEvenMk z hχ hP u = 0 ↔
      (u : H.spincParityChainPiece χ x₀ 0) ∈ H.spincHatBoundariesEven z hχ hP :=
  _root_.HeegaardRegionSystem.spincHatHomologyEvenMk_eq_zero_iff H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.instModuleFiniteSpincHatHomologyEven]
noncomputable abbrev instModuleFiniteSpincHatHomologyEven :
    Module.Finite (ZMod 2) (H.spincHatHomologyEven z hχ hP) :=
  _root_.HeegaardRegionSystem.instModuleFiniteSpincHatHomologyEven H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.instAddCommGroupSpincHatHomologyOdd]
noncomputable abbrev instAddCommGroupSpincHatHomologyOdd :
    AddCommGroup (H.spincHatHomologyOdd z hχ hP) :=
  _root_.HeegaardRegionSystem.instAddCommGroupSpincHatHomologyOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.instModuleSpincHatHomologyOdd]
noncomputable abbrev instModuleSpincHatHomologyOdd :
    Module (ZMod 2) (H.spincHatHomologyOdd z hχ hP) :=
  _root_.HeegaardRegionSystem.instModuleSpincHatHomologyOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatHomologyOddMk]
noncomputable abbrev spincHatHomologyOddMk :
    H.spincHatCyclesOdd z hχ hP →ₗ[ZMod 2] H.spincHatHomologyOdd z hχ hP :=
  _root_.HeegaardRegionSystem.spincHatHomologyOddMk H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatHomologyOddMk_eq_zero_iff]
theorem spincHatHomologyOddMk_eq_zero_iff {u : H.spincHatCyclesOdd z hχ hP} :
    H.spincHatHomologyOddMk z hχ hP u = 0 ↔
      (u : H.spincParityChainPiece χ x₀ 1) ∈ H.spincHatBoundariesOdd z hχ hP :=
  _root_.HeegaardRegionSystem.spincHatHomologyOddMk_eq_zero_iff H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.instModuleFiniteSpincHatHomologyOdd]
noncomputable abbrev instModuleFiniteSpincHatHomologyOdd :
    Module.Finite (ZMod 2) (H.spincHatHomologyOdd z hχ hP) :=
  _root_.HeegaardRegionSystem.instModuleFiniteSpincHatHomologyOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincParityChainProj_zero_spincHatDifferential]
theorem spincParityChainProj_zero_spincHatDifferential
    (c : H.spincChainPiece (H.spincMk x₀)) :
    H.spincParityChainProj χ x₀ 0 (H.spincHatDifferential χ (H.spincMk x₀) c) =
      H.spincHatDifferentialOdd z hχ hP (H.spincParityChainProj χ x₀ 1 c) :=
  _root_.HeegaardRegionSystem.spincParityChainProj_zero_spincHatDifferential H z hχ hP c

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincParityChainProj_one_spincHatDifferential]
theorem spincParityChainProj_one_spincHatDifferential
    (c : H.spincChainPiece (H.spincMk x₀)) :
    H.spincParityChainProj χ x₀ 1 (H.spincHatDifferential χ (H.spincMk x₀) c) =
      H.spincHatDifferentialEven z hχ hP (H.spincParityChainProj χ x₀ 0 c) :=
  _root_.HeegaardRegionSystem.spincParityChainProj_one_spincHatDifferential H z hχ hP c

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.spincHatHomologyEquivEvenProdOdd]
noncomputable abbrev spincHatHomologyEquivEvenProdOdd :
    H.spincHatHomology χ (H.spincMk x₀) ≃ₗ[ZMod 2]
      H.spincHatHomologyEven z hχ hP × H.spincHatHomologyOdd z hχ hP :=
  _root_.HeegaardRegionSystem.spincHatHomologyEquivEvenProdOdd H z hχ hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.eulerChar_spincHatHomology]
theorem eulerChar_spincHatHomology
    (hd : H.spincHatDifferential χ (H.spincMk x₀) ∘ₗ
      H.spincHatDifferential χ (H.spincMk x₀) = 0) :
    (Module.finrank (ZMod 2) (H.spincHatHomologyEven z hχ hP) : ℤ) -
        Module.finrank (ZMod 2) (H.spincHatHomologyOdd z hχ hP) =
      by classical exact
        ((Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = 0).card : ℤ) -
          (Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = 1).card :=
  _root_.HeegaardRegionSystem.eulerChar_spincHatHomology H z hχ hP hd

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.natAbs_eulerChar_le_finrank_spincHatHomology]
theorem natAbs_eulerChar_le_finrank_spincHatHomology
    (hd : H.spincHatDifferential χ (H.spincMk x₀) ∘ₗ
      H.spincHatDifferential χ (H.spincMk x₀) = 0) :
    (by classical exact
      (((Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = 0).card : ℤ) -
        (Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = 1).card).natAbs) ≤
      Module.finrank (ZMod 2) (H.spincHatHomology χ (H.spincMk x₀)) :=
  _root_.HeegaardRegionSystem.natAbs_eulerChar_le_finrank_spincHatHomology H z hχ hP hd

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.natAbs_spincEulerChar_congr_anchor]
theorem natAbs_spincEulerChar_congr_anchor {x₀' : H.Generator} (hs : H.SameSpinc x₀ x₀') :
    ((by classical exact
      (((Finset.univ.filter fun x ↦ H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = 0).card : ℤ) -
        (Finset.univ.filter fun x ↦
          H.SameSpinc x₀ x ∧ H.maslovParity χ x x₀ = 1).card).natAbs) : ℕ) =
    (by classical exact
      (((Finset.univ.filter fun x ↦ H.SameSpinc x₀' x ∧ H.maslovParity χ x x₀' = 0).card : ℤ) -
        (Finset.univ.filter fun x ↦ H.SameSpinc x₀' x ∧
          H.maslovParity χ x x₀' = 1).card).natAbs) :=
  _root_.HeegaardRegionSystem.natAbs_spincEulerChar_congr_anchor H z hχ hP hs

end ParityHomologyAndEulerCompat

end MaslovParityCompat

end TauCeti.HeegaardRegionSystem
end
