/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Bessel-Potential Order-Shift Isometries and Sobolev–Besov Scale Embeddings

This module develops three reusable components of vector-valued Bessel-potential, classical
Sobolev, and inhomogeneous Littlewood–Paley Besov space theory on finite-dimensional real inner
product spaces under standard Lean axioms:

1. **Schwartz test-function classical Sobolev representation and Bessel Fourier seminorm bounds**:
   every real-valued Schwartz function `f : 𝓢(E, ℝ)` represents a classical weak-derivative
   Sobolev element in `TauCeti.Wkp volume ⊤ p k` (`1 < p < ∞`), and for every real order `s`,
   the Japanese-bracket weighted Fourier transform `(1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 f ξ‖` of a
   complex Schwartz function `f : 𝓢(E, F)` is uniformly controlled by a finite sum of Schwartz
   seminorms.
2. **Strict-regularity cross-scale and Sobolev–Bernstein integrability embeddings**: continuous
   linear embeddings `B^{s₂}_{p, q₂} →L[ℂ] H^{s, p}` (`s < s₂`) and
   `H^{s, p} →L[ℂ] B^{s₁}_{p, q₁}` (`s₁ < s`) for arbitrary fine indices `1 ≤ q₁, q₂ ≤ ∞`, along
   with Bernstein–Sobolev integrability-shift embeddings
   `H^{s, p} →L[ℂ] B^{s - d (1/p - 1/r)}_{r, ∞}` and `H^{s, p} →L[ℂ] H^{s', r}`
   (`1 ≤ p ≤ r ≤ ∞`, `s' < s - d (1/p - 1/r)`) for arbitrary complex Banach target spaces `F`.
3. **Bessel-lifting order-shift linear isometries**: for all `s, r : ℝ` and `1 ≤ p ≤ ∞`, the
   distributional Bessel potential `J^r` induces a canonical linear isometry equivalence
   `H^{s, p}(E, F) ≃ₗᵢ[ℂ] H^{s - r, p}(E, F)` preserving `.toLp` and obeying the group law
   `J^{r₂} ∘ J^{r₁} = J^{r₁ + r₂}` and the Fourier multiplier identity.

## Main definitions

- `PaperLib.Analysis.Sobolev.besovToBesselPotentialOfLT`: strict-regularity continuous linear
  embedding `B^{s₂}_{p, q₂}(E, F) →L[ℂ] H^{s, p}(E, F)` (`s < s₂`).
- `PaperLib.Analysis.Sobolev.besselPotentialToBesovOfLT`: strict-regularity continuous linear
  embedding `H^{s, p}(E, F) →L[ℂ] B^{s₁}_{p, q₁}(E, F)` (`s₁ < s`).
- `PaperLib.Analysis.Sobolev.besselPotentialToBesovOfExponentLE`: Bernstein–Sobolev continuous
  linear embedding `H^{s, p}(E, F) →L[ℂ] B^{s - d (1/p - 1/r)}_{r, ∞}(E, F)` (`p ≤ r`).
- `PaperLib.Analysis.Sobolev.besselPotentialEmbeddingOfExponentLE`: strict-regularity
  Sobolev–Bessel integrability embedding `H^{s, p}(E, F) →L[ℂ] H^{s', r}(E, F)`
  (`p ≤ r`, `s' < s - d (1/p - 1/r)`).
- `PaperLib.Analysis.Sobolev.besselPotentialShiftₗᵢ`: canonical Bessel-lifting order-shift linear
  isometry equivalence `H^{s, p}(E, F) ≃ₗᵢ[ℂ] H^{s - r, p}(E, F)`.

## Main results

- `PaperLib.Analysis.Sobolev.exists_wkp_value_ae_eq_schwartz`: every real Schwartz function on `E`
  represents an element of `TauCeti.Wkp volume ⊤ p k` (`1 < p < ∞`).
- `PaperLib.Analysis.Sobolev.one_add_norm_sq_rpow_le_two_pow_mul`,
  `PaperLib.Analysis.Sobolev.exists_besselWeight_mul_norm_fourier_le_sum_seminorm`: Japanese-bracket
  polynomial domination and uniform Schwartz Fourier seminorm control.
- `PaperLib.Analysis.Sobolev.copy_besselPotentialShiftₗᵢ_zero`,
  `PaperLib.Analysis.Sobolev.symm_besselPotentialShiftₗᵢ_eq_copy`,
  `PaperLib.Analysis.Sobolev.copy_besselPotentialShiftₗᵢ_trans`,
  `PaperLib.Analysis.Sobolev.fourier_toDistr_besselPotentialShiftₗᵢ`: identity, inverse, semigroup
  composition, and Fourier-multiplier laws for `besselPotentialShiftₗᵢ`.
- `PaperLib.Analysis.Sobolev.coeFn_toLp_smulLeftCLM_zero`,
  `PaperLib.Analysis.Sobolev.coeFn_toLp_smulLeftCLM_intZero`: almost-everywhere pointwise action
  of Schwartz multiplication on `H^0(E, F)` (real `0` and integer-cast `(0 : ℤ)` orders).

## References

- H. Triebel, *Theory of Function Spaces*, Monographs in Mathematics 78, Birkhäuser, Basel, 1983,
  Sections 2.3 and 2.7, doi:10.1007/978-3-0346-0416-1.
- J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Grundlehren der
  mathematischen Wissenschaften 223, Springer, Berlin, 1976, Section 6.2,
  doi:10.1007/978-3-642-66451-9.
- G. Leoni, *A First Course in Sobolev Spaces*, 2nd Edition, Graduate Studies in Mathematics 181,
  American Mathematical Society, Providence, RI, 2017, doi:10.1090/gsm/181.

## Tags

Bessel potential space, Besov space, Sobolev embedding, Schwartz space, Fourier multiplier
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TopologicalSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace

namespace PaperLib.Analysis.Sobolev

/-! ### Section 1: Schwartz Classical Sobolev Representation and Japanese-Bracket Bounds -/

section JapaneseBracket

/-- Pointwise Japanese-bracket polynomial domination
`(1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ 2 ^ N * (1 + ‖ξ‖ ^ (2 * N))` whenever `s ≤ 2 * N`. -/
theorem one_add_norm_sq_rpow_le_two_pow_mul {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (N : ℕ) (hN : s ≤ 2 * (N : ℝ)) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (2 : ℝ) ^ N * (1 + ‖ξ‖ ^ (2 * N)) := by
  have hbase : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by
    have hsq : (0 : ℝ) ≤ ‖ξ‖ ^ 2 := sq_nonneg ‖ξ‖
    linarith
  have h1 : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  rw [Real.rpow_natCast] at h1
  have h2 : 1 + ‖ξ‖ ^ 2 ≤ 2 * max 1 (‖ξ‖ ^ 2) := by
    have hle1 : (1 : ℝ) ≤ max 1 (‖ξ‖ ^ 2) := le_max_left _ _
    have hle2 : ‖ξ‖ ^ 2 ≤ max 1 (‖ξ‖ ^ 2) := le_max_right _ _
    linarith
  have h3 : (1 + ‖ξ‖ ^ 2) ^ N ≤ (2 * max 1 (‖ξ‖ ^ 2)) ^ N :=
    pow_le_pow_left₀ (by positivity) h2 N
  have h4 : (max (1 : ℝ) (‖ξ‖ ^ 2)) ^ N ≤ 1 + ‖ξ‖ ^ (2 * N) := by
    rcases le_total (1 : ℝ) (‖ξ‖ ^ 2) with hle | hle
    · rw [max_eq_right hle, ← pow_mul]
      linarith
    · rw [max_eq_left hle, one_pow]
      have hpow : (0 : ℝ) ≤ ‖ξ‖ ^ (2 * N) := by positivity
      linarith
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
      ≤ (1 + ‖ξ‖ ^ 2) ^ N := h1
    _ ≤ (2 * max 1 (‖ξ‖ ^ 2)) ^ N := h3
    _ = 2 ^ N * (max 1 (‖ξ‖ ^ 2)) ^ N := mul_pow _ _ _
    _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ (2 * N)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

end JapaneseBracket

section SchwartzRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem complex_ofReal_compLp_toLp_eq {p : ℝ≥0∞} (f : 𝓢(E, ℝ)) :
    Complex.ofRealCLM.compLp (f.toLp p (volume : Measure E)) =
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f).toLp p (volume : Measure E) := by
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (f.toLp p (volume : Measure E)),
    SchwartzMap.coeFn_toLp f p (volume : Measure E),
    SchwartzMap.coeFn_toLp (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f) p
      (volume : Measure E)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- Every real-valued Schwartz function `f : 𝓢(E, ℝ)` agrees almost everywhere with the value of a
classical weak-derivative Sobolev element in `TauCeti.Wkp volume ⊤ p k` for `1 < p < ∞` and
`k : ℕ`. -/
theorem exists_wkp_value_ae_eq_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (k : ℕ) (f : 𝓢(E, ℝ)) :
    ∃ w : TauCeti.Wkp (volume : Measure E) ⊤ p k,
      (TauCeti.Wkp.value k w : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] f := by
  let fC : 𝓢(E, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  have hdist :
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (f.toLp p (volume : Measure E))) =
        (fC : 𝓢'(E, ℂ)) := by
    rw [complex_ofReal_compLp_toLp_eq f, Lp.toTemperedDistribution_toLp_eq]
  have hmem : TemperedDistribution.MemSobolev (k : ℝ) p
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (f.toLp p (volume : Measure E)))) :=
    hdist.symm ▸ SchwartzMap.memSobolev (s := (k : ℝ)) (p := p) fC
  obtain ⟨w, hw⟩ :=
    (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top k
      (f.toLp p (volume : Measure E))).mp hmem
  refine ⟨w, ?_⟩
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    hw.trans (SchwartzMap.coeFn_toLp f p (volume : Measure E))

/-- **Schwartz Fourier continuity with Bessel weights**: for every real Sobolev order `s`, there
exist a finite index set `S` and a constant `C ≥ 0` such that the Japanese-bracket weighted Fourier
transform `(1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 f ξ‖` of every Schwartz function `f : 𝓢(E, F)` is
uniformly bounded by `C` times the sum of Schwartz seminorms of `f` indexed by `S`. -/
theorem exists_besselWeight_mul_norm_fourier_le_sum_seminorm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : ℝ) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓢(E, F)) (ξ : E),
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 f ξ‖ ≤
          C * ∑ i ∈ S, SchwartzMap.seminorm ℂ i.1 i.2 f := by
  classical
  let N : ℕ := Nat.ceil (max (s / 2) 0)
  have hN : s ≤ 2 * (N : ℝ) := by
    have h1 : s / 2 ≤ (N : ℝ) := (le_max_left (s / 2) 0).trans (Nat.le_ceil _)
    linarith
  obtain ⟨S₀, c₀, hc₀, hS₀⟩ :=
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := E) (F := F) 0
  obtain ⟨S₁, c₁, hc₁, hS₁⟩ :=
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := E) (F := F) (2 * N)
  refine ⟨S₀ ∪ S₁, (2 : ℝ) ^ N * (c₀ + c₁), by positivity, fun f ξ ↦ ?_⟩
  have hpt₀ : ‖𝓕 f ξ‖ ≤ SchwartzMap.seminorm ℂ 0 0 (𝓕 f) := by
    simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℂ 0 0 (𝓕 f) ξ
  have hpt₁ : ‖ξ‖ ^ (2 * N) * ‖𝓕 f ξ‖ ≤ SchwartzMap.seminorm ℂ (2 * N) 0 (𝓕 f) := by
    simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℂ (2 * N) 0 (𝓕 f) ξ
  have hsum₀ : ∑ i ∈ S₀, SchwartzMap.seminorm ℂ i.1 i.2 f ≤
      ∑ i ∈ S₀ ∪ S₁, SchwartzMap.seminorm ℂ i.1 i.2 f :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ ↦ apply_nonneg _ _)
  have hsum₁ : ∑ i ∈ S₁, SchwartzMap.seminorm ℂ i.1 i.2 f ≤
      ∑ i ∈ S₀ ∪ S₁, SchwartzMap.seminorm ℂ i.1 i.2 f :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun _ _ _ ↦ apply_nonneg _ _)
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 f ξ‖
      ≤ (2 : ℝ) ^ N * (1 + ‖ξ‖ ^ (2 * N)) * ‖𝓕 f ξ‖ :=
        mul_le_mul_of_nonneg_right (one_add_norm_sq_rpow_le_two_pow_mul s N hN ξ)
          (norm_nonneg _)
    _ = (2 : ℝ) ^ N * (‖𝓕 f ξ‖ + ‖ξ‖ ^ (2 * N) * ‖𝓕 f ξ‖) := by ring
    _ ≤ (2 : ℝ) ^ N *
          (SchwartzMap.seminorm ℂ 0 0 (𝓕 f) + SchwartzMap.seminorm ℂ (2 * N) 0 (𝓕 f)) := by
        gcongr
    _ ≤ (2 : ℝ) ^ N *
          (c₀ * ∑ i ∈ S₀, SchwartzMap.seminorm ℂ i.1 i.2 f +
           c₁ * ∑ i ∈ S₁, SchwartzMap.seminorm ℂ i.1 i.2 f) := by
        gcongr
        · exact hS₀ f
        · exact hS₁ f
    _ ≤ (2 : ℝ) ^ N *
          (c₀ * ∑ i ∈ S₀ ∪ S₁, SchwartzMap.seminorm ℂ i.1 i.2 f +
           c₁ * ∑ i ∈ S₀ ∪ S₁, SchwartzMap.seminorm ℂ i.1 i.2 f) := by
        gcongr
    _ = (2 : ℝ) ^ N * (c₀ + c₁) * ∑ i ∈ S₀ ∪ S₁, SchwartzMap.seminorm ℂ i.1 i.2 f := by ring

end SchwartzRegularity

/-! ### Section 2: Strict-Regularity Besov–Bessel and Sobolev–Bernstein Embeddings -/

section ScaleEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Strict-regularity continuous linear embedding `B^{s₂}_{p, q₂}(E, F) →L[ℂ] H^{s, p}(E, F)` for
`s < s₂` and arbitrary fine index `1 ≤ q₂ ≤ ∞`, preserving the underlying tempered distribution. -/
def besovToBesselPotentialOfLT (φ : ContDiffBump (0 : E)) {s s₂ : ℝ} (hs : s < s₂)
    (p q₂ : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] :
    TauCeti.BesovSpace F φ s₂ p q₂ →L[ℂ] H^{s, p}(E, F) :=
  TauCeti.BesovSpace.toBesselPotentialSpace.comp
    (TauCeti.BesovSpace.inclusionOfLT F φ p q₂ 1 hs)

@[simp]
theorem toDistr_besovToBesselPotentialOfLT (φ : ContDiffBump (0 : E)) {s s₂ : ℝ} (hs : s < s₂)
    (p q₂ : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₂)] (u : TauCeti.BesovSpace F φ s₂ p q₂) :
    (besovToBesselPotentialOfLT φ hs p q₂ u).toDistr = u.toDistr := by
  simp [besovToBesselPotentialOfLT]

/-- Strict-regularity continuous linear embedding `H^{s, p}(E, F) →L[ℂ] B^{s₁}_{p, q₁}(E, F)` for
`s₁ < s` and arbitrary fine index `1 ≤ q₁ ≤ ∞`, preserving the underlying tempered distribution. -/
def besselPotentialToBesovOfLT (φ : ContDiffBump (0 : E)) {s₁ s : ℝ} (hs : s₁ < s)
    (p q₁ : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] :
    H^{s, p}(E, F) →L[ℂ] TauCeti.BesovSpace F φ s₁ p q₁ :=
  (TauCeti.BesovSpace.inclusionOfLT F φ p ∞ q₁ hs).comp
    (BesselPotentialSpace.toBesovSpace φ)

@[simp]
theorem toDistr_besselPotentialToBesovOfLT (φ : ContDiffBump (0 : E)) {s₁ s : ℝ} (hs : s₁ < s)
    (p q₁ : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] (u : H^{s, p}(E, F)) :
    (besselPotentialToBesovOfLT φ hs p q₁ u).toDistr = u.toDistr := by
  simp [besselPotentialToBesovOfLT]

/-- **Bernstein–Sobolev integrability embedding into Besov space**: for `1 ≤ p ≤ r ≤ ∞`,
`H^{s, p}(E, F) →L[ℂ] B^{s - d (1/p - 1/r)}_{r, ∞}(E, F)` preserving `.toDistr`, where
`d = Module.finrank ℝ E`. -/
def besselPotentialToBesovOfExponentLE (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r) :
    H^{s, p}(E, F) →L[ℂ]
      TauCeti.BesovSpace F φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r ∞ :=
  (TauCeti.BesovSpace.inclusionOfExponentLE F φ ∞ hpr).comp
    (BesselPotentialSpace.toBesovSpace φ)

@[simp]
theorem toDistr_besselPotentialToBesovOfExponentLE (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r) (u : H^{s, p}(E, F)) :
    (besselPotentialToBesovOfExponentLE φ s hpr u).toDistr = u.toDistr := by
  simp [besselPotentialToBesovOfExponentLE]

/-- **Strict-regularity Sobolev–Bessel integrability embedding**: for all `1 ≤ p ≤ r ≤ ∞` and
`s' < s - d (1/p - 1/r)` (`d = Module.finrank ℝ E`), there is a continuous linear embedding
`H^{s, p}(E, F) →L[ℂ] H^{s', r}(E, F)` preserving `.toDistr` on any complex Banach space `F`. -/
def besselPotentialEmbeddingOfExponentLE (φ : ContDiffBump (0 : E)) {s s' : ℝ}
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r)
    (hs : s' < s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) :
    H^{s, p}(E, F) →L[ℂ] H^{s', r}(E, F) :=
  (besovToBesselPotentialOfLT φ hs r ∞).comp (besselPotentialToBesovOfExponentLE φ s hpr)

@[simp]
theorem toDistr_besselPotentialEmbeddingOfExponentLE (φ : ContDiffBump (0 : E)) {s s' : ℝ}
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r)
    (hs : s' < s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) (u : H^{s, p}(E, F)) :
    (besselPotentialEmbeddingOfExponentLE φ hpr hs u).toDistr = u.toDistr := by
  simp [besselPotentialEmbeddingOfExponentLE]

end ScaleEmbeddings

/-! ### Section 3: Bessel-Lifting Order-Shift Linear Isometry Equivalence -/

section BesselShift

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Bessel-lifting order-shift isometry**: for every `s, r : ℝ` and `1 ≤ p ≤ ∞`, the Bessel
potential operator `J^r = TemperedDistribution.besselPotential E F r` induces a canonical linear
isometry equivalence `H^{s, p}(E, F) ≃ₗᵢ[ℂ] H^{s - r, p}(E, F)` preserving the canonical `L^p`
representative (`toLp`). -/
def besselPotentialShiftₗᵢ (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    H^{s, p}(E, F) ≃ₗᵢ[ℂ] H^{s - r, p}(E, F) where
  toFun u :=
    { toDistr := TemperedDistribution.besselPotential E F r u.toDistr
      toLp := u.toLp
      bessel_toDistr_eq_toLp := by
        rw [TemperedDistribution.besselPotential_besselPotential_apply, add_sub_cancel,
          u.bessel_toDistr_eq_toLp] }
  invFun v :=
    { toDistr := TemperedDistribution.besselPotential E F (-r) v.toDistr
      toLp := v.toLp
      bessel_toDistr_eq_toLp := by
        rw [TemperedDistribution.besselPotential_besselPotential_apply, neg_add_eq_sub,
          v.bessel_toDistr_eq_toLp] }
  left_inv u := BesselPotentialSpace.ext (by simp)
  right_inv v := BesselPotentialSpace.ext (by simp)
  map_add' u v := BesselPotentialSpace.ext (by simp)
  map_smul' c u := BesselPotentialSpace.ext (by simp)
  norm_map' u := by
    rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]
    rfl

@[simp]
theorem toDistr_besselPotentialShiftₗᵢ (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : H^{s, p}(E, F)) :
    (besselPotentialShiftₗᵢ s r p u).toDistr =
      TemperedDistribution.besselPotential E F r u.toDistr := by rfl

@[simp]
theorem toLp_besselPotentialShiftₗᵢ (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : H^{s, p}(E, F)) :
    (besselPotentialShiftₗᵢ s r p u).toLp = u.toLp := by rfl

@[simp]
theorem toDistr_besselPotentialShiftₗᵢ_symm (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : H^{s - r, p}(E, F)) :
    ((besselPotentialShiftₗᵢ s r p).symm v).toDistr =
      TemperedDistribution.besselPotential E F (-r) v.toDistr := by rfl

@[simp]
theorem toLp_besselPotentialShiftₗᵢ_symm (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : H^{s - r, p}(E, F)) :
    ((besselPotentialShiftₗᵢ s r p).symm v).toLp = v.toLp := by rfl

/-- Zero-order Bessel shift is the identity on `H^{s, p}(E, F)` up to `s - 0 = s`. -/
@[simp]
theorem copy_besselPotentialShiftₗᵢ_zero (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : H^{s, p}(E, F)) :
    (besselPotentialShiftₗᵢ s 0 p u).copy s (sub_zero s) = u :=
  BesselPotentialSpace.ext (by simp)

/-- The inverse of a Bessel shift of order `r` coincides with the shift of order `-r` up to
`(s - r) - (-r) = s`. -/
theorem symm_besselPotentialShiftₗᵢ_eq_copy (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : H^{s - r, p}(E, F)) :
    (besselPotentialShiftₗᵢ s r p).symm v =
      (besselPotentialShiftₗᵢ (s - r) (-r) p v).copy s (by ring) :=
  BesselPotentialSpace.ext (by simp)

/-- Semigroup composition law `J^{r₂} ∘ J^{r₁} = J^{r₁ + r₂}` for Bessel order-shift isometries
up to `s - r₁ - r₂ = s - (r₁ + r₂)`. -/
@[simp]
theorem copy_besselPotentialShiftₗᵢ_trans (s r₁ r₂ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : H^{s, p}(E, F)) :
    (besselPotentialShiftₗᵢ (s - r₁) r₂ p
      (besselPotentialShiftₗᵢ s r₁ p u)).copy (s - (r₁ + r₂)) (sub_sub s r₁ r₂) =
    besselPotentialShiftₗᵢ s (r₁ + r₂) p u := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_copy _ (sub_sub s r₁ r₂),
    toDistr_besselPotentialShiftₗᵢ, toDistr_besselPotentialShiftₗᵢ, toDistr_besselPotentialShiftₗᵢ,
    TemperedDistribution.besselPotential_besselPotential_apply]

end BesselShift

section BesselShiftFourier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Fourier-multiplier identity for `besselPotentialShiftₗᵢ`**: on the Fourier side,
`besselPotentialShiftₗᵢ s r p` acts as multiplication by `(1 + ‖ξ‖ ^ 2) ^ (r / 2)`. -/
theorem fourier_toDistr_besselPotentialShiftₗᵢ (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : H^{s, p}(E, F)) :
    𝓕 ((besselPotentialShiftₗᵢ s r p u).toDistr) =
      TemperedDistribution.smulLeftCLM F
        (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ)) (𝓕 u.toDistr) := by
  rw [toDistr_besselPotentialShiftₗᵢ,
    TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply]

end BesselShiftFourier

/-! ### Section 4: Zero-Order Schwartz Multiplication Pointwise Action -/

section ZeroOrderMultiplication

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Multiplication by a Schwartz function `φ` on `H^0` acts pointwise almost everywhere on
`toLp`. -/
theorem coeFn_toLp_smulLeftCLM_zero (φ : 𝓢(E, ℂ)) (w : H^{(0 : ℝ)}(E, F)) :
    (BesselPotentialSpace.smulLeftCLM (0 : ℝ) φ w).toLp =ᵐ[volume] fun y ↦ φ y • w.toLp y := by
  have hw_distr : w.toDistr = (w.toLp : 𝓢'(E, F)) := by
    have h := BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (E := E) (F := F)
      (p := 2) w.toLp
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply,
      BesselPotentialSpace.toLpₗᵢ_apply] at h
    exact h
  have hsm_distr : (BesselPotentialSpace.smulLeftCLM (0 : ℝ) φ w).toDistr =
      ((BesselPotentialSpace.smulLeftCLM (0 : ℝ) φ w).toLp : 𝓢'(E, F)) := by
    have h := BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (E := E) (F := F)
      (p := 2) (BesselPotentialSpace.smulLeftCLM (0 : ℝ) φ w).toLp
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply,
      BesselPotentialSpace.toLpₗᵢ_apply] at h
    exact h
  have hloc : LocallyIntegrable (fun y ↦ φ y • w.toLp y) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hwl : IntegrableOn (w.toLp : E → F) K volume :=
      ((Lp.memLp w.toLp).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
    exact hwl.continuousOn_smul φ.continuous.continuousOn hK
  refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (BesselPotentialSpace.smulLeftCLM (0 : ℝ) φ w).toLp hloc fun ψ ↦ ?_
  rw [← hsm_distr, BesselPotentialSpace.toDistr_smulLeftCLM, hw_distr]
  exact MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply φ.hasTemperateGrowth w.toLp ψ

/-- Integer-order `0` variant of `coeFn_toLp_smulLeftCLM_zero`. -/
theorem coeFn_toLp_smulLeftCLM_intZero (φ : 𝓢(E, ℂ)) (w : H^{((0 : ℤ) : ℝ)}(E, F)) :
    (BesselPotentialSpace.smulLeftCLM ((0 : ℤ) : ℝ) φ w).toLp =ᵐ[volume]
      fun y ↦ φ y • w.toLp y := by
  have h0 : ((0 : ℤ) : ℝ) = (0 : ℝ) := Int.cast_zero
  revert w
  rw [h0]
  exact fun w ↦ coeFn_toLp_smulLeftCLM_zero φ w

end ZeroOrderMultiplication

section NonVacuity

private theorem exists_nontrivial_wkp_besselPotential_besov
    (φ : ContDiffBump (0 : ℝ)) (k : ℕ) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ (f : 𝓢(ℝ, ℝ)) (w : TauCeti.Wkp (volume : Measure ℝ) ⊤ p k)
      (u : H^{s, p}(ℝ, ℂ)) (v : TauCeti.BesovSpace ℂ φ s p q),
      (TauCeti.Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] f ∧
      u.toDistr =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (f.toLp p (volume : Measure ℝ))) ∧
      v.toDistr = u.toDistr ∧
      0 < ‖w‖ ∧ 0 < ‖u‖ ∧ 0 < ‖v‖ := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : 𝓢(ℝ, ℝ) := ψ.hasCompactSupport.toSchwartzMap (ψ.contDiff (n := (⊤ : ℕ∞)))
  let fC : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f
  obtain ⟨w, hw⟩ := exists_wkp_value_ae_eq_schwartz hp hp_top k f
  let u : H^{s, p}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s p fC
  let v : TauCeti.BesovSpace ℂ φ s p q :=
    besselPotentialToBesovOfLT φ (by linarith : s < s + 1) p q
      (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) p fC)
  have hdist_f :
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (f.toLp p (volume : Measure ℝ))) =
        (fC : 𝓢'(ℝ, ℂ)) := by
    rw [complex_ofReal_compLp_toLp_eq f, Lp.toTemperedDistribution_toLp_eq]
  have hu_dist : u.toDistr =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (f.toLp p (volume : Measure ℝ))) := by
    rw [hdist_f]
    exact SchwartzMap.toDistr_toBesselPotentialSpaceCLM fC
  have hv_dist : v.toDistr = u.toDistr := by
    simp only [v, toDistr_besselPotentialToBesovOfLT, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      hu_dist, hdist_f]
  have hf_not_ae_zero : ¬ ((f : ℝ → ℝ) =ᵐ[volume] 0) := by
    intro h0
    have hopen : IsOpen {x : ℝ | (f x : ℝ) ≠ 0} := isOpen_ne.preimage f.continuous
    have hne : ({x : ℝ | (f x : ℝ) ≠ 0}).Nonempty := by
      refine ⟨0, ?_⟩
      change ψ 0 ≠ 0
      rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
      exact one_ne_zero
    have hpos : 0 < (volume : Measure ℝ) {x : ℝ | (f x : ℝ) ≠ 0} :=
      hopen.measure_pos volume hne
    have hzero : (volume : Measure ℝ) {x : ℝ | (f x : ℝ) ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using h0
    exact hpos.ne' hzero
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hf_not_ae_zero
    have hval0 : (TauCeti.Wkp.value k w : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] 0 := by
      rw [← TauCeti.Wkp.valueL_apply, hw0, map_zero]
      exact Lp.coeFn_zero ℝ p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))
    have hf0 : (f : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] 0 := hw.symm.trans hval0
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf0
  have hfC_not_zero : (fC : 𝓢'(ℝ, ℂ)) ≠ 0 := by
    intro h0
    have hlp0 : fC.toLp p (volume : Measure ℝ) = 0 := by
      apply LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot
      simpa [Lp.toTemperedDistribution_toLp_eq] using h0
    apply hf_not_ae_zero
    filter_upwards [SchwartzMap.coeFn_toLp fC p (volume : Measure ℝ),
      show (fC.toLp p (volume : Measure ℝ) : ℝ → ℂ) =ᵐ[volume] 0 from
        hlp0 ▸ Lp.coeFn_zero ℂ p (volume : Measure ℝ)] with x hx1 hx2
    exact Complex.ofReal_eq_zero.mp (hx1.symm.trans hx2)
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hfC_not_zero
    rw [← SchwartzMap.toDistr_toBesselPotentialSpaceCLM (s := s) (p := p) fC]
    change u.toDistr = 0
    rw [hu0, BesselPotentialSpace.toDistr_zero]
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hfC_not_zero
    rw [← hdist_f, ← hu_dist, ← hv_dist, hv0, TauCeti.BesovSpace.toDistr_zero]
  exact ⟨f, w, u, v, hw, hu_dist, hv_dist,
    norm_pos_iff.mpr hw_ne, norm_pos_iff.mpr hu_ne, norm_pos_iff.mpr hv_ne⟩

end NonVacuity

end PaperLib.Analysis.Sobolev
