/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kudla–Rapoport Prime-Power Multiplicity Truncation and Cutoff Stabilization

Develops the prime-power valuation truncation bounds, finite cutoff monotonicity, and exact
stabilization identities for subgroup-averaged Serre–Tate formal-group jet sums (`jetAvg`) and
uniform Kudla–Rapoport finite-place jet pairings (`krUniformFiniteJet`), following Stephen S. Kudla
and Michael Rapoport (*Cycles on Siegel threefolds and derivatives of Eisenstein series*, *Forum
Math.* **12**, 2000, 299–346) and Jan Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael
Rapoport, and Tonghai Yang (*Modularity of Generating Series of Divisors on Unitary Shimura
Varieties*, *Astérisque* **421**, Société Mathématique de France, 2020, Proposition 5.3.1):

1. **Prime-Power Denominators and Strict Sub-Threshold Quotients**: proves that every prime power
   `p ^ i` (`p.Prime`, `1 ≤ i`) with `M < p` or `M < i` strictly exceeds `M`
   (`lt_prime_pow_of_lt_or_lt`), establishes the strict sub-threshold quotient bound
   `K_ord / d < v` under `1 ≤ v`, `K_ord ≤ N_cut * v`, and `N_cut < d`
   (`div_lt_of_le_mul_of_one_le`), and deduces vanishing of truncated multiplicities
   `K_ord / p ^ i - v = 0` outside the `min N_cut K_ord` prime-power box
   (`div_prime_pow_lt_of_gt_min`).
2. **Local Density Nonnegativity, Cutoff Monotonicity, and Stabilization at `K_ord`**: proves
   nonnegativity of `krQuadDensity` (`krQuadDensity_nonneg`), monotonicity of `jetAvg` and
   `krUniformFiniteJet` in the prime-power truncation `N_cut` (`jetAvg_mono_cut`,
   `krUniformFiniteJet_mono_cut`), high-cutoff vanishing (`krUniformFiniteJet_vanish`), reduction
   of both sums to `min N_cut K_ord` (`jetAvg_eq_min_cutoff`, `krUniformFiniteJet_eq_min_cutoff`),
   and the exact leaf stabilization theorem `jetAvg_and_krUniformFiniteJet_cutoff_eq`.
3. **Closed Ground Realizations and Cutoff-Threshold Sharpness on `CyclotomicField 12 ℚ`**:
   instantiates strictly positive, sub-order (`N_cut < K_ord`) cutoff stabilization for both
   `jetAvg` and `krUniformFiniteJet` over `QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ`
   (`twelve_jetAvg_pos_stabilize`, `twelve_krUniform_pos_stabilize`), and proves sharpness showing
   that omitting `K_ord ≤ N_cut * ν σ` breaks stabilization for both functionals simultaneously
   (`twelve_cutoff_sharpness_ne`).

## Main declarations

* `KudlaRapoportMultiplicity.lt_prime_pow_of_lt_or_lt`,
  `KudlaRapoportMultiplicity.div_lt_of_le_mul_of_one_le`,
  `KudlaRapoportMultiplicity.div_prime_pow_lt_of_gt_min`.
* `KudlaRapoportMultiplicity.krQuadDensity_nonneg`,
  `KudlaRapoportMultiplicity.jetAvg_mono_cut`,
  `KudlaRapoportMultiplicity.krUniformFiniteJet_mono_cut`,
  `KudlaRapoportMultiplicity.krUniformFiniteJet_vanish`,
  `KudlaRapoportMultiplicity.jetAvg_eq_min_cutoff`,
  `KudlaRapoportMultiplicity.krUniformFiniteJet_eq_min_cutoff`,
  `KudlaRapoportMultiplicity.jetAvg_and_krUniformFiniteJet_cutoff_eq`.
* `KudlaRapoportMultiplicity.twelve_jetAvg_pos_stabilize`,
  `KudlaRapoportMultiplicity.twelve_krUniform_pos_stabilize`,
  `KudlaRapoportMultiplicity.twelve_cutoff_sharpness_ne`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open QuasiCanonicalModuli (krUniformFiniteJet)
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity

/-! ### 1. Prime-Power Denominators and Strict Sub-Threshold Quotients -/

section PrimePowQuotient

/-- **Prime-Power Box Escape Bound**: for every natural number `M`, rational prime `p`, and
positive exponent `1 ≤ i`, if either `M < p` or `M < i`, then `M < p ^ i`. -/
theorem lt_prime_pow_of_lt_or_lt {M p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    (h : M < p ∨ M < i) : M < p ^ i := by
  rcases h with hMp | hMi
  · exact lt_of_lt_of_le hMp (Nat.le_self_pow (Nat.ne_of_gt hi) p)
  · have h2i : i < 2 ^ i := Nat.lt_two_pow_self
    have hpow : 2 ^ i ≤ p ^ i := Nat.pow_le_pow_left hp.two_le i
    exact lt_of_lt_of_le (lt_trans hMi h2i) hpow

/-- **Strict Sub-Threshold Quotient Inequality**: whenever `1 ≤ v`, `K_ord ≤ N_cut * v`, and
`N_cut < d`, integer division satisfies the strict bound `K_ord / d < v`. -/
theorem div_lt_of_le_mul_of_one_le {K_ord N_cut v d : ℕ} (hv : 1 ≤ v)
    (hcut : K_ord ≤ N_cut * v) (hd : N_cut < d) : K_ord / d < v := by
  have hd_pos : 0 < d := Nat.zero_lt_of_lt hd
  rw [Nat.div_lt_iff_lt_mul hd_pos]
  have hd1 : N_cut + 1 ≤ d := Nat.succ_le_of_lt hd
  have hmul : (N_cut + 1) * v ≤ d * v := Nat.mul_le_mul_right v hd1
  have hlt : K_ord < (N_cut + 1) * v := by
    rw [Nat.add_mul, one_mul]
    omega
  have hcomm : d * v = v * d := Nat.mul_comm d v
  exact lt_of_lt_of_le hlt (hcomm ▸ hmul)

/-- **Unified Prime-Power Multiplicity Vanishing**: whenever `1 ≤ v`, `K_ord ≤ N_cut * v`, `p` is
prime, `1 ≤ i`, and `min N_cut K_ord < p ∨ min N_cut K_ord < i`, one has the strict inequality
`K_ord / p ^ i < v` and the truncated natural difference `K_ord / p ^ i - v` vanishes. -/
theorem div_prime_pow_lt_of_gt_min {K_ord N_cut v p i : ℕ} (hv : 1 ≤ v)
    (hcut : K_ord ≤ N_cut * v) (hp : p.Prime) (hi : 1 ≤ i)
    (hout : min N_cut K_ord < p ∨ min N_cut K_ord < i) :
    K_ord / p ^ i < v ∧ K_ord / p ^ i - v = 0 := by
  have hpow : min N_cut K_ord < p ^ i := lt_prime_pow_of_lt_or_lt hp hi hout
  have hlt : K_ord / p ^ i < v := by
    rcases le_total N_cut K_ord with hNK | hKN
    · rw [min_eq_left hNK] at hpow
      exact div_lt_of_le_mul_of_one_le hv hcut hpow
    · rw [min_eq_right hKN] at hpow
      rw [Nat.div_eq_of_lt hpow]
      exact Nat.zero_lt_of_lt hv
  exact ⟨hlt, Nat.sub_eq_zero_of_le hlt.le⟩

private theorem sum_prime_pow_box_eq_of_vanish {M₀ M : ℕ} (hM : M₀ ≤ M) (f : ℕ → ℕ → ℝ)
    (hvan : ∀ {p i : ℕ}, p.Prime → 1 ≤ i → (M₀ < p ∨ M₀ < i) → f p i = 0) :
    ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 M, f p i =
      ∑ p ∈ (Finset.range (M₀ + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 M₀, f p i := by
  have hsub_p :
      (Finset.range (M₀ + 1)).filter Nat.Prime ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpr⟩
    have hlt := Finset.mem_range.mp hr
    omega
  rw [← Finset.sum_subset hsub_p]
  · refine Finset.sum_congr rfl fun p hp₀ ↦ ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp₀).2
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun i hi hni ↦ ?_).symm
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hMi : M₀ < i := by
      by_contra hle
      exact hni (Finset.mem_Icc.mpr ⟨hi1, Nat.le_of_not_lt hle⟩)
    exact hvan hpr hi1 (Or.inr hMi)
  · intro p hp hnp₀
    obtain ⟨_, hpr⟩ := Finset.mem_filter.mp hp
    have hMp : M₀ < p := by
      by_contra hle
      have hr₀ : p ∈ Finset.range (M₀ + 1) := Finset.mem_range.mpr (by omega)
      exact hnp₀ (Finset.mem_filter.mpr ⟨hr₀, hpr⟩)
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact hvan hpr (Finset.mem_Icc.mp hi).1 (Or.inl hMp)

end PrimePowQuotient

/-! ### 2. Local Density Nonnegativity, Cutoff Monotonicity, and Stabilization at `K_ord` -/

section CutoffStabilization

private theorem abs_re_dirichletChar_le_one {D : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) (x : ZMod D) :
    |(χ x).re| ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    set n : ℕ := Fintype.card (ZMod D)ˣ
    have hn : n ≠ 0 := Fintype.card_ne_zero
    have hpow : (χ (u : ZMod D)) ^ n = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod D)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hn
    exact (Complex.abs_re_le_norm (χ (u : ZMod D))).trans_eq hnorm
  · rw [MulChar.map_nonunit χ hx, Complex.zero_re, abs_zero]
    exact zero_le_one

private theorem krQuadDensity_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (p i : ℕ) :
    krQuadDensity D hD p i =
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      if p ∣ D then Real.log (p : ℝ)
      else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ) :=
  rfl

private theorem krUniformFiniteJet_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krQuadDensity D hD p i *
            (((cmSet ιK).card : ℝ)⁻¹ *
              ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)) :=
  rfl

/-- **Nonnegativity of `krQuadDensity`**: for every negative fundamental discriminant `-D`, every
`1 ≤ p`, and every exponent `i : ℕ`, `0 ≤ krQuadDensity D hD p i`. -/
theorem krQuadDensity_nonneg (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    0 ≤ krQuadDensity D hD p i := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp)
  rw [krQuadDensity_def]
  dsimp only
  split_ifs with hdvd
  · exact hlog
  · have habs : |(_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re| ≤ 1 :=
      abs_re_dirichletChar_le_one (_root_.UnitaryShimura.quadChar D hD) (p : ZMod D)
    have hpow_le : ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i ≤ 1 := by
      calc ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i
          ≤ |((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i| := le_abs_self _
        _ = |(_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re| ^ i := abs_pow _ i
        _ ≤ 1 ^ i := pow_le_pow_left₀ (abs_nonneg _) habs i
        _ = 1 := one_pow i
    exact mul_nonneg (sub_nonneg.mpr hpow_le) hlog

private theorem sum_prime_pow_box_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (f : ℕ → ℕ → ℝ)
    (hnn : ∀ {p i : ℕ}, p.Prime → 1 ≤ i → 0 ≤ f p i) :
    ∑ p ∈ (Finset.range (N₁ + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 N₁, f p i ≤
      ∑ p ∈ (Finset.range (N₂ + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 N₂, f p i := by
  have hsub_p :
      (Finset.range (N₁ + 1)).filter Nat.Prime ⊆ (Finset.range (N₂ + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpr⟩
    have hlt := Finset.mem_range.mp hr
    omega
  have hstep1 :
      ∑ p ∈ (Finset.range (N₁ + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 N₁, f p i ≤
        ∑ p ∈ (Finset.range (N₁ + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 N₂, f p i := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN)
      fun i hi _ ↦ hnn hpr (Finset.mem_Icc.mp hi).1
  have hstep2 :
      ∑ p ∈ (Finset.range (N₁ + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 N₂, f p i ≤
        ∑ p ∈ (Finset.range (N₂ + 1)).filter Nat.Prime, ∑ i ∈ Finset.Icc 1 N₂, f p i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun p hp _ ↦ ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    exact Finset.sum_nonneg fun i hi ↦ hnn hpr (Finset.mem_Icc.mp hi).1
  exact hstep1.trans hstep2

/-- **Monotonicity of `jetAvg` in the Prime-Power Cutoff `N_cut`**. -/
theorem jetAvg_mono_cut.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    jetAvg ιK H_sub N₁ K_ord ν ≤ jetAvg ιK H_sub N₂ K_ord ν := by
  rw [jetAvg_def, jetAvg_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
  rw [frobeniusValuationSum_def, frobeniusValuationSum_def]
  simp_rw [Finset.mul_sum]
  refine sum_prime_pow_box_mono hN _ fun {p i} hp _ ↦ ?_
  have hc_nn : 0 ≤ (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_le))
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg hc_nn (Nat.cast_nonneg _)

/-- **Monotonicity of `krUniformFiniteJet` in the Prime-Power Cutoff `N_cut`**. -/
theorem krUniformFiniteJet_mono_cut.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N₁ K_ord ν ≤ krUniformFiniteJet D hD ιK N₂ K_ord ν := by
  rw [krUniformFiniteJet_def, krUniformFiniteJet_def]
  refine sum_prime_pow_box_mono hN _ fun {p i} hp _ ↦ ?_
  exact mul_nonneg (krQuadDensity_nonneg D hD hp.one_le i)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- **High-Cutoff Vanishing of `krUniformFiniteJet`**: whenever `K_ord ≤ 2 * ν σ` for all
`σ ∈ cmInflatedSubgroup ιK`, every prime-power truncation term vanishes and
`krUniformFiniteJet D hD ιK N_cut K_ord ν = 0`. -/
theorem krUniformFiniteJet_vanish.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hcut : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ 2 * ν σ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν = 0 := by
  rw [krUniformFiniteJet_def]
  refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hpow2 : 2 ≤ p ^ i := le_trans hp2 (Nat.le_self_pow (Nat.ne_of_gt hi1) p)
  have hτ_zero : ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hmem : τ ∈ cmInflatedSubgroup ιK := (mem_cmSet ιK τ).mp hτ
    have hle_ord : K_ord ≤ p ^ i * ν τ :=
      (hcut τ hmem).trans (Nat.mul_le_mul_right (ν τ) hpow2)
    rw [Nat.sub_eq_zero_of_le (Nat.div_le_of_le_mul hle_ord), Nat.cast_zero]
  rw [hτ_zero, mul_zero, mul_zero]

private theorem frobeniusValuationSum_eq_of_ge_min.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    {N_cut K_ord M : ℕ} (hM : min N_cut K_ord ≤ M) {ν' : (E ≃ₐ[ℚ] E) → ℕ}
    (hpos : ∀ σ, σ ∉ cmInflatedSubgroup ιK → 1 ≤ ν' (cmReflexPartner ιK 1 σ))
    (hcut : ∀ σ, σ ∉ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν' (cmReflexPartner ιK 1 σ)) :
    frobeniusValuationSum ιK M K_ord ν' =
      frobeniusValuationSum ιK (min N_cut K_ord) K_ord ν' := by
  rw [frobeniusValuationSum_def, frobeniusValuationSum_def]
  simp_rw [Finset.mul_sum]
  refine sum_prime_pow_box_eq_of_vanish hM _ fun {p i} hp hi hout ↦ ?_
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hnot : σ ∉ cmInflatedSubgroup ιK :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.2
  have hsub := (div_prime_pow_lt_of_gt_min (hpos σ hnot) (hcut σ hnot) hp hi hout).2
  rw [hsub, Nat.cast_zero, mul_zero]

/-- **Reduction of `jetAvg` to `min N_cut K_ord`**: for an imaginary quadratic subfield
`NumberField.discr K < 0`, `H_sub ≤ cmInflatedSubgroup ιK`, `1 ≤ ν σ`, and `K_ord ≤ N_cut * ν σ`
on `cmInflatedSubgroup ιK`, both `N_cut` and `K_ord` evaluations coincide with `min N_cut K_ord`.
-/
theorem jetAvg_eq_min_cutoff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {K_ord N_cut : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (hν_cut : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν σ) :
    jetAvg ιK H_sub N_cut K_ord ν = jetAvg ιK H_sub (min N_cut K_ord) K_ord ν ∧
      jetAvg ιK H_sub K_ord K_ord ν = jetAvg ιK H_sub (min N_cut K_ord) K_ord ν := by
  have hfor_M : ∀ {M : ℕ}, min N_cut K_ord ≤ M →
      jetAvg ιK H_sub M K_ord ν = jetAvg ιK H_sub (min N_cut K_ord) K_ord ν := fun {M} hM ↦ by
    rw [jetAvg_def, jetAvg_def]
    refine congrArg _ (Finset.sum_congr rfl fun u hu ↦ ?_)
    have hu_mem : u ∈ H_sub := (mem_subSet H_sub u).mp hu
    exact frobeniusValuationSum_eq_of_ge_min ιK hM
      (fun σ hnot ↦ hν_pos _ (reflex_mem_cm hneg ιK hH_sub hu_mem hnot))
      (fun σ hnot ↦ hν_cut _ (reflex_mem_cm hneg ιK hH_sub hu_mem hnot))
  exact ⟨hfor_M (min_le_left N_cut K_ord), hfor_M (min_le_right N_cut K_ord)⟩

/-- **Reduction of `krUniformFiniteJet` to `min N_cut K_ord`**: whenever `1 ≤ ν σ` and
`K_ord ≤ N_cut * ν σ` on `cmInflatedSubgroup ιK`, both `N_cut` and `K_ord` evaluations of
`krUniformFiniteJet` coincide with `min N_cut K_ord`. -/
theorem krUniformFiniteJet_eq_min_cutoff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {K_ord N_cut : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (hν_cut : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν σ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
        krUniformFiniteJet D hD ιK (min N_cut K_ord) K_ord ν ∧
      krUniformFiniteJet D hD ιK K_ord K_ord ν =
        krUniformFiniteJet D hD ιK (min N_cut K_ord) K_ord ν := by
  have hfor_M : ∀ {M : ℕ}, min N_cut K_ord ≤ M →
      krUniformFiniteJet D hD ιK M K_ord ν =
        krUniformFiniteJet D hD ιK (min N_cut K_ord) K_ord ν := fun {M} hM ↦ by
    rw [krUniformFiniteJet_def, krUniformFiniteJet_def]
    refine sum_prime_pow_box_eq_of_vanish hM _ fun {p i} hp hi hout ↦ ?_
    have hτ_zero : ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hmem : τ ∈ cmInflatedSubgroup ιK := (mem_cmSet ιK τ).mp hτ
      have hsub := (div_prime_pow_lt_of_gt_min (hν_pos τ hmem) (hν_cut τ hmem) hp hi hout).2
      rw [hsub, Nat.cast_zero]
    rw [hτ_zero, mul_zero, mul_zero]
  exact ⟨hfor_M (min_le_left N_cut K_ord), hfor_M (min_le_right N_cut K_ord)⟩

/-- **Main Theorem (`KudlaRapoportMultiplicity`)**: prime-power cutoff stabilization of `jetAvg`
and `krUniformFiniteJet` at `K_ord` whenever `1 ≤ ν σ` and `K_ord ≤ N_cut * ν σ` on
`cmInflatedSubgroup ιK`. -/
theorem jetAvg_and_krUniformFiniteJet_cutoff_eq.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {K_ord N_cut : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (hν_cut : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν σ) :
    jetAvg ιK H_sub N_cut K_ord ν = jetAvg ιK H_sub K_ord K_ord ν ∧
      krUniformFiniteJet D hD ιK N_cut K_ord ν = krUniformFiniteJet D hD ιK K_ord K_ord ν := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hD_pos : 0 < D := Nat.pos_of_ne_zero _instNZ.out
  have hneg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  obtain ⟨hjet_N, hjet_K⟩ := jetAvg_eq_min_cutoff hneg ιK hH_sub hν_pos hν_cut
  obtain ⟨hkr_N, hkr_K⟩ := krUniformFiniteJet_eq_min_cutoff D hD ιK hν_pos hν_cut
  exact ⟨hjet_N.trans hjet_K.symm, hkr_N.trans hkr_K.symm⟩

end CutoffStabilization

/-! ### 3. Closed Ground Realizations and Cutoff-Threshold Sharpness on `CyclotomicField 12 ℚ` -/

section GroundStabilizationAndSharpness

private theorem div_sub_one_le_two_mul_div_sub_two (a d : ℕ) :
    a / d - 1 ≤ (2 * a) / d - 2 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hmul : 2 * (a / d) * d ≤ 2 * a := by
      calc 2 * (a / d) * d = 2 * (a / d * d) := by ring
        _ ≤ 2 * a := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self a d)
    have hdiv : 2 * (a / d) ≤ (2 * a) / d := (Nat.le_div_iff_mul_le hd_pos).mpr hmul
    omega

private theorem serreTate_double_scale_ge {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ) :
    frobeniusValuationSum ιK N_cut K_ord (fun _ ↦ 1) ≤
      frobeniusValuationSum ιK N_cut (2 * K_ord) (fun _ ↦ 2) := by
  rw [frobeniusValuationSum_def, frobeniusValuationSum_def]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
  have hc_nn : 0 ≤ (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr hp1))
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_) hc_nn
  exact Nat.cast_le.mpr (div_sub_one_le_two_mul_div_sub_two K_ord (p ^ i))

private theorem filter_range_two_prime_empty :
    (Finset.range 2).filter Nat.Prime = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro p hp hpr
  have hlt : p < 2 := Finset.mem_range.mp hp
  have hge : 2 ≤ p := hpr.two_le
  omega

private theorem krUniform_pos_three_ten_twenty
    {E : Type} [Field E] [NumberField E]
    (hD3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)))
    (ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E) :
    0 < krUniformFiniteJet 3 hD3 ιK 10 20 (fun _ ↦ 2) := by
  rw [krUniformFiniteJet_def]
  have h3_mem : 3 ∈ (Finset.range 11).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_three⟩
  have h1_mem : 1 ∈ Finset.Icc 1 10 := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
  refine Finset.sum_pos' (fun p hp ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (krQuadDensity_nonneg 3 hD3 (Finset.mem_filter.mp hp).2.one_le i)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))
    ⟨3, h3_mem, ?_⟩
  refine Finset.sum_pos' (fun i _ ↦
    mul_nonneg (krQuadDensity_nonneg 3 hD3 (by norm_num : 1 ≤ 3) i)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))
    ⟨1, h1_mem, ?_⟩
  have hdens : krQuadDensity 3 hD3 3 1 = Real.log (3 : ℝ) := by
    rw [krQuadDensity_def]
    dsimp only
    exact ite_eq_left dvd_rfl
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hsum_eq :
      ((cmSet ιK).card : ℝ)⁻¹ * ∑ _τ ∈ cmSet ιK, (((20 / 3 ^ 1 - 2 : ℕ)) : ℝ) = 4 := by
    have hnum : (((20 / 3 ^ 1 - 2 : ℕ)) : ℝ) = 4 := by norm_num
    rw [hnum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  rw [hdens, hsum_eq]
  exact mul_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- **Closed Ground Non-Vacuity & Sub-Order Stabilization of `jetAvg` on `CyclotomicField 12 ℚ`**:
at `(N_cut, K_ord, ν) = (10, 20, fun _ ↦ 2)` (`N_cut < K_ord`), all hypotheses of
`jetAvg_and_krUniformFiniteJet_cutoff_eq` hold jointly, `jetAvg` is strictly positive, and `N_cut =
  10` equals
`K_ord = 20`. -/
theorem twelve_jetAvg_pos_stabilize :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    ∃ ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E,
      0 < jetAvg ιK (cmInflatedSubgroup ιK) 10 20 (fun _ ↦ 2) ∧
        jetAvg ιK (cmInflatedSubgroup ιK) 10 20 (fun _ ↦ 2) =
          jetAvg ιK (cmInflatedSubgroup ιK) 20 20 (fun _ ↦ 2) := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  obtain ⟨_, _, hD3, _, hdiscr3⟩ := quadNeg3_discr_props
  obtain ⟨ιK, _, hpos5⟩ := twelve_jet_pos
  have hneg : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [hdiscr3]
    norm_num
  have h5_le_10 :
      jetAvg ιK (cmInflatedSubgroup ιK) 5 10 (fun _ ↦ 1) ≤
        jetAvg ιK (cmInflatedSubgroup ιK) 5 20 (fun _ ↦ 2) := by
    rw [jetAvg_const hneg ιK le_rfl 5 10 1 (fun _ _ ↦ rfl),
      jetAvg_const hneg ιK le_rfl 5 20 2 (fun _ _ ↦ rfl)]
    exact serreTate_double_scale_ge ιK 5 10
  have hmono :
      jetAvg ιK (cmInflatedSubgroup ιK) 5 20 (fun _ ↦ 2) ≤
        jetAvg ιK (cmInflatedSubgroup ιK) 10 20 (fun _ ↦ 2) :=
    jetAvg_mono_cut ιK (cmInflatedSubgroup ιK) (by norm_num : 5 ≤ 10) 20 (fun _ ↦ 2)
  have hstab := (jetAvg_and_krUniformFiniteJet_cutoff_eq hD3 hdiscr3 ιK le_rfl
    (K_ord := 20) (N_cut := 10) (ν := fun _ ↦ 2)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)).1
  exact ⟨ιK, lt_of_lt_of_le hpos5 (h5_le_10.trans hmono), hstab⟩

/-- **Closed Ground Non-Vacuity & Sub-Order Stabilization of `krUniformFiniteJet` on
`CyclotomicField 12 ℚ`**: at `(N_cut, K_ord, ν) = (10, 20, fun _ ↦ 2)` (`N_cut < K_ord`),
`krUniformFiniteJet` is strictly positive and `N_cut = 10` equals `K_ord = 20`. -/
theorem twelve_krUniform_pos_stabilize :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let hD3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)) :=
      quadNeg3_discr_props.2.2.1
    ∃ ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E,
      0 < krUniformFiniteJet 3 hD3 ιK 10 20 (fun _ ↦ 2) ∧
        krUniformFiniteJet 3 hD3 ιK 10 20 (fun _ ↦ 2) =
          krUniformFiniteJet 3 hD3 ιK 20 20 (fun _ ↦ 2) := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  let hD3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)) :=
    quadNeg3_discr_props.2.2.1
  have hdiscr3 : NumberField.discr _root_.UnitaryShimura.QuadNeg3 = -((3 : ℕ) : ℤ) :=
    quadNeg3_discr_props.2.2.2.2
  obtain ⟨ιK, _, _⟩ := twelve_jet_pos
  have hstab := (jetAvg_and_krUniformFiniteJet_cutoff_eq hD3 hdiscr3 ιK le_rfl
    (K_ord := 20) (N_cut := 10) (ν := fun _ ↦ 2)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)).2
  exact ⟨ιK, krUniform_pos_three_ten_twenty hD3 ιK, hstab⟩

/-- **Sharpness of the Cutoff Hypothesis `K_ord ≤ N_cut * ν σ`**: on
`QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ`, keeping `1 ≤ N_cut` (`N_cut = 1`) and `1 ≤ ν σ` (`ν = 2`)
while violating `K_ord ≤ N_cut * ν σ` at `K_ord = 20` causes both `jetAvg` and
`krUniformFiniteJet` to fail stabilization simultaneously. -/
theorem twelve_cutoff_sharpness_ne :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    let hD3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)) :=
      quadNeg3_discr_props.2.2.1
    ∃ ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E,
      jetAvg ιK (cmInflatedSubgroup ιK) 1 20 (fun _ ↦ 2) ≠
          jetAvg ιK (cmInflatedSubgroup ιK) 20 20 (fun _ ↦ 2) ∧
        krUniformFiniteJet 3 hD3 ιK 1 20 (fun _ ↦ 2) ≠
          krUniformFiniteJet 3 hD3 ιK 20 20 (fun _ ↦ 2) := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  let hD3 : Int.IsFundamentalDiscr (-((3 : ℕ) : ℤ)) :=
    quadNeg3_discr_props.2.2.1
  obtain ⟨_, _, _, _, hdiscr3⟩ := quadNeg3_discr_props
  obtain ⟨ιK, _, hpos5⟩ := twelve_jet_pos
  have hneg : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [hdiscr3]
    norm_num
  have hjet_zero : jetAvg ιK (cmInflatedSubgroup ιK) 1 20 (fun _ ↦ 2) = 0 := by
    rw [jetAvg_const hneg ιK le_rfl 1 20 2 (fun _ _ ↦ rfl), frobeniusValuationSum_def]
    change ∑ p ∈ (Finset.range 2).filter Nat.Prime, _ = 0
    rw [filter_range_two_prime_empty, Finset.sum_empty]
  have hkr_zero : krUniformFiniteJet 3 hD3 ιK 1 20 (fun _ ↦ 2) = 0 := by
    rw [krUniformFiniteJet_def]
    change ∑ p ∈ (Finset.range 2).filter Nat.Prime, _ = 0
    rw [filter_range_two_prime_empty, Finset.sum_empty]
  have hjet_pos20 : 0 < jetAvg ιK (cmInflatedSubgroup ιK) 20 20 (fun _ ↦ 2) := by
    have h5_le_10 :
        jetAvg ιK (cmInflatedSubgroup ιK) 5 10 (fun _ ↦ 1) ≤
          jetAvg ιK (cmInflatedSubgroup ιK) 5 20 (fun _ ↦ 2) := by
      rw [jetAvg_const hneg ιK le_rfl 5 10 1 (fun _ _ ↦ rfl),
        jetAvg_const hneg ιK le_rfl 5 20 2 (fun _ _ ↦ rfl)]
      exact serreTate_double_scale_ge ιK 5 10
    have hmono :
        jetAvg ιK (cmInflatedSubgroup ιK) 5 20 (fun _ ↦ 2) ≤
          jetAvg ιK (cmInflatedSubgroup ιK) 20 20 (fun _ ↦ 2) :=
      jetAvg_mono_cut ιK (cmInflatedSubgroup ιK) (by norm_num : 5 ≤ 20) 20 (fun _ ↦ 2)
    exact lt_of_lt_of_le hpos5 (h5_le_10.trans hmono)
  have hkr_pos20 : 0 < krUniformFiniteJet 3 hD3 ιK 20 20 (fun _ ↦ 2) := by
    have hpos10 := krUniform_pos_three_ten_twenty hD3 ιK
    have hmono := krUniformFiniteJet_mono_cut 3 hD3 ιK (by norm_num : 10 ≤ 20) 20 (fun _ ↦ 2)
    exact lt_of_lt_of_le hpos10 hmono
  refine ⟨ιK, ?_, ?_⟩
  · rw [hjet_zero]
    exact hjet_pos20.ne
  · rw [hkr_zero]
    exact hkr_pos20.ne

end GroundStabilizationAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
