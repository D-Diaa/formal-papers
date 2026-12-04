module

public import Mathlib.Analysis.Complex.IntegerCompl
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Partial-Fraction Expansion and Horizontal-Line Bounds for $\pi \cot(\pi z)$

This module develops the paired partial-fraction series
$$\sum_{m \in \mathbb{Z} \setminus \{0\}} \left(\frac{1}{z - m} + \frac{1}{m}\right)
  = \pi \cot(\pi z) - \frac{1}{z}$$
together with its digamma series bridges, exponential representations, absolute and locally
uniform convergence on $\mathbb{C} \setminus \mathbb{Z}$, uniform horizontal-line bounds for the
sum, and linear-growth horizontal-line bounds for the sum of absolute values via Cauchy–Schwarz
against the shifted lattice $L^2$ sum $\sum_{m \in \mathbb{Z}} \|z - m\|^{-2}$.

## Main declarations

* `TauCeti.LFunctions.cotPartialFracTerm`: paired partial-fraction summand
  $(z - m)^{-1} + m^{-1}$ for $m \ne 0$ and $0$ for $m = 0$, with basic API
  `cotPartialFracTerm_def`, `cotPartialFracTerm_zero`, `cotPartialFracTerm_of_ne_zero`, and
  `cotPartialFracTerm_eq_div`.
* `TauCeti.LFunctions.digamma_one_sub_eq_tsum`, `TauCeti.LFunctions.digamma_add_one_eq_tsum`,
  `TauCeti.LFunctions.digamma_one_sub_sub_digamma_sub_inv`: Gauss series expansions for
  $\psi(1 - z)$ and $\psi(z + 1)$ over $\mathbb{N}_+$ and reflection bridge to
  $\pi \cot(\pi z) - z^{-1}$.
* `TauCeti.LFunctions.pi_mul_cot_pi_mul_eq_add_div_exp_sub_one`,
  `TauCeti.LFunctions.pi_mul_cot_pi_mul_eq_add_div_exp_sub_one_of_mem_integerComplement`,
  `TauCeti.LFunctions.two_pi_I_div_one_sub_exp_eq`: exponential representations of
  $\pi \cot(\pi z)$ and $2\pi i / (1 - e^{2\pi i z})$.
* `TauCeti.LFunctions.summable_norm_cotPartialFracTerm`,
  `TauCeti.LFunctions.summable_cotPartialFracTerm`,
  `TauCeti.LFunctions.hasSum_cotPartialFracTerm`,
  `TauCeti.LFunctions.tsum_cotPartialFracTerm_eq_exp`,
  `TauCeti.LFunctions.hasSumLocallyUniformlyOn_cotPartialFracTerm`: absolute convergence,
  evaluation on $\mathbb{C} \setminus \mathbb{Z}$, and locally uniform convergence on
  $\mathbb{C} \setminus \mathbb{Z}$.
* `TauCeti.LFunctions.norm_tsum_cotPartialFracTerm_le`,
  `TauCeti.LFunctions.exists_bound_norm_tsum_cotPartialFracTerm`: uniform horizontal-line bounds
  for $\sum_{m \in \mathbb{Z}} \mathrm{cotPartialFracTerm}(z, m)$ on $\mathrm{Im}(z) = a \ne 0$.
* `TauCeti.LFunctions.summable_inv_norm_sub_intCast_sq`,
  `TauCeti.LFunctions.tsum_inv_norm_sub_intCast_sq_periodic`,
  `TauCeti.LFunctions.tsum_inv_norm_sub_intCast_sq_le`,
  `TauCeti.LFunctions.tsum_norm_cotPartialFracTerm_le_cauchy_schwarz`,
  `TauCeti.LFunctions.tsum_norm_cotPartialFracTerm_le_mul_norm`,
  `TauCeti.LFunctions.exists_linear_bound_tsum_norm_cotPartialFracTerm`: shifted lattice $L^2$
  sum estimates, Cauchy–Schwarz bound, and linear horizontal-line growth of the sum of norms.
-/

public section

open Filter Set Topology

namespace TauCeti.LFunctions

/-! ### Paired partial-fraction summand -/

/-- The `m`-th paired partial-fraction term `(z - m)⁻¹ + m⁻¹` for `m ≠ 0`, and `0` for `m = 0`. -/
noncomputable def cotPartialFracTerm (z : ℂ) (m : ℤ) : ℂ :=
  if m = 0 then 0 else (z - (m : ℂ))⁻¹ + ((m : ℂ))⁻¹

/-- Definitional unfolding of `cotPartialFracTerm`. -/
theorem cotPartialFracTerm_def (z : ℂ) (m : ℤ) :
    cotPartialFracTerm z m = if m = 0 then 0 else (z - (m : ℂ))⁻¹ + ((m : ℂ))⁻¹ := by
  rfl

@[simp]
theorem cotPartialFracTerm_zero (z : ℂ) : cotPartialFracTerm z 0 = 0 := by
  simp [cotPartialFracTerm]

@[simp]
theorem cotPartialFracTerm_of_ne_zero (z : ℂ) {m : ℤ} (hm : m ≠ 0) :
    cotPartialFracTerm z m = (z - (m : ℂ))⁻¹ + ((m : ℂ))⁻¹ := by
  simp [cotPartialFracTerm, hm]

/-- For nonzero `m` and `z ≠ m`, the paired partial-fraction term combines to
`z / ((z - m) * m)`. -/
theorem cotPartialFracTerm_eq_div {z : ℂ} {m : ℤ} (hm : m ≠ 0) (hzm : z ≠ (m : ℂ)) :
    cotPartialFracTerm z m = z / ((z - (m : ℂ)) * (m : ℂ)) := by
  rw [cotPartialFracTerm_of_ne_zero z hm]
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hsub : z - (m : ℂ) ≠ 0 := sub_ne_zero.mpr hzm
  field_simp
  ring

/-! ### Internal lattice and Cauchy–Schwarz helpers -/

private lemma tsum_pnat_inv_sq : ∑' n : ℕ+, (((n : ℕ) : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 6 := by
  have h := tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (by simp)
  simpa only [one_div] using h.trans hasSum_zeta_two.tsum_eq

private lemma summable_pnat_inv_sq : Summable (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using hasSum_zeta_two.summable
  exact hnat.comp_injective PNat.coe_injective

private lemma summable_inv_intCast_sq : Summable (fun m : ℤ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using hasSum_zeta_two.summable
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast] using hnat
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat

private lemma tsum_inv_intCast_sq : ∑' m : ℤ, ((m : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 3 := by
  have heven : Function.Even (fun m : ℤ ↦ ((m : ℝ) ^ 2)⁻¹) := fun m ↦ by simp
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven summable_inv_intCast_sq]
  have hpnat : (∑' n : ℕ+, (((n : ℤ) : ℝ) ^ 2)⁻¹) = Real.pi ^ 2 / 6 := by
    simpa using tsum_pnat_inv_sq
  rw [hpnat]
  norm_num
  ring

private lemma cofinite_int_abs_ge (B : ℝ) :
    ∀ᶠ m : ℤ in cofinite, B ≤ |(m : ℝ)| := by
  let N : ℤ := ⌈max B 0⌉₊ + 1
  have hfin : (Set.Icc (-N) N : Set ℤ).Finite := Set.finite_Icc (-N) N
  have hmem : (Set.Icc (-N) N : Set ℤ)ᶜ ∈ cofinite :=
    mem_cofinite.mpr (by simpa only [compl_compl] using hfin)
  filter_upwards [hmem] with m hm
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hm
  have hN : B ≤ (N : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (N : ℝ) = (⌈max B 0⌉₊ : ℝ) + 1 := by push_cast [N]; rfl
    linarith
  rcases hm with hlt | hgt
  · have hlt' : (m : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
    have habs : (N : ℝ) < |(m : ℝ)| := by
      rw [abs_of_neg (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])]
      linarith
    linarith
  · have hgt' : (N : ℝ) < (m : ℝ) := by exact_mod_cast hgt
    have habs : (N : ℝ) < |(m : ℝ)| := by
      rw [abs_of_pos (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])]
      exact hgt'
    linarith

private lemma norm_cotPartialFracTerm_le_of_le_abs {z : ℂ} {R : ℝ} {m : ℤ}
    (hz : ‖z‖ ≤ R) (hm : 2 * R + 1 ≤ |(m : ℝ)|) :
    ‖cotPartialFracTerm z m‖ ≤ (2 * R) * ((m : ℝ) ^ 2)⁻¹ := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hmpos : (0 : ℝ) < |(m : ℝ)| := by linarith
  have hm0 : m ≠ 0 := by
    intro h
    simp [h] at hmpos
  have hhalf : |(m : ℝ)| / 2 ≤ ‖z - (m : ℂ)‖ := by
    have htri : ‖(m : ℂ)‖ - ‖z‖ ≤ ‖(m : ℂ) - z‖ := norm_sub_norm_le (m : ℂ) z
    rw [norm_sub_rev, Complex.norm_intCast] at htri
    linarith
  have hsubpos : 0 < ‖z - (m : ℂ)‖ := by linarith
  have hzm : z ≠ (m : ℂ) := sub_ne_zero.mp (norm_pos_iff.mp hsubpos)
  rw [cotPartialFracTerm_eq_div hm0 hzm, norm_div, norm_mul, Complex.norm_intCast]
  have hden : 0 < ‖z - (m : ℂ)‖ * |(m : ℝ)| := mul_pos hsubpos hmpos
  have hsq : |(m : ℝ)| ^ 2 = (m : ℝ) ^ 2 := sq_abs (m : ℝ)
  have hsqpos : 0 < (m : ℝ) ^ 2 := by rw [← hsq]; positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hden hsqpos]
  have hprod : (m : ℝ) ^ 2 / 2 ≤ ‖z - (m : ℂ)‖ * |(m : ℝ)| := by
    rw [← hsq]
    nlinarith [mul_le_mul_of_nonneg_right hhalf hmpos.le]
  nlinarith [mul_le_mul_of_nonneg_left hprod hR, mul_le_mul_of_nonneg_right hz hsqpos.le]

private lemma mem_integerComplement_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, rfl⟩
  exact hz (Complex.intCast_im n)

private lemma exp_two_pi_I_mul_ne_one_of_mem_integerComplement {z : ℂ}
    (hz : z ∈ Complex.integerComplement) :
    Complex.exp (2 * Real.pi * Complex.I * z) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hfac : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hzn : (n : ℂ) = z := by
    apply mul_left_cancel₀ hfac
    linear_combination -hn
  exact hz ⟨n, hzn⟩

private lemma tsum_mul_le_sqrt_mul_sqrt {u v : ℤ → ℝ}
    (hu0 : ∀ m, 0 ≤ u m) (hv0 : ∀ m, 0 ≤ v m)
    (hu2 : Summable (fun m ↦ u m ^ 2)) (hv2 : Summable (fun m ↦ v m ^ 2)) :
    ∑' m : ℤ, u m * v m ≤
      Real.sqrt (∑' m : ℤ, u m ^ 2) * Real.sqrt (∑' m : ℤ, v m ^ 2) := by
  have huv : Summable (fun m ↦ u m * v m) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hu0 m) (hv0 m)) (fun m ↦ ?_)
      ((hu2.add hv2).mul_right (1 / 2 : ℝ))
    nlinarith [sq_nonneg (u m - v m)]
  refine le_of_tendsto huv.hasSum (Eventually.of_forall fun s ↦ ?_)
  have hcs : (∑ m ∈ s, u m * v m) ^ 2 ≤
      (∑ m ∈ s, u m ^ 2) * (∑ m ∈ s, v m ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s u v
  have h1 : ∑ m ∈ s, u m ^ 2 ≤ ∑' m : ℤ, u m ^ 2 :=
    hu2.sum_le_tsum s (fun m _ ↦ sq_nonneg (u m))
  have h2 : ∑ m ∈ s, v m ^ 2 ≤ ∑' m : ℤ, v m ^ 2 :=
    hv2.sum_le_tsum s (fun m _ ↦ sq_nonneg (v m))
  have hbound : (∑ m ∈ s, u m * v m) ^ 2 ≤
      (∑' m : ℤ, u m ^ 2) * (∑' m : ℤ, v m ^ 2) :=
    hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
      (tsum_nonneg fun m ↦ sq_nonneg _))
  rw [← Real.sqrt_mul (tsum_nonneg fun m ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hbound

/-! ### Digamma series bridges -/

/-- Gauss series expansion of `Complex.digamma (1 - z)` indexed over `ℕ+`, valid whenever `z` is
not a positive integer. -/
theorem digamma_one_sub_eq_tsum {z : ℂ} (hz : ∀ m : ℕ+, z ≠ (m : ℂ)) :
    Complex.digamma (1 - z) =
      -(Real.eulerMascheroniConstant : ℂ) + ∑' m : ℕ+, ((z - (m : ℂ))⁻¹ + ((m : ℂ))⁻¹) := by
  have hs : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := by
    intro n hn
    exact hz ⟨n + 1, Nat.succ_pos n⟩
      (by simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination -hn)
  rw [Complex.digamma_eq_gaussSeries hs,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (z - (n : ℂ))⁻¹ + ((n : ℂ))⁻¹)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hne : (1 : ℂ) - z + (n : ℂ) = -(z - (((n + 1 : ℕ) : ℂ))) := by push_cast; ring
  simp only [one_div, hne, inv_neg, sub_neg_eq_add, Nat.cast_add, Nat.cast_one]
  ring

/-- Gauss series expansion of `Complex.digamma (z + 1)` indexed over `ℕ+`, valid whenever `z` is
not a negative integer. -/
theorem digamma_add_one_eq_tsum {z : ℂ} (hz : ∀ m : ℕ+, z ≠ -(m : ℂ)) :
    Complex.digamma (z + 1) =
      -(Real.eulerMascheroniConstant : ℂ) -
        ∑' m : ℕ+, (((-(m : ℤ) : ℂ))⁻¹ + (z - (-(m : ℤ) : ℂ))⁻¹) := by
  have hs : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := by
    intro n hn
    exact hz ⟨n + 1, Nat.succ_pos n⟩
      (by simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination hn)
  rw [Complex.digamma_eq_gaussSeries hs, sub_eq_add_neg, ← tsum_neg,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ -(((-(n : ℤ) : ℂ))⁻¹ + (z - (-(n : ℤ) : ℂ))⁻¹))]
  congr 1
  refine tsum_congr fun n ↦ ?_
  push_cast
  simp only [one_div, inv_neg, sub_neg_eq_add]
  have h1 : z + 1 + (n : ℂ) = z + ((n : ℂ) + 1) := by ring
  rw [h1]
  ring

/-- Reflection bridge relating `digamma (1 - z) - digamma z - z⁻¹` to `π * cot (π * z) - z⁻¹`
away from the integers. -/
theorem digamma_one_sub_sub_digamma_sub_inv {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma (1 - z) - Complex.digamma z - z⁻¹ =
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - z⁻¹ := by
  rw [Complex.digamma_one_sub fun n h ↦ hz ⟨n, h.symm⟩]
  ring

/-! ### Exponential representations of `π * cot (π * z)` -/

/-- Exponential form of `π * cot (π * z)` away from the solutions of `exp (2 * π * I * z) = 1`. -/
theorem pi_mul_cot_pi_mul_eq_add_div_exp_sub_one {z : ℂ}
    (hz : Complex.exp (2 * Real.pi * Complex.I * z) ≠ 1) :
    (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) =
      (Real.pi : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1) := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * z) with hq
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hz
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [Complex.cot_pi_eq_exp_ratio, ← hq]
  field_simp [hq1, h1q, Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exponential form of `π * cot (π * z)` for `z ∈ Complex.integerComplement`. -/
theorem pi_mul_cot_pi_mul_eq_add_div_exp_sub_one_of_mem_integerComplement {z : ℂ}
    (hz : z ∈ Complex.integerComplement) :
    (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) =
      (Real.pi : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1) :=
  pi_mul_cot_pi_mul_eq_add_div_exp_sub_one
    (exp_two_pi_I_mul_ne_one_of_mem_integerComplement hz)

/-! ### Absolute and locally uniform convergence -/

/-- The norms of the paired partial-fraction terms are summable over `ℤ` for every `z : ℂ`. -/
theorem summable_norm_cotPartialFracTerm (z : ℂ) :
    Summable (fun m : ℤ ↦ ‖cotPartialFracTerm z m‖) := by
  refine Summable.of_norm_bounded_eventually (summable_inv_intCast_sq.mul_left (2 * ‖z‖)) ?_
  filter_upwards [cofinite_int_abs_ge (2 * ‖z‖ + 1)] with m hm
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_cotPartialFracTerm_le_of_le_abs le_rfl hm

/-- The paired partial-fraction series is summable over `ℤ` for every `z : ℂ`. -/
theorem summable_cotPartialFracTerm (z : ℂ) : Summable (cotPartialFracTerm z) :=
  (summable_norm_cotPartialFracTerm z).of_norm

/-- The paired partial-fraction series sums to `π * cot (π * z) - z⁻¹` away from the integers. -/
theorem hasSum_cotPartialFracTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (cotPartialFracTerm z) ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - z⁻¹) := by
  have hfull := TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hz
  have hzero : HasSum (fun m : ℤ ↦ if m = 0 then z⁻¹ else (0 : ℂ)) z⁻¹ := hasSum_ite_eq 0 z⁻¹
  refine (hfull.sub hzero).congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm, one_div]

/-- Exponential formula for `∑' m : ℤ, cotPartialFracTerm z m` on `Complex.integerComplement`. -/
theorem tsum_cotPartialFracTerm_eq_exp {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    ∑' m : ℤ, cotPartialFracTerm z m =
      (Real.pi : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1) - z⁻¹ := by
  rw [(hasSum_cotPartialFracTerm hz).tsum_eq,
    pi_mul_cot_pi_mul_eq_add_div_exp_sub_one_of_mem_integerComplement hz]

/-- Representation of `2 * π * I / (1 - exp (2 * π * I * z))` in terms of the paired
partial-fraction sum on `Complex.integerComplement`. -/
theorem two_pi_I_div_one_sub_exp_eq {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    2 * (Real.pi : ℂ) * Complex.I / (1 - Complex.exp (2 * Real.pi * Complex.I * z)) =
      (Real.pi : ℂ) * Complex.I - z⁻¹ - ∑' m : ℤ, cotPartialFracTerm z m := by
  rw [tsum_cotPartialFracTerm_eq_exp hz]
  have hneg : (1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * z) =
      -(Complex.exp (2 * Real.pi * Complex.I * z) - 1) := by ring
  rw [hneg, div_neg]
  ring

/-- The paired partial-fraction series converges locally uniformly on `Complex.integerComplement`
to `z ↦ π * cot (π * z) - z⁻¹`. -/
theorem hasSumLocallyUniformlyOn_cotPartialFracTerm :
    HasSumLocallyUniformlyOn (fun m z ↦ cotPartialFracTerm z m)
      (fun z ↦ (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - z⁻¹)
      Complex.integerComplement := by
  refine hasSumLocallyUniformlyOn_of_forall_compact Complex.isOpen_compl_range_intCast ?_
  intro K hKU hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let M : ℝ := max R 0
  have hsum : HasSumUniformlyOn (fun m z ↦ cotPartialFracTerm z m)
      (fun z ↦ ∑' m : ℤ, cotPartialFracTerm z m) K := by
    refine HasSumUniformlyOn.of_norm_le_summable_eventually
      (summable_inv_intCast_sq.mul_left (2 * M)) ?_
    filter_upwards [cofinite_int_abs_ge (2 * M + 1)] with m hm z hz
    exact norm_cotPartialFracTerm_le_of_le_abs ((hR z hz).trans (le_max_left R 0)) hm
  exact hsum.congr_right fun z hz ↦ (hasSum_cotPartialFracTerm (hKU hz)).tsum_eq

/-! ### Horizontal-line uniform bounds -/

/-- Explicit horizontal-line bound for `‖∑' m : ℤ, cotPartialFracTerm (σ + a * I) m‖` when
`a ≠ 0`. -/
theorem norm_tsum_cotPartialFracTerm_le {a : ℝ} (ha : a ≠ 0) (σ : ℝ) :
    ‖∑' m : ℤ, cotPartialFracTerm ((σ : ℂ) + (a : ℂ) * Complex.I) m‖ ≤
      Real.pi + 2 * Real.pi / |Real.exp (-2 * Real.pi * a) - 1| + |a|⁻¹ := by
  set z : ℂ := (σ : ℂ) + (a : ℂ) * Complex.I
  have hzim : z.im = a := by simp [z]
  have hz : z ∈ Complex.integerComplement := mem_integerComplement_of_im_ne_zero (by simpa [hzim])
  rw [tsum_cotPartialFracTerm_eq_exp hz]
  have h1 : ‖(Real.pi : ℂ) * Complex.I‖ = Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have h2num : ‖(2 * (Real.pi : ℂ) * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-2 * Real.pi * a) := by
    rw [Complex.norm_exp]
    congr 1
    simp [z]
  have hden_pos : 0 < |Real.exp (-2 * Real.pi * a) - 1| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ ha ?_)
    have hzero : -2 * Real.pi * a = 0 := Real.exp_injective (by simpa using heq)
    rcases mul_eq_zero.mp hzero with h' | ha0
    · exfalso; linarith [Real.pi_pos]
    · exact ha0
  have hden_le : |Real.exp (-2 * Real.pi * a) - 1| ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
    have hrev := abs_norm_sub_norm_le (Complex.exp (2 * Real.pi * Complex.I * z)) (1 : ℂ)
    simpa only [hexp_norm, norm_one] using hrev
  have h2 : ‖2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1)‖ ≤
      2 * Real.pi / |Real.exp (-2 * Real.pi * a) - 1| := by
    rw [norm_div, h2num]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have h3 : ‖z⁻¹‖ ≤ |a|⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr ha) (hzim ▸ Complex.abs_im_le_norm z)
  have htri : ‖(Real.pi : ℂ) * Complex.I +
      2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1)‖ ≤
      ‖(Real.pi : ℂ) * Complex.I‖ +
        ‖2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1)‖ :=
    norm_add_le _ _
  calc
    ‖(Real.pi : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1) - z⁻¹‖
      ≤ ‖(Real.pi : ℂ) * Complex.I +
          2 * (Real.pi : ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1)‖ +
          ‖z⁻¹‖ := norm_sub_le _ _
    _ ≤ Real.pi + 2 * Real.pi / |Real.exp (-2 * Real.pi * a) - 1| + |a|⁻¹ := by
      linarith

/-- For every nonzero `a : ℝ`, the paired partial-fraction sum is uniformly bounded on the
horizontal line `Im z = a`. -/
theorem exists_bound_norm_tsum_cotPartialFracTerm {a : ℝ} (ha : a ≠ 0) :
    ∃ C > (0 : ℝ), ∀ σ : ℝ,
      ‖∑' m : ℤ, cotPartialFracTerm ((σ : ℂ) + (a : ℂ) * Complex.I) m‖ ≤ C := by
  refine ⟨Real.pi + 2 * Real.pi / |Real.exp (-2 * Real.pi * a) - 1| + |a|⁻¹, ?_,
    norm_tsum_cotPartialFracTerm_le ha⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : 0 ≤ 2 * Real.pi / |Real.exp (-2 * Real.pi * a) - 1| := by positivity
  have h3 : 0 ≤ |a|⁻¹ := by positivity
  linarith

/-! ### Shifted lattice `L²` sum, Cauchy–Schwarz bound, and linear growth -/

/-- The shifted lattice `L²` series `∑' m : ℤ, (‖z - m‖ ^ 2)⁻¹` is summable for every `z : ℂ`. -/
theorem summable_inv_norm_sub_intCast_sq (z : ℂ) :
    Summable (fun m : ℤ ↦ (‖z - (m : ℂ)‖ ^ 2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually (summable_inv_intCast_sq.mul_left 4) ?_
  filter_upwards [cofinite_int_abs_ge (2 * ‖z‖ + 1)] with m hm
  rw [Real.norm_of_nonneg (by positivity)]
  have hmpos : (0 : ℝ) < |(m : ℝ)| := by linarith [norm_nonneg z]
  have hhalf : |(m : ℝ)| / 2 ≤ ‖z - (m : ℂ)‖ := by
    have htri : ‖(m : ℂ)‖ - ‖z‖ ≤ ‖(m : ℂ) - z‖ := norm_sub_norm_le (m : ℂ) z
    rw [norm_sub_rev, Complex.norm_intCast] at htri
    linarith
  have hsq : (m : ℝ) ^ 2 / 4 ≤ ‖z - (m : ℂ)‖ ^ 2 := by
    have h1 : (|(m : ℝ)| / 2) ^ 2 ≤ ‖z - (m : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    rw [div_pow, sq_abs] at h1
    linarith
  have hpos : 0 < (m : ℝ) ^ 2 / 4 := by
    have : 0 < |(m : ℝ)| ^ 2 := sq_pos_of_pos hmpos
    rw [sq_abs] at this
    linarith
  have hinv : (‖z - (m : ℂ)‖ ^ 2)⁻¹ ≤ ((m : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ hpos hsq
  rwa [inv_div, div_eq_mul_inv] at hinv

/-- The shifted lattice `L²` sum `∑' m : ℤ, (‖z - m‖ ^ 2)⁻¹` is `1`-periodic in `z`. -/
theorem tsum_inv_norm_sub_intCast_sq_periodic (z : ℂ) :
    ∑' m : ℤ, (‖(z + 1) - (m : ℂ)‖ ^ 2)⁻¹ = ∑' m : ℤ, (‖z - (m : ℂ)‖ ^ 2)⁻¹ := by
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ ↦ (‖(z + 1) - (m : ℂ)‖ ^ 2)⁻¹)]
  refine tsum_congr fun m ↦ ?_
  have h : z + 1 - ((m + 1 : ℤ) : ℂ) = z - (m : ℂ) := by push_cast; ring
  simp only [Equiv.coe_addRight, h]

private lemma tsum_inv_sq_add_sq_le {a t : ℝ} (ha : a ≠ 0) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' m : ℤ, ((t - (m : ℝ)) ^ 2 + a ^ 2)⁻¹ ≤ 2 / a ^ 2 + Real.pi ^ 2 / 3 := by
  let f : ℤ → ℝ := fun m ↦ ((t - (m : ℝ)) ^ 2 + a ^ 2)⁻¹
  have hf_sum : Summable f := by
    refine (summable_inv_norm_sub_intCast_sq ((t : ℂ) + (a : ℂ) * Complex.I)).congr fun m ↦ ?_
    have hre : (((t : ℂ) + (a : ℂ) * Complex.I) - (m : ℂ)).re = t - (m : ℝ) := by simp
    have him : (((t : ℂ) + (a : ℂ) * Complex.I) - (m : ℂ)).im = a := by simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq]
  have hsplit_int := summable_int_iff_summable_nat_and_neg.mp hf_sum
  have hf_nat : Summable (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr hsplit_int.1
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hf0 : f 0 ≤ (a ^ 2)⁻¹ :=
    inv_anti₀ ha2 (by simp only [Int.cast_zero, sub_zero]; nlinarith [sq_nonneg t])
  have hf1 : f 1 ≤ (a ^ 2)⁻¹ :=
    inv_anti₀ ha2 (by simp only [Int.cast_one]; nlinarith [sq_nonneg (t - 1)])
  have hpos_tail : ∑' n : ℕ, f ((n + 2 : ℕ) : ℤ) ≤ Real.pi ^ 2 / 6 := by
    have hle : ∀ n : ℕ, f ((n + 2 : ℕ) : ℤ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro n
      have hsub : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) - t := by push_cast; linarith
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (t - ((n + 2 : ℕ) : ℝ)) ^ 2 + a ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hsub 2
        nlinarith [sq_nonneg a]
      simpa only [f, Int.cast_natCast] using inv_anti₀ (by positivity) hsq
    have hsum_rhs : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (by simpa only [one_div] using hasSum_zeta_two.summable)
    have htsum_rhs : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 6 := by
      rw [← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)]
      exact tsum_pnat_inv_sq
    exact (((summable_nat_add_iff 1).mpr hf_nat).tsum_le_tsum hle hsum_rhs).trans_eq htsum_rhs
  have hneg_tail : ∑' n : ℕ+, f (-(n : ℤ)) ≤ Real.pi ^ 2 / 6 := by
    have hle : ∀ n : ℕ+, f (-(n : ℤ)) ≤ (((n : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro n
      have hnpos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
      have hsq : ((n : ℕ) : ℝ) ^ 2 ≤ (t - (-(n : ℤ) : ℝ)) ^ 2 + a ^ 2 := by
        have h1 : ((n : ℕ) : ℝ) ≤ t + ((n : ℕ) : ℝ) := by linarith
        have h2 : ((n : ℕ) : ℝ) ^ 2 ≤ (t + ((n : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hnpos.le h1 2
        have h3 : t - (-(n : ℤ) : ℝ) = t + ((n : ℕ) : ℝ) := by push_cast; ring
        rw [h3]
        nlinarith [sq_nonneg a]
      simpa only [f, Int.cast_neg, Int.cast_natCast] using inv_anti₀ (sq_pos_of_pos hnpos) hsq
    have hsum_lhs : Summable (fun n : ℕ+ ↦ f (-(n : ℤ))) :=
      hsplit_int.2.comp_injective PNat.coe_injective
    exact (hsum_lhs.tsum_le_tsum hle summable_pnat_inv_sq).trans_eq tsum_pnat_inv_sq
  have hsplit_pos : ∑' n : ℕ+, f (n : ℤ) = f 1 + ∑' n : ℕ, f ((n + 2 : ℕ) : ℤ) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))]
    simpa only [Nat.zero_add, Nat.cast_one] using hf_nat.tsum_eq_zero_add
  have hsplit : ∑' m : ℤ, f m = f 0 + ∑' n : ℕ+, f (n : ℤ) + ∑' n : ℕ+, f (-(n : ℤ)) :=
    tsum_int_eq_zero_add_tsum_pnat hf_sum
  change ∑' m : ℤ, f m ≤ 2 / a ^ 2 + Real.pi ^ 2 / 3
  rw [hsplit, hsplit_pos, div_eq_mul_inv]
  linarith

/-- Uniform horizontal-line upper bound `2 / a² + π² / 3` for the shifted lattice `L²` sum on
`Im z = a ≠ 0`. -/
theorem tsum_inv_norm_sub_intCast_sq_le {a : ℝ} (ha : a ≠ 0) (σ : ℝ) :
    ∑' m : ℤ, (‖((σ : ℂ) + (a : ℂ) * Complex.I) - (m : ℂ)‖ ^ 2)⁻¹ ≤
      2 / a ^ 2 + Real.pi ^ 2 / 3 := by
  let k : ℤ := ⌊σ⌋
  let t : ℝ := Int.fract σ
  have ht_eq : σ - (k : ℝ) = t := Int.self_sub_floor σ
  have hshift : ∑' m : ℤ, (‖((σ : ℂ) + (a : ℂ) * Complex.I) - (m : ℂ)‖ ^ 2)⁻¹ =
      ∑' m : ℤ, ((t - (m : ℝ)) ^ 2 + a ^ 2)⁻¹ := by
    rw [← (Equiv.addRight k).tsum_eq
      (fun m : ℤ ↦ (‖((σ : ℂ) + (a : ℂ) * Complex.I) - (m : ℂ)‖ ^ 2)⁻¹)]
    refine tsum_congr fun m ↦ ?_
    have hre : (((σ : ℂ) + (a : ℂ) * Complex.I) - ((m + k : ℤ) : ℂ)).re = t - (m : ℝ) := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.intCast_re,
        Int.cast_add]
      linarith
    have him : (((σ : ℂ) + (a : ℂ) * Complex.I) - ((m + k : ℤ) : ℂ)).im = a := by simp
    have hnorm : ‖((σ : ℂ) + (a : ℂ) * Complex.I) - ((m + k : ℤ) : ℂ)‖ ^ 2 =
        (t - (m : ℝ)) ^ 2 + a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq]
    simp only [Equiv.coe_addRight, hnorm]
  rw [hshift]
  exact tsum_inv_sq_add_sq_le ha (Int.fract_nonneg σ) (Int.fract_lt_one σ)

/-- Cauchy–Schwarz bound for the sum of norms of the paired partial-fraction terms at any `z : ℂ`
avoiding the nonzero integers. -/
theorem tsum_norm_cotPartialFracTerm_le_cauchy_schwarz {z : ℂ}
    (hz : ∀ m : ℤ, m ≠ 0 → z ≠ (m : ℂ)) :
    ∑' m : ℤ, ‖cotPartialFracTerm z m‖ ≤
      ‖z‖ * Real.sqrt (Real.pi ^ 2 / 3) * Real.sqrt (∑' m : ℤ, (‖z - (m : ℂ)‖ ^ 2)⁻¹) := by
  have hfactor : ∀ m : ℤ, ‖cotPartialFracTerm z m‖ =
      ‖z‖ * (|(m : ℝ)|⁻¹ * ‖z - (m : ℂ)‖⁻¹) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [cotPartialFracTerm_eq_div hm (hz m hm), norm_div, norm_mul, Complex.norm_intCast,
        div_eq_mul_inv, mul_inv]
      ring
  simp_rw [hfactor, tsum_mul_left]
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (u := fun m : ℤ ↦ |(m : ℝ)|⁻¹) (v := fun m : ℤ ↦ ‖z - (m : ℂ)‖⁻¹)
    (fun m ↦ by positivity) (fun m ↦ by positivity)
    (by simpa only [inv_pow, sq_abs] using summable_inv_intCast_sq)
    (by simpa only [inv_pow] using summable_inv_norm_sub_intCast_sq z)
  have hu_eq : ∑' m : ℤ, (|(m : ℝ)|⁻¹) ^ 2 = Real.pi ^ 2 / 3 := by
    simpa only [inv_pow, sq_abs] using tsum_inv_intCast_sq
  have hv_eq : (∑' m : ℤ, (‖z - (m : ℂ)‖⁻¹) ^ 2) = ∑' m : ℤ, (‖z - (m : ℂ)‖ ^ 2)⁻¹ := by
    simp only [inv_pow]
  rw [hu_eq, hv_eq] at hcs
  calc
    ‖z‖ * ∑' m : ℤ, |(m : ℝ)|⁻¹ * ‖z - (m : ℂ)‖⁻¹
      ≤ ‖z‖ * (Real.sqrt (Real.pi ^ 2 / 3) * Real.sqrt (∑' m : ℤ, (‖z - (m : ℂ)‖ ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hcs (norm_nonneg z)
    _ = ‖z‖ * Real.sqrt (Real.pi ^ 2 / 3) * Real.sqrt (∑' m : ℤ, (‖z - (m : ℂ)‖ ^ 2)⁻¹) := by
        ring

/-- Explicit linear horizontal-line bound for `∑' m : ℤ, ‖cotPartialFracTerm (σ + a * I) m‖`
when `a ≠ 0`. -/
theorem tsum_norm_cotPartialFracTerm_le_mul_norm {a : ℝ} (ha : a ≠ 0) (σ : ℝ) :
    ∑' m : ℤ, ‖cotPartialFracTerm ((σ : ℂ) + (a : ℂ) * Complex.I) m‖ ≤
      Real.sqrt (Real.pi ^ 2 / 3 * (2 / a ^ 2 + Real.pi ^ 2 / 3)) *
        ‖(σ : ℂ) + (a : ℂ) * Complex.I‖ := by
  set z : ℂ := (σ : ℂ) + (a : ℂ) * Complex.I
  have hz_compl : z ∈ Complex.integerComplement :=
    mem_integerComplement_of_im_ne_zero (by simpa [z] using ha)
  have hz : ∀ m : ℤ, m ≠ 0 → z ≠ (m : ℂ) := fun m _ h ↦ hz_compl ⟨m, h.symm⟩
  have h1 := tsum_norm_cotPartialFracTerm_le_cauchy_schwarz hz
  have h2 : Real.sqrt (∑' m : ℤ, (‖z - (m : ℂ)‖ ^ 2)⁻¹) ≤
      Real.sqrt (2 / a ^ 2 + Real.pi ^ 2 / 3) :=
    Real.sqrt_le_sqrt (tsum_inv_norm_sub_intCast_sq_le ha σ)
  calc
    ∑' m : ℤ, ‖cotPartialFracTerm z m‖
      ≤ ‖z‖ * Real.sqrt (Real.pi ^ 2 / 3) * Real.sqrt (∑' m : ℤ, (‖z - (m : ℂ)‖ ^ 2)⁻¹) := h1
    _ ≤ ‖z‖ * Real.sqrt (Real.pi ^ 2 / 3) * Real.sqrt (2 / a ^ 2 + Real.pi ^ 2 / 3) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Real.sqrt (Real.pi ^ 2 / 3 * (2 / a ^ 2 + Real.pi ^ 2 / 3)) * ‖z‖ := by
        rw [Real.sqrt_mul (by positivity)]
        ring

/-- For every nonzero `a : ℝ`, the sum of norms `∑' m : ℤ, ‖cotPartialFracTerm (σ + a * I) m‖`
grows at most linearly in `‖σ + a * I‖` along the horizontal line `Im z = a`. -/
theorem exists_linear_bound_tsum_norm_cotPartialFracTerm {a : ℝ} (ha : a ≠ 0) :
    ∃ C > (0 : ℝ), ∀ σ : ℝ,
      ∑' m : ℤ, ‖cotPartialFracTerm ((σ : ℂ) + (a : ℂ) * Complex.I) m‖ ≤
        C * ‖(σ : ℂ) + (a : ℂ) * Complex.I‖ := by
  refine ⟨Real.sqrt (Real.pi ^ 2 / 3 * (2 / a ^ 2 + Real.pi ^ 2 / 3)), ?_,
    tsum_norm_cotPartialFracTerm_le_mul_norm ha⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  exact Real.sqrt_pos.mpr (by positivity)

end TauCeti.LFunctions
