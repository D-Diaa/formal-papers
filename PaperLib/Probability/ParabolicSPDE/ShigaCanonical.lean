module

public import PaperLib.Probability.ParabolicSPDE.ShigaMartingale
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Tempered Field, Prefix Factorization, and Uniform Moments

This module introduces the canonical nonnegative pre-limit field `shigaCanU` and its continuous-time
test-function martingale functional `shigaCanMart`, and proves:

1. **Elementary integral and prefix-factorization tools**: conversion of `nnvolume` integrals to
   real interval integrals, `γ`-Hölder continuity of `u ↦ u ^ γ`, polynomial moment-comparison
   inequalities, and single-prefix factorization for families of `shigaDiscU`, `shigaInterpU`, and
   `shigaCanU`.
2. **Uniform moments and continuity**: uniform `L^{2p}` bounds for `shigaCanU`, compactly supported
   spatial pairings, and `shigaCanMart`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real Set TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory.Shiga

section BasicHelpers

/-- Convert a set integral over `Set.Ioc s t` against `nnvolume` to a real interval integral. -/
lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral
    {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ r in Set.Ioc s t, f r ∂nnvolume = ∫ r in (s : ℝ)..(t : ℝ), f (Real.toNNReal r) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hsub : Set.Ioc (s : ℝ) (t : ℝ) ⊆ Set.Ici (0 : ℝ) := fun x hx ↦ le_trans s.2 hx.1.le
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (s : ℝ) (t : ℝ) = Set.Ioc s t := by
    ext x; simp
  have hmap := he.setIntegral_map (μ := nnvolume) (s := Set.Ioc (s : ℝ) (t : ℝ))
    (g := fun r : ℝ ↦ f (Real.toNNReal r))
  rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub, hpre] at hmap
  rw [hmap]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  rw [Real.toNNReal_coe]

/-- Subadditivity of `u ↦ u ^ γ` on `[0, ∞)` for `0 < γ ≤ 1`. -/
lemma rpow_add_le_add_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ γ ≤ x ^ γ + y ^ γ := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    simp [Real.zero_rpow hγ0.ne']
  · have hstep : ∀ z : ℝ, 0 ≤ z → z ≤ x + y →
        z / (x + y) ≤ (z / (x + y)) ^ γ := fun z hz hle ↦ by
      rcases eq_or_lt_of_le hz with rfl | hzpos
      · simp [Real.zero_rpow hγ0.ne']
      · have hqpos : 0 < z / (x + y) := div_pos hzpos hpos
        have hqle : z / (x + y) ≤ 1 := (div_le_one hpos).2 hle
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hqpos hqle hγ1
    have h1 := hstep x hx (by linarith)
    have h2 := hstep y hy (by linarith)
    have hsum : (1 : ℝ) ≤ (x / (x + y)) ^ γ + (y / (x + y)) ^ γ := by
      have hadd : x / (x + y) + y / (x + y) = 1 := by
        rw [← add_div, div_self hpos.ne']
      linarith
    rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos γ), one_mul] at hsum
    exact hsum

/-- `γ`-Hölder continuity of `u ↦ u ^ γ` on `[0, ∞)` for `0 < γ ≤ 1`. -/
lemma abs_rpow_sub_rpow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ γ - b ^ γ| ≤ |a - b| ^ γ := by
  rcases le_total a b with hab | hba
  · have hle : a ^ γ ≤ b ^ γ := Real.rpow_le_rpow ha hab hγ0.le
    have hsub : b = a + (b - a) := by ring
    have h1 : b ^ γ ≤ a ^ γ + (b - a) ^ γ := by
      conv_lhs => rw [hsub]
      exact rpow_add_le_add_rpow hγ0 hγ1 ha (sub_nonneg.2 hab)
    rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    linarith
  · have hle : b ^ γ ≤ a ^ γ := Real.rpow_le_rpow hb hba hγ0.le
    have hsub : a = b + (a - b) := by ring
    have h1 : a ^ γ ≤ b ^ γ + (a - b) ^ γ := by
      conv_lhs => rw [hsub]
      exact rpow_add_le_add_rpow hγ0 hγ1 hb (sub_nonneg.2 hba)
    rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (sub_nonneg.2 hba)]
    linarith

/-- Elementary polynomial moment comparison: `d ^ a ≤ c ^ a + (c ^ (b - a))⁻¹ * d ^ b` for
`d ≥ 0`, `c > 0`, and `a ≤ b`. -/
lemma pow_le_add_inv_pow_mul_pow {d c : ℝ} (hd : 0 ≤ d) (hc : 0 < c)
    {a b : ℕ} (hab : a ≤ b) :
    d ^ a ≤ c ^ a + (c ^ (b - a))⁻¹ * d ^ b := by
  rcases le_total d c with hdc | hcd
  · have h1 : d ^ a ≤ c ^ a := pow_le_pow_left₀ hd hdc a
    have h2 : 0 ≤ (c ^ (b - a))⁻¹ * d ^ b := by positivity
    linarith
  · have hpow : c ^ (b - a) ≤ d ^ (b - a) := pow_le_pow_left₀ hc.le hcd (b - a)
    have hmul : c ^ (b - a) * d ^ a ≤ d ^ b := by
      calc c ^ (b - a) * d ^ a ≤ d ^ (b - a) * d ^ a :=
            mul_le_mul_of_nonneg_right hpow (pow_nonneg hd a)
        _ = d ^ ((b - a) + a) := (pow_add d (b - a) a).symm
        _ = d ^ b := by rw [Nat.sub_add_cancel hab]
    have h2 : d ^ a ≤ (c ^ (b - a))⁻¹ * d ^ b := by
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hc _), mul_comm]
      exact hmul
    have h1 : 0 ≤ c ^ a := by positivity
    linarith

/-- Elementary weighted Cauchy–Schwarz inequality:
`|a * b| ≤ (2 * c)⁻¹ * a ^ 2 + (c / 2) * b ^ 2`. -/
lemma abs_mul_le_weighted_sq {a b c : ℝ} (hc : 0 < c) :
    |a * b| ≤ (2 * c)⁻¹ * a ^ 2 + (c / 2) * b ^ 2 := by
  have hsq : 0 ≤ (|a| / √c - √c * |b|) ^ 2 := sq_nonneg _
  have hsc : √c * √c = c := Real.mul_self_sqrt hc.le
  have hsc_ne : √c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hexp : (|a| / √c - √c * |b|) ^ 2 = a ^ 2 / c - 2 * |a * b| + c * b ^ 2 := by
    rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hc.le, sq_abs, sq_abs, abs_mul]
    field_simp [hsc_ne]
  have h1 : 2 * |a * b| ≤ a ^ 2 / c + c * b ^ 2 := by linarith
  have h2 : |a * b| ≤ (a ^ 2 / c + c * b ^ 2) / 2 := by linarith
  calc |a * b| ≤ (a ^ 2 / c + c * b ^ 2) / 2 := h2
    _ = (2 * c)⁻¹ * a ^ 2 + (c / 2) * b ^ 2 := by field_simp [hc.ne']

/-- General Fubini swap between `shigaCoinMeasure` and any measure `ν` for functions factoring
through a finite coin prefix `shigaCoinPrefix K r`. -/
lemma integral_shigaCoin_integral_swap_gen {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (K r : ℕ) (G : (Fin r → Bool) → α → ℝ) (hG : ∀ v, Integrable (G v) ν) :
    ∫ ω, (∫ y, G (shigaCoinPrefix K r ω) y ∂ν) ∂shigaCoinMeasure =
      ∫ y, (∫ ω, G (shigaCoinPrefix K r ω) y ∂shigaCoinMeasure) ∂ν := by
  rw [integral_comp_shigaCoinPrefix K r (fun v ↦ ∫ y, G v y ∂ν)]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun v _ ↦ (hG v).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  exact (integral_comp_shigaCoinPrefix K r (fun v ↦ G v y)).symm

/-- Single finite-prefix factorization for discrete iterates `shigaDiscU ... j` with `j ≤ M`. -/
lemma shigaDiscU_family_factors_prefix (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n M : ℕ) :
    ∃ Φ : (Fin (M * (2 * (n + 1))) → Bool) → ℕ → ℝ → ℝ,
      ∀ j ≤ M, ∀ ω x, shigaDiscU γ u₀ b h M_h n j ω x =
        Φ (shigaCoinPrefix (n + 1) (M * (2 * (n + 1))) ω) j x := by
  choose ψ hψ using fun j : Fin (M + 1) ↦
    shigaDiscU_factors_prefix_le γ u₀ b h M_h n (Nat.le_of_lt_succ j.2)
  refine ⟨fun v j x ↦ if hj : j < M + 1 then ψ ⟨j, hj⟩ v x else 0, fun j hjm ω x ↦ ?_⟩
  have hj : j < M + 1 := Nat.lt_succ_of_le hjm
  simp only [hj, ↓reduceDIte]
  exact hψ ⟨j, hj⟩ ω x

/-- Single finite-prefix factorization for `shigaInterpU` on `[0, T]`. -/
lemma shigaInterpU_family_factors_prefix (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n T : ℕ) :
    ∃ Ψ : (Fin ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) → Bool) →
        ℝ≥0 → ℝ → ℝ,
      ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) → ∀ ω x, shigaInterpU γ u₀ b h M_h n t ω x =
        Ψ (shigaCoinPrefix (n + 1) ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω)
          t x := by
  set N : ℕ := shigaStepsPerUnit b M_h n
  set M : ℕ := T * N + 1
  obtain ⟨Φ, hΦ⟩ := shigaDiscU_family_factors_prefix γ u₀ b h M_h n M
  refine ⟨fun v t x ↦ linInterpTime N (Φ v) t x, fun t ht ω x ↦ ?_⟩
  have hj_le : ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ T * N := Nat.floor_le_of_le (by
    push_cast; rw [mul_comm (T : ℝ)]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
  have hj1_le : ⌊(N : ℝ) * (t : ℝ)⌋₊ + 1 ≤ M := by omega
  have hj0_le : ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ M := (Nat.le_succ _).trans hj1_le
  have h1 : shigaInterpU γ u₀ b h M_h n t ω x =
      linInterpTime N (fun m ↦ shigaDiscU γ u₀ b h M_h n m ω) t x := rfl
  rw [h1]
  have h2 : linInterpTime N (fun m ↦ shigaDiscU γ u₀ b h M_h n m ω) t x =
      (1 - ((N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ))) *
          shigaDiscU γ u₀ b h M_h n ⌊(N : ℝ) * (t : ℝ)⌋₊ ω x +
        ((N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ)) *
          shigaDiscU γ u₀ b h M_h n (⌊(N : ℝ) * (t : ℝ)⌋₊ + 1) ω x := rfl
  have h3 : linInterpTime N (Φ (shigaCoinPrefix (n + 1) (M * (2 * (n + 1))) ω)) t x =
      (1 - ((N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ))) *
          Φ (shigaCoinPrefix (n + 1) (M * (2 * (n + 1))) ω) ⌊(N : ℝ) * (t : ℝ)⌋₊ x +
        ((N : ℝ) * (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ)) *
          Φ (shigaCoinPrefix (n + 1) (M * (2 * (n + 1))) ω)
            (⌊(N : ℝ) * (t : ℝ)⌋₊ + 1) x := rfl
  dsimp only
  rw [h2, h3, hΦ _ hj0_le ω x, hΦ _ hj1_le ω x]

end BasicHelpers

section CanonicalFieldAndMartingale

/-- Canonical nonnegative pre-limit field `max 0 (P_t u₀(x) + Z^{(n)}(t, ω, x))`. -/
def shigaCanU (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (t : ℝ≥0) (ω : ShigaCoin)
    (x : ℝ) : ℝ :=
  max 0 (shigaHeatFlow (t : ℝ) u₀ x + shigaInterpZ γ u₀ b h M_h n t ω x)

/-- Continuous-time test-function martingale functional of `shigaCanU`. -/
def shigaCanMart (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : ShigaCoin) : ℝ :=
  (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) - (∫ x : ℝ, u₀ x * φ x) -
    ∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume

lemma shigaCanU_def (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (t : ℝ≥0) (ω : ShigaCoin) (x : ℝ) :
    shigaCanU γ u₀ b h M_h n t ω x =
      max 0 (shigaHeatFlow (t : ℝ) u₀ x + shigaInterpZ γ u₀ b h M_h n t ω x) := rfl

lemma shigaCanMart_def (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : ShigaCoin) :
    shigaCanMart γ u₀ b h M_h n φ t ω =
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) - (∫ x : ℝ, u₀ x * φ x) -
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume := rfl

lemma shigaCanU_nonneg (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (t : ℝ≥0) (ω : ShigaCoin) (x : ℝ) :
    0 ≤ shigaCanU γ u₀ b h M_h n t ω x := le_max_left _ _

@[simp] lemma shigaCanU_zero (γ : ℝ) {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (ω : ShigaCoin) (x : ℝ) :
    shigaCanU γ u₀ b h M_h n 0 ω x = u₀ x := by
  rw [shigaCanU_def, NNReal.coe_zero, shigaHeatFlow_zero, shigaInterpZ_zero, add_zero,
    max_eq_right (hu₀_nn x)]

@[simp] lemma shigaCanMart_zero (γ : ℝ) {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ShigaCoin) :
    shigaCanMart γ u₀ b h M_h n φ 0 ω = 0 := by
  rw [shigaCanMart_def]
  simp [shigaCanU_zero γ hu₀_nn]

/-- Deterministic uniform comparison between `shigaCanU` and `shigaInterpU`:
`|shigaCanU t ω x - shigaInterpU t ω x| ≤ |shigaHeatFlow t u₀ x - shigaInterpInit t x|`. -/
lemma abs_shigaCanU_sub_shigaInterpU_le {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) (t : ℝ≥0) (ω : ShigaCoin) (x : ℝ) :
    |shigaCanU γ u₀ b h M_h n t ω x - shigaInterpU γ u₀ b h M_h n t ω x| ≤
      |shigaHeatFlow (t : ℝ) u₀ x - shigaInterpInit u₀ b M_h n t x| := by
  have hnn : 0 ≤ shigaInterpU γ u₀ b h M_h n t ω x :=
    shigaInterpU_nonneg hu₀_nn b hh_bdd n t ω x
  have hsplit := shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t ω x
  rw [shigaCanU_def]
  set A : ℝ := shigaHeatFlow (t : ℝ) u₀ x + shigaInterpZ γ u₀ b h M_h n t ω x
  set B : ℝ := shigaInterpU γ u₀ b h M_h n t ω x
  have hAB : A - B = shigaHeatFlow (t : ℝ) u₀ x - shigaInterpInit u₀ b M_h n t x := by
    rw [hsplit]; dsimp only [A]; ring
  rw [← hAB]
  rcases le_total 0 A with hA0 | hA0
  · rw [max_eq_right hA0]
  · rw [max_eq_left hA0, zero_sub, abs_neg, abs_of_nonneg hnn]
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Joint space-time continuity of `shigaCanU`. -/
lemma continuous_shigaCanU {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    {C_half : ℝ} (hChalf : ∀ x, |u₀ x| * exp (-(1 / 2 : ℝ) * |x|) ≤ C_half)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n : ℕ) (ω : ShigaCoin) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ shigaCanU γ u₀ b h M_h n p.1 ω p.2) :=
  continuous_const.max
    ((continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).add
      (continuous_shigaInterpZ hu₀_cont hu₀_nn b hh_meas hh_bdd n ω))

/-- Single finite-prefix factorization for `shigaCanU` on `[0, T]`. -/
lemma shigaCanU_family_factors_prefix {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n T : ℕ) :
    ∃ Ψ : (Fin ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) → Bool) →
        ℝ≥0 → ℝ → ℝ,
      ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) → ∀ ω x, shigaCanU γ u₀ b h M_h n t ω x =
        Ψ (shigaCoinPrefix (n + 1) ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω)
          t x := by
  obtain ⟨Φ, hΦ⟩ := shigaInterpU_family_factors_prefix γ u₀ b h M_h n T
  refine ⟨fun v t x ↦
      max 0 (shigaHeatFlow (t : ℝ) u₀ x + (Φ v t x - shigaInterpInit u₀ b M_h n t x)),
    fun t ht ω x ↦ ?_⟩
  dsimp only
  rw [shigaCanU_def, ← hΦ t ht ω x,
    shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t ω x]
  ring_nf

/-- Single finite-prefix factorization for `shigaCanMart ... φ t` for `t ≤ T`. -/
lemma shigaCanMart_factors_prefix {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_nn : ∀ x, 0 ≤ u₀ x) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh_meas : ∀ k, Measurable (h k)) {M_h : ℝ}
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0)) (n T : ℕ) (φ : ℝ → ℝ)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ (T : ℝ)) :
    ∃ F : (Fin ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) → Bool) → ℝ,
      ∀ ω, shigaCanMart γ u₀ b h M_h n φ t ω =
        F (shigaCoinPrefix (n + 1) ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω) := by
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  refine ⟨fun v ↦ (∫ x : ℝ, Ψ v t x * φ x) - (∫ x : ℝ, u₀ x * φ x) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x : ℝ, Ψ v s x * deriv (deriv φ) x) ∂nnvolume,
    fun ω ↦ ?_⟩
  rw [shigaCanMart_def]
  congr 1
  · congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hΨ t ht ω x]
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : (s : ℝ) ≤ (T : ℝ) := (NNReal.coe_le_coe.2 hs.2).trans ht
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hΨ s hsT ω x]

/-- Continuity in time of spatial pairings `t ↦ ∫ x, F t x * g x` for jointly continuous `F` and
continuous compactly supported `g`. -/
lemma continuous_integral_mul_of_hasCompactSupport {F : ℝ≥0 → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ≥0 × ℝ ↦ F p.1 p.2))
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g) :
    Continuous (fun t : ℝ≥0 ↦ ∫ x : ℝ, F t x * g x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  set R' : ℝ := max R 0
  set K : Set (ℝ≥0 × ℝ) := Set.Icc (0 : ℝ≥0) (t₀ + 1) ×ˢ Set.Icc (-R') R'
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont_fg : Continuous (fun p : ℝ≥0 × ℝ ↦ F p.1 p.2 * g p.2) :=
    hF.mul (hg.comp continuous_snd)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont_fg.continuousOn
  have hbound_int : Integrable ((Set.Icc (-R') R').indicator (fun _ : ℝ ↦ M)) volume :=
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine continuousAt_of_dominated
    (bound := (Set.Icc (-R') R').indicator (fun _ : ℝ ↦ M)) ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun t ↦
      ((hF.comp (continuous_const.prodMk continuous_id)).mul hg).aestronglyMeasurable
  · have hnhds : {t : ℝ≥0 | t ≤ t₀ + 1} ∈ 𝓝 t₀ := by
      refine Filter.mem_of_superset ((isOpen_lt continuous_id continuous_const).mem_nhds
        (lt_add_of_pos_right t₀ zero_lt_one)) fun t ht ↦ ht.le
    filter_upwards [hnhds] with t ht
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ Set.Icc (-R') R'
    · rw [Set.indicator_of_mem hx]
      exact hM (t, x) ⟨⟨t.2, ht⟩, hx⟩
    · rw [Set.indicator_of_notMem hx]
      have hxsupp : x ∉ tsupport g := fun hmem ↦ by
        have hbx := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hbx
        have hbx' : |x| ≤ R' := hbx.trans (le_max_left R 0)
        exact hx (abs_le.1 hbx')
      rw [image_eq_zero_of_notMem_tsupport hxsupp, mul_zero, norm_zero]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact ((hF.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt

/-- Uniform weighted `L^{2p}` moment bound for `shigaCanU`. -/
theorem shigaCanU_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀0 : 0 ≤ C₀)
    (hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_can : ℝ, 0 ≤ C_can ∧
      ∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) → ∀ x : ℝ,
        ∫ ω, (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * p) ∂shigaCoinMeasure ≤
          C_can * exp (2 * (p : ℝ) * lam * |x|) := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_Z, hCZ0, hCZ⟩ :=
    shigaInterpZ_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0
      hu₀_exp b hh_meas hh_summ hh_sum T hp
  set A₀ : ℝ := 2 * C₀ * exp (lam ^ 2 * (T : ℝ))
  have hA₀0 : 0 ≤ A₀ := by positivity
  set C_can : ℝ := (2 : ℝ) ^ (2 * p) * (A₀ ^ (2 * p) + C_Z)
  refine ⟨C_can, by positivity, fun n t ht x ↦ ?_⟩
  have hP_le : |shigaHeatFlow (t : ℝ) u₀ x| ≤ A₀ * exp (lam * |x|) := by
    have h1 :=
      abs_shigaHeatFlow_le_of_exp_bound (t := (t : ℝ)) t.2
        hu₀_cont.aestronglyMeasurable hlam.le hC₀0 hu₀_exp x
    have hexp : exp (lam ^ 2 * (t : ℝ)) ≤ exp (lam ^ 2 * (T : ℝ)) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left ht (sq_nonneg lam))
    calc |shigaHeatFlow (t : ℝ) u₀ x|
        ≤ 2 * C₀ * exp (lam ^ 2 * (t : ℝ)) * exp (lam * |x|) := h1
      _ ≤ 2 * C₀ * exp (lam ^ 2 * (T : ℝ)) * exp (lam * |x|) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpt : ∀ ω, (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * p) ≤
      (2 : ℝ) ^ (2 * p) * (A₀ ^ (2 * p) * exp (2 * (p : ℝ) * lam * |x|) +
        (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p)) := fun ω ↦ by
    have hle : shigaCanU γ u₀ b h M_h n t ω x ≤
        A₀ * exp (lam * |x|) + |shigaInterpZ γ u₀ b h M_h n t ω x| := by
      rw [shigaCanU_def]
      refine max_le (by positivity) ?_
      calc shigaHeatFlow (t : ℝ) u₀ x + shigaInterpZ γ u₀ b h M_h n t ω x
          ≤ |shigaHeatFlow (t : ℝ) u₀ x| + |shigaInterpZ γ u₀ b h M_h n t ω x| :=
            add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ A₀ * exp (lam * |x|) + |shigaInterpZ γ u₀ b h M_h n t ω x| :=
            add_le_add hP_le le_rfl
    have hpow := pow_le_pow_left₀ (shigaCanU_nonneg γ u₀ b h M_h n t ω x) hle (2 * p)
    have hadd : (A₀ * exp (lam * |x|) + |shigaInterpZ γ u₀ b h M_h n t ω x|) ^ (2 * p) ≤
        (2 : ℝ) ^ (2 * p) * ((A₀ * exp (lam * |x|)) ^ (2 * p) +
          |shigaInterpZ γ u₀ b h M_h n t ω x| ^ (2 * p)) :=
      (add_pow_le_two_pow_mul (a := A₀ * exp (lam * |x|))
        (b := |shigaInterpZ γ u₀ b h M_h n t ω x|) (by positivity) (abs_nonneg _)
        (q := 2 * p) (by omega)).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (by positivity))
    have habs_pow : |shigaInterpZ γ u₀ b h M_h n t ω x| ^ (2 * p) =
        (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    have hexp_pow : (A₀ * exp (lam * |x|)) ^ (2 * p) =
        A₀ ^ (2 * p) * exp (2 * (p : ℝ) * lam * |x|) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    calc (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * p)
        ≤ (2 : ℝ) ^ (2 * p) * ((A₀ * exp (lam * |x|)) ^ (2 * p) +
            |shigaInterpZ γ u₀ b h M_h n t ω x| ^ (2 * p)) := hpow.trans hadd
      _ = (2 : ℝ) ^ (2 * p) * (A₀ ^ (2 * p) * exp (2 * (p : ℝ) * lam * |x|) +
            (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p)) := by rw [hexp_pow, habs_pow]
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hint_lhs : Integrable (fun ω ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * p))
      shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * p)) =
        fun ω ↦ (Ψ (shigaCoinPrefix (n + 1)
          ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω) t x) ^ (2 * p) := by
      ext ω; rw [hΨ t ht ω x]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1)
      ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) (fun v ↦ (Ψ v t x) ^ (2 * p))
  obtain ⟨Φ, hΦ⟩ := shigaInterpU_family_factors_prefix γ u₀ b h M_h n T
  have hint_Z : Integrable (fun ω ↦ (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p))
      shigaCoinMeasure := by
    have heq : (fun ω ↦ (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p)) =
        fun ω ↦ (Φ (shigaCoinPrefix (n + 1)
          ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))) ω) t x -
          shigaInterpInit u₀ b M_h n t x) ^ (2 * p) := by
      ext ω
      rw [← hΦ t ht ω x,
        shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n t ω x]
      ring_nf
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1)
      ((T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1)))
      (fun v ↦ (Φ v t x - shigaInterpInit u₀ b M_h n t x) ^ (2 * p))
  have hint_rhs : Integrable (fun ω ↦ (2 : ℝ) ^ (2 * p) *
      (A₀ ^ (2 * p) * exp (2 * (p : ℝ) * lam * |x|) +
        (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p))) shigaCoinMeasure :=
    ((integrable_const _).add hint_Z).const_mul _
  calc ∫ ω, (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * p) ∂shigaCoinMeasure
      ≤ ∫ ω, (2 : ℝ) ^ (2 * p) * (A₀ ^ (2 * p) * exp (2 * (p : ℝ) * lam * |x|) +
          (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p)) ∂shigaCoinMeasure :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (2 : ℝ) ^ (2 * p) * (A₀ ^ (2 * p) * exp (2 * (p : ℝ) * lam * |x|) +
          ∫ ω, (shigaInterpZ γ u₀ b h M_h n t ω x) ^ (2 * p) ∂shigaCoinMeasure) := by
        rw [integral_const_mul, integral_add (integrable_const _) hint_Z, integral_const]
        simp [Measure.real]
    _ ≤ (2 : ℝ) ^ (2 * p) * (A₀ ^ (2 * p) * exp (2 * (p : ℝ) * lam * |x|) +
          C_Z * exp (2 * (p : ℝ) * lam * |x|)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hCZ n t ht x)) (by positivity)
    _ = C_can * exp (2 * (p : ℝ) * lam * |x|) := by dsimp only [C_can]; ring

/-- Uniform `L^{2p}` bound for a spatial pairing `∫ x, U(ω, x) * g(x)` when `U` factors through a
finite coin prefix and satisfies a weighted `L^{2p}` bound `C_U * exp (2p * lam * |x|)` with
`|g x| ≤ C_g * exp (-|x|)` and `2p * lam ≤ 1/2`. -/
lemma integral_pow_pairing_le {K r : ℕ} {U : (Fin r → Bool) → ℝ → ℝ}
    {g : ℝ → ℝ} {Cg CU lam : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hCg0 : 0 ≤ Cg) (hCU0 : 0 ≤ CU) (hlam : 2 * (p : ℝ) * lam ≤ 1 / 2)
    (hg_meas : Measurable g) (hg : ∀ x, |g x| ≤ Cg * exp (-|x|))
    (hU_meas : ∀ v, Measurable (U v))
    (hU_int : ∀ v, Integrable (fun x ↦ |g x| * |U v x| ^ (2 * p)) volume)
    (hU_mom : ∀ x, ∫ ω, (U (shigaCoinPrefix K r ω) x) ^ (2 * p) ∂shigaCoinMeasure ≤
      CU * exp (2 * (p : ℝ) * lam * |x|)) :
    ∫ ω, (∫ x : ℝ, U (shigaCoinPrefix K r ω) x * g x) ^ (2 * p) ∂shigaCoinMeasure ≤
      (2 * Cg) ^ (2 * p) * CU * 2 := by
  have hg_abs_meas : Measurable (fun x : ℝ ↦ |g x|) := continuous_abs.measurable.comp hg_meas
  have hexp1_int : Integrable (fun x : ℝ ↦ exp (-|x|)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_abs zero_lt_one
  have hg_int : Integrable (fun x : ℝ ↦ |g x|) volume := by
    refine (hexp1_int.const_mul Cg).mono' hg_abs_meas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact hg x
  have hexp1 : ∫ x : ℝ, exp (-|x|) = 2 := by
    have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hexp1_int
    rw [Set.compl_Iic] at hsplit
    have hL : ∫ x in Set.Iic (0 : ℝ), exp (-|x|) = ∫ x in Set.Iic (0 : ℝ), exp x :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [abs_of_nonpos hx, neg_neg]
    have hR : ∫ x in Set.Ioi (0 : ℝ), exp (-|x|) = ∫ x in Set.Ioi (0 : ℝ), exp (-x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos hx]
    rw [← hsplit, hL, hR, integral_exp_Iic_zero, integral_exp_neg_Ioi_zero]; norm_num
  have hIg_le : ∫ x : ℝ, |g x| ≤ 2 * Cg := by
    calc ∫ x : ℝ, |g x| ≤ ∫ x : ℝ, Cg * exp (-|x|) :=
          integral_mono hg_int (hexp1_int.const_mul Cg) hg
      _ = Cg * ∫ x : ℝ, exp (-|x|) := integral_const_mul _ _
      _ = 2 * Cg := by rw [hexp1]; ring
  have hpt : ∀ ω, (∫ x : ℝ, U (shigaCoinPrefix K r ω) x * g x) ^ (2 * p) ≤
      (∫ x : ℝ, |g x|) ^ (2 * p - 1) *
        ∫ x : ℝ, |g x| * (U (shigaCoinPrefix K r ω) x) ^ (2 * p) := fun ω ↦ by
    set v := shigaCoinPrefix K r ω
    have habs_pow : ∀ x, |U v x| ^ (2 * p) = (U v x) ^ (2 * p) := fun x ↦ by
      rw [pow_mul, sq_abs, ← pow_mul]
    have h1 : |∫ x : ℝ, U v x * g x| ≤ ∫ x : ℝ, |g x| * |U v x| := by
      calc |∫ x : ℝ, U v x * g x| ≤ ∫ x : ℝ, |U v x * g x| := abs_integral_le_integral_abs
        _ = ∫ x : ℝ, |g x| * |U v x| := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only; rw [abs_mul, mul_comm]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * p)
    rw [pow_mul, sq_abs, ← pow_mul] at hpow
    have hKg_int : Integrable (fun x : ℝ ↦ |g x| * |U v x|) volume := by
      refine (hg_int.add (hU_int v)).mono'
        (hg_abs_meas.mul (continuous_abs.measurable.comp (hU_meas v))).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      have hcmp := pow_le_add_inv_pow_mul_pow (d := |U v x|) (c := 1) (abs_nonneg _) zero_lt_one
        (a := 1) (b := 2 * p) (by omega)
      simp only [pow_one, one_pow, inv_one, one_mul] at hcmp
      calc |g x| * |U v x| ≤ |g x| * (1 + |U v x| ^ (2 * p)) :=
            mul_le_mul_of_nonneg_left hcmp (abs_nonneg _)
        _ = |g x| + |g x| * |U v x| ^ (2 * p) := by ring
    have hj := integral_mul_pow_le (K := fun x ↦ |g x|) (g := fun x ↦ |U v x|)
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hg_int hKg_int (p := 2 * p) (by omega)
      (hU_int v)
    refine hpow.trans (hj.trans (le_of_eq ?_))
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [habs_pow])
  have hswap : ∫ ω, (∫ x : ℝ, |g x| * (U (shigaCoinPrefix K r ω) x) ^ (2 * p))
      ∂shigaCoinMeasure =
      ∫ x : ℝ, |g x| *
        ∫ ω, (U (shigaCoinPrefix K r ω) x) ^ (2 * p) ∂shigaCoinMeasure := by
    rw [integral_shigaCoin_integral_swap_gen volume K r
      (fun v x ↦ |g x| * (U v x) ^ (2 * p)) fun v ↦ by
        refine (hU_int v).congr (.of_forall fun x ↦ ?_)
        dsimp only; rw [pow_mul, sq_abs, ← pow_mul]]
    refine integral_congr_ae (.of_forall fun x ↦ integral_const_mul _ _)
  have hint_lhs : Integrable
      (fun ω ↦ (∫ x : ℝ, U (shigaCoinPrefix K r ω) x * g x) ^ (2 * p)) shigaCoinMeasure :=
    integrable_comp_shigaCoinPrefix K r (fun v ↦ (∫ x : ℝ, U v x * g x) ^ (2 * p))
  have hint_rhs : Integrable (fun ω ↦ (∫ x : ℝ, |g x|) ^ (2 * p - 1) *
      ∫ x : ℝ, |g x| * (U (shigaCoinPrefix K r ω) x) ^ (2 * p)) shigaCoinMeasure :=
    integrable_comp_shigaCoinPrefix K r
      (fun v ↦ (∫ x : ℝ, |g x|) ^ (2 * p - 1) * ∫ x : ℝ, |g x| * (U v x) ^ (2 * p))
  have hdom_x : Integrable (fun x : ℝ ↦ (Cg * CU) * exp (-(1 / 2 : ℝ) * |x|)) volume :=
    (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hx_le : ∀ x : ℝ,
      |g x| * ∫ ω, (U (shigaCoinPrefix K r ω) x) ^ (2 * p) ∂shigaCoinMeasure ≤
        (Cg * CU) * exp (-(1 / 2 : ℝ) * |x|) := fun x ↦ by
    have hexp_le : exp (-|x|) * exp (2 * (p : ℝ) * lam * |x|) ≤ exp (-(1 / 2 : ℝ) * |x|) := by
      rw [← exp_add]; refine exp_le_exp.2 ?_; nlinarith [abs_nonneg x]
    calc |g x| * ∫ ω, (U (shigaCoinPrefix K r ω) x) ^ (2 * p) ∂shigaCoinMeasure
        ≤ (Cg * exp (-|x|)) * (CU * exp (2 * (p : ℝ) * lam * |x|)) :=
          mul_le_mul (hg x) (hU_mom x)
            (integral_nonneg fun _ ↦ by rw [pow_mul]; positivity) (by positivity)
      _ = (Cg * CU) * (exp (-|x|) * exp (2 * (p : ℝ) * lam * |x|)) := by ring
      _ ≤ (Cg * CU) * exp (-(1 / 2 : ℝ) * |x|) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hexp_half : ∫ x : ℝ, exp (-(1 / 2 : ℝ) * |x|) = 4 := by
    have hrew : (fun x : ℝ ↦ exp (-(1 / 2 : ℝ) * |x|)) =
        fun x : ℝ ↦ exp (-|(1 / 2 : ℝ) * x|) := by
      ext x
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), neg_mul]
    rw [hrew, Measure.integral_comp_mul_left (fun y : ℝ ↦ exp (-|y|)) (1 / 2 : ℝ),
      smul_eq_mul, hexp1]
    norm_num
  have hint_inner : Integrable (fun x : ℝ ↦ |g x| *
      ∫ ω, (U (shigaCoinPrefix K r ω) x) ^ (2 * p) ∂shigaCoinMeasure) volume := by
    refine hdom_x.mono' ?_ (.of_forall fun x ↦ ?_)
    · rw [show (fun x ↦ |g x| *
            ∫ ω, (U (shigaCoinPrefix K r ω) x) ^ (2 * p) ∂shigaCoinMeasure) =
          fun x ↦ ∑ v : Fin r → Bool,
            (shigaCoinMeasure (shigaCoinPrefix K r ⁻¹' {v})).toReal *
              (|g x| * (U v x) ^ (2 * p)) by
        ext x
        rw [integral_comp_shigaCoinPrefix K r (fun v ↦ (U v x) ^ (2 * p)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring]
      refine Measurable.aestronglyMeasurable ?_
      exact Finset.measurable_sum _ fun v _ ↦
        measurable_const.mul (hg_abs_meas.mul ((hU_meas v).pow_const _))
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
        (integral_nonneg fun _ ↦ by rw [pow_mul]; positivity))]
      exact hx_le x
  have hpow_g : (∫ x : ℝ, |g x|) ^ (2 * p - 1) * (4 * Cg * CU) ≤
      (2 * Cg) ^ (2 * p) * CU * 2 := by
    have h1 : (∫ x : ℝ, |g x|) ^ (2 * p - 1) ≤ (2 * Cg) ^ (2 * p - 1) :=
      pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hIg_le _
    calc (∫ x : ℝ, |g x|) ^ (2 * p - 1) * (4 * Cg * CU)
        ≤ (2 * Cg) ^ (2 * p - 1) * (4 * Cg * CU) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 * Cg) ^ (2 * p - 1) * (2 * Cg)) * CU * 2 := by ring
      _ = (2 * Cg) ^ (2 * p) * CU * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc ∫ ω, (∫ x : ℝ, U (shigaCoinPrefix K r ω) x * g x) ^ (2 * p) ∂shigaCoinMeasure
      ≤ ∫ ω, ((∫ x : ℝ, |g x|) ^ (2 * p - 1) *
          (∫ x : ℝ, |g x| * (U (shigaCoinPrefix K r ω) x) ^ (2 * p))) ∂shigaCoinMeasure :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (∫ x : ℝ, |g x|) ^ (2 * p - 1) *
          ∫ x : ℝ, |g x| *
            ∫ ω, (U (shigaCoinPrefix K r ω) x) ^ (2 * p) ∂shigaCoinMeasure := by
        rw [integral_const_mul, hswap]
    _ ≤ (∫ x : ℝ, |g x|) ^ (2 * p - 1) *
          ∫ x : ℝ, (Cg * CU) * exp (-(1 / 2 : ℝ) * |x|) :=
        mul_le_mul_of_nonneg_left (integral_mono hint_inner hdom_x hx_le)
          (pow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)
    _ = (∫ x : ℝ, |g x|) ^ (2 * p - 1) * (4 * Cg * CU) := by
        rw [integral_const_mul, hexp_half]; ring
    _ ≤ (2 * Cg) ^ (2 * p) * CU * 2 := hpow_g

/-- Uniform `L^{2p}` bound for spatial pairings of `shigaCanU` against any continuous compactly
supported `g`. -/
theorem shigaCanU_pairing_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_pair : ℝ, 0 ≤ C_pair ∧
      ∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
        ∫ ω, (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * g x) ^ (2 * p)
          ∂shigaCoinMeasure ≤ C_pair := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  set lam : ℝ := 1 / (4 * (p : ℝ))
  have hlam : 0 < lam := by positivity
  have h2plam : 2 * (p : ℝ) * lam ≤ 1 / 2 := by
    dsimp only [lam]
    have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
    field_simp [hp0]; norm_num
  obtain ⟨C₀, hC₀⟩ := hu₀_tem lam hlam
  have hC₀0 : 0 ≤ C₀ := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC₀ 0)
  have hu₀_exp : ∀ x, |u₀ x| ≤ C₀ * exp (lam * |x|) := fun x ↦ by
    have h1 := hC₀ x
    have h2 : exp (-lam * |x|) = (exp (lam * |x|))⁻¹ := by rw [neg_mul, exp_neg]
    rw [h2, mul_inv_le_iff₀ (exp_pos _)] at h1
    exact h1
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨CU, hCU0, hCU⟩ :=
    shigaCanU_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hlam hC₀0 hu₀_exp
      b hh_meas hh_summ hh_sum T hp
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_le_exp_neg_of_hasCompactSupport hg hsupp
  refine ⟨(2 * Cg) ^ (2 * p) * CU * 2, by positivity, fun n t ht ↦ ?_⟩
  set r : ℕ := (T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hcont_Ψ : ∀ v, Continuous (fun x ↦ Ψ v t x) := fun v ↦ by
    obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
    have heq : (fun x ↦ Ψ v t x) = fun x ↦ shigaCanU γ u₀ b h M_h n t ω x := by
      ext x; rw [hΨ t ht ω x, hω]
    rw [heq]
    exact (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω).comp
      (continuous_const.prodMk continuous_id)
  have hrew : (fun ω ↦ (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * g x) ^ (2 * p)) =
      fun ω ↦ (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) t x * g x) ^ (2 * p) := by
    ext ω; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hΨ t ht ω x]
  rw [hrew]
  refine integral_pow_pairing_le hp hCg0 hCU0 h2plam hg.measurable hCg
    (fun v ↦ (hcont_Ψ v).measurable) (fun v ↦ ?_) (fun x ↦ ?_)
  · exact (hg.abs.mul ((hcont_Ψ v).abs.pow _)).integrable_of_hasCompactSupport
      (hsupp.abs.mul_right)
  · have heq : (fun ω ↦ (Ψ (shigaCoinPrefix (n + 1) r ω) t x) ^ (2 * p)) =
        fun ω ↦ (shigaCanU γ u₀ b h M_h n t ω x) ^ (2 * p) := by
      ext ω; rw [hΨ t ht ω x]
    rw [heq]
    exact hCU n t ht x

/-- Uniform `L^{2p}` bound for `shigaCanMart γ u₀ b h M_h n φ t` on `[0, T]`. -/
theorem shigaCanMart_moment_bound
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (T : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_M : ℝ, 0 ≤ C_M ∧
      ∀ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
        ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ (2 * p) ∂shigaCoinMeasure ≤ C_M := by
  have hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0) := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.1 ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2).2
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hsupp.deriv.deriv
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    shigaCanU_pairing_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ_cont hsupp T hp
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    shigaCanU_pairing_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
      b hh_meas hh_summ hh_sum hφ''_cont hφ''_supp T hp
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  set I₀ : ℝ := |∫ x : ℝ, u₀ x * φ x|
  set C_M : ℝ := (2 : ℝ) ^ (4 * p) * (C₁ + I₀ ^ (2 * p) + ((T : ℝ) ^ (2 * p)) * C₂)
  refine ⟨C_M, by positivity, fun n t ht ↦ ?_⟩
  set r : ℕ := (T * shigaStepsPerUnit b M_h n + 1) * (2 * (n + 1))
  obtain ⟨Ψ, hΨ⟩ :=
    shigaCanU_family_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T
  have hdrift_pow : ∀ ω,
      (∫ s in Set.Ioc (0 : ℝ≥0) t,
        (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
          deriv (deriv φ) x) ∂nnvolume) ^ (2 * p) ≤
        (T : ℝ) ^ (2 * p - 1) *
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
              deriv (deriv φ) x) ^ (2 * p) ∂nnvolume := by
    intro ω
    let g : ℝ≥0 → ℝ := fun s ↦
      ∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x
    have hg_cont : Continuous g :=
      continuous_integral_mul_of_hasCompactSupport
        (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω)
        hφ''_cont hφ''_supp
    have h1 : |∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂nnvolume| ≤
        ∫ s in Set.Ioc (0 : ℝ≥0) t, |g s| ∂nnvolume := abs_integral_le_integral_abs
    have hpow := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * p)
    rw [pow_mul, sq_abs, ← pow_mul] at hpow
    have hmeasure_le : (nnvolume (Set.Ioc (0 : ℝ≥0) t)).toReal ≤ (T : ℝ) := by
      simp only [TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
      exact ht
    have hjen : (∫ s in Set.Ioc (0 : ℝ≥0) t, |g s| ∂nnvolume) ^ (2 * p) ≤
        (nnvolume (Set.Ioc (0 : ℝ≥0) t)).toReal ^ (2 * p - 1) *
          ∫ s in Set.Ioc (0 : ℝ≥0) t, |g s| ^ (2 * p) ∂nnvolume := by
      rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral t.2,
        setIntegral_Ioc_nnvolume_eq_intervalIntegral t.2, NNReal.coe_zero,
        intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
        intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      have hK_eq : ∀ f : ℝ → ℝ, ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), f x =
          ∫ x : ℝ, (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x * f x :=
        fun f ↦ by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Set.Ioc (0 : ℝ) (t : ℝ) <;> simp [hx]
      rw [hK_eq, hK_eq]
      have hK_int : Integrable (fun x : ℝ ↦
          (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
          measurableSet_Ioc
      have hKg_int : Integrable (fun x : ℝ ↦
          (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x *
            |g (Real.toNNReal x)|) volume := by
        rw [show (fun x : ℝ ↦ (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x *
              |g (Real.toNNReal x)|) =
            (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun x ↦ |g (Real.toNNReal x)|) by
          ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) (t : ℝ) <;> simp [hx]]
        exact ((hg_cont.comp continuous_real_toNNReal).abs.continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
      have hKgp_int : Integrable (fun x : ℝ ↦
          (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x *
            |g (Real.toNNReal x)| ^ (2 * p)) volume := by
        rw [show (fun x : ℝ ↦ (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x *
              |g (Real.toNNReal x)| ^ (2 * p)) =
            (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun x ↦ |g (Real.toNNReal x)| ^ (2 * p)) by
          ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) (t : ℝ) <;> simp [hx]]
        exact (((hg_cont.comp continuous_real_toNNReal).abs.pow _).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
      have hj := integral_mul_pow_le
        (K := fun x : ℝ ↦ (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)
        (g := fun x : ℝ ↦ |g (Real.toNNReal x)|)
        (fun x ↦ by by_cases hx : x ∈ Set.Ioc (0 : ℝ) (t : ℝ) <;> simp [hx])
        (fun _ ↦ abs_nonneg _) hK_int hKg_int (p := 2 * p) (by omega) hKgp_int
      have hvol : ∫ x : ℝ, (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x =
          (nnvolume (Set.Ioc (0 : ℝ≥0) t)).toReal := by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioc, sub_zero, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.toReal_ofReal (NNReal.coe_nonneg t), ENNReal.coe_toReal]
      rw [hvol] at hj
      exact hj
    refine hpow.trans (hjen.trans ?_)
    have heq_p : ∫ s in Set.Ioc (0 : ℝ≥0) t, |g s| ^ (2 * p) ∂nnvolume =
        ∫ s in Set.Ioc (0 : ℝ≥0) t, (g s) ^ (2 * p) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [pow_mul, sq_abs, ← pow_mul]
    rw [heq_p]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ENNReal.toReal_nonneg hmeasure_le _)
      (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by rw [pow_mul]; positivity)
  have hpt : ∀ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ (2 * p) ≤
      (2 : ℝ) ^ (4 * p) * ((∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) ^ (2 * p) +
        I₀ ^ (2 * p) + (T : ℝ) ^ (2 * p - 1) *
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ^ (2 * p)
              ∂nnvolume) := fun ω ↦ by
    set A : ℝ := ∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x
    set B : ℝ := ∫ x : ℝ, u₀ x * φ x
    set D : ℝ := ∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ∂nnvolume
    have hM_le : |shigaCanMart γ u₀ b h M_h n φ t ω| ≤ (|A| + I₀) + |D| := by
      rw [shigaCanMart_def]
      calc |A - B - D| ≤ |A - B| + |D| := abs_sub _ _
        _ ≤ (|A| + |B|) + |D| := add_le_add (abs_sub _ _) le_rfl
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hM_le (2 * p)
    rw [pow_mul, sq_abs, ← pow_mul] at h1
    have h2pow : (2 : ℝ) ^ (2 * p - 1) ≤ (2 : ℝ) ^ (2 * p) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2 : ((|A| + I₀) + |D|) ^ (2 * p) ≤
        (2 : ℝ) ^ (2 * p) * ((|A| + I₀) ^ (2 * p) + |D| ^ (2 * p)) :=
      (add_pow_le_two_pow_mul (a := |A| + I₀) (b := |D|) (by positivity) (abs_nonneg _)
        (q := 2 * p) (by omega)).trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
    have h3 : (|A| + I₀) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (|A| ^ (2 * p) + I₀ ^ (2 * p)) :=
      (add_pow_le_two_pow_mul (a := |A|) (b := I₀) (abs_nonneg _) (abs_nonneg _)
        (q := 2 * p) (by omega)).trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
    have hA_pow : |A| ^ (2 * p) = A ^ (2 * p) := by rw [pow_mul, sq_abs, ← pow_mul]
    have hD_pow : |D| ^ (2 * p) = D ^ (2 * p) := by rw [pow_mul, sq_abs, ← pow_mul]
    have h2p_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * p) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hD_le : D ^ (2 * p) ≤ (T : ℝ) ^ (2 * p - 1) *
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
            deriv (deriv φ) x) ^ (2 * p) ∂nnvolume :=
      hdrift_pow ω
    have hpow2 : (2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (4 * p) := by
      rw [← pow_add]; congr 1; omega
    calc (shigaCanMart γ u₀ b h M_h n φ t ω) ^ (2 * p)
        ≤ (2 : ℝ) ^ (2 * p) * (((2 : ℝ) ^ (2 * p) * (A ^ (2 * p) + I₀ ^ (2 * p))) +
            D ^ (2 * p)) := by
          refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
          rw [hA_pow] at h3
          rw [hD_pow]
          exact add_le_add h3 le_rfl
      _ ≤ (2 : ℝ) ^ (2 * p) * ((2 : ℝ) ^ (2 * p) * (A ^ (2 * p) + I₀ ^ (2 * p)) +
            (2 : ℝ) ^ (2 * p) * D ^ (2 * p)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          exact le_mul_of_one_le_left (by rw [pow_mul]; positivity) h2p_ge
      _ = (2 : ℝ) ^ (4 * p) * (A ^ (2 * p) + I₀ ^ (2 * p) + D ^ (2 * p)) := by
          rw [← mul_add, ← mul_assoc, hpow2]
      _ ≤ (2 : ℝ) ^ (4 * p) * (A ^ (2 * p) + I₀ ^ (2 * p) + (T : ℝ) ^ (2 * p - 1) *
            ∫ s in Set.Ioc (0 : ℝ≥0) t,
              (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ^ (2 * p)
                ∂nnvolume) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hD_le) (by positivity)
  have hint_M : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ t ω) ^ (2 * p))
      shigaCoinMeasure := by
    obtain ⟨F, hF⟩ :=
      shigaCanMart_factors_prefix (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd n T φ ht
    have heq : (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ t ω) ^ (2 * p)) =
        fun ω ↦ (F (shigaCoinPrefix (n + 1) r ω)) ^ (2 * p) := by ext ω; rw [hF ω]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r (fun v ↦ (F v) ^ (2 * p))
  have hint_A : Integrable
      (fun ω ↦ (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) ^ (2 * p))
      shigaCoinMeasure := by
    have heq : (fun ω ↦ (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) ^ (2 * p)) =
        fun ω ↦ (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) t x * φ x) ^ (2 * p) := by
      ext ω; congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hΨ t ht ω x]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ (∫ x : ℝ, Ψ v t x * φ x) ^ (2 * p))
  have hint_D : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ^ (2 * p) ∂nnvolume)
      shigaCoinMeasure := by
    have heq : (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
            deriv (deriv φ) x) ^ (2 * p) ∂nnvolume) =
        fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) s x * deriv (deriv φ) x) ^ (2 * p)
            ∂nnvolume := by
      ext ω; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hΨ s ((NNReal.coe_le_coe.2 hs.2).trans ht) ω x]
    rw [heq]
    exact integrable_comp_shigaCoinPrefix (n + 1) r
      (fun v ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
        (∫ x : ℝ, Ψ v s x * deriv (deriv φ) x) ^ (2 * p) ∂nnvolume)
  have hswap_D : ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ^ (2 * p) ∂nnvolume)
      ∂shigaCoinMeasure ≤ (T : ℝ) * C₂ := by
    have heq : (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
            deriv (deriv φ) x) ^ (2 * p) ∂nnvolume) =
        fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) s x * deriv (deriv φ) x) ^ (2 * p)
            ∂nnvolume := by
      ext ω; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hΨ s ((NNReal.coe_le_coe.2 hs.2).trans ht) ω x]
    rw [heq]
    have hG_int : ∀ v : Fin r → Bool, Integrable (fun s : ℝ≥0 ↦
        (∫ x : ℝ, Ψ v s x * deriv (deriv φ) x) ^ (2 * p))
        (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) := fun v ↦ by
      obtain ⟨ω, hω⟩ := shigaCoinPrefix_surjective (n + 1) r v
      have hcont : Continuous (fun s : ℝ≥0 ↦
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ^ (2 * p)) :=
        (continuous_integral_mul_of_hasCompactSupport
          (continuous_shigaCanU hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd n ω)
          hφ''_cont hφ''_supp).pow _
      refine (hcont.continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
      dsimp only; congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hΨ s ((NNReal.coe_le_coe.2 hs.2).trans ht) ω x, hω]
    rw [integral_shigaCoin_integral_swap_gen (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) (n + 1) r
      (fun v s ↦ (∫ x : ℝ, Ψ v s x * deriv (deriv φ) x) ^ (2 * p)) hG_int]
    have hpt_s : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
        ∫ ω, (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) s x * deriv (deriv φ) x) ^ (2 * p)
          ∂shigaCoinMeasure ≤ C₂ := fun s hs ↦ by
      have hsT : (s : ℝ) ≤ (T : ℝ) := (NNReal.coe_le_coe.2 hs.2).trans ht
      have hrew : (fun ω ↦ (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) s x *
            deriv (deriv φ) x) ^ (2 * p)) =
          fun ω ↦ (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
            deriv (deriv φ) x) ^ (2 * p) := by
        ext ω; congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [hΨ s hsT ω x]
      rw [hrew]; exact hC₂ n s hsT
    have hint_s : IntegrableOn (fun s ↦
        ∫ ω, (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) s x * deriv (deriv φ) x) ^ (2 * p)
          ∂shigaCoinMeasure) (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
      have hrew : (fun s ↦ ∫ ω, (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) s x *
            deriv (deriv φ) x) ^ (2 * p) ∂shigaCoinMeasure) =
          fun s ↦ ∑ v : Fin r → Bool,
            (shigaCoinMeasure (shigaCoinPrefix (n + 1) r ⁻¹' {v})).toReal *
              (∫ x : ℝ, Ψ v s x * deriv (deriv φ) x) ^ (2 * p) := by
        ext s
        exact integral_comp_shigaCoinPrefix (n + 1) r
          (fun v ↦ (∫ x : ℝ, Ψ v s x * deriv (deriv φ) x) ^ (2 * p))
      rw [hrew]
      exact integrable_finsetSum _ fun v _ ↦ (hG_int v).const_mul _
    calc ∫ s in Set.Ioc (0 : ℝ≥0) t,
            ∫ ω, (∫ x : ℝ, Ψ (shigaCoinPrefix (n + 1) r ω) s x *
              deriv (deriv φ) x) ^ (2 * p) ∂shigaCoinMeasure ∂nnvolume
        ≤ ∫ _s in Set.Ioc (0 : ℝ≥0) t, C₂ ∂nnvolume :=
          setIntegral_mono_on hint_s (integrableOn_const (by simp)) measurableSet_Ioc hpt_s
      _ = (t : ℝ) * C₂ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, TauCeti.nnvolume_Ioc, tsub_zero]; simp
      _ ≤ (T : ℝ) * C₂ := mul_le_mul_of_nonneg_right ht hC₂0
  have hint_AI : Integrable (fun ω ↦
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) ^ (2 * p) + I₀ ^ (2 * p))
      shigaCoinMeasure := hint_A.add (integrable_const _)
  have hint_TD : Integrable (fun ω ↦ (T : ℝ) ^ (2 * p - 1) * ∫ s in Set.Ioc (0 : ℝ≥0) t,
      (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ^ (2 * p) ∂nnvolume)
      shigaCoinMeasure := hint_D.const_mul _
  have hint_rhs : Integrable (fun ω ↦ (2 : ℝ) ^ (4 * p) *
      ((∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) ^ (2 * p) + I₀ ^ (2 * p) +
        (T : ℝ) ^ (2 * p - 1) * ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
            deriv (deriv φ) x) ^ (2 * p) ∂nnvolume))
      shigaCoinMeasure := (hint_AI.add hint_TD).const_mul _
  have hpowT : (T : ℝ) ^ (2 * p - 1) * (T : ℝ) = (T : ℝ) ^ (2 * p) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ (2 * p) ∂shigaCoinMeasure
      ≤ ∫ ω, (2 : ℝ) ^ (4 * p) *
          ((∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) ^ (2 * p) + I₀ ^ (2 * p) +
            (T : ℝ) ^ (2 * p - 1) * ∫ s in Set.Ioc (0 : ℝ≥0) t,
              (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x * deriv (deriv φ) x) ^ (2 * p)
                ∂nnvolume) ∂shigaCoinMeasure := integral_mono hint_M hint_rhs hpt
    _ = (2 : ℝ) ^ (4 * p) *
          ((∫ ω, (∫ x : ℝ, shigaCanU γ u₀ b h M_h n t ω x * φ x) ^ (2 * p)
            ∂shigaCoinMeasure) + I₀ ^ (2 * p) + (T : ℝ) ^ (2 * p - 1) *
          ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t,
            (∫ x : ℝ, shigaCanU γ u₀ b h M_h n s ω x *
              deriv (deriv φ) x) ^ (2 * p) ∂nnvolume)
            ∂shigaCoinMeasure) := by
        rw [integral_const_mul, integral_add hint_AI hint_TD,
          integral_add hint_A (integrable_const _), integral_const_mul, integral_const]
        simp [Measure.real]
    _ ≤ (2 : ℝ) ^ (4 * p) *
          (C₁ + I₀ ^ (2 * p) + (T : ℝ) ^ (2 * p - 1) * ((T : ℝ) * C₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine add_le_add (add_le_add (hC₁ n t ht) le_rfl)
          (mul_le_mul_of_nonneg_left hswap_D (by positivity))
    _ = C_M := by dsimp only [C_M]; rw [← mul_assoc, hpowT]

end CanonicalFieldAndMartingale


end ProbabilityTheory.Shiga
