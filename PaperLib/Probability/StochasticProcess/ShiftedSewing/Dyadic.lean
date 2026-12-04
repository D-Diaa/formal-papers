module

public import PaperLib.Probability.StochasticProcess.ShiftedSewing.Core

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Shifted Stochastic Sewing: Uniform-Grid Dyadic Construction and $L^p$ Limit

This internal support module constructs the sewn process $\mathcal{A}$ on $[0, T]$ from a
two-parameter adapted $L^p$ germ $A$ via strong induction over uniform grids of size $N \ge 1$
and dyadic $L^p$ completeness (`approxSum`), proving existence of a solution satisfying both
shifted sewing increment bounds with universal constants `shiftedSewingConst₁` and
`shiftedSewingConst₂`.

## Main declarations

* `ProbabilityTheory.exists_shifted_sewing_process`: internal existence lemma consumed by
  `PaperLib.Probability.StochasticProcess.ShiftedSewing.Basic`.
-/

public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

section DyadicSewingConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma eLpNorm_finsetSum_le {ι : Type*} {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p P ≤ ∑ i ∈ s, eLpNorm (f i) p P := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i by ext ω; simp]; exact eLpNorm_sum_le hp

private lemma dyadic_level_sub_succ (A : ℝ → ℝ → Ω → ℝ) (s t : ℝ) (r : ℕ) (ω : Ω) :
    let S : ℕ → Ω → ℝ := fun q ω' ↦ ∑ k ∈ Finset.range (2 ^ q),
      A (s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ q))
        (s + ((k + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ q)) ω'
    let hr := (t - s) / (2 : ℝ) ^ r
    S r ω - S (r + 1) ω = ∑ k ∈ Finset.range (2 ^ r),
      (A (s + (k : ℝ) * hr) (s + ((k + 1 : ℕ) : ℝ) * hr) ω -
       A (s + (k : ℝ) * hr) (s + ((k : ℝ) + 1 / 2) * hr) ω -
       A (s + ((k : ℝ) + 1 / 2) * hr) (s + ((k + 1 : ℕ) : ℝ) * hr) ω) := by
  intro S hr; dsimp only [S]
  rw [pow_succ', sum_range_two_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e1 : s + ((2 * k : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ (r + 1)) = s + (k : ℝ) * hr := by
    dsimp only [hr]; rw [pow_succ']; push_cast; ring
  have e2 : s + ((2 * k + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ (r + 1)) =
      s + ((k : ℝ) + 1 / 2) * hr := by
    dsimp only [hr]; rw [pow_succ']; push_cast; ring
  have e3 : s + ((2 * k + 1 + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ (r + 1)) =
      s + ((k + 1 : ℕ) : ℝ) * hr := by
    dsimp only [hr]; rw [pow_succ']; push_cast; ring
  rw [e1, e2, e3]; ring

private lemma eLpNorm_dyadicBlock_le {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₁ β₂ M Γ₁ Γ₂ s t : ℝ} (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M)
    (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hA_sm : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ T → StronglyMeasurable[ℱ v] (A u v))
    (hA_Lp : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ T → MemLp (A u v) (ENNReal.ofReal p) P)
    (hδ₁ : ∀ ⦃u m v⦄, 0 ≤ u → u < m → m < v → v ≤ T →
      eLpNorm (fun ω ↦ A u v ω - A u m ω - A m v ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₁ * (v - u) ^ β₁))
    (hδ₂ : ∀ ⦃w u m v⦄, 0 ≤ w → w < u → u < m → m < v → v ≤ T → M * (v - u) ≤ u - w →
      eLpNorm (P[fun ω ↦ A u v ω - A u m ω - A m v ω | ℱ w]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (u - w) ^ (-α) * (v - u) ^ β₂)) (m : ℕ) :
    let u := fun k : ℕ ↦ s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ m)
    eLpNorm (fun ω ↦ A s t ω - ∑ k ∈ Finset.range (2 ^ m), A (u k) (u (k + 1)) ω)
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (sewingCB1 p M / (1 - (2 : ℝ) ^ (-(β₁ - 1 / 2))) * Γ₁ * (t - s) ^ β₁ +
        sewingCB2 p α M (sewingSlack α β₂) / (1 - (2 : ℝ) ^ (-sewingSlack α β₂)) *
          Γ₂ * (t - s) ^ (β₂ - α)) := by
  intro u
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hts : 0 < t - s := sub_pos.mpr hst
  obtain ⟨hη0, _, hCB1, hCB2, hexp⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  set η := sewingSlack α β₂; set γ := max (1 / 2 - α) 0 + η
  let S : ℕ → Ω → ℝ := fun r ω ↦ ∑ k ∈ Finset.range (2 ^ r),
    A (s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ r)) (s + ((k + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ r)) ω
  have hstep : ∀ r ∈ Finset.range m, eLpNorm (fun ω ↦ S r ω - S (r + 1) ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (sewingCB1 p M * Γ₁ * (t - s) ^ β₁ * ((2 : ℝ) ^ (-(β₁ - 1 / 2))) ^ r +
        sewingCB2 p α M η * Γ₂ * (t - s) ^ (β₂ - α) * ((2 : ℝ) ^ (-η)) ^ r) := fun r _ ↦ by
    set hr := (t - s) / (2 : ℝ) ^ r; have hhr : 0 < hr := by positivity
    rw [show (fun ω ↦ S r ω - S (r + 1) ω) = fun ω ↦ ∑ k ∈ Finset.range (2 ^ r),
        (A (s + (k : ℝ) * hr) (s + ((k + 1 : ℕ) : ℝ) * hr) ω -
         A (s + (k : ℝ) * hr) (s + ((k : ℝ) + 1 / 2) * hr) ω -
         A (s + ((k : ℝ) + 1 / 2) * hr) (s + ((k + 1 : ℕ) : ℝ) * hr) ω) by
      ext ω; exact dyadic_level_sub_succ A s t r ω]
    have hbd := eLpNorm_sum_midpoint_coboundary_le (ℱ := ℱ) (P := P) (N := 2 ^ r) hp hα hM hΓ₁ hΓ₂
      hβα hβ₂ hhr hs (by
        dsimp only [hr]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
        linarith) hA_sm hA_Lp hδ₁ hδ₂
    refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2r : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ (r : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hhr_eq : hr = (t - s) * (2 : ℝ) ^ (-(r : ℝ)) := by
      dsimp only [hr]; rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) r,
        ← Real.rpow_neg zero_le_two]
    have ht1 : sewingCB1 p M * ((2 ^ r : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Γ₁ * hr ^ β₁) =
        sewingCB1 p M * Γ₁ * (t - s) ^ β₁ * ((2 : ℝ) ^ (-(β₁ - 1 / 2))) ^ r := by
      rw [h2r, hhr_eq, Real.mul_rpow hts.le (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(β₁ - 1 / 2))) r,
        ← Real.rpow_mul zero_le_two]
      have hpow : (2 : ℝ) ^ ((r : ℝ) * (1 / 2)) * (2 : ℝ) ^ (-(r : ℝ) * β₁) =
          (2 : ℝ) ^ (-(β₁ - 1 / 2) * (r : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
      linear_combination sewingCB1 p M * Γ₁ * (t - s) ^ β₁ * hpow
    have ht2 : sewingCB2 p α M η * ((2 ^ r : ℕ) : ℝ) ^ (1 / 2 + γ) * hr ^ (-α) * (Γ₂ * hr ^ β₂) ≤
        sewingCB2 p α M η * Γ₂ * (t - s) ^ (β₂ - α) * ((2 : ℝ) ^ (-η)) ^ r := by
      have hple : (2 : ℝ) ^ ((r : ℝ) * (1 / 2 + γ)) * (2 : ℝ) ^ (-(r : ℝ) * (β₂ - α)) ≤
          ((2 : ℝ) ^ (-η)) ^ r := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-η)) r,
          ← Real.rpow_mul zero_le_two]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
          have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith)
      rw [show sewingCB2 p α M η * ((2 ^ r : ℕ) : ℝ) ^ (1 / 2 + γ) * hr ^ (-α) * (Γ₂ * hr ^ β₂) =
          sewingCB2 p α M η * Γ₂ * ((2 ^ r : ℕ) : ℝ) ^ (1 / 2 + γ) * (hr ^ (-α) * hr ^ β₂) by ring,
        show hr ^ (-α) * hr ^ β₂ = hr ^ (β₂ - α) by rw [← Real.rpow_add hhr]; congr 1; ring,
        h2r, hhr_eq, Real.mul_rpow hts.le (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two]
      calc _ = sewingCB2 p α M η * Γ₂ * (t - s) ^ (β₂ - α) *
              ((2 : ℝ) ^ ((r : ℝ) * (1 / 2 + γ)) * (2 : ℝ) ^ (-(r : ℝ) * (β₂ - α))) := by ring
        _ ≤ _ := by gcongr
    linarith
  rw [show (fun ω ↦ A s t ω - ∑ k ∈ Finset.range (2 ^ m), A (u k) (u (k + 1)) ω) =
      fun ω ↦ ∑ r ∈ Finset.range m, (S r ω - S (r + 1) ω) by
    ext ω; rw [show A s t ω = S 0 ω by simp [S]]
    exact (Finset.sum_range_sub' (fun r ↦ S r ω) m).symm]
  refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum hstep)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := (mul_le_mul_of_nonneg_left
    (sum_geom_two_neg_rpow_le (by linarith : 0 < β₁ - 1 / 2) m)
    (by positivity : 0 ≤ sewingCB1 p M * Γ₁ * (t - s) ^ β₁)).trans (le_of_eq (by
      ring : sewingCB1 p M * Γ₁ * (t - s) ^ β₁ * (1 / (1 - (2 : ℝ) ^ (-(β₁ - 1 / 2)))) =
        sewingCB1 p M / (1 - (2 : ℝ) ^ (-(β₁ - 1 / 2))) * Γ₁ * (t - s) ^ β₁))
  have h2 := (mul_le_mul_of_nonneg_left (sum_geom_two_neg_rpow_le hη0 m)
    (by positivity : 0 ≤ sewingCB2 p α M η * Γ₂ * (t - s) ^ (β₂ - α))).trans (le_of_eq (by
      ring : sewingCB2 p α M η * Γ₂ * (t - s) ^ (β₂ - α) * (1 / (1 - (2 : ℝ) ^ (-η))) =
        sewingCB2 p α M η / (1 - (2 : ℝ) ^ (-η)) * Γ₂ * (t - s) ^ (β₂ - α)))
  linarith

private lemma eLpNorm_condExp_dyadicBlock_le {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₂ M Γ₂ v s t : ℝ} (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M) (hΓ₂ : 0 ≤ Γ₂) (hβ₂ : 1 < β₂)
    (hv : 0 ≤ v) (hvs : v < s) (hst : s < t) (ht : t ≤ T) (hsh : M * (t - s) ≤ s - v)
    (hA_Lp : ∀ ⦃u w⦄, 0 ≤ u → u < w → w ≤ T → MemLp (A u w) (ENNReal.ofReal p) P)
    (hδ₂ : ∀ ⦃w u m' v'⦄, 0 ≤ w → w < u → u < m' → m' < v' → v' ≤ T → M * (v' - u) ≤ u - w →
      eLpNorm (P[fun ω ↦ A u v' ω - A u m' ω - A m' v' ω | ℱ w]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (u - w) ^ (-α) * (v' - u) ^ β₂)) (m : ℕ) :
    let u := fun k : ℕ ↦ s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ m)
    eLpNorm (P[fun ω ↦ A s t ω - ∑ k ∈ Finset.range (2 ^ m), A (u k) (u (k + 1)) ω | ℱ v])
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-(β₂ - 1))) * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂) := by
  intro u
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hts : 0 < t - s := sub_pos.mpr hst
  let S : ℕ → Ω → ℝ := fun r ω ↦ ∑ k ∈ Finset.range (2 ^ r),
    A (s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ r)) (s + ((k + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ r)) ω
  have hS_int : ∀ r, Integrable (S r) P := fun r ↦ integrable_finsetSum _ fun k hk ↦ by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hlt : s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ r) <
        s + ((k + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ r) := by
      gcongr; exact_mod_cast Nat.lt_succ_self k
    have hle : s + ((k + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ r) ≤ t := by
      have : ((k + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ r) ≤ t - s := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    exact (hA_Lp (by linarith [show (0 : ℝ) ≤ (k : ℝ) * ((t - s) / (2 : ℝ) ^ r) by positivity])
      hlt (hle.trans ht)).integrable hp_ge1
  have hce_sum : P[fun ω ↦ A s t ω - ∑ k ∈ Finset.range (2 ^ m), A (u k) (u (k + 1)) ω | ℱ v] =ᵐ[P]
      fun ω ↦ ∑ r ∈ Finset.range m, P[fun ω' ↦ S r ω' - S (r + 1) ω' | ℱ v] ω := by
    rw [show (fun ω ↦ A s t ω - ∑ k ∈ Finset.range (2 ^ m), A (u k) (u (k + 1)) ω) =
        ∑ r ∈ Finset.range m, fun ω ↦ S r ω - S (r + 1) ω by
      ext ω; simp only [Finset.sum_apply]
      rw [show A s t ω = S 0 ω by simp [S]]; exact (Finset.sum_range_sub' (fun r ↦ S r ω) m).symm]
    filter_upwards [condExp_finsetSum (f := fun r ω ↦ S r ω - S (r + 1) ω)
      (fun r _ ↦ (hS_int r).sub (hS_int (r + 1))) (ℱ v)] with ω hω
    simpa [Finset.sum_apply] using hω
  have hstep : ∀ r ∈ Finset.range m,
      eLpNorm (P[fun ω ↦ S r ω - S (r + 1) ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ * ((2 : ℝ) ^ (-(β₂ - 1))) ^ r) := by
    intro r _
    set hr := (t - s) / (2 : ℝ) ^ r; have hhr : 0 < hr := by positivity
    let Z : ℕ → Ω → ℝ := fun k ω ↦ A (s + (k : ℝ) * hr) (s + ((k + 1 : ℕ) : ℝ) * hr) ω -
      A (s + (k : ℝ) * hr) (s + ((k : ℝ) + 1 / 2) * hr) ω -
      A (s + ((k : ℝ) + 1 / 2) * hr) (s + ((k + 1 : ℕ) : ℝ) * hr) ω
    have hord : ∀ k : ℕ, k < 2 ^ r → s ≤ s + (k : ℝ) * hr ∧
        s + (k : ℝ) * hr < s + ((k : ℝ) + 1 / 2) * hr ∧
        s + ((k : ℝ) + 1 / 2) * hr < s + ((k + 1 : ℕ) : ℝ) * hr ∧
        s + ((k + 1 : ℕ) : ℝ) * hr ≤ t := fun k hk ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.succ_le_of_lt hk
      have hle : ((k + 1 : ℕ) : ℝ) * hr ≤ t - s := by
        dsimp only [hr]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      rw [Nat.cast_add, Nat.cast_one] at hle ⊢
      exact ⟨by linarith [show (0 : ℝ) ≤ (k : ℝ) * hr by positivity], by linarith,
        by linarith, by linarith⟩
    have hce_k : P[fun ω ↦ S r ω - S (r + 1) ω | ℱ v] =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.range (2 ^ r), P[Z k | ℱ v] ω := by
      rw [show (fun ω ↦ S r ω - S (r + 1) ω) = ∑ k ∈ Finset.range (2 ^ r), Z k by
        ext ω; simp only [Finset.sum_apply]; exact dyadic_level_sub_succ A s t r ω]
      refine (condExp_finsetSum (fun k hk ↦ ?_) (ℱ v)).mono fun ω hω ↦ by
        simpa [Finset.sum_apply] using hω
      obtain ⟨h0, h1, h2, h3⟩ := hord k (Finset.mem_range.mp hk)
      exact (((hA_Lp (by linarith) (h1.trans h2) (h3.trans ht)).sub
        (hA_Lp (by linarith) h1 (h2.le.trans (h3.trans ht)))).sub
        (hA_Lp (by linarith) h2 (h3.trans ht))).integrable hp_ge1
    rw [eLpNorm_congr_ae hce_k]
    have hk_le : ∀ k ∈ Finset.range (2 ^ r), eLpNorm (P[Z k | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * hr ^ β₂) := fun k hk ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hord k (Finset.mem_range.mp hk)
      have hlen : s + ((k + 1 : ℕ) : ℝ) * hr - (s + (k : ℝ) * hr) = hr := by push_cast; ring
      have hshk : M * (s + ((k + 1 : ℕ) : ℝ) * hr - (s + (k : ℝ) * hr)) ≤ s + (k : ℝ) * hr - v := by
        rw [hlen]; have : hr ≤ t - s := div_le_self hts.le (by exact_mod_cast Nat.one_le_two_pow)
        nlinarith
      refine (hδ₂ hv (hvs.trans_le h0) h1 h2 (h3.trans ht) hshk).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hlen]
      have hsv := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hvs)
        (by linarith : s - v ≤ s + (k : ℝ) * hr - v) (neg_nonpos.mpr hα)
      have hhrβ : 0 ≤ hr ^ β₂ := by positivity
      gcongr
    refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum hk_le)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h2r : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ (r : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [h2r, show hr = (t - s) * (2 : ℝ) ^ (-(r : ℝ)) by
        dsimp only [hr]; rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) r,
          ← Real.rpow_neg zero_le_two], Real.mul_rpow hts.le (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(β₂ - 1))) r,
      ← Real.rpow_mul zero_le_two]
    have hpow : (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (-(r : ℝ) * β₂) =
        (2 : ℝ) ^ (-(β₂ - 1) * (r : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    linear_combination Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ * hpow
  rw [eLpNorm_congr_ae hce_sum]
  refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum hstep)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geom_two_neg_rpow_le (by linarith) m)
    (by positivity)).trans (le_of_eq (by ring))

private lemma eLpNorm_uniformSum_le {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₁ β₂ M Γ₁ Γ₂ : ℝ} (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M)
    (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (hA_sm : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ T → StronglyMeasurable[ℱ v] (A u v))
    (hA_Lp : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ T → MemLp (A u v) (ENNReal.ofReal p) P)
    (hδ₁ : ∀ ⦃u m v⦄, 0 ≤ u → u < m → m < v → v ≤ T →
      eLpNorm (fun ω ↦ A u v ω - A u m ω - A m v ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₁ * (v - u) ^ β₁))
    (hδ₂ : ∀ ⦃w u m v⦄, 0 ≤ w → w < u → u < m → m < v → v ≤ T → M * (v - u) ≤ u - w →
      eLpNorm (P[fun ω ↦ A u v ω - A u m ω - A m v ω | ℱ w]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (u - w) ^ (-α) * (v - u) ^ β₂)) :
    ∀ N : ℕ, 1 ≤ N → ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ T →
      let u := fun k : ℕ ↦ s + (k : ℝ) * (t - s) / (N : ℝ)
      eLpNorm (fun ω ↦ A s t ω - ∑ k ∈ Finset.range N, A (u k) (u (k + 1)) ω)
          (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((shiftedSewingConst₁ p α β₁ β₂ M - 2) *
          (Γ₁ * (t - s) ^ β₁ + Γ₂ * (t - s) ^ (β₂ - α))) ∧
      (∀ v, 0 ≤ v → v < s → M * (t - s) ≤ s - v →
        eLpNorm (P[fun ω ↦ A s t ω - ∑ k ∈ Finset.range N, A (u k) (u (k + 1)) ω | ℱ v])
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal ((shiftedSewingConst₂ β₂ - 2) * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂)) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hη0, _, hCB1, hCB2, _⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  set η := sewingSlack α β₂
  set B₁ := sewingCB1 p M / (1 - (2 : ℝ) ^ (-(β₁ - 1 / 2)))
  set B₂ := sewingCB2 p α M η / (1 - (2 : ℝ) ^ (-η))
  set B₃ := 1 / (1 - (2 : ℝ) ^ (-(β₂ - 1)))
  have hB₁_nn : 0 ≤ B₁ := div_nonneg hCB1.le (one_sub_two_neg_pos (by linarith)).le
  have hB₂_nn : 0 ≤ B₂ := div_nonneg hCB2.le (one_sub_two_neg_pos hη0).le
  have hB₃_nn : 0 ≤ B₃ := div_nonneg zero_le_one (one_sub_two_neg_pos (by linarith)).le
  set C1' := shiftedSewingConst₁ p α β₁ β₂ M - 2
  set C2' := shiftedSewingConst₂ β₂ - 2
  have hC₁_sub : C1' = (B₁ + 1) / (1 - (2 : ℝ) ^ (-β₁)) + B₂ / (1 - (2 : ℝ) ^ (-(β₂ - α))) := by
    dsimp only [C1', B₁, B₂, η]; rw [shiftedSewingConst₁_eq]; ring
  have hC₂_sub : C2' = (B₃ + 1) / (1 - (2 : ℝ) ^ (-β₂)) := by
    dsimp only [C2', B₃]; rw [shiftedSewingConst₂_def]; ring
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN s t hs hst ht u
    have hts : 0 < t - s := sub_pos.mpr hst
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rcases eq_or_lt_of_le hN with rfl | hNgt1
    · have h0 : (fun ω ↦ A s t ω - ∑ k ∈ Finset.range 1, A (u k) (u (k + 1)) ω) = 0 := by
        ext ω; simp [u]
      exact ⟨by rw [h0, eLpNorm_zero]; exact zero_le,
        fun _ _ _ _ ↦ by rw [h0, condExp_zero, eLpNorm_zero]; exact zero_le⟩
    set m := Nat.log 2 N; set N₁ := 2 ^ m; set N₂ := N - N₁
    have hN₁_pos : 1 ≤ N₁ := Nat.one_le_two_pow
    have hN₁_le : N₁ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_lt : N < 2 * N₁ := by
      rw [mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self one_lt_two N
    rcases eq_or_lt_of_le hN₁_le with hpow | hN₁_lt
    · have hu_eq : ∀ k, u k = s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ m) := fun k ↦ by
        dsimp only [u]; rw [← hpow, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
      simp_rw [← hpow, hu_eq]
      refine ⟨(eLpNorm_dyadicBlock_le hp hα hM hΓ₁ hΓ₂ hβ₁ hβα hβ₂ hs hst ht hA_sm hA_Lp hδ₁ hδ₂
          m).trans (ENNReal.ofReal_le_ofReal ?_), fun v hv hvs hsh ↦
        (eLpNorm_condExp_dyadicBlock_le hp hα hM hΓ₂ hβ₂ hv hvs hst ht hsh hA_Lp hδ₂ m).trans
          (ENNReal.ofReal_le_ofReal ?_)⟩
      · rw [hC₁_sub]
        have h1 : B₁ ≤ (B₁ + 1) / (1 - (2 : ℝ) ^ (-β₁)) :=
          (le_add_of_nonneg_right zero_le_one).trans (le_div_self (by positivity)
            (one_sub_two_neg_pos (by linarith)) (by linarith [Real.rpow_pos_of_pos two_pos (-β₁)]))
        have h2 : B₂ ≤ B₂ / (1 - (2 : ℝ) ^ (-(β₂ - α))) :=
          le_div_self hB₂_nn (one_sub_two_neg_pos (by linarith))
            (by linarith [Real.rpow_pos_of_pos two_pos (-(β₂ - α))])
        have : 0 ≤ ((B₁ + 1) / (1 - (2 : ℝ) ^ (-β₁))) * (Γ₂ * (t - s) ^ (β₂ - α)) +
            (B₂ / (1 - (2 : ℝ) ^ (-(β₂ - α)))) * (Γ₁ * (t - s) ^ β₁) := by
          have := one_sub_two_neg_pos (by linarith : 0 < β₁)
          have := one_sub_two_neg_pos (by linarith : 0 < β₂ - α); positivity
        nlinarith [show 0 ≤ Γ₁ * (t - s) ^ β₁ by positivity,
          show 0 ≤ Γ₂ * (t - s) ^ (β₂ - α) by positivity]
      · rw [hC₂_sub]
        have h3 : B₃ ≤ (B₃ + 1) / (1 - (2 : ℝ) ^ (-β₂)) :=
          (le_add_of_nonneg_right zero_le_one).trans (le_div_self (by positivity)
            (one_sub_two_neg_pos (by linarith)) (by linarith [Real.rpow_pos_of_pos two_pos (-β₂)]))
        have : 0 ≤ Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ := by positivity
        nlinarith
    have hN₂_pos : 1 ≤ N₂ := by omega
    have hN₂_lt : N₂ < N := by omega
    have h2N₂_le : 2 * N₂ ≤ N := by omega
    set mid := u N₁
    have hmid_lt1 : s < mid := by
      dsimp only [mid, u]; linarith [show (0 : ℝ) < (N₁ : ℝ) * (t - s) / (N : ℝ) by positivity]
    have hmid_lt2 : mid < t := by
      dsimp only [mid, u]
      have h1 : (N₁ : ℝ) < (N : ℝ) := by exact_mod_cast hN₁_lt
      have : (N₁ : ℝ) * (t - s) / (N : ℝ) < t - s :=
        (div_lt_iff₀ hNpos).mpr (by rw [mul_comm]; exact mul_lt_mul_of_pos_left h1 hts)
      linarith
    have hlen1 : mid - s ≤ t - s := by linarith
    have hlen2 : t - mid ≤ (t - s) / 2 := by
      have hcast : (N₂ : ℝ) = (N : ℝ) - (N₁ : ℝ) := by exact_mod_cast (rfl : N₂ = N - N₁)
      have h2le : 2 * (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2N₂_le
      have htm : t - mid = (N₂ : ℝ) * (t - s) / (N : ℝ) := by
        dsimp only [mid, u]; rw [hcast]; field_simp [hNpos.ne']; ring
      rw [htm, div_le_div_iff₀ hNpos two_pos]; nlinarith
    have hu1 : ∀ k, u k = s + (k : ℝ) * ((mid - s) / (2 : ℝ) ^ m) := fun k ↦ by
      have hms : mid - s = (2 : ℝ) ^ m * (t - s) / (N : ℝ) := by
        dsimp only [mid, u, N₁]; rw [Nat.cast_pow, Nat.cast_ofNat]; ring
      dsimp only [u]; rw [hms]; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
    have hu2 : ∀ j, u (j + N₁) = mid + (j : ℝ) * (t - mid) / (N₂ : ℝ) := fun j ↦ by
      have hN₂_ne : (N₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : N₂ ≠ 0)
      have htm : t - mid = (N₂ : ℝ) * (t - s) / (N : ℝ) := by
        dsimp only [mid, u]
        have hcast : (N₂ : ℝ) = (N : ℝ) - (N₁ : ℝ) := by exact_mod_cast (rfl : N₂ = N - N₁)
        rw [hcast]; field_simp [hNpos.ne']; ring
      dsimp only [mid, u]; rw [htm]; push_cast; field_simp [hN₂_ne, hNpos.ne']; ring
    have hdecomp : ∀ ω, A s t ω - ∑ k ∈ Finset.range N, A (u k) (u (k + 1)) ω =
        (A s t ω - A s mid ω - A mid t ω) +
        (A s mid ω - ∑ k ∈ Finset.range (2 ^ m),
          A (s + (k : ℝ) * ((mid - s) / (2 : ℝ) ^ m))
            (s + ((k + 1 : ℕ) : ℝ) * ((mid - s) / (2 : ℝ) ^ m)) ω) +
        (A mid t ω - ∑ j ∈ Finset.range N₂,
          A (mid + (j : ℝ) * (t - mid) / (N₂ : ℝ))
            (mid + ((j + 1 : ℕ) : ℝ) * (t - mid) / (N₂ : ℝ)) ω) := fun ω ↦ by
      have hsp : ∑ k ∈ Finset.range N, A (u k) (u (k + 1)) ω =
          (∑ k ∈ Finset.range (2 ^ m), A (u k) (u (k + 1)) ω) +
          ∑ j ∈ Finset.range N₂, A (u (j + N₁)) (u (j + N₁ + 1)) ω := by
        rw [← sum_Ico_eq_sum_range_add (fun k ↦ A (u k) (u (k + 1)) ω) hN₁_le]
        exact (Finset.sum_range_add_sum_Ico (fun k ↦ A (u k) (u (k + 1)) ω) hN₁_le).symm
      rw [hsp]
      have hs1 : ∑ k ∈ Finset.range (2 ^ m), A (u k) (u (k + 1)) ω =
          ∑ k ∈ Finset.range (2 ^ m), A (s + (k : ℝ) * ((mid - s) / (2 : ℝ) ^ m))
            (s + ((k + 1 : ℕ) : ℝ) * ((mid - s) / (2 : ℝ) ^ m)) ω :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hu1 k, hu1 (k + 1)]
      have hs2 : ∑ j ∈ Finset.range N₂, A (u (j + N₁)) (u (j + N₁ + 1)) ω =
          ∑ j ∈ Finset.range N₂, A (mid + (j : ℝ) * (t - mid) / (N₂ : ℝ))
            (mid + ((j + 1 : ℕ) : ℝ) * (t - mid) / (N₂ : ℝ)) ω :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hu2 j, show j + N₁ + 1 = (j + 1) + N₁ by omega, hu2 (j + 1)]
      rw [hs1, hs2]; ring
    obtain ⟨hih1, hih2⟩ := ih N₂ hN₂_lt hN₂_pos (hs.trans hmid_lt1.le) hmid_lt2 ht
    have hhalf : ∀ {θ : ℝ}, 0 < θ → (t - mid) ^ θ ≤ (2 : ℝ) ^ (-θ) * (t - s) ^ θ := fun {θ} hθ ↦
      (Real.rpow_le_rpow (sub_nonneg.mpr hmid_lt2.le) hlen2 hθ.le).trans (le_of_eq (by
        rw [div_eq_mul_inv, Real.mul_rpow hts.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, mul_comm]))
    constructor
    · rw [show (fun ω ↦ A s t ω - ∑ k ∈ Finset.range N, A (u k) (u (k + 1)) ω) =
          ((fun ω ↦ A s t ω - A s mid ω - A mid t ω) +
           fun ω ↦ A s mid ω - ∑ k ∈ Finset.range (2 ^ m),
             A (s + (k : ℝ) * ((mid - s) / (2 : ℝ) ^ m))
               (s + ((k + 1 : ℕ) : ℝ) * ((mid - s) / (2 : ℝ) ^ m)) ω) +
           fun ω ↦ A mid t ω - ∑ j ∈ Finset.range N₂,
             A (mid + (j : ℝ) * (t - mid) / (N₂ : ℝ))
               (mid + ((j + 1 : ℕ) : ℝ) * (t - mid) / (N₂ : ℝ)) ω by ext ω; exact hdecomp ω]
      have h1 := hδ₁ hs hmid_lt1 hmid_lt2 ht
      have h2 := eLpNorm_dyadicBlock_le hp hα hM hΓ₁ hΓ₂ hβ₁ hβα hβ₂ hs hmid_lt1
        (hmid_lt2.le.trans ht) hA_sm hA_Lp hδ₁ hδ₂ m
      refine ((eLpNorm_add_le hp_ge1).trans (add_le_add ((eLpNorm_add_le hp_ge1).trans
        (add_le_add h1 h2)) hih1)).trans ?_
      have hC₁_nn := sub_nonneg.mpr (shiftedSewingConst₁_ge_two (p := p) (M := M) hβ₁ hβα hβ₂)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hms1 : (mid - s) ^ β₁ ≤ (t - s) ^ β₁ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hmid_lt1.le) hlen1 (by linarith)
      have hms2 : (mid - s) ^ (β₂ - α) ≤ (t - s) ^ (β₂ - α) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hmid_lt1.le) hlen1 (by linarith)
      have htm1 := hhalf (by linarith : 0 < β₁); have htm2 := hhalf (by linarith : 0 < β₂ - α)
      have h1_c := one_sub_two_neg_pos (by linarith : 0 < β₁)
      have h2_c := one_sub_two_neg_pos (by linarith : 0 < β₂ - α)
      have hle_c1 : (B₁ + 1) + C1' * (2 : ℝ) ^ (-β₁) ≤ C1' := by
        have hC_ge : (B₁ + 1) / (1 - (2 : ℝ) ^ (-β₁)) ≤ C1' := by
          rw [hC₁_sub]; exact le_add_of_nonneg_right (by positivity)
        linarith [(div_le_iff₀ h1_c).mp hC_ge]
      have hle_c2 : B₂ + C1' * (2 : ℝ) ^ (-(β₂ - α)) ≤ C1' := by
        have hC_ge : B₂ / (1 - (2 : ℝ) ^ (-(β₂ - α))) ≤ C1' := by
          rw [hC₁_sub]; exact le_add_of_nonneg_left (by positivity)
        linarith [(div_le_iff₀ h2_c).mp hC_ge]
      have ht1_nn : 0 ≤ Γ₁ * (t - s) ^ β₁ := by positivity
      have ht2_nn : 0 ≤ Γ₂ * (t - s) ^ (β₂ - α) := by positivity
      calc Γ₁ * (t - s) ^ β₁ + (B₁ * Γ₁ * (mid - s) ^ β₁ + B₂ * Γ₂ * (mid - s) ^ (β₂ - α)) +
            C1' * (Γ₁ * (t - mid) ^ β₁ + Γ₂ * (t - mid) ^ (β₂ - α))
          ≤ Γ₁ * (t - s) ^ β₁ + (B₁ * Γ₁ * (t - s) ^ β₁ + B₂ * Γ₂ * (t - s) ^ (β₂ - α)) +
              C1' * (Γ₁ * ((2 : ℝ) ^ (-β₁) * (t - s) ^ β₁) +
                Γ₂ * ((2 : ℝ) ^ (-(β₂ - α)) * (t - s) ^ (β₂ - α))) := by gcongr
        _ = ((B₁ + 1) + C1' * (2 : ℝ) ^ (-β₁)) * (Γ₁ * (t - s) ^ β₁) +
              (B₂ + C1' * (2 : ℝ) ^ (-(β₂ - α))) * (Γ₂ * (t - s) ^ (β₂ - α)) := by ring
        _ ≤ C1' * (Γ₁ * (t - s) ^ β₁) + C1' * (Γ₂ * (t - s) ^ (β₂ - α)) := by gcongr
        _ = C1' * (Γ₁ * (t - s) ^ β₁ + Γ₂ * (t - s) ^ (β₂ - α)) := by ring
    · intro v hv hvs hsh
      let f1 : Ω → ℝ := fun ω ↦ A s t ω - A s mid ω - A mid t ω
      let f2 : Ω → ℝ := fun ω ↦ A s mid ω - ∑ k ∈ Finset.range (2 ^ m),
        A (s + (k : ℝ) * ((mid - s) / (2 : ℝ) ^ m))
          (s + ((k + 1 : ℕ) : ℝ) * ((mid - s) / (2 : ℝ) ^ m)) ω
      let f3 : Ω → ℝ := fun ω ↦ A mid t ω - ∑ j ∈ Finset.range N₂,
        A (mid + (j : ℝ) * (t - mid) / (N₂ : ℝ))
          (mid + ((j + 1 : ℕ) : ℝ) * (t - mid) / (N₂ : ℝ)) ω
      have hf1 : Integrable f1 P := (((hA_Lp hs hst ht).sub (hA_Lp hs hmid_lt1
        (hmid_lt2.le.trans ht))).sub (hA_Lp (hs.trans hmid_lt1.le) hmid_lt2 ht)).integrable hp_ge1
      have hf2 : Integrable f2 P := ((hA_Lp hs hmid_lt1 (hmid_lt2.le.trans ht)).sub
        (memLp_finsetSum _ fun k hk ↦ by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          have hlt : s + (k : ℝ) * ((mid - s) / (2 : ℝ) ^ m) <
              s + ((k + 1 : ℕ) : ℝ) * ((mid - s) / (2 : ℝ) ^ m) := by
            gcongr; exact_mod_cast Nat.lt_succ_self k
          have hle : s + ((k + 1 : ℕ) : ℝ) * ((mid - s) / (2 : ℝ) ^ m) ≤ mid := by
            have h1 : ((k + 1 : ℕ) : ℝ) * ((mid - s) / (2 : ℝ) ^ m) ≤ mid - s := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hk1 (sub_nonneg.mpr hmid_lt1.le)
            linarith
          have hnn : (0 : ℝ) ≤ (k : ℝ) * ((mid - s) / (2 : ℝ) ^ m) := by positivity
          exact hA_Lp (by linarith) hlt (hle.trans (hmid_lt2.le.trans ht)))).integrable hp_ge1
      have hf3 : Integrable f3 P := ((hA_Lp (hs.trans hmid_lt1.le) hmid_lt2 ht).sub
        (memLp_finsetSum _ fun j hj ↦ by
          have hN₂p : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂_pos
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N₂ : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hlt : mid + (j : ℝ) * (t - mid) / (N₂ : ℝ) <
              mid + ((j + 1 : ℕ) : ℝ) * (t - mid) / (N₂ : ℝ) := by
            gcongr; exact_mod_cast Nat.lt_succ_self j
          have hle : mid + ((j + 1 : ℕ) : ℝ) * (t - mid) / (N₂ : ℝ) ≤ t := by
            have h1 : ((j + 1 : ℕ) : ℝ) * (t - mid) / (N₂ : ℝ) ≤ t - mid :=
              (div_le_iff₀ hN₂p).mpr (by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left hj1 (sub_nonneg.mpr hmid_lt2.le))
            linarith
          have hnn : (0 : ℝ) ≤ (j : ℝ) * (t - mid) / (N₂ : ℝ) := by positivity
          exact hA_Lp (by linarith) hlt (hle.trans ht))).integrable hp_ge1
      have hae : P[fun ω ↦ A s t ω - ∑ k ∈ Finset.range N, A (u k) (u (k + 1)) ω | ℱ v] =ᵐ[P]
          (P[f1 | ℱ v] + P[f2 | ℱ v]) + P[f3 | ℱ v] := by
        rw [show (fun ω ↦ A s t ω - ∑ k ∈ Finset.range N, A (u k) (u (k + 1)) ω) = (f1 + f2) + f3 by
          ext ω; exact hdecomp ω]
        filter_upwards [condExp_add (hf1.add hf2) hf3 (ℱ v), condExp_add hf1 hf2 (ℱ v)] with ω h1 h2
        simp only [h1, Pi.add_apply, h2]
      rw [eLpNorm_congr_ae hae]
      have hsh1 : M * (mid - s) ≤ s - v :=
        (mul_le_mul_of_nonneg_left hlen1 hM.le).trans hsh
      have hsh2 : M * (t - mid) ≤ mid - v :=
        (mul_le_mul_of_nonneg_left (by linarith : t - mid ≤ t - s) hM.le).trans (by linarith)
      have h1 := hδ₂ hv hvs hmid_lt1 hmid_lt2 ht hsh
      have h2 := eLpNorm_condExp_dyadicBlock_le hp hα hM hΓ₂ hβ₂ hv hvs hmid_lt1
        (hmid_lt2.le.trans ht) hsh1 hA_Lp hδ₂ m
      have h3 := hih2 v hv (hvs.trans hmid_lt1) hsh2
      refine ((eLpNorm_add_le hp_ge1).trans (add_le_add ((eLpNorm_add_le hp_ge1).trans
        (add_le_add h1 h2)) h3)).trans ?_
      have hC₂_nn : 0 ≤ shiftedSewingConst₂ β₂ - 2 :=
        sub_nonneg.mpr (shiftedSewingConst₂_ge_two hβ₂)
      have hmv_pos : 0 < mid - v := sub_pos.mpr (hvs.trans hmid_lt1)
      have h3_nn : 0 ≤ (shiftedSewingConst₂ β₂ - 2) * Γ₂ * (mid - v) ^ (-α) * (t - mid) ^ β₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg hC₂_nn hΓ₂) (Real.rpow_nonneg hmv_pos.le _))
          (Real.rpow_nonneg (sub_nonneg.mpr hmid_lt2.le) _)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) h3_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hms := Real.rpow_le_rpow (sub_nonneg.mpr hmid_lt1.le) hlen1 (by linarith : 0 ≤ β₂)
      have hsv := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hvs) (by linarith : s - v ≤ mid - v)
        (neg_nonpos.mpr hα)
      have htm := hhalf (by linarith : 0 < β₂)
      have hcoef : (B₃ + 1) + C2' * (2 : ℝ) ^ (-β₂) = C2' := by
        rw [hC₂_sub]; have := (one_sub_two_neg_pos (by linarith : 0 < β₂)).ne'
        field_simp; ring
      have hbase_nn : 0 ≤ Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ := by positivity
      have htm_nn : 0 ≤ (t - mid) ^ β₂ := Real.rpow_nonneg (sub_nonneg.mpr hmid_lt2.le) _
      have hsv_nn : 0 ≤ (s - v) ^ (-α) := Real.rpow_nonneg (sub_pos.mpr hvs).le _
      calc Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ +
            B₃ * Γ₂ * (s - v) ^ (-α) * (mid - s) ^ β₂ +
            C2' * Γ₂ * (mid - v) ^ (-α) * (t - mid) ^ β₂
          ≤ Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ +
              B₃ * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ +
              C2' * Γ₂ * (s - v) ^ (-α) * ((2 : ℝ) ^ (-β₂) * (t - s) ^ β₂) := by gcongr
        _ = ((B₃ + 1) + C2' * (2 : ℝ) ^ (-β₂)) * (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂) := by ring
        _ = C2' * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ := by rw [hcoef]; ring

private noncomputable def approxSum (A : ℝ → ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  let k := Nat.floor ((2 : ℝ) ^ n * t / T)
  (∑ r ∈ Finset.range k,
      A ((r : ℝ) * T / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ n) ω) +
    if (k : ℝ) * T / (2 : ℝ) ^ n < t then A ((k : ℝ) * T / (2 : ℝ) ^ n) t ω else 0

omit [IsProbabilityMeasure P] in
private lemma approxSum_sm_and_memLp {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ} {T p : ℝ}
    (hT : 0 < T) (hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → StronglyMeasurable[ℱ t] (A s t))
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    StronglyMeasurable[ℱ t] (approxSum A T n t) ∧
      MemLp (approxSum A T n t) (ENNReal.ofReal p) P := by
  set k := Nat.floor ((2 : ℝ) ^ n * t / T)
  have hk_le : (k : ℝ) * T / (2 : ℝ) ^ n ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    have := (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity) :
      (k : ℝ) ≤ (2 : ℝ) ^ n * t / T) hT.le).trans_eq (div_mul_cancel₀ _ hT.ne')
    linarith
  have hr_le : ∀ r ∈ Finset.range k, ((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ n ≤ t := fun r hr ↦
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr)) hT.le) (by positivity)).trans
      hk_le
  have happ : approxSum A T n t = (fun ω ↦ ∑ r ∈ Finset.range k,
        A ((r : ℝ) * T / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ n) ω) +
      fun ω ↦ if (k : ℝ) * T / (2 : ℝ) ^ n < t then A ((k : ℝ) * T / (2 : ℝ) ^ n) t ω else 0 := rfl
  rw [happ]; refine ⟨?_, ?_⟩
  · let _ : MeasurableSpace Ω := ℱ t
    refine StronglyMeasurable.add ?_ ?_
    · rw [show (fun ω ↦ ∑ r ∈ Finset.range k,
          A ((r : ℝ) * T / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ n) ω) =
        ∑ r ∈ Finset.range k,
          A ((r : ℝ) * T / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ n) by ext; simp]
      exact Finset.stronglyMeasurable_sum _ fun r hr ↦ (hA_sm (by positivity)
        (by gcongr; exact_mod_cast Nat.lt_succ_self r) ((hr_le r hr).trans htT)).mono
        (ℱ.mono (hr_le r hr))
    · by_cases hlt : (k : ℝ) * T / (2 : ℝ) ^ n < t
      · simpa [hlt] using hA_sm (by positivity) hlt htT
      · simp only [hlt, ↓reduceIte]; exact stronglyMeasurable_const
  · refine MemLp.add (memLp_finsetSum _ fun r hr ↦ hA_Lp (by positivity)
        (by gcongr; exact_mod_cast Nat.lt_succ_self r) ((hr_le r hr).trans htT)) ?_
    by_cases hlt : (k : ℝ) * T / (2 : ℝ) ^ n < t
    · simpa [hlt] using hA_Lp (by positivity) hlt htT
    · simp [hlt]

private lemma approxSum_sub_succ_le {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₁ β₂ M Γ₁ Γ₂ : ℝ} (hT : 0 < T) (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M)
    (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → StronglyMeasurable[ℱ t] (A s t))
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (hδ₁ : ∀ ⦃s u t⦄, 0 ≤ s → s < u → u < t → t ≤ T →
      eLpNorm (fun ω ↦ A s t ω - A s u ω - A u t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₁ * (t - s) ^ β₁))
    (hδ₂ : ∀ ⦃v s u t⦄, 0 ≤ v → v < s → s < u → u < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[fun ω ↦ A s t ω - A s u ω - A u t ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∃ C ≥ 0, ∀ n : ℕ,
      eLpNorm (fun ω ↦ approxSum A T n t ω - approxSum A T (n + 1) t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (-shiftedSewingExponent α β₁ β₂)) ^ n) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hη0, _, hCB1_pos, hCB2_pos, hexp_gap⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  set η := sewingSlack α β₂; set γ := max (1 / 2 - α) 0 + η
  set δ := shiftedSewingExponent α β₁ β₂
  have hδ_le_β₁ : δ ≤ β₁ - 1 / 2 := by
    rw [show δ = shiftedSewingExponent α β₁ β₂ from rfl, shiftedSewingExponent_def]
    exact min_le_left _ _
  have hδ_le_η : δ ≤ η := by
    rw [show δ = shiftedSewingExponent α β₁ β₂ from rfl, shiftedSewingExponent_def]
    dsimp only [η]; rw [sewingSlack_def]; exact min_le_right _ _
  set C : ℝ := (sewingCB1 p M + 1) * Γ₁ * T ^ β₁ + sewingCB2 p α M η * Γ₂ * T ^ (β₂ - α)
  have hC_nn : (0 : ℝ) ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro n
  set k := Nat.floor ((2 : ℝ) ^ n * t / T); set k' := Nat.floor ((2 : ℝ) ^ (n + 1) * t / T)
  set hn := T / (2 : ℝ) ^ n; have hhn : 0 < hn := by positivity
  have hk_cast : (k : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : (2 : ℝ) ^ n * t / T ≤ ((2 ^ n : ℕ) : ℝ) := by
      rw [div_le_iff₀ hT]
      calc (2 : ℝ) ^ n * t ≤ (2 : ℝ) ^ n * T := mul_le_mul_of_nonneg_left htT (by positivity)
        _ = ((2 ^ n : ℕ) : ℝ) * T := by push_cast; rfl
    have hfl : k ≤ 2 ^ n := Nat.floor_le_of_le hle
    exact_mod_cast hfl
  have hk_lo : (k : ℝ) * hn ≤ t := by
    have hfl := (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity) :
      (k : ℝ) ≤ (2 : ℝ) ^ n * t / T) hT.le).trans_eq (div_mul_cancel₀ _ hT.ne')
    dsimp only [hn]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [hfl]
  have hk_hi : t < ((k + 1 : ℕ) : ℝ) * hn := by
    have hfl := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t / T)
    have h1 := mul_lt_mul_of_pos_right hfl hT
    rw [div_mul_cancel₀ _ hT.ne'] at h1
    dsimp only [hn]; rw [mul_div_assoc', lt_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    rw [mul_comm t]; exact h1
  have hk'_cases : k' = 2 * k ∨ k' = 2 * k + 1 := by
    have h2x : (2 : ℝ) ^ (n + 1) * t / T = 2 * ((2 : ℝ) ^ n * t / T) := by rw [pow_succ]; ring
    have hlo : 2 * k ≤ k' := Nat.le_floor (by
      rw [h2x, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
    have hhi : k' < 2 * k + 2 := (Nat.floor_lt (by positivity)).mpr (by
      rw [h2x]; push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * t / T)])
    omega
  let d : ℕ → ℝ := fun r ↦ (r : ℝ) * T / (2 : ℝ) ^ n
  let m : ℕ → ℝ := fun r ↦ ((2 * r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1)
  have hd_eq : ∀ r, ((2 * r : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1) = d r := fun r ↦ by
    dsimp only [d]; rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]; field_simp
  have hdm_lt : ∀ r, d r < m r ∧ m r < d (r + 1) := fun r ↦ by
    dsimp only [d, m]; rw [pow_succ']; push_cast
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    constructor <;> (rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  let rem : Ω → ℝ := fun ω ↦
    (if d k < t then A (d k) t ω else 0) -
    (if k' = 2 * k + 1 then A (d k) (m k) ω else 0) -
    (if (k' : ℝ) * T / (2 : ℝ) ^ (n + 1) < t then A ((k' : ℝ) * T / (2 : ℝ) ^ (n + 1)) t ω else 0)
  have hsplit : (fun ω ↦ approxSum A T n t ω - approxSum A T (n + 1) t ω) =
      (fun ω ↦ ∑ r ∈ Finset.range k, (A (d r) (d (r + 1)) ω - A (d r) (m r) ω -
        A (m r) (d (r + 1)) ω)) + rem := by
    ext ω; dsimp only [approxSum, rem, Pi.add_apply]
    have hsum_step : ∀ q, (∑ r ∈ Finset.range q, A (d r) (d (r + 1)) ω) -
        ∑ r ∈ Finset.range (2 * q), A ((r : ℝ) * T / (2 : ℝ) ^ (n + 1))
          (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1)) ω =
        ∑ r ∈ Finset.range q, (A (d r) (d (r + 1)) ω - A (d r) (m r) ω - A (m r) (d (r + 1)) ω) :=
      fun q ↦ by
        rw [sum_range_two_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : ((2 * r : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1) = d r := hd_eq r
        have h2 : ((2 * r + 1 + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1) = d (r + 1) := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring]; exact hd_eq (r + 1)
        dsimp only [d, m] at h1 h2 ⊢; rw [h1, h2]; ring
    rcases hk'_cases with hk' | hk'
    · have hne : k' ≠ 2 * k + 1 := by omega
      have h0 : (∑ r ∈ Finset.range k, A (d r) (d (r + 1)) ω) -
          ∑ r ∈ Finset.range k', A ((r : ℝ) * T / (2 : ℝ) ^ (n + 1))
            (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1)) ω =
          ∑ r ∈ Finset.range k,
            (A (d r) (d (r + 1)) ω - A (d r) (m r) ω - A (m r) (d (r + 1)) ω) := by
        rw [hk']; exact hsum_step k
      dsimp only [d] at h0 ⊢; simp only [hne, ↓reduceIte]; linarith
    · have h0 : (∑ r ∈ Finset.range k, A (d r) (d (r + 1)) ω) -
          ∑ r ∈ Finset.range (2 * k), A ((r : ℝ) * T / (2 : ℝ) ^ (n + 1))
            (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1)) ω =
          ∑ r ∈ Finset.range k, (A (d r) (d (r + 1)) ω - A (d r) (m r) ω - A (m r) (d (r + 1)) ω) :=
        hsum_step k
      have h1 : (∑ r ∈ Finset.range k', A ((r : ℝ) * T / (2 : ℝ) ^ (n + 1))
            (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1)) ω) =
          (∑ r ∈ Finset.range (2 * k), A ((r : ℝ) * T / (2 : ℝ) ^ (n + 1))
            (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1)) ω) + A (d k) (m k) ω := by
        rw [hk', Finset.sum_range_succ, Nat.cast_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (k : ℝ) * T / (2 : ℝ) ^ (n + 1) = d k by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using hd_eq k]
      change (∑ r ∈ Finset.range k, A (d r) (d (r + 1)) ω +
            if d k < t then A (d k) t ω else 0) -
          ((∑ r ∈ Finset.range k', A ((r : ℝ) * T / (2 : ℝ) ^ (n + 1))
              (((r + 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ (n + 1)) ω) +
            if (k' : ℝ) * T / (2 : ℝ) ^ (n + 1) < t then
              A ((k' : ℝ) * T / (2 : ℝ) ^ (n + 1)) t ω else 0) =
          ∑ r ∈ Finset.range k, (A (d r) (d (r + 1)) ω - A (d r) (m r) ω - A (m r) (d (r + 1)) ω) +
          ((if d k < t then A (d k) t ω else 0) -
            (if k' = 2 * k + 1 then A (d k) (m k) ω else 0) -
            if (k' : ℝ) * T / (2 : ℝ) ^ (n + 1) < t then
              A ((k' : ℝ) * T / (2 : ℝ) ^ (n + 1)) t ω else 0)
      rw [h1, hk']
      simp only [↓reduceIte]
      linarith [h0]
  have hrem_le : eLpNorm rem (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Γ₁ * hn ^ β₁) := by
    rcases hk'_cases with hk' | hk'
    · have h0 : rem = 0 := by
        ext ω; dsimp only [rem]
        have hdk : (k' : ℝ) * T / (2 : ℝ) ^ (n + 1) = d k := by
          rw [hk']; simpa using hd_eq k
        have hne : k' ≠ 2 * k + 1 := by omega
        simp only [hdk, hne, ↓reduceIte]; change _ = (0 : ℝ); ring
      rw [h0, eLpNorm_zero]; exact zero_le
    · have hm_le_t : m k ≤ t := by
        have hfl := (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity) :
          (k' : ℝ) ≤ (2 : ℝ) ^ (n + 1) * t / T) hT.le).trans_eq (div_mul_cancel₀ _ hT.ne')
        dsimp only [m]; rw [← hk', div_le_iff₀ (by positivity)]; linarith
      have hd_lt_m : d k < m k := (hdm_lt k).1
      rcases eq_or_lt_of_le hm_le_t with hmt | hmt
      · have h0 : rem = 0 := by
          ext ω; dsimp only [rem]
          have hmk : (k' : ℝ) * T / (2 : ℝ) ^ (n + 1) = m k := by rw [hk']
          rw [hmk, hk', hmt]; simp only [hd_lt_m.trans_eq hmt, ↓reduceIte, lt_self_iff_false]
          change _ = (0 : ℝ); ring
        rw [h0, eLpNorm_zero]; exact zero_le
      · have hreq : rem = fun ω ↦ A (d k) t ω - A (d k) (m k) ω - A (m k) t ω := by
          ext ω; dsimp only [rem]
          have hmk : (k' : ℝ) * T / (2 : ℝ) ^ (n + 1) = m k := by rw [hk']
          rw [hmk, hk']
          simp only [hd_lt_m.trans hmt, ↓reduceIte, hmt]
        rw [hreq]
        refine (hδ₁ (by positivity) hd_lt_m hmt htT).trans (ENNReal.ofReal_le_ofReal ?_)
        have hlen : t - d k ≤ hn := by
          have hdk : d k = (k : ℝ) * hn := by dsimp only [d, hn]; ring
          have h1 : ((k + 1 : ℕ) : ℝ) * hn - (k : ℝ) * hn = hn := by
            rw [Nat.cast_add, Nat.cast_one]; ring
          linarith [hk_hi]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr (hd_lt_m.trans hmt).le)
          hlen (by linarith)) hΓ₁
  have hbulk := eLpNorm_sum_midpoint_coboundary_le (ℱ := ℱ) (P := P) (N := k) hp hα hM hΓ₁ hΓ₂
    hβα hβ₂ hhn le_rfl (by rw [zero_add]; exact hk_lo.trans htT) hA_sm hA_Lp hδ₁ hδ₂
  have hbulk' : eLpNorm (fun ω ↦ ∑ r ∈ Finset.range k, (A (d r) (d (r + 1)) ω - A (d r) (m r) ω -
        A (m r) (d (r + 1)) ω)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (sewingCB1 p M * (k : ℝ) ^ (1 / 2 : ℝ) * (Γ₁ * hn ^ β₁) +
        sewingCB2 p α M η * (k : ℝ) ^ (1 / 2 + γ) * hn ^ (-α) * (Γ₂ * hn ^ β₂)) := by
    refine (le_of_eq ?_).trans hbulk; congr 1; ext ω; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have he1 : (0 : ℝ) + (r : ℝ) * hn = d r := by dsimp only [d, hn]; ring
    have he2 : (0 : ℝ) + ((r : ℝ) + 1 / 2) * hn = m r := by
      dsimp only [m, hn]; rw [pow_succ']; push_cast; ring
    have he3 : (0 : ℝ) + ((r + 1 : ℕ) : ℝ) * hn = d (r + 1) := by
      dsimp only [d, hn]; push_cast; ring
    dsimp only; rw [he1, he2, he3]
  rw [hsplit]
  refine ((eLpNorm_add_le hp_ge1).trans (add_le_add hbulk' hrem_le)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
  have hhn_eq : hn = T * (2 : ℝ) ^ (-(n : ℝ)) := by
    dsimp only [hn]; rw [div_eq_mul_inv, h2n, ← Real.rpow_neg zero_le_two]
  have hp_le : ∀ e : ℝ, δ ≤ e → (2 : ℝ) ^ (-(n : ℝ) * e) ≤ ((2 : ℝ) ^ (-δ)) ^ n := fun e he ↦ by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) n, ← Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith)
  have ht1 : sewingCB1 p M * (k : ℝ) ^ (1 / 2 : ℝ) * (Γ₁ * hn ^ β₁) ≤
      sewingCB1 p M * Γ₁ * T ^ β₁ * ((2 : ℝ) ^ (-δ)) ^ n := by
    have hk12 := Real.rpow_le_rpow (Nat.cast_nonneg k) hk_cast (by positivity : (0 : ℝ) ≤ 1 / 2)
    calc _ ≤ sewingCB1 p M * ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (Γ₁ * hn ^ β₁) := by gcongr
      _ = sewingCB1 p M * Γ₁ * T ^ β₁ * (2 : ℝ) ^ (-(n : ℝ) * (β₁ - 1 / 2)) := by
          rw [h2n, hhn_eq, Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul zero_le_two]
          have hpow : (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) * (2 : ℝ) ^ (-(n : ℝ) * β₁) =
              (2 : ℝ) ^ (-(n : ℝ) * (β₁ - 1 / 2)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
          linear_combination sewingCB1 p M * Γ₁ * T ^ β₁ * hpow
      _ ≤ _ := by gcongr; exact hp_le _ hδ_le_β₁
  have ht2 : sewingCB2 p α M η * (k : ℝ) ^ (1 / 2 + γ) * hn ^ (-α) * (Γ₂ * hn ^ β₂) ≤
      sewingCB2 p α M η * Γ₂ * T ^ (β₂ - α) * ((2 : ℝ) ^ (-δ)) ^ n := by
    have hkg := Real.rpow_le_rpow (Nat.cast_nonneg k) hk_cast (by positivity : 0 ≤ 1 / 2 + γ)
    calc _ = sewingCB2 p α M η * Γ₂ * (k : ℝ) ^ (1 / 2 + γ) * (hn ^ (-α) * hn ^ β₂) := by ring
      _ ≤ sewingCB2 p α M η * Γ₂ * ((2 : ℝ) ^ n) ^ (1 / 2 + γ) * hn ^ (β₂ - α) := by
          rw [show hn ^ (-α) * hn ^ β₂ = hn ^ (β₂ - α) by rw [← Real.rpow_add hhn]; congr 1; ring]
          gcongr
      _ = sewingCB2 p α M η * Γ₂ * T ^ (β₂ - α) *
            (2 : ℝ) ^ (-(n : ℝ) * ((β₂ - α) - (1 / 2 + γ))) := by
          rw [h2n, hhn_eq, Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul zero_le_two]
          have hpow : (2 : ℝ) ^ ((n : ℝ) * (1 / 2 + γ)) * (2 : ℝ) ^ (-(n : ℝ) * (β₂ - α)) =
              (2 : ℝ) ^ (-(n : ℝ) * ((β₂ - α) - (1 / 2 + γ))) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          linear_combination sewingCB2 p α M η * Γ₂ * T ^ (β₂ - α) * hpow
      _ ≤ _ := by gcongr; exact hp_le _ (hδ_le_η.trans hexp_gap)
  have ht3 : Γ₁ * hn ^ β₁ ≤ Γ₁ * T ^ β₁ * ((2 : ℝ) ^ (-δ)) ^ n := by
    rw [hhn_eq, Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul zero_le_two, ← mul_assoc]
    gcongr; exact hp_le β₁ (hδ_le_β₁.trans (by linarith))
  linarith

lemma exists_shifted_sewing_process {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₁ β₂ M Γ₁ Γ₂ : ℝ} (hT : 0 < T) (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M)
    (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → StronglyMeasurable[ℱ t] (A s t))
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (hδ₁ : ∀ ⦃s u t⦄, 0 ≤ s → s < u → u < t → t ≤ T →
      eLpNorm (fun ω ↦ A s t ω - A s u ω - A u t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₁ * (t - s) ^ β₁))
    (hδ₂ : ∀ ⦃v s u t⦄, 0 ≤ v → v < s → s < u → u < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[fun ω ↦ A s t ω - A s u ω - A u t ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂)) :
    ∃ 𝒜 : ℝ → Ω → ℝ, 𝒜 0 = 0 ∧
      (∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜 t) ∧ MemLp (𝒜 t) (ENNReal.ofReal p) P) ∧
      (∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
        eLpNorm (fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (shiftedSewingConst₁ p α β₁ β₂ M *
            (Γ₁ * (t - s) ^ β₁ + Γ₂ * (t - s) ^ (β₂ - α)))) ∧
      (∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
        eLpNorm (P[fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω | ℱ v]) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (shiftedSewingConst₂ β₂ * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_ge1⟩
  have hδ_pos := shiftedSewingExponent_pos hβ₁ hβα hβ₂
  have hmem : ∀ t ∈ Icc 0 T, ∀ n, MemLp (approxSum A T n t) (ENNReal.ofReal p) P :=
    fun t ht n ↦ (approxSum_sm_and_memLp hT hA_sm hA_Lp ht.1 ht.2 n).2
  have hex : ∀ t : ℝ, ∀ ht : t ∈ Icc 0 T, ∃ L : Lp ℝ (ENNReal.ofReal p) P,
      Tendsto (fun n ↦ (hmem t ht n).toLp (approxSum A T n t)) atTop (nhds L) := by
    intro t ht
    obtain ⟨C, hC, hstep⟩ := approxSum_sub_succ_le hT hp hα hM hΓ₁ hΓ₂ hβ₁ hβα hβ₂
      hA_sm hA_Lp hδ₁ hδ₂ ht.1 ht.2
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ((2 : ℝ) ^
      (-shiftedSewingExponent α β₁ β₂)) C (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (by linarith)) fun n ↦ ?_)
    rw [Lp.dist_def]
    have hae : (⇑((hmem t ht n).toLp (approxSum A T n t)) -
        ⇑((hmem t ht (n + 1)).toLp (approxSum A T (n + 1) t))) =ᵐ[P]
        fun ω ↦ approxSum A T n t ω - approxSum A T (n + 1) t ω := by
      filter_upwards [(hmem t ht n).coeFn_toLp, (hmem t ht (n + 1)).coeFn_toLp] with ω h1 h2
      simp [h1, h2]
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hstep n)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC (pow_nonneg (by positivity) n)))
  classical
  let 𝒜 : ℝ → Ω → ℝ := fun t ↦ if ht : t ∈ Icc 0 T ∧ t ≠ 0 then
    P[⇑(hex t ht.1).choose | ℱ t] else 0
  have h𝒜0 : 𝒜 0 = 0 := by ext ω; simp [𝒜]
  have h𝒜_reg : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜 t) ∧ MemLp (𝒜 t) (ENNReal.ofReal p) P :=
    fun t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0; rw [h𝒜0]; exact ⟨stronglyMeasurable_const, MemLp.zero⟩
      · have hcond : t ∈ Icc 0 T ∧ t ≠ 0 := ⟨ht, ht0⟩
        have h𝒜t : 𝒜 t = P[⇑(hex t ht).choose | ℱ t] := by
          dsimp only [𝒜]; split_ifs; rfl
        rw [h𝒜t]; exact ⟨stronglyMeasurable_condExp, (Lp.memLp _).condExp hp_ge1⟩
  have h𝒜_tend : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ (eLpNorm (fun ω ↦ approxSum A T n t ω - 𝒜 t ω)
      (ENNReal.ofReal p) P).toReal) atTop (nhds 0) := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0
      have h0 : ∀ n, (fun ω ↦ approxSum A T n 0 ω - 𝒜 0 ω) = 0 := fun n ↦ by
        ext ω; simp [approxSum, h𝒜0]
      simp [h0]
    · have hcond : t ∈ Icc 0 T ∧ t ≠ 0 := ⟨ht, ht0⟩
      have h𝒜t : 𝒜 t = P[⇑(hex t ht).choose | ℱ t] := by
        dsimp only [𝒜]; split_ifs; rfl
      simp_rw [h𝒜t]
      exact tendsto_eLpNorm_sub_condExp_of_tendsto_toLp (ℱ.le t) hp1
        (fun n ↦ (approxSum_sm_and_memLp hT hA_sm hA_Lp ht.1 ht.2 n).1) (hmem t ht)
        (hex t ht).choose_spec
  have hdiff_tend : ∀ {s t}, 0 ≤ s → s < t → t ≤ T →
      Tendsto (fun n ↦ (eLpNorm (fun ω ↦ (approxSum A T n t ω - approxSum A T n s ω - A s t ω) -
        (𝒜 t ω - 𝒜 s ω - A s t ω)) (ENNReal.ofReal p) P).toReal) atTop (nhds 0) := by
    intro s t hs hst ht
    have h1 := (h𝒜_tend t ⟨hs.trans hst.le, ht⟩).add (h𝒜_tend s ⟨hs, hst.le.trans ht⟩)
    rw [add_zero] at h1
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) h1
    rw [show (fun ω ↦ (approxSum A T n t ω - approxSum A T n s ω - A s t ω) -
        (𝒜 t ω - 𝒜 s ω - A s t ω)) =
        (fun ω ↦ approxSum A T n t ω - 𝒜 t ω) - fun ω ↦ approxSum A T n s ω - 𝒜 s ω by
      ext ω; simp only [Pi.sub_apply]; ring]
    have hmt :=
      ((hmem t ⟨hs.trans hst.le, ht⟩ n).sub (h𝒜_reg t ⟨hs.trans hst.le, ht⟩).2).eLpNorm_ne_top
    have hms :=
      ((hmem s ⟨hs, hst.le.trans ht⟩ n).sub (h𝒜_reg s ⟨hs, hst.le.trans ht⟩).2).eLpNorm_ne_top
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmt, hms⟩) (eLpNorm_sub_le hp_ge1)).trans_eq
      (ENNReal.toReal_add hmt hms)
  have hident : ∀ {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (n : ℕ),
      2 * T / (2 : ℝ) ^ n < t - s →
      let i := Nat.floor ((2 : ℝ) ^ n * s / T); let j := Nat.floor ((2 : ℝ) ^ n * t / T)
      let d := fun r : ℕ ↦ (r : ℝ) * T / (2 : ℝ) ^ n
      i + 1 < j ∧ s < d (i + 1) ∧ d (i + 1) < d j ∧ d j ≤ t ∧ d i ≤ s ∧
      (∀ ω, approxSum A T n t ω - approxSum A T n s ω - A s t ω =
        -(A (d (i + 1)) (d j) ω - ∑ r ∈ Finset.range (j - (i + 1)),
            A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
              (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ)) ω) -
        (A (d (i + 1)) t ω - A (d (i + 1)) (d j) ω - (if d j < t then A (d j) t ω else 0)) -
        (A s t ω - A s (d (i + 1)) ω - A (d (i + 1)) t ω) +
        (A (d i) (d (i + 1)) ω - (if d i < s then A (d i) s ω else 0) - A s (d (i + 1)) ω)) := by
    intro s t hs hst ht n hsmall i j d
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdi_le : d i ≤ s := by
      dsimp only [d]; rw [div_le_iff₀ h2n]
      have hfl := (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity) :
        (i : ℝ) ≤ (2 : ℝ) ^ n * s / T) hT.le).trans_eq (div_mul_cancel₀ _ hT.ne')
      linarith [hfl]
    have hs_lt : s < d (i + 1) := by
      dsimp only [d]; rw [lt_div_iff₀ h2n, Nat.cast_add, Nat.cast_one]
      have hfl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((2 : ℝ) ^ n * s / T)) hT
      rw [div_mul_cancel₀ _ hT.ne'] at hfl
      linarith [hfl]
    have ht0 : 0 ≤ t := hs.trans hst.le
    have hdj_le : d j ≤ t := by
      dsimp only [d]; rw [div_le_iff₀ h2n]
      have hfl := (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity) :
        (j : ℝ) ≤ (2 : ℝ) ^ n * t / T) hT.le).trans_eq (div_mul_cancel₀ _ hT.ne')
      linarith [hfl]
    have ht_lt : t < d (j + 1) := by
      dsimp only [d]; rw [lt_div_iff₀ h2n, Nat.cast_add, Nat.cast_one]
      have hfl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((2 : ℝ) ^ n * t / T)) hT
      rw [div_mul_cancel₀ _ hT.ne'] at hfl
      linarith [hfl]
    have hab_lt : d (i + 1) < d j := by
      have h1 : d (i + 1) - d i = T / (2 : ℝ) ^ n := by dsimp only [d]; push_cast; ring
      have h2 : d (j + 1) - d j = T / (2 : ℝ) ^ n := by dsimp only [d]; push_cast; ring
      have h2eq : 2 * T / (2 : ℝ) ^ n = T / (2 : ℝ) ^ n + T / (2 : ℝ) ^ n := by ring
      linarith
    have hij : i + 1 < j := by
      by_contra hle
      have hji : (j : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hle
      have hd_le : d j ≤ d (i + 1) := by
        dsimp only [d]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hji hT.le) h2n.le
      linarith
    refine ⟨hij, hs_lt, hab_lt, hdj_le, hdi_le, fun ω ↦ ?_⟩
    have hgrid : ∀ r : ℕ, d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ) =
        d (r + (i + 1)) := fun r ↦ by
      have hne : ((j - (i + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : j - (i + 1) ≠ 0)
      have hdj_sub : d j - d (i + 1) = ((j - (i + 1) : ℕ) : ℝ) * T / (2 : ℝ) ^ n := by
        dsimp only [d]; rw [Nat.cast_sub hij.le]; ring
      rw [hdj_sub]; dsimp only [d]; push_cast; field_simp [hne, h2n.ne']; ring
    have hsum_eq : ∑ r ∈ Finset.range (j - (i + 1)),
        A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
          (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ)) ω =
        (∑ r ∈ Finset.range j, A (d r) (d (r + 1)) ω) -
        (∑ r ∈ Finset.range i, A (d r) (d (r + 1)) ω) - A (d i) (d (i + 1)) ω := by
      simp_rw [hgrid, show ∀ r : ℕ, r + 1 + (i + 1) = (r + (i + 1)) + 1 by intro; omega]
      rw [← sum_Ico_eq_sum_range_add (fun r ↦ A (d r) (d (r + 1)) ω) hij.le]
      have h1 := Finset.sum_range_add_sum_Ico (fun r ↦ A (d r) (d (r + 1)) ω) hij.le
      rw [Finset.sum_range_succ] at h1; linarith
    rw [hsum_eq]; dsimp only [approxSum, d]; ring
  have hpow_zero : Tendsto (fun n : ℕ ↦ T / (2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul T
  refine ⟨𝒜, h𝒜0, h𝒜_reg, ?_, ?_⟩
  · intro s t hs hst ht
    have hts : 0 < t - s := sub_pos.mpr hst
    have hε : Tendsto (fun n : ℕ ↦ Γ₁ * (T / (2 : ℝ) ^ n) ^ β₁) atTop (nhds 0) := by
      have :=
        (Real.continuousAt_rpow_const (0 : ℝ) β₁ (Or.inr (by linarith))).tendsto.comp hpow_zero
      rw [Real.zero_rpow (by linarith)] at this; simpa using this.const_mul Γ₁
    refine eLpNorm_le_of_tendsto_zero hp1 (by
        have := shiftedSewingConst₁_pos (p := p) (M := M) hβ₁ hβα hβ₂; positivity)
      (fun _ ↦ by positivity)
      (fun n ↦ ((hmem t ⟨hs.trans hst.le, ht⟩ n).sub (hmem s ⟨hs, hst.le.trans ht⟩ n)).sub
        (hA_Lp hs hst ht))
      (((h𝒜_reg t ⟨hs.trans hst.le, ht⟩).2.sub (h𝒜_reg s ⟨hs, hst.le.trans ht⟩).2).sub
        (hA_Lp hs hst ht)) hε (hdiff_tend hs hst ht) ?_
    have hev : ∀ᶠ n in atTop, 2 * T / (2 : ℝ) ^ n < t - s :=
      (by simpa [mul_div_assoc] using hpow_zero.const_mul 2 :
        Tendsto (fun n : ℕ ↦ 2 * T / (2 : ℝ) ^ n) atTop (nhds 0)).eventually (gt_mem_nhds hts)
    filter_upwards [hev] with n hn
    obtain ⟨hij, hs_lt, hab_lt, hdj_le, hdi_le, hid⟩ := hident hs hst ht n hn
    set i := Nat.floor ((2 : ℝ) ^ n * s / T); set j := Nat.floor ((2 : ℝ) ^ n * t / T)
    set d := fun r : ℕ ↦ (r : ℝ) * T / (2 : ℝ) ^ n
    have h1 : eLpNorm (fun ω ↦ -(A (d (i + 1)) (d j) ω - ∑ r ∈ Finset.range (j - (i + 1)),
        A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
          (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) /
            ((j - (i + 1) : ℕ) : ℝ)) ω))
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((shiftedSewingConst₁ p α β₁ β₂ M - 2) *
          (Γ₁ * (t - s) ^ β₁ + Γ₂ * (t - s) ^ (β₂ - α))) := by
      have hneg : eLpNorm (fun ω ↦ -(A (d (i + 1)) (d j) ω - ∑ r ∈ Finset.range (j - (i + 1)),
          A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
            (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) /
              ((j - (i + 1) : ℕ) : ℝ)) ω))
          (ENNReal.ofReal p) P =
          eLpNorm (fun ω ↦ A (d (i + 1)) (d j) ω - ∑ r ∈ Finset.range (j - (i + 1)),
            A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
              (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) /
                ((j - (i + 1) : ℕ) : ℝ)) ω)
            (ENNReal.ofReal p) P := eLpNorm_neg _ _ _
      rw [hneg]
      refine (eLpNorm_uniformSum_le hp hα hM hΓ₁ hΓ₂ hβ₁ hβα hβ₂ hA_sm hA_Lp hδ₁ hδ₂
        (j - (i + 1)) (by omega) (hs.trans hs_lt.le) hab_lt (hdj_le.trans ht)).1.trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hC := sub_nonneg.mpr (shiftedSewingConst₁_ge_two (p := p) (M := M) hβ₁ hβα hβ₂)
      have hlen_lt : d j - d (i + 1) ≤ t - s := by linarith
      have hb1 := Real.rpow_le_rpow (sub_nonneg.mpr hab_lt.le) hlen_lt (by linarith : 0 ≤ β₁)
      have hb2 := Real.rpow_le_rpow (sub_nonneg.mpr hab_lt.le) hlen_lt (by linarith : 0 ≤ β₂ - α)
      gcongr
    have h2 : eLpNorm (fun ω ↦ A (d (i + 1)) t ω - A (d (i + 1)) (d j) ω -
        (if d j < t then A (d j) t ω else 0)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₁ * (t - s) ^ β₁) := by
      rcases eq_or_lt_of_le hdj_le with hjt | hjt
      · simp [hjt]
      · simp only [hjt, ↓reduceIte]
        exact (hδ₁ (hs.trans hs_lt.le) hab_lt hjt ht).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
            hΓ₁))
    have h3 : eLpNorm (fun ω ↦ A s t ω - A s (d (i + 1)) ω - A (d (i + 1)) t ω)
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Γ₁ * (t - s) ^ β₁) :=
      hδ₁ hs hs_lt (hab_lt.trans_le hdj_le) ht
    have h4 : eLpNorm (fun ω ↦ A (d i) (d (i + 1)) ω - (if d i < s then A (d i) s ω else 0) -
        A s (d (i + 1)) ω) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Γ₁ * (T / (2 : ℝ) ^ n) ^ β₁) := by
      rcases eq_or_lt_of_le hdi_le with his | his
      · simp [his]
      · simp only [his, ↓reduceIte]
        have hlen : d (i + 1) - d i = T / (2 : ℝ) ^ n := by dsimp only [d]; push_cast; ring
        simpa [hlen] using hδ₁ (by positivity) his hs_lt ((hab_lt.trans_le hdj_le).le.trans ht)
    have hrew : approxSum A T n t - approxSum A T n s - A s t =
        ((fun ω ↦ -(A (d (i + 1)) (d j) ω - ∑ r ∈ Finset.range (j - (i + 1)),
            A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
              (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ)) ω)) -
        (fun ω ↦ A (d (i + 1)) t ω - A (d (i + 1)) (d j) ω -
          (if d j < t then A (d j) t ω else 0)) -
        (fun ω ↦ A s t ω - A s (d (i + 1)) ω - A (d (i + 1)) t ω)) +
        fun ω ↦ A (d i) (d (i + 1)) ω - (if d i < s then A (d i) s ω else 0) -
          A s (d (i + 1)) ω := by ext ω; exact hid ω
    rw [hrew]
    refine ((eLpNorm_add_le hp_ge1).trans (add_le_add ((eLpNorm_sub_le hp_ge1).trans
      (add_le_add ((eLpNorm_sub_le hp_ge1).trans (add_le_add h1 h2)) h3)) h4)).trans ?_
    have hC := sub_nonneg.mpr (shiftedSewingConst₁_ge_two (p := p) (M := M) hβ₁ hβα hβ₂)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 2 * (Γ₂ * (t - s) ^ (β₂ - α)) := by positivity
    linarith
  · intro v s t hv hvs hst ht hsh
    have hts : 0 < t - s := sub_pos.mpr hst
    have hsv : 0 < s - v := sub_pos.mpr hvs
    have hε : Tendsto (fun n : ℕ ↦ Γ₂ * ((s - v) / 2) ^ (-α) * (T / (2 : ℝ) ^ n) ^ β₂)
        atTop (nhds 0) := by
      have :=
        (Real.continuousAt_rpow_const (0 : ℝ) β₂ (Or.inr (by linarith))).tendsto.comp hpow_zero
      rw [Real.zero_rpow (by linarith)] at this
      simpa using this.const_mul (Γ₂ * ((s - v) / 2) ^ (-α))
    have hce_tend : Tendsto (fun n ↦ (eLpNorm (fun ω ↦
        P[fun ω' ↦ approxSum A T n t ω' - approxSum A T n s ω' - A s t ω' | ℱ v] ω -
        P[fun ω' ↦ 𝒜 t ω' - 𝒜 s ω' - A s t ω' | ℱ v] ω) (ENNReal.ofReal p) P).toReal)
        atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
        (hdiff_tend (hv.trans hvs.le) hst ht)
      have h1 := ((hmem t ⟨hv.trans (hvs.le.trans hst.le), ht⟩ n).sub
        (hmem s ⟨hv.trans hvs.le, hst.le.trans ht⟩ n)).sub (hA_Lp (hv.trans hvs.le) hst ht)
      have h2 := ((h𝒜_reg t ⟨hv.trans (hvs.le.trans hst.le), ht⟩).2.sub
        (h𝒜_reg s ⟨hv.trans hvs.le, hst.le.trans ht⟩).2).sub (hA_Lp (hv.trans hvs.le) hst ht)
      have hsub := condExp_sub (h1.integrable hp_ge1) (h2.integrable hp_ge1) (ℱ v)
      have hle : eLpNorm (fun ω ↦ P[fun ω' ↦ approxSum A T n t ω' - approxSum A T n s ω' -
            A s t ω' | ℱ v] ω - P[fun ω' ↦ 𝒜 t ω' - 𝒜 s ω' - A s t ω' | ℱ v] ω)
          (ENNReal.ofReal p) P ≤ eLpNorm (fun ω ↦ (approxSum A T n t ω - approxSum A T n s ω -
            A s t ω) - (𝒜 t ω - 𝒜 s ω - A s t ω)) (ENNReal.ofReal p) P := by
        change eLpNorm (P[approxSum A T n t - approxSum A T n s - A s t | ℱ v] -
          P[𝒜 t - 𝒜 s - A s t | ℱ v]) (ENNReal.ofReal p) P ≤ _
        rw [← eLpNorm_congr_ae hsub]; exact eLpNorm_condExp_le_eLpNorm _ hp_ge1
      exact ENNReal.toReal_mono (h1.sub h2).eLpNorm_ne_top hle
    refine eLpNorm_le_of_tendsto_zero hp1 (by
        have := shiftedSewingConst₂_pos hβ₂; positivity) (fun _ ↦ by positivity)
      (fun n ↦ (((hmem t ⟨hv.trans (hvs.le.trans hst.le), ht⟩ n).sub
        (hmem s ⟨hv.trans hvs.le, hst.le.trans ht⟩ n)).sub
        (hA_Lp (hv.trans hvs.le) hst ht)).condExp hp_ge1)
      ((((h𝒜_reg t ⟨hv.trans (hvs.le.trans hst.le), ht⟩).2.sub
        (h𝒜_reg s ⟨hv.trans hvs.le, hst.le.trans ht⟩).2).sub
        (hA_Lp (hv.trans hvs.le) hst ht)).condExp hp_ge1) hε hce_tend ?_
    have hev1 : ∀ᶠ n in atTop, 2 * T / (2 : ℝ) ^ n < t - s :=
      (by simpa [mul_div_assoc] using hpow_zero.const_mul 2 :
        Tendsto (fun n : ℕ ↦ 2 * T / (2 : ℝ) ^ n) atTop (nhds 0)).eventually (gt_mem_nhds hts)
    have hev2 : ∀ᶠ n in atTop, max 2 (2 * M) * (T / (2 : ℝ) ^ n) < s - v :=
      (by simpa using hpow_zero.const_mul (max 2 (2 * M)) :
        Tendsto (fun n : ℕ ↦ max 2 (2 * M) * (T / (2 : ℝ) ^ n)) atTop (nhds 0)).eventually
        (gt_mem_nhds hsv)
    filter_upwards [hev1, hev2] with n hn1 hn2
    obtain ⟨hij, hs_lt, hab_lt, hdj_le, hdi_le, hid⟩ := hident (hv.trans hvs.le) hst ht n hn1
    set i := Nat.floor ((2 : ℝ) ^ n * s / T); set j := Nat.floor ((2 : ℝ) ^ n * t / T)
    set d := fun r : ℕ ↦ (r : ℝ) * T / (2 : ℝ) ^ n
    let T1 : Ω → ℝ := fun ω ↦ -(A (d (i + 1)) (d j) ω - ∑ r ∈ Finset.range (j - (i + 1)),
      A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
        (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ)) ω)
    let T2 : Ω → ℝ := fun ω ↦ A (d (i + 1)) t ω - A (d (i + 1)) (d j) ω -
      (if d j < t then A (d j) t ω else 0)
    let T3 : Ω → ℝ := fun ω ↦ A s t ω - A s (d (i + 1)) ω - A (d (i + 1)) t ω
    let T4 : Ω → ℝ := fun ω ↦ A (d i) (d (i + 1)) ω - (if d i < s then A (d i) s ω else 0) -
      A s (d (i + 1)) ω
    have hT1_int : Integrable T1 P := ((hA_Lp (hv.trans (hvs.le.trans hs_lt.le)) hab_lt
      (hdj_le.trans ht)).sub (memLp_finsetSum _ fun r hr ↦ by
        have hpos : (0 : ℝ) < ((j - (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < j - (i + 1))
        have hle1 : d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ) <
            d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ) := by
          gcongr; exact_mod_cast Nat.lt_succ_self r
        have hle2 : d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ) ≤
            d j := by
          have hr1 : ((r + 1 : ℕ) : ℝ) ≤ ((j - (i + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr)
          have hmul : ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ) ≤
              d j - d (i + 1) :=
            (div_le_iff₀ hpos).mpr (by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hab_lt.le))
          linarith
        exact hA_Lp (by positivity) hle1 (hle2.trans (hdj_le.trans ht)))).neg.integrable hp_ge1
    have hT2_int : Integrable T2 P := by
      rcases eq_or_lt_of_le hdj_le with hjt | hjt
      · simp [T2, hjt]
      · simp only [T2, hjt, ↓reduceIte]
        exact (((hA_Lp (by positivity) (hab_lt.trans hjt) ht).sub
          (hA_Lp (by positivity) hab_lt (hjt.le.trans ht))).sub
          (hA_Lp (by positivity) hjt ht)).integrable hp_ge1
    have hT3_int : Integrable T3 P := (((hA_Lp (hv.trans hvs.le) hst ht).sub
      (hA_Lp (hv.trans hvs.le) hs_lt ((hab_lt.trans_le hdj_le).le.trans ht))).sub
      (hA_Lp (by positivity) (hab_lt.trans_le hdj_le) ht)).integrable hp_ge1
    have hT4_int : Integrable T4 P := by
      rcases eq_or_lt_of_le hdi_le with his | his
      · simp [T4, his]
      · simp only [T4, his, ↓reduceIte]
        exact (((hA_Lp (by positivity) (his.trans hs_lt) ((hab_lt.trans_le hdj_le).le.trans ht)).sub
          (hA_Lp (by positivity) his (hst.le.trans ht))).sub
          (hA_Lp (hv.trans hvs.le) hs_lt ((hab_lt.trans_le hdj_le).le.trans ht))).integrable hp_ge1
    have hce_dec : P[fun ω ↦ approxSum A T n t ω - approxSum A T n s ω - A s t ω | ℱ v] =ᵐ[P]
        fun ω ↦ P[T1 | ℱ v] ω - P[T2 | ℱ v] ω - P[T3 | ℱ v] ω + P[T4 | ℱ v] ω := by
      rw [show (fun ω ↦ approxSum A T n t ω - approxSum A T n s ω - A s t ω) =
          (T1 - T2 - T3) + T4 by ext ω; exact hid ω]
      filter_upwards [condExp_add ((hT1_int.sub hT2_int).sub hT3_int) hT4_int (ℱ v),
        condExp_sub (hT1_int.sub hT2_int) hT3_int (ℱ v),
        condExp_sub hT1_int hT2_int (ℱ v)] with ω hadd hsub1 hsub2
      simp only [hadd, Pi.add_apply, hsub1, Pi.sub_apply, hsub2]
    have h1 : eLpNorm (P[T1 | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((shiftedSewingConst₂ β₂ - 2) * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂) := by
      rw [show T1 = -(fun ω ↦ A (d (i + 1)) (d j) ω - ∑ r ∈ Finset.range (j - (i + 1)),
        A (d (i + 1) + (r : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ))
          (d (i + 1) + ((r + 1 : ℕ) : ℝ) * (d j - d (i + 1)) / ((j - (i + 1) : ℕ) : ℝ)) ω) by rfl,
        eLpNorm_congr_ae (condExp_neg _ _), eLpNorm_neg]
      have hlen1 : d j - d (i + 1) ≤ t - s := by linarith
      have hsh1 : M * (d j - d (i + 1)) ≤ d (i + 1) - v :=
        (mul_le_mul_of_nonneg_left hlen1 hM.le).trans (by linarith)
      refine ((eLpNorm_uniformSum_le hp hα hM hΓ₁ hΓ₂ hβ₁ hβα hβ₂ hA_sm hA_Lp hδ₁ hδ₂
        (j - (i + 1)) (by omega) (hs_lt.trans_le' (hv.trans hvs.le)).le hab_lt
        (hdj_le.trans ht)).2 v hv (hvs.trans hs_lt) hsh1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hC := sub_nonneg.mpr (shiftedSewingConst₂_ge_two hβ₂)
      have hsv1 := Real.rpow_le_rpow_of_nonpos hsv (by linarith : s - v ≤ d (i + 1) - v)
        (neg_nonpos.mpr hα)
      have hpow1 := Real.rpow_le_rpow (sub_nonneg.mpr hab_lt.le) hlen1 (by linarith : 0 ≤ β₂)
      have hnn1 : 0 ≤ (d j - d (i + 1)) ^ β₂ := Real.rpow_nonneg (sub_nonneg.mpr hab_lt.le) _
      gcongr
    have h2 : eLpNorm (P[T2 | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂) := by
      rcases eq_or_lt_of_le hdj_le with hjt | hjt
      · simp [T2, hjt]
      · simp only [T2, hjt, ↓reduceIte]
        have hlen_le : t - d (i + 1) ≤ t - s := by linarith
        have hsh2 : M * (t - d (i + 1)) ≤ d (i + 1) - v :=
          (mul_le_mul_of_nonneg_left hlen_le hM.le).trans (by linarith)
        refine (hδ₂ hv (hvs.trans hs_lt) hab_lt hjt ht hsh2).trans (ENNReal.ofReal_le_ofReal ?_)
        have hsv2 := Real.rpow_le_rpow_of_nonpos hsv (by linarith : s - v ≤ d (i + 1) - v)
          (neg_nonpos.mpr hα)
        have hpow2 := Real.rpow_le_rpow (sub_nonneg.mpr (hab_lt.trans hjt).le) hlen_le
          (by linarith : 0 ≤ β₂)
        have hnn2 : 0 ≤ (t - d (i + 1)) ^ β₂ :=
          Real.rpow_nonneg (sub_nonneg.mpr (hab_lt.trans hjt).le) _
        gcongr
    have h3 : eLpNorm (P[T3 | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂) :=
      hδ₂ hv hvs hs_lt (hab_lt.trans_le hdj_le) ht hsh
    have h4 : eLpNorm (P[T4 | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * ((s - v) / 2) ^ (-α) * (T / (2 : ℝ) ^ n) ^ β₂) := by
      rcases eq_or_lt_of_le hdi_le with his | his
      · simp [T4, his]
      · simp only [T4, his, ↓reduceIte]
        have hlen : d (i + 1) - d i = T / (2 : ℝ) ^ n := by dsimp only [d]; push_cast; ring
        have h2T : 2 * (T / (2 : ℝ) ^ n) < s - v :=
          (mul_le_mul_of_nonneg_right (le_max_left 2 (2 * M)) (by positivity)).trans_lt hn2
        have h2MT : 2 * M * (T / (2 : ℝ) ^ n) < s - v :=
          (mul_le_mul_of_nonneg_right (le_max_right 2 (2 * M)) (by positivity)).trans_lt hn2
        have hdi_v : (s - v) / 2 ≤ d i - v := by linarith
        have hsh4 : M * (d (i + 1) - d i) ≤ d i - v := by rw [hlen]; linarith
        refine (hδ₂ hv (by linarith) his hs_lt ((hab_lt.trans_le hdj_le).le.trans ht) hsh4).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [hlen]
        have hsv4 := Real.rpow_le_rpow_of_nonpos (half_pos hsv) hdi_v (neg_nonpos.mpr hα)
        gcongr
    have hcongr : eLpNorm P[approxSum A T n t - approxSum A T n s - A s t | ℱ v]
        (ENNReal.ofReal p) P =
        eLpNorm (fun ω ↦ P[T1 | ℱ v] ω - P[T2 | ℱ v] ω - P[T3 | ℱ v] ω + P[T4 | ℱ v] ω)
          (ENNReal.ofReal p) P := eLpNorm_congr_ae hce_dec
    rw [hcongr]
    refine ((eLpNorm_add_le hp_ge1).trans (add_le_add ((eLpNorm_sub_le hp_ge1).trans
      (add_le_add ((eLpNorm_sub_le hp_ge1).trans (add_le_add h1 h2)) h3)) h4)).trans ?_
    have hC := sub_nonneg.mpr (shiftedSewingConst₂_ge_two hβ₂)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end DyadicSewingConstruction

end ProbabilityTheory
