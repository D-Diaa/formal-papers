module

public import PaperLib.Probability.SingularSPDE.PamProduct

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Duhamel Heat Integral and Parabolic Schauder Theory

Under standard Lean axioms, completeness of periodic Besov–Hölder spaces
$\mathcal{C}^\beta(\mathbb{T}^2)$, modewise
and blockwise calculus for `torusDuhamelIntegral`, sharp weighted parabolic Schauder estimates,
zero-loss time-Hölder bounds, and Besov continuity on $(0, T]$ and $[0, T]$ (including the sharp
little-Besov $t \to 0^+$ limit for paraproduct Duhamel integrals).
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Temperate Bounds, Interpolation, Compactness, and Completeness -/

section BesovCompleteness

/-- Uniform polynomial Fourier coefficient bound for distributions in $\mathcal{C}^\beta$. -/
theorem exists_temperate_bound_of_memTorusBesovHolder {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (β : ℝ) :
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ v : TorusDistribution 2, MemTorusBesovHolder χ ϱ β v →
      ∀ k : Fin 2 → ℤ, ‖v.val k‖ ≤ C * torusBesovNorm χ ϱ β v * (1 + ‖torusFreqVec k‖) ^ M := by
  let M : ℕ := Nat.ceil |β|
  have hM_abs : |β| ≤ (M : ℝ) := Nat.le_ceil |β|
  refine ⟨M, 2 * (2 : ℝ) ^ M, by positivity, fun v hv k ↦ ?_⟩
  let S : Finset ℕ := (Finset.range (2 * Nat.ceil (‖torusFreqVec k‖) + 4)).filter
    fun n ↦ lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) ≠ 0
  have hS : ∀ n : ℕ, n ∉ S → lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) = 0 := fun n hn ↦ by
    by_contra hne
    apply hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hne⟩
    by_contra hge; push Not at hge
    have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) hne).1
    have hpow : ((n - 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by
      rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      have h1 : (n - 1 : ℕ) + 1 ≤ 2 ^ (n - 1) := Nat.lt_two_pow_self
      exact_mod_cast h1
    have hceil : ‖torusFreqVec k‖ ≤ (Nat.ceil (‖torusFreqVec k‖) : ℝ) := Nat.le_ceil _
    have hn1 : 2 * (Nat.ceil (‖torusFreqVec k‖) : ℝ) + 3 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : 2 * Nat.ceil (‖torusFreqVec k‖) + 3 ≤ n - 1 := by omega
      exact_mod_cast this
    linarith
  have hsum1 : ∑ n ∈ S, (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k =
      v.val k := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    have h1 := (hasSum_lpSymbol_shifted hLP (torusFreqVec k)).tsum_eq
    rw [tsum_eq_sum hS] at h1
    rw [h1, Complex.ofReal_one, one_mul]
  have hcard : (S.card : ℝ) ≤ 2 := by
    rcases S.eq_empty_or_nonempty with hEmp | hNe
    · simp [hEmp]
    · let m0 : ℕ := S.min' hNe
      have hm0_mem : m0 ∈ S := Finset.min'_mem S hNe
      have hm0_ne : lpSymbol χ ϱ ((m0 : ℤ) - 1) (torusFreqVec k) ≠ 0 :=
        (Finset.mem_filter.mp hm0_mem).2
      have hsub : S ⊆ {m0, m0 + 1} := fun n hn ↦ by
        have hle : m0 ≤ n := Finset.min'_le S n hn
        have hn_ne : lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) ≠ 0 :=
          (Finset.mem_filter.mp hn).2
        have hlt2 : |((n : ℤ) - 1) - ((m0 : ℤ) - 1)| < 2 := by
          by_contra hge; push Not at hge
          have h0 := lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two hLP hge (torusFreqVec k)
          exact mul_ne_zero hn_ne hm0_ne h0
        have hn_le : n ≤ m0 + 1 := by rw [abs_lt] at hlt2; omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hc : S.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      exact_mod_cast hc
  have hterm : ∀ n ∈ S,
      ‖(lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k‖ ≤
        (2 : ℝ) ^ M * torusBesovNorm χ ϱ β v * (1 + ‖torusFreqVec k‖) ^ M := fun n hn ↦ by
    have hn_ne : lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) ≠ 0 :=
      (Finset.mem_filter.mp hn).2
    have hsup := (torusLPBlockSupNorm_le_iff χ ϱ ((n : ℤ) - 1) v).mpr
      (hv.norm_torusLPBlock_le (j := (n : ℤ) - 1) (by omega))
    have hbase : ‖(lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k‖ ≤
        torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * β) :=
      (norm_lpSymbol_mul_val_le_supNorm hLP _ v k).trans hsup
    have hpow_le : (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * β) ≤
        (2 : ℝ) ^ M * (1 + ‖torusFreqVec k‖) ^ M := by
      have h1k : 1 ≤ 1 + ‖torusFreqVec k‖ := le_add_of_nonneg_right (norm_nonneg _)
      rcases eq_or_ne n 0 with rfl | hn0
      · have hexp : -((((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * β ≤ (M : ℝ) := by
          simp only [Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
          exact (le_abs_self β).trans hM_abs
        calc (2 : ℝ) ^ (-((((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * β)
            ≤ (2 : ℝ) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
          _ = (2 : ℝ) ^ M := Real.rpow_natCast 2 M
          _ ≤ (2 : ℝ) ^ M * (1 + ‖torusFreqVec k‖) ^ M :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1k)
      · have hj0 : 0 ≤ (n : ℤ) - 1 := by omega
        have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP hj0 hn_ne).1
        have h2j : (2 : ℝ) ^ ((n : ℤ) - 1) ≤ 2 * (1 + ‖torusFreqVec k‖) := by linarith
        have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := one_le_zpow₀ one_le_two hj0
        have heq_rpow : (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * β) =
            ((2 : ℝ) ^ ((n : ℤ) - 1)) ^ (-β) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
        rw [heq_rpow]
        calc ((2 : ℝ) ^ ((n : ℤ) - 1)) ^ (-β)
            ≤ ((2 : ℝ) ^ ((n : ℤ) - 1)) ^ (M : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2j_ge1 ((neg_le_abs β).trans hM_abs)
          _ = ((2 : ℝ) ^ ((n : ℤ) - 1)) ^ M := Real.rpow_natCast _ M
          _ ≤ (2 * (1 + ‖torusFreqVec k‖)) ^ M :=
              pow_le_pow_left₀ (zpow_pos two_pos _).le h2j M
          _ = (2 : ℝ) ^ M * (1 + ‖torusFreqVec k‖) ^ M := mul_pow _ _ M
    calc ‖(lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k‖
        ≤ torusBesovNorm χ ϱ β v * ((2 : ℝ) ^ M * (1 + ‖torusFreqVec k‖) ^ M) :=
          hbase.trans (mul_le_mul_of_nonneg_left hpow_le (torusBesovNorm_nonneg _ _ _ _))
      _ = (2 : ℝ) ^ M * torusBesovNorm χ ϱ β v * (1 + ‖torusFreqVec k‖) ^ M := by ring
  rw [← hsum1]
  calc ‖∑ n ∈ S, (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k‖
      ≤ ∑ n ∈ S, ‖(lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * v.val k‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (2 : ℝ) ^ M * torusBesovNorm χ ϱ β v * (1 + ‖torusFreqVec k‖) ^ M :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((2 : ℝ) ^ M * torusBesovNorm χ ϱ β v * (1 + ‖torusFreqVec k‖) ^ M) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((2 : ℝ) ^ M * torusBesovNorm χ ϱ β v * (1 + ‖torusFreqVec k‖) ^ M) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg (by positivity) (torusBesovNorm_nonneg _ _ _ _)) (by positivity))
    _ = 2 * (2 : ℝ) ^ M * torusBesovNorm χ ϱ β v * (1 + ‖torusFreqVec k‖) ^ M := by ring

/-- **Besov–Hölder interpolation inequality**: for $\beta_2 = (1 - \theta)\beta_1 + \theta\beta_3$
with $\theta \in [0, 1]$,
$\|u\|_{\mathcal{C}^{\beta_2}} \le \|u\|_{\mathcal{C}^{\beta_1}}^{1-\theta}
\|u\|_{\mathcal{C}^{\beta_3}}^\theta$. -/
theorem torusBesovNorm_interp {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {β₁ β₂ β₃ θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : β₂ = (1 - θ) * β₁ + θ * β₃)
    {u : TorusDistribution 2}
    (h1 : MemTorusBesovHolder χ ϱ β₁ u) (h3 : MemTorusBesovHolder χ ϱ β₃ u) :
    torusBesovNorm χ ϱ β₂ u ≤
      (torusBesovNorm χ ϱ β₁ u) ^ (1 - θ) * (torusBesovNorm χ ϱ β₃ u) ^ θ := by
  refine torusBesovNorm_le_of_bound fun j hj x ↦ ?_
  have hb1 := h1.norm_torusLPBlock_le hj x
  have hb3 := h3.norm_torusLPBlock_le hj x
  have hn0 : 0 ≤ ‖torusLPBlock χ ϱ j u x‖ := norm_nonneg _
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hfac : ‖torusLPBlock χ ϱ j u x‖ =
      ‖torusLPBlock χ ϱ j u x‖ ^ (1 - θ) * ‖torusLPBlock χ ϱ j u x‖ ^ θ := by
    rcases eq_or_lt_of_le hn0 with h0 | hpos
    · rw [← h0]
      rcases eq_or_lt_of_le hθ0 with rfl | hθpos
      · simp
      · rw [Real.zero_rpow hθpos.ne', mul_zero]
    · rw [← Real.rpow_add hpos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
  rw [hfac]
  calc ‖torusLPBlock χ ϱ j u x‖ ^ (1 - θ) * ‖torusLPBlock χ ϱ j u x‖ ^ θ
      ≤ (torusBesovNorm χ ϱ β₁ u * (2 : ℝ) ^ (-(j : ℝ) * β₁)) ^ (1 - θ) *
          (torusBesovNorm χ ϱ β₃ u * (2 : ℝ) ^ (-(j : ℝ) * β₃)) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hn0 hb1 h1θ) (Real.rpow_le_rpow hn0 hb3 hθ0)
          (by positivity)
          (Real.rpow_nonneg (mul_nonneg (torusBesovNorm_nonneg _ _ _ _) (by positivity)) _)
    _ = ((torusBesovNorm χ ϱ β₁ u) ^ (1 - θ) * (torusBesovNorm χ ϱ β₃ u) ^ θ) *
          (((2 : ℝ) ^ (-(j : ℝ) * β₁)) ^ (1 - θ) * ((2 : ℝ) ^ (-(j : ℝ) * β₃)) ^ θ) := by
        rw [Real.mul_rpow (torusBesovNorm_nonneg _ _ _ _) (by positivity),
          Real.mul_rpow (torusBesovNorm_nonneg _ _ _ _) (by positivity)]
        ring
    _ = ((torusBesovNorm χ ϱ β₁ u) ^ (1 - θ) * (torusBesovNorm χ ϱ β₃ u) ^ θ) *
          (2 : ℝ) ^ (-(j : ℝ) * β₂) := by
        congr 1
        rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, hβ]
        congr 1; ring

/-- Heine–Cantor uniform continuity of a Besov-continuous curve on a compact interval $[a, b]$. -/
theorem isContOnTorusBesov_uniform_Icc {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {β a b : ℝ}
    {w : ℝ → TorusDistribution 2} (hw : IsContOnTorusBesov χ ϱ β (Set.Icc a b) w) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |s - t| < δ →
        torusBesovNorm χ ϱ β (w s - w t) < ε := by
  intro ε hε
  have hloc : ∀ x ∈ Set.Icc a b, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Set.Icc a b, |y - x| < r → torusBesovNorm χ ϱ β (w y - w x) < ε / 2 := by
    intro x hx
    have ht := (Metric.tendsto_nhdsWithin_nhds.mp (hw.2 x hx)) (ε / 2) (half_pos hε)
    rcases ht with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun y hy hyx ↦ ?_⟩
    have h0 := hball hy (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at h0
  choose r hr_pos hr_bd using fun x : Set.Icc a b ↦ hloc x.1 x.2
  have hcov : Set.Icc a b ⊆ ⋃ x : Set.Icc a b, Metric.ball x.1 (r x / 2) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc a b ↦ Metric.ball x.1 (r x / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  rcases F.eq_empty_or_nonempty with hEmp | hNe
  · refine ⟨1, zero_lt_one, fun s hs ↦ ?_⟩
    have hsF := hF hs
    simp [hEmp] at hsF
  · let δ : ℝ := F.inf' hNe fun x ↦ r x / 2
    have hδ : 0 < δ := (Finset.lt_inf'_iff hNe).mpr fun x _ ↦ half_pos (hr_pos x)
    refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
    obtain ⟨x, hxF, hsx⟩ := Set.mem_iUnion₂.mp (hF hs)
    have hδ_le : δ ≤ r x / 2 := Finset.inf'_le _ hxF
    have hsx' : |s - x.1| < r x / 2 := by rwa [Metric.mem_ball, Real.dist_eq] at hsx
    have hsx_r : |s - x.1| < r x := lt_trans hsx' (half_lt_self (hr_pos x))
    have htx_r : |t - x.1| < r x := by
      have htri : |t - x.1| ≤ |t - s| + |s - x.1| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (t - s) (s - x.1)
      rw [abs_sub_comm t s] at htri
      linarith
    have htri := torusBesovNorm_add_le (χ := χ) (ϱ := ϱ) β
      ((hw.1 s hs).sub (hw.1 x.1 x.2)) ((hw.1 x.1 x.2).sub (hw.1 t ht))
    rw [show (w s - w x.1) + (w x.1 - w t) = w s - w t by abel] at htri
    have hsym : torusBesovNorm χ ϱ β (w x.1 - w t) = torusBesovNorm χ ϱ β (w t - w x.1) := by
      rw [show w x.1 - w t = -(w t - w x.1) by abel, torusBesovNorm_neg]
    have h1 := hr_bd x s hs hsx_r
    have h2 := hr_bd x t ht htx_r
    linarith

/-- **Banach completeness of $\mathcal{C}^\beta(\mathbb{T}^2)$**: every Cauchy sequence in
`torusBesovNorm χ ϱ β` converges in `torusBesovNorm χ ϱ β` to a limit in
`MemTorusBesovHolder χ ϱ β`. -/
theorem exists_limit_of_cauchy_besov {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (β : ℝ) {u : ℕ → TorusDistribution 2}
    (hu : ∀ n : ℕ, MemTorusBesovHolder χ ϱ β (u n))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      torusBesovNorm χ ϱ β (u m - u n) < ε) :
    ∃ uLim : TorusDistribution 2, MemTorusBesovHolder χ ϱ β uLim ∧
      Tendsto (fun n : ℕ ↦ torusBesovNorm χ ϱ β (u n - uLim)) atTop (𝓝 0) := by
  have hmode_lim : ∀ k : Fin 2 → ℤ, ∃ c : ℂ, Tendsto (fun n : ℕ ↦ (u n).val k) atTop (𝓝 c) := by
    intro k
    obtain ⟨Ck, hCk, hval⟩ := norm_val_le_of_memTorusBesovHolder hLP β k
    have hc : CauchySeq (fun n : ℕ ↦ (u n).val k) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy (ε / (Ck + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Complex.dist_eq]
      have hsub : (u m).val k - (u n).val k = (u m - u n).val k := rfl
      rw [hsub]
      calc ‖(u m - u n).val k‖
          ≤ Ck * torusBesovNorm χ ϱ β (u m - u n) := hval _ ((hu m).sub (hu n))
        _ ≤ (Ck + 1) * torusBesovNorm χ ϱ β (u m - u n) :=
            mul_le_mul_of_nonneg_right (by linarith) (torusBesovNorm_nonneg _ _ _ _)
        _ < (Ck + 1) * (ε / (Ck + 1)) :=
            mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact cauchySeq_tendsto_of_complete hc
  choose wHat hwHat using hmode_lim
  obtain ⟨N₀, hN₀⟩ := hcauchy 1 zero_lt_one
  let B₀ : ℝ := ∑ i ∈ Finset.range (N₀ + 1), torusBesovNorm χ ϱ β (u i)
  let B : ℝ := B₀ + 1
  have hB_le : ∀ n : ℕ, torusBesovNorm χ ϱ β (u n) ≤ B := fun n ↦ by
    rcases le_or_gt n N₀ with hn | hn
    · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hle : torusBesovNorm χ ϱ β (u n) ≤ B₀ :=
        Finset.single_le_sum (fun i _ ↦ torusBesovNorm_nonneg χ ϱ β (u i)) hmem
      linarith
    · have htri := torusBesovNorm_add_le (χ := χ) (ϱ := ϱ) β ((hu n).sub (hu N₀)) (hu N₀)
      rw [sub_add_cancel] at htri
      have h1 := hN₀ n hn.le N₀ le_rfl
      have hN0_le : torusBesovNorm χ ϱ β (u N₀) ≤ B₀ :=
        Finset.single_le_sum (fun i _ ↦ torusBesovNorm_nonneg χ ϱ β (u i))
          (Finset.mem_range.mpr (by omega))
      linarith
  have htemp : IsTemperateFourierSeq wHat := by
    obtain ⟨M, C, hC, hbd⟩ := exists_temperate_bound_of_memTorusBesovHolder hLP β
    have hB0 : 0 ≤ B := add_nonneg
      (Finset.sum_nonneg fun i _ ↦ torusBesovNorm_nonneg χ ϱ β (u i)) zero_le_one
    refine (isTemperateFourierSeq_iff wHat).mpr ⟨M, C * B, mul_nonneg hC.le hB0, fun k ↦ ?_⟩
    refine le_of_tendsto (hwHat k).norm (Filter.Eventually.of_forall fun n ↦ ?_)
    calc ‖(u n).val k‖
        ≤ C * torusBesovNorm χ ϱ β (u n) * (1 + ‖torusFreqVec k‖) ^ M := hbd (u n) (hu n) k
      _ ≤ C * B * (1 + ‖torusFreqVec k‖) ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB_le n) hC.le) (by positivity)
  let uLim : TorusDistribution 2 := torusDistOfFourierSeq wHat
  have huLim_val : uLim.val = wHat := torusDistOfFourierSeq_val_of_temperate htemp
  have hblk_lim : ∀ (j : ℤ) (x : UnitAddTorus (Fin 2)),
      Tendsto (fun n : ℕ ↦ torusLPBlock χ ϱ j (u n) x) atTop (𝓝 (torusLPBlock χ ϱ j uLim x)) := by
    intro j x
    simp_rw [torusLPBlock_def]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have h1 := ((hwHat k).const_mul (lpSymbol χ ϱ j (torusFreqVec k) : ℂ)).mul_const
      (mFourier k x)
    simpa only [huLim_val] using h1
  have htail_bd : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      MemTorusBesovHolder χ ϱ β (u n - uLim) ∧ torusBesovNorm χ ϱ β (u n - uLim) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpt : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
        ‖torusLPBlock χ ϱ j (u n - uLim) x‖ ≤ ε * (2 : ℝ) ^ (-(j : ℝ) * β) := fun j hj x ↦ by
      have ht : Tendsto (fun m : ℕ ↦ ‖torusLPBlock χ ϱ j (u n - u m) x‖) atTop
          (𝓝 ‖torusLPBlock χ ϱ j (u n - uLim) x‖) := by
        have hsub : Tendsto (fun m : ℕ ↦ torusLPBlock χ ϱ j (u n) x - torusLPBlock χ ϱ j (u m) x)
            atTop (𝓝 (torusLPBlock χ ϱ j (u n) x - torusLPBlock χ ϱ j uLim x)) :=
          tendsto_const_nhds.sub (hblk_lim j x)
        simpa only [torusLPBlock_sub, Pi.sub_apply] using hsub.norm
      refine le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have hbm := ((hu n).sub (hu m)).norm_torusLPBlock_le hj x
      exact hbm.trans (mul_le_mul_of_nonneg_right (hN n hn m hm).le (by positivity))
    exact ⟨⟨ε, hε.le, hpt⟩, torusBesovNorm_le_of_bound hpt⟩
  obtain ⟨N₁, hN₁⟩ := htail_bd 1 zero_lt_one
  have huLim_mem : MemTorusBesovHolder χ ϱ β uLim := by
    have heq : uLim = u N₁ - (u N₁ - uLim) := by abel
    rw [heq]
    exact (hu N₁).sub (hN₁ N₁ le_rfl).1
  refine ⟨uLim, huLim_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := htail_bd (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
  exact (hN n hn).2.trans_lt (half_lt_self hε)

/-- Uniform Cauchy sequences of Besov-valued trajectories converge uniformly in
`torusBesovNorm χ ϱ β`, preserving `IsContOnTorusBesov`. -/
theorem exists_limit_of_uniform_cauchy_besov {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (β : ℝ) {s : Set ℝ} {u : ℕ → ℝ → TorusDistribution 2}
    (hu : ∀ n : ℕ, ∀ t ∈ s, MemTorusBesovHolder χ ϱ β (u n t))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ s,
      torusBesovNorm χ ϱ β (u m t - u n t) < ε) :
    ∃ uLim : ℝ → TorusDistribution 2,
      (∀ t ∈ s, MemTorusBesovHolder χ ϱ β (uLim t)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s,
        torusBesovNorm χ ϱ β (u n t - uLim t) ≤ ε) ∧
      ((∀ n : ℕ, IsContOnTorusBesov χ ϱ β s (u n)) → IsContOnTorusBesov χ ϱ β s uLim) := by
  have hpt : ∀ t : ℝ, ∃ v : TorusDistribution 2, t ∈ s →
      MemTorusBesovHolder χ ϱ β v ∧
        Tendsto (fun n : ℕ ↦ torusBesovNorm χ ϱ β (u n t - v)) atTop (𝓝 0) := by
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨v, hv, hlim⟩ := exists_limit_of_cauchy_besov hLP β (fun n ↦ hu n t ht)
        (fun ε hε ↦ by
          obtain ⟨N, hN⟩ := hcauchy ε hε
          exact ⟨N, fun m hm n hn ↦ hN m hm n hn t ht⟩)
      exact ⟨v, fun _ ↦ ⟨hv, hlim⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose uLim huLim using hpt
  have hmem : ∀ t ∈ s, MemTorusBesovHolder χ ϱ β (uLim t) := fun t ht ↦ (huLim t ht).1
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s,
      torusBesovNorm χ ϱ β (u n t - uLim t) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun n hn t ht ↦ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    have hlim := (Metric.tendsto_atTop.mp (huLim t ht).2) η hη
    obtain ⟨M, hM⟩ := hlim
    let m : ℕ := max N M
    have hmN : N ≤ m := le_max_left _ _
    have hmM : M ≤ m := le_max_right _ _
    have htri := torusBesovNorm_add_le (χ := χ) (ϱ := ϱ) β
      ((hu n t ht).sub (hu m t ht)) ((hu m t ht).sub (hmem t ht))
    rw [show (u n t - u m t) + (u m t - uLim t) = u n t - uLim t by abel] at htri
    have h1 := hN n hn m hmN t ht
    have h2 := hM m hmM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at h2
    linarith
  refine ⟨uLim, hmem, hunif, fun hcont ↦ ⟨hmem, fun t₀ ht₀ ↦ ?_⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
  have htN := (Metric.tendsto_nhdsWithin_nhds.mp ((hcont N).2 t₀ ht₀)) (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := htN
  refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
  have h1 := hN N le_rfl t ht
  have h2 := hN N le_rfl t₀ ht₀
  have h3 := hball ht hdt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at h3
  have htri1 := torusBesovNorm_add_le (χ := χ) (ϱ := ϱ) β
    ((hmem t ht).sub (hu N t ht)) ((hu N t ht).sub (hmem t₀ ht₀))
  have htri2 := torusBesovNorm_add_le (χ := χ) (ϱ := ϱ) β
    ((hu N t ht).sub (hu N t₀ ht₀)) ((hu N t₀ ht₀).sub (hmem t₀ ht₀))
  rw [show (uLim t - u N t) + (u N t - uLim t₀) = uLim t - uLim t₀ by abel] at htri1
  rw [show (u N t - u N t₀) + (u N t₀ - uLim t₀) = u N t - uLim t₀ by abel] at htri2
  have hsym : torusBesovNorm χ ϱ β (uLim t - u N t) = torusBesovNorm χ ϱ β (u N t - uLim t) := by
    rw [show uLim t - u N t = -(u N t - uLim t) by abel, torusBesovNorm_neg]
  linarith

end BesovCompleteness

/-! ### Section 2: Modewise & Blockwise Calculus for `torusDuhamelIntegral` -/

section DuhamelCalculus

/-- Modewise continuity of Fourier coefficients for a Besov-continuous trajectory. -/
theorem continuousOn_val_of_isContOnTorusBesov {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β : ℝ} {s : Set ℝ} {w : ℝ → TorusDistribution 2}
    (hw : IsContOnTorusBesov χ ϱ β s w) (k : Fin 2 → ℤ) :
    ContinuousOn (fun t : ℝ ↦ (w t).val k) s := by
  obtain ⟨Ck, hCk, hval⟩ := norm_val_le_of_memTorusBesovHolder hLP β k
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    (by simpa using (hw.2 t₀ ht₀).const_mul Ck)
  exact hval (w t - w t₀) ((hw.1 t ht).sub (hw.1 t₀ ht₀))

/-- Integrability and exact evaluation of $\int_0^t s^{-\gamma}\,ds$ for $\gamma < 1$, $t \ge 0$. -/
theorem integrableOn_rpow_Ioc {γ t : ℝ} (hγ : γ < 1) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-γ)) (Set.Ioc 0 t) volume ∧
      ∫ s in Set.Ioc 0 t, s ^ (-γ) = t ^ (1 - γ) / (1 - γ) := by
  have h1 : -1 < -γ := by linarith
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-γ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' h1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint, ?_⟩
  rw [← intervalIntegral.integral_of_le ht, integral_rpow (Or.inl h1),
    show -γ + 1 = 1 - γ by ring, Real.zero_rpow (by linarith : 1 - γ ≠ 0), sub_zero]

/-- Existence (`HasTorusDuhamelIntegral`) of the periodic Duhamel integral for any
Besov-continuous trajectory with integrable $s^{-\gamma}$ ($\gamma < 1$) Besov norm bound. -/
theorem hasTorusDuhamelIntegral_of_cont_weighted {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β γ t M : ℝ} (hγ1 : γ < 1)
    (ht : 0 ≤ t) (hM : 0 ≤ M) {w : ℝ → TorusDistribution 2}
    (hcont : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 t) w)
    (hbd : ∀ s ∈ Set.Ioc 0 t, torusBesovNorm χ ϱ β (w s) ≤ M * s ^ (-γ)) :
    HasTorusDuhamelIntegral w t := by
  obtain ⟨N, C, hC, htemp⟩ := exists_temperate_bound_of_memTorusBesovHolder hLP β
  have hrpow := integrableOn_rpow_Ioc hγ1 ht
  have hint : ∀ k : Fin 2 → ℤ, IntegrableOn (fun s : ℝ ↦
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k)
      (Set.Ioc 0 t) volume := by
    intro k
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k)
        (volume.restrict (Set.Ioc 0 t)) := by
      have hcexp : ContinuousOn (fun s : ℝ ↦
          (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ)) (Set.Ioc 0 t) :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
      exact (hcexp.mul (continuousOn_val_of_isContOnTorusBesov hLP hcont k)).aestronglyMeasurable
        measurableSet_Ioc
    have hdom : IntegrableOn (fun s : ℝ ↦
        (C * M * (1 + ‖torusFreqVec k‖) ^ N) * s ^ (-γ)) (Set.Ioc 0 t) volume :=
      hrpow.1.const_mul _
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun s hs ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) ≤ 1 := by
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hpos : 0 ≤ 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s) := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) * ‖(w s).val k‖
        ≤ 1 * (C * torusBesovNorm χ ϱ β (w s) * (1 + ‖torusFreqVec k‖) ^ N) :=
          mul_le_mul hexp1 (htemp (w s) (hcont.1 s hs) k) (norm_nonneg _) zero_le_one
      _ ≤ C * (M * s ^ (-γ)) * (1 + ‖torusFreqVec k‖) ^ N := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd s hs) hC.le) (by positivity)
      _ = (C * M * (1 + ‖torusFreqVec k‖) ^ N) * s ^ (-γ) := by ring
  refine ⟨hint, (isTemperateFourierSeq_iff _).mpr
    ⟨N, C * M * (t ^ (1 - γ) / (1 - γ)), by positivity, fun k ↦ ?_⟩⟩
  have hle : ∀ s ∈ Set.Ioc 0 t,
      ‖(Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k‖ ≤
        (C * M * (1 + ‖torusFreqVec k‖) ^ N) * s ^ (-γ) := fun s hs ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) ≤ 1 := by
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hpos : 0 ≤ 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s) := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) * ‖(w s).val k‖
        ≤ 1 * (C * torusBesovNorm χ ϱ β (w s) * (1 + ‖torusFreqVec k‖) ^ N) :=
          mul_le_mul hexp1 (htemp (w s) (hcont.1 s hs) k) (norm_nonneg _) zero_le_one
      _ ≤ C * (M * s ^ (-γ)) * (1 + ‖torusFreqVec k‖) ^ N := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd s hs) hC.le) (by positivity)
      _ = (C * M * (1 + ‖torusFreqVec k‖) ^ N) * s ^ (-γ) := by ring
  calc ‖∫ s in Set.Ioc 0 t,
          (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k‖
      ≤ ∫ s in Set.Ioc 0 t,
          ‖(Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioc 0 t, (C * M * (1 + ‖torusFreqVec k‖) ^ N) * s ^ (-γ) :=
        setIntegral_mono_on (hint k).norm (hrpow.1.const_mul _) measurableSet_Ioc hle
    _ = (C * M * (1 + ‖torusFreqVec k‖) ^ N) * (t ^ (1 - γ) / (1 - γ)) := by
        rw [integral_const_mul, hrpow.2]
    _ = C * M * (t ^ (1 - γ) / (1 - γ)) * (1 + ‖torusFreqVec k‖) ^ N := by ring

/-- Modewise Fourier evaluation of `torusDuhamelIntegral` under `HasTorusDuhamelIntegral`. -/
theorem torusDuhamelIntegral_val {w : ℝ → TorusDistribution 2} {t : ℝ}
    (hw : HasTorusDuhamelIntegral w t) (k : Fin 2 → ℤ) :
    (torusDuhamelIntegral w t).val k = ∫ s in Set.Ioc 0 t,
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k :=
  congr_fun (torusDistOfFourierSeq_val_of_temperate hw.2) k

/-- Blockwise Bochner integral representation of `torusLPBlock j (torusDuhamelIntegral w t)`. -/
theorem torusLPBlock_torusDuhamelIntegral_eq_integral {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {w : ℝ → TorusDistribution 2} {t : ℝ} (hw : HasTorusDuhamelIntegral w t)
    (j : ℤ) (x : UnitAddTorus (Fin 2)) :
    torusLPBlock χ ϱ j (torusDuhamelIntegral w t) x =
      ∫ s in Set.Ioc 0 t, torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x := by
  rw [torusLPBlock_def]
  have h1 : ∀ k ∈ torusFreqCube 2 j,
      (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * (torusDuhamelIntegral w t).val k * mFourier k x =
        ∫ s in Set.Ioc 0 t, (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) *
          ((Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w s).val k) *
            mFourier k x := fun k _ ↦ by
    rw [torusDuhamelIntegral_val hw k, ← integral_const_mul, ← integral_mul_const]
  rw [Finset.sum_congr rfl h1, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [torusLPBlock_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [torusHeatSemigroup_val, max_eq_left (sub_nonneg.mpr hs.2)]
  · intro k _
    exact ((hw.1 k).const_mul _).mul_const _

/-- Bochner integrability of each LP block of $s \mapsto e^{(t - s)\Delta} w(s)$ on $(0, t]$. -/
theorem integrableOn_torusLPBlock_heat {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {w : ℝ → TorusDistribution 2} {t : ℝ} (hhas : HasTorusDuhamelIntegral w t)
    (j : ℤ) (x : UnitAddTorus (Fin 2)) :
    IntegrableOn (fun s : ℝ ↦ torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x)
      (Set.Ioc 0 t) volume := by
  have hfun : (fun s : ℝ ↦ torusLPBlock χ ϱ j (torusHeatSemigroup (t - s) (w s)) x) =
      fun s ↦ ∑ k ∈ torusFreqCube 2 j, (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) *
        ((Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * max (t - s) 0) : ℂ) *
          (w s).val k) * mFourier k x :=
    funext fun s ↦ by
      rw [torusLPBlock_def]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [torusHeatSemigroup_val]
  rw [hfun]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  refine IntegrableOn.congr_fun
    (((hhas.1 k).const_mul (lpSymbol χ ϱ j (torusFreqVec k) : ℂ)).mul_const (mFourier k x))
    (fun s hs ↦ ?_) measurableSet_Ioc
  rw [max_eq_left (sub_nonneg.mpr hs.2)]

/-- Additivity of `HasTorusDuhamelIntegral` and `torusDuhamelIntegral`. -/
theorem hasTorusDuhamelIntegral_add {w₁ w₂ : ℝ → TorusDistribution 2} {t : ℝ}
    (h1 : HasTorusDuhamelIntegral w₁ t) (h2 : HasTorusDuhamelIntegral w₂ t) :
    HasTorusDuhamelIntegral (fun s ↦ w₁ s + w₂ s) t := by
  have hint : ∀ k : Fin 2 → ℤ, IntegrableOn (fun s : ℝ ↦
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
        (w₁ s + w₂ s).val k) (Set.Ioc 0 t) volume := fun k ↦ by
    have hfun : (fun s : ℝ ↦
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
          (w₁ s + w₂ s).val k) =
        fun s ↦
          (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₁ s).val k +
          (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₂ s).val k :=
      funext fun s ↦ by simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    rw [hfun]
    exact (h1.1 k).add (h2.1 k)
  refine ⟨hint, ?_⟩
  rcases (isTemperateFourierSeq_iff _).mp h1.2 with ⟨M₁, C₁, hC₁, hb₁⟩
  rcases (isTemperateFourierSeq_iff _).mp h2.2 with ⟨M₂, C₂, hC₂, hb₂⟩
  refine (isTemperateFourierSeq_iff _).mpr ⟨max M₁ M₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun k ↦ ?_⟩
  have hsum : ∫ s in Set.Ioc 0 t,
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
        (w₁ s + w₂ s).val k =
      (∫ s in Set.Ioc 0 t,
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₁ s).val k) +
      (∫ s in Set.Ioc 0 t,
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₂ s).val k) := by
    have hfun : (fun s : ℝ ↦
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
          (w₁ s + w₂ s).val k) =
        fun s ↦
          (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₁ s).val k +
          (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₂ s).val k :=
      funext fun s ↦ by simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    rw [hfun, integral_add (h1.1 k) (h2.1 k)]
  rw [hsum]
  have h1k : 1 ≤ 1 + ‖torusFreqVec k‖ := le_add_of_nonneg_right (norm_nonneg _)
  calc ‖_ + _‖
      ≤ ‖∫ s in Set.Ioc 0 t,
            (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₁ s).val k‖ +
        ‖∫ s in Set.Ioc 0 t,
            (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₂ s).val k‖ :=
        norm_add_le _ _
    _ ≤ C₁ * (1 + ‖torusFreqVec k‖) ^ max M₁ M₂ + C₂ * (1 + ‖torusFreqVec k‖) ^ max M₁ M₂ :=
        add_le_add
          ((hb₁ k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1k (le_max_left _ _)) hC₁))
          ((hb₂ k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1k (le_max_right _ _)) hC₂))
    _ = (C₁ + C₂) * (1 + ‖torusFreqVec k‖) ^ max M₁ M₂ := by ring

theorem torusDuhamelIntegral_add {w₁ w₂ : ℝ → TorusDistribution 2} {t : ℝ}
    (h1 : HasTorusDuhamelIntegral w₁ t) (h2 : HasTorusDuhamelIntegral w₂ t) :
    torusDuhamelIntegral (fun s ↦ w₁ s + w₂ s) t =
      torusDuhamelIntegral w₁ t + torusDuhamelIntegral w₂ t := by
  ext k
  rw [torusDuhamelIntegral_val (hasTorusDuhamelIntegral_add h1 h2) k, Submodule.coe_add,
    Pi.add_apply, torusDuhamelIntegral_val h1 k, torusDuhamelIntegral_val h2 k,
    ← integral_add (h1.1 k) (h2.1 k)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp only [Submodule.coe_add, Pi.add_apply, mul_add]

theorem hasTorusDuhamelIntegral_smul (c : ℂ) {w : ℝ → TorusDistribution 2} {t : ℝ}
    (h : HasTorusDuhamelIntegral w t) :
    HasTorusDuhamelIntegral (fun s ↦ c • w s) t := by
  have hfun : ∀ k, (fun s : ℝ ↦
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (c • w s).val k) =
      fun s ↦ c * ((Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
        (w s).val k) := fun k ↦ funext fun s ↦ by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
  refine ⟨fun k ↦ by rw [hfun k]; exact (h.1 k).const_mul c, ?_⟩
  rcases (isTemperateFourierSeq_iff _).mp h.2 with ⟨M, C, hC, hb⟩
  refine (isTemperateFourierSeq_iff _).mpr ⟨M, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun k ↦ ?_⟩
  rw [hfun k, integral_const_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg c)).trans_eq (mul_assoc _ _ _).symm

theorem torusDuhamelIntegral_smul (c : ℂ) {w : ℝ → TorusDistribution 2} {t : ℝ}
    (h : HasTorusDuhamelIntegral w t) :
    torusDuhamelIntegral (fun s ↦ c • w s) t = c • torusDuhamelIntegral w t := by
  ext k
  rw [torusDuhamelIntegral_val (hasTorusDuhamelIntegral_smul c h) k, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, torusDuhamelIntegral_val h k, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]

theorem hasTorusDuhamelIntegral_sub {w₁ w₂ : ℝ → TorusDistribution 2} {t : ℝ}
    (h1 : HasTorusDuhamelIntegral w₁ t) (h2 : HasTorusDuhamelIntegral w₂ t) :
    HasTorusDuhamelIntegral (fun s ↦ w₁ s - w₂ s) t := by
  have heq : (fun s ↦ w₁ s - w₂ s) = fun s ↦ w₁ s + (-1 : ℂ) • w₂ s :=
    funext fun s ↦ by rw [sub_eq_add_neg, neg_one_smul]
  rw [heq]
  exact hasTorusDuhamelIntegral_add h1 (hasTorusDuhamelIntegral_smul (-1 : ℂ) h2)

theorem torusDuhamelIntegral_sub {w₁ w₂ : ℝ → TorusDistribution 2} {t : ℝ}
    (h1 : HasTorusDuhamelIntegral w₁ t) (h2 : HasTorusDuhamelIntegral w₂ t) :
    torusDuhamelIntegral (fun s ↦ w₁ s - w₂ s) t =
      torusDuhamelIntegral w₁ t - torusDuhamelIntegral w₂ t := by
  have heq : (fun s ↦ w₁ s - w₂ s) = fun s ↦ w₁ s + (-1 : ℂ) • w₂ s :=
    funext fun s ↦ by rw [sub_eq_add_neg, neg_one_smul]
  rw [heq, torusDuhamelIntegral_add h1 (hasTorusDuhamelIntegral_smul (-1 : ℂ) h2),
    torusDuhamelIntegral_smul (-1 : ℂ) h2, neg_one_smul, ← sub_eq_add_neg]

theorem hasTorusDuhamelIntegral_congr {w₁ w₂ : ℝ → TorusDistribution 2} {t : ℝ}
    (heq : Set.EqOn w₁ w₂ (Set.Ioc 0 t)) (h1 : HasTorusDuhamelIntegral w₁ t) :
    HasTorusDuhamelIntegral w₂ t := by
  have hfn : ∀ k, Set.EqOn
      (fun s : ℝ ↦ (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
        (w₁ s).val k)
      (fun s : ℝ ↦ (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
        (w₂ s).val k) (Set.Ioc 0 t) := fun k s hs ↦ by dsimp only; rw [heq hs]
  refine ⟨fun k ↦ (h1.1 k).congr_fun (hfn k) measurableSet_Ioc, ?_⟩
  have hseq : (fun k : Fin 2 → ℤ ↦ ∫ s in Set.Ioc 0 t,
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₂ s).val k) =
      (fun k : Fin 2 → ℤ ↦ ∫ s in Set.Ioc 0 t,
      (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) * (w₁ s).val k) :=
    funext fun k ↦ (setIntegral_congr_fun measurableSet_Ioc (hfn k)).symm
  rw [hseq]
  exact h1.2

theorem torusDuhamelIntegral_congr {w₁ w₂ : ℝ → TorusDistribution 2} {t : ℝ}
    (heq : Set.EqOn w₁ w₂ (Set.Ioc 0 t)) (h1 : HasTorusDuhamelIntegral w₁ t) :
    torusDuhamelIntegral w₁ t = torusDuhamelIntegral w₂ t := by
  ext k
  rw [torusDuhamelIntegral_val h1 k,
    torusDuhamelIntegral_val (hasTorusDuhamelIntegral_congr heq h1) k]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [heq hs]

/-- **Semigroup concatenation / splitting** for `torusDuhamelIntegral`:
$I(w)(t_1 + \tau) = e^{\tau \Delta} I(w)(t_1) + I(s \mapsto w(t_1 + s))(\tau)$
for $t_1 \ge 0$, $\tau \ge 0$. -/
theorem torusDuhamelIntegral_add_time {w : ℝ → TorusDistribution 2} {t₁ τ : ℝ}
    (ht₁ : 0 ≤ t₁) (hτ : 0 ≤ τ)
    (h12 : HasTorusDuhamelIntegral w (t₁ + τ))
    (h1 : HasTorusDuhamelIntegral w t₁)
    (h2 : HasTorusDuhamelIntegral (fun s ↦ w (t₁ + s)) τ) :
    torusDuhamelIntegral w (t₁ + τ) =
      torusHeatSemigroup τ (torusDuhamelIntegral w t₁) +
        torusDuhamelIntegral (fun s ↦ w (t₁ + s)) τ := by
  ext k
  rw [torusDuhamelIntegral_val h12 k, Submodule.coe_add, Pi.add_apply,
    torusHeatSemigroup_val, max_eq_left hτ, torusDuhamelIntegral_val h1 k,
    torusDuhamelIntegral_val h2 k]
  let c : ℝ := 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2
  have hce : ∀ r : ℝ, -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * r = -c * r := fun r ↦ by
    dsimp only [c]; ring
  have h12_int : IntervalIntegrable (fun s : ℝ ↦
      (Real.exp (-c * (t₁ + τ - s)) : ℂ) * (w s).val k) volume 0 (t₁ + τ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (add_nonneg ht₁ hτ)).mpr (by
      simpa only [hce] using h12.1 k)
  have hpart1 : IntervalIntegrable (fun s : ℝ ↦
      (Real.exp (-c * (t₁ + τ - s)) : ℂ) * (w s).val k) volume 0 t₁ :=
    h12_int.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (add_nonneg ht₁ hτ)]; exact ⟨ht₁, le_add_of_nonneg_right hτ⟩))
  have hpart2 : IntervalIntegrable (fun s : ℝ ↦
      (Real.exp (-c * (t₁ + τ - s)) : ℂ) * (w s).val k) volume t₁ (t₁ + τ) :=
    h12_int.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le (add_nonneg ht₁ hτ)]; exact ⟨ht₁, le_add_of_nonneg_right hτ⟩))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hpart1 hpart2).symm
  rw [intervalIntegral.integral_of_le (add_nonneg ht₁ hτ),
    intervalIntegral.integral_of_le ht₁] at hsplit
  have hleft : ∫ s in Set.Ioc 0 t₁, (Real.exp (-c * (t₁ + τ - s)) : ℂ) * (w s).val k =
      (Real.exp (-c * τ) : ℂ) * ∫ s in Set.Ioc 0 t₁,
        (Real.exp (-c * (t₁ - s)) : ℂ) * (w s).val k := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  have hright : ∫ s in t₁..(t₁ + τ), (Real.exp (-c * (t₁ + τ - s)) : ℂ) * (w s).val k =
      ∫ s in Set.Ioc 0 τ, (Real.exp (-c * (τ - s)) : ℂ) * (w (t₁ + s)).val k := by
    rw [← intervalIntegral.integral_of_le hτ]
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun s : ℝ ↦ (Real.exp (-c * (t₁ + τ - s)) : ℂ) * (w s).val k)
      (a := 0) (b := τ) t₁
    simp only [add_zero] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 3; ring
  simpa only [hce] using hsplit.trans (by rw [hleft, hright])

/-- Shifted-time existence of `HasTorusDuhamelIntegral` from a weighted continuous curve. -/
theorem hasTorusDuhamelIntegral_shift {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β γ t₁ τ M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ht₁ : 0 ≤ t₁) (hτ : 0 ≤ τ) (hM : 0 ≤ M) {w : ℝ → TorusDistribution 2}
    (hcont : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 (t₁ + τ)) w)
    (hbd : ∀ s ∈ Set.Ioc 0 (t₁ + τ), torusBesovNorm χ ϱ β (w s) ≤ M * s ^ (-γ)) :
    HasTorusDuhamelIntegral (fun s ↦ w (t₁ + s)) τ := by
  have hcont' : IsContOnTorusBesov χ ϱ β (Set.Ioc 0 τ) (fun s ↦ w (t₁ + s)) := by
    refine ⟨fun s hs ↦ hcont.1 (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun s₀ hs₀ ↦ ?_⟩
    have hts₀ : t₁ + s₀ ∈ Set.Ioc 0 (t₁ + τ) := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hmap : Tendsto (fun s : ℝ ↦ t₁ + s) (𝓝[Set.Ioc 0 τ] s₀)
        (𝓝[Set.Ioc 0 (t₁ + τ)] (t₁ + s₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact (hcont.2 (t₁ + s₀) hts₀).comp hmap
  refine hasTorusDuhamelIntegral_of_cont_weighted hLP hγ1 hτ hM hcont' fun s hs ↦ ?_
  have h1 := hbd (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hrpow_le : (t₁ + s) ^ (-γ) ≤ s ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hs.1 (by linarith) (neg_nonpos.mpr hγ0)
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow_le hM)

/-- **Constant-Laplacian integration by parts**: for EVERY $w \in \mathcal{S}'(\mathbb{T}^2)$ and
$t \ge 0$, $\int_0^t e^{(t - s)\Delta} \Delta w \, ds = e^{t\Delta} w - w$. -/
theorem torusDuhamelIntegral_const_laplacian (w : TorusDistribution 2) {t : ℝ} (ht : 0 ≤ t) :
    HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusLaplacian w) t ∧
      torusDuhamelIntegral (fun _ : ℝ ↦ torusLaplacian w) t = torusHeatSemigroup t w - w := by
  have heval : ∀ k : Fin 2 → ℤ,
      IntegrableOn (fun s : ℝ ↦
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
          (torusLaplacian w).val k) (Set.Ioc 0 t) volume ∧
      ∫ s in Set.Ioc 0 t,
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
          (torusLaplacian w).val k =
        (torusHeatSemigroup t w - w).val k := by
    intro k
    let lam : ℝ := 4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2
    have hlam : ∀ r : ℝ, -4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * r = -lam * r := fun r ↦ by
      dsimp only [lam]; ring
    have hcont : Continuous (fun s : ℝ ↦
        (Real.exp (-lam * (t - s)) : ℂ) * (torusLaplacian w).val k) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).mul continuous_const
    have hint : IntegrableOn (fun s : ℝ ↦
        (Real.exp (-lam * (t - s)) : ℂ) * (torusLaplacian w).val k) (Set.Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
        (hcont.intervalIntegrable 0 t)
    refine ⟨by simpa only [hlam] using hint, ?_⟩
    rw [show (fun s : ℝ ↦ (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
        (torusLaplacian w).val k) = fun s ↦
        (Real.exp (-lam * (t - s)) : ℂ) * ((-lam : ℝ) : ℂ) * w.val k by
      funext s; rw [hlam, torusLaplacian_val]; dsimp only [lam]; push_cast; ring]
    rw [← intervalIntegral.integral_of_le ht]
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ ↦ -(Real.exp (-lam * (t - r)) : ℂ) * w.val k)
          ((Real.exp (-lam * (t - s)) : ℂ) * ((-lam : ℝ) : ℂ) * w.val k) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -lam * (t - r)) lam s := by
        convert ((hasDerivAt_id s).const_sub t).const_mul (-lam) using 1
        · ext r; rfl
        · ring
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * (t - r)))
          (Real.exp (-lam * (t - s)) * lam) s := h1.exp
      have h3 : HasDerivAt (fun r : ℝ ↦ (Real.exp (-lam * (t - r)) : ℂ))
          ((Real.exp (-lam * (t - s)) * lam : ℝ) : ℂ) s := h2.ofReal_comp
      have h4 := (h3.neg).mul_const (w.val k)
      convert h4 using 1
      push_cast; ring
    have hint' : IntervalIntegrable (fun s : ℝ ↦
        (Real.exp (-lam * (t - s)) : ℂ) * ((-lam : ℝ) : ℂ) * w.val k) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (by
        have hfun : (fun s : ℝ ↦ (Real.exp (-lam * (t - s)) : ℂ) * ((-lam : ℝ) : ℂ) * w.val k) =
            fun s ↦ (Real.exp (-lam * (t - s)) : ℂ) * (torusLaplacian w).val k :=
          funext fun s ↦ by simp only [torusLaplacian_val, lam]; push_cast; ring
        rw [hfun]; exact hint)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
    simp only [sub_self, mul_zero, Real.exp_zero, Complex.ofReal_one, sub_zero,
      Submodule.coe_sub, Pi.sub_apply, torusHeatSemigroup_val, max_eq_left ht, hlam]
    ring
  have hhas : HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusLaplacian w) t := by
    refine ⟨fun k ↦ (heval k).1, ?_⟩
    have hseq : (fun k : Fin 2 → ℤ ↦ ∫ s in Set.Ioc 0 t,
        (Real.exp (-4 * Real.pi ^ 2 * ‖torusFreqVec k‖ ^ 2 * (t - s)) : ℂ) *
          (torusLaplacian w).val k) = (torusHeatSemigroup t w - w).val :=
      funext fun k ↦ (heval k).2
    rw [hseq]
    exact (torusHeatSemigroup t w - w).2
  refine ⟨hhas, ?_⟩
  ext k
  rw [torusDuhamelIntegral_val hhas k, (heval k).2]

end DuhamelCalculus

/-! ### Section 3: Real Integral Bounds and Sharp Parabolic Schauder Estimates -/

section SchauderBounds

/-- Elementary exponential-power decay bound: $x^p e^{-cx} \le M(p, c)$ for $x \ge 0$. -/
theorem exists_rpow_mul_exp_neg_const_pub {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-(c * x)) ≤ M := by
  let k : ℕ := Nat.ceil p
  have hk : p ≤ (k : ℝ) := Nat.le_ceil p
  refine ⟨1 + (Nat.factorial k : ℝ) / c ^ k, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · have hxp : x ^ p ≤ 1 := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · rcases eq_or_lt_of_le hp with rfl | hppos
        · simp
        · simp [Real.zero_rpow hppos.ne']
      · exact Real.rpow_le_one hx hx1 hp
    have hexp : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : x ^ p * Real.exp (-(c * x)) ≤ 1 := by nlinarith [Real.exp_pos (-(c * x))]
    have : 0 ≤ (Nat.factorial k : ℝ) / c ^ k := by positivity
    linarith
  · have hxp : x ^ p ≤ x ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le hk
    have hfac : (c * x) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * x) :=
      Real.pow_div_factorial_le_exp (c * x) (by positivity) k
    have hexp_inv : Real.exp (-(c * x)) ≤ (Nat.factorial k : ℝ) / (c * x) ^ k := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      exact hfac
    have h1 : x ^ p * Real.exp (-(c * x)) ≤ (Nat.factorial k : ℝ) / c ^ k := by
      calc x ^ p * Real.exp (-(c * x))
          ≤ x ^ k * ((Nat.factorial k : ℝ) / (c * x) ^ k) :=
            mul_le_mul hxp hexp_inv (Real.exp_pos _).le (by positivity)
        _ = (Nat.factorial k : ℝ) / c ^ k := by
            rw [mul_pow]; field_simp [pow_ne_zero k hc.ne', pow_ne_zero k (by linarith : x ≠ 0)]
    linarith

/-- Sharp exponential integral bound: $\int_0^t e^{-a(t - s)}\,ds \le \min(t, a^{-1})$. -/
theorem integral_exp_neg_sub_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫ s in Set.Ioc 0 t, Real.exp (-(a * (t - s))) ≤ min t (1 / a) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(a * (t - s)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a * (t - s)))) (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hcont.intervalIntegrable 0 t)
  refine le_min ?_ ?_
  · calc ∫ s in Set.Ioc 0 t, Real.exp (-(a * (t - s)))
        ≤ ∫ _s in Set.Ioc 0 t, (1 : ℝ) :=
          setIntegral_mono_on hint (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun s hs ↦ Real.exp_le_one_iff.mpr (by
              have : 0 ≤ a * (t - s) := mul_nonneg ha.le (sub_nonneg.mpr hs.2)
              linarith)
      _ = t := by simp [max_eq_left ht]
  · rw [← intervalIntegral.integral_of_le ht]
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ ↦ Real.exp (-(a * (t - r))) / a)
          (Real.exp (-(a * (t - s)))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -(a * (t - r))) a s := by
        convert (((hasDerivAt_id s).const_sub t).const_mul a).neg using 1
        · ext r; rfl
        · ring
      have h2 := (h1.exp).div_const a
      convert h2 using 1
      field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero]
    have hpos : 0 ≤ Real.exp (-(a * t)) / a := by positivity
    linarith

/-- Elementary Beta-integral upper bound on $(0, t]$: for $p < 1$, $q < 1$, $t > 0$,
$\int_0^t (t - s)^{-p} s^{-q}\,ds \le (2^{\max(p, 0)}/(1 - q) + 2^{\max(q, 0)}/(1 - p))
t^{1 - p - q}$. -/
theorem integral_sub_rpow_mul_rpow_le {p q t : ℝ} (hp : p < 1) (hq : q < 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-p) * s ^ (-q)) (Set.Ioc 0 t) volume ∧
      ∫ s in Set.Ioc 0 t, (t - s) ^ (-p) * s ^ (-q) ≤
        ((2 : ℝ) ^ (max p 0) / (1 - q) + (2 : ℝ) ^ (max q 0) / (1 - p)) * t ^ (1 - p - q) := by
  let m : ℝ := t / 2
  have hm0 : 0 < m := half_pos ht
  have hmt : m < t := half_lt_self ht
  have hsub_meas : Measurable (fun s : ℝ ↦ (t - s) ^ (-p) * s ^ (-q)) :=
    ((measurable_const.sub measurable_id).pow_const (-p)).mul (measurable_id.pow_const (-q))
  have hleft_bd : ∀ s ∈ Set.Ioc 0 m,
      (t - s) ^ (-p) * s ^ (-q) ≤ ((2 : ℝ) ^ (max p 0) * t ^ (-p)) * s ^ (-q) := fun s hs ↦ by
    have hts_lo : m ≤ t - s := by have := hs.2; dsimp only [m] at this ⊢; linarith
    have hts_hi : t - s ≤ t := by linarith [hs.1]
    have hts_pow : (t - s) ^ (-p) ≤ (2 : ℝ) ^ (max p 0) * t ^ (-p) := by
      rcases le_or_gt 0 p with hp0 | hp0
      · rw [max_eq_left hp0]
        have h1 : (t - s) ^ (-p) ≤ m ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hm0 hts_lo (neg_nonpos.mpr hp0)
        refine h1.trans_eq ?_
        dsimp only [m]
        rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num), Real.inv_rpow two_pos.le,
          Real.rpow_neg two_pos.le, inv_inv, mul_comm]
      · rw [max_eq_right hp0.le, Real.rpow_zero, one_mul]
        exact Real.rpow_le_rpow (by linarith) hts_hi (by linarith)
    exact mul_le_mul_of_nonneg_right hts_pow (Real.rpow_nonneg hs.1.le _)
  have hright_bd : ∀ s ∈ Set.Ioc m t,
      (t - s) ^ (-p) * s ^ (-q) ≤ ((2 : ℝ) ^ (max q 0) * t ^ (-q)) * (t - s) ^ (-p) := fun s hs ↦ by
    have hs_lo : m ≤ s := hs.1.le
    have hs_hi : s ≤ t := hs.2
    have hs_pow : s ^ (-q) ≤ (2 : ℝ) ^ (max q 0) * t ^ (-q) := by
      rcases le_or_gt 0 q with hq0 | hq0
      · rw [max_eq_left hq0]
        have h1 : s ^ (-q) ≤ m ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos hm0 hs_lo (neg_nonpos.mpr hq0)
        refine h1.trans_eq ?_
        dsimp only [m]
        rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num), Real.inv_rpow two_pos.le,
          Real.rpow_neg two_pos.le, inv_inv, mul_comm]
      · rw [max_eq_right hq0.le, Real.rpow_zero, one_mul]
        exact Real.rpow_le_rpow (by linarith) hs_hi (by linarith)
    rw [mul_comm ((t - s) ^ (-p)) (s ^ (-q))]
    exact mul_le_mul_of_nonneg_right hs_pow (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (-q)) (Set.Ioc 0 m) volume :=
    (integrableOn_rpow_Ioc hq hm0.le).1
  have hint_ts : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-p)) (Set.Ioc m t) volume := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hmt.le).mp ?_
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m)
      (r := -p) (by linarith)).comp_sub_left t
    simpa only [sub_self, sub_zero, show t - (t - m) = m by ring] using h1.symm
  have hint1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-p) * s ^ (-q)) (Set.Ioc 0 m) volume :=
    (hint_s.const_mul _).mono' hsub_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
          (Real.rpow_nonneg hs.1.le _))]
        exact hleft_bd s hs))
  have hint2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-p) * s ^ (-q)) (Set.Ioc m t) volume :=
    (hint_ts.const_mul _).mono' hsub_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
          (Real.rpow_nonneg (by linarith [hs.1]) _))]
        exact hright_bd s hs))
  have hunion : Set.Ioc 0 t = Set.Ioc 0 m ∪ Set.Ioc m t :=
    (Set.Ioc_union_Ioc_eq_Ioc hm0.le hmt.le).symm
  have hdisj : Disjoint (Set.Ioc 0 m) (Set.Ioc m t) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hint_all : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-p) * s ^ (-q)) (Set.Ioc 0 t) volume := by
    rw [hunion]; exact hint1.union hint2
  refine ⟨hint_all, ?_⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  have hI1 : ∫ s in Set.Ioc 0 m, (t - s) ^ (-p) * s ^ (-q) ≤
      ((2 : ℝ) ^ (max p 0) / (1 - q)) * t ^ (1 - p - q) := by
    calc ∫ s in Set.Ioc 0 m, (t - s) ^ (-p) * s ^ (-q)
        ≤ ∫ s in Set.Ioc 0 m, ((2 : ℝ) ^ (max p 0) * t ^ (-p)) * s ^ (-q) :=
          setIntegral_mono_on hint1 (hint_s.const_mul _) measurableSet_Ioc hleft_bd
      _ = ((2 : ℝ) ^ (max p 0) * t ^ (-p)) * (m ^ (1 - q) / (1 - q)) := by
          rw [integral_const_mul, (integrableOn_rpow_Ioc hq hm0.le).2]
      _ ≤ ((2 : ℝ) ^ (max p 0) * t ^ (-p)) * (t ^ (1 - q) / (1 - q)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hm0.le hmt.le (by linarith)) (by linarith)) (by positivity)
      _ = ((2 : ℝ) ^ (max p 0) / (1 - q)) * (t ^ (-p) * t ^ (1 - q)) := by ring
      _ = ((2 : ℝ) ^ (max p 0) / (1 - q)) * t ^ (1 - p - q) := by
          rw [← Real.rpow_add ht]; congr 2; ring
  have hI2 : ∫ s in Set.Ioc m t, (t - s) ^ (-p) * s ^ (-q) ≤
      ((2 : ℝ) ^ (max q 0) / (1 - p)) * t ^ (1 - p - q) := by
    have hev_ts : ∫ s in Set.Ioc m t, (t - s) ^ (-p) = (t - m) ^ (1 - p) / (1 - p) := by
      rw [← intervalIntegral.integral_of_le hmt.le,
        intervalIntegral.integral_comp_sub_left (f := fun r : ℝ ↦ r ^ (-p)) t, sub_self,
        intervalIntegral.integral_of_le (by linarith : 0 ≤ t - m),
        (integrableOn_rpow_Ioc hp (by linarith : 0 ≤ t - m)).2]
    calc ∫ s in Set.Ioc m t, (t - s) ^ (-p) * s ^ (-q)
        ≤ ∫ s in Set.Ioc m t, ((2 : ℝ) ^ (max q 0) * t ^ (-q)) * (t - s) ^ (-p) :=
          setIntegral_mono_on hint2 (hint_ts.const_mul _) measurableSet_Ioc hright_bd
      _ = ((2 : ℝ) ^ (max q 0) * t ^ (-q)) * ((t - m) ^ (1 - p) / (1 - p)) := by
          rw [integral_const_mul, hev_ts]
      _ ≤ ((2 : ℝ) ^ (max q 0) * t ^ (-q)) * (t ^ (1 - p) / (1 - p)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (by linarith))
            (by positivity)
      _ = ((2 : ℝ) ^ (max q 0) / (1 - p)) * (t ^ (-q) * t ^ (1 - p)) := by ring
      _ = ((2 : ℝ) ^ (max q 0) / (1 - p)) * t ^ (1 - p - q) := by
          rw [← Real.rpow_add ht]; congr 2; ring
  linarith

/-- Sharp power-exponential integral bound: for $p \ge 0$, $a > 0$, $t \ge 0$,
$\int_0^t (t - s)^p e^{-a(t - s)}\,ds \le C(p) a^{-(p + 1)}$. -/
theorem exists_integral_sub_rpow_mul_exp_neg_const {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a t : ℝ}, 0 < a → 0 ≤ t →
      ∫ s in Set.Ioc 0 t, (t - s) ^ p * Real.exp (-(a * (t - s))) ≤ C * a ^ (-(p + 1)) := by
  obtain ⟨M, hM, hExp⟩ := exists_rpow_mul_exp_neg_const_pub hp (c := 1 / 2) (by norm_num)
  refine ⟨2 * M, by positivity, fun {a t} ha ht ↦ ?_⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ (t - s) ^ p * Real.exp (-(a * (t - s)))) (Set.Icc 0 t) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp).continuousOn.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)).neg).continuousOn
  have hint : IntegrableOn (fun s : ℝ ↦ (t - s) ^ p * Real.exp (-(a * (t - s))))
      (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (hcont.intervalIntegrable_of_Icc ht)
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-((a / 2) * (t - s))))
      (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)).neg).intervalIntegrable 0 t)
  have hpt : ∀ s ∈ Set.Ioc 0 t,
      (t - s) ^ p * Real.exp (-(a * (t - s))) ≤
        (M * a ^ (-p)) * Real.exp (-((a / 2) * (t - s))) := fun s hs ↦ by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hsplit : Real.exp (-(a * (t - s))) =
        Real.exp (-((1 / 2 : ℝ) * (a * (t - s)))) * Real.exp (-((a / 2) * (t - s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbd1 := hExp (a * (t - s)) (mul_nonneg ha.le hts)
    rw [Real.mul_rpow ha.le hts] at hbd1
    have hts_bd : (t - s) ^ p * Real.exp (-((1 / 2 : ℝ) * (a * (t - s)))) ≤ M * a ^ (-p) := by
      calc (t - s) ^ p * Real.exp (-((1 / 2 : ℝ) * (a * (t - s))))
          = a ^ (-p) * (a ^ p * (t - s) ^ p * Real.exp (-((1 / 2 : ℝ) * (a * (t - s))))) := by
            rw [← mul_assoc (a ^ (-p)), ← mul_assoc (a ^ (-p)), ← Real.rpow_add ha, neg_add_cancel,
              Real.rpow_zero, one_mul]
        _ ≤ a ^ (-p) * M := mul_le_mul_of_nonneg_left hbd1 (by positivity)
        _ = M * a ^ (-p) := mul_comm _ _
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hts_bd (Real.exp_nonneg _)
  calc ∫ s in Set.Ioc 0 t, (t - s) ^ p * Real.exp (-(a * (t - s)))
      ≤ ∫ s in Set.Ioc 0 t, (M * a ^ (-p)) * Real.exp (-((a / 2) * (t - s))) :=
        setIntegral_mono_on hint (hexp_int.const_mul _) measurableSet_Ioc hpt
    _ = (M * a ^ (-p)) * ∫ s in Set.Ioc 0 t, Real.exp (-((a / 2) * (t - s))) :=
        integral_const_mul _ _
    _ ≤ (M * a ^ (-p)) * (1 / (a / 2)) :=
        mul_le_mul_of_nonneg_left
          ((integral_exp_neg_sub_le (half_pos ha) ht).trans (min_le_right _ _)) (by positivity)
    _ = (2 * M) * (a ^ (-p) * a ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]; field_simp [ha.ne']
    _ = (2 * M) * a ^ (-(p + 1)) := by
        rw [← Real.rpow_add ha]; congr 2; ring

end SchauderBounds

end ProbabilityTheory
