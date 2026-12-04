/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.MoriwakiSmallSections
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.SiuMoriwakiPairing
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicSiegelLemma
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ArakelovLatticeDegree

/-!
# Arithmetic Hilbert–Samuel Small-Section Rank Lower Bounds and Successive-Minima Bounds

Standalone module for quantitative arithmetic Hilbert–Samuel small-section rank lower bounds and
successive-minima upper bounds (`HasAsymptoticNefSectionGrowth`,
`arithHilbertSamuel_smallSection_rank_lower`, `smallSection_successiveMinima_upper_of_topArithDeg`,
`arithHilbertSamuel_euclidean_rank_and_successiveMinima`), with closed `0`-binder witnesses
($\mathbb{P}^1_{\mathbb{Z}}$, $\mathbb{P}^2_{\mathbb{Z}}$, $\mathrm{Spec}\,\mathbb{Z}$) and
sharpness counterexamples.
References: Gillet–Soulé (1992, MR1189489), Bost–Gillet–Soulé (1994, MR1260106), Zhang (1995,
MR1254133), Yuan (2008, MR2425137), Moriwaki (2009, MR2496453), Bombieri–Vaaler (1983, MR0707346).
-/

public section

open Filter MeasureTheory Module NumberField NumberField.InfinitePlace Set Submodule
open AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov
open PaperLib.AlgebraicGeometry.Hermitian
open scoped BigOperators ENNReal Nat Pointwise Topology

namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Nef Asymptotic Riemann–Roch Section Growth -/

section NefSectionGrowth
/-- Nef asymptotic Riemann–Roch section-space growth
$h^0(X, L^{\otimes k}) = \frac{\mathrm{topDeg}}{d!}\,k^d + O(k^{d - 1})$, using integer exponent
`(X_dim : ℤ) - 1` so `X_dim = 0` yields `(k : ℝ)⁻¹` without `ℕ`-subtraction degeneracies while
agreeing with `(k : ℝ) ^ (X_dim - 1)` for `X_dim ≥ 1`. -/
@[expose] def HasAsymptoticNefSectionGrowth (X_dim : ℕ) (topDeg : ℝ) (h0 : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop,
    |(h0 k : ℝ) - (topDeg / (X_dim.factorial : ℝ)) * (k : ℝ) ^ X_dim| ≤
      C * (k : ℝ) ^ ((X_dim : ℤ) - 1)
/-- For `1 ≤ X_dim`, `HasAsymptoticNefSectionGrowth` uses natural power `(k : ℝ) ^ (X_dim - 1)`. -/
theorem hasAsymptoticNefSectionGrowth_iff_natPow {X_dim : ℕ} (hX : 1 ≤ X_dim) (topDeg : ℝ)
    (h0 : ℕ → ℕ) :
    HasAsymptoticNefSectionGrowth X_dim topDeg h0 ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop,
      |(h0 k : ℝ) - (topDeg / (X_dim.factorial : ℝ)) * (k : ℝ) ^ X_dim| ≤
        C * (k : ℝ) ^ (X_dim - 1) := by
  simp only [HasAsymptoticNefSectionGrowth,
    show ((X_dim : ℤ) - 1) = ((X_dim - 1 : ℕ) : ℤ) by omega, zpow_natCast]
/-- In dimension `0`, `HasAsymptoticNefSectionGrowth 0 topDeg h0` iff `(h0 k : ℝ) = topDeg`
eventually. -/
theorem hasAsymptoticNefSectionGrowth_zero_iff (topDeg : ℝ) (h0 : ℕ → ℕ) :
    HasAsymptoticNefSectionGrowth 0 topDeg h0 ↔ ∀ᶠ k : ℕ in Filter.atTop, (h0 k : ℝ) = topDeg := by
  refine ⟨fun ⟨C, _, hev⟩ ↦ ?_, fun hev ↦ ⟨0, le_rfl, hev.mono fun _ hk ↦ by simp [hk]⟩⟩
  have hlim : Tendsto (fun k : ℕ ↦ (h0 k : ℝ) - topDeg) atTop (𝓝 0) :=
    squeeze_zero_norm' (hev.mono fun _ hk ↦ by simpa [Real.norm_eq_abs, zpow_neg_one] using hk)
      ((tendsto_const_div_atTop_nhds_zero_nat C).congr fun _ ↦ div_eq_mul_inv C _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)))
  have hconst : ∀ k ≥ N, h0 k = h0 N := fun k hk ↦ by
    have hZ : |(h0 k : ℤ) - (h0 N : ℤ)| < 1 := by
      exact_mod_cast (show |(h0 k : ℝ) - (h0 N : ℝ)| < 1 by
        have := abs_sub ((h0 k : ℝ) - topDeg) ((h0 N : ℝ) - topDeg)
        rw [sub_sub_sub_cancel_right] at this
        linarith [show |(h0 k : ℝ) - topDeg| < 1 / 2 by simpa [Real.dist_eq] using hN k hk,
          show |(h0 N : ℝ) - topDeg| < 1 / 2 by simpa [Real.dist_eq] using hN N le_rfl])
    rw [abs_lt] at hZ; omega
  have heq : (h0 N : ℝ) = topDeg := tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop N).mono fun k hk ↦ congrArg Nat.cast (hconst k hk).symm))
    (by simpa using hlim.add_const topDeg)
  exact (eventually_ge_atTop N).mono fun k hk ↦ by rw [hconst k hk, heq]
/-- Leading asymptotic Riemann–Roch limit `(X_dim! : ℝ) * h0 k / k ^ X_dim → topDeg`. -/
theorem HasAsymptoticNefSectionGrowth.tendsto_factorial_mul_div_pow
    {X_dim : ℕ} {topDeg : ℝ} {h0 : ℕ → ℕ} (h : HasAsymptoticNefSectionGrowth X_dim topDeg h0) :
    Tendsto (fun k : ℕ ↦ (X_dim.factorial : ℝ) * (h0 k : ℝ) / (k : ℝ) ^ X_dim)
      atTop (𝓝 topDeg) := by
  rcases h with ⟨C, _, hev⟩
  have hfac : (0 : ℝ) < (X_dim.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos X_dim)
  have hdiff : Tendsto (fun k : ℕ ↦ (X_dim.factorial : ℝ) * (h0 k : ℝ) / (k : ℝ) ^ X_dim - topDeg)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat ((X_dim.factorial : ℝ) * C))
    filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hpow : (0 : ℝ) < (k : ℝ) ^ X_dim := pow_pos hk_pos X_dim
    rw [Real.norm_eq_abs, show (X_dim.factorial : ℝ) * (h0 k : ℝ) / (k : ℝ) ^ X_dim - topDeg =
        (X_dim.factorial : ℝ) * ((h0 k : ℝ) - (topDeg / (X_dim.factorial : ℝ)) * (k : ℝ) ^ X_dim) /
          (k : ℝ) ^ X_dim by field_simp [hfac.ne', hpow.ne'],
      abs_div, abs_mul, abs_of_pos hfac, abs_of_pos hpow]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hfac.le) hpow.le).trans_eq ?_
    rw [zpow_sub₀ hk_pos.ne', zpow_natCast, zpow_one]; field_simp [hpow.ne', hk_pos.ne']
  simpa using hdiff.add_const topDeg
/-- Nonnegativity and uniqueness of `topDeg`, plus eventual positivity when `0 < topDeg`. -/
theorem HasAsymptoticNefSectionGrowth.topDeg_nonneg_and_unique
    {X_dim : ℕ} {topDeg₁ : ℝ} {h0 : ℕ → ℕ} (h₁ : HasAsymptoticNefSectionGrowth X_dim topDeg₁ h0) :
    0 ≤ topDeg₁ ∧ (∀ topDeg₂, HasAsymptoticNefSectionGrowth X_dim topDeg₂ h0 → topDeg₁ = topDeg₂) ∧
      (0 < topDeg₁ → ∀ᶠ k : ℕ in atTop, 0 < h0 k) := by
  have hlim₁ := h₁.tendsto_factorial_mul_div_pow
  refine ⟨ge_of_tendsto' hlim₁ fun _ ↦ by positivity,
    fun _ h₂ ↦ tendsto_nhds_unique hlim₁ h₂.tendsto_factorial_mul_div_pow, fun hpos ↦ ?_⟩
  filter_upwards [hlim₁.eventually (lt_mem_nhds hpos), eventually_ge_atTop 1] with k hk _
  by_contra h0k; rw [Nat.eq_zero_of_not_pos h0k, Nat.cast_zero, mul_zero, zero_div] at hk
  exact lt_irrefl 0 hk
/-- Veronese pullback: for `1 ≤ m`, `k ↦ h0 (m * k)` has top degree `m ^ X_dim * topDeg`. -/
theorem HasAsymptoticNefSectionGrowth.comp_mul {X_dim m : ℕ} {topDeg : ℝ} {h0 : ℕ → ℕ}
    (hm : 1 ≤ m) (h : HasAsymptoticNefSectionGrowth X_dim topDeg h0) :
    HasAsymptoticNefSectionGrowth X_dim ((m : ℝ) ^ X_dim * topDeg) (fun k ↦ h0 (m * k)) := by
  rcases h with ⟨C, hC, hev⟩
  refine ⟨C * (m : ℝ) ^ ((X_dim : ℤ) - 1),
    mul_nonneg hC (zpow_nonneg (show (0 : ℝ) < m by exact_mod_cast hm).le _), ?_⟩
  filter_upwards [(tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hk ↦ by nlinarith⟩ :
      Tendsto (fun k : ℕ ↦ m * k) atTop atTop).eventually hev] with k hk
  rw [Nat.cast_mul, mul_pow, mul_zpow] at hk
  rwa [show (topDeg / (X_dim.factorial : ℝ)) * ((m : ℝ) ^ X_dim * (k : ℝ) ^ X_dim) =
      ((m : ℝ) ^ X_dim * topDeg / (X_dim.factorial : ℝ)) * (k : ℝ) ^ X_dim by ring,
    ← mul_assoc] at hk
/-- Every `GradedHermitianSectionRing K d V` (`1 ≤ d`) satisfies `HasAsymptoticNefSectionGrowth`. -/
theorem hasAsymptoticNefSectionGrowth_of_gradedHermitianSectionRing
    {K : Type*} [Field K] [NumberField K] {d : ℕ} {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    [∀ n, Module K (V n)] [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
    (G : GradedHermitianSectionRing K d V) (hd : 1 ≤ d) :
    HasAsymptoticNefSectionGrowth d G.leadRankCoeff (fun k ↦ (G.H0 k).rank) :=
  (hasAsymptoticNefSectionGrowth_iff_natPow hd _ _).mpr ⟨G.rankErrConst, G.rankErrConst_nonneg,
    (eventually_ge_atTop 1).mono fun k hk ↦ G.rank_growth k hk⟩
/-- On $\mathbb{P}^d$, `AmpleAsymptotics.projectiveSectionRank d` satisfies
`HasAsymptoticNefSectionGrowth d 1` for every `d : ℕ`. -/
theorem hasAsymptoticNefSectionGrowth_projectiveSectionRank (d : ℕ) :
    HasAsymptoticNefSectionGrowth d 1 (AmpleAsymptotics.projectiveSectionRank d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (hasAsymptoticNefSectionGrowth_zero_iff _ _).mpr (Eventually.of_forall fun _ ↦ by
      rw [AmpleAsymptotics.projectiveSectionRank_zero_left, Nat.cast_one])
  · rw [hasAsymptoticNefSectionGrowth_iff_natPow hd]
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    refine ⟨((d + 1 : ℕ) : ℝ) ^ d / (d.factorial : ℝ), by positivity,
      (eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩
    have hlo : (k : ℝ) ^ d ≤ (d.factorial : ℝ) * (AmpleAsymptotics.projectiveSectionRank d k : ℝ) :=
      by exact_mod_cast AmpleAsymptotics.pow_le_factorial_mul_projectiveSectionRank_nat d k
    have hhi : (d.factorial : ℝ) * (AmpleAsymptotics.projectiveSectionRank d k : ℝ) ≤
        ((k : ℝ) + (d : ℝ)) ^ d := by
      exact_mod_cast AmpleAsymptotics.factorial_mul_projectiveSectionRank_le_add_pow_nat d k
    have hbin : ((k : ℝ) + (d : ℝ)) ^ d - (k : ℝ) ^ d ≤
        ((d + 1 : ℕ) : ℝ) ^ d * (k : ℝ) ^ (d - 1) := by
      rw [add_pow, Finset.sum_range_succ]; simp only [Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      calc ∑ m ∈ Finset.range d, (k : ℝ) ^ m * (d : ℝ) ^ (d - m) * (d.choose m : ℝ)
          ≤ ∑ m ∈ Finset.range d, (k : ℝ) ^ (d - 1) * ((d : ℝ) ^ (d - m) * (d.choose m : ℝ)) :=
            Finset.sum_le_sum fun m hm ↦ by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
                (by exact_mod_cast hk) (by have := Finset.mem_range.mp hm; omega)) (by positivity)
        _ ≤ (k : ℝ) ^ (d - 1) * ∑ m ∈ Finset.range (d + 1),
              (1 : ℝ) ^ m * (d : ℝ) ^ (d - m) * (d.choose m : ℝ) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (by rw [Finset.sum_range_succ]; simp) (by positivity)
        _ = ((d + 1 : ℕ) : ℝ) ^ d * (k : ℝ) ^ (d - 1) := by
            rw [← add_pow, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (d : ℝ), mul_comm]
    rw [abs_of_nonneg (by rw [one_div, sub_nonneg, inv_mul_le_iff₀ hfac]; exact hlo),
      one_div, ← div_eq_inv_mul, div_mul_eq_mul_div,
      show (AmpleAsymptotics.projectiveSectionRank d k : ℝ) - (k : ℝ) ^ d / (d.factorial : ℝ) =
        ((d.factorial : ℝ) * (AmpleAsymptotics.projectiveSectionRank d k : ℝ) - (k : ℝ) ^ d) /
          (d.factorial : ℝ) by field_simp [hfac.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hfac.le
end NefSectionGrowth
/-! ### Section 2: Quantitative Arithmetic Hilbert–Samuel Small-Section Rank Lower Bounds -/
section SmallSectionRankLower
private lemma card_filter_lt_eq {D m : ℕ} (hm : m ≤ D) :
    (Finset.univ.filter fun i : Fin D ↦ i.1 < m).card = m := by
  simpa using Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
    (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun t _ ↦ ⟨⟨t.1, t.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
private lemma gamma_half_add_one_le_factorial' :
    ∀ r : ℕ, Real.Gamma ((r : ℝ) / 2 + 1) ≤ (r.factorial : ℝ)
  | 0 => by simp
  | 1 => by
      rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      norm_num; linarith [(Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))]
  | r + 2 => by
      rw [show (((r + 2 : ℕ) : ℝ) / 2 + 1) = ((r : ℝ) / 2 + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.factorial_succ]
      push_cast; rw [← mul_assoc]
      exact mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
        (gamma_half_add_one_le_factorial' r)
        (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
private lemma neg_log_polydiscVolumeFactor_le' (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    -Real.log (polydiscVolumeFactor K r) ≤
      (Module.finrank ℚ K : ℝ) * (r : ℝ) * Real.log ((r : ℝ) + 1) := by
  have hfl : (r.factorial : ℝ) ≤ ((r : ℝ) + 1) ^ r := by
    exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (Nat.le_succ r) r)
  have hgam : 0 < Real.Gamma ((r : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hinv : 0 < (((r : ℝ) + 1) ^ r)⁻¹ := by positivity
  have hprod : (((r : ℝ) + 1) ^ r)⁻¹ ^ Module.finrank ℚ K ≤ polydiscVolumeFactor K r := by
    rw [polydiscVolumeFactor_def]
    refine (show _ ≤ (((r : ℝ) + 1) ^ r)⁻¹ ^ (nrRealPlaces K + nrComplexPlaces K) from
      pow_le_pow_of_le_one hinv.le (inv_le_one_of_one_le₀ (one_le_pow₀
        (by linarith [Nat.cast_nonneg (α := ℝ) r])))
        (by have := InfinitePlace.card_add_two_mul_card_eq_rank (K := K); omega)).trans ?_
    rw [pow_add]
    refine mul_le_mul (pow_le_pow_left₀ hinv.le ?_ _) (pow_le_pow_left₀ hinv.le ?_ _)
      (pow_nonneg hinv.le _) (pow_nonneg (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _) hgam.le) _)
    · rw [← one_div]
      exact (one_div_le_one_div_of_le hgam ((gamma_half_add_one_le_factorial' r).trans hfl)).trans
        (div_le_div_of_nonneg_right
          (Real.one_le_rpow (by linarith [Real.two_le_pi]) (by positivity)) hgam.le)
    · rw [← one_div]; exact (one_div_le_one_div_of_le hfac hfl).trans
        (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith [Real.two_le_pi])) hfac.le)
  have hlog := Real.log_le_log (pow_pos hinv _) hprod
  rw [Real.log_pow, Real.log_inv, Real.log_pow] at hlog; linarith
private lemma tendsto_const_add_mul_log_div (c a : ℝ) :
    Tendsto (fun k : ℕ ↦ (c + a * Real.log ((k : ℝ) + 2)) / (k : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / (k : ℝ)) atTop (𝓝 1) :=
    (show Tendsto (fun k : ℕ ↦ (1 : ℝ) + 2 / (k : ℝ)) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 2)
    ).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      field_simp [(show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk).ne'])
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2) / (k : ℝ)) atTop (𝓝 0) := by
    simpa using (h1.mul h2).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      field_simp [hk_pos.ne', (show (0 : ℝ) < (k : ℝ) + 2 by linarith).ne'])
  simpa [add_div, mul_div_assoc] using
    (tendsto_const_div_atTop_nhds_zero_nat c).add (hlog.const_mul a)
private lemma sum_ge_card_mul_add_compl_mul {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (a b : ℝ) (ha : ∀ j, p j → a ≤ f j) (hb : ∀ j, ¬ p j → b ≤ f j) :
    ((Finset.univ.filter p).card : ℝ) * a +
      ((Fintype.card α : ℝ) - ((Finset.univ.filter p).card : ℝ)) * b ≤ ∑ j, f j := by
  classical
  set S := Finset.univ.filter p; set T := Finset.univ.filter fun j ↦ ¬ p j
  have hd : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hu : S ∪ T = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard : (S.card : ℝ) + (T.card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ])
  rw [show (Fintype.card α : ℝ) - (S.card : ℝ) = (T.card : ℝ) by linarith, ← hu,
    Finset.sum_union hd]
  exact add_le_add (by simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := S) fun j hj ↦ ha j (Finset.mem_filter.mp hj).2)
    (by simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := T) fun j hj ↦ hb j (Finset.mem_filter.mp hj).2)
private lemma log_covolume_eq {K V : Type*} [Field K] [NumberField K] [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) :
    Real.log E.covolume =
      -E.arakelovDeg + (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) := by
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  rw [E.covolume_eq_exp_neg_arakelovDeg, Real.log_mul (Real.exp_pos _).ne'
    (pow_pos (Real.sqrt_pos.mpr hΔ) _).ne', Real.log_exp, Real.log_pow, Real.log_sqrt hΔ.le]; ring
private lemma supPlaceNorm_ge_exp_neg_muMax_div {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (E : HermitianLattice K V) {v : V} (hv : v ∈ E.lattice) (hv0 : v ≠ 0) :
    Real.exp (-E.muMax / (Module.finrank ℚ K : ℝ)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace K ↦ E.placeNorm w v) := by
  set σ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace K ↦ E.placeNorm w v)
  have hsq : E.globalNormSq v ≤ (Module.finrank ℚ K : ℝ) * σ ^ 2 := by
    rw [E.globalNormSq_def]
    refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (E.placeNorm_nonneg w v) (show E.placeNorm w v ≤ σ from Finset.le_sup'
        (f := fun u : InfinitePlace K ↦ E.placeNorm u v) (Finset.mem_univ w)) 2)
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h1 := le_of_mul_le_mul_left ((E.globalNormSq_ge_of_muMax hv hv0).trans hsq)
    (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  exact (sq_le_sq₀ (Real.exp_pos _).le (Finset.le_sup'_of_le (f := fun u ↦ E.placeNorm u v)
    (Finset.mem_univ (Classical.arbitrary _)) (E.placeNorm_nonneg _ _))).mp (by
      rw [← Real.exp_nat_mul]; simpa [show (2 : ℝ) * (-E.muMax / (Module.finrank ℚ K : ℝ)) =
        -2 * E.muMax / (Module.finrank ℚ K : ℝ) by ring] using h1)
private lemma eventually_log_rank_add_one_le {d : ℕ} {topDeg : ℝ} {h0 : ℕ → ℕ}
    (hgrow : HasAsymptoticNefSectionGrowth d topDeg h0) :
    ∃ A : ℝ, 1 ≤ A ∧ (∀ᶠ k : ℕ in atTop, (h0 k : ℝ) ≤ A * (k : ℝ) ^ d) ∧
      (∀ᶠ k : ℕ in atTop, Real.log ((h0 k : ℝ) + 1) ≤
        Real.log (A + 1) + (d : ℝ) * Real.log ((k : ℝ) + 2)) := by
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  let A : ℝ := (|topDeg| + 1) / (d.factorial : ℝ) + 1
  have hev_rk : ∀ᶠ k : ℕ in atTop, (h0 k : ℝ) ≤ A * (k : ℝ) ^ d := by
    filter_upwards [hgrow.tendsto_factorial_mul_div_pow.eventually
      (gt_mem_nhds (by linarith [le_abs_self topDeg] : topDeg < |topDeg| + 1)),
      eventually_ge_atTop 1] with k hk hk1
    have hpow : (0 : ℝ) < (k : ℝ) ^ d := pow_pos (by exact_mod_cast hk1) d
    have := ((div_lt_iff₀ hpow).mp hk).le
    exact (show (h0 k : ℝ) ≤ ((|topDeg| + 1) / (d.factorial : ℝ)) * (k : ℝ) ^ d by
      rw [div_mul_eq_mul_div, le_div_iff₀ hfac]; linarith).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) hpow.le)
  refine ⟨A, by dsimp only [A]; have : 0 ≤ (|topDeg| + 1) / (d.factorial : ℝ) := by positivity
                linarith, hev_rk, ?_⟩
  filter_upwards [hev_rk, eventually_ge_atTop 1] with k hk hk1
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (h0 k : ℝ) + 1)
    (show (h0 k : ℝ) + 1 ≤ (A + 1) * ((k : ℝ) + 2) ^ d by
      have : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hk1)
      have := pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith : (k : ℝ) ≤ k + 2) d; nlinarith)
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
private lemma sum_log_euclideanMinima_le {r : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))),
        Real.log (CovectorVolume.euclideanMinima Λ j) ≤
      Real.log (ZLattice.covolume Λ volume) + ((r : ℝ) / 2) * Real.log (r : ℝ) := by
  have hlog := Real.log_le_log (mul_pos (CovectorVolume.minimaProd_pos Λ)
    (CovectorVolume.unitBallVolume_pos (E := EuclideanSpace ℝ (Fin r))))
    (CovectorVolume.minimaProd_mul_unitBallVolume_le_two_pow_mul_covolume Λ)
  rw [Real.log_mul (CovectorVolume.minimaProd_pos Λ).ne'
      (CovectorVolume.unitBallVolume_pos (E := EuclideanSpace ℝ (Fin r))).ne',
    Real.log_mul (pow_pos two_pos _).ne' (ZLattice.covolume_pos Λ volume).ne',
    Real.log_pow, finrank_euclideanSpace_fin,
    show Real.log (CovectorVolume.minimaProd Λ) =
      ∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))),
        Real.log (CovectorVolume.euclideanMinima Λ j) from
      Real.log_prod fun j _ ↦ (CovectorVolume.euclideanMinima_pos Λ j).ne',
    show CovectorVolume.unitBallVolume (EuclideanSpace ℝ (Fin r)) =
      volume.real (euclideanUnitBall r : Set (EuclideanSpace ℝ (Fin r))) from
        congrArg volume.real (ConvexBody.coe_closedUnitBall (E := EuclideanSpace ℝ (Fin r))).symm]
    at hlog
  linarith [le_log_volume_real_euclideanUnitBall r]
variable {K : Type*} [Field K] [NumberField K] {d : ℕ}
variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
variable [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
/-- The $K$-subspace of $V_k$ spanned by integral sections of supremum norm at most $R$. -/
@[expose] noncomputable def supSmallSectionSubspace (G : GradedHermitianSectionRing K d V)
    (k : ℕ) (R : ℝ) : Submodule K (V k) :=
  Submodule.span K ((fun s : (G.H0 k).lattice ↦ (s : V k)) '' G.supSmallSections k R)
/-- The $K$-linear rank spanned by integral sections of supremum norm at most $R$. -/
@[expose] noncomputable def supSmallSectionRank (G : GradedHermitianSectionRing K d V)
    (k : ℕ) (R : ℝ) : ℕ :=
  Module.finrank K (supSmallSectionSubspace G k R)
/-- The $\mathbb{R}$-linear rank spanned by lattice small sections $\Lambda \cap B$. -/
@[expose] noncomputable def euclideanSmallSectionRank {r : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) (B : ConvexBody (EuclideanSpace ℝ (Fin r))) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (smallSectionSet Λ B))
/-- Monotonicity of `supSmallSectionRank` in the supremum-norm radius `R`. -/
@[gcongr] theorem supSmallSectionRank_mono (G : GradedHermitianSectionRing K d V) (k : ℕ)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : supSmallSectionRank G k R₁ ≤ supSmallSectionRank G k R₂ := by
  have _ : FiniteDimensional K (V k) := Module.Finite.of_isFullLattice (G.H0 k).lattice
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono fun _ hs ↦ hs.trans hR))
/-- Rank upper bound and zero-section vanishing for `supSmallSectionRank`. -/
theorem supSmallSectionRank_basic (G : GradedHermitianSectionRing K d V) (k : ℕ) :
    (∀ R : ℝ, supSmallSectionRank G k R ≤ (G.H0 k).rank) ∧
      (∀ {R : ℝ}, G.supSmallSections k R ⊆ {0} → supSmallSectionRank G k R = 0) := by
  have _ : FiniteDimensional K (V k) := Module.Finite.of_isFullLattice (G.H0 k).lattice
  refine ⟨fun _ ↦ (Submodule.finrank_le _).trans_eq (HermitianLattice.rank_def _).symm,
    fun {R} hsub ↦ ?_⟩
  rw [supSmallSectionRank, show supSmallSectionSubspace G k R = ⊥ by
    rw [supSmallSectionSubspace, Submodule.span_eq_bot]
    rintro _ ⟨s, hs, rfl⟩; simp [Set.mem_singleton_iff.mp (hsub hs)], finrank_bot]
/-- **Finite-Degree General-Radius Arakelov Log-Cardinality Lower Bound** for any `R > 0`. -/
theorem arakelovDeg_add_log_le_logSupSmallSectionCount (G : GradedHermitianSectionRing K d V)
    (k : ℕ) {R : ℝ} (hR : 0 < R) :
    (G.H0 k).arakelovDeg + ((Module.finrank ℚ K * (G.H0 k).rank : ℕ) : ℝ) * Real.log R ≤
      Real.log (G.supSmallSectionCount k R : ℝ) +
        ((G.H0 k).rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) +
        ((Module.finrank ℚ K * (G.H0 k).rank : ℕ) : ℝ) * Real.log (2 * G.distort k) +
        (Module.finrank ℚ K : ℝ) * ((G.H0 k).rank : ℝ) * Real.log (((G.H0 k).rank : ℝ) + 1) := by
  have hd : 0 < G.distort k := lt_of_lt_of_le zero_lt_one (G.one_le_distort k)
  have hR' : 0 < R / G.distort k := div_pos hR hd
  have hsub : (G.H0 k).smallSections (R / G.distort k) ⊆ G.supSmallSections k R := fun s hs ↦
    (G.supNorm_le_distort k (s : V k) (R / G.distort k)
      (((G.H0 k).mem_smallSections _ s).mp hs)).trans_eq (mul_div_cancel₀ R hd.ne')
  have hcnt : (G.H0 k).logSmallSectionCount (R / G.distort k) ≤
      Real.log (G.supSmallSectionCount k R : ℝ) := by
    rw [(G.H0 k).logSmallSectionCount_def]
    refine Real.log_le_log (by exact_mod_cast (G.H0 k).smallSectionCount_pos hR'.le) ?_
    rw [(G.H0 k).smallSectionCount_def]
    exact_mod_cast (Set.ncard_le_ncard hsub (G.finite_supSmallSections k R) :
      ((G.H0 k).smallSections (R / G.distort k)).ncard ≤ G.supSmallSectionCount k R)
  have hvc := (G.H0 k).arakelovDeg_le_logSmallSectionCount_add hR'
  rw [div_div_eq_mul_div, Real.log_div (mul_pos two_pos hd).ne' hR.ne'] at hvc
  linarith [neg_log_polydiscVolumeFactor_le' K (G.H0 k).rank]
/-- **Finite-Degree Bombieri–Vaaler Small-Section Rank Lower Bound** from `muMax ≤ M`. -/
theorem finite_supSmallSectionRank_lower_of_muMax (G : GradedHermitianSectionRing K d V)
    (k : ℕ) {R M : ℝ} (hR : 0 < R) (hmu : (G.H0 k).muMax ≤ M)
    (hden : 0 ≤ M + (Module.finrank ℚ K : ℝ) * Real.log (R / G.distort k)) :
    (G.H0 k).arakelovDeg +
        (Module.finrank ℚ K : ℝ) * ((G.H0 k).rank : ℝ) * Real.log (R / G.distort k) -
        ((G.H0 k).rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) -
        (Module.finrank ℚ K : ℝ) * ((G.H0 k).rank : ℝ) * Real.log 2 -
        (Module.finrank ℚ K : ℝ) * ((G.H0 k).rank : ℝ) * Real.log (((G.H0 k).rank : ℝ) + 1) ≤
      (supSmallSectionRank G k R : ℝ) *
        (M + (Module.finrank ℚ K : ℝ) * Real.log (R / G.distort k)) := by
  classical
  set E := G.H0 k; set r : ℕ := E.rank; set nK : ℕ := Module.finrank ℚ K
  have hd : 0 < G.distort k := lt_of_lt_of_le zero_lt_one (G.one_le_distort k)
  set R' : ℝ := R / G.distort k; have hR' : 0 < R' := div_pos hR hd
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · rw [E.arakelovDeg_of_rank_zero hr0, hr0]; simpa using mul_nonneg (Nat.cast_nonneg _) hden
  · have _ : FiniteDimensional K (V k) := Module.Finite.of_isFullLattice E.lattice
    obtain ⟨v, hv_li, hprod⟩ := E.exists_linearIndependent_smallSections_prod_supNorm_le hr_pos
    let σ : Fin r → ℝ := fun j ↦
      Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace K ↦ E.placeNorm w (v j : V k))
    have hσ_lb : ∀ j, Real.exp (-E.muMax / (nK : ℝ)) ≤ σ j := fun j ↦
      supPlaceNorm_ge_exp_neg_muMax_div E (v j).2 (hv_li.ne_zero j)
    have hσ_pos : ∀ j, 0 < σ j := fun j ↦ lt_of_lt_of_le (Real.exp_pos _) (hσ_lb j)
    let p : Fin r → Prop := fun j ↦ σ j ≤ R'
    have hcard_sm : (Finset.univ.filter p).card ≤ supSmallSectionRank G k R := by
      let S := Finset.univ.filter p
      refine ((Fintype.card_coe _).symm.trans (finrank_span_eq_card
          (hv_li.comp (Subtype.val : S → Fin r) Subtype.val_injective)).symm).trans_le
        (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨v j.1, (G.supNorm_le_distort k (v j.1 : V k) R' fun w ↦
        (Finset.le_sup' (fun u ↦ E.placeNorm u (v j.1 : V k)) (Finset.mem_univ w)).trans
          (Finset.mem_filter.mp j.2).2).trans_eq (mul_div_cancel₀ R hd.ne'), rfl⟩
    have hsum_lb := sum_ge_card_mul_add_compl_mul p (fun j ↦ (nK : ℝ) * Real.log (σ j))
      (-M) ((nK : ℝ) * Real.log R') (fun j _ ↦ by
        have hnK : (0 : ℝ) < (nK : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
        have h1 := mul_le_mul_of_nonneg_left
          (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hσ_lb j)) hnK.le
        rw [mul_div_cancel₀ _ hnK.ne'] at h1; linarith)
      (fun j hj ↦ mul_le_mul_of_nonneg_left (Real.log_le_log hR' (not_le.mp hj).le)
        (Nat.cast_nonneg _))
    rw [Fintype.card_fin] at hsum_lb
    have hvol := polydiscVolumeFactor_pos K r
    have hlog := Real.log_le_log (Finset.prod_pos fun j _ ↦ pow_pos (hσ_pos j) nK) hprod
    rw [Real.log_prod fun j _ ↦ (pow_pos (hσ_pos j) nK).ne',
      Real.log_mul (div_pos (pow_pos two_pos _) hvol).ne' E.covolume_pos.ne',
      Real.log_div (pow_pos two_pos _).ne' hvol.ne', Real.log_pow, Nat.cast_mul,
      show ∑ j : Fin r, Real.log (σ j ^ nK) = ∑ j : Fin r, (nK : ℝ) * Real.log (σ j) from
        Finset.sum_congr rfl fun _ _ ↦ Real.log_pow _ _] at hlog
    have := log_covolume_eq E; have := neg_log_polydiscVolumeFactor_le' K r
    exact (show _ ≤ ((Finset.univ.filter p).card : ℝ) * (M + (nK : ℝ) * Real.log R') by
      nlinarith).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sm) hden)
private lemma adelic_smallSection_asymptotic_of_radiusSeq
    (G : GradedHermitianSectionRing K d V) {v₀ deg C_err Λ c₁ α ε : ℝ} {Rseq : ℕ → ℝ}
    (hgrow : HasAsymptoticNefSectionGrowth d deg (fun k ↦ (G.H0 k).rank))
    (hdist : Tendsto (fun k : ℕ ↦ Real.log (G.distort k) / (k : ℝ)) atTop (𝓝 0))
    (hdeg : ∀ᶠ k : ℕ in atTop, (v₀ / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) -
        C_err * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg)
    (hmu : ∀ᶠ k : ℕ in atTop, (G.H0 k).muMax ≤ Λ * (k : ℝ) + c₁)
    (hRpos : ∀ᶠ k : ℕ in atTop, 0 < Rseq k)
    (hRlim : Tendsto (fun k : ℕ ↦ Real.log (Rseq k) / (k : ℝ)) atTop (𝓝 α)) (hε : 0 < ε) :
    (∀ᶠ k : ℕ in atTop, ((v₀ + (Module.finrank ℚ K : ℝ) * ((d + 1 : ℕ) : ℝ) * deg * α - ε) /
        ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) ≤
      Real.log (G.supSmallSectionCount k (Rseq k) : ℝ)) ∧
    (0 < Λ + (Module.finrank ℚ K : ℝ) * α → ∀ᶠ k : ℕ in atTop,
      ((v₀ + (Module.finrank ℚ K : ℝ) * ((d + 1 : ℕ) : ℝ) * deg * α) /
          (((d + 1).factorial : ℝ) * (Λ + (Module.finrank ℚ K : ℝ) * α)) - ε) * (k : ℝ) ^ d ≤
        (supSmallSectionRank G k (Rseq k) : ℝ)) := by
  set nK : ℝ := (Module.finrank ℚ K : ℝ)
  have hfac_d : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  obtain ⟨A, hA1, hev_rk, hev_logrk⟩ := eventually_log_rank_add_one_le hgrow
  let lD : ℝ := Real.log |(NumberField.discr K : ℝ)|
  let c0 : ℝ := (1 / 2 : ℝ) * |lD| + nK * Real.log 2 + nK * Real.log (A + 1)
  have hc0 : 0 ≤ c0 := add_nonneg (add_nonneg (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
  let loss : ℕ → ℝ := fun k ↦ (A * c0 + (|C_err| + A * nK * (d : ℝ)) * Real.log ((k : ℝ) + 2)) /
    (k : ℝ) + A * nK * (Real.log (G.distort k) / (k : ℝ))
  have hloss0 : Tendsto loss atTop (𝓝 0) := by
    simpa [loss] using (tendsto_const_add_mul_log_div (A * c0) (|C_err| + A * nK * (d : ℝ))).add
      (hdist.const_mul (A * nK))
  have hcore : ∀ᶠ k : ℕ in atTop, (v₀ / ((d + 1).factorial : ℝ) - loss k) * (k : ℝ) ^ (d + 1) ≤
      (G.H0 k).arakelovDeg - nK * ((G.H0 k).rank : ℝ) * Real.log (G.distort k) -
        ((G.H0 k).rank : ℝ) * ((1 / 2 : ℝ) * lD) - nK * ((G.H0 k).rank : ℝ) * Real.log 2 -
        nK * ((G.H0 k).rank : ℝ) * Real.log (((G.H0 k).rank : ℝ) + 1) := by
    filter_upwards [hdeg, hev_rk, hev_logrk, eventually_ge_atTop 1] with k hk_deg hk_rk hk_log hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hlog2 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hlogd : 0 ≤ Real.log (G.distort k) := Real.log_nonneg (G.one_le_distort k)
    have hrem : ((G.H0 k).rank : ℝ) * ((1 / 2 : ℝ) * lD + nK * (Real.log 2 + Real.log (G.distort k))
        + nK * Real.log (((G.H0 k).rank : ℝ) + 1)) ≤ A * (k : ℝ) ^ d *
          (c0 + nK * Real.log (G.distort k) + nK * (d : ℝ) * Real.log ((k : ℝ) + 2)) :=
      (mul_le_mul_of_nonneg_left (by
        dsimp only [c0]; linarith [le_abs_self lD, mul_le_mul_of_nonneg_left hk_log
          (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))]) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hk_rk (by positivity))
    have hrew : loss k * (k : ℝ) ^ (d + 1) = |C_err| * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) +
        A * (k : ℝ) ^ d * (c0 + nK * Real.log (G.distort k) +
          nK * (d : ℝ) * Real.log ((k : ℝ) + 2)) := by
      dsimp only [loss]; rw [pow_succ]; field_simp [hk_pos.ne']; ring
    have := mul_le_mul_of_nonneg_right (le_abs_self C_err) (mul_nonneg (pow_pos hk_pos d).le hlog2)
    rw [sub_mul, hrew]; linarith
  set V_lead : ℝ := v₀ + nK * ((d + 1 : ℕ) : ℝ) * deg * α
  let numSeq : ℕ → ℝ := fun k ↦ v₀ / ((d + 1).factorial : ℝ) - loss k +
    nK * (((G.H0 k).rank : ℝ) / (k : ℝ) ^ d) * (Real.log (Rseq k) / (k : ℝ))
  have hnum_lim : Tendsto numSeq atTop (𝓝 (V_lead / ((d + 1).factorial : ℝ))) := by
    rw [show V_lead / ((d + 1).factorial : ℝ) =
        v₀ / ((d + 1).factorial : ℝ) + nK * (deg / (d.factorial : ℝ)) * α by
      dsimp only [V_lead]; rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac_d.ne']]
    exact (show Tendsto (fun k : ℕ ↦ v₀ / ((d + 1).factorial : ℝ) - loss k) atTop _ by
      simpa using hloss0.const_sub (v₀ / ((d + 1).factorial : ℝ))).add
      ((((hgrow.tendsto_factorial_mul_div_pow.div_const (d.factorial : ℝ)).congr fun _ ↦ by
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hfac_d.ne']).const_mul nK).mul hRlim)
  have hterm_eq : ∀ k ≥ 1, nK * (((G.H0 k).rank : ℝ) / (k : ℝ) ^ d) *
      (Real.log (Rseq k) / (k : ℝ)) * (k : ℝ) ^ (d + 1) =
      nK * ((G.H0 k).rank : ℝ) * Real.log (Rseq k) := fun k hk1 ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [pow_succ]; field_simp [hk_pos.ne', (pow_pos hk_pos d).ne']
  refine ⟨?_, fun hden_pos ↦ ?_⟩
  · filter_upwards [hcore, hRpos, hnum_lim.eventually (lt_mem_nhds
      (show (V_lead - ε) / ((d + 1).factorial : ℝ) < V_lead / ((d + 1).factorial : ℝ) by
        rw [sub_div]; exact sub_lt_self _ (div_pos hε hfac))), eventually_ge_atTop 1]
      with k hk_core hk_R hk_num hk1
    have hvc := arakelovDeg_add_log_le_logSupSmallSectionCount G k hk_R
    rw [Nat.cast_mul, Real.log_mul two_ne_zero
      (lt_of_lt_of_le zero_lt_one (G.one_le_distort k)).ne'] at hvc
    have hmul := mul_le_mul_of_nonneg_right hk_num.le (pow_nonneg (Nat.cast_nonneg k) (d + 1))
    dsimp only [numSeq] at hmul; rw [add_mul, hterm_eq k hk1] at hmul; linarith
  · let denSeq : ℕ → ℝ := fun k ↦ Λ + nK * (Real.log (Rseq k) / (k : ℝ)) + c₁ / (k : ℝ) -
      nK * (Real.log (G.distort k) / (k : ℝ))
    have hden_lim : Tendsto denSeq atTop (𝓝 (Λ + nK * α)) := by
      simpa [denSeq] using (((tendsto_const_nhds (x := Λ)).add (hRlim.const_mul nK)).add
        (tendsto_const_div_atTop_nhds_zero_nat c₁)).sub (hdist.const_mul nK)
    filter_upwards [hcore, hmu, hRpos, hden_lim.eventually (lt_mem_nhds hden_pos),
      (show Tendsto (fun k ↦ numSeq k / denSeq k) atTop
        (𝓝 (V_lead / (((d + 1).factorial : ℝ) * (Λ + nK * α)))) by
        have hq := (hnum_lim.div hden_lim hden_pos.ne').congr fun _ ↦ rfl
        rwa [div_div] at hq).eventually (lt_mem_nhds (sub_lt_self _ hε)),
      eventually_ge_atTop 1] with k hk_core hk_mu hk_R hk_den hk_quot hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hd : 0 < G.distort k := lt_of_lt_of_le zero_lt_one (G.one_le_distort k)
    have hM : Λ * (k : ℝ) + c₁ + nK * Real.log (Rseq k / G.distort k) = denSeq k * (k : ℝ) := by
      dsimp only [denSeq]; rw [Real.log_div hk_R.ne' hd.ne']; field_simp [hk_pos.ne']; ring
    have hfin := finite_supSmallSectionRank_lower_of_muMax G k hk_R hk_mu
      (hM ▸ (mul_pos hk_den hk_pos).le)
    rw [hM, Real.log_div hk_R.ne' hd.ne'] at hfin
    refine (mul_le_mul_of_nonneg_right hk_quot.le (pow_pos hk_pos d).le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_den]; refine le_of_mul_le_mul_right ?_ hk_pos
    rw [mul_assoc, ← pow_succ]; dsimp only [numSeq] at *; rw [add_mul, hterm_eq k hk1]; linarith
/-- **Quantitative Arithmetic Hilbert–Samuel Small-Section Rank & Log-Cardinality Lower Bound**
(Gillet–Soulé 1992, Zhang 1995, Moriwaki 2009, Yuan 2008). -/
theorem arithHilbertSamuel_smallSection_rank_lower
    {P PK : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
    (S : ArakelovIntersectionPairing d P PK) (G : GradedHermitianSectionRing K d V) (L : P)
    {C_err Λ c₁ R ε : ℝ}
    (hgrow : HasAsymptoticNefSectionGrowth d (S.genericDeg L) (fun k ↦ (G.H0 k).rank))
    (hdist : Tendsto (fun k : ℕ ↦ Real.log (G.distort k) / (k : ℝ)) atTop (𝓝 0))
    (hdeg : ∀ᶠ k : ℕ in atTop,
      (S.selfIntersection L / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) -
          C_err * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg)
    (hbig : 0 < S.selfIntersection L)
    (hmu : ∀ᶠ k : ℕ in atTop, (G.H0 k).muMax ≤ Λ * (k : ℝ) + c₁) (hΛ : 0 < Λ)
    (hR : 0 < R) (hε : 0 < ε) :
    (∀ᶠ k : ℕ in atTop, ((S.selfIntersection L - ε) / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) ≤
      Real.log (G.supSmallSectionCount k R : ℝ)) ∧
    (∀ᶠ k : ℕ in atTop, (S.selfIntersection L / (((d + 1).factorial : ℝ) * Λ) - ε) * (k : ℝ) ^ d ≤
      (supSmallSectionRank G k R : ℝ)) ∧
    (∀ᶠ k : ℕ in atTop, ((S.selfIntersection L + (Module.finrank ℚ K : ℝ) * ((d + 1 : ℕ) : ℝ) *
        S.genericDeg L * Real.log R - ε) / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) ≤
      Real.log (G.supSmallSectionCount k (R ^ k) : ℝ)) ∧
    (0 < Λ + (Module.finrank ℚ K : ℝ) * Real.log R → ∀ᶠ k : ℕ in atTop,
      ((S.selfIntersection L + (Module.finrank ℚ K : ℝ) * ((d + 1 : ℕ) : ℝ) * S.genericDeg L *
          Real.log R) / (((d + 1).factorial : ℝ) * (Λ + (Module.finrank ℚ K : ℝ) * Real.log R))
        - ε) * (k : ℝ) ^ d ≤ (supSmallSectionRank G k (R ^ k) : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ d ≤ (supSmallSectionRank G k R : ℝ)) := by
  have h1 : ∀ {δ : ℝ}, 0 < δ → _ := fun {δ} hδ ↦ adelic_smallSection_asymptotic_of_radiusSeq G
    (Rseq := fun _ ↦ R) (α := 0) hgrow hdist hdeg hmu (Eventually.of_forall fun _ ↦ hR)
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log R)) hδ
  have h2 := adelic_smallSection_asymptotic_of_radiusSeq G (Rseq := fun k ↦ R ^ k)
    (α := Real.log R) hgrow hdist hdeg hmu (Eventually.of_forall fun k ↦ pow_pos hR k)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      dsimp only; rw [Real.log_pow,
        mul_div_cancel_left₀ _ (show (0 : ℝ) < k by exact_mod_cast hk).ne'])) hε
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  set rate : ℝ := S.selfIntersection L / (((d + 1).factorial : ℝ) * Λ)
  have hrate : 0 < rate := by positivity
  refine ⟨by simpa only [mul_zero, add_zero] using (h1 hε).1,
    by simpa only [mul_zero, add_zero] using (h1 hε).2 (by simpa using hΛ), h2.1, h2.2,
    rate / 2, half_pos hrate,
    (by simpa only [mul_zero, add_zero] using (h1 (half_pos hrate)).2 (by simpa using hΛ) :
      ∀ᶠ k in atTop, _).mono fun _ hk ↦ by rwa [sub_half] at hk⟩
end SmallSectionRankLower
/-! ### Section 3: Explicit Successive-Minima & Logarithmic Covolume Upper Bounds -/
section SuccessiveMinimaUpper
variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
/-- The `i`-th archimedean polydisc successive minimum $\lambda_i(\overline{E})$ of an adelic
Hermitian lattice `E`, indexed by `Fin (Module.finrank ℚ K * E.rank)`. -/
@[expose] noncomputable def polydiscSuccessiveMin (E : HermitianLattice K V)
    (i : Fin (Module.finrank ℚ K * E.rank)) : ℝ :=
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  ZLattice.successiveMin E.realLattice (E.unitPolydiscBody zero_le_one)
    (i.cast E.finrank_ambientArchSpace.symm)
/-- Positivity, monotonicity, and maximal-slope lower bound for `polydiscSuccessiveMin`. -/
theorem polydiscSuccessiveMin_basic (E : HermitianLattice K V) :
    (∀ i, 0 < polydiscSuccessiveMin E i) ∧ Monotone (polydiscSuccessiveMin E) ∧
      (∀ i, Real.exp (-E.muMax / (Module.finrank ℚ K : ℝ)) ≤ polydiscSuccessiveMin E i) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hmono : Monotone (polydiscSuccessiveMin E) := fun _ _ hij ↦
    ZLattice.monotone_successiveMin E.realLattice E.zero_mem_interior_unitPolydiscBody
      (Fin.mk_le_mk.mpr hij)
  refine ⟨fun _ ↦ ZLattice.successiveMin_pos E.realLattice E.zero_mem_interior_unitPolydiscBody _,
    hmono, fun i ↦ ?_⟩
  let i₀ : Fin (Module.finrank ℚ K * E.rank) := ⟨0, Nat.pos_of_ne_zero fun h0 ↦ (h0 ▸ i).elim0⟩
  obtain ⟨a, ha_li, ha_prop⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
    E.realLattice E.zero_mem_interior_unitPolydiscBody
  let idx₀ := i₀.cast E.finrank_ambientArchSpace.symm
  let v : E.lattice := E.archEmbedEquivRealLattice.symm ⟨a idx₀, (ha_prop idx₀).1⟩
  have hv_emb : E.archEmbed (v : V) = a idx₀ := by
    rw [← E.archEmbedEquivRealLattice_apply v, LinearEquiv.apply_symm_apply]
  exact (supPlaceNorm_ge_exp_neg_muMax_div E v.2
    fun h0 ↦ ha_li.ne_zero idx₀ (by rw [← hv_emb, h0, map_zero])).trans
    ((Finset.sup'_le _ _ fun w _ ↦
      ((hv_emb ▸ E.placeNorm_le_gauge_unitPolydiscBody w (v : V))).trans_eq (ha_prop idx₀).2).trans
      (hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.1))))
/-- **Finite-Degree Minkowski Second Theorem Upper Bounds on Polydisc Successive Minima**. -/
theorem sum_log_polydiscSuccessiveMin_le_and_ith_bound (E : HermitianLattice K V)
    (hrk : 0 < E.rank) :
    let D : ℕ := Module.finrank ℚ K * E.rank
    have hD : 0 < D := mul_pos Module.finrank_pos hrk
    (∑ i : Fin D, Real.log (polydiscSuccessiveMin E i) ≤
        Real.log E.covolume + (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log ((E.rank : ℝ) + 1)) ∧
    ((D : ℝ) * Real.log (polydiscSuccessiveMin E ⟨0, hD⟩) ≤
        Real.log E.covolume + (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log ((E.rank : ℝ) + 1)) ∧
    (∀ {M : ℝ}, E.muMax ≤ M → ∀ j : Fin D,
      ((D - j.1 : ℕ) : ℝ) * Real.log (polydiscSuccessiveMin E j) ≤
        Real.log E.covolume + (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log ((E.rank : ℝ) + 1) +
          (j.1 : ℝ) * (M / (Module.finrank ℚ K : ℝ))) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  set D : ℕ := Module.finrank ℚ K * E.rank; have hD : 0 < D := mul_pos Module.finrank_pos hrk
  have hbas := polydiscSuccessiveMin_basic E
  have hsum : ∑ i : Fin D, Real.log (polydiscSuccessiveMin E i) ≤
      Real.log E.covolume + (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log ((E.rank : ℝ) + 1) := by
    have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
      E.realLattice volume (K := E.unitPolydiscBody zero_le_one)
      fun _ hx ↦ E.neg_mem_unitPolydiscBody zero_le_one hx
    rw [← Fintype.prod_equiv (finCongr E.finrank_ambientArchSpace.symm) (polydiscSuccessiveMin E) _
        (fun _ ↦ rfl), E.volume_real_unitPolydiscBody zero_le_one, one_pow, mul_one,
      E.finrank_ambientArchSpace, ← HermitianLattice.ambientVolume_def E.metric, ← E.covolume_def]
      at hmink
    have hlog := Real.log_le_log
      (mul_pos (Finset.prod_pos fun i _ ↦ hbas.1 i) (polydiscVolumeFactor_pos K E.rank)) hmink
    rw [Real.log_mul (Finset.prod_pos fun i _ ↦ hbas.1 i).ne'
        (polydiscVolumeFactor_pos K E.rank).ne', Real.log_prod fun i _ ↦ (hbas.1 i).ne',
      Real.log_mul (pow_pos two_pos _).ne' E.covolume_pos.ne', Real.log_pow] at hlog
    have := neg_log_polydiscVolumeFactor_le' K E.rank
    rw [show (D : ℝ) = (Module.finrank ℚ K : ℝ) * (E.rank : ℝ) by dsimp only [D]; rw [Nat.cast_mul]]
      at hlog ⊢; linarith
  refine ⟨hsum, (?_ : (D : ℝ) * Real.log (polydiscSuccessiveMin E ⟨0, hD⟩) ≤ _).trans hsum,
    fun {M} hM j ↦ ?_⟩
  · simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D))) fun i _ ↦
        Real.log_le_log (hbas.1 ⟨0, hD⟩)
          (hbas.2.1 (show (⟨0, hD⟩ : Fin D) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
  · have hsplit := sum_ge_card_mul_add_compl_mul (fun i : Fin D ↦ i.1 < j.1)
      (fun i ↦ Real.log (polydiscSuccessiveMin E i))
      (-(M / (Module.finrank ℚ K : ℝ))) (Real.log (polydiscSuccessiveMin E j))
      (fun i _ ↦ (show -(M / (Module.finrank ℚ K : ℝ)) ≤ -E.muMax / (Module.finrank ℚ K : ℝ) by
        rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hM
          (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))).le)).trans
        (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hbas.2.2 i)))
      (fun i hi ↦ Real.log_le_log (hbas.1 j) (hbas.2.1 (Fin.mk_le_mk.mpr (not_lt.mp hi))))
    rw [card_filter_lt_eq j.2.le, Fintype.card_fin, ← Nat.cast_sub j.2.le] at hsplit; linarith
private lemma polydisc_ith_min_upper_step {d : ℕ} {W : ℕ → Type*} [∀ n, AddCommGroup (W n)]
    [∀ n, Module K (W n)] [∀ n, Module (𝓞 K) (W n)] [∀ n, IsScalarTower (𝓞 K) K (W n)]
    (G : GradedHermitianSectionRing K d W) {v₀ deg A Λ c₁ θ ε : ℝ}
    (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcov2 : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ k : ℕ in atTop, 0 < (G.H0 k).rank ∧
      Real.log (G.H0 k).covolume / ((k : ℝ) * ((G.H0 k).rank : ℝ)) ≤
        -(v₀ / (((d + 1 : ℕ) : ℝ) * deg)) + δ)
    (hev_logrk : ∀ᶠ k : ℕ in atTop, Real.log (((G.H0 k).rank : ℝ) + 1) ≤
      Real.log (A + 1) + (d : ℝ) * Real.log ((k : ℝ) + 2))
    (hmu : ∀ᶠ k : ℕ in atTop, (G.H0 k).muMax ≤ Λ * (k : ℝ) + c₁) :
    ∀ᶠ k : ℕ in atTop, ∀ j : Fin (Module.finrank ℚ K * (G.H0 k).rank),
      (j.1 : ℝ) ≤ θ * ((Module.finrank ℚ K * (G.H0 k).rank : ℕ) : ℝ) →
      Real.log (polydiscSuccessiveMin (G.H0 k) j) ≤
        ((θ * Λ - v₀ / (((d + 1 : ℕ) : ℝ) * deg)) /
          ((Module.finrank ℚ K : ℝ) * (1 - θ)) + ε) * (k : ℝ) := by
  set nK : ℝ := (Module.finrank ℚ K : ℝ); have hnK : 0 < nK := Nat.cast_pos.mpr Module.finrank_pos
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1; set δ : ℝ := (1 - θ) * ε / 3
  have hδ : 0 < δ := by positivity
  filter_upwards [hcov2 (mul_pos hnK hδ), hev_logrk, hmu,
    (tendsto_const_add_mul_log_div (Real.log 2 + Real.log (A + 1)) (d : ℝ)).eventually
      (gt_mem_nhds hδ),
    (tendsto_const_div_atTop_nhds_zero_nat (|c₁| / nK)).eventually (gt_mem_nhds hδ),
    eventually_ge_atTop 1] with k ⟨hk_rk, hk_cov⟩ hk_log hk_mu hk_tail hk_c1 hk1
  set D : ℕ := Module.finrank ℚ K * (G.H0 k).rank; intro j hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast mul_pos Module.finrank_pos hk_rk
  have hith := (sum_log_polydiscSuccessiveMin_le_and_ith_bound (G.H0 k) hk_rk).2.2 hk_mu j
  change ((D - j.1 : ℕ) : ℝ) * _ ≤ _ + (D : ℝ) * _ + (D : ℝ) * _ + _ * (_ / nK) at hith
  have hstep := mul_le_mul_of_nonneg_right
    (show (1 - θ) * (D : ℝ) ≤ ((D - j.1 : ℕ) : ℝ) by rw [Nat.cast_sub j.2.le]; linarith)
    (show 0 ≤ Real.log (polydiscSuccessiveMin (G.H0 k) j) + (Λ * (k : ℝ) + c₁) / nK by
      have h1 := Real.log_le_log (Real.exp_pos _) ((polydiscSuccessiveMin_basic (G.H0 k)).2.2 j)
      rw [Real.log_exp, neg_div] at h1; linarith [div_le_div_of_nonneg_right hk_mu hnK.le])
  have hD_mul : ((D - j.1 : ℕ) : ℝ) * ((Λ * (k : ℝ) + c₁) / nK) +
      (j.1 : ℝ) * ((Λ * (k : ℝ) + c₁) / nK) = (D : ℝ) * ((Λ * (k : ℝ) + c₁) / nK) := by
    rw [← add_mul, Nat.cast_sub j.2.le, sub_add_cancel]
  have hcov_D : Real.log (G.H0 k).covolume ≤
      (-(v₀ / (((d + 1 : ℕ) : ℝ) * deg)) / nK + δ) * (k : ℝ) * (D : ℝ) := by
    have := (div_le_iff₀ (mul_pos hk_pos (by exact_mod_cast hk_rk : (0 : ℝ) < (G.H0 k).rank))).mp
      hk_cov
    rw [show (D : ℝ) = nK * ((G.H0 k).rank : ℝ) by dsimp only [D]; rw [Nat.cast_mul]]
    exact this.trans_eq (by field_simp [hnK.ne'])
  have htail_D := mul_le_mul_of_nonneg_left
    (by have := ((div_lt_iff₀ hk_pos).mp hk_tail).le; linarith :
      Real.log 2 + Real.log (((G.H0 k).rank : ℝ) + 1) ≤ δ * (k : ℝ)) hD_pos.le
  have hc1_D : θ * (D : ℝ) * ((Λ * (k : ℝ) + c₁) / nK) ≤
      (D : ℝ) * ((θ * Λ / nK + δ) * (k : ℝ)) := by
    have h1 : θ * (c₁ / nK) ≤ δ * (k : ℝ) := by
      have := ((div_lt_iff₀ hk_pos).mp hk_c1).le
      have := div_le_div_of_nonneg_right (le_abs_self c₁) hnK.le
      nlinarith [div_nonneg (abs_nonneg c₁) hnK.le]
    have := mul_le_mul_of_nonneg_left h1 hD_pos.le
    rw [add_div, mul_add, mul_comm θ (D : ℝ), mul_assoc, mul_assoc]
    linarith [show (D : ℝ) * (θ * (Λ * (k : ℝ) / nK)) = (D : ℝ) * (θ * Λ / nK * (k : ℝ)) by ring]
  have hrhs : (1 - θ) * (D : ℝ) * (((θ * Λ - v₀ / (((d + 1 : ℕ) : ℝ) * deg)) /
      (nK * (1 - θ)) + ε) * (k : ℝ)) = (-(v₀ / (((d + 1 : ℕ) : ℝ) * deg)) / nK + δ) * (k : ℝ) *
      (D : ℝ) + (D : ℝ) * (δ * (k : ℝ)) + (D : ℝ) * ((θ * Λ / nK + δ) * (k : ℝ)) := by
    dsimp only [δ]; field_simp [hnK.ne', h1mθ.ne']; ring
  rw [← mul_le_mul_iff_left₀ (mul_pos h1mθ hD_pos)]; rw [mul_add, mul_add] at hstep; linarith
/-- **Explicit Upper Bounds on Successive Minima & Logarithmic Covolume from Top Arithmetic
Self-Intersection Degree** (Gillet–Soulé 1992, Bost–Gillet–Soulé 1994, Zhang 1995). -/
theorem smallSection_successiveMinima_upper_of_topArithDeg
    {d : ℕ} {P PK : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]
    {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]
    [∀ n, Module (𝓞 K) (W n)] [∀ n, IsScalarTower (𝓞 K) K (W n)]
    (S : ArakelovIntersectionPairing d P PK) (G : GradedHermitianSectionRing K d W) (L : P)
    {C_err ε : ℝ}
    (hgrow : HasAsymptoticNefSectionGrowth d (S.genericDeg L) (fun k ↦ (G.H0 k).rank))
    (hdeg_pos : 0 < S.genericDeg L) (hdeg : ∀ᶠ k : ℕ in atTop,
      (S.selfIntersection L / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) -
        C_err * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg) (hε : 0 < ε) :
    (∀ᶠ k : ℕ in atTop, Real.log (G.H0 k).covolume ≤
      -((S.selfIntersection L - ε) / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1)) ∧
    (∀ᶠ k : ℕ in atTop, 0 < (G.H0 k).rank ∧
      Real.log (G.H0 k).covolume / ((k : ℝ) * ((G.H0 k).rank : ℝ)) ≤
        -(S.selfIntersection L / (((d + 1 : ℕ) : ℝ) * S.genericDeg L)) + ε) ∧
    (∀ᶠ k : ℕ in atTop, ∃ hD : 0 < Module.finrank ℚ K * (G.H0 k).rank,
      (∑ i : Fin (Module.finrank ℚ K * (G.H0 k).rank),
          Real.log (polydiscSuccessiveMin (G.H0 k) i)) /
          ((Module.finrank ℚ K * (G.H0 k).rank : ℕ) : ℝ) ≤
        -(S.selfIntersection L /
          ((Module.finrank ℚ K : ℝ) * ((d + 1 : ℕ) : ℝ) * S.genericDeg L) - ε) * (k : ℝ) ∧
      polydiscSuccessiveMin (G.H0 k) ⟨0, hD⟩ ≤ Real.exp (-(S.selfIntersection L /
        ((Module.finrank ℚ K : ℝ) * ((d + 1 : ℕ) : ℝ) * S.genericDeg L) - ε) * (k : ℝ))) ∧
    (∀ {Λ c₁ θ : ℝ}, (∀ᶠ k : ℕ in atTop, (G.H0 k).muMax ≤ Λ * (k : ℝ) + c₁) → 0 ≤ θ → θ < 1 →
      ∀ᶠ k : ℕ in atTop, ∀ j : Fin (Module.finrank ℚ K * (G.H0 k).rank),
        (j.1 : ℝ) ≤ θ * ((Module.finrank ℚ K * (G.H0 k).rank : ℕ) : ℝ) →
        Real.log (polydiscSuccessiveMin (G.H0 k) j) ≤
          ((θ * Λ - S.selfIntersection L / (((d + 1 : ℕ) : ℝ) * S.genericDeg L)) /
            ((Module.finrank ℚ K : ℝ) * (1 - θ)) + ε) * (k : ℝ)) := by
  set v₀ : ℝ := S.selfIntersection L; set deg : ℝ := S.genericDeg L
  set nK : ℝ := (Module.finrank ℚ K : ℝ); have hnK : 0 < nK := Nat.cast_pos.mpr Module.finrank_pos
  have hfac_d : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  obtain ⟨A, _, hev_rk, hev_logrk⟩ := eventually_log_rank_add_one_le hgrow
  let lD : ℝ := Real.log |(NumberField.discr K : ℝ)|
  let covErr : ℕ → ℝ := fun k ↦
    (A * ((1 / 2 : ℝ) * |lD|) + |C_err| * Real.log ((k : ℝ) + 2)) / (k : ℝ)
  have hcovErr0 : Tendsto covErr atTop (𝓝 0) :=
    tendsto_const_add_mul_log_div (A * ((1 / 2 : ℝ) * |lD|)) |C_err|
  have hcov_bd : ∀ᶠ k : ℕ in atTop, Real.log (G.H0 k).covolume ≤
      (-v₀ / ((d + 1).factorial : ℝ) + covErr k) * (k : ℝ) ^ (d + 1) := by
    filter_upwards [hdeg, hev_rk, eventually_ge_atTop 1] with k hk_deg hk_rk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have h1 := (mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * lD ≤ (1 / 2 : ℝ) * |lD| by
      linarith [le_abs_self lD]) (Nat.cast_nonneg ((G.H0 k).rank))).trans
      (mul_le_mul_of_nonneg_right hk_rk (by positivity))
    have := mul_le_mul_of_nonneg_right (le_abs_self C_err)
      (mul_nonneg (pow_pos hk_pos d).le (Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith)))
    have hrew : covErr k * (k : ℝ) ^ (d + 1) = A * (k : ℝ) ^ d * ((1 / 2 : ℝ) * |lD|) +
        |C_err| * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) := by
      dsimp only [covErr]; rw [pow_succ]; field_simp [hk_pos.ne']
    rw [log_covolume_eq, add_mul, hrew, neg_div]; linarith
  have hnorm_lim : Tendsto (fun k : ℕ ↦ (-v₀ / ((d + 1).factorial : ℝ) + covErr k) /
      (((G.H0 k).rank : ℝ) / (k : ℝ) ^ d)) atTop (𝓝 (-(v₀ / (((d + 1 : ℕ) : ℝ) * deg)))) := by
    rw [show -(v₀ / (((d + 1 : ℕ) : ℝ) * deg)) =
        (-v₀ / ((d + 1).factorial : ℝ)) / (deg / (d.factorial : ℝ)) by
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac_d.ne', hdeg_pos.ne']]
    exact ((show Tendsto (fun k : ℕ ↦ -v₀ / ((d + 1).factorial : ℝ) + covErr k) atTop _ by
      simpa using hcovErr0.const_add (-v₀ / ((d + 1).factorial : ℝ))).div
      ((hgrow.tendsto_factorial_mul_div_pow.div_const (d.factorial : ℝ)).congr fun _ ↦ by
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hfac_d.ne'])
      (div_pos hdeg_pos hfac_d).ne').congr fun _ ↦ rfl
  have hpart2_gen : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ k : ℕ in atTop, 0 < (G.H0 k).rank ∧
      Real.log (G.H0 k).covolume / ((k : ℝ) * ((G.H0 k).rank : ℝ)) ≤
        -(v₀ / (((d + 1 : ℕ) : ℝ) * deg)) + δ := fun {δ} hδ ↦ by
    filter_upwards [hcov_bd, hgrow.topDeg_nonneg_and_unique.2.2 hdeg_pos,
      hnorm_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)), eventually_ge_atTop 1]
      with k hk_bd hk_pos_rk hk_lim hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hrk_pos : (0 : ℝ) < ((G.H0 k).rank : ℝ) := by exact_mod_cast hk_pos_rk
    refine ⟨hk_pos_rk, ((div_le_iff₀ (mul_pos hk_pos hrk_pos)).mpr (hk_bd.trans_eq (by
      rw [pow_succ]; field_simp [hk_pos.ne', hrk_pos.ne', (pow_pos hk_pos d).ne']))).trans
      hk_lim.le⟩
  refine ⟨?_, hpart2_gen hε, ?_, fun hmu hθ0 hθ1 ↦
    polydisc_ith_min_upper_step G hε hθ0 hθ1 hpart2_gen hev_logrk hmu⟩
  · filter_upwards [hcov_bd, hcovErr0.eventually (gt_mem_nhds (div_pos hε hfac)),
      eventually_ge_atTop 1] with k hk_bd hk_err hk1
    exact hk_bd.trans (mul_le_mul_of_nonneg_right (by rw [sub_div, neg_sub, neg_div]; linarith)
      (pow_pos (by exact_mod_cast hk1 : (0 : ℝ) < k) _).le)
  · filter_upwards [hpart2_gen (mul_pos hnK (half_pos hε)), hev_logrk,
      (tendsto_const_add_mul_log_div (Real.log 2 + Real.log (A + 1)) (d : ℝ)).eventually
        (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 1]
      with k ⟨hk_rk, hk_cov⟩ hk_log hk_tail hk1
    set D : ℕ := Module.finrank ℚ K * (G.H0 k).rank
    have hD : 0 < D := mul_pos Module.finrank_pos hk_rk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hrk_pos : (0 : ℝ) < ((G.H0 k).rank : ℝ) := by exact_mod_cast hk_rk
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hmink := sum_log_polydiscSuccessiveMin_le_and_ith_bound (G.H0 k) hk_rk
    have hdiv_bound : (Real.log (G.H0 k).covolume + (D : ℝ) * Real.log 2 +
        (D : ℝ) * Real.log (((G.H0 k).rank : ℝ) + 1)) / (D : ℝ) ≤
        -(v₀ / (nK * ((d + 1 : ℕ) : ℝ) * deg) - ε) * (k : ℝ) := by
      rw [div_le_iff₀ hD_pos,
        show (D : ℝ) = nK * ((G.H0 k).rank : ℝ) by dsimp only [D, nK]; rw [Nat.cast_mul]]
      have := (div_le_iff₀ (mul_pos hk_pos hrk_pos)).mp hk_cov
      have := mul_le_mul_of_nonneg_left (by have := ((div_lt_iff₀ hk_pos).mp hk_tail).le; linarith :
          Real.log 2 + Real.log (((G.H0 k).rank : ℝ) + 1) ≤ (ε / 2) * (k : ℝ))
        (mul_pos hnK hrk_pos).le
      have : -(v₀ / (nK * ((d + 1 : ℕ) : ℝ) * deg) - ε) * (k : ℝ) * (nK * ((G.H0 k).rank : ℝ)) =
          (-(v₀ / (((d + 1 : ℕ) : ℝ) * deg)) + nK * (ε / 2)) * ((k : ℝ) * ((G.H0 k).rank : ℝ)) +
            nK * ((G.H0 k).rank : ℝ) * ((ε / 2) * (k : ℝ)) := by field_simp [hnK.ne']; ring
      linarith
    have h0_log := (div_le_div_of_nonneg_right hmink.2.1 hD_pos.le).trans hdiv_bound
    rw [mul_div_cancel_left₀ _ hD_pos.ne'] at h0_log
    exact ⟨hD, (div_le_div_of_nonneg_right hmink.1 hD_pos.le).trans hdiv_bound, by
      simpa [Real.exp_log ((polydiscSuccessiveMin_basic (G.H0 k)).1 ⟨0, hD⟩)] using
        Real.exp_le_exp.mpr h0_log⟩
private lemma euclidean_covol_and_firstMin_of_arithChi_lim {d : ℕ} {r : ℕ → ℕ}
    (Λ_lat : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (r k))))
    [∀ k, DiscreteTopology (Λ_lat k)] [∀ k, IsZLattice ℝ (Λ_lat k)]
    {v₀ deg ε : ℝ} (hgrow : HasAsymptoticNefSectionGrowth d deg r) (hdeg_pos : 0 < deg)
    (hε : 0 < ε) (hchi : Tendsto (fun k : ℕ ↦ ((d + 1).factorial : ℝ) *
      arithEulerChar (Λ_lat k) volume / (k : ℝ) ^ (d + 1)) atTop (𝓝 v₀)) :
    (∀ᶠ k : ℕ in atTop, Real.log (ZLattice.covolume (Λ_lat k) volume) ≤
        -((v₀ - ε) / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1)) ∧
    (∀ᶠ k : ℕ in atTop, ∃ hr : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))),
      (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k)))),
          Real.log (CovectorVolume.euclideanMinima (Λ_lat k) i)) / (r k : ℝ) ≤
        -(v₀ / (((d + 1 : ℕ) : ℝ) * deg) - ε) * (k : ℝ) ∧
      CovectorVolume.euclideanMinima (Λ_lat k) ⟨0, hr⟩ ≤
        Real.exp (-(v₀ / (((d + 1 : ℕ) : ℝ) * deg) - ε) * (k : ℝ))) := by
  have hfac_d : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  obtain ⟨A, _, _, hev_logrk⟩ := eventually_log_rank_add_one_le hgrow
  refine ⟨?_, ?_⟩
  · filter_upwards [hchi.eventually (lt_mem_nhds (sub_lt_self v₀ hε)),
      eventually_ge_atTop 1] with k hk hk1
    have := ((lt_div_iff₀ (pow_pos (by exact_mod_cast hk1 : (0 : ℝ) < k) (d + 1))).mp hk).le
    rw [arithEulerChar_def] at this; rw [neg_mul, div_mul_eq_mul_div, le_neg, div_le_iff₀ hfac]
    linarith
  · have hratio : Tendsto (fun k : ℕ ↦ (((d + 1).factorial : ℝ) * arithEulerChar (Λ_lat k) volume /
        (k : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) * (r k : ℝ) / (k : ℝ) ^ d)) atTop (𝓝 (v₀ / deg)) :=
      (hchi.div hgrow.tendsto_factorial_mul_div_pow hdeg_pos.ne').congr fun _ ↦ rfl
    have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hld0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) *
        ((Real.log (A + 1) + (d : ℝ) * Real.log ((k : ℝ) + 2)) / (k : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_add_mul_log_div (Real.log (A + 1)) (d : ℝ)).const_mul (1 / 2 : ℝ)
    filter_upwards [hgrow.topDeg_nonneg_and_unique.2.2 hdeg_pos, hev_logrk,
      hratio.eventually (lt_mem_nhds (sub_lt_self (v₀ / deg) (mul_pos hd1 (half_pos hε)))),
      hld0.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 1]
      with k hrk hk_log hk_rat hk_ld hk1
    have hr : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))) := by
      rwa [finrank_euclideanSpace_fin]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hrk_pos : (0 : ℝ) < (r k : ℝ) := by exact_mod_cast hrk
    rw [show (((d + 1).factorial : ℝ) * arithEulerChar (Λ_lat k) volume / (k : ℝ) ^ (d + 1)) /
          ((d.factorial : ℝ) * (r k : ℝ) / (k : ℝ) ^ d) =
          ((d + 1 : ℕ) : ℝ) * (arithEulerChar (Λ_lat k) volume / ((k : ℝ) * (r k : ℝ))) by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        field_simp [hfac_d.ne', hk_pos.ne', hrk_pos.ne', (pow_pos hk_pos d).ne'],
      arithEulerChar_def] at hk_rat
    have hcov_div : Real.log (ZLattice.covolume (Λ_lat k) volume) / (r k : ℝ) ≤
        -(v₀ / (((d + 1 : ℕ) : ℝ) * deg) - ε / 2) * (k : ℝ) := by
      have hdiv2 : (v₀ / (((d + 1 : ℕ) : ℝ) * deg) - ε / 2) * ((k : ℝ) * (r k : ℝ)) ≤
          -Real.log (ZLattice.covolume (Λ_lat k) volume) :=
        (le_div_iff₀ (mul_pos hk_pos hrk_pos)).mp (lt_of_mul_lt_mul_left (by
          have : ((d + 1 : ℕ) : ℝ) * (v₀ / (((d + 1 : ℕ) : ℝ) * deg) - ε / 2) =
              v₀ / deg - ((d + 1 : ℕ) : ℝ) * (ε / 2) := by field_simp [hd1.ne', hdeg_pos.ne']
          linarith) hd1.le).le
      rw [div_le_iff₀ hrk_pos]; nlinarith
    have h1 := div_le_div_of_nonneg_right (sum_log_euclideanMinima_le (Λ_lat k)) hrk_pos.le
    rw [add_div, show ((r k : ℝ) / 2 * Real.log (r k : ℝ)) / (r k : ℝ) =
      (1 / 2 : ℝ) * Real.log (r k : ℝ) by field_simp [hrk_pos.ne']] at h1
    have h3 : (1 / 2 : ℝ) * Real.log (r k : ℝ) ≤ (ε / 2) * (k : ℝ) := by
      have := (Real.log_le_log hrk_pos (by linarith)).trans hk_log
      rw [← mul_div_assoc] at hk_ld; have := ((div_lt_iff₀ hk_pos).mp hk_ld).le; linarith
    have havg : (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k)))),
        Real.log (CovectorVolume.euclideanMinima (Λ_lat k) i)) / (r k : ℝ) ≤
        -(v₀ / (((d + 1 : ℕ) : ℝ) * deg) - ε) * (k : ℝ) := by linarith
    have h0_le : Real.log (CovectorVolume.euclideanMinima (Λ_lat k) ⟨0, hr⟩) ≤
        (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k)))),
          Real.log (CovectorVolume.euclideanMinima (Λ_lat k) i)) / (r k : ℝ) := by
      rw [le_div_iff₀ hrk_pos]
      simpa [Finset.sum_const, finrank_euclideanSpace_fin, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ
            (Fin (r k))))) _ ↦
          Real.log_le_log (CovectorVolume.euclideanMinima_pos (Λ_lat k) ⟨0, hr⟩)
            (CovectorVolume.monotone_euclideanMinima (Λ_lat k)
              (show (⟨0, hr⟩ : Fin _) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
    exact ⟨hr, havg, by
      simpa [Real.exp_log (CovectorVolume.euclideanMinima_pos (Λ_lat k) ⟨0, hr⟩)] using
        Real.exp_le_exp.mpr (h0_le.trans havg)⟩
/-- **Unified Euclidean Arithmetic Hilbert–Samuel Rank & Successive-Minima Synthesis** from
`ArakelovHilbertSamuel.HasArithHilbertSamuelAt` and `HasAsymptoticNefSectionGrowth`. -/
theorem arithHilbertSamuel_euclidean_rank_and_successiveMinima
    {P : Type*} [AddCommGroup P] [Module ℝ P] {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ} {L : P} {r : ℕ → ℕ}
    {Λ_lat : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (r k)))}
    [∀ k, DiscreteTopology (Λ_lat k)] [∀ k, IsZLattice ℝ (Λ_lat k)]
    {K_bod : ∀ k, ConvexBody (EuclideanSpace ℝ (Fin (r k)))} {deg ε : ℝ}
    (hHS : HasArithHilbertSamuelAt d B L r Λ_lat K_bod)
    (hgrow : HasAsymptoticNefSectionGrowth d deg r) (hdeg_pos : 0 < deg) (hε : 0 < ε) :
    (∀ᶠ k : ℕ in atTop, Real.log (ZLattice.covolume (Λ_lat k) volume) ≤
      -((B.evalDiag L - ε) / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1)) ∧
    (∀ᶠ k : ℕ in atTop, ∃ hr : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))),
      (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k)))),
          Real.log (CovectorVolume.euclideanMinima (Λ_lat k) i)) / (r k : ℝ) ≤
        -(B.evalDiag L / (((d + 1 : ℕ) : ℝ) * deg) - ε) * (k : ℝ) ∧
      CovectorVolume.euclideanMinima (Λ_lat k) ⟨0, hr⟩ ≤
        Real.exp (-(B.evalDiag L / (((d + 1 : ℕ) : ℝ) * deg) - ε) * (k : ℝ))) ∧
    (∀ᶠ k : ℕ in atTop, ((B.evalDiag L - ε) / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) ≤
      h0Hat (Λ_lat k) (K_bod k)) := by
  have hcm := euclidean_covol_and_firstMin_of_arithChi_lim Λ_lat hgrow hdeg_pos hε
    (hasArithHilbertSamuelAt_iff.mp hHS).2.2.2.2.2
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  refine ⟨hcm.1, hcm.2, ?_⟩
  filter_upwards [(tendsto_h0Hat_eq_evalDiag_of_hasArithHilbertSamuelAt hHS).eventually
    (lt_mem_nhds (sub_lt_self (B.evalDiag L) hε)), eventually_ge_atTop 1] with k hk hk1
  have := ((lt_div_iff₀ (pow_pos (by exact_mod_cast hk1 : (0 : ℝ) < k) (d + 1))).mp hk).le
  rw [div_mul_eq_mul_div, div_le_iff₀ hfac]; linarith
end SuccessiveMinimaUpper
/-! ### Section 4: Concrete Closed `0`-Binder Witnesses and Sharpness Counterexamples -/
section ConcreteWitnessesAndSharpness
private lemma diagLattice_eq_minimaDiagLattice {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    CovectorVolume.diagLattice w hw = CovectorVolume.minimaDiagLattice w := by
  change Submodule.span ℤ _ = Submodule.span ℤ _
  congr 1; congr 1; funext i; rw [CovectorVolume.diagBasis_apply, CovectorVolume.stdBasis_def]; rfl
private lemma diagLattice_discrete_and_isZLattice {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (hD : DiscreteTopology (CovectorVolume.diagLattice w hw)),
      @IsZLattice ℝ _ _ _ _ (CovectorVolume.diagLattice w hw) hD := by
  have hD : DiscreteTopology (CovectorVolume.diagLattice w hw) := by
    change DiscreteTopology (Submodule.span ℤ (Set.range (CovectorVolume.diagBasis w hw)))
    infer_instance
  exact ⟨hD, ⟨ZSpan.span_top (CovectorVolume.diagBasis w hw)⟩⟩
private lemma diagBasis_coord {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i j : Fin n) :
    CovectorVolume.diagBasis w hw i j = if j = i then w i else 0 := by
  by_cases h : j = i
  · subst h; simp [CovectorVolume.diagBasis_apply, CovectorVolume.stdBasis_def,
      EuclideanSpace.basisFun_apply]
  · simp [CovectorVolume.diagBasis_apply, CovectorVolume.stdBasis_def,
      EuclideanSpace.basisFun_apply, h]
private lemma diagLattice_coord_norm_ge {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ CovectorVolume.diagLattice w hw) :
    ∃ a : Fin n → ℤ, (∀ i, x i = (a i : ℝ) * w i) ∧ ∀ i, a i ≠ 0 → w i ≤ ‖x‖ := by
  obtain ⟨a, rfl⟩ :=
    (mem_covectorSpanLattice_iff_exists_int (CovectorVolume.diagBasis w hw) x).mp hx
  have hcoord : ∀ j, (∑ i : Fin n, (a i : ℝ) • CovectorVolume.diagBasis w hw i) j =
      (a j : ℝ) * w j := fun j ↦ by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [diagBasis_coord]
    · intro i _ hij; simp [diagBasis_coord, hij.symm]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  refine ⟨a, hcoord, fun i hi ↦ ?_⟩
  have ha1 : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  calc w i ≤ |(a i : ℝ)| * w i := by nlinarith [hw i]
    _ = ‖(∑ k : Fin n, (a k : ℝ) • CovectorVolume.diagBasis w hw k) i‖ := by
        rw [hcoord i, Real.norm_eq_abs, abs_mul, abs_of_pos (hw i)]
    _ ≤ ‖∑ k : Fin n, (a k : ℝ) • CovectorVolume.diagBasis w hw k‖ := PiLp.norm_apply_le _ i
private lemma euclideanSmallSectionRank_diagLattice_eq_card {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    euclideanSmallSectionRank (CovectorVolume.diagLattice w hw) (euclideanUnitBall n) =
      (Finset.univ.filter fun i : Fin n ↦ w i ≤ 1).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ w i ≤ 1
  have hli : LinearIndependent ℝ (fun i : S ↦ CovectorVolume.diagBasis w hw i.1) :=
    (CovectorVolume.diagBasis w hw).linearIndependent.comp Subtype.val Subtype.val_injective
  have heq : Submodule.span ℝ
      (smallSectionSet (CovectorVolume.diagLattice w hw) (euclideanUnitBall n)) =
      Submodule.span ℝ (Set.range fun i : S ↦ CovectorVolume.diagBasis w hw i.1) := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨hxL, hxB⟩ := mem_smallSectionSet.mp hx
      obtain ⟨a, hcoord, hlb⟩ := diagLattice_coord_norm_ge w hw hxL
      have hx_sum : x = ∑ i : S, (a i.1 : ℝ) • CovectorVolume.diagBasis w hw i.1 := by
        ext j; rw [hcoord j, WithLp.ofLp_sum, Finset.sum_apply]
        by_cases hj : j ∈ S
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp [diagBasis_coord]
          · intro i _ hij
            simp [diagBasis_coord, show j ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · have ha0 : a j = 0 := by
            by_contra hne
            have : 1 < w j := not_le.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            linarith [hlb j hne, mem_euclideanUnitBall.mp hxB]
          rw [ha0, Int.cast_zero, zero_mul, Finset.sum_eq_zero]
          intro i _; simp [diagBasis_coord, show j ≠ i.1 by rintro rfl; exact hj i.2]
      exact hx_sum ▸ Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span (mem_smallSectionSet.mpr ⟨Submodule.subset_span ⟨i.1, rfl⟩, ?_⟩)
      change CovectorVolume.diagBasis w hw i.1 ∈ euclideanUnitBall n
      rw [mem_euclideanUnitBall, CovectorVolume.norm_diagBasis]; exact (Finset.mem_filter.mp i.2).2
  rw [euclideanSmallSectionRank, heq, finrank_span_eq_card hli, Fintype.card_coe]
private lemma fubiniStudyMonomialLattice_eq_diagLattice (k : ℕ) :
    fubiniStudyMonomialLattice k =
      CovectorVolume.diagLattice
        (fun j : Fin (k + 1) ↦ (Real.sqrt (((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ)))⁻¹)
        (fun j ↦ by
          have : (0 : ℝ) < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
          positivity) := by
  rw [fubiniStudyMonomialLattice_def]; change Submodule.span ℤ _ = Submodule.span ℤ _
  congr 1; congr 1; funext j; ext i
  by_cases hij : i = j <;> simp [fubiniStudyBasisMatrix_def, Matrix.col_apply, diagBasis_coord, hij]
/-- **Ground Realization 1 ($\mathbb{P}^1_{\mathbb{Z}}$, Fubini–Study $\mathcal{O}(1)$)**: section
growth, exact ranks, deg-1/deg-2 minima, full small-section rank, and Hilbert–Samuel bounds. -/
theorem p1_fubiniStudy_sectionRank_and_successiveMinima :
    HasAsymptoticNefSectionGrowth 1 1 (AmpleAsymptotics.projectiveSectionRank 1) ∧
    (AmpleAsymptotics.projectiveSectionRank 1 0 = 1 ∧
      AmpleAsymptotics.projectiveSectionRank 1 1 = 2 ∧
      AmpleAsymptotics.projectiveSectionRank 1 2 = 3) ∧
    (∀ i, CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 1) i = (Real.sqrt 2)⁻¹) ∧
    (CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 2) ⟨0, by simp⟩ = (Real.sqrt 6)⁻¹ ∧
      CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 2) ⟨1, by simp⟩ = (Real.sqrt 3)⁻¹ ∧
      CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 2) ⟨2, by simp⟩ =
        (Real.sqrt 3)⁻¹) ∧
    (∀ k : ℕ, euclideanSmallSectionRank (fubiniStudyMonomialLattice k) (euclideanUnitBall (k + 1)) =
      k + 1) ∧
    (∀ᶠ k : ℕ in atTop, Real.log (ZLattice.covolume (fubiniStudyMonomialLattice k) volume) ≤
        -(1 / 5 : ℝ) * (k : ℝ) ^ 2) ∧
    (∀ᶠ k : ℕ in atTop, ∃ hr : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))),
      CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice k) ⟨0, hr⟩ ≤
        Real.exp (-(3 / 20 : ℝ) * (k : ℝ))) ∧
    (∀ᶠ k : ℕ in atTop, (1 / 5 : ℝ) * (k : ℝ) ^ 2 ≤
        h0Hat (fubiniStudyMonomialLattice k) (euclideanUnitBall (k + 1))) := by
  have _ := discreteTopology_fubiniStudyMonomialLattice
  have _ := isZLattice_fubiniStudyMonomialLattice
  have hmin1 : ∀ i, CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 1) i =
      (Real.sqrt 2)⁻¹ := fun i ↦ by
    rw [show fubiniStudyMonomialLattice 1 =
        CovectorVolume.minimaDiagLattice (fun _ : Fin 2 ↦ (Real.sqrt 2)⁻¹) by
      rw [fubiniStudyMonomialLattice_eq_diagLattice, diagLattice_eq_minimaDiagLattice]
      congr 1; ext j; fin_cases j <;> norm_num]
    exact CovectorVolume.euclideanMinima_minimaDiagLattice (fun _ ↦ by positivity) monotone_const i
  have hmin2 :
      CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 2) ⟨0, by simp⟩ = (Real.sqrt 6)⁻¹ ∧
      CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 2) ⟨1, by simp⟩ = (Real.sqrt 3)⁻¹ ∧
      CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 2) ⟨2, by simp⟩ =
        (Real.sqrt 3)⁻¹ := by
    let α : Fin 3 → ℝ := ![(Real.sqrt 6)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]
    let β : Fin 3 → ℝ := ![(Real.sqrt 3)⁻¹, (Real.sqrt 6)⁻¹, (Real.sqrt 3)⁻¹]
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
    have hsw : ∀ j : Fin 3, e (CovectorVolume.minimaDiagVec α j) =
        CovectorVolume.minimaDiagVec β (Equiv.swap (0 : Fin 3) 1 j) := fun j ↦ by
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have hmdv : ∀ (u : Fin 3 → ℝ) (a t : Fin 3), CovectorVolume.minimaDiagVec u a t =
          if t = a then u a else 0 := fun u a t ↦ by
        change (u a • EuclideanSpace.basisFun (Fin 3) ℝ a) t = _
        by_cases h : t = a <;> simp [EuclideanSpace.basisFun_apply, h]
      fin_cases j <;> ext t <;> fin_cases t <;> simp [e, α, β, h2, hmdv]
    have hcomap : ZLattice.comap ℝ (fubiniStudyMonomialLattice 2) e.toLinearEquiv.toLinearMap =
        CovectorVolume.minimaDiagLattice α := by
      have hfs2 : fubiniStudyMonomialLattice 2 = CovectorVolume.minimaDiagLattice β := by
        rw [fubiniStudyMonomialLattice_eq_diagLattice, diagLattice_eq_minimaDiagLattice]
        congr 1; ext j; fin_cases j <;> norm_num [β]
      have hmap : ∀ (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (u v : Fin 3 → ℝ),
          (∀ j, f (CovectorVolume.minimaDiagVec u j) =
            CovectorVolume.minimaDiagVec v (Equiv.swap (0 : Fin 3) 1 j)) →
          (CovectorVolume.minimaDiagLattice u).map (f.restrictScalars ℤ) ≤
            CovectorVolume.minimaDiagLattice v := fun f u v hf ↦ by
        change (Submodule.span ℤ _).map _ ≤ _; rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨Equiv.swap (0 : Fin 3) 1 j, (hf j).symm⟩
      rw [hfs2]; apply le_antisymm <;> intro x hx
      · rw [ZLattice.mem_comap] at hx
        exact hmap e.symm.toLinearEquiv.toLinearMap β α
          (fun j ↦ e.injective (by simp [hsw])) ⟨e x, hx, by simp⟩
      · rw [ZLattice.mem_comap]
        exact hmap e.toLinearEquiv.toLinearMap α β hsw ⟨x, hx, rfl⟩
    have heq : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        CovectorVolume.euclideanMinima (fubiniStudyMonomialLattice 2) i =
          α ⟨i.1, i.2.trans_eq finrank_euclideanSpace_fin⟩ := fun i ↦
      (CovectorVolume.euclideanMinima_comap_linearIsometryEquiv (fubiniStudyMonomialLattice 2) e
        (i := i) (j := i) rfl).symm.trans (by
          rw [hcomap, CovectorVolume.euclideanMinima_minimaDiagLattice
            (fun j ↦ by fin_cases j <;> simp [α]) (fun a b hab ↦ by
              have hsq : (Real.sqrt 6)⁻¹ ≤ (Real.sqrt 3)⁻¹ :=
                inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by norm_num))
              fin_cases a <;> fin_cases b <;>
                first | exact le_rfl | exact hsq | (exfalso; revert hab; decide))])
    exact ⟨by simpa [α] using heq ⟨0, by simp⟩, by simpa [α] using heq ⟨1, by simp⟩,
      by simpa [α] using heq ⟨2, by simp⟩⟩
  have hrank : ∀ k, euclideanSmallSectionRank (fubiniStudyMonomialLattice k)
      (euclideanUnitBall (k + 1)) = k + 1 := fun k ↦ by
    rw [fubiniStudyMonomialLattice_eq_diagLattice, euclideanSmallSectionRank_diagLattice_eq_card,
      Finset.filter_true_of_mem fun j _ ↦ inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have h2 : (1 : ℝ) ≤ (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        nlinarith)), Finset.card_univ, Fintype.card_fin]
  have hHS := arithHilbertSamuel_euclidean_rank_and_successiveMinima
    hasArithHilbertSamuelAt_p1_fubiniStudy
    (show HasAsymptoticNefSectionGrowth 1 1 (fun k ↦ k + 1) by
      convert hasAsymptoticNefSectionGrowth_projectiveSectionRank 1 using 1
      funext k; simp [AmpleAsymptotics.projectiveSectionRank_def])
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10)
  rw [chowArithmeticPairing_fubiniStudyHyperplaneClass_one] at hHS
  exact ⟨hasAsymptoticNefSectionGrowth_projectiveSectionRank 1, ⟨by decide, by decide, by decide⟩,
    hmin1, hmin2, hrank, hHS.1.mono fun _ hk ↦ by norm_num [Nat.factorial] at hk ⊢; exact hk,
    hHS.2.1.mono fun _ ⟨hr, _, h0⟩ ↦ ⟨hr, by norm_num at h0 ⊢; exact h0⟩,
    hHS.2.2.mono fun _ hk ↦ by norm_num [Nat.factorial] at hk ⊢; exact hk⟩
/-- **Ground Realization 2 ($\mathbb{P}^2_{\mathbb{Z}}$, Fubini–Study $\mathcal{O}(1)$)**: section
growth, exact ranks, deg-1 minima, self-intersections `5/4, 17/4`, full rank, and bounds. -/
theorem p2_fubiniStudy_sectionRank_and_successiveMinima :
    HasAsymptoticNefSectionGrowth 2 1 (AmpleAsymptotics.projectiveSectionRank 2) ∧
    (AmpleAsymptotics.projectiveSectionRank 2 0 = 1 ∧
      AmpleAsymptotics.projectiveSectionRank 2 1 = 3 ∧
      AmpleAsymptotics.projectiveSectionRank 2 2 = 6) ∧
    (∀ i, CovectorVolume.euclideanMinima (covectorSpanLattice (bargmannDiagBasis 2 1 0)) i =
      (Real.sqrt 3)⁻¹) ∧
    ((projectiveArakelovPairing 2).selfIntersection (AmpleAsymptotics.fsArithHyperplane 2 0) = 5 / 4
      ∧ (projectiveArakelovPairing 2).selfIntersection (AmpleAsymptotics.fsArithHyperplane 2 1) =
        17 / 4) ∧
    (∀ k : ℕ, euclideanSmallSectionRank (covectorSpanLattice (bargmannDiagBasis 2 k 0))
        (euclideanUnitBall (AmpleAsymptotics.projectiveSectionRank 2 k)) =
      AmpleAsymptotics.projectiveSectionRank 2 k) ∧
    (∀ᶠ k : ℕ in atTop, Real.log (ZLattice.covolume (covectorSpanLattice (bargmannDiagBasis 2 k 0))
      volume) ≤ -(1 / 6 : ℝ) * (k : ℝ) ^ 3) ∧
    (∀ᶠ k : ℕ in atTop, ∃ hr : 0 < Module.finrank ℝ
        (EuclideanSpace ℝ (Fin (AmpleAsymptotics.projectiveSectionRank 2 k))),
      CovectorVolume.euclideanMinima (covectorSpanLattice (bargmannDiagBasis 2 k 0)) ⟨0, hr⟩ ≤
        Real.exp (-(1 / 3 : ℝ) * (k : ℝ))) := by
  let Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (AmpleAsymptotics.projectiveSectionRank 2 k))) :=
    fun k ↦ covectorSpanLattice (bargmannDiagBasis 2 k 0)
  have hDL := fun k ↦ diagLattice_discrete_and_isZLattice _ (twistedFSEuclideanWeights_pos 2 k 0)
  have _ : ∀ k, DiscreteTopology (Λ k) := fun k ↦ (hDL k).1
  have _ : ∀ k, IsZLattice ℝ (Λ k) := fun k ↦ (hDL k).2
  have hmin1 : ∀ i, CovectorVolume.euclideanMinima (Λ 1) i = (Real.sqrt 3)⁻¹ := fun i ↦ by
    rw [show Λ 1 = CovectorVolume.minimaDiagLattice (fun _ ↦ (Real.sqrt 3)⁻¹) by
      change CovectorVolume.diagLattice _ _ = _; rw [diagLattice_eq_minimaDiagLattice]
      congr 1; ext j
      have hsum : ∑ u : Fin 3, ((antidiagEquivFin 2 1).symm j).1 u = 1 :=
        AmpleAsymptotics.multinomialFactorialProd_mem_finsuppAntidiag_iff.mp
          ((antidiagEquivFin 2 1).symm j).2
      rw [Fin.sum_univ_three] at hsum
      have hsing : ∃ t : Fin 3, ((antidiagEquivFin 2 1).symm j).1 = Finsupp.single t 1 := by
        have h012 : ((antidiagEquivFin 2 1).symm j).1 0 = 1 ∨
            ((antidiagEquivFin 2 1).symm j).1 1 = 1 ∨
            ((antidiagEquivFin 2 1).symm j).1 2 = 1 := by omega
        rcases h012 with h | h | h
        · exact ⟨0, by ext u; fin_cases u <;> simp <;> omega⟩
        · exact ⟨1, by ext u; fin_cases u <;> simp <;> omega⟩
        · exact ⟨2, by ext u; fin_cases u <;> simp <;> omega⟩
      obtain ⟨t, ht⟩ := hsing
      change AmpleAsymptotics.twistedFSWeight 2 1 0 ((antidiagEquivFin 2 1).symm j).1 = _
      rw [AmpleAsymptotics.twistedFSWeight_zero_twist, ht,
        AmpleAsymptotics.fubiniStudyWeight_single]; norm_num [Nat.choose]]
    exact CovectorVolume.euclideanMinima_minimaDiagLattice (fun _ ↦ by positivity) monotone_const i
  have hrank : ∀ k, euclideanSmallSectionRank (Λ k)
      (euclideanUnitBall (AmpleAsymptotics.projectiveSectionRank 2 k)) =
      AmpleAsymptotics.projectiveSectionRank 2 k := fun k ↦ by
    change euclideanSmallSectionRank (CovectorVolume.diagLattice _ _) _ = _
    rw [euclideanSmallSectionRank_diagLattice_eq_card, Finset.filter_true_of_mem fun j _ ↦ by
        change AmpleAsymptotics.twistedFSWeight 2 k 0 ((antidiagEquivFin 2 k).symm j).1 ≤ 1
        rw [AmpleAsymptotics.twistedFSWeight_zero_twist]
        exact AmpleAsymptotics.fubiniStudyWeight_le_one_of_mem_finsuppAntidiag
          ((antidiagEquivFin 2 k).symm j).2, Finset.card_univ, Fintype.card_fin]
  have hchi_lim : Tendsto (fun k : ℕ ↦ ((2 + 1).factorial : ℝ) * arithEulerChar (Λ k) volume /
      (k : ℝ) ^ (2 + 1)) atTop (𝓝 (5 / 4 : ℝ)) := by
    have hlim := tendsto_fubiniStudyArithChi_arithVol 2 0
    rw [AmpleAsymptotics.arithVol_fsArithHyperplane_dimTwo] at hlim
    refine (by simpa using hlim : Tendsto (AmpleAsymptotics.hilbertSamuelRatio 2
      (fun k ↦ AmpleAsymptotics.fubiniStudyArithChi 2 k 0)) atTop (𝓝 (5 / 4))).congr fun k ↦ ?_
    rw [AmpleAsymptotics.hilbertSamuelRatio_def, arithEulerChar_def,
      show ZLattice.covolume (Λ k) volume = ∏ j, twistedFSEuclideanWeights 2 k 0 j from
        CovectorVolume.covolume_diagLattice _ (twistedFSEuclideanWeights_pos 2 k 0),
      ← Real.log_inv, ← CovectorVolume.covectorNormProd_diagBasis _
        (twistedFSEuclideanWeights_pos 2 k 0),
      show CovectorVolume.diagBasis _ (twistedFSEuclideanWeights_pos 2 k 0) =
          bargmannDiagBasis 2 k 0 from rfl, log_covectorNormProd_bargmannDiagBasis]
  have hcm := euclidean_covol_and_firstMin_of_arithChi_lim Λ (ε := 1 / 12)
    (hasAsymptoticNefSectionGrowth_projectiveSectionRank 2) zero_lt_one (by norm_num) hchi_lim
  exact ⟨hasAsymptoticNefSectionGrowth_projectiveSectionRank 2, ⟨by decide, by decide, by decide⟩,
    hmin1, ⟨by rw [projectiveArakelovPairing_selfIntersection_fsArithHyperplane,
        AmpleAsymptotics.bgsSelfIntersection_two]; norm_num,
      by rw [projectiveArakelovPairing_selfIntersection_fsArithHyperplane,
        AmpleAsymptotics.bgsSelfIntersection_two]; norm_num⟩, hrank,
    hcm.1.mono fun _ hk ↦ hk.trans (mul_le_mul_of_nonneg_right (by norm_num [Nat.factorial])
      (by positivity)), hcm.2.mono fun _ ⟨hr, _, h0⟩ ↦ ⟨hr, by norm_num at h0 ⊢; exact h0⟩⟩
/-- **Ground Realization 3 ($\mathrm{Spec}\,\mathbb{Z}$ Adelic Section Ring)**: exercises both
adelic master theorems on `specZGradedSectionRing 1`. -/
theorem specZ_adelicSectionRing_hilbertSamuel_bounds :
    (∀ᶠ k : ℕ in atTop, (3 / 4 : ℝ) * (k : ℝ) ≤
      Real.log ((specZGradedSectionRing 1).supSmallSectionCount k 2 : ℝ)) ∧
    (∀ᶠ k : ℕ in atTop, supSmallSectionRank (specZGradedSectionRing 1) k 2 = 1) ∧
    (∀ᶠ k : ℕ in atTop, (3 / 4 + Real.log 2) * (k : ℝ) ≤
      Real.log ((specZGradedSectionRing 1).supSmallSectionCount k (2 ^ k) : ℝ)) ∧
    (∀ᶠ k : ℕ in atTop,
      Real.log ((specZGradedSectionRing 1).H0 k).covolume ≤ -(3 / 4 : ℝ) * (k : ℝ)) ∧
    (∀ᶠ k : ℕ in atTop, ∃ hD : 0 < Module.finrank ℚ ℚ * ((specZGradedSectionRing 1).H0 k).rank,
      polydiscSuccessiveMin ((specZGradedSectionRing 1).H0 k) ⟨0, hD⟩ ≤
        Real.exp (-(3 / 4 : ℝ) * (k : ℝ))) := by
  let S := projectiveArakelovPairing 0; let G := specZGradedSectionRing 1
  let L := AmpleAsymptotics.fsArithHyperplane 0 1
  have hsi : S.selfIntersection L = 1 := by
    rw [projectiveArakelovPairing_selfIntersection_fsArithHyperplane,
      AmpleAsymptotics.bgsSelfIntersection_zero]; norm_num
  have hgd : S.genericDeg L = 1 := by
    change (chowGenericPairing 0 (truncatedComplexInt 1)).evalDiag _ = 1
    simpa [chowGenericPairing_apply] using truncatedComplexInt_hyperplane_pow (le_refl 1)
  have hrk : ∀ k, (G.H0 k).rank = 1 := fun _ ↦ by
    rw [HermitianLattice.rank_def, Module.finrank_self]
  have hdeg : ∀ k, (G.H0 k).arakelovDeg = (k : ℝ) := fun k ↦ by
    change ((HermitianLattice.trivial ℚ).scaleMetric _ _).arakelovDeg = _
    rw [HermitianLattice.arakelovDeg_scaleMetric, HermitianLattice.arakelovDeg_trivial,
      show (HermitianLattice.trivial ℚ).rank = 1 by
        rw [HermitianLattice.rank_def, Module.finrank_self]]
    simp only [Nat.cast_one, one_mul, zero_sub, Real.log_exp, mul_one, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Module.finrank_self, neg_neg]
  have hgrow : HasAsymptoticNefSectionGrowth 0 (S.genericDeg L) (fun k ↦ (G.H0 k).rank) :=
    (hasAsymptoticNefSectionGrowth_zero_iff _ _).mpr
      (Eventually.of_forall fun k ↦ by rw [hrk, hgd]; simp)
  have hdeg_ev : ∀ᶠ k : ℕ in atTop, (S.selfIntersection L / ((0 + 1).factorial : ℝ)) *
      (k : ℝ) ^ (0 + 1) - 0 * (k : ℝ) ^ 0 * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg :=
    Eventually.of_forall fun k ↦ by rw [hsi, hdeg k]; simp
  have hdist : Tendsto (fun k : ℕ ↦ Real.log (G.distort k) / (k : ℝ)) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ ↦ Real.log 1 / (k : ℝ)) atTop (𝓝 0); simp
  have h1 := arithHilbertSamuel_smallSection_rank_lower S G L hgrow hdist hdeg_ev (by linarith)
    (Eventually.of_forall fun k ↦ by rw [(G.H0 k).muMax_of_rank_one (hrk k), hdeg k]; linarith)
    zero_lt_one two_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 := smallSection_successiveMinima_upper_of_topArithDeg S G L hgrow (by linarith) hdeg_ev
    (by norm_num : (0 : ℝ) < 1 / 4)
  rw [hsi, hgd] at h1 h2
  refine ⟨h1.1.mono fun _ hk ↦ by norm_num [Nat.factorial] at hk ⊢; exact hk,
    h1.2.1.mono fun k hk ↦ le_antisymm ((supSmallSectionRank_basic G k).1 2 |>.trans_eq (hrk k))
      (by norm_num [Nat.factorial] at hk
          by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, Nat.cast_zero] at hk; linarith),
    h1.2.2.1.mono fun _ hk ↦ by
      simp only [Nat.cast_one, Module.finrank_self, mul_one, one_mul] at hk; linarith,
    h2.1.mono fun _ hk ↦ by norm_num [Nat.factorial] at hk ⊢; exact hk,
    h2.2.2.1.mono fun _ ⟨hD, _, h0⟩ ↦ ⟨hD, by
      simp only [Module.finrank_self, Nat.cast_one, mul_one, one_mul] at h0
      norm_num at h0 ⊢; exact h0⟩⟩
/-- **Sharpness Counterexample 1 (Necessity of `muMax` / Shortest-Vector Bound)**: an anisotropic
diagonal family with `HasAsymptoticNefSectionGrowth 1 1` and top arithmetic degree `2`, yet
`euclideanSmallSectionRank = 1` and `euclideanMinima i = 2` for every `k ≥ 1` and `i ≥ 1`. -/
theorem skewDiagonal_highArithDeg_rankOne_counterexample :
    ∃ (Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (k + 1)))),
      (∀ k, ∃ (hD : DiscreteTopology (Λ k)), @IsZLattice ℝ _ _ _ _ (Λ k) hD) ∧
      HasAsymptoticNefSectionGrowth 1 1 (fun k ↦ k + 1) ∧
      Tendsto (fun k : ℕ ↦ ((1 + 1).factorial : ℝ) * arithEulerChar (Λ k) volume / (k : ℝ) ^ 2)
        atTop (𝓝 2) ∧
      (∀ k : ℕ, 1 ≤ k → euclideanSmallSectionRank (Λ k) (euclideanUnitBall (k + 1)) = 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1)))),
        1 ≤ i.1 → CovectorVolume.euclideanMinima (Λ k) i = 2) := by
  let w : ∀ k, Fin (k + 1) → ℝ := fun k j ↦ if j.1 = 0 then Real.exp (-((k : ℝ) ^ 2)) else 2
  have hw : ∀ k j, 0 < w k j := fun k j ↦ by dsimp only [w]; split_ifs <;> positivity
  let Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (k + 1))) :=
    fun k ↦ CovectorVolume.diagLattice (w k) (hw k)
  have hchi : ∀ k, arithEulerChar (Λ k) volume = (k : ℝ) ^ 2 - (k : ℝ) * Real.log 2 := fun k ↦ by
    rw [arithEulerChar_def, CovectorVolume.covolume_diagLattice,
      Real.log_prod fun j _ ↦ (hw k j).ne', Fin.sum_univ_succ]; simp [w, Real.log_exp]; ring
  have hrk1 : AmpleAsymptotics.projectiveSectionRank 1 = fun k ↦ k + 1 :=
    funext fun k ↦ by simp [AmpleAsymptotics.projectiveSectionRank_def]
  refine ⟨Λ, fun k ↦ diagLattice_discrete_and_isZLattice (w k) (hw k),
    hrk1 ▸ hasAsymptoticNefSectionGrowth_projectiveSectionRank 1, ?_, fun k _ ↦ ?_,
    fun k _ i hi ↦ ?_⟩
  · exact (show Tendsto (fun k : ℕ ↦ 2 - (2 * Real.log 2) / (k : ℝ)) atTop (𝓝 2) by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log 2))).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        dsimp only; rw [hchi k]; norm_num [Nat.factorial]; field_simp [hk_pos.ne'])
  · rw [euclideanSmallSectionRank_diagLattice_eq_card]
    have heq : (Finset.univ.filter fun j : Fin (k + 1) ↦ w k j ≤ 1) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w]
      by_cases hj : j.1 = 0
      · have h0 : j = 0 := Fin.ext hj; simp [h0, Real.exp_le_one_iff]
      · simp [hj, show j ≠ 0 from fun h ↦ hj (congrArg Fin.val h)]
    rw [heq, Finset.card_singleton]
  · dsimp only [Λ]; rw [diagLattice_eq_minimaDiagLattice,
      CovectorVolume.euclideanMinima_minimaDiagLattice (hw k) (fun a b hab ↦ by
        dsimp only [w]; split_ifs <;> first | exact le_rfl | omega |
          exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (by norm_num))]
    simp [w, (show i.1 ≠ 0 by omega)]
/-- **Sharpness Counterexample 2**: negative-bigness collapse, non-nef growth, tight rank rate. -/
theorem negTwist_collapse_and_nonNef_growth_counterexample :
    ((∀ k : ℕ, 1 ≤ k → ampleSupSmallSections 1 k (-2) = {0} ∧
        ampleSupSmallSections 2 k (-2) = {0}) ∧
      Tendsto (AmpleAsymptotics.hilbertSamuelRatio 1
          (fun k ↦ AmpleAsymptotics.fubiniStudyArithChi 1 k (-2))) atTop (𝓝 (-7 / 2 : ℝ)) ∧
      Tendsto (AmpleAsymptotics.hilbertSamuelRatio 2
          (fun k ↦ AmpleAsymptotics.fubiniStudyArithChi 2 k (-2))) atTop (𝓝 (-19 / 4 : ℝ))) ∧
    (¬ ∃ topDeg : ℝ, HasAsymptoticNefSectionGrowth 1 topDeg (fun k ↦ k ^ 2 + 1)) ∧
    (∃ (Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (2 * k)))),
      (∀ k, ∃ (hD : DiscreteTopology (Λ k)), @IsZLattice ℝ _ _ _ _ (Λ k) hD) ∧
      HasAsymptoticNefSectionGrowth 1 2 (fun k ↦ 2 * k) ∧
      Tendsto (fun k : ℕ ↦ ((1 + 1).factorial : ℝ) * arithEulerChar (Λ k) volume / (k : ℝ) ^ 2)
        atTop (𝓝 4) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x ∈ Λ k, x ≠ 0 → Real.exp (-(2 * (k : ℝ))) ≤ ‖x‖) ∧
      (∀ k : ℕ, 1 ≤ k → euclideanSmallSectionRank (Λ k) (euclideanUnitBall (2 * k)) = k)) := by
  have hcol := ampleSupSmallSections_neg_two_separation_lowDim
  have hnonNef : ¬ ∃ topDeg : ℝ, HasAsymptoticNefSectionGrowth 1 topDeg (fun k ↦ k ^ 2 + 1) := by
    rintro ⟨topDeg, hgrow⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hgrow.tendsto_factorial_mul_div_pow.eventually
      (gt_mem_nhds (lt_add_one topDeg)))
    let m : ℕ := max (max N 1) (Nat.ceil (max topDeg 0) + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast le_trans (le_max_right N 1) (le_max_left _ _)
    have hlt := hN m (le_trans (le_max_left N 1) (le_max_left _ _))
    have : (Nat.ceil (max topDeg 0) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
    have : (m : ℝ) ≤ ((1 : ℕ).factorial : ℝ) * ((m ^ 2 + 1 : ℕ) : ℝ) / (m : ℝ) ^ 1 := by
      rw [le_div_iff₀ (by positivity)]; push_cast; norm_num [Nat.factorial]; nlinarith
    linarith [(le_max_left topDeg 0).trans (Nat.le_ceil _)]
  let w : ∀ k, Fin (2 * k) → ℝ := fun k j ↦ if j.1 < k then Real.exp (-(2 * (k : ℝ))) else 2
  have hw : ∀ k j, 0 < w k j := fun k j ↦ by dsimp only [w]; split_ifs <;> positivity
  let Λ : ∀ k, Submodule ℤ (EuclideanSpace ℝ (Fin (2 * k))) :=
    fun k ↦ CovectorVolume.diagLattice (w k) (hw k)
  have hchi : ∀ k, arithEulerChar (Λ k) volume = 2 * (k : ℝ) ^ 2 - (k : ℝ) * Real.log 2 := by
    classical intro k
    rw [arithEulerChar_def, CovectorVolume.covolume_diagLattice,
      Real.log_prod fun j _ ↦ (hw k j).ne']
    let S := Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k
    let T := Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k
    have hd : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hu : S ∪ T = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hS : S.card = k := card_filter_lt_eq (by omega)
    have hT : T.card = k := by
      have := Finset.card_union_of_disjoint hd; rw [hu, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [← hu, Finset.sum_union hd,
      Finset.sum_congr rfl fun j hj ↦ (by
        simp [w, (Finset.mem_filter.mp hj).2, Real.log_exp] : Real.log (w k j) = -(2 * (k : ℝ))),
      Finset.sum_congr rfl fun j hj ↦ (by
        simp [w, (Finset.mem_filter.mp hj).2] : Real.log (w k j) = Real.log 2)]
    simp only [Finset.sum_const, nsmul_eq_mul, hS, hT]; ring
  refine ⟨⟨fun k hk ↦ ⟨(hcol.1 k hk).1, (hcol.1 k hk).2.1⟩, hcol.2.2.1, hcol.2.2.2.2.1⟩,
    hnonNef, Λ, fun k ↦ diagLattice_discrete_and_isZLattice (w k) (hw k),
    ⟨0, le_rfl, Eventually.of_forall fun k ↦ by simp [Nat.factorial]⟩, ?_, fun k _ x hx hx0 ↦ ?_,
    fun k _ ↦ ?_⟩
  · exact (show Tendsto (fun k : ℕ ↦ 4 - (2 * Real.log 2) / (k : ℝ)) atTop (𝓝 4) by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log 2))).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        dsimp only; rw [hchi k]; norm_num [Nat.factorial]; field_simp [hk_pos.ne']; ring)
  · obtain ⟨a, hcoord, hlb⟩ := diagLattice_coord_norm_ge (w k) (hw k) hx
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hall; push Not at hall; apply hx0; ext i; simp [hcoord i, hall i]
    refine (?_ : Real.exp (-(2 * (k : ℝ))) ≤ w k j).trans (hlb j hj)
    dsimp only [w]; split_ifs <;> first | exact le_rfl |
      exact (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (by norm_num)
  · rw [euclideanSmallSectionRank_diagLattice_eq_card]
    convert card_filter_lt_eq (D := 2 * k) (m := k) (by omega) using 2; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    by_cases hj : j.1 < k <;> simp [hj, Real.exp_le_one_iff]
end ConcreteWitnessesAndSharpness

end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
