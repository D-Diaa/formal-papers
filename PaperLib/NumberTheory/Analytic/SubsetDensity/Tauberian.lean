module

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecificLimits.CesaroTauberian
import PaperLib.NumberTheory.Analytic.SubsetDensity.KaramataLaplace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Analytic (Dirichlet) and Abel Subset Densities and Tauberian Equivalences

This module develops the theory of analytic (Dirichlet) density and Abel density of subsets of
`ℕ`, establishes their lower/upper Abelian comparison chains against logarithmic and natural
asymptotic densities, and proves Tenenbaum's analytic–logarithmic density equivalence and
Sonnenschein's Abel–asymptotic density equivalence via Karamata's Laplace–Stieltjes Tauberian
theorem (`PaperLib.NumberTheory.Analytic.SubsetDensity.KaramataLaplace`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.dirichletSubsetSeries`, `PaperLib.NumberTheory.lowerAnalyticDensity`,
  `PaperLib.NumberTheory.upperAnalyticDensity`, `PaperLib.NumberTheory.HasAnalyticDensity`,
  `PaperLib.NumberTheory.analyticDensity`.
* `PaperLib.NumberTheory.abelSubsetSeries`, `PaperLib.NumberTheory.lowerAbelDensity`,
  `PaperLib.NumberTheory.upperAbelDensity`, `PaperLib.NumberTheory.HasAbelDensity`,
  `PaperLib.NumberTheory.abelDensity`.

## Main results

* `PaperLib.NumberTheory.summable_dirichletSubsetSeries`,
  `PaperLib.NumberTheory.dirichletSubsetSeries_univ_eq_tsum`,
  `PaperLib.NumberTheory.dirichletSubsetSeries_nonneg`,
  `PaperLib.NumberTheory.dirichletSubsetSeries_le_zeta`,
  `PaperLib.NumberTheory.mul_dirichletSubsetSeries_bounds`,
  `PaperLib.NumberTheory.hasAnalyticDensity_iff_tendsto_div_zeta`,
  `PaperLib.NumberTheory.hasAnalyticDensity_iff_lower_eq_upper`,
  `PaperLib.NumberTheory.analytic_harmonic_log_bounds`,
  `PaperLib.NumberTheory.hasAnalyticDensity_iff_tendsto_harmonic_div_log`.
* `PaperLib.NumberTheory.summable_abelSubsetSeries`,
  `PaperLib.NumberTheory.mul_abelSubsetSeries_bounds`,
  `PaperLib.NumberTheory.hasAbelDensity_iff_lower_eq_upper`,
  `PaperLib.NumberTheory.asymptotic_abel_density_bounds`,
  `PaperLib.NumberTheory.hasAsymptoticDensity_of_hasAbelDensity_via_karamata`,
  `PaperLib.NumberTheory.hasAbelDensity_iff_hasAsymptoticDensity`.

## References

* J. Karamata, *Neuer Beweis und Verallgemeinerung der Tauberschen Sätze, welche die
  Laplacesche und Stieltjessche Transformation betreffen*, J. Reine Angew. Math. **164** (1931),
  27–39, doi:10.1515/crll.1931.164.27.
* R. Creighton Buck, *Generalized Asymptotic Density*, Amer. J. Math. **75** (1953), no. 2,
  335–346, doi:10.2307/2372456.
* Martin Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. **58**
  (1953), no. 1, 459–484, doi:10.1007/bf01174162.
* Heini Halberstam and Klaus F. Roth, *Sequences*, Springer, 1983, ISBN 978-0-387-90801-4,
  doi:10.1007/978-1-4613-8227-0.
* J. Korevaar, *Tauberian Theory*, Springer, 2004, doi:10.1007/978-3-662-10225-1.
* Gérald Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, AMS, GSM 163,
  2015, doi:10.1090/gsm/163.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.NumberTheory

/-! ### Part 1: Analytic (Dirichlet) Density and Tenenbaum's Tauberian Theorem -/

/-- Dirichlet subset series `D_A(p) = ∑'_{n ≥ 1, n ∈ A} 1 / n ^ p` for `A : Set ℕ` and `p : ℝ`. -/
noncomputable def dirichletSubsetSeries (A : Set ℕ) (p : ℝ) : ℝ :=
  ∑' n : ℕ, ({k : ℕ | 1 ≤ k ∧ k ∈ A}).indicator (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) n

lemma dirichletSubsetSeries_def (A : Set ℕ) (p : ℝ) :
    dirichletSubsetSeries A p =
      ∑' n : ℕ, ({k : ℕ | 1 ≤ k ∧ k ∈ A}).indicator (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) n := by
  rfl

/-- For `p > 1`, the Dirichlet subset series term is summable over `ℕ`. -/
theorem summable_dirichletSubsetSeries (A : Set ℕ) {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦
      ({k : ℕ | 1 ≤ k ∧ k ∈ A}).indicator (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) n) := by
  classical
  refine Summable.of_nonneg_of_le (fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ by positivity)
    (fun n ↦ ?_) (Real.summable_one_div_nat_rpow.mpr hp)
  rw [Set.indicator_apply]; split_ifs <;> [exact le_rfl; positivity]

/-- For `p > 1`, `dirichletSubsetSeries Set.univ p = ∑' n : ℕ, 1 / (n : ℝ) ^ p`. -/
theorem dirichletSubsetSeries_univ_eq_tsum {p : ℝ} (hp : 1 < p) :
    dirichletSubsetSeries Set.univ p = ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  rw [dirichletSubsetSeries_def]; refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · exact Set.indicator_of_mem (s := {k : ℕ | 1 ≤ k ∧ k ∈ Set.univ})
      ⟨Nat.pos_of_ne_zero hn, Set.mem_univ _⟩ _

/-- Nonnegativity of `dirichletSubsetSeries A p`. -/
theorem dirichletSubsetSeries_nonneg (A : Set ℕ) (p : ℝ) : 0 ≤ dirichletSubsetSeries A p :=
  tsum_nonneg fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ by positivity

/-- For `p > 1`, `dirichletSubsetSeries A p ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ p`. -/
theorem dirichletSubsetSeries_le_zeta (A : Set ℕ) {p : ℝ} (hp : 1 < p) :
    dirichletSubsetSeries A p ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  classical
  exact (summable_dirichletSubsetSeries A hp).tsum_le_tsum (fun n ↦ by
    rw [Set.indicator_apply]; split_ifs <;> [exact le_rfl; positivity])
    (Real.summable_one_div_nat_rpow.mpr hp)

/-- For `p > 1`, `0 ≤ (p - 1) * dirichletSubsetSeries A p` and
`(p - 1) * dirichletSubsetSeries A p ≤ p`. -/
theorem mul_dirichletSubsetSeries_bounds (A : Set ℕ) {p : ℝ} (hp : 1 < p) :
    0 ≤ (p - 1) * dirichletSubsetSeries A p ∧ (p - 1) * dirichletSubsetSeries A p ≤ p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hzeta_le : ∑' n : ℕ, 1 / (n : ℝ) ^ p ≤ p / (p - 1) := by
    have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ p) := Real.summable_one_div_nat_rpow.mpr hp
    have hsplit : ∑' n : ℕ, 1 / (n : ℝ) ^ p = 1 + ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ p := by
      rw [← hsum.sum_add_tsum_nat_add 2]; simp [Finset.sum_range_succ, Real.zero_rpow (by linarith)]
    have h_int : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hdom : ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ p ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-p) := by
      refine Summable.tsum_le_of_sum_range_le ((summable_nat_add_iff 2).mpr hsum) fun M ↦ ?_
      have h_adj : ∑ k ∈ Finset.range M,
          ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 1 + 1), t ^ (-p) =
          ∫ t in (1 : ℝ)..((M : ℝ) + 1), t ^ (-p) := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals
          (a := fun k : ℕ ↦ (k : ℝ) + 1) (n := M) fun k _ ↦ by
            have hle : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
            exact intervalIntegrable_iff_integrableOn_Ioc_of_le hle |>.mpr
              (h_int.mono_set fun t ht ↦ lt_of_le_of_lt
                (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]) ht.1)
      calc ∑ k ∈ Finset.range M, 1 / ((k + 2 : ℕ) : ℝ) ^ p
          ≤ ∑ k ∈ Finset.range M, ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 1 + 1), t ^ (-p) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hle : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + 1 := by linarith
            have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
            rw [intervalIntegral.integral_of_le hle]
            have hc : ∫ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 1 + 1),
                (1 / ((k + 2 : ℕ) : ℝ) ^ p) ≤
                ∫ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 1 + 1), t ^ (-p) :=
              setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioc]))
                (h_int.mono_set fun t ht ↦ lt_of_le_of_lt hk1 ht.1) measurableSet_Ioc
                fun t ht ↦ by
                  rw [one_div, ← Real.rpow_neg (by positivity)]
                  have hk2 : t ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith [ht.2]
                  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (hk1.trans ht.1.le))
                    hk2 (by linarith)
            rwa [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              show (k : ℝ) + 1 + 1 - ((k : ℝ) + 1) = 1 by ring, ENNReal.ofReal_one,
              ENNReal.toReal_one, one_mul] at hc
        _ = ∫ t in Set.Ioc (1 : ℝ) ((M : ℝ) + 1), t ^ (-p) := by
            rw [h_adj,
              intervalIntegral.integral_of_le (by linarith [show (0 : ℝ) ≤ M from M.cast_nonneg])]
        _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-p) :=
            setIntegral_mono_set h_int
              ((ae_restrict_iff' measurableSet_Ioi).mpr <|
                Eventually.of_forall fun t (ht : 1 < t) ↦
                  Real.rpow_nonneg (zero_lt_one.trans ht).le _)
              (Eventually.of_forall fun _ ht ↦ ht.1)
    have hval : ∫ t in Set.Ioi (1 : ℝ), t ^ (-p) = (p - 1)⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
        show -p + 1 = -(p - 1) by ring, neg_div_neg_eq, one_div]
    have h1 : 1 + (p - 1)⁻¹ = p / (p - 1) := by field_simp [hp1.ne']; ring
    linarith
  refine ⟨mul_nonneg hp1.le (dirichletSubsetSeries_nonneg A p), ?_⟩
  calc (p - 1) * dirichletSubsetSeries A p
      ≤ (p - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left (dirichletSubsetSeries_le_zeta A hp) hp1.le
    _ ≤ (p - 1) * (p / (p - 1)) := mul_le_mul_of_nonneg_left hzeta_le hp1.le
    _ = p := mul_div_cancel₀ _ hp1.ne'

/-- Lower analytic density of `A : Set ℕ`:
`liminf_{p → 1⁺} (p - 1) * dirichletSubsetSeries A p`. -/
noncomputable def lowerAnalyticDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun p : ℝ ↦ (p - 1) * dirichletSubsetSeries A p) (𝓝[>] 1)

@[grind =]
lemma lowerAnalyticDensity_def (A : Set ℕ) :
    lowerAnalyticDensity A =
      Filter.liminf (fun p : ℝ ↦ (p - 1) * dirichletSubsetSeries A p) (𝓝[>] 1) := by rfl

/-- Upper analytic density of `A : Set ℕ`:
`limsup_{p → 1⁺} (p - 1) * dirichletSubsetSeries A p`. -/
noncomputable def upperAnalyticDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun p : ℝ ↦ (p - 1) * dirichletSubsetSeries A p) (𝓝[>] 1)

@[grind =]
lemma upperAnalyticDensity_def (A : Set ℕ) :
    upperAnalyticDensity A =
      Filter.limsup (fun p : ℝ ↦ (p - 1) * dirichletSubsetSeries A p) (𝓝[>] 1) := by rfl

/-- `A : Set ℕ` has analytic density `d` if `(p - 1) * dirichletSubsetSeries A p → d` as
`p → 1⁺`. -/
def HasAnalyticDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun p : ℝ ↦ (p - 1) * dirichletSubsetSeries A p) (𝓝[>] 1) (𝓝 d)

@[grind =]
lemma hasAnalyticDensity_def (A : Set ℕ) (d : ℝ) :
    HasAnalyticDensity A d ↔
      Tendsto (fun p : ℝ ↦ (p - 1) * dirichletSubsetSeries A p) (𝓝[>] 1) (𝓝 d) := Iff.rfl

/-- Totalized analytic density of `A : Set ℕ`: equals `lowerAnalyticDensity A` when
`lowerAnalyticDensity A = upperAnalyticDensity A`, and `0` otherwise. -/
noncomputable def analyticDensity (A : Set ℕ) : ℝ :=
  if lowerAnalyticDensity A = upperAnalyticDensity A then lowerAnalyticDensity A else 0

@[grind =]
lemma analyticDensity_def (A : Set ℕ) :
    analyticDensity A =
      if lowerAnalyticDensity A = upperAnalyticDensity A then lowerAnalyticDensity A else 0 := by
  rfl

private lemma analyticRatio_bounds_ev (A : Set ℕ) :
    (∀ᶠ p : ℝ in 𝓝[>] 1, (p - 1) * dirichletSubsetSeries A p ≤ 2) ∧
    (∀ᶠ p : ℝ in 𝓝[>] 1, 0 ≤ (p - 1) * dirichletSubsetSeries A p) :=
  ⟨Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)) fun _ hp ↦
      (mul_dirichletSubsetSeries_bounds A hp.1).2.trans hp.2.le,
    eventually_mem_nhdsWithin.mono fun _ (hp : 1 < _) ↦ (mul_dirichletSubsetSeries_bounds A hp).1⟩

/-- `A` has analytic density `d` iff `dirichletSubsetSeries A p / ∑' n, 1 / n ^ p → d` as
`p → 1⁺`. -/
theorem hasAnalyticDensity_iff_tendsto_div_zeta (A : Set ℕ) (d : ℝ) :
    HasAnalyticDensity A d ↔
      Tendsto (fun p : ℝ ↦ dirichletSubsetSeries A p / ∑' n : ℕ, 1 / (n : ℝ) ^ p)
        (𝓝[>] 1) (𝓝 d) := by
  have hzeta : Tendsto (fun p : ℝ ↦ (p - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ p) (𝓝[>] 1) (𝓝 1) :=
    tendsto_sub_mul_tsum_nat_rpow
  constructor
  · intro hA
    have hdiv := hA.div hzeta one_ne_zero; rw [div_one] at hdiv; refine hdiv.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with p (hp : 1 < p)
    dsimp only [Pi.div_apply]; rw [mul_div_mul_left _ _ (sub_pos.mpr hp).ne']
  · intro hdiv
    have hmul := hdiv.mul hzeta; rw [mul_one] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin,
      hzeta.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with p _ hzp
    have hzs : ∑' n : ℕ, 1 / (n : ℝ) ^ p ≠ 0 := fun h ↦ by rw [h, mul_zero] at hzp; linarith
    field_simp [hzs]

/-- `HasAnalyticDensity A d` holds iff both `lowerAnalyticDensity A = d` and
`upperAnalyticDensity A = d`. -/
theorem hasAnalyticDensity_iff_lower_eq_upper {A : Set ℕ} {d : ℝ} :
    HasAnalyticDensity A d ↔ lowerAnalyticDensity A = d ∧ upperAnalyticDensity A = d := by
  constructor
  · intro h; rw [hasAnalyticDensity_def] at h; exact ⟨h.liminf_eq, h.limsup_eq⟩
  · rintro ⟨hl, hu⟩
    rw [hasAnalyticDensity_def]; rw [lowerAnalyticDensity_def] at hl
    rw [upperAnalyticDensity_def] at hu
    exact tendsto_of_le_liminf_of_limsup_le hl.symm.le hu.le
      (Filter.isBoundedUnder_of_eventually_le (analyticRatio_bounds_ev A).1)
      (Filter.isBoundedUnder_of_eventually_ge (analyticRatio_bounds_ev A).2)

private noncomputable def logPrefixSum (A : Set ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k

private lemma logPrefixSum_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ logPrefixSum A n :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ by positivity

private lemma logPrefixSum_mono (A : Set ℕ) : Monotone (logPrefixSum A) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    fun _ _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ by positivity

private lemma logPrefixSum_le_harmonic (A : Set ℕ) (n : ℕ) :
    logPrefixSum A n ≤ (harmonic n : ℝ) := by
  classical
  dsimp only [logPrefixSum]; rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Set.indicator_apply, Rat.cast_inv, Rat.cast_natCast, one_div]
  split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr k.cast_nonneg]

private lemma logRatio_bounds (A : Set ℕ) :
    (∀ n : ℕ, 0 ≤ logPrefixSum A n / Real.log n) ∧
    (∀ᶠ n : ℕ in atTop, logPrefixSum A n / Real.log n ≤ 2) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact div_nonneg (logPrefixSum_nonneg A n)
        (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn))
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 ≤ Real.log n := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    rw [div_le_iff₀ (by linarith)]
    linarith [(logPrefixSum_le_harmonic A n).trans (by simpa using harmonic_le_one_add_log n)]

private lemma integral_Ioi_log_mul_rpow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-p)) (Set.Ioi 1) volume ∧
    ∫ t in Set.Ioi (1 : ℝ), Real.log t * t ^ (-p) = (p - 1) ^ (-2 : ℝ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let G : ℝ → ℝ := fun t ↦ -(1 + (p - 1) * Real.log t) * t ^ (1 - p) / (p - 1) ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt G (Real.log t * t ^ (-p)) t := by
    intro t (ht : 1 < t); have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog : HasDerivAt (fun s : ℝ ↦ -(1 + (p - 1) * Real.log s)) (-(p - 1) * t⁻¹) t :=
      (((Real.hasDerivAt_log ht0.ne').const_mul (p - 1)).const_add 1).neg.congr_deriv (by ring)
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 - p)) ((1 - p) * t ^ (-p)) t := by
      convert Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl ht0.ne') using 1
      rw [show 1 - p - 1 = -p by ring]
    refine ((hlog.fun_mul hrpow).div_const ((p - 1) ^ 2)).congr_deriv ?_
    have hinv : t⁻¹ * t ^ (1 - p) = t ^ (-p) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, show -1 + (1 - p) = -p by ring]
    calc (-(p - 1) * t⁻¹ * t ^ (1 - p) + -(1 + (p - 1) * Real.log t) * ((1 - p) * t ^ (-p))) /
          (p - 1) ^ 2
        = (-(p - 1) * (t⁻¹ * t ^ (1 - p)) - (1 + (p - 1) * Real.log t) * (1 - p) * t ^ (-p)) /
            (p - 1) ^ 2 := by ring
      _ = (-(p - 1) * t ^ (-p) - (1 + (p - 1) * Real.log t) * (1 - p) * t ^ (-p)) /
            (p - 1) ^ 2 := by rw [hinv]
      _ = Real.log t * t ^ (-p) := by field_simp [hp1.ne']; ring
  have hcont : ContinuousWithinAt G (Set.Ici 1) 1 := by
    refine ContinuousAt.continuousWithinAt ?_; dsimp only [G]
    exact (((continuousAt_const.add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero))).neg).mul
      (continuousAt_id.rpow_const (Or.inl one_ne_zero))).div_const _
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(p - 1) ^ (-2 : ℝ) * t ^ (1 - p)) atTop (𝓝 0) := by
      simpa [neg_sub] using (tendsto_rpow_neg_atTop hp1).const_mul (-(p - 1) ^ (-2 : ℝ))
    have h2 : Tendsto (fun t : ℝ ↦ -(p - 1)⁻¹ * (Real.log t / t ^ (p - 1))) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop hp1).tendsto_div_nhds_zero.const_mul (-(p - 1)⁻¹)
    have hsum := h1.add h2; rw [add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have htp : t ^ (1 - p) = (t ^ (p - 1))⁻¹ := by rw [← Real.rpow_neg ht.le, neg_sub]
    have hp2 : (p - 1) ^ (-2 : ℝ) = ((p - 1) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp1.le, Real.rpow_natCast]
    dsimp only [G]; rw [htp, hp2]; field_simp [hp1.ne', (Real.rpow_pos_of_pos ht (p - 1)).ne']; ring
  have hnn : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ Real.log t * t ^ (-p) := fun t ht ↦
    mul_nonneg (Real.log_nonneg ht.le) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim]
  have hG1 : G 1 = -(p - 1) ^ (-2 : ℝ) := by
    dsimp only [G]
    rw [Real.log_one, mul_zero, add_zero, Real.one_rpow, mul_one,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp1.le, Real.rpow_natCast]; ring
  rw [hG1, zero_sub, neg_neg]

private lemma integrableOn_logPrefixSum_floor_mul_rpow (A : Set ℕ) {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ logPrefixSum A ⌊t⌋₊ * t ^ (-p)) (Set.Ioi 1) volume := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ logPrefixSum A ⌊t⌋₊ * t ^ (-p))
      (volume.restrict (Set.Ioi 1)) :=
    (((logPrefixSum_mono A).measurable.comp Nat.measurable_floor).mul
      (measurable_id.pow_const (-p))).aestronglyMeasurable
  have hmaj : IntegrableOn (fun t : ℝ ↦ t ^ (-p) + Real.log t * t ^ (-p)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).add (integral_Ioi_log_mul_rpow hp).1
  refine hmaj.mono' hm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_))
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (logPrefixSum_nonneg A _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  calc logPrefixSum A ⌊t⌋₊ * t ^ (-p) ≤ (1 + Real.log t) * t ^ (-p) := mul_le_mul_of_nonneg_right
        ((logPrefixSum_le_harmonic A ⌊t⌋₊).trans (harmonic_floor_le_one_add_log t ht.le))
        (Real.rpow_nonneg ht0.le _)
    _ = t ^ (-p) + Real.log t * t ^ (-p) := by ring

private lemma dirichletSubsetSeries_eq_mul_integral (A : Set ℕ) {p : ℝ} (hp : 1 < p) :
    dirichletSubsetSeries A p =
      (p - 1) * ∫ t in Set.Ioi (1 : ℝ), logPrefixSum A ⌊t⌋₊ * t ^ (-p) := by
  classical
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hint := integrableOn_logPrefixSum_floor_mul_rpow A hp
  have hmono_int : Tendsto
      (fun M : ℕ ↦ (p - 1) * ∫ t in Set.Ioc (1 : ℝ) ((M + 1 : ℕ) : ℝ),
        logPrefixSum A ⌊t⌋₊ * t ^ (-p))
      atTop (𝓝 ((p - 1) * ∫ t in Set.Ioi (1 : ℝ), logPrefixSum A ⌊t⌋₊ * t ^ (-p))) := by
    have hun : (⋃ M : ℕ, Set.Ioc (1 : ℝ) ((M + 1 : ℕ) : ℝ)) = Set.Ioi (1 : ℝ) := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun ht ↦ ⟨⌊t⌋₊, ht, by
        push_cast; exact (Nat.lt_floor_add_one t).le⟩⟩
    have hm := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc)
      (fun m n hmn ↦ Set.Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1))
      (hun.symm ▸ hint)
    rw [hun] at hm; exact hm.const_mul (p - 1)
  have h_ioc (k : ℕ) (hk : 1 ≤ k) :
      (p - 1) * ∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logPrefixSum A ⌊t⌋₊ * t ^ (-p) =
        logPrefixSum A k * ((k : ℝ) ^ (1 - p) - ((k + 1 : ℕ) : ℝ) ^ (1 - p)) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hIoc_eq : ∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logPrefixSum A ⌊t⌋₊ * t ^ (-p) =
        ∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), logPrefixSum A k * t ^ (-p) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [(Nat.floor_eq_iff (hk_pos.le.trans ht.1.le)).mpr ⟨ht.1.le, by exact_mod_cast ht.2⟩]
    have h0n : (0 : ℝ) ∉ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun hm ↦ by
      rw [Set.uIcc_of_le hle] at hm; linarith [hm.1]
    rw [hIoc_eq, integral_const_mul, ← intervalIntegral.integral_of_le hle,
      integral_rpow (Or.inr ⟨by linarith, h0n⟩), show -p + 1 = 1 - p by ring]
    field_simp [show (1 - p : ℝ) ≠ 0 by linarith]; ring
  have hpartial (M : ℕ) :
      (p - 1) * ∫ t in Set.Ioc (1 : ℝ) ((M + 1 : ℕ) : ℝ), logPrefixSum A ⌊t⌋₊ * t ^ (-p) =
      (∑ k ∈ Finset.range (M + 2),
        ({j : ℕ | 1 ≤ j ∧ j ∈ A}).indicator (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) k) -
        logPrefixSum A (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (1 - p) := by
    induction M with
    | zero =>
      simp only [zero_add, Nat.cast_one, Set.Ioc_self, measure_empty, Measure.restrict_zero_set,
        integral_zero_measure, mul_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Real.one_rpow, mul_one]
      have h0 : ({j : ℕ | 1 ≤ j ∧ j ∈ A}).indicator (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) 0 = 0 :=
        Set.indicator_of_notMem (by simp) _
      have h1 : logPrefixSum A 1 = A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) 1 := by simp [logPrefixSum]
      rw [h0, zero_add, h1]; by_cases h1A : 1 ∈ A <;> simp [h1A]
    | succ M ih =>
      have hun : Set.Ioc (1 : ℝ) ((M + 1 + 1 : ℕ) : ℝ) =
          Set.Ioc 1 ((M + 1 : ℕ) : ℝ) ∪ Set.Ioc ((M + 1 : ℕ) : ℝ) ((M + 1 + 1 : ℕ) : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by exact_mod_cast Nat.succ_pos M)
          (by exact_mod_cast Nat.le_succ (M + 1))).symm
      rw [hun, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set fun _ ht ↦ lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos M) ht.1),
        mul_add, ih, h_ioc (M + 1) (by omega), show M + 1 + 2 = (M + 2) + 1 by omega,
        Finset.sum_range_succ (n := M + 2), show M + 1 + 1 = M + 2 by omega]
      have hsub : logPrefixSum A (M + 2) = logPrefixSum A (M + 1) +
          A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) (M + 2) := by
        dsimp only [logPrefixSum]
        rw [show Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), add_comm]
      have hpow : (1 / ((M + 2 : ℕ) : ℝ) ^ p : ℝ) =
          (1 / ((M + 2 : ℕ) : ℝ)) * ((M + 2 : ℕ) : ℝ) ^ (1 - p) := by
        have hpos : (0 : ℝ) < (M + 2 : ℕ) := by positivity
        rw [one_div, one_div, ← Real.rpow_neg hpos.le, ← Real.rpow_neg_one, ← Real.rpow_add hpos,
          show -1 + (1 - p) = -p by ring]
      rw [hsub]
      by_cases hA : M + 2 ∈ A
      · rw [Set.indicator_of_mem (⟨by omega, hA⟩ : M + 2 ∈ {j : ℕ | 1 ≤ j ∧ j ∈ A}),
          Set.indicator_of_mem hA, hpow]; ring
      · rw [Set.indicator_of_notMem (by simp [hA]), Set.indicator_of_notMem hA]; ring
  have hlim_rem : Tendsto (fun M : ℕ ↦ logPrefixSum A (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (1 - p))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hmaj : Tendsto (fun M : ℕ ↦
        ((M + 1 : ℕ) : ℝ) ^ (1 - p) + Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ^ (p - 1))
        atTop (𝓝 0) := by
      simpa [neg_sub] using ((tendsto_rpow_neg_atTop hp1).comp hnat).add
        (((isLittleO_log_rpow_atTop hp1).tendsto_div_nhds_zero).comp hnat)
    refine squeeze_zero (fun _ ↦ mul_nonneg (logPrefixSum_nonneg A _)
      (Real.rpow_nonneg (by positivity) _)) (fun M ↦ ?_) hmaj
    have hM1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    calc logPrefixSum A (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (1 - p)
        ≤ (1 + Real.log ((M + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ (1 - p) :=
          mul_le_mul_of_nonneg_right ((logPrefixSum_le_harmonic A (M + 1)).trans
            (by simpa using harmonic_le_one_add_log (M + 1))) (Real.rpow_nonneg hM1.le _)
      _ = ((M + 1 : ℕ) : ℝ) ^ (1 - p) +
          Real.log ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ^ (p - 1) := by
          rw [add_mul, one_mul, mul_comm (Real.log _),
            show ((M + 1 : ℕ) : ℝ) ^ (1 - p) = (((M + 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ by
              rw [← Real.rpow_neg hM1.le, neg_sub], div_eq_inv_mul]
  have hser := ((summable_dirichletSubsetSeries A hp).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).sub hlim_rem
  rw [sub_zero] at hser
  exact tendsto_nhds_unique (hser.congr fun M ↦ (hpartial M).symm) hmono_int

private lemma tendsto_Ioc_mul_sq_zero {T : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioc 1 T) volume)
    (hf_p : ∀ p : ℝ, 1 < p → IntegrableOn (fun t : ℝ ↦ f t * t ^ (-p)) (Set.Ioc 1 T) volume)
    (hf_nn : ∀ t ∈ Set.Ioc 1 T, 0 ≤ f t) :
    Tendsto (fun p : ℝ ↦ (p - 1) ^ 2 * ∫ t in Set.Ioc 1 T, f t * t ^ (-p)) (𝓝[>] 1) (𝓝 0) := by
  have hlim0 : Tendsto (fun p : ℝ ↦ (p - 1) ^ 2 * ∫ t in Set.Ioc 1 T, f t) (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ ↦ (p - 1) ^ 2 * ∫ t in Set.Ioc 1 T, f t) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with p hp
  have h_nn : 0 ≤ ∫ t in Set.Ioc 1 T, f t * t ^ (-p) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (hf_nn t ht) (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h_nn)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hf_p p hp.1) hf_int measurableSet_Ioc
    fun t ht ↦ mul_le_of_le_one_right (hf_nn t ht)
      (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith [hp.1]))) (sq_nonneg _)

private lemma integral_Ioi_split_Ioc_Ioi {f : ℝ → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hf : IntegrableOn f (Set.Ioi 1) volume) :
    ∫ t in Set.Ioi (1 : ℝ), f t = (∫ t in Set.Ioc 1 T, f t) + ∫ t in Set.Ioi T, f t := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hT))]

/-- **Halberstam–Tenenbaum comparison chain**: for every `A : Set ℕ`, the lower and upper analytic
densities of `A` sit inside `[0, 1]` between the lower and upper logarithmic prefix ratios
`(∑ k ∈ Finset.Icc 1 n, A.indicator (1 / k) k) / Real.log n`. -/
theorem analytic_harmonic_log_bounds (A : Set ℕ) :
    0 ≤ Filter.liminf (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k) / Real.log n) atTop ∧
      Filter.liminf (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k) / Real.log n) atTop ≤
        lowerAnalyticDensity A ∧
      lowerAnalyticDensity A ≤ upperAnalyticDensity A ∧
      upperAnalyticDensity A ≤ Filter.limsup (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k) / Real.log n) atTop ∧
      Filter.limsup (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k) / Real.log n) atTop ≤
        1 := by
  have h1 : 0 ≤ Filter.liminf (fun n : ℕ ↦ logPrefixSum A n / Real.log n) atTop :=
    Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_eventually_le atTop (logRatio_bounds A).2)
      (Eventually.of_forall (logRatio_bounds A).1)
  have h3 : lowerAnalyticDensity A ≤ upperAnalyticDensity A := by
    rw [lowerAnalyticDensity_def, upperAnalyticDensity_def]
    exact Filter.liminf_le_limsup
      (Filter.isBoundedUnder_of_eventually_le (analyticRatio_bounds_ev A).1)
      (Filter.isBoundedUnder_of_eventually_ge (analyticRatio_bounds_ev A).2)
  have hsq_inv {p : ℝ} (hp : 1 < p) : (p - 1) ^ 2 * (p - 1) ^ (-2 : ℝ) = 1 := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp1.le, Real.rpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero 2 hp1.ne')]
  have h2 : Filter.liminf (fun n : ℕ ↦ logPrefixSum A n / Real.log n) atTop ≤
      lowerAnalyticDensity A := by
    set L : ℝ := Filter.liminf (fun n : ℕ ↦ logPrefixSum A n / Real.log n) atTop
    by_cases hLz : L = 0
    · rw [hLz, lowerAnalyticDensity_def]
      exact Filter.le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_eventually_le (𝓝[>] 1) (analyticRatio_bounds_ev A).1)
        (analyticRatio_bounds_ev A).2
    have hL_pos : 0 < L := lt_of_le_of_ne h1 (Ne.symm hLz)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ : ℝ := min (ε / 2) (L / 2)
    have hL_sub : 0 < L - δ := by have : δ ≤ L / 2 := min_le_right _ _; linarith
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hL_pos)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| Filter.eventually_lt_of_lt_liminf
      (by linarith : L - δ < L) (Filter.isBoundedUnder_of ⟨0, (logRatio_bounds A).1⟩)
    set N : ℕ := max N₀ 2; set T : ℝ := (N : ℝ)
    have hT2 : 2 ≤ T := by dsimp only [T]; exact_mod_cast le_max_right N₀ 2
    have hT1 : 1 ≤ T := by linarith
    have h_lower (p : ℝ) (hp : 1 < p) :
        (L - δ) * ((1 - (p - 1) ^ 2 * ∫ t in Set.Ioc 1 T, Real.log t * t ^ (-p)) - (p - 1)) ≤
          (p - 1) * dirichletSubsetSeries A p := by
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      rw [dirichletSubsetSeries_eq_mul_integral A hp, ← mul_assoc, ← sq,
        integral_Ioi_split_Ioc_Ioi hT1 (integrableOn_logPrefixSum_floor_mul_rpow A hp), mul_add]
      have h_head_nn : 0 ≤ (p - 1) ^ 2 * ∫ t in Set.Ioc 1 T, logPrefixSum A ⌊t⌋₊ * t ^ (-p) :=
        mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
          mul_nonneg (logPrefixSum_nonneg A _) (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _))
      have h1i : IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-p)) (Set.Ioi T) volume :=
        (integral_Ioi_log_mul_rpow hp).1.mono_set (Set.Ioi_subset_Ioi hT1)
      have h2i : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Ioi T) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)
      have h_tail_le : ∫ t in Set.Ioi T, (L - δ) * (Real.log t * t ^ (-p) - t ^ (-p)) ≤
          ∫ t in Set.Ioi T, logPrefixSum A ⌊t⌋₊ * t ^ (-p) := by
        refine setIntegral_mono_on ((h1i.sub h2i).const_mul (L - δ))
          ((integrableOn_logPrefixSum_floor_mul_rpow A hp).mono_set (Set.Ioi_subset_Ioi hT1))
          measurableSet_Ioi fun t (ht : T < t) ↦ ?_
        have ht0 : 0 < t := by linarith
        have hflN : N ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht.le)
        have hfl2 : 2 ≤ ⌊t⌋₊ := (le_max_right N₀ 2).trans hflN
        have hlog_pos : 0 < Real.log (⌊t⌋₊ : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊t⌋₊))
        have hbound := (lt_div_iff₀ hlog_pos).mp (hN₀ ⌊t⌋₊ ((le_max_left N₀ 2).trans hflN))
        have hlog_fl : Real.log t - 1 ≤ Real.log (⌊t⌋₊ : ℝ) := by
          have hfl1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (by omega : 1 ≤ ⌊t⌋₊)
          have he2 : Real.log 2 ≤ 1 := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
          have hlog : Real.log t ≤ Real.log 2 + Real.log (⌊t⌋₊ : ℝ) := by
            rw [← Real.log_mul two_ne_zero (by linarith)]
            exact Real.log_le_log ht0 (by linarith [Nat.lt_floor_add_one t])
          linarith
        calc (L - δ) * (Real.log t * t ^ (-p) - t ^ (-p))
            = ((L - δ) * (Real.log t - 1)) * t ^ (-p) := by ring
          _ ≤ ((L - δ) * Real.log (⌊t⌋₊ : ℝ)) * t ^ (-p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_fl hL_sub.le)
                (Real.rpow_nonneg ht0.le _)
          _ ≤ logPrefixSum A ⌊t⌋₊ * t ^ (-p) :=
              mul_le_mul_of_nonneg_right hbound.le (Real.rpow_nonneg ht0.le _)
      have hsplit_log := integral_Ioi_split_Ioc_Ioi hT1 (integral_Ioi_log_mul_rpow hp).1
      rw [(integral_Ioi_log_mul_rpow hp).2] at hsplit_log
      have h_tail_rpow : ∫ t in Set.Ioi T, t ^ (-p) = T ^ (1 - p) / (p - 1) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith),
          show -p + 1 = -(p - 1) by ring, neg_div_neg_eq, show -(p - 1) = 1 - p by ring]
      have hrpow_mul : (p - 1) ^ 2 * (T ^ (1 - p) / (p - 1)) ≤ p - 1 := by
        rw [show (p - 1) ^ 2 * (T ^ (1 - p) / (p - 1)) = (p - 1) * T ^ (1 - p) by
          field_simp [hp1.ne']]
        exact mul_le_of_le_one_right hp1.le
          (Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith))
      have h_tail_ge :
          (L - δ) * ((1 - (p - 1) ^ 2 * ∫ t in Set.Ioc 1 T, Real.log t * t ^ (-p)) - (p - 1)) ≤
            (p - 1) ^ 2 * ∫ t in Set.Ioi T, (L - δ) * (Real.log t * t ^ (-p) - t ^ (-p)) := by
        rw [integral_const_mul, integral_sub h1i h2i, h_tail_rpow,
          show ∫ t in Set.Ioi T, Real.log t * t ^ (-p) =
            (p - 1) ^ (-2 : ℝ) - ∫ t in Set.Ioc 1 T, Real.log t * t ^ (-p) by linarith]
        set Ih : ℝ := ∫ t in Set.Ioc 1 T, Real.log t * t ^ (-p)
        have hcalc : (p - 1) ^ 2 * ((L - δ) * (((p - 1) ^ (-2 : ℝ) - Ih) -
              T ^ (1 - p) / (p - 1))) =
            (L - δ) * (((p - 1) ^ 2 * (p - 1) ^ (-2 : ℝ) - (p - 1) ^ 2 * Ih) -
              (p - 1) ^ 2 * (T ^ (1 - p) / (p - 1))) := by ring
        rw [hcalc, hsq_inv hp]; exact mul_le_mul_of_nonneg_left (by linarith) hL_sub.le
      linarith [mul_le_mul_of_nonneg_left h_tail_le (sq_nonneg (p - 1))]
    have hint_log : IntegrableOn (fun t : ℝ ↦ Real.log t) (Set.Ioc 1 T) volume :=
      (ContinuousOn.integrableOn_Icc (b := T) (Real.continuousOn_log.mono fun t
        (ht : t ∈ Set.Icc (1 : ℝ) T) ↦ (lt_of_lt_of_le zero_lt_one ht.1).ne')).mono_set
        Set.Ioc_subset_Icc_self
    have hlim_log := tendsto_Ioc_mul_sq_zero hint_log
      (fun p hp ↦ (integral_Ioi_log_mul_rpow hp).1.mono_set Set.Ioc_subset_Ioi_self)
      (fun t ht ↦ Real.log_nonneg ht.1.le)
    have hlim_lhs : Tendsto (fun p : ℝ ↦
        (L - δ) * ((1 - (p - 1) ^ 2 * ∫ t in Set.Ioc 1 T, Real.log t * t ^ (-p)) - (p - 1)))
        (𝓝[>] 1) (𝓝 (L - δ)) := by
      have hp_sub : Tendsto (fun p : ℝ ↦ p - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun p : ℝ ↦ p - 1) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_log).sub hp_sub).const_mul (L - δ)
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    have hev_p : ∀ᶠ p : ℝ in 𝓝[>] 1, L - 3 * ε / 4 ≤ (p - 1) * dirichletSubsetSeries A p := by
      filter_upwards [eventually_mem_nhdsWithin,
        hlim_lhs.eventually (lt_mem_nhds (by linarith : L - 3 * ε / 4 < L - δ))] with p
          (hp : 1 < p) hgt
      exact hgt.le.trans (h_lower p hp)
    have hle_liminf : L - 3 * ε / 4 ≤ lowerAnalyticDensity A := by
      rw [lowerAnalyticDensity_def]
      exact Filter.le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_eventually_le (𝓝[>] 1) (analyticRatio_bounds_ev A).1) hev_p
    linarith
  have h4 : upperAnalyticDensity A ≤
      Filter.limsup (fun n : ℕ ↦ logPrefixSum A n / Real.log n) atTop := by
    set U : ℝ := Filter.limsup (fun n : ℕ ↦ logPrefixSum A n / Real.log n) atTop
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hbdd_le := Filter.isBoundedUnder_of_eventually_le (logRatio_bounds A).2
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt (by linarith : U < U + ε / 2) hbdd_le)
    set N : ℕ := max N₀ 2; set T : ℝ := (N : ℝ)
    have hT2 : 2 ≤ T := by dsimp only [T]; exact_mod_cast le_max_right N₀ 2
    have hT1 : 1 ≤ T := by linarith
    have hU_pos : 0 < U + ε / 2 := by
      have hU0 : 0 ≤ U := Filter.le_limsup_of_frequently_le
        (Frequently.of_forall (logRatio_bounds A).1) hbdd_le
      linarith
    have h_upper (p : ℝ) (hp : 1 < p) :
        (p - 1) * dirichletSubsetSeries A p ≤
          (p - 1) ^ 2 * (∫ t in Set.Ioc 1 T, logPrefixSum A ⌊t⌋₊ * t ^ (-p)) + (U + ε / 2) := by
      rw [dirichletSubsetSeries_eq_mul_integral A hp, ← mul_assoc, ← sq,
        integral_Ioi_split_Ioc_Ioi hT1 (integrableOn_logPrefixSum_floor_mul_rpow A hp), mul_add]
      refine add_le_add_right ?_ _
      have h_tail_le : ∫ t in Set.Ioi T, logPrefixSum A ⌊t⌋₊ * t ^ (-p) ≤
          ∫ t in Set.Ioi T, (U + ε / 2) * (Real.log t * t ^ (-p)) := by
        refine setIntegral_mono_on
          ((integrableOn_logPrefixSum_floor_mul_rpow A hp).mono_set (Set.Ioi_subset_Ioi hT1))
          (((integral_Ioi_log_mul_rpow hp).1.mono_set (Set.Ioi_subset_Ioi hT1)).const_mul _)
          measurableSet_Ioi fun t (ht : T < t) ↦ ?_
        have ht0 : 0 < t := by linarith
        have hflN : N ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht.le)
        have hfl2 : 2 ≤ ⌊t⌋₊ := (le_max_right N₀ 2).trans hflN
        have hlog_pos : 0 < Real.log (⌊t⌋₊ : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊t⌋₊))
        have hbound := (div_lt_iff₀ hlog_pos).mp (hN₀ ⌊t⌋₊ ((le_max_left N₀ 2).trans hflN))
        have hlog_le : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊t⌋₊)) (Nat.floor_le ht0.le)
        calc logPrefixSum A ⌊t⌋₊ * t ^ (-p) ≤ ((U + ε / 2) * Real.log t) * t ^ (-p) :=
              mul_le_mul_of_nonneg_right
                (hbound.le.trans (mul_le_mul_of_nonneg_left hlog_le hU_pos.le))
                (Real.rpow_nonneg ht0.le _)
          _ = (U + ε / 2) * (Real.log t * t ^ (-p)) := by ring
      have h_tail_Ioi : ∫ t in Set.Ioi T, Real.log t * t ^ (-p) ≤ (p - 1) ^ (-2 : ℝ) := by
        have hsplit_log := integral_Ioi_split_Ioc_Ioi hT1 (integral_Ioi_log_mul_rpow hp).1
        rw [(integral_Ioi_log_mul_rpow hp).2] at hsplit_log
        have h_nn : 0 ≤ ∫ t in Set.Ioc 1 T, Real.log t * t ^ (-p) :=
          setIntegral_nonneg measurableSet_Ioc fun t ht ↦
            mul_nonneg (Real.log_nonneg ht.1.le) (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _)
        linarith
      calc (p - 1) ^ 2 * ∫ t in Set.Ioi T, logPrefixSum A ⌊t⌋₊ * t ^ (-p)
          ≤ (p - 1) ^ 2 * ∫ t in Set.Ioi T, (U + ε / 2) * (Real.log t * t ^ (-p)) :=
            mul_le_mul_of_nonneg_left h_tail_le (sq_nonneg _)
        _ = (U + ε / 2) * ((p - 1) ^ 2 * ∫ t in Set.Ioi T, Real.log t * t ^ (-p)) := by
            rw [integral_const_mul]; ring
        _ ≤ (U + ε / 2) * ((p - 1) ^ 2 * (p - 1) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_tail_Ioi (sq_nonneg _)) hU_pos.le
        _ = U + ε / 2 := by rw [hsq_inv hp, mul_one]
    have hint_fl : IntegrableOn (fun t : ℝ ↦ logPrefixSum A ⌊t⌋₊) (Set.Ioc 1 T) volume := by
      have hm : AEStronglyMeasurable (fun t : ℝ ↦ logPrefixSum A ⌊t⌋₊)
          (volume.restrict (Set.Ioc 1 T)) :=
        ((logPrefixSum_mono A).measurable.comp Nat.measurable_floor).aestronglyMeasurable
      refine (integrableOn_const (hs := by simp) (C := 1 + Real.log T)).mono' hm
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (logPrefixSum_nonneg A _)]
      have hlog := Real.log_le_log (zero_lt_one.trans ht.1) ht.2
      linarith [(logPrefixSum_le_harmonic A ⌊t⌋₊).trans (harmonic_floor_le_one_add_log t ht.1.le)]
    have hlim_rhs : Tendsto (fun p : ℝ ↦
        (p - 1) ^ 2 * (∫ t in Set.Ioc 1 T, logPrefixSum A ⌊t⌋₊ * t ^ (-p)) + (U + ε / 2))
        (𝓝[>] 1) (𝓝 (U + ε / 2)) := by
      have h0 := (tendsto_Ioc_mul_sq_zero hint_fl
        (fun p hp ↦ (integrableOn_logPrefixSum_floor_mul_rpow A hp).mono_set
          Set.Ioc_subset_Ioi_self)
        (fun _ _ ↦ logPrefixSum_nonneg A _)).add (tendsto_const_nhds (x := U + ε / 2))
      rwa [zero_add] at h0
    have hev_p : ∀ᶠ p : ℝ in 𝓝[>] 1, (p - 1) * dirichletSubsetSeries A p ≤ U + 3 * ε / 4 := by
      filter_upwards [eventually_mem_nhdsWithin,
        hlim_rhs.eventually (gt_mem_nhds (by linarith : U + ε / 2 < U + 3 * ε / 4))] with p
          (hp : 1 < p) hlt
      exact (h_upper p hp).trans hlt.le
    exact (Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] 1) (analyticRatio_bounds_ev A).2)
      hev_p).trans_lt (by linarith)
  have h5 : Filter.limsup (fun n : ℕ ↦ logPrefixSum A n / Real.log n) atTop ≤ 1 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlog_ev : ∀ᶠ n : ℕ in atTop, logPrefixSum A n / Real.log n ≤ 1 + ε / 2 := by
      have hinv : Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 2,
        hinv.eventually (gt_mem_nhds (half_pos hε))] with n hn hinv_lt
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      calc logPrefixSum A n / Real.log n ≤ (1 + Real.log n) / Real.log n :=
            div_le_div_of_nonneg_right
              ((logPrefixSum_le_harmonic A n).trans (by simpa using harmonic_le_one_add_log n))
              hlog_pos.le
        _ = (Real.log n)⁻¹ + 1 := by rw [add_div, div_self hlog_pos.ne', one_div]
        _ ≤ 1 + ε / 2 := by linarith
    exact (Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le atTop (logRatio_bounds A).1) hlog_ev).trans_lt (by linarith)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Tenenbaum's analytic–logarithmic density equivalence**: `A : Set ℕ` has analytic density `d`
if and only if `(∑ k ∈ Finset.Icc 1 n, A.indicator (fun k ↦ 1 / k) k) / Real.log n → d` as
`n → ∞`. -/
theorem hasAnalyticDensity_iff_tendsto_harmonic_div_log {A : Set ℕ} {d : ℝ} :
    HasAnalyticDensity A d ↔
      Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, A.indicator (fun k : ℕ ↦ (1 : ℝ) / k) k) / Real.log n)
        atTop (𝓝 d) := by
  classical
  constructor
  · intro hA
    have hd0 : 0 ≤ d := ge_of_tendsto hA (analyticRatio_bounds_ev A).2
    let w : ℕ → ℝ := fun k ↦ A.indicator (fun j : ℕ ↦ (1 : ℝ) / j) k
    have hw (k : ℕ) : 0 ≤ w k := Set.indicator_apply_nonneg fun _ ↦ by positivity
    have hφ_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h_inv : ∃ ψ : ℝ → ℕ, (∀ x ≥ 0, ∀ k ≥ 1, k ≤ ψ x ↔ Real.log (k : ℝ) ≤ x) ∧
        (∀ x ≥ 0, ∃ y > x, ∀ t ∈ Set.Ico x y, ψ t = ψ x) := by
      refine ⟨fun x ↦ ⌊Real.exp x⌋₊, fun x _ k hk ↦ ?_, fun x _ ↦ ?_⟩
      · have hkpos : (0 : ℝ) < k := by positivity
        rw [Nat.le_floor_iff (Real.exp_nonneg x)]
        exact ⟨fun h ↦ (Real.log_exp x) ▸ Real.log_le_log hkpos h,
          fun h ↦ (Real.exp_log hkpos) ▸ Real.exp_le_exp.mpr h⟩
      · set m : ℕ := ⌊Real.exp x⌋₊; set y : ℝ := Real.log (m + 1 : ℝ)
        refine ⟨y, ?_, fun t ht ↦ ?_⟩
        · dsimp only [y]; rw [← Real.log_exp x]
          exact Real.log_lt_log (Real.exp_pos x) (Nat.lt_floor_add_one (Real.exp x))
        · refine (Nat.floor_eq_iff (Real.exp_nonneg t)).mpr
            ⟨(Nat.floor_le (Real.exp_nonneg x)).trans (Real.exp_le_exp.mpr ht.1), ?_⟩
          have h_lt := Real.exp_lt_exp.mpr ht.2
          dsimp only [y] at h_lt; rwa [Real.exp_log (by positivity)] at h_lt
    let B :=
      PaperLib.MeasureTheory.stepDiracStieltjes w hw (fun k : ℕ ↦ Real.log (k : ℝ)) h_inv
    have hterm (σ : ℝ) (k : ℕ) : (if 1 ≤ k then w k * Real.exp (-σ * Real.log k) else 0) =
        ({j : ℕ | 1 ≤ j ∧ j ∈ A}).indicator (fun j : ℕ ↦ 1 / (j : ℝ) ^ (1 + σ)) k := by
      by_cases hk1 : 1 ≤ k
      · have hkpos : (0 : ℝ) < k := by positivity
        rw [ite_eq_left hk1, show -σ * Real.log (k : ℝ) = Real.log (k : ℝ) * (-σ) by ring,
          ← Real.rpow_def_of_pos hkpos, Real.rpow_neg hkpos.le]
        dsimp only [w]
        by_cases hkA : k ∈ A
        · rw [Set.indicator_of_mem hkA,
            Set.indicator_of_mem (⟨hk1, hkA⟩ : k ∈ {j : ℕ | 1 ≤ j ∧ j ∈ A}),
            Real.rpow_add hkpos, Real.rpow_one]
          field_simp [hkpos.ne', (Real.rpow_pos_of_pos hkpos σ).ne']
        · rw [Set.indicator_of_notMem hkA, Set.indicator_of_notMem (by simp [hkA]), zero_mul]
      · rw [ite_eq_right hk1, Set.indicator_of_notMem (by simp [hk1])]
    have hlap (σ : ℝ) (hσ : 0 < σ) :=
      PaperLib.MeasureTheory.stepDiracStieltjes_laplace_eq w hw (fun k ↦ Real.log k)
        (fun _ hk ↦ Real.log_nonneg (by exact_mod_cast hk)) hφ_top h_inv
        ((summable_dirichletSubsetSeries A (by linarith : 1 < 1 + σ)).congr fun k ↦
          (hterm σ k).symm)
    have hshift : Tendsto (fun σ : ℝ ↦ 1 + σ) (𝓝[>] 0) (𝓝[>] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc : Continuous (fun σ : ℝ ↦ (1 : ℝ) + σ) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ show 1 < 1 + σ by linarith)
    have hlim : Tendsto (fun σ : ℝ ↦ σ ^ (1 : ℝ) * ∫ t in Set.Ici 0, Real.exp (-σ * t) ∂B.measure)
        (𝓝[>] 0) (𝓝 d) := by
      refine (hA.comp hshift).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      dsimp only [Function.comp_apply]
      rw [Real.rpow_one, (hlap σ hσ).2, dirichletSubsetSeries_def, add_sub_cancel_left]
      congr 1; exact (tsum_congr (hterm σ)).symm
    have hkar :=
      PaperLib.MeasureTheory.tendsto_stieltjes_div_rpow_of_tendsto_laplace B hd0 zero_lt_one
        (fun σ hσ ↦ (hlap σ hσ).1) hlim
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one] at hkar
    refine (hkar.comp hφ_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hψn : h_inv.choose (Real.log (n : ℝ)) = n := by
      have h1 := h_inv.choose_spec.1 (Real.log (n : ℝ)) hlog_nn
      refine le_antisymm ?_ ((h1 n (by omega)).mpr le_rfl)
      by_contra! hgt
      have hle := (h1 (n + 1) (by omega)).mp hgt
      have hlt : Real.log (n : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self n)
      linarith
    dsimp only [Function.comp_apply, B]
    rw [PaperLib.MeasureTheory.stepDiracStieltjes_apply, ite_eq_left hlog_nn, hψn, Real.rpow_one]
  · intro hlog
    obtain ⟨_, h2, h3, h4, _⟩ := analytic_harmonic_log_bounds A
    have h2' : d ≤ lowerAnalyticDensity A := hlog.liminf_eq ▸ h2
    have h4' : upperAnalyticDensity A ≤ d := hlog.limsup_eq ▸ h4
    exact hasAnalyticDensity_iff_lower_eq_upper.mpr
      ⟨le_antisymm (h3.trans h4') h2', le_antisymm h4' (h2'.trans h3)⟩

/-! ### Part 2: Abel Density and Sonnenschein's Tauberian Theorem -/

/-- Abel subset power series `P_A(x) = ∑'_{n ≥ 1, n ∈ A} x ^ n` for `A : Set ℕ` and `x : ℝ`. -/
noncomputable def abelSubsetSeries (A : Set ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ({k : ℕ | 1 ≤ k ∧ k ∈ A}).indicator (fun k : ℕ ↦ x ^ k) n

lemma abelSubsetSeries_def (A : Set ℕ) (x : ℝ) :
    abelSubsetSeries A x =
      ∑' n : ℕ, ({k : ℕ | 1 ≤ k ∧ k ∈ A}).indicator (fun k : ℕ ↦ x ^ k) n := by rfl

/-- For `|x| < 1`, the Abel subset series term is summable over `ℕ`. -/
theorem summable_abelSubsetSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ({k : ℕ | 1 ≤ k ∧ k ∈ A}).indicator (fun k : ℕ ↦ x ^ k) n) := by
  classical
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) fun n ↦ ?_
  rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs
  · rw [abs_pow]
  · rw [abs_zero]; exact pow_nonneg (abs_nonneg x) n

/-- For `x ∈ [0, 1)`, `0 ≤ (1 - x) * abelSubsetSeries A x ≤ 1`. -/
theorem mul_abelSubsetSeries_bounds (A : Set ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ (1 - x) * abelSubsetSeries A x ∧ (1 - x) * abelSubsetSeries A x ≤ 1 := by
  classical
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  refine ⟨mul_nonneg h1x.le (tsum_nonneg fun n ↦
    Set.indicator_apply_nonneg fun _ ↦ pow_nonneg hx0 n), ?_⟩
  have hle : abelSubsetSeries A x ≤ ∑' n : ℕ, x ^ n :=
    (summable_abelSubsetSeries A (abs_lt.mpr ⟨by linarith, hx1⟩)).tsum_le_tsum
      (fun n ↦ by rw [Set.indicator_apply]; split_ifs <;> [exact le_rfl; exact pow_nonneg hx0 n])
      (summable_geometric_of_lt_one hx0 hx1)
  calc (1 - x) * abelSubsetSeries A x
      ≤ (1 - x) * ∑' n : ℕ, x ^ n := mul_le_mul_of_nonneg_left hle h1x.le
    _ = 1 := by rw [tsum_geometric_of_lt_one hx0 hx1, mul_inv_cancel₀ h1x.ne']

/-- Lower Abel density of `A : Set ℕ`:
`liminf_{x → 1⁻} (1 - x) * abelSubsetSeries A x`. -/
noncomputable def lowerAbelDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun x : ℝ ↦ (1 - x) * abelSubsetSeries A x) (𝓝[<] 1)

@[grind =]
lemma lowerAbelDensity_def (A : Set ℕ) :
    lowerAbelDensity A =
      Filter.liminf (fun x : ℝ ↦ (1 - x) * abelSubsetSeries A x) (𝓝[<] 1) := by rfl

/-- Upper Abel density of `A : Set ℕ`:
`limsup_{x → 1⁻} (1 - x) * abelSubsetSeries A x`. -/
noncomputable def upperAbelDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun x : ℝ ↦ (1 - x) * abelSubsetSeries A x) (𝓝[<] 1)

@[grind =]
lemma upperAbelDensity_def (A : Set ℕ) :
    upperAbelDensity A =
      Filter.limsup (fun x : ℝ ↦ (1 - x) * abelSubsetSeries A x) (𝓝[<] 1) := by rfl

/-- `A : Set ℕ` has Abel density `d` if `(1 - x) * abelSubsetSeries A x → d` as `x → 1⁻`. -/
def HasAbelDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ (1 - x) * abelSubsetSeries A x) (𝓝[<] 1) (𝓝 d)

@[grind =]
lemma hasAbelDensity_def (A : Set ℕ) (d : ℝ) :
    HasAbelDensity A d ↔
      Tendsto (fun x : ℝ ↦ (1 - x) * abelSubsetSeries A x) (𝓝[<] 1) (𝓝 d) := Iff.rfl

/-- Totalized Abel density of `A : Set ℕ`: equals `lowerAbelDensity A` when
`lowerAbelDensity A = upperAbelDensity A`, and `0` otherwise. -/
noncomputable def abelDensity (A : Set ℕ) : ℝ :=
  if lowerAbelDensity A = upperAbelDensity A then lowerAbelDensity A else 0

@[grind =]
lemma abelDensity_def (A : Set ℕ) :
    abelDensity A =
      if lowerAbelDensity A = upperAbelDensity A then lowerAbelDensity A else 0 := by rfl

private lemma abelRatio_bounds_ev (A : Set ℕ) :
    (∀ᶠ x : ℝ in 𝓝[<] 1, (1 - x) * abelSubsetSeries A x ≤ 1) ∧
    (∀ᶠ x : ℝ in 𝓝[<] 1, 0 ≤ (1 - x) * abelSubsetSeries A x) :=
  ⟨Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ hx ↦
      (mul_abelSubsetSeries_bounds A hx.1.le hx.2).2,
    Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ hx ↦
      (mul_abelSubsetSeries_bounds A hx.1.le hx.2).1⟩

/-- `HasAbelDensity A d` holds iff both `lowerAbelDensity A = d` and
`upperAbelDensity A = d`. -/
theorem hasAbelDensity_iff_lower_eq_upper {A : Set ℕ} {d : ℝ} :
    HasAbelDensity A d ↔ lowerAbelDensity A = d ∧ upperAbelDensity A = d := by
  constructor
  · intro h; rw [hasAbelDensity_def] at h; exact ⟨h.liminf_eq, h.limsup_eq⟩
  · rintro ⟨hl, hu⟩
    rw [hasAbelDensity_def]; rw [lowerAbelDensity_def] at hl; rw [upperAbelDensity_def] at hu
    exact tendsto_of_le_liminf_of_limsup_le hl.symm.le hu.le
      (Filter.isBoundedUnder_of_eventually_le (abelRatio_bounds_ev A).1)
      (Filter.isBoundedUnder_of_eventually_ge (abelRatio_bounds_ev A).2)

private lemma hasSum_nat_add_one_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) ((1 - x) ^ 2)⁻¹ := by
  have hx : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hx).add
    (hasSum_geometric_of_lt_one hx0 hx1)
  have hrhs : x / (1 - x) ^ 2 + (1 - x)⁻¹ = ((1 - x) ^ 2)⁻¹ := by field_simp [h1x]; ring
  rw [hrhs] at hsum; exact hsum.congr_fun fun n ↦ by push_cast; ring

private lemma abelSubsetSeries_eq_one_sub_mul_tsum_count (A : Set ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ (ProbabilityTheory.natInitialCount A (n + 1) : ℝ) * x ^ n) ∧
    abelSubsetSeries A x =
      (1 - x) * ∑' n : ℕ, (ProbabilityTheory.natInitialCount A (n + 1) : ℝ) * x ^ n -
        A.indicator (fun _ ↦ (1 : ℝ)) 0 := by
  classical
  have hs : Summable (fun n : ℕ ↦ (ProbabilityTheory.natInitialCount A (n + 1) : ℝ) * x ^ n) :=
    Summable.of_norm_bounded (hasSum_nat_add_one_mul_pow hx0 hx1).summable fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg hx0 n)]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast ProbabilityTheory.natInitialCount_le A (n + 1)) (pow_nonneg hx0 n)
  refine ⟨hs, ?_⟩
  have hs_smul : Summable (fun n : ℕ ↦
      x ^ n • (∑ k ∈ Finset.range (n + 1), A.indicator (fun _ ↦ (1 : ℝ)) k)) := by
    refine hs.congr fun n ↦ ?_
    rw [smul_eq_mul, mul_comm, ProbabilityTheory.natInitialCount_def, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k ∈ A <;> simp [hk]
  have hrel := (Filter.hasSum_pow_smul_of_sum_range_succ hs_smul).tsum_eq
  simp only [smul_eq_mul] at hrel
  have hsum_ind : Summable (fun n : ℕ ↦ A.indicator (fun _ ↦ (1 : ℝ)) n * x ^ n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hx0 hx1) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n), Set.indicator_apply]
      split_ifs <;> simp [pow_nonneg hx0 n]
  have hcnt_eq : (1 - x) * ∑' n : ℕ, (ProbabilityTheory.natInitialCount A (n + 1) : ℝ) * x ^ n =
      ∑' n : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) n * x ^ n := by
    have heq_sum : (∑' n : ℕ, (ProbabilityTheory.natInitialCount A (n + 1) : ℝ) * x ^ n) =
        ∑' n : ℕ, x ^ n * ∑ k ∈ Finset.range (n + 1), A.indicator (fun _ ↦ (1 : ℝ)) k := by
      refine tsum_congr fun n ↦ ?_
      rw [mul_comm, ProbabilityTheory.natInitialCount_def, Nat.cast_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k ∈ A <;> simp [hk]
    rw [heq_sum, ← hrel]; exact tsum_congr fun n ↦ mul_comm _ _
  have hsplit_ind := hsum_ind.tsum_eq_zero_add; rw [pow_zero, mul_one] at hsplit_ind
  rw [abelSubsetSeries_def,
    (summable_abelSubsetSeries A (abs_lt.mpr ⟨by linarith, hx1⟩)).tsum_eq_zero_add,
    Set.indicator_of_notMem (by simp), zero_add, hcnt_eq, hsplit_ind]
  have htail : (∑' n : ℕ, ({k : ℕ | 1 ≤ k ∧ k ∈ A}).indicator (fun k : ℕ ↦ x ^ k) (n + 1)) =
      ∑' n : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) (n + 1) * x ^ (n + 1) :=
    tsum_congr fun n ↦ by by_cases hnA : n + 1 ∈ A <;> simp [hnA]
  rw [htail]; ring

/-- **Sonnenschein's Abelian comparison chain**: for every `A : Set ℕ`, the lower and upper Abel
densities of `A` sit inside `[0, 1]` between `lowerAsymptoticDensity A` and
`upperNaturalDensity A`. -/
theorem asymptotic_abel_density_bounds (A : Set ℕ) :
    0 ≤ ProbabilityTheory.lowerAsymptoticDensity A ∧
      ProbabilityTheory.lowerAsymptoticDensity A ≤ lowerAbelDensity A ∧
      lowerAbelDensity A ≤ upperAbelDensity A ∧
      upperAbelDensity A ≤ Dynamics.upperNaturalDensity A ∧
      Dynamics.upperNaturalDensity A ≤ 1 := by
  have h1 : 0 ≤ ProbabilityTheory.lowerAsymptoticDensity A :=
    ProbabilityTheory.lowerAsymptoticDensity_nonneg A
  have h3 : lowerAbelDensity A ≤ upperAbelDensity A := by
    rw [lowerAbelDensity_def, upperAbelDensity_def]
    exact Filter.liminf_le_limsup
      (Filter.isBoundedUnder_of_eventually_le (abelRatio_bounds_ev A).1)
      (Filter.isBoundedUnder_of_eventually_ge (abelRatio_bounds_ev A).2)
  have htsum_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
      (1 - x) ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n = 1 := by
    rw [(hasSum_nat_add_one_mul_pow hx0 hx1).tsum_eq,
      mul_inv_cancel₀ (pow_ne_zero 2 (sub_pos.mpr hx1).ne')]
  have h2 : ProbabilityTheory.lowerAsymptoticDensity A ≤ lowerAbelDensity A := by
    set L : ℝ := ProbabilityTheory.lowerAsymptoticDensity A
    by_cases hLz : L = 0
    · rw [hLz, lowerAbelDensity_def]
      exact Filter.le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_eventually_le (𝓝[<] 1) (abelRatio_bounds_ev A).1)
        (abelRatio_bounds_ev A).2
    have hL_pos : 0 < L := lt_of_le_of_ne h1 (Ne.symm hLz)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ : ℝ := min (ε / 2) (L / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hL_pos)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| Filter.eventually_lt_of_lt_liminf
      (by rw [← ProbabilityTheory.lowerAsymptoticDensity_def]; linarith : L - δ <
        Filter.liminf (ProbabilityTheory.natInitialDensity A) atTop)
      (ProbabilityTheory.isBoundedUnder_ge_natInitialDensity A)
    set N : ℕ := max N₀ 1
    have h_lower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
        (L - δ) - (L - δ) * ((1 - x) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k) -
            (1 - x) * A.indicator (fun _ ↦ (1 : ℝ)) 0 ≤
          (1 - x) * abelSubsetSeries A x := by
      obtain ⟨hsum_count, habel_eq⟩ := abelSubsetSeries_eq_one_sub_mul_tsum_count A hx0 hx1
      rw [habel_eq, mul_sub]
      have hsum_lin := (hasSum_nat_add_one_mul_pow hx0 hx1).summable.mul_left (L - δ)
      have hsplit_count := hsum_count.sum_add_tsum_nat_add N
      have hsplit_lin := hsum_lin.sum_add_tsum_nat_add N
      have htail_le :
          (∑' k : ℕ, (L - δ) * ((((k + N) + 1 : ℕ) : ℝ) * x ^ (k + N))) ≤
            ∑' k : ℕ, (ProbabilityTheory.natInitialCount A ((k + N) + 1) : ℝ) * x ^ (k + N) := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hsum_lin)
          ((summable_nat_add_iff N).mpr hsum_count)
        have hdens := hN₀ (k + N + 1) (by omega)
        rw [ProbabilityTheory.natInitialDensity_def, lt_div_iff₀ (by positivity)] at hdens
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdens.le (pow_nonneg hx0 _)
      have hhead_nn : 0 ≤ ∑ k ∈ Finset.range N,
          (ProbabilityTheory.natInitialCount A (k + 1) : ℝ) * x ^ k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 k)
      have hlin_full : ∑' n : ℕ, (L - δ) * (((n + 1 : ℕ) : ℝ) * x ^ n) =
          (L - δ) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n := tsum_mul_left
      have hlin_head : ∑ k ∈ Finset.range N, (L - δ) * (((k + 1 : ℕ) : ℝ) * x ^ k) =
          (L - δ) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k := (Finset.mul_sum _ _ _).symm
      have hmul_sq := mul_le_mul_of_nonneg_left
        (by linarith : (L - δ) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) -
            (L - δ) * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k) ≤
          ∑' n : ℕ, (ProbabilityTheory.natInitialCount A (n + 1) : ℝ) * x ^ n) (sq_nonneg (1 - x))
      have h_lhs_eq : (1 - x) ^ 2 * ((L - δ) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) -
          (L - δ) * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k)) =
          (L - δ) * ((1 - x) ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) -
          (L - δ) * ((1 - x) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k) := by ring
      rw [h_lhs_eq, htsum_sq hx0 hx1, mul_one, sq, mul_assoc] at hmul_sq; linarith
    have hlim_lhs : Tendsto (fun x : ℝ ↦
        (L - δ) - (L - δ) * ((1 - x) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k) -
          (1 - x) * A.indicator (fun _ ↦ (1 : ℝ)) 0) (𝓝[<] 1) (𝓝 (L - δ)) := by
      have hc : Continuous (fun x : ℝ ↦
          (L - δ) - (L - δ) * ((1 - x) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * x ^ k) -
            (1 - x) * A.indicator (fun _ ↦ (1 : ℝ)) 0) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    have hev_x : ∀ᶠ x : ℝ in 𝓝[<] 1, L - 3 * ε / 4 ≤ (1 - x) * abelSubsetSeries A x := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
        hlim_lhs.eventually (lt_mem_nhds (by linarith : L - 3 * ε / 4 < L - δ))] with x hx hgt
      exact hgt.le.trans (h_lower x hx.1.le hx.2)
    have hle_liminf : L - 3 * ε / 4 ≤ lowerAbelDensity A := by
      rw [lowerAbelDensity_def]
      exact Filter.le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_eventually_le (𝓝[<] 1) (abelRatio_bounds_ev A).1) hev_x
    linarith
  have h4 : upperAbelDensity A ≤ Dynamics.upperNaturalDensity A := by
    set U : ℝ := Dynamics.upperNaturalDensity A
    have hU0 : 0 ≤ U := h1.trans (ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity A)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hU_eq : U = Filter.limsup (ProbabilityTheory.natInitialDensity A) atTop :=
      ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity A
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
      Filter.eventually_lt_of_limsup_lt (by rw [← hU_eq]; linarith :
        Filter.limsup (ProbabilityTheory.natInitialDensity A) atTop < U + ε / 2)
        (ProbabilityTheory.isBoundedUnder_le_natInitialDensity A)
    set N : ℕ := max N₀ 1; have hU_pos : 0 < U + ε / 2 := by linarith
    have h_upper (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
        (1 - x) * abelSubsetSeries A x ≤
          (1 - x) ^ 2 * ∑ k ∈ Finset.range N,
            (ProbabilityTheory.natInitialCount A (k + 1) : ℝ) * x ^ k + (U + ε / 2) := by
      obtain ⟨hsum_count, habel_eq⟩ := abelSubsetSeries_eq_one_sub_mul_tsum_count A hx0 hx1
      rw [habel_eq, mul_sub]
      have h_if_nn : 0 ≤ (1 - x) * A.indicator (fun _ ↦ (1 : ℝ)) 0 :=
        mul_nonneg (sub_nonneg.mpr hx1.le) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
      have hsum_lin := (hasSum_nat_add_one_mul_pow hx0 hx1).summable.mul_left (U + ε / 2)
      have hsplit_count := hsum_count.sum_add_tsum_nat_add N
      have hsplit_lin := hsum_lin.sum_add_tsum_nat_add N
      have htail_le :
          (∑' k : ℕ, (ProbabilityTheory.natInitialCount A ((k + N) + 1) : ℝ) * x ^ (k + N)) ≤
            ∑' k : ℕ, (U + ε / 2) * ((((k + N) + 1 : ℕ) : ℝ) * x ^ (k + N)) := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hsum_count)
          ((summable_nat_add_iff N).mpr hsum_lin)
        have hdens := hN₀ (k + N + 1) (by omega)
        rw [ProbabilityTheory.natInitialDensity_def, div_lt_iff₀ (by positivity)] at hdens
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdens.le (pow_nonneg hx0 _)
      have hhead_lin : 0 ≤ ∑ k ∈ Finset.range N, (U + ε / 2) * (((k + 1 : ℕ) : ℝ) * x ^ k) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg hU_pos.le
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 k))
      have hlin_full : ∑' n : ℕ, (U + ε / 2) * (((n + 1 : ℕ) : ℝ) * x ^ n) =
          (U + ε / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n := tsum_mul_left
      have hmul_sq := mul_le_mul_of_nonneg_left
        (by linarith : (∑' n : ℕ, (ProbabilityTheory.natInitialCount A (n + 1) : ℝ) * x ^ n) ≤
          (∑ k ∈ Finset.range N, (ProbabilityTheory.natInitialCount A (k + 1) : ℝ) * x ^ k) +
            (U + ε / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) (sq_nonneg (1 - x))
      have h_rhs_eq : (1 - x) ^ 2 *
          ((∑ k ∈ Finset.range N, (ProbabilityTheory.natInitialCount A (k + 1) : ℝ) * x ^ k) +
            (U + ε / 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) =
          (1 - x) ^ 2 * (∑ k ∈ Finset.range N,
            (ProbabilityTheory.natInitialCount A (k + 1) : ℝ) * x ^ k) +
          (U + ε / 2) * ((1 - x) ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * x ^ n) := by ring
      rw [h_rhs_eq, htsum_sq hx0 hx1, mul_one, sq, mul_assoc] at hmul_sq; linarith
    have hlim_rhs : Tendsto (fun x : ℝ ↦
        (1 - x) ^ 2 * ∑ k ∈ Finset.range N,
          (ProbabilityTheory.natInitialCount A (k + 1) : ℝ) * x ^ k + (U + ε / 2))
        (𝓝[<] 1) (𝓝 (U + ε / 2)) := by
      have hc : Continuous (fun x : ℝ ↦
          (1 - x) ^ 2 * ∑ k ∈ Finset.range N,
            (ProbabilityTheory.natInitialCount A (k + 1) : ℝ) * x ^ k + (U + ε / 2)) := by
        fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hev_x : ∀ᶠ x : ℝ in 𝓝[<] 1, (1 - x) * abelSubsetSeries A x ≤ U + 3 * ε / 4 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
        hlim_rhs.eventually (gt_mem_nhds (by linarith : U + ε / 2 < U + 3 * ε / 4))] with x hx hlt
      exact (h_upper x hx.1.le hx.2).trans hlt.le
    rw [upperAbelDensity_def]
    exact (Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le (𝓝[<] 1) (abelRatio_bounds_ev A).2)
      hev_x).trans_lt (by linarith)
  exact ⟨h1, h2, h3, h4, Dynamics.upperNaturalDensity_le_one A⟩

/-- Direct Karamata Laplace–Stieltjes proof of Sonnenschein's Tauberian direction: if
`HasAbelDensity A d`, then `ProbabilityTheory.HasAsymptoticDensity A d`. -/
theorem hasAsymptoticDensity_of_hasAbelDensity_via_karamata {A : Set ℕ} {d : ℝ}
    (h : HasAbelDensity A d) : ProbabilityTheory.HasAsymptoticDensity A d := by
  classical
  have hd0 : 0 ≤ d := ge_of_tendsto h (abelRatio_bounds_ev A).2
  let w : ℕ → ℝ := fun k ↦ A.indicator (fun _ ↦ (1 : ℝ)) k
  have hw (k : ℕ) : 0 ≤ w k := Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  let φ : ℕ → ℝ := fun k ↦ (k : ℝ) - 1
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have h_inv : ∃ ψ : ℝ → ℕ, (∀ x ≥ 0, ∀ k ≥ 1, k ≤ ψ x ↔ φ k ≤ x) ∧
      (∀ x ≥ 0, ∃ y > x, ∀ t ∈ Set.Ico x y, ψ t = ψ x) := by
    refine ⟨fun x ↦ ⌊x⌋₊ + 1, fun x hx k hk ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [φ]; constructor
      · intro h; have h1 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast h
        linarith [Nat.floor_le hx]
      · intro h
        have h1 : k - 1 ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hk, Nat.cast_one]; exact h)
        omega
    · refine ⟨(⌊x⌋₊ : ℝ) + 1, Nat.lt_floor_add_one x, fun t ht ↦ ?_⟩
      dsimp only; rw [(Nat.floor_eq_iff (hx.trans ht.1)).mpr ⟨(Nat.floor_le hx).trans ht.1, ht.2⟩]
  let B := PaperLib.MeasureTheory.stepDiracStieltjes w hw φ h_inv
  have hterm (σ : ℝ) (k : ℕ) : (if 1 ≤ k then w k * Real.exp (-σ * φ k) else 0) =
      Real.exp σ * ({j : ℕ | 1 ≤ j ∧ j ∈ A}).indicator (fun j : ℕ ↦ (Real.exp (-σ)) ^ j) k := by
    by_cases hk1 : 1 ≤ k
    · rw [ite_eq_left hk1]; dsimp only [w, φ]
      by_cases hkA : k ∈ A
      · rw [Set.indicator_of_mem hkA,
          Set.indicator_of_mem (⟨hk1, hkA⟩ : k ∈ {j : ℕ | 1 ≤ j ∧ j ∈ A}),
          one_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      · rw [Set.indicator_of_notMem hkA, Set.indicator_of_notMem (by simp [hkA]),
          zero_mul, mul_zero]
    · rw [ite_eq_right hk1, Set.indicator_of_notMem (by simp [hk1]), mul_zero]
  have hlap (σ : ℝ) (hσ : 0 < σ) := PaperLib.MeasureTheory.stepDiracStieltjes_laplace_eq w hw φ
    (fun _ hk ↦ sub_nonneg.mpr (by exact_mod_cast hk)) hφ_top h_inv
    (((summable_abelSubsetSeries A (by
      rw [abs_of_pos (Real.exp_pos (-σ))]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))).mul_left (Real.exp σ)).congr
      fun k ↦ (hterm σ k).symm)
  have h_exp_lim : Tendsto (fun σ : ℝ ↦ Real.exp (-σ)) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Continuous (fun σ : ℝ ↦ Real.exp (-σ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))
  have h_ratio_lim : Tendsto (fun σ : ℝ ↦ σ * Real.exp σ / (1 - Real.exp (-σ))) (𝓝[>] 0) (𝓝 1) := by
    have h_deriv : HasDerivAt (fun σ : ℝ ↦ 1 - Real.exp (-σ)) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub 1
    have h_slope : Tendsto (fun σ : ℝ ↦ (1 - Real.exp (-σ)) / σ) (𝓝[>] 0) (𝓝 1) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
      refine (h_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ _; simp [div_eq_inv_mul]
    have h_quot := (show Tendsto (fun σ : ℝ ↦ Real.exp σ) (𝓝[>] 0) (𝓝 1) by
      simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds).div h_slope
      one_ne_zero
    rw [div_one] at h_quot; refine h_quot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have h1e : 1 - Real.exp (-σ) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))).ne'
    dsimp only [Pi.div_apply]; field_simp [hσ.ne', h1e]
  have hlim : Tendsto (fun σ : ℝ ↦ σ ^ (1 : ℝ) * ∫ t in Set.Ici 0, Real.exp (-σ * t) ∂B.measure)
      (𝓝[>] 0) (𝓝 d) := by
    have hprod := h_ratio_lim.mul (h.comp h_exp_lim); rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    dsimp only [Function.comp_apply]
    have h1e : 1 - Real.exp (-σ) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))).ne'
    rw [Real.rpow_one, (hlap σ hσ).2, tsum_congr (hterm σ), tsum_mul_left,
      ← abelSubsetSeries_def]; field_simp [h1e]
  have hkar :=
    PaperLib.MeasureTheory.tendsto_stieltjes_div_rpow_of_tendsto_laplace B hd0 zero_lt_one
      (fun σ hσ ↦ (hlap σ hσ).1) hlim
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one] at hkar
  have hnat_lim : Tendsto (fun n : ℕ ↦ B (n : ℝ) / (n : ℝ)) atTop (𝓝 d) := by
    refine (hkar.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]; rw [Real.rpow_one]
  have hcnt_sum (m : ℕ) : (ProbabilityTheory.natInitialCount A (m + 1) : ℝ) =
      w 0 + ∑ k ∈ Finset.Icc 1 m, w k := by
    induction m with
    | zero =>
      simp only [zero_add, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
        ProbabilityTheory.natInitialCount_def, Finset.range_one, Finset.sum_singleton]
      dsimp only [w]; by_cases h0 : 0 ∈ A <;> simp [h0]
    | succ m ih =>
      rw [ProbabilityTheory.natInitialCount_def, Finset.sum_range_succ (n := m + 1),
        ← ProbabilityTheory.natInitialCount_def, Nat.cast_add, ih,
        show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hterm_m : ((A.indicator 1 (m + 1) : ℕ) : ℝ) = w (m + 1) := by
        dsimp only [w]; by_cases hmA : m + 1 ∈ A <;> simp [hmA]
      rw [hterm_m]; ring
  have hdiff : Tendsto (fun n : ℕ ↦ B (n : ℝ) / (n : ℝ) - ProbabilityTheory.natInitialDensity A n)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun n : ℕ ↦ (2 : ℝ) / n) atTop (𝓝 0) by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hψn : h_inv.choose (n : ℝ) = n + 1 := by
      have h1 := h_inv.choose_spec.1 (n : ℝ) (Nat.cast_nonneg n)
      refine le_antisymm ?_ ((h1 (n + 1) (by omega)).mpr (by dsimp only [φ]; push_cast; linarith))
      by_contra! hgt
      have hle := (h1 (n + 2) (by omega)).mp hgt
      have hlt : (n : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      dsimp only [φ] at hle; linarith
    have hBn : B (n : ℝ) = ∑ k ∈ Finset.Icc 1 (n + 1), w k := by
      dsimp only [B]
      rw [PaperLib.MeasureTheory.stepDiracStieltjes_apply, ite_eq_left (Nat.cast_nonneg n), hψn]
    have hsplit_B : ∑ k ∈ Finset.Icc 1 (n + 1), w k =
        (∑ k ∈ Finset.Icc 1 (n - 1), w k) + w n + w (n + 1) := by
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (insert n (Finset.Icc 1 (n - 1))) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]; ring
    have hcnt := Nat.sub_add_cancel hn ▸ hcnt_sum (n - 1)
    rw [Real.norm_eq_abs, ProbabilityTheory.natInitialDensity_def, ← sub_div, hBn, hsplit_B, hcnt,
      abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hw_le (k : ℕ) : w k ≤ 1 := by
      dsimp only [w]; rw [Set.indicator_apply]; split_ifs <;> norm_num
    rw [show (∑ k ∈ Finset.Icc 1 (n - 1), w k) + w n + w (n + 1) -
        (w 0 + ∑ k ∈ Finset.Icc 1 (n - 1), w k) = w n + w (n + 1) - w 0 by ring]
    exact abs_le.mpr ⟨by linarith [hw n, hw (n + 1), hw_le 0],
      by linarith [hw_le n, hw_le (n + 1), hw 0]⟩
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  simpa using hnat_lim.sub hdiff

/-- **Sonnenschein's Abel–asymptotic density equivalence**: `A : Set ℕ` has Abel density `d` if and
only if `A` has natural asymptotic density `d`. -/
theorem hasAbelDensity_iff_hasAsymptoticDensity {A : Set ℕ} {d : ℝ} :
    HasAbelDensity A d ↔ ProbabilityTheory.HasAsymptoticDensity A d := by
  refine ⟨hasAsymptoticDensity_of_hasAbelDensity_via_karamata, fun h ↦ ?_⟩
  obtain ⟨_, h2, h3, h4, _⟩ := asymptotic_abel_density_bounds A
  have hl : d ≤ lowerAbelDensity A := h.lowerAsymptoticDensity_eq ▸ h2
  have hu : upperAbelDensity A ≤ d := h.upperNaturalDensity_eq ▸ h4
  exact hasAbelDensity_iff_lower_eq_upper.mpr
    ⟨le_antisymm (h3.trans hu) hl, le_antisymm hu (hl.trans h3)⟩

end PaperLib.NumberTheory
