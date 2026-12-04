module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.Analysis.Asymptotics.PoincareScale
public import PaperLib.Analysis.Asymptotics.SectorCauchy

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Complex Sectorial Euler–Maclaurin Asymptotics

Building on `PaperLib.Analysis.Asymptotics.SectorCauchy`, this module proves Zagier's
all-orders shifted complex sectorial Euler–Maclaurin asymptotic expansion for every shift
$a \in \mathbb{R}$ and every order $N \in \mathbb{N}$ on open sectors
$\Sigma_{\pi / 2 - \delta}$, together with Poincaré expansion wrappers and concrete exponential
non-vacuity and sharpness witnesses.

## Main declarations

- **Shifted complex Euler–Maclaurin (`Asymptotics`)**: `summable_shifted_of_openSector_bound`,
  `tsum_shifted_eq_sector_euler_maclaurin`, `sector_euler_maclaurin_isBigO`,
  `sector_euler_maclaurin_isBigO_mul_right`, `sector_euler_maclaurin_hasPoincareExpansion`,
  `sector_euler_maclaurin_mul_hasPoincareExpansion`,
  `IsSectorRapidDecay.euler_maclaurin_isBigO`,
  `IsSectorRapidDecay.euler_maclaurin_hasAllOrdersPoincareExpansion`,
  `IsSectorRapidDecay.euler_maclaurin_mul_hasAllOrdersPoincareExpansion`.
- **Witnesses (`Asymptotics`)**: `isSectorRapidDecay_cexp_neg`, `exists_isSectorRapidDecay`,
  `not_isSectorRapidDecay_const_one`, `exists_not_isSectorRapidDecay`,
  `cexp_neg_div_one_sub_cexp_neg_isBigO`.
-/

@[expose] public section

open Set Metric Filter MeasureTheory intervalIntegral
open scoped Topology Nat BigOperators

namespace Asymptotics

/-! ### 1. Shifted Complex Sectorial Euler–Maclaurin Formula -/

section SectorEulerMaclaurin

/-- Summability of the shifted ray series $\sum_{m=0}^\infty f(z(m + a))$ for any $a \in \mathbb{R}$
and any $z \in \Sigma_\theta$, under a quadratic decay bound $\|f(w)\| \le C / (1 + \|w\|)^2$ on
$\Sigma_\theta$. -/
theorem summable_shifted_of_openSector_bound {θ : ℝ} {f : ℂ → ℂ}
    (hbound : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) (a : ℝ) :
    Summable (fun m : ℕ ↦ f (z * ((m : ℂ) + (a : ℂ)))) := by
  obtain ⟨C, hC⟩ := hbound
  set M : ℝ := max C 0
  have hz' := Complex.mem_openSector_iff.mp hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz'.1
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 - a)
  rw [← summable_nat_add_iff m₀]
  have hdom : Summable (fun m : ℕ ↦ (M / ‖z‖ ^ 2) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 2)) := by
    have hp : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      have hp0 := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      rw [← summable_nat_add_iff 1] at hp0
      simpa [one_div, Nat.cast_add, Nat.cast_one] using hp0
    exact hp.mul_left _
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  have hge1 : (m : ℝ) + 1 ≤ ((m + m₀ : ℕ) : ℝ) + a := by push_cast; linarith
  have hpos : 0 < ((m + m₀ : ℕ) : ℝ) + a := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    linarith
  have hcast :
      ((m + m₀ : ℕ) : ℂ) + (a : ℂ) = ((((m + m₀ : ℕ) : ℝ) + a : ℝ) : ℂ) := by
    push_cast; rfl
  have hmem : z * (((m + m₀ : ℕ) : ℂ) + (a : ℂ)) ∈ Complex.openSector θ := by
    rw [hcast]
    exact (Complex.mul_ofReal_mem_openSector_iff hpos).mpr hz
  have hnorm_arg :
      ‖z * (((m + m₀ : ℕ) : ℂ) + (a : ℂ))‖ =
        ‖z‖ * (((m + m₀ : ℕ) : ℝ) + a) := by
    rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hlb : ‖z‖ * ((m : ℝ) + 1) ≤ 1 + ‖z‖ * (((m + m₀ : ℕ) : ℝ) + a) := by
    have h1 : ‖z‖ * ((m : ℝ) + 1) ≤ ‖z‖ * (((m + m₀ : ℕ) : ℝ) + a) :=
      mul_le_mul_of_nonneg_left hge1 hzn.le
    linarith
  have hM0 : 0 ≤ M := le_max_right C 0
  calc ‖f (z * (((m + m₀ : ℕ) : ℂ) + (a : ℂ)))‖
      ≤ C / (1 + ‖z * (((m + m₀ : ℕ) : ℂ) + (a : ℂ))‖) ^ 2 := hC _ hmem
    _ ≤ M / (1 + ‖z‖ * (((m + m₀ : ℕ) : ℝ) + a)) ^ 2 := by
        rw [hnorm_arg]
        exact div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
    _ ≤ M / (‖z‖ * ((m : ℝ) + 1)) ^ 2 :=
        div_le_div_of_nonneg_left hM0 (sq_pos_of_pos (by positivity))
          (pow_le_pow_left₀ (by positivity) hlb 2)
    _ = (M / ‖z‖ ^ 2) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
        rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_inv]
        ring

private lemma bernoulliFun_add_one (n : ℕ) (x : ℝ) :
    bernoulliFun (n + 1) (x + 1) = bernoulliFun (n + 1) x + ((n + 1 : ℕ) : ℝ) * x ^ n := by
  have h := congr($(Polynomial.bernoulli_comp_one_add_X (n + 1)).aeval x)
  simp only [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X] at h
  have hlhs :
      bernoulliFun (n + 1) (x + 1) = (Polynomial.bernoulli (n + 1)).aeval (1 + x : ℝ) := by
    rw [add_comm x 1, bernoulliFun, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hrhs : bernoulliFun (n + 1) x = (Polynomial.bernoulli (n + 1)).aeval x := by
    rw [bernoulliFun, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hlhs, hrhs]; simpa [nsmul_eq_mul] using h

private lemma periodicBernoulli_sub_eq_of_mem_Ioo_init {a u : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (hu : u ∈ Ioo 0 a) (k : ℕ) :
    periodicBernoulli k (u - a) = bernoulliFun k (u + (1 - a)) := by
  have hmem : u - a ∈ Ico ((-1 : ℤ) : ℝ) ((-1 : ℤ) + 1) := by
    simp only [Int.cast_neg, Int.cast_one, neg_add_cancel, mem_Ico]
    exact ⟨by linarith [ha.2, hu.1], by linarith [hu.2]⟩
  rw [periodicBernoulli_eq_of_mem_Ico k hmem]; congr 1; simp; ring

private lemma periodicBernoulli_sub_eq_of_mem_Ioo_step (a : ℝ) (m : ℕ) {u : ℝ}
    (hu : u ∈ Ioo ((m : ℝ) + a) ((m : ℝ) + 1 + a)) (k : ℕ) :
    periodicBernoulli k (u - a) = bernoulliFun k (u - ((m : ℝ) + a)) := by
  have hmem : u - a ∈ Ico ((m : ℤ) : ℝ) ((m : ℤ) + 1) := by
    simp only [Int.cast_natCast, mem_Ico]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [periodicBernoulli_eq_of_mem_Ico k hmem]; congr 1; simp; ring

private lemma complex_chain_step_interval {D : ℕ → ℝ → ℂ} {r : ℕ} {α β c shift : ℝ}
    (hαβ : α ≤ β)
    (hpb : ∀ k u, u ∈ Ioo α β → periodicBernoulli k (u - shift) = bernoulliFun k (u - c))
    (hdr : ∀ u ∈ Icc α β, HasDerivAt (D r) (D (r + 1) u) u)
    (hcont : ContinuousOn (D (r + 1)) (Icc α β)) :
    (D r β * (bernoulliFun (r + 1) (β - c) : ℂ) -
        D r α * (bernoulliFun (r + 1) (α - c) : ℂ)) / (((r + 1).factorial : ℕ) : ℂ) =
      (1 / ((r.factorial : ℕ) : ℂ)) *
          (∫ u in α..β, (periodicBernoulli r (u - shift) : ℂ) * D r u) +
        (1 / (((r + 1).factorial : ℕ) : ℂ)) *
          (∫ u in α..β, (periodicBernoulli (r + 1) (u - shift) : ℂ) * D (r + 1) u) := by
  let g : ℝ → ℂ :=
    fun u ↦ ((bernoulliFun (r + 1) (u - c) / ((r + 1).factorial : ℝ) : ℝ) : ℂ) * D r u
  have hD_cont : ContinuousOn (D r) (Icc α β) :=
    fun u hu ↦ (hdr u hu).continuousAt.continuousWithinAt
  have hpoly_cont (j : ℕ) : Continuous (fun u : ℝ ↦ (bernoulliFun j (u - c) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_bernoulliFun j).comp (continuous_id.sub continuous_const))
  have hg_deriv : ∀ u ∈ uIcc α β, HasDerivAt g
      ((1 / ((r.factorial : ℕ) : ℂ)) * ((bernoulliFun r (u - c) : ℂ) * D r u) +
        (1 / (((r + 1).factorial : ℕ) : ℂ)) *
          ((bernoulliFun (r + 1) (u - c) : ℂ) * D (r + 1) u)) u := by
    rw [uIcc_of_le hαβ]; intro u hu
    have hbp_real : HasDerivAt
        (fun y : ℝ ↦ bernoulliFun (r + 1) (y - c) / ((r + 1).factorial : ℝ))
        ((((r + 1 : ℕ) : ℝ) * bernoulliFun r (u - c)) / ((r + 1).factorial : ℝ)) u := by
      simpa only [Function.comp_def, id_eq, mul_one, Nat.add_sub_cancel] using
        ((hasDerivAt_bernoulliFun (r + 1) (u - c)).comp u
          ((hasDerivAt_id u).sub_const c)).div_const ((r + 1).factorial : ℝ)
    convert hbp_real.ofReal_comp.mul (hdr u hu) using 1
    push_cast; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hrf : ((r.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_pos r).ne'
    field_simp
  have hint₁ : IntervalIntegrable
      (fun u ↦ (1 / ((r.factorial : ℕ) : ℂ)) * ((bernoulliFun r (u - c) : ℂ) * D r u))
      volume α β :=
    (continuousOn_const.mul ((hpoly_cont r).continuousOn.mul hD_cont)).intervalIntegrable_of_Icc
      hαβ
  have hint₂ : IntervalIntegrable
      (fun u ↦ (1 / (((r + 1).factorial : ℕ) : ℂ)) *
        ((bernoulliFun (r + 1) (u - c) : ℂ) * D (r + 1) u))
      volume α β :=
    (continuousOn_const.mul ((hpoly_cont (r + 1)).continuousOn.mul hcont)).intervalIntegrable_of_Icc
      hαβ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr_Ioo_of_le hαβ fun u hu ↦
      congrArg (· * D r u) (congrArg Complex.ofReal (hpb r u hu)).symm,
    intervalIntegral.integral_congr_Ioo_of_le hαβ fun u hu ↦
      congrArg (· * D (r + 1) u) (congrArg Complex.ofReal (hpb (r + 1) u hu)).symm] at hftc
  have hg_sub : g β - g α =
      (D r β * (bernoulliFun (r + 1) (β - c) : ℂ) -
        D r α * (bernoulliFun (r + 1) (α - c) : ℂ)) /
        (((r + 1).factorial : ℕ) : ℂ) := by
    simp only [g, Complex.ofReal_div, Complex.ofReal_natCast]; ring
  exact (hftc.trans hg_sub).symm

private lemma intervalIntegrable_periodicBernoulli_sub_mul {D : ℝ → ℂ} {a α β : ℝ}
    (hαβ : α ≤ β) (hD : ContinuousOn D (Icc α β)) (k : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (periodicBernoulli k (u - a) : ℂ) * D u) volume α β := by
  have hm1 : Measurable (fun u : ℝ ↦ (periodicBernoulli k (u - a) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_periodicBernoulli k).comp (measurable_id.sub_const a))
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (periodicBernoulli k (u - a) : ℂ) * D u)
      (volume.restrict (uIoc α β)) := hm1.aestronglyMeasurable.mul
    ((hD.mono (by rw [uIoc_of_le hαβ]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc)
  obtain ⟨B, hB⟩ := ((isCompact_Icc).image_of_continuousOn hD.norm).bddAbove
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (μ := volume) (a := α) (b := β)
    (c := bernoulliPolyBound k * max B 0)) hmeas ?_
  rw [uIoc_of_le hαβ]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
  rw [norm_mul]
  exact mul_le_mul
    (by rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_periodicBernoulli_le_bernoulliPolyBound k _)
    ((hB ⟨u, Ioc_subset_Icc_self hu, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
    (bernoulliPolyBound_nonneg k)

private lemma complex_chain_finite_euler_maclaurin_Ioc {D : ℕ → ℝ → ℂ} {N : ℕ} {a : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (K : ℕ)
    (hderiv :
      ∀ r < N + 1, ∀ u ∈ Icc (0 : ℝ) ((K : ℝ) + a), HasDerivAt (D r) (D (r + 1) u) u)
    (hcont : ContinuousOn (D (N + 1)) (Icc 0 ((K : ℝ) + a))) :
    ∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a) =
      (∫ u in (0 : ℝ)..((K : ℝ) + a), D 0 u) -
        ∑ n ∈ Finset.range (N + 1),
          ((bernoulliFun (n + 1) a : ℂ) * D n 0 +
            (-1 : ℂ) ^ n * (bernoulliFun (n + 1) 1 : ℂ) * D n ((K : ℝ) + a)) /
          (((n + 1).factorial : ℕ) : ℂ) +
        ((-1 : ℂ) ^ N / (((N + 1).factorial : ℕ) : ℂ)) *
          ∫ u in (0 : ℝ)..((K : ℝ) + a),
            (periodicBernoulli (N + 1) (u - a) : ℂ) * D (N + 1) u := by
  have hD_cont : ∀ r ≤ N + 1, ContinuousOn (D r) (Icc 0 ((K : ℝ) + a)) := fun r hr ↦ by
    rcases hr.eq_or_lt with rfl | hlt
    · exact hcont
    · exact fun u hu ↦ (hderiv r hlt u hu).continuousAt.continuousWithinAt
  have hsplit_int : ∀ r ≤ N + 1,
      ∫ u in (0 : ℝ)..((K : ℝ) + a), (periodicBernoulli r (u - a) : ℂ) * D r u =
        (∫ u in (0 : ℝ)..a, (periodicBernoulli r (u - a) : ℂ) * D r u) +
        ∑ m ∈ Finset.range K, ∫ u in ((m : ℝ) + a)..((m : ℝ) + 1 + a),
          (periodicBernoulli r (u - a) : ℂ) * D r u := fun r hr ↦ by
    have h0a := intervalIntegrable_periodicBernoulli_sub_mul (a := a) ha.1.le
      ((hD_cont r hr).mono (Icc_subset_Icc_right (by linarith [Nat.cast_nonneg (α := ℝ) K]))) r
    have haK := intervalIntegrable_periodicBernoulli_sub_mul (a := a)
      (by linarith [Nat.cast_nonneg (α := ℝ) K])
      ((hD_cont r hr).mono (Icc_subset_Icc_left ha.1.le)) r
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun m : ℕ ↦ (m : ℝ) + a) (n := K)
      (f := fun u ↦ (periodicBernoulli r (u - a) : ℂ) * D r u) (μ := volume) fun m hm ↦ by
        have hm1 : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hm
        have hsub : Icc ((m : ℝ) + a) ((m : ℝ) + 1 + a) ⊆ Icc 0 ((K : ℝ) + a) :=
          fun u hu ↦
            ⟨by linarith [ha.1, hu.1, Nat.cast_nonneg (α := ℝ) m], by linarith [hu.2]⟩
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
          intervalIntegrable_periodicBernoulli_sub_mul (a := a) (by linarith)
            ((hD_cont r hr).mono hsub) r
    have hsum' : ∫ u in a..((K : ℝ) + a), (periodicBernoulli r (u - a) : ℂ) * D r u =
        ∑ m ∈ Finset.range K, ∫ u in ((m : ℝ) + a)..((m : ℝ) + 1 + a),
          (periodicBernoulli r (u - a) : ℂ) * D r u := by
      rw [show ∫ u in a..((K : ℝ) + a), (periodicBernoulli r (u - a) : ℂ) * D r u =
        ∫ u in ((0 : ℕ) : ℝ) + a..((K : ℕ) : ℝ) + a,
          (periodicBernoulli r (u - a) : ℂ) * D r u by simp, ← hsum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show ((m + 1 : ℕ) : ℝ) + a = (m : ℝ) + 1 + a by push_cast; ring]
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a haK, hsum']
  have hstep_all : ∀ r < N + 1,
      ((-1 : ℂ) ^ r / (((r + 1).factorial : ℕ) : ℂ)) *
          ((∑ m ∈ Finset.range K, (D r ((m : ℝ) + 1 + a) * (bernoulliFun (r + 1) 1 : ℂ) -
                D r ((m : ℝ) + a) * (bernoulliFun (r + 1) 0 : ℂ))) +
            (D r a * (bernoulliFun (r + 1) 1 : ℂ) -
              D r 0 * (bernoulliFun (r + 1) (1 - a) : ℂ))) =
        ((-1 : ℂ) ^ r / ((r.factorial : ℕ) : ℂ)) *
            (∫ u in (0 : ℝ)..((K : ℝ) + a), (periodicBernoulli r (u - a) : ℂ) * D r u) -
          ((-1 : ℂ) ^ (r + 1) / (((r + 1).factorial : ℕ) : ℂ)) *
            (∫ u in (0 : ℝ)..((K : ℝ) + a),
              (periodicBernoulli (r + 1) (u - a) : ℂ) * D (r + 1) u) := fun r hr ↦ by
    have hinit := complex_chain_step_interval (D := D) (r := r) (α := 0) (β := a) (c := a - 1)
      (shift := a) ha.1.le (fun k u hu ↦ by
        rw [periodicBernoulli_sub_eq_of_mem_Ioo_init ha hu k,
          show u - (a - 1) = u + (1 - a) by ring])
      (fun u hu ↦ hderiv r hr u
        ⟨hu.1, hu.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) K])⟩)
      ((hD_cont (r + 1) (by omega)).mono
        (Icc_subset_Icc_right (by linarith [Nat.cast_nonneg (α := ℝ) K])))
    simp only [show a - (a - 1) = 1 by ring, show (0 : ℝ) - (a - 1) = 1 - a by ring] at hinit
    have hunit : ∀ m ∈ Finset.range K,
        (D r ((m : ℝ) + 1 + a) * (bernoulliFun (r + 1) 1 : ℂ) -
          D r ((m : ℝ) + a) * (bernoulliFun (r + 1) 0 : ℂ)) /
            (((r + 1).factorial : ℕ) : ℂ) =
          (1 / ((r.factorial : ℕ) : ℂ)) * (∫ u in ((m : ℝ) + a)..((m : ℝ) + 1 + a),
            (periodicBernoulli r (u - a) : ℂ) * D r u) +
            (1 / (((r + 1).factorial : ℕ) : ℂ)) *
              (∫ u in ((m : ℝ) + a)..((m : ℝ) + 1 + a),
                (periodicBernoulli (r + 1) (u - a) : ℂ) * D (r + 1) u) := fun m hm ↦ by
      have hmK : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
      have hsub : Icc ((m : ℝ) + a) ((m : ℝ) + 1 + a) ⊆ Icc 0 ((K : ℝ) + a) := fun u hu ↦
        ⟨by linarith [ha.1, hu.1, Nat.cast_nonneg (α := ℝ) m], by linarith [hu.2]⟩
      simpa [show (m : ℝ) + 1 + a - ((m : ℝ) + a) = 1 by ring, sub_self] using
        complex_chain_step_interval (D := D) (r := r) (α := (m : ℝ) + a)
          (β := (m : ℝ) + 1 + a) (c := (m : ℝ) + a) (shift := a) (by linarith)
          (fun k u hu ↦ periodicBernoulli_sub_eq_of_mem_Ioo_step a m hu k)
          (fun u hu ↦ hderiv r hr u (hsub hu)) ((hD_cont (r + 1) (by omega)).mono hsub)
    have hsum_step : (∑ m ∈ Finset.range K,
        (D r ((m : ℝ) + 1 + a) * (bernoulliFun (r + 1) 1 : ℂ) -
          D r ((m : ℝ) + a) * (bernoulliFun (r + 1) 0 : ℂ))) /
            (((r + 1).factorial : ℕ) : ℂ) +
        (D r a * (bernoulliFun (r + 1) 1 : ℂ) - D r 0 * (bernoulliFun (r + 1) (1 - a) : ℂ)) /
          (((r + 1).factorial : ℕ) : ℂ) =
        (1 / ((r.factorial : ℕ) : ℂ)) *
            (∫ u in (0 : ℝ)..((K : ℝ) + a), (periodicBernoulli r (u - a) : ℂ) * D r u) +
          (1 / (((r + 1).factorial : ℕ) : ℂ)) * (∫ u in (0 : ℝ)..((K : ℝ) + a),
            (periodicBernoulli (r + 1) (u - a) : ℂ) * D (r + 1) u) := by
      rw [Finset.sum_div, Finset.sum_congr rfl hunit, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hinit, hsplit_int r (by omega), hsplit_int (r + 1) (by omega)]; ring
    have hsign : (-1 : ℂ) ^ (r + 1) = -(-1 : ℂ) ^ r := by rw [pow_succ]; ring
    calc ((-1 : ℂ) ^ r / (((r + 1).factorial : ℕ) : ℂ)) * _
        = (-1 : ℂ) ^ r * ((∑ m ∈ Finset.range K,
            (D r ((m : ℝ) + 1 + a) * (bernoulliFun (r + 1) 1 : ℂ) -
              D r ((m : ℝ) + a) * (bernoulliFun (r + 1) 0 : ℂ))) /
                (((r + 1).factorial : ℕ) : ℂ) +
          (D r a * (bernoulliFun (r + 1) 1 : ℂ) - D r 0 * (bernoulliFun (r + 1) (1 - a) : ℂ)) /
            (((r + 1).factorial : ℕ) : ℂ)) := by ring
      _ = _ := by rw [hsum_step, hsign]; ring
  have htel_step : ∀ r < N + 1,
      (∑ m ∈ Finset.range K, (D r ((m : ℝ) + 1 + a) * (bernoulliFun (r + 1) 1 : ℂ) -
            D r ((m : ℝ) + a) * (bernoulliFun (r + 1) 0 : ℂ))) +
        (D r a * (bernoulliFun (r + 1) 1 : ℂ) - D r 0 * (bernoulliFun (r + 1) (1 - a) : ℂ)) =
      (if r = 0 then ∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a) else 0) +
        (D r ((K : ℝ) + a) * (bernoulliFun (r + 1) 1 : ℂ) -
          D r 0 * (bernoulliFun (r + 1) (1 - a) : ℂ)) := fun r _ ↦ by
    rcases r with _ | r'
    · simp only [↓reduceIte, zero_add]
      have h10 : (bernoulliFun 1 1 : ℂ) = 1 / 2 := by rw [bernoulliFun_one]; push_cast; norm_num
      have h00 : (bernoulliFun 1 0 : ℂ) = -(1 / 2) := by
        rw [bernoulliFun_one]; push_cast; norm_num
      have htel : ∑ m ∈ Finset.range K, (D 0 ((m : ℝ) + 1 + a) - D 0 ((m : ℝ) + a)) =
          D 0 ((K : ℝ) + a) - D 0 a := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
          Finset.sum_range_sub (fun m : ℕ ↦ D 0 ((m : ℝ) + a)) K
      have hsum_split : ∑ m ∈ Finset.range K,
            (D 0 ((m : ℝ) + 1 + a) * (bernoulliFun 1 1 : ℂ) -
              D 0 ((m : ℝ) + a) * (bernoulliFun 1 0 : ℂ)) =
          (1 / 2 : ℂ) * (D 0 ((K : ℝ) + a) - D 0 a) +
            ∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a) := by
        rw [h10, h00, ← htel, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum_split, h10]; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      rw [bernoulliFun_endpoints_eq_of_ne_one (by omega : r' + 2 ≠ 1)]
      have htel : ∑ m ∈ Finset.range K,
            (D (r' + 1) ((m : ℝ) + 1 + a) * (bernoulliFun (r' + 2) 0 : ℂ) -
              D (r' + 1) ((m : ℝ) + a) * (bernoulliFun (r' + 2) 0 : ℂ)) =
          (D (r' + 1) ((K : ℝ) + a) - D (r' + 1) a) * (bernoulliFun (r' + 2) 0 : ℂ) := by
        simp_rw [← sub_mul, ← Finset.sum_mul]; congr 1
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using
          Finset.sum_range_sub (fun m : ℕ ↦ D (r' + 1) ((m : ℝ) + a)) K
      rw [htel]; ring
  have hsum_id : ∀ M ≤ N + 1,
      (∑ r ∈ Finset.range M, ((-1 : ℂ) ^ r / (((r + 1).factorial : ℕ) : ℂ)) *
          ((if r = 0 then ∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a) else 0) +
            (D r ((K : ℝ) + a) * (bernoulliFun (r + 1) 1 : ℂ) -
              D r 0 * (bernoulliFun (r + 1) (1 - a) : ℂ)))) =
        (∫ u in (0 : ℝ)..((K : ℝ) + a), D 0 u) -
          ((-1 : ℂ) ^ M / ((M.factorial : ℕ) : ℂ)) *
            (∫ u in (0 : ℝ)..((K : ℝ) + a), (periodicBernoulli M (u - a) : ℂ) * D M u) := by
    intro M hMN
    induction M with
    | zero => simp
    | succ M' ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hs := hstep_all M' (by omega)
      rw [htel_step M' (by omega)] at hs; rw [hs]; ring
  have hfinal := hsum_id (N + 1) le_rfl
  have hsplit_lhs :
      ∑ r ∈ Finset.range (N + 1), ((-1 : ℂ) ^ r / (((r + 1).factorial : ℕ) : ℂ)) *
          ((if r = 0 then ∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a) else 0) +
            (D r ((K : ℝ) + a) * (bernoulliFun (r + 1) 1 : ℂ) -
              D r 0 * (bernoulliFun (r + 1) (1 - a) : ℂ))) =
        (∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a)) +
          ∑ n ∈ Finset.range (N + 1),
            ((bernoulliFun (n + 1) a : ℂ) * D n 0 +
              (-1 : ℂ) ^ n * (bernoulliFun (n + 1) 1 : ℂ) * D n ((K : ℝ) + a)) /
            (((n + 1).factorial : ℕ) : ℂ) := by
    have hsplit0 : ∑ r ∈ Finset.range (N + 1),
        ((-1 : ℂ) ^ r / (((r + 1).factorial : ℕ) : ℂ)) *
          (if r = 0 then ∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a) else 0) =
        ∑ m ∈ Finset.range K, D 0 ((m : ℝ) + a) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0; simp [hr0]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
    simp_rw [mul_add, Finset.sum_add_distrib]; rw [hsplit0]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hrefc : (bernoulliFun (n + 1) (1 - a) : ℂ) =
        (-1 : ℂ) ^ (n + 1) * (bernoulliFun (n + 1) a : ℂ) := by
      exact_mod_cast (bernoulliFun_eval_one_sub (k := n + 1) (x := a))
    rw [hrefc, pow_succ]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination
      (D n 0 * (bernoulliFun (n + 1) a : ℂ) / (((n + 1).factorial : ℕ) : ℂ)) * hsq
  rw [hsplit_lhs] at hfinal
  have hsignN : -((-1 : ℂ) ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ)) =
      (-1 : ℂ) ^ N / (((N + 1).factorial : ℕ) : ℂ) := by rw [pow_succ]; ring
  linear_combination hfinal + hsignN *
    (∫ u in (0 : ℝ)..((K : ℝ) + a), (periodicBernoulli (N + 1) (u - a) : ℂ) * D (N + 1) u)

private lemma differentiableOn_iteratedDeriv_of_differentiableOn {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih => simpa only [iteratedDeriv_succ'] using ih (hf.deriv hU)

private lemma norm_periodicBernoulli_mul_iteratedDeriv_le {θ : ℝ} {f : ℂ → ℂ} {k : ℕ}
    {C : ℝ}
    (hC : ∀ w ∈ Complex.openSector θ, ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (a : ℝ) {z : ℂ} (hz : z ∈ Complex.openSector θ) {u : ℝ} (hu : 0 < u) :
    ‖(periodicBernoulli k (u - a) : ℂ) * iteratedDeriv k f (z * (u : ℂ))‖ ≤
      (bernoulliPolyBound k * max C 0) * (1 / (1 + ‖z‖ * u) ^ 2) := by
  have h1 : ‖(periodicBernoulli k (u - a) : ℂ)‖ ≤ bernoulliPolyBound k := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_periodicBernoulli_le_bernoulliPolyBound k _
  have hnx : ‖z * (u : ℂ)‖ = ‖z‖ * u := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
  have h2 : ‖iteratedDeriv k f (z * (u : ℂ))‖ ≤ max C 0 / (1 + ‖z‖ * u) ^ 2 :=
    (hC _ ((Complex.mul_ofReal_mem_openSector_iff hu).mpr hz)).trans
      (by rw [hnx]; exact div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  rw [norm_mul]
  calc ‖(periodicBernoulli k (u - a) : ℂ)‖ * ‖iteratedDeriv k f (z * (u : ℂ))‖
      ≤ bernoulliPolyBound k * (max C 0 / (1 + ‖z‖ * u) ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (bernoulliPolyBound_nonneg _)
    _ = (bernoulliPolyBound k * max C 0) * (1 / (1 + ‖z‖ * u) ^ 2) := by ring

private lemma integrableOn_periodicBernoulli_mul_iteratedDeriv {θ : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hSU : Complex.openSector θ ⊆ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {k : ℕ} {C : ℝ}
    (hC : ∀ w ∈ Complex.openSector θ, ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (a : ℝ) {z : ℂ} (hz : z ∈ Complex.openSector θ) :
    IntegrableOn (fun u : ℝ ↦
      (periodicBernoulli k (u - a) : ℂ) * iteratedDeriv k f (z * (u : ℂ))) (Ioi 0) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1
  have hcont : ContinuousOn (fun u : ℝ ↦ iteratedDeriv k f (z * (u : ℂ))) (Ioi 0) :=
    (differentiableOn_iteratedDeriv_of_differentiableOn hU hf k).continuousOn.comp
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
      fun u hu ↦ hSU ((Complex.mul_ofReal_mem_openSector_iff hu).mpr hz)
  have hm1 : Measurable (fun u : ℝ ↦ (periodicBernoulli k (u - a) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_periodicBernoulli k).comp (measurable_id.sub_const a))
  refine ((Complex.integrableOn_Ioi_one_div_one_add_mul_sq hzn).const_mul
    (bernoulliPolyBound k * max C 0)).mono'
    (hm1.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  exact norm_periodicBernoulli_mul_iteratedDeriv_le hC a hz hu

private lemma norm_integral_periodicBernoulli_mul_iteratedDeriv_le {θ : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hSU : Complex.openSector θ ⊆ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {k : ℕ} {C : ℝ}
    (hC : ∀ w ∈ Complex.openSector θ, ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (a : ℝ) {z : ℂ} (hz : z ∈ Complex.openSector θ) :
    ‖∫ u in Ioi (0 : ℝ),
        (periodicBernoulli k (u - a) : ℂ) * iteratedDeriv k f (z * (u : ℂ))‖ ≤
      bernoulliPolyBound k * max C 0 * ‖z‖⁻¹ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1
  have hint := integrableOn_periodicBernoulli_mul_iteratedDeriv hU hSU hf hC a hz
  calc ‖∫ u in Ioi (0 : ℝ),
          (periodicBernoulli k (u - a) : ℂ) * iteratedDeriv k f (z * (u : ℂ))‖
      ≤ ∫ u in Ioi (0 : ℝ),
          ‖(periodicBernoulli k (u - a) : ℂ) * iteratedDeriv k f (z * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ),
          (bernoulliPolyBound k * max C 0) * (1 / (1 + ‖z‖ * u) ^ 2) := by
        refine setIntegral_mono_ae_restrict hint.norm
          ((Complex.integrableOn_Ioi_one_div_one_add_mul_sq hzn).const_mul _) ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        exact norm_periodicBernoulli_mul_iteratedDeriv_le hC a hz hu
    _ = (bernoulliPolyBound k * max C 0) * ‖z‖⁻¹ := by
        rw [MeasureTheory.integral_const_mul, Complex.integral_Ioi_one_div_one_add_mul_sq hzn]

/-- Exact infinite shifted Euler–Maclaurin formula on $(0, 1]$ for holomorphic functions on an
open neighborhood of $\{0\} \cup \Sigma_\theta$ ($\theta > 0$) with quadratic decay for
all derivatives up to order $N + 1$. -/
theorem tsum_shifted_eq_sector_euler_maclaurin {θ : ℝ} (hθ0 : 0 < θ)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U) (hSU : Complex.openSector θ ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {N : ℕ}
    (hbound : ∀ k ≤ N + 1, ∃ C : ℝ, ∀ w ∈ Complex.openSector θ,
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Complex.openSector θ) :
    (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) =
      (∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z -
        ∑ n ∈ Finset.range (N + 1),
          ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n +
        ((-1 : ℂ) ^ N * z ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ)) *
          ∫ u in Ioi (0 : ℝ),
            (periodicBernoulli (N + 1) (u - a) : ℂ) *
              iteratedDeriv (N + 1) f (z * (u : ℂ)) := by
  have hfS : DifferentiableOn ℂ f (Complex.openSector θ) := hf.mono hSU
  have hb0 : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
    simpa using hbound 0 (Nat.zero_le _)
  have hsum := summable_shifted_of_openSector_bound hb0 hz a
  have hint_f := Complex.integrableOn_Ioi_mul_of_openSector_bound hfS hb0 hz
  have hrot := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hfS hb0 hz
  obtain ⟨C_rem, hC_rem⟩ := hbound (N + 1) le_rfl
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1
  have hderiv_D : ∀ (r : ℕ) (u : ℝ), 0 ≤ u →
      HasDerivAt (fun t : ℝ ↦ z ^ r * iteratedDeriv r f (z * (t : ℂ)))
        (z ^ (r + 1) * iteratedDeriv (r + 1) f (z * (u : ℂ))) u := fun r u hu ↦ by
    have hmemU : z * (u : ℂ) ∈ U := by
      rcases hu.eq_or_lt with rfl | hupos
      · simpa using h0U
      · exact hSU ((Complex.mul_ofReal_mem_openSector_iff hupos).mpr hz)
    have hdiff_at := (differentiableOn_iteratedDeriv_of_differentiableOn hU hf r).differentiableAt
      (hU.mem_nhds hmemU)
    have hcomp' : HasDerivAt (fun t : ℝ ↦ iteratedDeriv r f (z * (t : ℂ)))
        (z * iteratedDeriv (r + 1) f (z * (u : ℂ))) u := by
      have hline : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z u := by
        simpa [Complex.real_smul, one_mul] using
          (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
      have h1 : HasDerivAt (fun t : ℝ ↦ iteratedDeriv r f (z * (t : ℂ)))
          (z • deriv (iteratedDeriv r f) (z * (u : ℂ))) u := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using
          hdiff_at.hasDerivAt.scomp u hline
      rw [iteratedDeriv_succ]
      simpa [smul_eq_mul] using h1
    convert hcomp'.const_mul (z ^ r) using 1; rw [pow_succ]; ring
  let D : ℕ → ℝ → ℂ := fun r u ↦ z ^ r * iteratedDeriv r f (z * (u : ℂ))
  have hrem_int := integrableOn_periodicBernoulli_mul_iteratedDeriv hU hSU hf hC_rem a hz
  have hfin : ∀ K : ℕ,
      ∑ m ∈ Finset.range K, f (z * ((m : ℂ) + (a : ℂ))) =
        (∫ u in (0 : ℝ)..((K : ℝ) + a), f (z * (u : ℂ))) -
          ∑ n ∈ Finset.range (N + 1),
            ((bernoulliFun (n + 1) a : ℂ) * (z ^ n * iteratedDeriv n f 0) +
              (-1 : ℂ) ^ n * (bernoulliFun (n + 1) 1 : ℂ) *
                (z ^ n * iteratedDeriv n f (z * (((K : ℝ) + a : ℝ) : ℂ)))) /
            (((n + 1).factorial : ℕ) : ℂ) +
          ((-1 : ℂ) ^ N * z ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ)) *
            ∫ u in (0 : ℝ)..((K : ℝ) + a),
              (periodicBernoulli (N + 1) (u - a) : ℂ) *
                iteratedDeriv (N + 1) f (z * (u : ℂ)) := fun K ↦ by
    have hc := complex_chain_finite_euler_maclaurin_Ioc (D := D) (N := N) ha K
      (fun r _ u hu ↦ hderiv_D r u hu.1)
      fun u hu ↦ (hderiv_D (N + 1) u hu.1).continuousAt.continuousWithinAt
    have hint_pull : ∫ u in (0 : ℝ)..((K : ℝ) + a),
          (periodicBernoulli (N + 1) (u - a) : ℂ) * D (N + 1) u =
        z ^ (N + 1) * ∫ u in (0 : ℝ)..((K : ℝ) + a),
          (periodicBernoulli (N + 1) (u - a) : ℂ) * iteratedDeriv (N + 1) f (z * (u : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [D]; ring
    simp only [show ∀ u, D 0 u = f (z * (u : ℂ)) from fun u ↦ by simp [D],
      show ∀ r, D r 0 = z ^ r * iteratedDeriv r f 0 from fun r ↦ by simp [D], hint_pull] at hc
    have hc' := hc; simp only [D, Complex.ofReal_add, Complex.ofReal_natCast] at hc'
    rw [hc',
      show z * ((K : ℂ) + (a : ℂ)) = z * (((K : ℝ) + a : ℝ) : ℂ) by push_cast; rfl]
    ring
  have hlim_bdry : ∀ n ∈ Finset.range (N + 1),
      Tendsto (fun K : ℕ ↦ iteratedDeriv n f (z * (((K : ℝ) + a : ℝ) : ℂ)))
        atTop (𝓝 0) :=
    fun n hn ↦ by
      obtain ⟨Cn, hCn⟩ := hbound n (by have := Finset.mem_range.mp hn; omega)
      refine squeeze_zero_norm'
        (a := fun K : ℕ ↦ max Cn 0 / (1 + ‖z‖ * ((K : ℝ) + a)) ^ 2) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hpos : 0 < (K : ℝ) + a := by
          linarith [ha.1, (by exact_mod_cast hK : (1 : ℝ) ≤ K)]
        have hnx : ‖z * (((K : ℝ) + a : ℝ) : ℂ)‖ = ‖z‖ * ((K : ℝ) + a) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact (hCn _ ((Complex.mul_ofReal_mem_openSector_iff hpos).mpr hz)).trans
          (by rw [hnx]; exact div_le_div_of_nonneg_right (le_max_left Cn 0) (sq_nonneg _))
      · have hinf := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop hzn
            (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)))
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hinf).const_mul (max Cn 0)
  have hlim_sum_bdry : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        ((bernoulliFun (n + 1) a : ℂ) * (z ^ n * iteratedDeriv n f 0) +
          (-1 : ℂ) ^ n * (bernoulliFun (n + 1) 1 : ℂ) *
            (z ^ n * iteratedDeriv n f (z * (((K : ℝ) + a : ℝ) : ℂ)))) /
        (((n + 1).factorial : ℕ) : ℂ))
      atTop (𝓝 (∑ n ∈ Finset.range (N + 1),
        ((bernoulliFun (n + 1) a : ℂ) * (z ^ n * iteratedDeriv n f 0) +
          (-1 : ℂ) ^ n * (bernoulliFun (n + 1) 1 : ℂ) * (z ^ n * 0)) /
        (((n + 1).factorial : ℕ) : ℂ))) :=
    tendsto_finsetSum _ fun n hn ↦
      (((tendsto_const_nhds.mul (hlim_bdry n hn)).const_mul _).const_add _).div_const _
  have heq := tendsto_nhds_unique (hsum.hasSum.tendsto_sum_nat.congr fun K ↦ hfin K)
    (((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 0) hint_f
      (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)).sub hlim_sum_bdry).add
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 0) hrem_int
        (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)).const_mul _))
  rw [hrot, ← div_eq_inv_mul] at heq
  refine heq.trans ?_; congr 2; exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma sector_euler_maclaurin_isBigO_Ioc {δ : ℝ} (hδ : δ < Real.pi / 2)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    (hSU : Complex.openSector (Real.pi / 2 - δ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {N : ℕ}
    (hbound : ∀ k ≤ N + 1, ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    (fun z : ℂ ↦ (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) -
        ((∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z - ∑ n ∈ Finset.range N,
          ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n))
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun z : ℂ ↦ z ^ N) := by
  obtain ⟨C_rem, hC_rem⟩ := hbound (N + 1) le_rfl
  set M_rem : ℝ := max C_rem 0
  refine IsBigO.of_bound
    (‖(bernoulliFun (N + 1) a : ℂ) * iteratedDeriv N f 0 /
        (((N + 1).factorial : ℕ) : ℂ)‖ +
      (bernoulliPolyBound (N + 1) * M_rem) / (((N + 1).factorial : ℕ) : ℝ)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hid := tsum_shifted_eq_sector_euler_maclaurin (by linarith) hU h0U hSU hf hbound ha hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1
  have hdiff :
      (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) -
          ((∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z -
            ∑ n ∈ Finset.range N, ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
              (((n + 1).factorial : ℕ) : ℂ)) * z ^ n) =
        -(((bernoulliFun (N + 1) a : ℂ) * iteratedDeriv N f 0 /
            (((N + 1).factorial : ℕ) : ℂ)) * z ^ N) +
          ((-1 : ℂ) ^ N * z ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ)) *
            ∫ u in Ioi (0 : ℝ), (periodicBernoulli (N + 1) (u - a) : ℂ) *
              iteratedDeriv (N + 1) f (z * (u : ℂ)) := by
    rw [hid, Finset.sum_range_succ]; ring
  rw [hdiff]
  have hnorm_int := norm_integral_periodicBernoulli_mul_iteratedDeriv_le hU hSU hf hC_rem a hz
  have h1 : ‖-(((bernoulliFun (N + 1) a : ℂ) * iteratedDeriv N f 0 /
      (((N + 1).factorial : ℕ) : ℂ)) * z ^ N)‖ =
      ‖(bernoulliFun (N + 1) a : ℂ) * iteratedDeriv N f 0 /
        (((N + 1).factorial : ℕ) : ℂ)‖ * ‖z ^ N‖ := by rw [norm_neg, norm_mul]
  have h2 : ‖((-1 : ℂ) ^ N * z ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ)) *
        ∫ u in Ioi (0 : ℝ), (periodicBernoulli (N + 1) (u - a) : ℂ) *
          iteratedDeriv (N + 1) f (z * (u : ℂ))‖ ≤
      ((bernoulliPolyBound (N + 1) * M_rem) / (((N + 1).factorial : ℕ) : ℝ)) * ‖z ^ N‖ := by
    have hcoeff : ‖(-1 : ℂ) ^ N * z ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ)‖ =
        ‖z‖ ^ (N + 1) / (((N + 1).factorial : ℕ) : ℝ) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_natCast]
    rw [norm_mul, hcoeff]
    calc (‖z‖ ^ (N + 1) / (((N + 1).factorial : ℕ) : ℝ)) * _
        ≤ (‖z‖ ^ (N + 1) / (((N + 1).factorial : ℕ) : ℝ)) *
            (bernoulliPolyBound (N + 1) * M_rem * ‖z‖⁻¹) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = ((bernoulliPolyBound (N + 1) * M_rem) /
            (((N + 1).factorial : ℕ) : ℝ)) * ‖z ^ N‖ := by
          rw [pow_succ, norm_pow]; field_simp [hzn.ne']
  exact (norm_add_le _ _).trans (by rw [h1]; nlinarith)

private lemma taylor_isBigO_at_zero {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (a : ℝ) (N : ℕ) :
    (fun z : ℂ ↦ f (z * (a : ℂ)) -
        ∑ n ∈ Finset.range N,
          ((iteratedDeriv n f 0 / (n.factorial : ℂ)) * (a : ℂ) ^ n) * z ^ n)
      =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ N) := by
  have hps := (hf.analyticOnNhd hU 0 h0U).hasFPowerSeriesAt
  have hc : Continuous (fun z : ℂ ↦ z * (a : ℂ)) := continuous_id.mul continuous_const
  have hscale : Tendsto (fun z : ℂ ↦ z * (a : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using hc.tendsto (0 : ℂ)
  have hpow_z :
      (fun z : ℂ ↦ ‖z * (a : ℂ)‖ ^ N) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ N) :=
    IsBigO.of_bound (|a| ^ N) (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) N), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, norm_pow, mul_comm])
  refine (((hps.isBigO_sub_partialSum_pow N).comp_tendsto hscale).trans hpow_z).congr_left
    fun z ↦ ?_
  simp only [Function.comp_def, zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [mul_pow]; ring

private lemma shifted_tsum_add_one {θ : ℝ} {f : ℂ → ℂ}
    (hbound : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) (a : ℝ) :
    (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) =
      f (z * (a : ℂ)) + ∑' m : ℕ, f (z * ((m : ℂ) + ((a + 1 : ℝ) : ℂ))) := by
  rw [(summable_shifted_of_openSector_bound hbound hz a).tsum_eq_zero_add]
  congr 1; · simp
  · refine tsum_congr fun m ↦ ?_; push_cast; ring_nf

private lemma shifted_sum_add_one {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (a : ℝ) (N : ℕ) :
    (fun z : ℂ ↦ f (z * (a : ℂ)) -
        ((∑ n ∈ Finset.range N, ((bernoulliFun (n + 1) (a + 1) : ℂ) * iteratedDeriv n f 0 /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n) -
          ∑ n ∈ Finset.range N, ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n))
      =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ N) := by
  refine (taylor_isBigO_at_zero hU h0U hf a N).congr_left fun z ↦ ?_
  rw [← Finset.sum_sub_distrib, sub_right_inj]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hb : (bernoulliFun (n + 1) (a + 1) : ℂ) =
      (bernoulliFun (n + 1) a : ℂ) + ((n + 1 : ℕ) : ℂ) * (a : ℂ) ^ n := by
    exact_mod_cast bernoulliFun_add_one n a
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hb, Nat.factorial_succ, Nat.cast_mul]; field_simp [hn1]; ring

/-- **Zagier's shifted complex sectorial Euler–Maclaurin asymptotic expansion** for every
$\delta < \pi / 2$, every shift $a \in \mathbb{R}$, and every order $N \in \mathbb{N}$:
if $f$ is holomorphic on an open neighborhood $U$ of $\{0\} \cup \Sigma_{\pi / 2 - \delta}$
with $\|f^{(k)}(w)\| \le C_k / (1 + \|w\|)^2$ on $\Sigma_{\pi / 2 - \delta}$ for all
$k \le N + 1$, then as $z \to 0$ in $\Sigma_{\pi / 2 - \delta}$,
$\sum_{m=0}^\infty f(z(m + a)) = z^{-1} \int_0^\infty f(x)\,dx -
\sum_{n=0}^{N-1} \frac{B_{n+1}(a) f^{(n)}(0)}{(n + 1)!}\,z^n + O(z^N)$. -/
theorem sector_euler_maclaurin_isBigO {δ : ℝ} (hδ : δ < Real.pi / 2)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    (hSU : Complex.openSector (Real.pi / 2 - δ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {N : ℕ}
    (hbound : ∀ k ≤ N + 1, ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (a : ℝ) :
    (fun z : ℂ ↦ (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) -
        ((∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z -
          ∑ n ∈ Finset.range N,
            ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
              (((n + 1).factorial : ℕ) : ℂ)) * z ^ n))
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun z : ℂ ↦ z ^ N) := by
  have hb0 : ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
      ‖f w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
    simpa using hbound 0 (Nat.zero_le _)
  let k : ℤ := ⌈a⌉ - 1
  let b : ℝ := a - (k : ℝ)
  have hb_mem : b ∈ Ioc (0 : ℝ) 1 := by
    have hk1 : (k : ℝ) < a := by dsimp [k]; push_cast; linarith [Int.ceil_lt_add_one a]
    have hk2 : a ≤ (k : ℝ) + 1 := by dsimp [k]; push_cast; linarith [Int.le_ceil a]
    exact ⟨by linarith, by linarith⟩
  have hbase := sector_euler_maclaurin_isBigO_Ioc hδ hU h0U hSU hf hbound hb_mem
  let P : ℝ → Prop := fun x ↦
    (fun z : ℂ ↦ (∑' j : ℕ, f (z * ((j : ℂ) + (x : ℂ)))) -
        ((∫ u in Ioi (0 : ℝ), f (u : ℂ)) / z -
          ∑ r ∈ Finset.range N,
            ((bernoulliFun (r + 1) x : ℂ) * iteratedDeriv r f 0 /
              (((r + 1).factorial : ℕ) : ℂ)) * z ^ r))
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun z : ℂ ↦ z ^ N)
  have hstep : ∀ x : ℝ, (P x → P (x + 1)) ∧ (P (x + 1) → P x) := fun x ↦ by
    have htay := (shifted_sum_add_one hU h0U hf x N).mono
      (nhdsWithin_le_nhds (s := Complex.openSector (Real.pi / 2 - δ)))
    refine ⟨fun hx ↦ (hx.sub htay).congr' ?_ EventuallyEq.rfl,
      fun hx1 ↦ (hx1.add htay).congr' ?_ EventuallyEq.rfl⟩ <;>
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [shifted_tsum_add_one hb0 hz x]; ring
  have hadd_nat : ∀ (n : ℕ) (x : ℝ), P x → P (x + (n : ℝ)) := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa [P] using hx
    | succ n ih =>
      intro x hx
      refine ((hstep (x + n)).1 (ih x hx)).congr_left fun z ↦ ?_
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.ofReal_add, Complex.ofReal_one]
  have hsub_nat : ∀ (n : ℕ) (x : ℝ), P x → P (x - (n : ℝ)) := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa [P] using hx
    | succ n ih =>
      intro x hx
      refine ((hstep (x - n - 1)).2 (by simpa [P, sub_add_cancel] using ih x hx)).congr_left
        fun z ↦ ?_
      rw [show (x - (n : ℝ) - 1 : ℝ) = x - ((n + 1 : ℕ) : ℝ) by push_cast; ring]
  rcases Int.eq_nat_or_neg k with ⟨n, hk_eq | hk_eq⟩
  · simpa only [P, show b + (n : ℝ) = a by dsimp [b]; rw [hk_eq]; push_cast; ring] using
      hadd_nat n b hbase
  · simpa only [P, show b - (n : ℝ) = a by dsimp [b]; rw [hk_eq]; push_cast; ring] using
      hsub_nat n b hbase

/-- Right-multiplication variant `((m : ℂ) + (a : ℂ)) * z` of
`sector_euler_maclaurin_isBigO`. -/
theorem sector_euler_maclaurin_isBigO_mul_right {δ : ℝ} (hδ : δ < Real.pi / 2)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    (hSU : Complex.openSector (Real.pi / 2 - δ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {N : ℕ}
    (hbound : ∀ k ≤ N + 1, ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (a : ℝ) :
    (fun z : ℂ ↦ (∑' m : ℕ, f (((m : ℂ) + (a : ℂ)) * z)) -
        ((∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z -
          ∑ n ∈ Finset.range N,
            ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
              (((n + 1).factorial : ℕ) : ℂ)) * z ^ n))
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun z : ℂ ↦ z ^ N) := by
  simpa only [mul_comm] using sector_euler_maclaurin_isBigO hδ hU h0U hSU hf hbound a

/-- Poincaré expansion form of `sector_euler_maclaurin_isBigO` along the power scale $z^n$
after subtracting the polar term $z^{-1} \int_0^\infty f(x)\,dx$. -/
theorem sector_euler_maclaurin_hasPoincareExpansion {δ : ℝ} (hδ : δ < Real.pi / 2)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    (hSU : Complex.openSector (Real.pi / 2 - δ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {N : ℕ}
    (hbound : ∀ k ≤ N + 1, ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (a : ℝ) :
    HasPoincareExpansion (𝓝[Complex.openSector (Real.pi / 2 - δ)] 0) (fun n (z : ℂ) ↦ z ^ n)
      (fun z ↦ (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) -
        (∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z)
      (fun n ↦ -((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
        (((n + 1).factorial : ℕ) : ℂ))) N := by
  rw [hasPoincareExpansion_iff]
  refine (sector_euler_maclaurin_isBigO hδ hU h0U hSU hf hbound a).congr_left fun z ↦ ?_
  have hsum : ∑ n ∈ Finset.range N, z ^ n • -((bernoulliFun (n + 1) a : ℂ) *
        iteratedDeriv n f 0 / (((n + 1).factorial : ℕ) : ℂ)) =
      -(∑ n ∈ Finset.range N, ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
        (((n + 1).factorial : ℕ) : ℂ)) * z ^ n) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul]; ring
  rw [hsum]; ring

/-- Poincaré expansion form of `sector_euler_maclaurin_isBigO` for the regularized product
$z \sum_{m=0}^\infty f(z(m + a))$ along the power scale $z^n$. -/
theorem sector_euler_maclaurin_mul_hasPoincareExpansion {δ : ℝ} (hδ : δ < Real.pi / 2)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    (hSU : Complex.openSector (Real.pi / 2 - δ) ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {N : ℕ}
    (hbound : ∀ k ≤ N + 2, ∃ C : ℝ, ∀ w ∈ Complex.openSector (Real.pi / 2 - δ),
      ‖iteratedDeriv k f w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (a : ℝ) :
    HasPoincareExpansion (𝓝[Complex.openSector (Real.pi / 2 - δ)] 0) (fun n (z : ℂ) ↦ z ^ n)
      (fun z ↦ z * ∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ))))
      (fun n ↦ match n with
        | 0 => ∫ x in Ioi (0 : ℝ), f (x : ℂ)
        | k + 1 => -((bernoulliFun (k + 1) a : ℂ) * iteratedDeriv k f 0 /
            (((k + 1).factorial : ℕ) : ℂ))) N := by
  rw [hasPoincareExpansion_iff]
  rcases N with _ | N'
  · have hmul := (isBigO_refl (fun z : ℂ ↦ z) _).mul
      (sector_euler_maclaurin_isBigO hδ hU h0U hSU hf
        (fun k hk ↦ hbound k (by omega)) a (N := 1))
    have hpow2 : (fun z : ℂ ↦ z * z ^ 1) =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0]
        (fun z : ℂ ↦ z ^ 0) :=
      ((isLittleO_pow_pow (𝕜 := ℂ) (by norm_num : 0 < 2)).isBigO.mono
        nhdsWithin_le_nhds).congr_left fun z ↦ by ring
    have hz0_o : (fun z : ℂ ↦ z) =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0]
        (fun z : ℂ ↦ z ^ 0) :=
      ((isLittleO_pow_pow (𝕜 := ℂ) (by norm_num : 0 < 1)).isBigO.mono
        nhdsWithin_le_nhds).congr_left fun z ↦ by simp
    have hterm : (fun z : ℂ ↦ z * ((bernoulliFun 1 a : ℂ) * f 0) -
          ∫ x in Ioi (0 : ℝ), f (x : ℂ))
        =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun z : ℂ ↦ z ^ 0) :=
      ((hz0_o.const_mul_left ((bernoulliFun 1 a : ℂ) * f 0)).congr_left
        fun z ↦ by ring).sub
        (IsBigO.of_bound ‖∫ x in Ioi (0 : ℝ), f (x : ℂ)‖ (Filter.Eventually.of_forall
          fun z ↦ by simp))
    refine ((hmul.trans hpow2).sub hterm).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
    have hsum1 : ∑ n ∈ Finset.range 1, ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
        (((n + 1).factorial : ℕ) : ℂ)) * z ^ n = (bernoulliFun 1 a : ℂ) * f 0 := by simp
    have hsum0 : (∑ k ∈ Finset.range 0, z ^ k • match k with
          | 0 => ∫ x in Ioi (0 : ℝ), f (x : ℂ)
          | j + 1 => -((bernoulliFun (j + 1) a : ℂ) * iteratedDeriv j f 0 /
              (((j + 1).factorial : ℕ) : ℂ))) = (0 : ℂ) := Finset.sum_empty
    rw [hsum1, hsum0, sub_zero, mul_sub, mul_sub, mul_div_cancel₀ _ hz0]; ring
  · have hmul := (isBigO_refl (fun z : ℂ ↦ z) _).mul
      (sector_euler_maclaurin_isBigO hδ hU h0U hSU hf (fun k hk ↦ hbound k (by omega)) a
        (N := N'))
    refine hmul.congr' ?_ (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [pow_succ'])
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
    rw [Finset.sum_range_succ', smul_eq_mul, pow_zero, one_mul]
    have hsum_eq : ∑ k ∈ Finset.range N', z ^ (k + 1) • -((bernoulliFun (k + 1) a : ℂ) *
            iteratedDeriv k f 0 / (((k + 1).factorial : ℕ) : ℂ)) =
        -(z * ∑ n ∈ Finset.range N', ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
            (((n + 1).factorial : ℕ) : ℂ)) * z ^ n) := by
      have hterm_eq : ∀ k ∈ Finset.range N', z ^ (k + 1) • -((bernoulliFun (k + 1) a : ℂ) *
              iteratedDeriv k f 0 / (((k + 1).factorial : ℕ) : ℂ)) =
          -(z * (((bernoulliFun (k + 1) a : ℂ) * iteratedDeriv k f 0 /
            (((k + 1).factorial : ℕ) : ℂ)) * z ^ k)) :=
        fun k _ ↦ by rw [smul_eq_mul, pow_succ']; ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib, Finset.mul_sum]
    dsimp only; rw [hsum_eq, mul_sub, mul_sub, mul_div_cancel₀ _ hz0]; ring

/-- All-orders sectorial Euler–Maclaurin big-$O$ expansion for `IsSectorRapidDecay δ f`. -/
theorem IsSectorRapidDecay.euler_maclaurin_isBigO {δ : ℝ} (hδ : δ < Real.pi / 2)
    {f : ℂ → ℂ} (hf : IsSectorRapidDecay δ f) (a : ℝ) (N : ℕ) :
    (fun z : ℂ ↦ (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) -
        ((∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z -
          ∑ n ∈ Finset.range N,
            ((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
              (((n + 1).factorial : ℕ) : ℂ)) * z ^ n))
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun z : ℂ ↦ z ^ N) :=
  let ⟨_, hUo, h0U, hSU, hfU⟩ := hf.1
  sector_euler_maclaurin_isBigO hδ hUo h0U hSU hfU (fun k _ ↦ hf.2 k) a

/-- All-orders Poincaré expansion for `IsSectorRapidDecay δ f` after subtracting the polar
term. -/
theorem IsSectorRapidDecay.euler_maclaurin_hasAllOrdersPoincareExpansion {δ : ℝ}
    (hδ : δ < Real.pi / 2) {f : ℂ → ℂ} (hf : IsSectorRapidDecay δ f) (a : ℝ) :
    HasAllOrdersPoincareExpansion (𝓝[Complex.openSector (Real.pi / 2 - δ)] 0)
      (fun n (z : ℂ) ↦ z ^ n)
      (fun z ↦ (∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ)))) -
        (∫ x in Ioi (0 : ℝ), f (x : ℂ)) / z)
      (fun n ↦ -((bernoulliFun (n + 1) a : ℂ) * iteratedDeriv n f 0 /
        (((n + 1).factorial : ℕ) : ℂ))) :=
  fun _ ↦ let ⟨_, hUo, h0U, hSU, hfU⟩ := hf.1
  sector_euler_maclaurin_hasPoincareExpansion hδ hUo h0U hSU hfU (fun k _ ↦ hf.2 k) a

/-- All-orders Poincaré expansion for $z \sum_{m=0}^\infty f(z(m + a))$ under
`IsSectorRapidDecay δ f`. -/
theorem IsSectorRapidDecay.euler_maclaurin_mul_hasAllOrdersPoincareExpansion {δ : ℝ}
    (hδ : δ < Real.pi / 2) {f : ℂ → ℂ} (hf : IsSectorRapidDecay δ f) (a : ℝ) :
    HasAllOrdersPoincareExpansion (𝓝[Complex.openSector (Real.pi / 2 - δ)] 0)
      (fun n (z : ℂ) ↦ z ^ n) (fun z ↦ z * ∑' m : ℕ, f (z * ((m : ℂ) + (a : ℂ))))
      (fun n ↦ match n with
        | 0 => ∫ x in Ioi (0 : ℝ), f (x : ℂ)
        | k + 1 => -((bernoulliFun (k + 1) a : ℂ) * iteratedDeriv k f 0 /
            (((k + 1).factorial : ℕ) : ℂ))) :=
  fun _ ↦ let ⟨_, hUo, h0U, hSU, hfU⟩ := hf.1
  sector_euler_maclaurin_mul_hasPoincareExpansion hδ hUo h0U hSU hfU (fun k _ ↦ hf.2 k) a

end SectorEulerMaclaurin

/-! ### 2. Concrete Exponential Witness and Sharpness Counterexample -/

section Witnesses

/-- The exponential function $w \mapsto e^{-w}$ satisfies `IsSectorRapidDecay δ` for every
$0 < \delta < \pi / 2$. -/
theorem isSectorRapidDecay_cexp_neg {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    IsSectorRapidDecay δ (fun w : ℂ ↦ Complex.exp (-w)) := by
  refine isSectorRapidDecay_of_closedBall_exp_re_bound hδ0 hδ zero_lt_one isOpen_univ
    (fun _ _ ↦ subset_univ _)
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
    ⟨1, 1, zero_lt_one, fun w _ _ ↦ ?_⟩
  rw [Complex.norm_exp, Complex.neg_re, one_mul, neg_mul, one_mul]

/-- Non-vacuity witness for `IsSectorRapidDecay` on any open sector with $0 < \delta < \pi / 2$. -/
theorem exists_isSectorRapidDecay {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    ∃ f : ℂ → ℂ, IsSectorRapidDecay δ f :=
  ⟨fun w ↦ Complex.exp (-w), isSectorRapidDecay_cexp_neg hδ0 hδ⟩

/-- Sharpness witness: the constant function $w \mapsto 1$ does not satisfy
`IsSectorRapidDecay δ` for any $\delta < \pi / 2$. -/
theorem not_isSectorRapidDecay_const_one {δ : ℝ} (hδ : δ < Real.pi / 2) :
    ¬ IsSectorRapidDecay δ (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro h; obtain ⟨C, hC⟩ := h.2 0
  set r : ℝ := max C 0 + 1
  have hr : 0 < r := by positivity
  have hb := hC (r : ℂ) (Complex.ofReal_mem_openSector hr (by linarith))
  simp only [iteratedDeriv_zero, norm_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at hb
  rw [le_div_iff₀ (sq_pos_of_pos (by positivity))] at hb
  have hr1 : C < r := by dsimp [r]; linarith [le_max_left C 0]
  nlinarith

/-- Non-tautology witness for `IsSectorRapidDecay` on any open sector with $\delta < \pi / 2$. -/
theorem exists_not_isSectorRapidDecay {δ : ℝ} (hδ : δ < Real.pi / 2) :
    ∃ f : ℂ → ℂ, ¬ IsSectorRapidDecay δ f :=
  ⟨fun _ ↦ 1, not_isSectorRapidDecay_const_one hδ⟩

/-- Concrete instantiation of Zagier's complex Euler–Maclaurin formula on $f(w) = e^{-w}$ with
$a = 1$ and $N = 2$:
$\sum_{m=0}^\infty e^{-(m + 1) z} = z^{-1} - \frac{1}{2} + \frac{z}{12} + O(z^2)$ as
$z \to 0$ in $\Sigma_{\pi / 2 - \delta}$ ($0 < \delta < \pi / 2$). -/
theorem cexp_neg_div_one_sub_cexp_neg_isBigO {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    (fun z : ℂ ↦ (∑' m : ℕ, Complex.exp (-(z * ((m : ℂ) + 1)))) -
        (z⁻¹ - (1 / 2 : ℂ) + (1 / 12 : ℂ) * z))
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun z : ℂ ↦ z ^ 2) := by
  have h := (isSectorRapidDecay_cexp_neg hδ0 hδ).euler_maclaurin_isBigO hδ 1 2
  have hint : ∫ x in Ioi (0 : ℝ), Complex.exp (-(x : ℂ)) = 1 := by
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x :=
      fun x _ ↦ (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
    have ht : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).neg
    have hr : ∫ x in Ioi (0 : ℝ), Real.exp (-x) = 1 := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
        (integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ ↦ (Real.exp_pos _).le) ht) ht]; simp
    have hcast :
        (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) = fun x : ℝ ↦ (Real.exp (-x) : ℂ) := by
      ext x; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rw [hcast, integral_complex_ofReal, hr, Complex.ofReal_one]
  have hd1 : iteratedDeriv 1 (fun w : ℂ ↦ Complex.exp (-w)) 0 = -1 := by
    have hderiv : deriv (fun w : ℂ ↦ Complex.exp (-w)) = fun w ↦ -Complex.exp (-w) := by
      ext w; exact ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).deriv.trans (by simp)
    rw [iteratedDeriv_one, hderiv]; simp
  have hb1 : bernoulliFun 1 1 = 1 / 2 := by rw [bernoulliFun_one]; norm_num
  have hb2 : bernoulliFun 2 1 = 1 / 6 := by rw [bernoulliFun_two]; norm_num
  refine h.congr_left fun z ↦ ?_
  simp only [Complex.ofReal_one, hint, one_div, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, iteratedDeriv_zero, Complex.exp_zero, neg_zero, hd1, hb1, hb2,
    pow_zero, pow_one, Nat.factorial_one, Nat.cast_one]
  norm_num [Nat.factorial_two]; ring

end Witnesses

end Asymptotics
