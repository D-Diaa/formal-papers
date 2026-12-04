module

public import PaperLib.Analysis.SpecialFunctions.CyclotomicHurwitzZeta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.SeriesSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Extended Trigonometric and Generalized Digamma Functions

This module develops the generalized digamma function $\psi_x(s)$ and the extended trigonometric
function $\mathcal{T}_x(s)$ on $\mathbb{C}$, building on `Complex.cyclotomicHurwitzZeta`:
1. `Complex.genDigammaPartial`, `Complex.genDigamma`, `Complex.extendedTrigPartial`, and
   `Complex.extendedTrig`: convergence, analyticity on $\mathbb{C} \setminus \mathbb{Z}$, and
   quasi-periodicity $\mathcal{T}_x(s - n) = x^n \mathcal{T}_x(s)$ ($n \in \mathbb{Z}$).
2. `Complex.extendedTrig_exp_I_mul`, `Complex.extendedTrig_exp_I_mul_eq_cot`, and
   `Complex.exists_norm_extendedTrig_sub_le`: cosecant/cotangent evaluations for $x = e^{i\theta}$
   ($0 < \theta < 2\pi$) via `TauCeti.Contour.halfIntSquareBoundary` contour integration, and
   uniform exponential vertical decay $\|\mathcal{T}_x(s - a)\| \le C e^{-\delta |\mathrm{Im}\,s|}$.
3. `Complex.hasSum_extendedTrig_laurent`, `Complex.analyticAt_extendedTrig_sub_pole`,
   `Complex.residue_extendedTrig_sub_mul`, and `Complex.hasSum_extendedTrig_sub_taylor`: Laurent
   expansion at $n \in \mathbb{Z}$, simple-pole residue $x^{-n}$ at $n + a$, Taylor expansion
   around $-n$ ($n \in \mathbb{N}$), and the benchmark value $\mathcal{T}_{-1}(-1/2) = -\pi$.
-/

public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open scoped Interval

namespace Complex

private lemma iteratedDeriv_cyclotomicHurwitzZeta_neg {x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1)
    {a : ℂ} (ha : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + (-a) ≠ 0) (m : ℕ) :
    iteratedDeriv m (fun w : ℂ ↦ cyclotomicHurwitzZeta 1 x (-w)) a =
      (m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x (-a) := by
  rw [iteratedDeriv_comp_neg, smul_eq_mul,
    iteratedDeriv_cyclotomicHurwitzZeta le_rfl hx (by simp [hx1]) ha m]
  simp only [Nat.add_sub_cancel, tsub_self, Nat.factorial_zero, Nat.cast_one, div_one, add_comm 1 m]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m), one_mul]

/-! ### Generalized digamma and extended trigonometric functions -/

/-- Partial sum $\sum_{k=0}^{K-1} \frac{x^k}{k + s}$ of the generalized digamma function. -/
@[expose]
def genDigammaPartial (s x : ℂ) (K : ℕ) : ℂ :=
  ∑ k ∈ Finset.range K, x ^ k / (k + s)

/-- Definitional unfolding of `Complex.genDigammaPartial`. -/
theorem genDigammaPartial_def (s x : ℂ) (K : ℕ) :
    genDigammaPartial s x K = ∑ k ∈ Finset.range K, x ^ k / (k + s) := rfl

/-- At $K = 0$, `genDigammaPartial` vanishes. -/
@[simp, grind =]
theorem genDigammaPartial_zero (s x : ℂ) : genDigammaPartial s x 0 = 0 := by
  simp [genDigammaPartial_def]

/-- Inductive step for `genDigammaPartial`. -/
@[simp, grind =]
theorem genDigammaPartial_succ (s x : ℂ) (K : ℕ) :
    genDigammaPartial s x (K + 1) = genDigammaPartial s x K + x ^ K / (K + s) := by
  rw [genDigammaPartial_def, genDigammaPartial_def, Finset.sum_range_succ]

private lemma genDigammaPartial_succ_eq (s x : ℂ) (K : ℕ) :
    genDigammaPartial s x (K + 1) = s⁻¹ + cyclotomicHurwitzZetaPartial 1 x s K := by
  rw [genDigammaPartial_def, Finset.sum_range_succ', cyclotomicHurwitzZetaPartial_eq_sum_range,
    add_comm]
  congr 1
  · simp [one_div]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; rw [pow_one]

/-- Generalized digamma function
$\psi_x(s) = \lim_{K \to \infty} \sum_{k=0}^{K-1} \frac{x^k}{k + s}$. -/
@[expose]
def genDigamma (s x : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (genDigammaPartial s x)

/-- Definitional unfolding of `Complex.genDigamma`. -/
theorem genDigamma_def (s x : ℂ) :
    genDigamma s x = Filter.limUnder Filter.atTop (genDigammaPartial s x) := rfl

/-- Relation $\psi_x(s) = s^{-1} + \zeta_{\mathrm{cyc}}(1, x, s)$ for `‖x‖ ≤ 1`, `x ≠ 1`, and
`∀ k : ℕ, s + k ≠ 0`. -/
theorem genDigamma_eq_inv_add_cyclotomicHurwitzZeta {s x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1)
    (hs : ∀ k : ℕ, s + k ≠ 0) :
    genDigamma s x = s⁻¹ + cyclotomicHurwitzZeta 1 x s := by
  have hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + s ≠ 0 := fun n _ ↦ by rw [add_comm]; exact hs n
  have hlim : Tendsto (genDigammaPartial s x) atTop
      (𝓝 (s⁻¹ + cyclotomicHurwitzZeta 1 x s)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [genDigammaPartial_succ_eq] using
      (tendsto_cyclotomicHurwitzZetaPartial le_rfl hx (by simp [hx1]) hb).const_add s⁻¹
  rw [genDigamma_def]
  exact hlim.limUnder_eq

/-- Convergence of `genDigammaPartial s x K` to `genDigamma s x` for `‖x‖ ≤ 1`, `x ≠ 1`, and
`∀ k : ℕ, s + k ≠ 0`. -/
theorem tendsto_genDigammaPartial {s x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1)
    (hs : ∀ k : ℕ, s + k ≠ 0) :
    Tendsto (genDigammaPartial s x) atTop (𝓝 (genDigamma s x)) := by
  rw [genDigamma_eq_inv_add_cyclotomicHurwitzZeta hx hx1 hs, ← tendsto_add_atTop_iff_nat 1]
  have hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + s ≠ 0 := fun n _ ↦ by rw [add_comm]; exact hs n
  simpa only [genDigammaPartial_succ_eq] using
    (tendsto_cyclotomicHurwitzZetaPartial le_rfl hx (by simp [hx1]) hb).const_add s⁻¹

/-- Analyticity of `s ↦ genDigamma s x` away from nonpositive integers. -/
theorem analyticAt_genDigamma {s x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1)
    (hs : ∀ k : ℕ, s + k ≠ 0) :
    AnalyticAt ℂ (fun w ↦ genDigamma w x) s := by
  have hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + s ≠ 0 := fun n _ ↦ by rw [add_comm]; exact hs n
  have hana : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹ + cyclotomicHurwitzZeta 1 x w) s :=
    (analyticAt_id.inv (by simpa using hs 0)).add
      (analyticAt_cyclotomicHurwitzZeta le_rfl hx (by simp [hx1]) hb)
  refine hana.congr ?_
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_disjoint_neg_nat hb
  filter_upwards [Metric.ball_mem_nhds s (lt_min hr (norm_pos_iff.mpr (by simpa using hs 0)))]
    with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hw_nat : ∀ k : ℕ, w + k ≠ 0 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have htri := norm_sub_norm_le s (s - w); rw [sub_sub_cancel, norm_sub_rev] at htri
      simpa using norm_pos_iff.mp (by linarith [hw.trans_le (min_le_right _ _)])
    · rw [add_comm]
      exact hsub w (mem_closedBall_iff_norm.mpr (hw.le.trans (min_le_left _ _))) k hk
  exact (genDigamma_eq_inv_add_cyclotomicHurwitzZeta hx hx1 hw_nat).symm

/-- Partial sum $\mathcal{T}_x^{(K)}(s) = \psi_x^{(K)}(s) - \psi_{x^{-1}}^{(K)}(-s) - s^{-1}$
of the extended trigonometric function. -/
@[expose]
def extendedTrigPartial (s x : ℂ) (K : ℕ) : ℂ :=
  genDigammaPartial s x K - genDigammaPartial (-s) x⁻¹ K - s⁻¹

/-- Definitional unfolding of `Complex.extendedTrigPartial`. -/
theorem extendedTrigPartial_def (s x : ℂ) (K : ℕ) :
    extendedTrigPartial s x K =
      genDigammaPartial s x K - genDigammaPartial (-s) x⁻¹ K - s⁻¹ := rfl

/-- At $K = 0$, `extendedTrigPartial` equals `-s⁻¹`. -/
@[simp, grind =]
theorem extendedTrigPartial_zero (s x : ℂ) : extendedTrigPartial s x 0 = -s⁻¹ := by
  simp [extendedTrigPartial_def]

private lemma extendedTrigPartial_succ_eq_sum_Icc (s x : ℂ) (K : ℕ) :
    extendedTrigPartial s x (K + 1) =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), x ^ n / (s + n) := by
  induction K with
  | zero => simp [extendedTrigPartial_def, genDigammaPartial_def]
  | succ K ih =>
    have hsplit : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert ((K + 1 : ℕ) : ℤ) (insert (-((K + 1 : ℕ) : ℤ))
          (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih]
    simp only [extendedTrigPartial_def, genDigammaPartial_succ]
    rw [zpow_natCast, zpow_neg, zpow_natCast, inv_pow, Int.cast_natCast, Int.cast_neg,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [show (K : ℂ) + 1 + s = s + ((K : ℂ) + 1) by ring,
      show (K : ℂ) + 1 + -s = -(s + -((K : ℂ) + 1)) by ring, div_neg]
    ring

/-- Extended trigonometric function
$\mathcal{T}_x(s) = \lim_{K \to \infty} (\psi_x^{(K)}(s) - \psi_{x^{-1}}^{(K)}(-s) - s^{-1})
= \lim_{N \to \infty} \sum_{n=-N}^N \frac{x^n}{s + n}$. -/
@[expose]
def extendedTrig (s x : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (extendedTrigPartial s x)

/-- Definitional unfolding of `Complex.extendedTrig`. -/
theorem extendedTrig_def (s x : ℂ) :
    extendedTrig s x = Filter.limUnder Filter.atTop (extendedTrigPartial s x) := rfl

private lemma inv_norm_and_ne_one {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) :
    ‖x⁻¹‖ = 1 ∧ x⁻¹ ≠ 1 :=
  ⟨by rw [norm_inv, hx, inv_one], fun h ↦ hx1 (inv_injective (by simpa using h))⟩

private lemma neg_add_natCast_ne_zero {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) (k : ℕ) :
    -s + (k : ℂ) ≠ 0 := fun h ↦ hs (k : ℤ) (by push_cast; linear_combination -h)

private lemma add_natCast_ne_zero {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) (k : ℕ) :
    s + (k : ℂ) ≠ 0 := fun h ↦ hs (-(k : ℤ)) (by push_cast; linear_combination h)

/-- Expression $\mathcal{T}_x(s) = \psi_x(s) - \psi_{x^{-1}}(-s) - s^{-1}$ for `‖x‖ = 1`, `x ≠ 1`,
and `∀ n : ℤ, s ≠ n`. -/
theorem extendedTrig_eq_genDigamma_sub {s x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (hs : ∀ n : ℤ, s ≠ n) :
    extendedTrig s x = genDigamma s x - genDigamma (-s) x⁻¹ - s⁻¹ := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  have hlim := ((tendsto_genDigammaPartial hx.le hx1 (add_natCast_ne_zero hs)).sub
    (tendsto_genDigammaPartial hxinv.le hxinv1 (neg_add_natCast_ne_zero hs))).sub_const s⁻¹
  rw [extendedTrig_def]
  exact hlim.limUnder_eq

private lemma extendedTrig_eq_cyclotomicHurwitzZeta_sub {s x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (hs : ∀ n : ℤ, s ≠ n) :
    extendedTrig s x = s⁻¹ + cyclotomicHurwitzZeta 1 x s - cyclotomicHurwitzZeta 1 x⁻¹ (-s) := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  rw [extendedTrig_eq_genDigamma_sub hx hx1 hs,
    genDigamma_eq_inv_add_cyclotomicHurwitzZeta hx.le hx1 (add_natCast_ne_zero hs),
    genDigamma_eq_inv_add_cyclotomicHurwitzZeta hxinv.le hxinv1 (neg_add_natCast_ne_zero hs),
    inv_neg]
  ring

/-- Convergence of `extendedTrigPartial s x K` to `extendedTrig s x` for `‖x‖ = 1`, `x ≠ 1`, and
`∀ n : ℤ, s ≠ n`. -/
theorem tendsto_extendedTrigPartial {s x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (hs : ∀ n : ℤ, s ≠ n) :
    Tendsto (extendedTrigPartial s x) atTop (𝓝 (extendedTrig s x)) := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  rw [extendedTrig_eq_genDigamma_sub hx hx1 hs]
  exact ((tendsto_genDigammaPartial hx.le hx1 (add_natCast_ne_zero hs)).sub
    (tendsto_genDigammaPartial hxinv.le hxinv1 (neg_add_natCast_ne_zero hs))).sub_const s⁻¹

private lemma tendsto_sum_Icc_extendedTrig {s x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (hs : ∀ n : ℤ, s ≠ n) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / (s + n))
      atTop (𝓝 (extendedTrig s x)) := by
  simpa only [extendedTrigPartial_succ_eq_sum_Icc] using
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_extendedTrigPartial hx hx1 hs)

/-- Analyticity of `s ↦ extendedTrig s x` on $\mathbb{C} \setminus \mathbb{Z}$. -/
theorem analyticAt_extendedTrig {s x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (hs : ∀ n : ℤ, s ≠ n) :
    AnalyticAt ℂ (fun w ↦ extendedTrig w x) s := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  have hana : AnalyticAt ℂ (fun w ↦ genDigamma w x - genDigamma (-w) x⁻¹ - w⁻¹) s :=
    ((analyticAt_genDigamma hx.le hx1 (add_natCast_ne_zero hs)).sub
      ((analyticAt_genDigamma hxinv.le hxinv1 (neg_add_natCast_ne_zero hs)).comp_of_eq
        analyticAt_id.neg rfl)).sub (analyticAt_id.inv (by simpa using hs 0))
  refine hana.congr ?_
  have hopen : IsOpen {w : ℂ | ∀ n : ℤ, w ≠ n} := by
    have hc : ({w : ℂ | ∀ n : ℤ, w ≠ n})ᶜ = Set.range (Int.cast : ℤ → ℂ) := by
      ext w; simp [eq_comm]
    rw [← isClosed_compl_iff, hc]
    exact Complex.isClosed_range_intCast
  filter_upwards [hopen.mem_nhds hs] with w hw
  exact (extendedTrig_eq_genDigamma_sub hx hx1 hw).symm

private lemma extendedTrig_sub_one {s x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (hs : ∀ k : ℤ, s ≠ k) :
    extendedTrig (s - 1) x = x * extendedTrig s x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs1 : ∀ k : ℤ, s - 1 ≠ k := fun k h ↦ hs (k + 1) (by push_cast; linear_combination h)
  have halg : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / ((s - 1) + n)) -
        x * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / (s + n) =
      x ^ (-(N : ℤ)) / (s - (N : ℂ) - 1) - x ^ ((N : ℤ) + 1) / (s + (N : ℂ)) := by
    intro N; rw [Finset.mul_sum]
    have hshift : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / ((s - 1) + n) =
        ∑ m ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1), x * (x ^ m / (s + m)) := by
      refine Finset.sum_bij (fun n _ ↦ n - 1)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by ring⟩) (fun n _ ↦ ?_)
      rw [show x ^ n = x * x ^ (n - 1) by rw [← zpow_one_add₀ hx0, add_sub_cancel], mul_div_assoc',
        show (s - 1) + n = s + ((n - 1 : ℤ) : ℂ) by push_cast; ring]
    have ha1 : Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1) =
        insert (-(N : ℤ) - 1) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have ha2 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert (N : ℤ) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x * (x ^ n / (s + n)) =
        x * (x ^ (N : ℤ) / (s + (N : ℂ))) +
          ∑ n ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), x * (x ^ n / (s + n)) := by
      rw [ha2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; rfl
    have hb1 : x * (x ^ (-(N : ℤ) - 1) / (s + ((-(N : ℤ) - 1 : ℤ) : ℂ))) =
        x ^ (-(N : ℤ)) / (s - (N : ℂ) - 1) := by
      rw [mul_div_assoc', ← zpow_one_add₀ hx0]
      congr 1
      · ring_nf
      · push_cast; ring
    have hb2 : x * (x ^ (N : ℤ) / (s + (N : ℂ))) = x ^ ((N : ℤ) + 1) / (s + (N : ℂ)) := by
      rw [mul_div_assoc', ← zpow_one_add₀ hx0, add_comm 1 (N : ℤ)]
    rw [hshift, ha1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hsplit2, hb1, hb2]
    ring
  have hdiff : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / ((s - 1) + n)) -
        x * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / (s + n)) atTop (𝓝 0) := by
    simp_rw [halg]; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖s‖ + 2 / ε + 1)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hN_gt : ‖s‖ + 2 / ε + 1 < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
    have h2ε : 0 < 2 / ε := div_pos zero_lt_two hε
    have hd1 : 2 / ε < ‖s - (N : ℂ) - 1‖ := by
      have htri := norm_sub_norm_le ((N : ℂ) + 1) s
      rw [norm_sub_rev, show s - ((N : ℂ) + 1) = s - (N : ℂ) - 1 by ring,
        show (N : ℂ) + 1 = ((N + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at htri
      linarith
    have hd2 : 2 / ε < ‖s + (N : ℂ)‖ := by
      have htri := norm_sub_norm_le (N : ℂ) (-s)
      rw [sub_neg_eq_add, add_comm, Complex.norm_natCast, norm_neg] at htri
      linarith
    rw [dist_zero_right]
    calc ‖x ^ (-(N : ℤ)) / (s - (N : ℂ) - 1) - x ^ ((N : ℤ) + 1) / (s + (N : ℂ))‖
        ≤ ‖x ^ (-(N : ℤ)) / (s - (N : ℂ) - 1)‖ + ‖x ^ ((N : ℤ) + 1) / (s + (N : ℂ))‖ :=
          norm_sub_le _ _
      _ = ‖s - (N : ℂ) - 1‖⁻¹ + ‖s + (N : ℂ)‖⁻¹ := by
          simp only [norm_div, norm_zpow, hx, one_zpow, one_div]
      _ < (2 / ε)⁻¹ + (2 / ε)⁻¹ := add_lt_add (inv_strictAnti₀ h2ε hd1) (inv_strictAnti₀ h2ε hd2)
      _ = ε := by field_simp; ring
  have hsub := (tendsto_sum_Icc_extendedTrig hx hx1 hs1).sub
    ((tendsto_sum_Icc_extendedTrig hx hx1 hs).const_mul x)
  have hzero : extendedTrig (s - 1) x - x * extendedTrig s x = 0 :=
    tendsto_nhds_unique hsub hdiff
  exact sub_eq_zero.mp hzero

/-- Quasi-periodicity of the extended trigonometric function under integer shifts:
$\mathcal{T}_x(s - n) = x^n \mathcal{T}_x(s)$ for all $n \in \mathbb{Z}$, $\|x\| = 1$, $x \neq 1$,
and $s \in \mathbb{C} \setminus \mathbb{Z}$. -/
theorem extendedTrig_sub_intCast {s x : ℂ} (n : ℤ) (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (hs : ∀ k : ℤ, s ≠ k) :
    extendedTrig (s - n) x = x ^ n * extendedTrig s x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hsn : ∀ k : ℤ, s - (n : ℤ) ≠ k :=
      fun k h ↦ hs (k + n) (by push_cast; linear_combination h)
    rw [Int.cast_add, Int.cast_one, ← sub_sub, extendedTrig_sub_one hx hx1 hsn, ih, zpow_add₀ hx0,
      zpow_one]
    ring
  | pred n ih =>
    have hsn1 : ∀ k : ℤ, s - ((-(n : ℤ) - 1 : ℤ) : ℂ) ≠ k := by
      intro k h
      exact hs (k + (-(n : ℤ) - 1)) (by
        have hcast : (((k + (-(n : ℤ) - 1) : ℤ) : ℂ)) = (k : ℂ) + ((-(n : ℤ) - 1 : ℤ) : ℂ) := by
          push_cast; ring
        rw [hcast]; linear_combination h)
    have h1 := extendedTrig_sub_one hx hx1 hsn1
    have hsub : (s - ((-(n : ℤ) - 1 : ℤ) : ℂ)) - 1 = s - (-(n : ℤ) : ℂ) := by
      push_cast; ring
    have hsub2 : s - (-(n : ℤ) : ℂ) = s - (((-n : ℤ) : ℂ)) := by
      push_cast; ring
    rw [hsub, hsub2, ih] at h1
    have hmul := congrArg (x⁻¹ * ·) h1
    rw [inv_mul_cancel_left₀ hx0] at hmul
    rw [← hmul, ← mul_assoc, zpow_sub_one₀ hx0]; ring

/-! ### Exact trigonometric and cotangent evaluations via contour integration -/

private lemma norm_sq_sin_pi_mul (w : ℂ) :
    ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
  have hw : (Real.pi : ℂ) * w =
      ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hw, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.normSq_eq_norm_sq]
  have hsplit : Complex.sin ((Real.pi * w.re : ℝ) : ℂ) * Complex.cosh ((Real.pi * w.im : ℝ) : ℂ) +
      Complex.cos ((Real.pi * w.re : ℝ) : ℂ) *
        (Complex.sinh ((Real.pi * w.im : ℝ) : ℂ) * Complex.I) =
      (((Real.sin (Real.pi * w.re) * Real.cosh (Real.pi * w.im) : ℝ) : ℂ) +
       ((Real.cos (Real.pi * w.re) * Real.sinh (Real.pi * w.im) : ℝ) : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_cos,
      Complex.ofReal_sinh, Complex.ofReal_cosh]
    ring
  rw [hsplit, Complex.normSq_add_mul_I]
  have hcos : Real.cos (Real.pi * w.re) ^ 2 + Real.sin (Real.pi * w.re) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi * w.re)
  have hcosh : Real.cosh (Real.pi * w.im) ^ 2 - Real.sinh (Real.pi * w.im) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (Real.pi * w.im)
  nlinarith

private lemma quarter_exp_le_abs_sinh {t : ℝ} (ht : 1 ≤ |t|) :
    (1 / 4 : ℝ) * Real.exp |t| ≤ |Real.sinh t| := by
  have h1 : (1 / 4 : ℝ) * Real.exp |t| ≤ Real.sinh |t| := by
    rw [Real.sinh_eq]
    have hexp2 : Real.exp (-2 * |t|) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_neg_one_lt_half.le
    have hsplit : Real.exp (-|t|) = Real.exp |t| * Real.exp (-2 * |t|) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos |t|]
  have h2 : Real.sinh |t| = |Real.sinh t| := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht0)]
    · have hs : Real.sinh t ≤ 0 := Real.sinh_nonpos_iff.mpr ht0
      rw [abs_of_nonpos ht0, Real.sinh_neg, abs_of_nonpos hs]
  linarith

private lemma norm_exp_sub_pi_div_sin_frontier_le {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    {N : ℕ} {z : ℂ} (hz : z ∈ frontier (TauCeti.Contour.halfIntSquare N)) :
    ‖Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z) / Complex.sin ((Real.pi : ℂ) * z)‖ ≤
      4 * Real.exp (-min θ (2 * Real.pi - θ) * |z.im|) := by
  set δ : ℝ := min θ (2 * Real.pi - θ)
  have hnum : ‖Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z)‖ ≤
      Real.exp ((Real.pi - δ) * |z.im|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (((θ : ℂ) - Real.pi) * Complex.I * z).re = (Real.pi - θ) * z.im := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.sub_im, Complex.ofReal_im, sub_self, Complex.I_im, mul_one, Complex.mul_im,
        add_zero]
      ring
    have habs : |Real.pi - θ| = Real.pi - δ := by
      rcases le_total θ Real.pi with hle | hge
      · have hmin : δ = θ := min_eq_left (by linarith)
        rw [hmin, abs_of_nonneg (by linarith)]
      · have hmin : δ = 2 * Real.pi - θ := min_eq_right (by linarith)
        rw [hmin, abs_of_nonpos (by linarith)]; ring
    rw [hre, ← habs]; exact (le_abs_self _).trans_eq (abs_mul _ _)
  have hden : (1 / 4 : ℝ) * Real.exp (Real.pi * |z.im|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    rw [TauCeti.Contour.mem_frontier_halfIntSquare_iff] at hz
    set R : ℝ := (N : ℝ) + 1 / 2
    have hR0 : 0 ≤ R := by positivity
    rcases max_eq_iff.mp hz with ⟨hre, _⟩ | ⟨him, _⟩
    · have hsin1 : Real.sin (Real.pi * z.re) ^ 2 = 1 := by
        rcases abs_eq hR0 |>.mp hre with h | h
        · have hs1 : Real.sin (Real.pi * R) = (-1 : ℝ) ^ N := by
            dsimp [R]
            rw [show Real.pi * ((N : ℝ) + 1 / 2) = Real.pi / 2 + (N : ℕ) * Real.pi by ring,
              Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
          rw [h, hs1, sq, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul N)]
        · have hs2 : Real.sin (Real.pi * (-R)) = -((-1 : ℝ) ^ N) := by
            dsimp [R]
            rw [show Real.pi * -((N : ℝ) + 1 / 2) = -(Real.pi / 2 + (N : ℕ) * Real.pi) by ring,
              Real.sin_neg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
          rw [h, hs2, neg_sq, sq, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul N)]
      have hcosh : Real.exp (Real.pi * |z.im|) / 2 ≤ Real.cosh (Real.pi * z.im) := by
        rw [← Real.cosh_abs, Real.cosh_eq, abs_mul, abs_of_pos Real.pi_pos]
        have hp : 0 < Real.exp (-(Real.pi * |z.im|)) := Real.exp_pos _
        linarith
      have hnorm_ge : Real.cosh (Real.pi * z.im) ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
        rw [← sq_le_sq₀ (Real.cosh_pos _).le (norm_nonneg _), Real.cosh_sq, norm_sq_sin_pi_mul,
          hsin1, add_comm]
      linarith [Real.exp_pos (Real.pi * |z.im|)]
    · have hR : (1 / 2 : ℝ) ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have h1 : Real.sinh (Real.pi * R) ≤ |Real.sinh (Real.pi * z.im)| := by
        rw [Real.abs_sinh]
        exact Real.sinh_le_sinh.mpr (by rw [abs_mul, abs_of_pos Real.pi_pos, him])
      have h2 : 1 ≤ |Real.pi * R| := by
        rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hR0]; nlinarith [Real.two_le_pi]
      have h3 : (1 / 4 : ℝ) * Real.exp (Real.pi * |z.im|) ≤ Real.sinh (Real.pi * R) := by
        have hq := quarter_exp_le_abs_sinh h2
        rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hR0] at hq
        rw [him]; exact hq
      have hnorm_ge : |Real.sinh (Real.pi * z.im)| ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_sin_pi_mul]
        linarith [sq_nonneg (Real.sin (Real.pi * z.re))]
      exact h3.trans (h1.trans hnorm_ge)
  have h1 : Real.exp ((Real.pi - δ) * |z.im|) =
      4 * Real.exp (-δ * |z.im|) * ((1 / 4 : ℝ) * Real.exp (Real.pi * |z.im|)) := by
    rw [show (Real.pi - δ) * |z.im| = -δ * |z.im| + Real.pi * |z.im| by ring, Real.exp_add]; ring
  have h2 : ‖Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z)‖ ≤
      (4 * Real.exp (-δ * |z.im|)) * ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    calc ‖Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z)‖ ≤ Real.exp ((Real.pi - δ) * |z.im|) :=
          hnum
      _ = 4 * Real.exp (-δ * |z.im|) * ((1 / 4 : ℝ) * Real.exp (Real.pi * |z.im|)) := h1
      _ ≤ 4 * Real.exp (-δ * |z.im|) * ‖Complex.sin ((Real.pi : ℂ) * z)‖ :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  rw [norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) h2

private lemma integral_halfIntSquareBoundary_csc_exp {θ : ℝ} {s : ℂ} (hs : ∀ n : ℤ, s ≠ n)
    {N : ℕ} (hN : Nat.ceil ‖s‖ + 1 ≤ N) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∫ t in (0 : ℝ)..4, deriv (TauCeti.Contour.halfIntSquareBoundary N) t •
        (((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * TauCeti.Contour.halfIntSquareBoundary N t)) *
          (Complex.exp (((θ : ℂ) - Real.pi) * Complex.I *
            TauCeti.Contour.halfIntSquareBoundary N t) /
            (TauCeti.Contour.halfIntSquareBoundary N t + s)))) =
      -((Real.pi : ℂ) * Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * s) /
          Complex.sin ((Real.pi : ℂ) * s)) +
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (Complex.exp (θ * Complex.I)) ^ n / (s + n) := by
  classical
  set F : ℂ → ℂ := fun z ↦
    ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
      (Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z) / (z + s))
  have hs_lt : ‖s‖ < (N : ℝ) + 1 / 2 := by
    have h1 : ‖s‖ ≤ (Nat.ceil ‖s‖ : ℝ) := Nat.le_ceil ‖s‖
    have h2 : (Nat.ceil ‖s‖ + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set U : Set ℂ := Ioo (-((N : ℝ) + 3 / 4)) ((N : ℝ) + 3 / 4) ×ℂ
    Ioo (-((N : ℝ) + 3 / 4)) ((N : ℝ) + 3 / 4)
  have hQ_sub : TauCeti.Contour.halfIntSquare N ⊆ U := fun z hz ↦ by
    rcases TauCeti.Contour.mem_halfIntSquare_iff.mp hz with ⟨hr, hi⟩
    rcases abs_le.mp hr with ⟨r1, r2⟩; rcases abs_le.mp hi with ⟨i1, i2⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set ZN : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set T : Finset ℂ := insert (-s) (ZN.image Int.cast)
  have hnotmem : (-s : ℂ) ∉ ZN.image Int.cast := by
    rw [Finset.mem_image]; rintro ⟨n, -, hn⟩; exact hs (-n) (by push_cast; rw [hn, neg_neg])
  have hF_diff : DifferentiableOn ℂ F (U \ (↑T : Set ℂ)) := by
    rintro z ⟨hzU, hzT⟩
    have hz_ne_s : z + s ≠ 0 := fun h ↦ by
      have hzs : z = -s := eq_neg_of_add_eq_zero_left h
      subst hzs; exact hzT (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      intro h; obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
      obtain rfl : z = (k : ℂ) :=
        mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk, mul_comm])
      have hkZN : k ∈ ZN := by
        rcases hzU with ⟨⟨r1, r2⟩, -⟩; simp only [intCast_re] at r1 r2
        have j1 : -(N : ℤ) - 1 < k := by
          exact_mod_cast (by push_cast; linarith : (-(N : ℤ) : ℝ) - 1 < k)
        have j2 : k < (N : ℤ) + 1 := by
          exact_mod_cast (by push_cast; linarith : (k : ℝ) < (N : ℤ) + 1)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact hzT (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkZN)))
    exact (((differentiableAt_const _).div
      (Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id) z)
      hsin_ne).mul (((Complex.differentiable_exp.comp
        ((differentiable_const _).mul differentiable_id) z).div
        (differentiableAt_id.add (differentiableAt_const s)) hz_ne_s))).differentiableWithinAt
  have hF_mero : ∀ z : ℂ, MeromorphicAt F z := fun z ↦
    (analyticAt_const.meromorphicAt.div
      (Complex.analyticAt_sin.comp_of_eq
        (analyticAt_const.mul analyticAt_id) rfl).meromorphicAt).mul
      (((Complex.differentiable_exp.analyticAt _).comp_of_eq
        (analyticAt_const.mul analyticAt_id) rfl).meromorphicAt.div
        (analyticAt_id.add analyticAt_const).meromorphicAt)
  have hs_in : (-s : ℂ) ∈
      Ioo (TauCeti.Contour.halfIntSquareLower N).re (TauCeti.Contour.halfIntSquareUpper N).re ×ℂ
      Ioo (TauCeti.Contour.halfIntSquareLower N).im (TauCeti.Contour.halfIntSquareUpper N).im := by
    simp only [mem_reProdIm, mem_Ioo, TauCeti.Contour.halfIntSquareLower_re,
      TauCeti.Contour.halfIntSquareUpper_re, TauCeti.Contour.halfIntSquareLower_im,
      TauCeti.Contour.halfIntSquareUpper_im, ← abs_lt, neg_re, neg_im, abs_neg]
    exact ⟨(abs_re_le_norm s).trans_lt hs_lt, (abs_im_le_norm s).trans_lt hs_lt⟩
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4,
      TauCeti.Contour.halfIntSquareBoundary N t ∉ (↑T : Set ℂ) := by
    intro t _ htT
    have hfr : TauCeti.Contour.halfIntSquareBoundary N t ∈
        frontier (TauCeti.Contour.halfIntSquare N) := by
      rw [TauCeti.Contour.halfIntSquareBoundary_def, TauCeti.Contour.halfIntSquare_def]
      exact Complex.rectBoundary_mem_frontier t
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp htT) with h | h
    · have hint : TauCeti.Contour.halfIntSquareBoundary N t ∈
          interior (TauCeti.Contour.halfIntSquare N) := by
        rw [TauCeti.Contour.halfIntSquare_def,
          Complex.interior_rectangle (by simp; linarith) (by simp; linarith)]
        exact h.symm ▸ hs_in
      exact disjoint_left.mp disjoint_interior_frontier hint hfr
    · rcases Finset.mem_image.mp h with ⟨n, -, hn⟩
      exact TauCeti.Contour.notMem_intCast_of_mem_frontier_halfIntSquare hfr n hn.symm
  have hcrt : ∫ t in (0 : ℝ)..4, deriv (TauCeti.Contour.halfIntSquareBoundary N) t •
        F (TauCeti.Contour.halfIntSquareBoundary N t) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ T,
        TauCeti.Contour.windingNumber (TauCeti.Contour.halfIntSquareBoundary N) 0 4 z *
          TauCeti.Contour.residue F z := by
    rw [TauCeti.Contour.halfIntSquareBoundary_def]
    rw [TauCeti.Contour.halfIntSquare_def] at hQ_sub
    refine TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff (fun z _ _ ↦ hF_mero z)
      (Complex.isPiecewiseC1On_rectBoundary _ _)
      (fun t _ ↦ hQ_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp) ?_ (TauCeti.Contour.isNullHomologous_rectBoundary hQ_sub)
    simpa only [← TauCeti.Contour.halfIntSquareBoundary_def] using hoff
  rw [hcrt, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero, Finset.sum_insert hnotmem,
    TauCeti.Contour.halfIntSquareBoundary_def,
    TauCeti.Contour.windingNumber_rectBoundary_eq_one hs_in, one_mul]
  congr 1
  · have hsin_s : Complex.sin ((Real.pi : ℂ) * (-s)) ≠ 0 := by
      rw [Complex.sin_ne_zero_iff]; intro k hk
      exact hs (-k) (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
        (by push_cast; linear_combination -hk))
    have hg : AnalyticAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) *
        Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * w) /
          Complex.sin ((Real.pi : ℂ) * w)) (-s) := by fun_prop (disch := exact hsin_s)
    have hh : AnalyticAt ℂ (fun z : ℂ ↦ z + s) (-s) := by fun_prop
    have hd : HasDerivAt (fun w : ℂ ↦ w + s) 1 (-s) := (hasDerivAt_id (-s)).add_const s
    have hF_eq : F = fun z : ℂ ↦ ((Real.pi : ℂ) *
        Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z) /
          Complex.sin ((Real.pi : ℂ) * z)) / (z + s) := by ext z; simp [F, div_eq_mul_inv]; ring
    rw [hF_eq, TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh
        (neg_add_cancel s) (hd.deriv ▸ one_ne_zero), hd.deriv, div_one,
      mul_neg (Real.pi : ℂ) s, Complex.sin_neg,
      show ((θ : ℂ) - Real.pi) * Complex.I * -s = ((Real.pi : ℂ) - θ) * Complex.I * s by ring,
      div_neg]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Int.cast_injective hab)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hin := Complex.mem_Ioo_reProdIm_of_mem_rectangle
      (by simp [TauCeti.Contour.halfIntSquareLower_re,
        TauCeti.Contour.halfIntSquareUpper_re]; linarith)
      (by simp [TauCeti.Contour.halfIntSquareLower_im,
        TauCeti.Contour.halfIntSquareUpper_im]; linarith)
      (TauCeti.Contour.halfIntSquare_def N ▸ TauCeti.Contour.intCast_mem_halfIntSquare_iff.mpr hn)
      (fun hfr ↦ TauCeti.Contour.notMem_intCast_of_mem_frontier_halfIntSquare
        (TauCeti.Contour.halfIntSquare_def N ▸ hfr) n rfl)
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hin, one_mul]
    have hns : (n : ℂ) + s ≠ 0 := fun h ↦ by
      have h1 : s = ((-n : ℤ) : ℂ) := by push_cast; linear_combination h
      exact hs (-n) h1
    have hg : AnalyticAt ℂ
        (fun w : ℂ ↦ Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * w) / (w + s)) (n : ℂ) :=
      ((Complex.differentiable_exp.analyticAt _).comp_of_eq
        (analyticAt_const.mul analyticAt_id) rfl).div (analyticAt_id.add analyticAt_const) hns
    rw [TauCeti.Contour.residue_pi_div_sin_pi_mul_mul_intCast n hg,
      show (-1 : ℂ) ^ n = Complex.exp (Real.pi * Complex.I * n) by
        rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]; ring_nf,
      mul_div_assoc', ← Complex.exp_add,
      show Real.pi * Complex.I * (n : ℂ) + ((θ : ℂ) - Real.pi) * Complex.I * (n : ℂ) =
        (n : ℤ) * ((θ : ℂ) * Complex.I) by ring, Complex.exp_int_mul, add_comm (n : ℂ) s]

private lemma integral_abs_exp_neg_mul_le {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∫ y : ℝ in -R..R, Real.exp (-δ * |y|) ≤ 2 / δ := by
  have h1 : ∫ y : ℝ in -R..0, Real.exp (-δ * |y|) = (1 - Real.exp (-δ * R)) / δ := by
    have hcongr : ∫ y : ℝ in -R..0, Real.exp (-δ * |y|) = ∫ y : ℝ in -R..0, Real.exp (δ * y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_of_nonpos hy.2]; ring_nf
    rw [hcongr]
    have hd : ∀ y ∈ Set.uIcc (-R) 0,
        HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t) / δ) (Real.exp (δ * y)) y := by
      intro y _
      refine (((hasDerivAt_id y).const_mul δ).exp.div_const δ).congr_deriv ?_
      simp only [id_eq, mul_one]
      exact mul_div_cancel_right₀ _ hδ.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) (-R) 0)]
    simp [sub_div]
  have h2 : ∫ y : ℝ in 0..R, Real.exp (-δ * |y|) = (1 - Real.exp (-δ * R)) / δ := by
    have hcongr : ∫ y : ℝ in 0..R, Real.exp (-δ * |y|) = ∫ y : ℝ in 0..R, Real.exp (-δ * y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hR] at hy
      rw [abs_of_nonneg hy.1]
    rw [hcongr]
    have hd : ∀ y ∈ Set.uIcc 0 R,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-δ * t) / (-δ)) (Real.exp (-δ * y)) y := by
      intro y _
      refine (((hasDerivAt_id y).const_mul (-δ)).exp.div_const (-δ)).congr_deriv ?_
      simp only [id_eq, mul_one]
      exact mul_div_cancel_right₀ _ (neg_ne_zero.mpr hδ.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 R)]
    rw [mul_zero, Real.exp_zero]; ring
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume)
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-δ * |y|)) (-R) 0)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume)
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-δ * |y|)) 0 R)
  rw [← hadj, h1, h2]
  have hp : 0 < Real.exp (-δ * R) := Real.exp_pos _
  rw [← add_div, div_le_div_iff_of_pos_right hδ]
  linarith

/-- **Exact cosecant evaluation on the unit circle** (`x = exp (θ * I)` for `0 < θ < 2 * π`):
$\mathcal{T}_{e^{i\theta}}(s) = \frac{\pi e^{i(\pi - \theta)s}}{\sin(\pi s)}$ for all
$s \in \mathbb{C} \setminus \mathbb{Z}$. -/
theorem extendedTrig_exp_I_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    extendedTrig s (Complex.exp (θ * Complex.I)) =
      (Real.pi : ℂ) * Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * s) /
        Complex.sin ((Real.pi : ℂ) * s) := by
  set x : ℂ := Complex.exp (θ * Complex.I)
  have hx : ‖x‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hx1 : x ≠ 1 := by
    intro h; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have him : θ = (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    rcases le_or_gt k 0 with hk0 | hk1
    · have hk0' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
    · have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [Real.pi_pos]
  set F : ℂ → ℂ := fun z ↦
    ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
      (Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z) / (z + s))
  set N₀ : ℕ := Nat.ceil ‖s‖ + 1
  set δ : ℝ := min θ (2 * Real.pi - θ)
  have hδ : 0 < δ := lt_min hθ0 (sub_pos.mpr hθ2)
  have hint_zero : Tendsto (fun N : ℕ ↦
      ∫ t in (0 : ℝ)..4, deriv (TauCeti.Contour.halfIntSquareBoundary N) t •
        F (TauCeti.Contour.halfIntSquareBoundary N t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hR : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hden : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 / 2) - ‖s‖) atTop atTop :=
      hR.atTop_add (tendsto_const_nhds (x := -‖s‖))
    have hhor_tend : Tendsto (fun N : ℕ ↦
        ((N : ℝ) + 1 / 2) * Real.exp (-δ * ((N : ℝ) + 1 / 2)) / (((N : ℝ) + 1 / 2) - ‖s‖))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ R * Real.exp (-δ * R)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun u : ℝ ↦ u ^ (1 : ℕ) * Real.exp (-u)) atTop (𝓝 0) :=
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hscale : Tendsto (fun R : ℝ ↦ δ * R) atTop atTop :=
          Filter.tendsto_id.const_mul_atTop hδ
        have h2 := (h0.comp hscale).const_mul δ⁻¹
        rw [mul_zero] at h2
        refine h2.congr fun R ↦ ?_
        dsimp [Function.comp_def]
        rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul, neg_mul]
      exact (h1.comp hR).div_atTop hden
    have hver_tend : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (((N : ℝ) + 1 / 2) - ‖s‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hcomb_tend : Tendsto (fun N : ℕ ↦
        16 * Real.pi * (((N : ℝ) + 1 / 2) * Real.exp (-δ * ((N : ℝ) + 1 / 2)) /
          (((N : ℝ) + 1 / 2) - ‖s‖)) +
        (16 * Real.pi / δ) * (1 / (((N : ℝ) + 1 / 2) - ‖s‖))) atTop (𝓝 0) := by
      simpa using (hhor_tend.const_mul (16 * Real.pi)).add (hver_tend.const_mul (16 * Real.pi / δ))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hcomb_tend) ε hε
    refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
    set R : ℝ := (N : ℝ) + 1 / 2
    have hRs : 0 < R - ‖s‖ := by
      have h1 : ‖s‖ ≤ (Nat.ceil ‖s‖ : ℝ) := Nat.le_ceil ‖s‖
      have h2 : (Nat.ceil ‖s‖ + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left _ _).trans hN
      dsimp [R]; linarith
    have hcont : ContinuousOn F (frontier (TauCeti.Contour.halfIntSquare N)) := by
      refine ContinuousOn.mul
        (continuousOn_const.div (Complex.continuous_sin.comp
          (continuous_const.mul continuous_id)).continuousOn fun z hz h ↦ ?_)
        ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
          (continuous_id.add continuous_const).continuousOn fun z hz h ↦ ?_)
      · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
        exact TauCeti.Contour.notMem_intCast_of_mem_frontier_halfIntSquare hz k
          (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk, mul_comm]))
      · have hzn : R ≤ ‖z‖ := TauCeti.Contour.le_norm_of_mem_frontier_halfIntSquare hz
        have htri := norm_sub_norm_le z (-s)
        rw [sub_neg_eq_add, norm_neg, h, norm_zero] at htri; linarith
    have hF_le : ∀ z ∈ frontier (TauCeti.Contour.halfIntSquare N),
        ‖F z‖ ≤ (4 * Real.pi / (R - ‖s‖)) * Real.exp (-δ * |z.im|) := by
      intro z hz
      have hzn : R ≤ ‖z‖ := TauCeti.Contour.le_norm_of_mem_frontier_halfIntSquare hz
      have hzs_le : R - ‖s‖ ≤ ‖z + s‖ := by
        have h := norm_sub_norm_le z (-s); simp only [sub_neg_eq_add, norm_neg] at h; linarith
      have h1 := norm_exp_sub_pi_div_sin_frontier_le hθ0 hθ2 hz
      rw [show F z = (Real.pi : ℂ) * (Complex.exp (((θ : ℂ) - Real.pi) * Complex.I * z) /
          Complex.sin ((Real.pi : ℂ) * z)) / (z + s) by ring,
        norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hRs hzs_le).trans_eq (by ring)
    have hcont' : ContinuousOn F (frontier (Complex.Rectangle
        (TauCeti.Contour.halfIntSquareLower N) (TauCeti.Contour.halfIntSquareUpper N))) := by
      rwa [← TauCeti.Contour.halfIntSquare_def]
    rw [TauCeti.Contour.halfIntSquareBoundary_def, Complex.integral_rectBoundary hcont',
      TauCeti.Contour.halfIntSquareLower_re, TauCeti.Contour.halfIntSquareUpper_re,
      TauCeti.Contour.halfIntSquareLower_im, TauCeti.Contour.halfIntSquareUpper_im]
    have hR : 0 ≤ R := by positivity
    have hleR : -R ≤ R := by linarith
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith), two_mul]
    have hhor : ∀ y : ℝ, |y| = R →
        ‖∫ x : ℝ in -R..R, F (x + y * Complex.I)‖ ≤
          8 * Real.pi * (R * Real.exp (-δ * R) / (R - ‖s‖)) := by
      intro y hy
      have hb : ∀ x ∈ Set.uIoc (-R) R,
          ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (4 * Real.pi / (R - ‖s‖)) * Real.exp (-δ * R) := by
        intro x hx_mem; rw [Set.uIoc_of_le hleR] at hx_mem
        have hz_fr : (x : ℂ) + (y : ℂ) * Complex.I ∈
            frontier (TauCeti.Contour.halfIntSquare N) := by
          rw [TauCeti.Contour.mem_frontier_halfIntSquare_iff]
          have hre0 : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
          have him0 : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
          rw [hre0, him0, hy]; exact max_eq_right (abs_le.mpr ⟨hx_mem.1.le, hx_mem.2⟩)
        simpa [hy] using hF_le _ hz_fr
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (by rw [hlen]; ring)
    have hver : ∀ x : ℝ, |x| = R →
        ‖∫ y : ℝ in -R..R, F (x + y * Complex.I)‖ ≤ (8 * Real.pi / δ) * (1 / (R - ‖s‖)) := by
      intro x hx_abs
      have hb : ∀ y ∈ Set.Ioc (-R) R,
          ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (4 * Real.pi / (R - ‖s‖)) * Real.exp (-δ * |y|) := by
        intro y hy_mem
        have hz_fr : (x : ℂ) + (y : ℂ) * Complex.I ∈
            frontier (TauCeti.Contour.halfIntSquare N) := by
          rw [TauCeti.Contour.mem_frontier_halfIntSquare_iff]
          have hre0 : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
          have him0 : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
          rw [hre0, him0, hx_abs]; exact max_eq_left (abs_le.mpr ⟨hy_mem.1.le, hy_mem.2⟩)
        simpa using hF_le _ hz_fr
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le hleR
        (Filter.Eventually.of_forall fun y hy ↦ hb y (Set.uIoc_of_le hleR ▸ hy))
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume)
          (by fun_prop : Continuous fun y : ℝ ↦
            (4 * Real.pi / (R - ‖s‖)) * Real.exp (-δ * |y|)) (-R) R)
      rw [intervalIntegral.integral_const_mul] at hle_int
      exact hle_int.trans ((mul_le_mul_of_nonneg_left (integral_abs_exp_neg_mul_le hR hδ)
        (by positivity)).trans_eq (by ring))
    have hb1 := hhor (-R) (by rw [abs_neg, abs_of_nonneg hR])
    have hb2 := hhor R (abs_of_nonneg hR)
    have hb3 := hver R (abs_of_nonneg hR)
    have hb4 := hver (-R) (by rw [abs_neg, abs_of_nonneg hR])
    have htri : ‖(∫ x : ℝ in -R..R, F (x + (-R : ℝ) * Complex.I)) -
          (∫ x : ℝ in -R..R, F (x + (R : ℝ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in -R..R, F ((R : ℝ) + y * Complex.I)) -
          Complex.I • (∫ y : ℝ in -R..R, F ((-R : ℝ) + y * Complex.I))‖ ≤
        16 * Real.pi * (R * Real.exp (-δ * R) / (R - ‖s‖)) +
          (16 * Real.pi / δ) * (1 / (R - ‖s‖)) := by
      calc ‖(∫ x : ℝ in -R..R, F (x + (-R : ℝ) * Complex.I)) -
              (∫ x : ℝ in -R..R, F (x + (R : ℝ) * Complex.I)) +
              Complex.I • (∫ y : ℝ in -R..R, F ((R : ℝ) + y * Complex.I)) -
              Complex.I • (∫ y : ℝ in -R..R, F ((-R : ℝ) + y * Complex.I))‖
          ≤ ‖∫ x : ℝ in -R..R, F (x + (-R : ℝ) * Complex.I)‖ +
              ‖∫ x : ℝ in -R..R, F (x + (R : ℝ) * Complex.I)‖ +
              ‖Complex.I • ∫ y : ℝ in -R..R, F ((R : ℝ) + y * Complex.I)‖ +
              ‖Complex.I • ∫ y : ℝ in -R..R, F ((-R : ℝ) + y * Complex.I)‖ := by
            grw [norm_sub_le, norm_add_le, norm_sub_le]
        _ = ‖∫ x : ℝ in -R..R, F (x + (-R : ℝ) * Complex.I)‖ +
              ‖∫ x : ℝ in -R..R, F (x + (R : ℝ) * Complex.I)‖ +
              ‖∫ y : ℝ in -R..R, F ((R : ℝ) + y * Complex.I)‖ +
              ‖∫ y : ℝ in -R..R, F ((-R : ℝ) + y * Complex.I)‖ := by
            simp only [norm_smul, Complex.norm_I, one_mul]
        _ ≤ 8 * Real.pi * (R * Real.exp (-δ * R) / (R - ‖s‖)) +
              8 * Real.pi * (R * Real.exp (-δ * R) / (R - ‖s‖)) +
              (8 * Real.pi / δ) * (1 / (R - ‖s‖)) + (8 * Real.pi / δ) * (1 / (R - ‖s‖)) := by
            linarith
        _ = 16 * Real.pi * (R * Real.exp (-δ * R) / (R - ‖s‖)) +
              (16 * Real.pi / δ) * (1 / (R - ‖s‖)) := by ring
    have hlt := hN₁ N ((le_max_right _ _).trans hN)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
    rw [dist_zero_right]
    exact htri.trans_lt hlt
  have hscaled := hint_zero.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  rw [mul_zero] at hscaled
  have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / (s + n))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * s) /
        Complex.sin ((Real.pi : ℂ) * s))) := by
    have hcongr : Tendsto (fun N : ℕ ↦
        -((Real.pi : ℂ) * Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * s) /
            Complex.sin ((Real.pi : ℂ) * s)) +
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), x ^ n / (s + n)) atTop (𝓝 0) :=
      hscaled.congr'
        (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ integral_halfIntSquareBoundary_csc_exp hs hN⟩)
    simpa using hcongr.const_add ((Real.pi : ℂ) *
      Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * s) / Complex.sin ((Real.pi : ℂ) * s))
  exact tendsto_nhds_unique (tendsto_sum_Icc_extendedTrig hx hx1 hs) hsum_tend

/-- **Exact cotangent evaluation on the unit circle** (`x = exp (θ * I)` for `0 < θ < 2 * π`):
$\mathcal{T}_{e^{i\theta}}(s) = \pi \cot(\pi s) e^{-i\theta s} + \pi i e^{-i\theta s}$ for all
$s \in \mathbb{C} \setminus \mathbb{Z}$. -/
theorem extendedTrig_exp_I_mul_eq_cot {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    extendedTrig s (Complex.exp (θ * Complex.I)) =
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * s) * Complex.exp (-θ * Complex.I * s) +
        (Real.pi : ℂ) * Complex.I * Complex.exp (-θ * Complex.I * s) := by
  rw [extendedTrig_exp_I_mul hθ0 hθ2 hs, Complex.cot_eq_cos_div_sin]
  have hsin : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]; intro k hk
    exact hs k (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk, mul_comm]))
  rw [show Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * s) =
      Complex.exp ((Real.pi : ℂ) * s * Complex.I) * Complex.exp (-θ * Complex.I * s) by
    rw [← Complex.exp_add]; congr 1; ring, Complex.exp_mul_I]
  field_simp [hsin]

private lemma exists_exp_I_mul_of_norm_eq_one {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * Real.pi ∧ Complex.exp (θ * Complex.I) = x := by
  have hnorm_exp := Complex.norm_mul_exp_arg_mul_I x
  rw [hx, Complex.ofReal_one, one_mul] at hnorm_exp
  set φ : ℝ := Complex.arg x
  have hneg_pi : -Real.pi < φ := Complex.neg_pi_lt_arg x
  have hle_pi : φ ≤ Real.pi := Complex.arg_le_pi x
  rcases lt_trichotomy φ 0 with hneg | hzero | hpos
  · refine ⟨φ + 2 * Real.pi, by linarith, by linarith, ?_⟩
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hnorm_exp
  · exfalso; rw [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hnorm_exp
    exact hx1 hnorm_exp.symm
  · exact ⟨φ, hpos, by linarith [Real.pi_pos], hnorm_exp⟩

/-- **Uniform exponential vertical decay** of `s ↦ extendedTrig (s - a) x` away from the pole
lattice $a + \mathbb{Z}$: for `‖x‖ = 1`, `x ≠ 1`, `a : ℂ`, and any vertical clearance `d > 0`,
there exist `C > 0` and `δ > 0` such that
$\|\mathcal{T}_x(s - a)\| \le C e^{-\delta |\mathrm{Im}\,s|}$ whenever
$\forall k \in \mathbb{Z},\ \|s - a - k\| \ge d$. -/
theorem exists_norm_extendedTrig_sub_le {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (a : ℂ) {d : ℝ} (hd : 0 < d) :
    ∃ C > 0, ∃ δ > 0, ∀ s : ℂ, (∀ k : ℤ, d ≤ ‖s - a - k‖) →
      ‖extendedTrig (s - a) x‖ ≤ C * Real.exp (-δ * |s.im|) := by
  obtain ⟨θ, hθ0, hθ2, rfl⟩ := exists_exp_I_mul_of_norm_eq_one hx hx1
  set δ : ℝ := min θ (2 * Real.pi - θ)
  have hδ : 0 < δ := lt_min hθ0 (sub_pos.mpr hθ2)
  set c₀ : ℝ := min d (Real.sinh (Real.pi * d / 2))
  have hc₀ : 0 < c₀ := lt_min hd (Real.sinh_pos_iff.mpr (by positivity))
  set C₀ : ℝ := max (4 * Real.pi) (Real.pi * Real.exp (Real.pi + δ) / c₀)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₀ * Real.exp (δ * |a.im|), by positivity, δ, hδ, fun s hs ↦ ?_⟩
  set w : ℂ := s - a
  have hw_int : ∀ k : ℤ, w ≠ k := fun k h ↦ by
    have := hs k; rw [show s - a - (k : ℂ) = 0 by rw [← h, sub_self], norm_zero] at this; linarith
  rw [extendedTrig_exp_I_mul hθ0 hθ2 hw_int]
  have hsin_lower : c₀ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
    by_cases him : d / 2 ≤ |w.im|
    · have h1 : Real.sinh (Real.pi * d / 2) ≤ |Real.sinh (Real.pi * w.im)| := by
        have hpi_le : Real.pi * (d / 2) ≤ |Real.pi * w.im| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left him Real.pi_pos.le
        rw [Real.abs_sinh]
        exact Real.sinh_le_sinh.mpr (by linarith)
      have h2 : |Real.sinh (Real.pi * w.im)| ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_sin_pi_mul]
        linarith [sq_nonneg (Real.sin (Real.pi * w.re))]
      exact (min_le_right _ _).trans (h1.trans h2)
    · push Not at him
      set k : ℤ := round w.re
      have hk_half : |w.re - k| ≤ 1 / 2 := abs_sub_round w.re
      have hwk : d ^ 2 ≤ (w.re - k) * (w.re - k) + w.im * w.im := by
        have h1 := hs k
        rw [← sq_le_sq₀ hd.le (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          at h1
        simpa [w] using h1
      have him_sq : w.im * w.im < (d / 2) ^ 2 := by
        rw [← sq, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg w.im]) him
      have hre_sq : (d / 2) ^ 2 ≤ |w.re - k| ^ 2 := by rw [sq_abs, sq]; nlinarith
      have hre_ge : d / 2 ≤ |w.re - k| := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp hre_sq
      have hsin_pi : d ≤ |Real.sin (Real.pi * w.re)| := by
        have hper : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re - k|) := by
          rw [show Real.pi * w.re = Real.pi * (w.re - k) + k * Real.pi by ring,
            Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
          rcases le_total (w.re - k) 0 with h | h
          · have h1 : 0 ≤ (k : ℝ) - w.re := by linarith
            have h2 : (k : ℝ) - w.re ≤ 1 / 2 := by linarith [abs_of_nonpos h]
            have h3 : 0 ≤ Real.sin (Real.pi * ((k : ℝ) - w.re)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
            have h4 : Real.sin (Real.pi * (w.re - k)) =
                -Real.sin (Real.pi * ((k : ℝ) - w.re)) := by
              rw [← Real.sin_neg]; congr 1; ring
            rw [abs_of_nonpos h, show Real.pi * -(w.re - k) = Real.pi * ((k : ℝ) - w.re) by ring,
              h4, abs_neg, abs_of_nonneg h3]
          · have h1 : w.re - k ≤ 1 / 2 := by linarith [abs_of_nonneg h]
            rw [abs_of_nonneg h, abs_of_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))]
        rw [hper]
        have hmul := Real.mul_le_sin (by positivity)
          (by nlinarith [Real.pi_pos] : Real.pi * |w.re - k| ≤ Real.pi / 2)
        have h2 : 2 / Real.pi * (Real.pi * |w.re - k|) = 2 * |w.re - k| := by
          field_simp [Real.pi_ne_zero]
        linarith
      have h2 : |Real.sin (Real.pi * w.re)| ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_sin_pi_mul]
        linarith [sq_nonneg (Real.sinh (Real.pi * w.im))]
      exact (min_le_left _ _).trans (hsin_pi.trans h2)
  have hnum_le : ‖(Real.pi : ℂ) * Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * w)‖ =
      Real.pi * Real.exp (-(Real.pi - θ) * w.im) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp]; congr 2
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.sub_im, Complex.ofReal_im, sub_self, Complex.I_im, mul_one, Complex.mul_im, add_zero]
    ring
  have hw_bound : ‖(Real.pi : ℂ) * Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * w) /
      Complex.sin ((Real.pi : ℂ) * w)‖ ≤ C₀ * Real.exp (-δ * |w.im|) := by
    rw [norm_div, hnum_le]
    by_cases him1 : 1 ≤ |w.im|
    · have hsinh_ge : (1 / 4 : ℝ) * Real.exp (Real.pi * |w.im|) ≤
          ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
        have h1 := quarter_exp_le_abs_sinh (t := Real.pi * w.im)
          (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.two_le_pi])
        rw [abs_mul, abs_of_pos Real.pi_pos] at h1
        have h2 : |Real.sinh (Real.pi * w.im)| ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
          rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_sin_pi_mul]
          linarith [sq_nonneg (Real.sin (Real.pi * w.re))]
        exact h1.trans h2
      have hexp_le : Real.pi * Real.exp (-(Real.pi - θ) * w.im) /
          ((1 / 4 : ℝ) * Real.exp (Real.pi * |w.im|)) ≤ 4 * Real.pi * Real.exp (-δ * |w.im|) := by
        have hdiv : Real.pi * Real.exp (-(Real.pi - θ) * w.im) /
            ((1 / 4 : ℝ) * Real.exp (Real.pi * |w.im|)) =
            4 * Real.pi * Real.exp (-(Real.pi - θ) * w.im - Real.pi * |w.im|) := by
          rw [Real.exp_sub]; ring
        rw [hdiv]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rcases le_total 0 w.im with hw0 | hw0
        · rw [abs_of_nonneg hw0]; nlinarith [min_le_right θ (2 * Real.pi - θ)]
        · rw [abs_of_nonpos hw0]; nlinarith [min_le_left θ (2 * Real.pi - θ)]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsinh_ge).trans
        (hexp_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · push Not at him1
      have h1 : Real.exp (-(Real.pi - θ) * w.im) ≤ Real.exp Real.pi := by
        refine Real.exp_le_exp.mpr ?_
        have habs : |-(Real.pi - θ)| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
        calc -(Real.pi - θ) * w.im ≤ |-(Real.pi - θ)| * |w.im| :=
              (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ Real.pi * 1 := mul_le_mul habs him1.le (abs_nonneg _) Real.pi_pos.le
          _ = Real.pi := mul_one _
      have h2 : 1 ≤ Real.exp δ * Real.exp (-δ * |w.im|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc Real.pi * Real.exp (-(Real.pi - θ) * w.im) / ‖Complex.sin ((Real.pi : ℂ) * w)‖
          ≤ Real.pi * Real.exp Real.pi / c₀ :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hc₀ hsin_lower
        _ ≤ (Real.pi * Real.exp Real.pi / c₀) * (Real.exp δ * Real.exp (-δ * |w.im|)) := by
            simpa using mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (Real.pi * Real.exp (Real.pi + δ) / c₀) * Real.exp (-δ * |w.im|) := by
            rw [Real.exp_add]; ring
        _ ≤ C₀ * Real.exp (-δ * |w.im|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have him_tri : |s.im| - |a.im| ≤ |w.im| := by
    simpa [w, Complex.sub_im] using abs_sub_abs_le_abs_sub s.im a.im
  have hexp_im : Real.exp (-δ * |w.im|) ≤ Real.exp (δ * |a.im|) * Real.exp (-δ * |s.im|) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  calc ‖(Real.pi : ℂ) * Complex.exp (((Real.pi : ℂ) - θ) * Complex.I * w) /
        Complex.sin ((Real.pi : ℂ) * w)‖
      ≤ C₀ * Real.exp (-δ * |w.im|) := hw_bound
    _ ≤ C₀ * (Real.exp (δ * |a.im|) * Real.exp (-δ * |s.im|)) :=
        mul_le_mul_of_nonneg_left hexp_im hC₀.le
    _ = C₀ * Real.exp (δ * |a.im|) * Real.exp (-δ * |s.im|) := by ring

/-! ### Laurent expansion, simple-pole residues, and Taylor expansion -/

private lemma extendedTrig_intCast {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) (n : ℤ) :
    extendedTrig (n : ℂ) x =
      x ^ (-n) * (cyclotomicHurwitzZeta 1 x 0 - cyclotomicHurwitzZeta 1 x⁻¹ 0) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  have hb0 : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + 0 ≠ 0 := fun k hk ↦ by simpa using by omega
  have hlim1 := tendsto_cyclotomicHurwitzZetaPartial le_rfl hx.le (by simp [hx1]) hb0
  have hlim2 := tendsto_cyclotomicHurwitzZetaPartial le_rfl hxinv.le (by simp [hxinv1]) hb0
  have hcongr : ∀ K : ℕ, n.natAbs + 1 ≤ K →
      extendedTrigPartial (n : ℂ) x (K + 1) =
        x ^ (-n) * (cyclotomicHurwitzZetaPartial 1 x 0 ((K : ℤ) + n).toNat -
          cyclotomicHurwitzZetaPartial 1 x⁻¹ 0 ((K : ℤ) - n).toNat) := by
    intro K hK
    obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, (K : ℤ) + n = K₁ := ⟨((K : ℤ) + n).toNat, by omega⟩
    obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, (K : ℤ) - n = K₂ := ⟨((K : ℤ) - n).toNat, by omega⟩
    rw [show ((K : ℤ) + n).toNat = K₁ by omega, show ((K : ℤ) - n).toNat = K₂ by omega,
      extendedTrigPartial_succ_eq_sum_Icc]
    have h0_mem : (-n : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsplit := Finset.add_sum_erase (Finset.Icc (-(K : ℤ)) (K : ℤ))
      (fun m : ℤ ↦ x ^ m / ((n : ℂ) + m)) h0_mem
    have hzero : x ^ (-n) / ((n : ℂ) + ((-n : ℤ) : ℂ)) = 0 := by simp
    rw [← hsplit, hzero, zero_add, show (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase (-n) =
        Finset.Icc (-(K : ℤ)) (-n - 1) ∪ Finset.Icc (-n + 1) (K : ℤ) by
        ext m; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega), add_comm]
    have hpos : ∑ m ∈ Finset.Icc (-n + 1) (K : ℤ), x ^ m / ((n : ℂ) + m) =
        x ^ (-n) * cyclotomicHurwitzZetaPartial 1 x 0 K₁ := by
      rw [cyclotomicHurwitzZetaPartial_def, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ (m + n).toNat)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
        (fun k hk ↦ ⟨(k : ℤ) - n, Finset.mem_Icc.mpr ⟨by
            have hk1 : 1 ≤ (k : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hk).1
            linarith,
          by
            have hk2 : (k : ℤ) ≤ (K₁ : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hk).2
            linarith⟩, by rw [sub_add_cancel, Int.toNat_natCast]⟩)
        (fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      have hmn : ((m + n).toNat : ℤ) = m + n := Int.toNat_of_nonneg (by omega)
      have hpow : x ^ m = x ^ (-n) * x ^ (m + n).toNat := by
        rw [← zpow_natCast, hmn, ← zpow_add₀ hx0]; congr 1; ring
      have hden : ((n : ℂ) + (m : ℂ)) = (((m + n).toNat : ℕ) : ℂ) := by
        have h1 : ((m + n : ℤ) : ℂ) = (((m + n).toNat : ℤ) : ℂ) := congrArg Int.cast hmn.symm
        push_cast at h1 ⊢; linear_combination h1
      rw [hpow, hden, mul_div_assoc', add_zero, pow_one]
    have hneg : ∑ m ∈ Finset.Icc (-(K : ℤ)) (-n - 1), x ^ m / ((n : ℂ) + m) =
        -(x ^ (-n) * cyclotomicHurwitzZetaPartial 1 x⁻¹ 0 K₂) := by
      rw [cyclotomicHurwitzZetaPartial_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun m _ ↦ (-m - n).toNat)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
        (fun k hk ↦ ⟨-(k : ℤ) - n, Finset.mem_Icc.mpr ⟨by
            have hk2 : (k : ℤ) ≤ (K₂ : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hk).2
            linarith,
          by
            have hk1 : 1 ≤ (k : ℤ) := Int.ofNat_le.mpr (Finset.mem_Icc.mp hk).1
            linarith⟩, by
          rw [show -(-(k : ℤ) - n) - n = (k : ℤ) by ring, Int.toNat_natCast]⟩)
        (fun m hm ↦ ?_)
      rw [Finset.mem_Icc] at hm
      have hmn : ((-m - n).toNat : ℤ) = -m - n := Int.toNat_of_nonneg (by omega)
      have hpow : x ^ m = x ^ (-n) * x⁻¹ ^ (-m - n).toNat := by
        rw [← zpow_natCast, hmn, inv_zpow, ← zpow_neg, ← zpow_add₀ hx0]; congr 1; ring
      have hden : ((n : ℂ) + (m : ℂ)) = -(((-m - n).toNat : ℕ) : ℂ) := by
        have h1 : ((-m - n : ℤ) : ℂ) = (((-m - n).toNat : ℤ) : ℂ) := congrArg Int.cast hmn.symm
        push_cast at h1 ⊢; linear_combination -h1
      rw [hpow, hden, mul_div_assoc', add_zero, pow_one]; ring
    rw [hpos, hneg]; ring
  have ht1 : Tendsto (fun K : ℕ ↦ cyclotomicHurwitzZetaPartial 1 x 0 ((K : ℤ) + n).toNat)
      atTop (𝓝 (cyclotomicHurwitzZeta 1 x 0)) :=
    hlim1.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + n.natAbs, fun K hK ↦ by omega⟩)
  have ht2 : Tendsto (fun K : ℕ ↦ cyclotomicHurwitzZetaPartial 1 x⁻¹ 0 ((K : ℤ) - n).toNat)
      atTop (𝓝 (cyclotomicHurwitzZeta 1 x⁻¹ 0)) :=
    hlim2.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + n.natAbs, fun K hK ↦ by omega⟩)
  have hlim_et : Tendsto (extendedTrigPartial (n : ℂ) x) atTop
      (𝓝 (x ^ (-n) * (cyclotomicHurwitzZeta 1 x 0 - cyclotomicHurwitzZeta 1 x⁻¹ 0))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact (ht1.sub ht2).const_mul (x ^ (-n)) |>.congr'
      (Filter.eventually_atTop.mpr ⟨n.natAbs + 1, fun K hK ↦ (hcongr K hK).symm⟩)
  rw [extendedTrig_def]
  exact hlim_et.limUnder_eq

private lemma extendedTrig_sub_pole_eq {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) (n : ℤ)
    {s : ℂ} (hs : ‖s - n‖ < 1) :
    extendedTrig s x - x ^ (-n) / (s - n) =
      x ^ (-n) * (cyclotomicHurwitzZeta 1 x (s - n) -
        cyclotomicHurwitzZeta 1 x⁻¹ (-(s - n))) := by
  by_cases hw0 : s - n = 0
  · obtain rfl : s = (n : ℂ) := sub_eq_zero.mp hw0; simpa using extendedTrig_intCast hx hx1 n
  · have hw_int : ∀ k : ℤ, s - n ≠ k := fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hw0 (by simpa using hk)
      · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have hwn : ‖s - n‖ = |(k : ℝ)| := by rw [hk, Complex.norm_intCast]
        linarith
    have hshift : extendedTrig s x = x ^ (-n) * extendedTrig (s - n) x := by
      have h := extendedTrig_sub_intCast (-n) hx hx1 hw_int
      rw [Int.cast_neg] at h; rwa [show s - n - -(n : ℂ) = s by ring] at h
    rw [hshift, extendedTrig_eq_cyclotomicHurwitzZeta_sub hx hx1 hw_int]; ring

/-- **Laurent expansion of `extendedTrig s x` around `n : ℤ`**:
for `‖x‖ = 1, x ≠ 1`, `n : ℤ`, and `0 < ‖s - n‖`, `‖s - n‖ < 1`,
$\mathcal{T}_x(s) - \frac{x^{-n}}{s - n} = \sum_{m=0}^\infty x^{-n}
\bigl((-1)^m \zeta_{\mathrm{cyc}}(m + 1, x, 0) - \zeta_{\mathrm{cyc}}(m + 1, x^{-1}, 0)\bigr)
(s - n)^m$. -/
theorem hasSum_extendedTrig_laurent {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (n : ℤ) {s : ℂ} (_hs0 : 0 < ‖s - n‖) (hs1 : ‖s - n‖ < 1) :
    HasSum (fun m : ℕ ↦ x ^ (-n) *
        ((-1 : ℂ) ^ m * cyclotomicHurwitzZeta (m + 1) x 0 -
          cyclotomicHurwitzZeta (m + 1) x⁻¹ 0) * (s - n) ^ m)
      (extendedTrig s x - x ^ (-n) / (s - n)) := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  let h : ℂ → ℂ := fun w ↦
    x ^ (-n) * (cyclotomicHurwitzZeta 1 x w - cyclotomicHurwitzZeta 1 x⁻¹ (-w))
  have hdiff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_pos : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + w ≠ 0 := fun k hk ↦ by
      have htri := norm_sub_norm_le (k : ℂ) (-w)
      rw [sub_neg_eq_add, Complex.norm_natCast, norm_neg] at htri
      exact norm_pos_iff.mp (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
    have hw_neg : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + (-w) ≠ 0 := fun k hk ↦ by
      have htri := norm_sub_norm_le (k : ℂ) w; rw [Complex.norm_natCast] at htri
      exact norm_pos_iff.mp (by
        rw [show (k : ℂ) + (-w) = (k : ℂ) - w by ring]
        linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
    exact (analyticAt_const.mul ((analyticAt_cyclotomicHurwitzZeta le_rfl hx.le (by simp [hx1])
      hw_pos).sub ((analyticAt_cyclotomicHurwitzZeta le_rfl hxinv.le (by simp [hxinv1])
      hw_neg).comp_of_eq analyticAt_id.neg rfl))).differentiableAt.differentiableWithinAt
  have htay := Complex.hasSum_taylorSeries_on_ball hdiff
    (show s - n ∈ Metric.ball 0 1 by simpa [Metric.mem_ball, dist_zero_right] using hs1)
  have hsub := extendedTrig_sub_pole_eq hx hx1 n hs1
  dsimp only [h] at htay; rw [hsub]
  refine htay.congr_fun fun m ↦ ?_
  have hb0 : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + 0 ≠ 0 := fun k hk ↦ by simpa using by omega
  have hb_neg0 : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + (-0 : ℂ) ≠ 0 := by simpa using hb0
  have hiter1 := iteratedDeriv_cyclotomicHurwitzZeta le_rfl hx.le (by simp [hx1]) hb0 m
  have hiter2 := iteratedDeriv_cyclotomicHurwitzZeta_neg hxinv.le hxinv1 (a := 0) hb_neg0 m
  have hc1 : ContDiffAt ℂ m (fun w ↦ cyclotomicHurwitzZeta 1 x w) 0 :=
    (analyticAt_cyclotomicHurwitzZeta le_rfl hx.le (by simp [hx1]) hb0).contDiffAt
  have hc2 : ContDiffAt ℂ m (fun w ↦ cyclotomicHurwitzZeta 1 x⁻¹ (-w)) 0 :=
    ((analyticAt_cyclotomicHurwitzZeta le_rfl hxinv.le (by simp [hxinv1]) hb_neg0).comp_of_eq
      (by fun_prop) rfl).contDiffAt
  have hiter_h : iteratedDeriv m (fun w ↦
      x ^ (-n) * (cyclotomicHurwitzZeta 1 x w - cyclotomicHurwitzZeta 1 x⁻¹ (-w))) 0 = x ^ (-n) *
      ((-1 : ℂ) ^ m * (m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x 0 -
        (m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x⁻¹ 0) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2, hiter1, hiter2]
    simp only [Nat.add_sub_cancel, tsub_self, Nat.factorial_zero, Nat.cast_one, div_one,
      add_comm 1 m, neg_zero]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, hiter_h]
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  field_simp [hfac_ne]

/-- `MultipleZeta.multiplePolylog` form of `hasSum_extendedTrig_laurent`, separating the $m = 0$
logarithmic constant term. -/
theorem hasSum_extendedTrig_laurent_multiplePolylog {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (n : ℤ) {s : ℂ} (hs0 : 0 < ‖s - n‖) (hs1 : ‖s - n‖ < 1) :
    HasSum (fun m : ℕ ↦ x ^ (-n) *
        ((-1 : ℂ) ^ (m + 1) * MultipleZeta.multiplePolylog [m + 2] x -
          MultipleZeta.multiplePolylog [m + 2] x⁻¹) * (s - n) ^ (m + 1))
      (extendedTrig s x - x ^ (-n) / (s - n) -
        x ^ (-n) * (-Complex.log (1 - x) + Complex.log (1 - x⁻¹))) := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_extendedTrig_laurent hx hx1 n hs0 hs1)
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_one] at h
  rw [cyclotomicHurwitzZeta_one_eq_neg_log_one_sub hx.le hx1,
    cyclotomicHurwitzZeta_one_eq_neg_log_one_sub hxinv.le hxinv1, sub_neg_eq_add] at h
  refine h.congr_fun fun m ↦ ?_
  rw [cyclotomicHurwitzZeta_one_eq_multiplePolylog (Or.inl ⟨by omega, hx.le⟩),
    cyclotomicHurwitzZeta_one_eq_multiplePolylog (Or.inl ⟨by omega, hxinv.le⟩)]

/-- Analyticity of `s ↦ extendedTrig s x - x ^ (-n) / (s - n)` at `s = n`. -/
theorem analyticAt_extendedTrig_sub_pole {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) (n : ℤ) :
    AnalyticAt ℂ (fun s : ℂ ↦ extendedTrig s x - x ^ (-n) / (s - n)) (n : ℂ) := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  have hb0 : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + 0 ≠ 0 := fun k hk ↦ by simpa using by omega
  have ha1 : AnalyticAt ℂ (fun s : ℂ ↦ cyclotomicHurwitzZeta 1 x (s - n)) (n : ℂ) :=
    (analyticAt_cyclotomicHurwitzZeta le_rfl hx.le (by simp [hx1]) hb0).comp_of_eq
      (by fun_prop) (sub_self (n : ℂ))
  have ha2 : AnalyticAt ℂ (fun s : ℂ ↦ cyclotomicHurwitzZeta 1 x⁻¹ (-(s - n))) (n : ℂ) :=
    (analyticAt_cyclotomicHurwitzZeta le_rfl hxinv.le (by simp [hxinv1]) hb0).comp_of_eq
      (by fun_prop) (by simp)
  refine ((analyticAt_const (v := x ^ (-n))).mul (ha1.sub ha2)).congr ?_
  filter_upwards [Metric.ball_mem_nhds (n : ℂ) zero_lt_one] with s hs
  exact (extendedTrig_sub_pole_eq hx hx1 n (by simpa [Metric.mem_ball, dist_eq_norm] using hs)).symm

private lemma residue_extendedTrig_sub_aux {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) (n : ℤ) (a : ℂ) :
    MeromorphicAt (fun s : ℂ ↦ extendedTrig (s - a) x) ((n : ℂ) + a) ∧
      Tendsto (fun s : ℂ ↦ (s - ((n : ℂ) + a)) * extendedTrig (s - a) x)
        (𝓝[≠] ((n : ℂ) + a)) (𝓝 (x ^ (-n))) := by
  set z₀ : ℂ := (n : ℂ) + a
  have hana : AnalyticAt ℂ (fun s : ℂ ↦ extendedTrig (s - a) x - x ^ (-n) / (s - z₀)) z₀ := by
    have h : AnalyticAt ℂ (fun s : ℂ ↦ extendedTrig (s - a) x - x ^ (-n) / ((s - a) - n)) z₀ :=
      (analyticAt_extendedTrig_sub_pole hx hx1 n).comp_of_eq (by fun_prop) (by simp [z₀])
    exact h.congr (Eventually.of_forall fun s ↦ by
      dsimp only; rw [show s - z₀ = (s - a) - (n : ℂ) by simp [z₀]; ring])
  have hmero : MeromorphicAt (fun s : ℂ ↦ extendedTrig (s - a) x) z₀ := by
    have hpole : MeromorphicAt (fun s : ℂ ↦ x ^ (-n) / (s - z₀)) z₀ := by fun_prop
    exact (hana.meromorphicAt.fun_add hpole).congr (Eventually.of_forall fun s ↦ by simp)
  have hev : (fun s : ℂ ↦ (s - z₀) * extendedTrig (s - a) x) =ᶠ[𝓝[≠] z₀]
      fun s : ℂ ↦ x ^ (-n) + (s - z₀) * (extendedTrig (s - a) x - x ^ (-n) / (s - z₀)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - z₀ ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hne]; ring
  have hlim : Tendsto (fun s : ℂ ↦ x ^ (-n) +
      (s - z₀) * (extendedTrig (s - a) x - x ^ (-n) / (s - z₀))) (𝓝 z₀) (𝓝 (x ^ (-n))) := by
    simpa using tendsto_const_nhds.add ((tendsto_id.sub_const z₀).mul hana.continuousAt)
  exact ⟨hmero, (tendsto_congr' hev).mpr (hlim.mono_left nhdsWithin_le_nhds)⟩

/-- Simple-pole residue of `s ↦ extendedTrig (s - a) x` at `s = n + a`:
$\mathrm{Res}_{s = n + a} \mathcal{T}_x(s - a) = x^{-n}$. -/
theorem residue_extendedTrig_sub {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) (n : ℤ) (a : ℂ) :
    TauCeti.Contour.residue (fun s : ℂ ↦ extendedTrig (s - a) x) ((n : ℂ) + a) = x ^ (-n) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (residue_extendedTrig_sub_aux hx hx1 n a).1 (residue_extendedTrig_sub_aux hx hx1 n a).2

/-- Simple-pole residue of `s ↦ extendedTrig (s - a) x * f s` at `s = n + a` when `f` is analytic
at `n + a`:
$\mathrm{Res}_{s = n + a}\bigl(\mathcal{T}_x(s - a) f(s)\bigr) = x^{-n} f(n + a)$. -/
theorem residue_extendedTrig_sub_mul {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) (n : ℤ) (a : ℂ)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ((n : ℂ) + a)) :
    TauCeti.Contour.residue (fun s : ℂ ↦ extendedTrig (s - a) x * f s) ((n : ℂ) + a) =
      x ^ (-n) * f ((n : ℂ) + a) := by
  obtain ⟨hmero, htend⟩ := residue_extendedTrig_sub_aux hx hx1 n a
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hmero.mul hf.meromorphicAt) ?_
  have hmul : (fun s : ℂ ↦ (s - ((n : ℂ) + a)) * (extendedTrig (s - a) x * f s)) =
      fun s : ℂ ↦ ((s - ((n : ℂ) + a)) * extendedTrig (s - a) x) * f s := funext fun s ↦ by ring
  rw [hmul]
  exact htend.mul (hf.continuousAt.mono_left nhdsWithin_le_nhds)

private lemma inv_add_cyclotomicHurwitzZeta_eq_inv_mul {x : ℂ} (hx : ‖x‖ ≤ 1) (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) {b : ℂ} (hb : ∀ k : ℕ, (k : ℂ) + b ≠ 0) :
    b⁻¹ + cyclotomicHurwitzZeta 1 x b = x⁻¹ * cyclotomicHurwitzZeta 1 x (b - 1) := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1 : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + (b - 1) ≠ 0 := fun n hn ↦ by
    have h := hb (n - 1)
    rwa [Nat.cast_sub hn, Nat.cast_one, show (n : ℂ) - 1 + b = (n : ℂ) + (b - 1) by ring] at h
  have hlim1 := (tendsto_cyclotomicHurwitzZetaPartial le_rfl hx (by simp [hx1])
    (fun n _ ↦ hb n)).const_add b⁻¹
  have hlim2 := (tendsto_cyclotomicHurwitzZetaPartial le_rfl hx (by simp [hx1]) hb1).const_mul x⁻¹
  have hcongr : ∀ N : ℕ,
      b⁻¹ + cyclotomicHurwitzZetaPartial 1 x b N =
        x⁻¹ * cyclotomicHurwitzZetaPartial 1 x (b - 1) (N + 1) := by
    intro N; induction N with
    | zero =>
      simp only [cyclotomicHurwitzZetaPartial_zero, add_zero, zero_add,
        cyclotomicHurwitzZetaPartial_succ, pow_one]
      field_simp [hx0, hb0]; ring
    | succ N ih =>
      rw [cyclotomicHurwitzZetaPartial_succ, ← add_assoc, ih,
        cyclotomicHurwitzZetaPartial_succ (N := N + 1), mul_add]
      congr 1
      have hpow : x ^ (N + 1) = x⁻¹ * x ^ (N + 1 + 1) := by
        rw [pow_succ' x (N + 1), ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      rw [hpow, mul_div_assoc',
        show ((N + 1 : ℕ) : ℂ) + 1 + (b - 1) = (N : ℂ) + 1 + b by push_cast; ring]
  exact tendsto_nhds_unique hlim1
    (((tendsto_add_atTop_iff_nat 1).mpr hlim2).congr fun N ↦ (hcongr N).symm)

/-- **Taylor expansion of `s ↦ extendedTrig (s - a) x` around `-n` (`n : ℕ`)**:
for `‖x‖ = 1, x ≠ 1`, `n : ℕ`, `a : ℂ`, `r : ℝ` with `(∀ k : ℤ, r ≤ ‖a + k‖)`, and `‖s + n‖ < r`,
$\mathcal{T}_x(s - a) = \sum_{m=0}^\infty x^n
((-1)^m \zeta_{\mathrm{cyc}}(m + 1, x, -a) - x\,\zeta_{\mathrm{cyc}}(m + 1, x^{-1}, a - 1))
(s + n)^m$. -/
theorem hasSum_extendedTrig_sub_taylor {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    (n : ℕ) (a : ℂ) {r : ℝ} (ha : ∀ k : ℤ, r ≤ ‖a + k‖) {s : ℂ} (hs : ‖s + n‖ < r) :
    HasSum (fun m : ℕ ↦ x ^ n *
        ((-1 : ℂ) ^ m * cyclotomicHurwitzZeta (m + 1) x (-a) -
          x * cyclotomicHurwitzZeta (m + 1) x⁻¹ (a - 1)) * (s + n) ^ m)
      (extendedTrig (s - a) x) := by
  obtain ⟨hxinv, hxinv1⟩ := inv_norm_and_ne_one hx hx1
  have hxinv0 : x⁻¹ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : 0 < r := (norm_nonneg (s + n)).trans_lt hs
  have ha_pos : ∀ {w : ℂ}, ‖w‖ < r → ∀ k : ℕ, 1 ≤ k → (k : ℂ) + (w - a) ≠ 0 := by
    intro w hw k _
    have htri := norm_sub_norm_le (a + ((-k : ℤ) : ℂ)) w
    rw [show a + ((-k : ℤ) : ℂ) - w = -((k : ℂ) + (w - a)) by push_cast; ring, norm_neg] at htri
    exact norm_pos_iff.mp (by linarith [ha (-k)])
  have ha_neg : ∀ {w : ℂ}, ‖w‖ < r → ∀ k : ℕ, 1 ≤ k → (k : ℂ) + (a - 1 - w) ≠ 0 := by
    intro w hw k _
    have htri := norm_sub_norm_le (a + ((k - 1 : ℤ) : ℂ)) w
    rw [show a + ((k - 1 : ℤ) : ℂ) - w = (k : ℂ) + (a - 1 - w) by push_cast; ring] at htri
    exact norm_pos_iff.mp (by linarith [ha (k - 1)])
  let g : ℂ → ℂ := fun w ↦
    x ^ n * (cyclotomicHurwitzZeta 1 x (w - a) - x * cyclotomicHurwitzZeta 1 x⁻¹ (a - 1 - w))
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    have ha1 := (analyticAt_cyclotomicHurwitzZeta le_rfl hx.le (by simp [hx1])
      (ha_pos hw)).comp_of_eq (AnalyticAt.fun_sub analyticAt_id analyticAt_const) rfl
    have ha2 := (analyticAt_cyclotomicHurwitzZeta le_rfl hxinv.le (by simp [hxinv1])
      (ha_neg hw)).comp_of_eq (AnalyticAt.fun_sub analyticAt_const analyticAt_id) rfl
    exact (analyticAt_const.mul
      (ha1.sub (analyticAt_const.mul ha2))).differentiableAt.differentiableWithinAt
  have htay := Complex.hasSum_taylorSeries_on_ball hdiff
    (show s + n ∈ Metric.ball 0 r by simpa [Metric.mem_ball, dist_zero_right] using hs)
  have heq_g : extendedTrig (s - a) x = g (s + n) := by
    set w : ℂ := s + n
    have hwa_int : ∀ k : ℤ, w - a ≠ k := fun k hk ↦ by
      have htri := norm_sub_norm_le (a + (k : ℂ)) w
      rw [show a + (k : ℂ) - w = 0 by rw [← hk]; ring, norm_zero] at htri
      linarith [ha k]
    have hshift : extendedTrig (s - a) x = x ^ n * extendedTrig (w - a) x := by
      have h := extendedTrig_sub_intCast (n : ℤ) hx hx1 hwa_int
      rwa [show (w - a) - (n : ℤ) = s - a by simp [w]; ring, zpow_natCast] at h
    rw [hshift, extendedTrig_eq_cyclotomicHurwitzZeta_sub hx hx1 hwa_int]
    have haw_nat : ∀ k : ℕ, (k : ℂ) + (a - w) ≠ 0 := fun k hk ↦ by
      have h1 : w - a = ((k : ℤ) : ℂ) := by rw [Int.cast_natCast]; linear_combination -hk
      exact hwa_int k h1
    have hshift_inv := inv_add_cyclotomicHurwitzZeta_eq_inv_mul hxinv.le hxinv0 hxinv1 haw_nat
    rw [inv_inv, show a - w - 1 = a - 1 - w by ring] at hshift_inv
    dsimp only [g]
    rw [show (w - a)⁻¹ = -(a - w)⁻¹ by rw [← neg_sub a w, inv_neg],
      show -(w - a) = a - w by ring]
    congr 1; linear_combination -hshift_inv
  have htay' : HasSum (fun m : ℕ ↦ x ^ n *
      ((-1 : ℂ) ^ m * cyclotomicHurwitzZeta (m + 1) x (-a) -
        x * cyclotomicHurwitzZeta (m + 1) x⁻¹ (a - 1)) * (s + n) ^ m) (g (s + n)) := by
    refine htay.congr_fun fun m ↦ ?_
    have hb_pos0 : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + (-a) ≠ 0 := fun k hk ↦ by
      simpa using ha_pos (by simpa using hr : ‖(0 : ℂ)‖ < r) k hk
    have hb_neg0 : ∀ k : ℕ, 1 ≤ k → (k : ℂ) + (a - 1) ≠ 0 := fun k hk ↦ by
      simpa using ha_neg (by simpa using hr : ‖(0 : ℂ)‖ < r) k hk
    have hc1 : ContDiffAt ℂ m (fun w ↦ cyclotomicHurwitzZeta 1 x (w - a)) 0 :=
      ((analyticAt_cyclotomicHurwitzZeta le_rfl hx.le (by simp [hx1]) hb_pos0).comp_of_eq
        (AnalyticAt.fun_sub analyticAt_id analyticAt_const) (zero_sub a)).contDiffAt
    have hc2 : ContDiffAt ℂ m (fun w ↦ x * cyclotomicHurwitzZeta 1 x⁻¹ (a - 1 - w)) 0 :=
      ((analyticAt_const (v := x)).mul ((analyticAt_cyclotomicHurwitzZeta le_rfl hxinv.le
        (by simp [hxinv1]) hb_neg0).comp_of_eq
        (AnalyticAt.fun_sub analyticAt_const analyticAt_id) (sub_zero (a - 1)))).contDiffAt
    have hiter1 : iteratedDeriv m (fun w ↦ cyclotomicHurwitzZeta 1 x (w - a)) 0 =
        (-1 : ℂ) ^ m * (m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x (-a) := by
      rw [iteratedDeriv_comp_sub_const]; dsimp only
      rw [zero_sub, iteratedDeriv_cyclotomicHurwitzZeta le_rfl hx.le (by simp [hx1]) hb_pos0 m]
      simp [add_comm 1 m]
    have hiter2 : iteratedDeriv m (fun w ↦ cyclotomicHurwitzZeta 1 x⁻¹ (a - 1 - w)) 0 =
        (m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x⁻¹ (a - 1) := by
      rw [iteratedDeriv_comp_const_sub]; dsimp only
      rw [sub_zero, smul_eq_mul,
        iteratedDeriv_cyclotomicHurwitzZeta le_rfl hxinv.le (by simp [hxinv1]) hb_neg0 m]
      simp only [Nat.add_sub_cancel, tsub_self, Nat.factorial_zero, Nat.cast_one, div_one,
        add_comm 1 m]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m),
        one_mul]
    have hiter_g : iteratedDeriv m g 0 = x ^ n *
        ((-1 : ℂ) ^ m * (m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x (-a) -
          x * ((m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x⁻¹ (a - 1))) := by
      dsimp only [g]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2,
        iteratedDeriv_const_mul_field, hiter1, hiter2]
    dsimp only [g] at hiter_g ⊢
    rw [sub_zero, smul_eq_mul, smul_eq_mul, hiter_g]
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    field_simp [hfac_ne]
  rw [heq_g]; exact htay'

/-- Benchmark evaluation: $\mathcal{T}_{-1}(-1/2) = -\pi$. -/
theorem extendedTrig_neg_one_half_neg_one :
    extendedTrig (-1 / 2 : ℂ) (-1 : ℂ) = -(Real.pi : ℂ) := by
  nth_rw 2 [← Complex.exp_pi_mul_I]
  rw [extendedTrig_exp_I_mul Real.pi_pos (by linarith [Real.pi_pos]) (fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [div_re, neg_re, one_re, re_ofNat, neg_im, one_im, neg_zero, im_ofNat, zero_mul,
      normSq_ofNat, intCast_re] at hre
    have h2 : (-1 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (-1 : ℝ) = 2 * n)
    omega)]
  simp only [sub_self, zero_mul, Complex.exp_zero, mul_one]
  rw [show (Real.pi : ℂ) * (-1 / 2 : ℂ) = -((Real.pi : ℂ) / 2) by ring,
    Complex.sin_neg, Complex.sin_pi_div_two, div_neg, div_one]

end Complex

end
