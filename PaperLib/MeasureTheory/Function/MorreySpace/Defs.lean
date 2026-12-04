module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Generalized Morrey Weights, Ball-Growth Measures, Seminorms, and Indicator Bounds

This module defines generalized Morrey weight profiles $\mathcal{G}_{n,p}$, upper and lower
$n$-dimensional ball-growth conditions on pseudometric measure spaces, extended and real generalized
Morrey seminorms (together with classical bounded-domain Morrey seminorms), elementary scaling and
local $L^p$ properties, and sharp two-sided seminorm bounds for metric ball indicators.

## Main definitions

* `PaperLib.MeasureTheory.IsPosOnIoi`, `PaperLib.MeasureTheory.IsMorreyWeight`: positivity on
  $(0, \infty)$ and the generalized Morrey weight class $\mathcal{G}_{n,p}$ ($n > 0$,
  $1 \le p < \infty$).
* `PaperLib.MeasureTheory.HasBallGrowth`, `PaperLib.MeasureTheory.HasLowerBallGrowthAt`: upper and
  lower $n$-dimensional ball-growth conditions on pseudometric measure spaces.
* `PaperLib.MeasureTheory.eGenMorreySeminorm`, `PaperLib.MeasureTheory.genMorreySeminorm`,
  `PaperLib.MeasureTheory.MemGenMorrey`, `PaperLib.MeasureTheory.eDomainMorreySeminorm`,
  `PaperLib.MeasureTheory.domainMorreySeminorm`, `PaperLib.MeasureTheory.MemDomainMorrey`:
  extended and real generalized and bounded-domain Morrey seminorms and membership predicates.

## Main results

* `PaperLib.MeasureTheory.IsMorreyWeight.exists_almostDecreasing_lower`,
  `PaperLib.MeasureTheory.IsMorreyWeight.doubling`, `PaperLib.MeasureTheory.isMorreyWeight_rpow`,
  `PaperLib.MeasureTheory.IsMorreyWeight.mul`, `PaperLib.MeasureTheory.IsMorreyWeight.sq`,
  `PaperLib.MeasureTheory.not_isMorreyWeight_id`, and
  `PaperLib.MeasureTheory.not_isMorreyWeight_rpow_neg_two`: structural and closure properties of
  $\mathcal{G}_{n,p}$.
* `PaperLib.MeasureTheory.HasBallGrowth.measure_singleton_eq_zero`,
  `PaperLib.MeasureTheory.HasBallGrowth.nullSingletonClass`,
  `PaperLib.MeasureTheory.HasBallGrowth.measure_ball_lt_top`,
  `PaperLib.MeasureTheory.HasBallGrowth.isLocallyFiniteMeasure`,
  `PaperLib.MeasureTheory.hasBallGrowth_volume_euclidean`, and
  `PaperLib.MeasureTheory.hasLowerBallGrowthAt_volume_euclidean`: consequences and Euclidean
  instances of $n$-ball growth.
* `PaperLib.MeasureTheory.rpow_setLIntegral_enorm_ball_le_eGenMorreySeminorm`,
  `PaperLib.MeasureTheory.setLIntegral_enorm_rpow_ball_le_eGenMorreySeminorm`, and
  `PaperLib.MeasureTheory.MemGenMorrey.memLp_ball`: ball $L^p$ estimates for generalized Morrey
  functions.
* `PaperLib.MeasureTheory.eGenMorreySeminorm_indicator_ball_le`,
  `PaperLib.MeasureTheory.le_eGenMorreySeminorm_indicator_ball`,
  `PaperLib.MeasureTheory.genMorreySeminorm_indicator_ball_bounds`: two-sided generalized Morrey
  seminorm bounds for ball indicator functions.

## References

* C. B. Morrey, *On the Solutions of Quasi-Linear Elliptic Partial Differential Equations*, Trans.
  Amer. Math. Soc. 43 (1938), 126–166, `doi:10.1090/s0002-9947-1938-1501936-8`.
* T. Mizuhara, *Boundedness of some classical operators on generalized Morrey spaces*, in
  *Harmonic Analysis*, ICM-90 Satellite Conference Proceedings, Springer, 1991, 183–189,
  `doi:10.1007/978-4-431-68168-7_16`.
* E. Nakai, *Hardy–Littlewood Maximal Operator, Singular Integral Operators and the Riesz
  Potentials on Generalized Morrey Spaces*, Math. Nachr. 166 (1994), 95–103,
  `doi:10.1002/mana.19941660108`.
* Y. Sawano, G. Di Fazio, and D. I. Hakim, *Morrey Spaces*, CRC Press, 2020,
  `doi:10.1201/9780429085925`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Generalized Morrey weights -/

/-- Typeclass asserting that a radial weight `φ : ℝ → ℝ` is strictly positive on `(0, ∞)`. -/
class IsPosOnIoi (φ : ℝ → ℝ) : Prop where
  /-- Strict positivity of `φ r` for every positive radius `r > 0`. -/
  pos : ∀ ⦃r : ℝ⦄, 0 < r → 0 < φ r

/-- Real power profiles `r ↦ r ^ α` are strictly positive on `(0, ∞)`. -/
instance instIsPosOnIoiRpow (α : ℝ) : IsPosOnIoi (fun r ↦ r ^ α) :=
  ⟨fun _ hr ↦ Real.rpow_pos_of_pos hr α⟩

/-- Pointwise products of positive profiles on `(0, ∞)` remain positive on `(0, ∞)`. -/
instance instIsPosOnIoiMul {φ₁ φ₂ : ℝ → ℝ} [IsPosOnIoi φ₁] [IsPosOnIoi φ₂] :
    IsPosOnIoi (fun r ↦ φ₁ r * φ₂ r) :=
  ⟨fun _ hr ↦ mul_pos (IsPosOnIoi.pos hr) (IsPosOnIoi.pos hr)⟩

/-- Generalized Morrey weight class $\mathcal{G}_{n,p}$ (`0 < n`, `1 ≤ p`). -/
def IsMorreyWeight (n p : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < n ∧ 1 ≤ p ∧ (∀ r > 0, 0 < φ r) ∧
    (∃ C₁ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → φ s ≤ C₁ * φ r) ∧
    (∃ C₂ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → r ^ (n / p) * φ r ≤ C₂ * (s ^ (n / p) * φ s))

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsMorreyWeight`. -/
theorem isMorreyWeight_def (n p : ℝ) (φ : ℝ → ℝ) :
    IsMorreyWeight n p φ = (0 < n ∧ 1 ≤ p ∧ (∀ r > 0, 0 < φ r) ∧
      (∃ C₁ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → φ s ≤ C₁ * φ r) ∧
      (∃ C₂ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
        r ^ (n / p) * φ r ≤ C₂ * (s ^ (n / p) * φ s))) := (rfl)

/-- Unfolding `iff` for `PaperLib.MeasureTheory.IsMorreyWeight`. -/
@[grind =] theorem isMorreyWeight_iff {n p : ℝ} {φ : ℝ → ℝ} :
    IsMorreyWeight n p φ ↔ 0 < n ∧ 1 ≤ p ∧ (∀ r > 0, 0 < φ r) ∧
      (∃ C₁ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → φ s ≤ C₁ * φ r) ∧
      (∃ C₂ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s →
        r ^ (n / p) * φ r ≤ C₂ * (s ^ (n / p) * φ s)) := (Iff.rfl)

/-- Dimension scale positivity `0 < n` for a generalized Morrey weight. -/
theorem IsMorreyWeight.n_pos {n p : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n p φ) : 0 < n := h.1

/-- Integrability exponent bound `1 ≤ p` for a generalized Morrey weight. -/
theorem IsMorreyWeight.one_le_p {n p : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n p φ) : 1 ≤ p := h.2.1

/-- Strict positivity `0 < φ r` on `(0, ∞)` for a generalized Morrey weight. -/
theorem IsMorreyWeight.pos {n p : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n p φ) ⦃r : ℝ⦄ (hr : 0 < r) :
    0 < φ r := h.2.2.1 r hr

/-- Every generalized Morrey weight defines an `IsPosOnIoi` instance. -/
theorem IsMorreyWeight.isPosOnIoi {n p : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n p φ) :
    IsPosOnIoi φ := ⟨h.pos⟩

/-- Almost-decreasing upper bound `φ s ≤ C₁ * φ r` for `0 < r ≤ s`. -/
theorem IsMorreyWeight.almostDecreasing {n p : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n p φ) :
    ∃ C₁ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → φ s ≤ C₁ * φ r := h.2.2.2.1

/-- Almost-increasing scale bound `r ^ (n / p) * φ r ≤ C₂ * (s ^ (n / p) * φ s)` for `0 < r ≤ s`. -/
theorem IsMorreyWeight.almostIncreasing {n p : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n p φ) :
    ∃ C₂ > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → r ^ (n / p) * φ r ≤ C₂ * (s ^ (n / p) * φ s) :=
  h.2.2.2.2

/-- Equivalent lower-bound form `c * φ s ≤ φ r` (`c = C₁⁻¹ > 0`) of almost-decreasingness. -/
theorem IsMorreyWeight.exists_almostDecreasing_lower {n p : ℝ} {φ : ℝ → ℝ}
    (h : IsMorreyWeight n p φ) :
    ∃ c > 0, ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → c * φ s ≤ φ r := by
  obtain ⟨C₁, hC₁, hdec⟩ := h.almostDecreasing
  exact ⟨C₁⁻¹, inv_pos.mpr hC₁, fun r s hr hrs ↦
    (mul_le_mul_of_nonneg_left (hdec hr hrs) (inv_nonneg.mpr hC₁.le)).trans_eq
      (inv_mul_cancel_left₀ hC₁.ne' (φ r))⟩

/-- **Dyadic doubling property of generalized Morrey weights**: `1 / C ≤ φ r / φ s ≤ C` whenever
`r, s > 0` satisfy `1 / 2 ≤ r / s ≤ 2`. -/
theorem IsMorreyWeight.doubling {n p : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n p φ) :
    ∃ C > 0, ∀ ⦃r s : ℝ⦄, 0 < r → 0 < s → 1 / 2 ≤ r / s → r / s ≤ 2 →
      1 / C ≤ φ r / φ s ∧ φ r / φ s ≤ C := by
  obtain ⟨C₁, hC₁, hdec⟩ := h.almostDecreasing
  obtain ⟨C₂, hC₂, hinc⟩ := h.almostIncreasing
  have hnp : 0 ≤ n / p := div_nonneg h.n_pos.le (zero_le_one.trans h.one_le_p)
  let C := max C₁ (C₂ * 2 ^ (n / p))
  have hC : 0 < C := lt_max_of_lt_left hC₁
  have h_upper : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → 1 / 2 ≤ u / v → φ u ≤ C * φ v := by
    intro u v hu hv huv
    rcases le_total v u with hvu | huv_le
    · exact (hdec hv hvu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.pos hv).le)
    · have hv2u : v ≤ 2 * u := by linarith [(le_div_iff₀ hv).mp huv]
      have hrpow : v ^ (n / p) ≤ 2 ^ (n / p) * u ^ (n / p) :=
        (Real.rpow_le_rpow hv.le hv2u hnp).trans_eq (Real.mul_rpow zero_le_two hu.le)
      have hstep : u ^ (n / p) * φ u ≤ u ^ (n / p) * (C * φ v) := by
        calc u ^ (n / p) * φ u ≤ C₂ * (v ^ (n / p) * φ v) := hinc hu huv_le
          _ ≤ C₂ * ((2 ^ (n / p) * u ^ (n / p)) * φ v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow (h.pos hv).le) hC₂.le
          _ = u ^ (n / p) * ((C₂ * 2 ^ (n / p)) * φ v) := by ring
          _ ≤ u ^ (n / p) * (C * φ v) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.pos hv).le)
            (Real.rpow_pos_of_pos hu _).le
      exact le_of_mul_le_mul_left hstep (Real.rpow_pos_of_pos hu (n / p))
  refine ⟨C, hC, fun r s hr hs hrs₁ hrs₂ ↦ ⟨?_, (div_le_iff₀ (h.pos hs)).mpr (h_upper hr hs hrs₁)⟩⟩
  have hsr₁ : 1 / 2 ≤ s / r := by
    rw [div_le_div_iff₀ zero_lt_two hr]; linarith [(div_le_iff₀ hs).mp hrs₂]
  rw [div_le_div_iff₀ hC (h.pos hs)]; linarith [h_upper hs hr hsr₁]

/-- **Classical power Morrey weights**: for `0 < n`, `1 ≤ p`, and `0 ≤ lam ≤ n`,
`r ↦ r ^ ((lam - n) / p)` belongs to $\mathcal{G}_{n,p}$. -/
theorem isMorreyWeight_rpow {n p lam : ℝ} (hn : 0 < n) (hp : 1 ≤ p) (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ n) : IsMorreyWeight n p (fun r ↦ r ^ ((lam - n) / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨hn, hp, fun r hr ↦ Real.rpow_pos_of_pos hr _, ⟨1, zero_lt_one, fun r s hr hrs ↦ ?_⟩,
    ⟨1, zero_lt_one, fun r s hr hrs ↦ ?_⟩⟩
  · rw [one_mul]
    exact Real.rpow_le_rpow_of_nonpos hr hrs
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hp_pos.le)
  · rw [one_mul, ← Real.rpow_add hr, ← Real.rpow_add (hr.trans_le hrs),
      show n / p + (lam - n) / p = lam / p by ring]
    exact Real.rpow_le_rpow hr.le hrs (div_nonneg hlam₀ hp_pos.le)

/-- **Product of generalized Morrey weights**: if `φ₁ ∈ 𝒢_{n,p}` and `φ₂ ∈ 𝒢_{n,q}` with
`1 / p + 1 / q = 1`, then `φ₁ * φ₂ ∈ 𝒢_{n,1}`. -/
theorem IsMorreyWeight.mul {n p q : ℝ} {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsMorreyWeight n p φ₁)
    (h₂ : IsMorreyWeight n q φ₂) (hpq : 1 / p + 1 / q = 1) :
    IsMorreyWeight n 1 (fun r ↦ φ₁ r * φ₂ r) := by
  obtain ⟨C₁₁, hC₁₁, hdec₁⟩ := h₁.almostDecreasing
  obtain ⟨C₁₂, hC₁₂, hdec₂⟩ := h₂.almostDecreasing
  obtain ⟨C₂₁, hC₂₁, hinc₁⟩ := h₁.almostIncreasing
  obtain ⟨C₂₂, hC₂₂, hinc₂⟩ := h₂.almostIncreasing
  refine ⟨h₁.n_pos, le_rfl, fun r hr ↦ mul_pos (h₁.pos hr) (h₂.pos hr),
    ⟨C₁₁ * C₁₂, mul_pos hC₁₁ hC₁₂, fun r s hr hrs ↦ ?_⟩,
    ⟨C₂₁ * C₂₂, mul_pos hC₂₁ hC₂₂, fun r s hr hrs ↦ ?_⟩⟩
  · calc φ₁ s * φ₂ s ≤ (C₁₁ * φ₁ r) * (C₁₂ * φ₂ r) :=
        mul_le_mul (hdec₁ hr hrs) (hdec₂ hr hrs) (h₂.pos (hr.trans_le hrs)).le
          (mul_pos hC₁₁ (h₁.pos hr)).le
      _ = C₁₁ * C₁₂ * (φ₁ r * φ₂ r) := by ring
  · have hs : 0 < s := hr.trans_le hrs
    have hsplit : ∀ (u : ℝ), 0 < u → u ^ (n / 1) = u ^ (n / p) * u ^ (n / q) := fun u hu ↦ by
      rw [← Real.rpow_add hu]; congr 1
      calc n / 1 = n * (1 / p + 1 / q) := by rw [hpq, div_one, mul_one]
        _ = n / p + n / q := by ring
    calc r ^ (n / 1) * (φ₁ r * φ₂ r)
        = (r ^ (n / p) * φ₁ r) * (r ^ (n / q) * φ₂ r) := by rw [hsplit r hr]; ring
      _ ≤ (C₂₁ * (s ^ (n / p) * φ₁ s)) * (C₂₂ * (s ^ (n / q) * φ₂ s)) :=
        mul_le_mul (hinc₁ hr hrs) (hinc₂ hr hrs)
          (mul_pos (Real.rpow_pos_of_pos hr _) (h₂.pos hr)).le
          (mul_pos hC₂₁ (mul_pos (Real.rpow_pos_of_pos hs _) (h₁.pos hs))).le
      _ = C₂₁ * C₂₂ * (s ^ (n / 1) * (φ₁ s * φ₂ s)) := by rw [hsplit s hs]; ring

/-- **Square of an $L^2$ generalized Morrey weight**: if `φ ∈ 𝒢_{n,2}`, then `φ ^ 2 ∈ 𝒢_{n,1}`. -/
theorem IsMorreyWeight.sq {n : ℝ} {φ : ℝ → ℝ} (h : IsMorreyWeight n 2 φ) :
    IsMorreyWeight n 1 (fun r ↦ φ r ^ 2) := by
  simpa only [pow_two] using h.mul h (by norm_num)

/-- Negative benchmark: `r ↦ r` is not a Morrey weight in $\mathcal{G}_{1,1}$. -/
theorem not_isMorreyWeight_id : ¬ IsMorreyWeight 1 1 (fun r ↦ r) := fun h ↦ by
  obtain ⟨C₁, hC₁, hdec⟩ := h.almostDecreasing
  linarith [hdec zero_lt_one (by linarith : (1 : ℝ) ≤ C₁ + 1)]

/-- Negative benchmark: `r ↦ r ^ (-2 : ℝ)` is not a Morrey weight in $\mathcal{G}_{1,1}$. -/
theorem not_isMorreyWeight_rpow_neg_two : ¬ IsMorreyWeight 1 1 (fun r ↦ r ^ (-2 : ℝ)) := fun h ↦ by
  obtain ⟨C₂, hC₂, hinc⟩ := h.almostIncreasing
  let r := (C₂ + 1)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hbad := hinc hr (inv_le_one_of_one_le₀ (by linarith))
  have hleft : r ^ ((1 : ℝ) / 1) * r ^ (-2 : ℝ) = C₂ + 1 := by
    rw [← Real.rpow_add hr, show (1 : ℝ) / 1 + (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    exact inv_inv (C₂ + 1)
  have hright : C₂ * ((1 : ℝ) ^ ((1 : ℝ) / 1) * (1 : ℝ) ^ (-2 : ℝ)) = C₂ := by norm_num
  linarith [hbad, hleft, hright]

/-! ### Upper and lower ball-growth conditions on pseudometric measure spaces -/

section BallGrowth

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Upper $n$-ball growth `μ (Metric.ball a r) ≤ ENNReal.ofReal (C * r ^ n)` (`0 < n`, `0 < C`). -/
def HasBallGrowth (μ : Measure X) (n : ℝ) : Prop :=
  0 < n ∧ ∃ C > 0, ∀ (a : X) ⦃r : ℝ⦄, 0 < r → μ (Metric.ball a r) ≤ ENNReal.ofReal (C * r ^ n)

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasBallGrowth`. -/
theorem hasBallGrowth_def (μ : Measure X) (n : ℝ) :
    HasBallGrowth μ n = (0 < n ∧ ∃ C > 0, ∀ (a : X) ⦃r : ℝ⦄, 0 < r →
      μ (Metric.ball a r) ≤ ENNReal.ofReal (C * r ^ n)) := (rfl)

/-- Unfolding `iff` for `PaperLib.MeasureTheory.HasBallGrowth`. -/
@[grind =] theorem hasBallGrowth_iff {μ : Measure X} {n : ℝ} :
    HasBallGrowth μ n ↔ 0 < n ∧ ∃ C > 0, ∀ (a : X) ⦃r : ℝ⦄, 0 < r →
      μ (Metric.ball a r) ≤ ENNReal.ofReal (C * r ^ n) := (Iff.rfl)

/-- Dimension exponent positivity `0 < n` under `HasBallGrowth μ n`. -/
theorem HasBallGrowth.n_pos {μ : Measure X} {n : ℝ} (h : HasBallGrowth μ n) : 0 < n := h.1

/-- Existence of a positive upper ball-growth constant `C > 0`. -/
theorem HasBallGrowth.exists_bound {μ : Measure X} {n : ℝ} (h : HasBallGrowth μ n) :
    ∃ C > 0, ∀ (a : X) ⦃r : ℝ⦄, 0 < r → μ (Metric.ball a r) ≤ ENNReal.ofReal (C * r ^ n) := h.2

/-- Every singleton has measure zero under upper $n$-ball growth (`0 < n`). -/
theorem HasBallGrowth.measure_singleton_eq_zero {μ : Measure X} {n : ℝ} (h : HasBallGrowth μ n)
    (x : X) : μ {x} = 0 := by
  obtain ⟨C, hC, hball⟩ := h.exists_bound
  have hfin : μ {x} ≠ ⊤ :=
    (((measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))).trans
      (hball x zero_lt_one)).trans_lt ENNReal.ofReal_lt_top).ne
  by_contra h0
  have hm : 0 < (μ {x}).toReal := ENNReal.toReal_pos h0 hfin
  let r : ℝ := ((μ {x}).toReal / (2 * C)) ^ (1 / n)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hm (by positivity)) _
  have hle := (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))).trans
    (hball x hr)
  have hcalc : C * r ^ n = (μ {x}).toReal / 2 := by
    rw [← Real.rpow_mul (div_pos hm (by positivity)).le, one_div_mul_cancel h.n_pos.ne',
      Real.rpow_one]
    field_simp
  rw [hcalc] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

/-- A measure satisfying upper $n$-ball growth assigns zero measure to singletons. -/
theorem HasBallGrowth.nullSingletonClass {μ : Measure X} {n : ℝ} (h : HasBallGrowth μ n) :
    NullSingletonClass μ := ⟨h.measure_singleton_eq_zero⟩

/-- Every open metric ball has finite measure under upper $n$-ball growth. -/
theorem HasBallGrowth.measure_ball_lt_top {μ : Measure X} {n : ℝ} (h : HasBallGrowth μ n)
    (a : X) (r : ℝ) : μ (Metric.ball a r) < ⊤ := by
  obtain hr | hr := le_or_gt r 0
  · simp [Metric.ball_eq_empty.mpr hr]
  · obtain ⟨C, _, hC⟩ := h.exists_bound; exact (hC a hr).trans_lt ENNReal.ofReal_lt_top

/-- Every measure satisfying upper $n$-ball growth is locally finite. -/
theorem HasBallGrowth.isLocallyFiniteMeasure {μ : Measure X} {n : ℝ} (h : HasBallGrowth μ n) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, h.measure_ball_lt_top x 1⟩⟩

/-- Pointwise *lower $n$-ball growth* at `a₀ : X`. -/
def HasLowerBallGrowthAt (μ : Measure X) (n : ℝ) (a₀ : X) : Prop :=
  ∃ c > 0, ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (c * r ^ n) ≤ μ (Metric.ball a₀ r)

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasLowerBallGrowthAt`. -/
theorem hasLowerBallGrowthAt_def (μ : Measure X) (n : ℝ) (a₀ : X) :
    HasLowerBallGrowthAt μ n a₀ =
      (∃ c > 0, ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (c * r ^ n) ≤ μ (Metric.ball a₀ r)) := (rfl)

/-- Unfolding `iff` for `PaperLib.MeasureTheory.HasLowerBallGrowthAt`. -/
@[grind =] theorem hasLowerBallGrowthAt_iff {μ : Measure X} {n : ℝ} {a₀ : X} :
    HasLowerBallGrowthAt μ n a₀ ↔
      ∃ c > 0, ∀ ⦃r : ℝ⦄, 0 < r →
        ENNReal.ofReal (c * r ^ n) ≤ μ (Metric.ball a₀ r) := (Iff.rfl)

end BallGrowth

private lemma volume_ball_euclidean_eq {d : ℕ} [NeZero d] (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    volume (Metric.ball a r) =
      ENNReal.ofReal ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        r ^ (d : ℝ)) := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact NeZero.pos d
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos hpos
  rw [Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin, Real.rpow_natCast,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    mul_comm]

/-- Lebesgue `volume` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfies upper `d`-ball growth. -/
theorem hasBallGrowth_volume_euclidean {d : ℕ} [NeZero d] :
    HasBallGrowth (volume : Measure (EuclideanSpace ℝ (Fin d))) (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (NeZero.pos d),
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal,
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      measure_ball_lt_top.ne,
    fun a _ hr ↦ (volume_ball_euclidean_eq a hr).le⟩

/-- Lebesgue `volume` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) satisfies lower `d`-ball growth at
every base point `a₀`. -/
theorem hasLowerBallGrowthAt_volume_euclidean {d : ℕ} [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d)) :
    HasLowerBallGrowthAt (volume : Measure (EuclideanSpace ℝ (Fin d))) (d : ℝ) a₀ :=
  ⟨(volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal,
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      measure_ball_lt_top.ne,
    fun _ hr ↦ (volume_ball_euclidean_eq a₀ hr).ge⟩

/-! ### Generalized and bounded-domain Morrey seminorms -/

section Seminorm

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]

/-- Extended generalized Morrey seminorm $\|f\|_{\mathcal{M}^{p,\phi}(\mu)} \in [0, \infty]$. -/
def eGenMorreySeminorm (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) : ℝ≥0∞ :=
  ⨆ (a : X) (r : ℝ) (_ : 0 < r),
    (ENNReal.ofReal (φ r))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.MeasureTheory.eGenMorreySeminorm`. -/
theorem eGenMorreySeminorm_def (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) :
    eGenMorreySeminorm n p φ μ f = ⨆ (a : X) (r : ℝ) (_ : 0 < r),
      (ENNReal.ofReal (φ r))⁻¹ *
        (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := (rfl)

/-- Real-valued generalized Morrey seminorm `(eGenMorreySeminorm n p φ μ f).toReal`. -/
def genMorreySeminorm (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) : ℝ :=
  (eGenMorreySeminorm n p φ μ f).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.genMorreySeminorm`. -/
theorem genMorreySeminorm_def (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) :
    genMorreySeminorm n p φ μ f = (eGenMorreySeminorm n p φ μ f).toReal := (rfl)

/-- Membership in the generalized Morrey class (`AEStronglyMeasurable` and `< ⊤`). -/
def MemGenMorrey (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) : Prop :=
  AEStronglyMeasurable f μ ∧ eGenMorreySeminorm n p φ μ f < ⊤

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemGenMorrey`. -/
theorem memGenMorrey_def (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) :
    MemGenMorrey n p φ μ f = (AEStronglyMeasurable f μ ∧ eGenMorreySeminorm n p φ μ f < ⊤) := (rfl)

@[simp, grind =] theorem memGenMorrey_iff {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X} {f : X → E} :
    MemGenMorrey n p φ μ f ↔
      AEStronglyMeasurable f μ ∧ eGenMorreySeminorm n p φ μ f < ⊤ := (Iff.rfl)

/-- Nonnegativity of the real generalized Morrey seminorm. -/
theorem genMorreySeminorm_nonneg (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) :
    0 ≤ genMorreySeminorm n p φ μ f := ENNReal.toReal_nonneg

/-- Almost-everywhere congruence invariance of `eGenMorreySeminorm`. -/
theorem eGenMorreySeminorm_congr_ae {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X} {f g : X → E}
    (hfg : f =ᵐ[μ] g) : eGenMorreySeminorm n p φ μ f = eGenMorreySeminorm n p φ μ g := by
  simp only [eGenMorreySeminorm_def]
  refine iSup_congr fun a ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  congr 3
  exact lintegral_congr_ae ((ae_restrict_of_ae hfg).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere congruence invariance of `genMorreySeminorm`. -/
theorem genMorreySeminorm_congr_ae {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X} {f g : X → E}
    (hfg : f =ᵐ[μ] g) : genMorreySeminorm n p φ μ f = genMorreySeminorm n p φ μ g := by
  rw [genMorreySeminorm_def, genMorreySeminorm_def, eGenMorreySeminorm_congr_ae hfg]

/-- Almost-everywhere congruence stability of `MemGenMorrey`. -/
theorem MemGenMorrey.congr_ae {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X} {f g : X → E}
    (hf : MemGenMorrey n p φ μ f) (hfg : f =ᵐ[μ] g) : MemGenMorrey n p φ μ g :=
  ⟨hf.1.congr hfg, by rw [← eGenMorreySeminorm_congr_ae hfg]; exact hf.2⟩

@[simp, grind =] theorem eGenMorreySeminorm_aeeqFun {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X}
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eGenMorreySeminorm n p φ μ (AEEqFun.mk f hf) = eGenMorreySeminorm n p φ μ f :=
  eGenMorreySeminorm_congr_ae (AEEqFun.coeFn_mk f hf)

@[simp, grind =] theorem eGenMorreySeminorm_zero {n p : ℝ} (hp : 0 < p) (φ : ℝ → ℝ)
    (μ : Measure X) : eGenMorreySeminorm n p φ μ (0 : X → E) = 0 := by
  have hp' : 0 < p⁻¹ := inv_pos.mpr hp
  simp [eGenMorreySeminorm_def, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos hp']

@[simp, grind =] theorem genMorreySeminorm_zero {n p : ℝ} (hp : 0 < p) (φ : ℝ → ℝ) (μ : Measure X) :
    genMorreySeminorm n p φ μ (0 : X → E) = 0 := by
  rw [genMorreySeminorm_def, eGenMorreySeminorm_zero hp, ENNReal.toReal_zero]

/-- The zero function belongs to `MemGenMorrey` whenever `0 < p`. -/
theorem MemGenMorrey.zero {n p : ℝ} (hp : 0 < p) (φ : ℝ → ℝ) (μ : Measure X) :
    MemGenMorrey n p φ μ (0 : X → E) := ⟨aestronglyMeasurable_zero, by simp [hp]⟩

@[simp, grind =] theorem eGenMorreySeminorm_neg (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) :
    eGenMorreySeminorm n p φ μ (-f) = eGenMorreySeminorm n p φ μ f := by
  simp [eGenMorreySeminorm_def]

@[simp, grind =] theorem genMorreySeminorm_neg (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (f : X → E) :
    genMorreySeminorm n p φ μ (-f) = genMorreySeminorm n p φ μ f := by
  rw [genMorreySeminorm_def, eGenMorreySeminorm_neg, genMorreySeminorm_def]

/-- Negation preserves `MemGenMorrey`. -/
theorem MemGenMorrey.neg {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X} {f : X → E}
    (hf : MemGenMorrey n p φ μ f) : MemGenMorrey n p φ μ (-f) := ⟨hf.1.neg, by simpa using hf.2⟩

@[simp, grind =] theorem eGenMorreySeminorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {n p : ℝ} (hp : 0 < p) (φ : ℝ → ℝ) (μ : Measure X) (c : 𝕜) (f : X → E) :
    eGenMorreySeminorm n p φ μ (c • f) = ‖c‖ₑ * eGenMorreySeminorm n p φ μ f := by
  obtain rfl | _ := eq_or_ne c 0
  · simp [hp]
  have hctop : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
  simp only [eGenMorreySeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun a ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have h_int : (∫⁻ x in Metric.ball a r, ‖(c • f) x‖ₑ ^ p ∂μ) =
      ‖c‖ₑ ^ p * ∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ hctop]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [h_int, ← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (-n))), mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, mul_left_comm]

@[simp, grind =] theorem genMorreySeminorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {n p : ℝ} (hp : 0 < p) (φ : ℝ → ℝ) (μ : Measure X) (c : 𝕜) (f : X → E) :
    genMorreySeminorm n p φ μ (c • f) = ‖c‖ * genMorreySeminorm n p φ μ f := by
  obtain rfl | hc := eq_or_ne c 0
  · simp [hp]
  rw [genMorreySeminorm_def, eGenMorreySeminorm_const_smul hp, genMorreySeminorm_def]
  by_cases htop : eGenMorreySeminorm n p φ μ f = ⊤
  · rw [htop, ENNReal.mul_top (by simpa using hc), ENNReal.toReal_top, mul_zero]
  · rw [ENNReal.toReal_mul, toReal_eNorm]

/-- Scalar multiplication preserves `MemGenMorrey` for `0 < p`. -/
theorem MemGenMorrey.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {n p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ} {μ : Measure X} {f : X → E}
    (hf : MemGenMorrey n p φ μ f) (c : 𝕜) : MemGenMorrey n p φ μ (c • f) :=
  ⟨hf.1.const_smul c, by
    rw [eGenMorreySeminorm_const_smul hp]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

/-- Ball $L^p$-norm upper bound `(∫⁻_{B(a, r)} ‖f‖ₑ^p dμ)^(1/p) ≤ r^(n/p) φ(r) ‖f‖_{M^{p,φ}}`. -/
theorem rpow_setLIntegral_enorm_ball_le_eGenMorreySeminorm {n p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    {μ : Measure X} (f : X → E) (a : X) {r : ℝ} (hr : 0 < r) (hφ : 0 < φ r) :
    (∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (r ^ (n / p) * φ r) * eGenMorreySeminorm n p φ μ f := by
  have hle : (ENNReal.ofReal (φ r))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      eGenMorreySeminorm n p φ μ f := by
    rw [eGenMorreySeminorm_def]; exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  have hrn : (ENNReal.ofReal (r ^ (-n))) ^ (1 / p) = ENNReal.ofReal (r ^ (-n / p)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le]; ring_nf
  have hr_cancel : ENNReal.ofReal (r ^ (n / p)) * ENNReal.ofReal (r ^ (-n / p)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr]; ring_nf; simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), hrn] at hle
  calc (∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)
      = ENNReal.ofReal (r ^ (n / p)) * ENNReal.ofReal (φ r) *
          ((ENNReal.ofReal (φ r))⁻¹ * (ENNReal.ofReal (r ^ (-n / p)) *
            (∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p))) := by
        rw [mul_assoc (ENNReal.ofReal (r ^ (n / p))), ← mul_assoc (ENNReal.ofReal (φ r)),
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hφ).ne' ENNReal.ofReal_ne_top, one_mul,
          ← mul_assoc, hr_cancel, one_mul]
    _ ≤ ENNReal.ofReal (r ^ (n / p) * φ r) * eGenMorreySeminorm n p φ μ f := by
        rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]; exact mul_le_mul_right hle _

/-- Ball $L^p$-modular upper bound `∫⁻_{B(a, r)} ‖f‖ₑ^p dμ ≤ r^n φ(r)^p ‖f‖_{M^{p,φ}}^p`. -/
theorem setLIntegral_enorm_rpow_ball_le_eGenMorreySeminorm {n p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    {μ : Measure X} (f : X → E) (a : X) {r : ℝ} (hr : 0 < r) (hφ : 0 < φ r) :
    (∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ≤
      ENNReal.ofReal (r ^ n * φ r ^ p) * eGenMorreySeminorm n p φ μ f ^ p := by
  have h := ENNReal.rpow_le_rpow
    (rpow_setLIntegral_enorm_ball_le_eGenMorreySeminorm (n := n) (μ := μ) hp f a hr hφ) hp.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hr _) hφ),
    Real.mul_rpow (Real.rpow_pos_of_pos hr _).le hφ.le, ← Real.rpow_mul hr.le,
    div_mul_cancel₀ n hp.ne'] at h

/-- Every function in `MemGenMorrey n p φ μ` belongs to `MemLp` on every open ball `B(a, r)` with
`0 < r` and `0 < φ r`. -/
theorem MemGenMorrey.memLp_ball {n p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ} {μ : Measure X} {f : X → E}
    (hf : MemGenMorrey n p φ μ f) (a : X) {r : ℝ} (hr : 0 < r) (hφ : 0 < φ r) :
    MemLp f (ENNReal.ofReal p) (μ.restrict (Metric.ball a r)) := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hf.1.restrict, ENNReal.toReal_ofReal hp.le, eLpNorm'_eq_lintegral_eNorm]
  exact (rpow_setLIntegral_enorm_ball_le_eGenMorreySeminorm hp f a hr hφ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)

/-- Extended bounded-domain classical Morrey seminorm $\|f\|_{\mathcal{M}^{p,\lambda}(\Omega,\mu)}$.
-/
def eDomainMorreySeminorm (p lam : ℝ) (Ω : Set X) (μ : Measure X) (f : X → E) : ℝ≥0∞ :=
  ⨆ (x ∈ Ω) (r ∈ Set.Ioo 0 (Metric.diam Ω)),
    (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.MeasureTheory.eDomainMorreySeminorm`. -/
theorem eDomainMorreySeminorm_def (p lam : ℝ) (Ω : Set X) (μ : Measure X) (f : X → E) :
    eDomainMorreySeminorm p lam Ω μ f = ⨆ (x ∈ Ω) (r ∈ Set.Ioo 0 (Metric.diam Ω)),
      (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := (rfl)

/-- Real bounded-domain classical Morrey seminorm. -/
def domainMorreySeminorm (p lam : ℝ) (Ω : Set X) (μ : Measure X) (f : X → E) : ℝ :=
  (eDomainMorreySeminorm p lam Ω μ f).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.domainMorreySeminorm`. -/
theorem domainMorreySeminorm_def (p lam : ℝ) (Ω : Set X) (μ : Measure X) (f : X → E) :
    domainMorreySeminorm p lam Ω μ f = (eDomainMorreySeminorm p lam Ω μ f).toReal := (rfl)

/-- Membership in the bounded-domain classical Morrey class on `Ω`. -/
def MemDomainMorrey (p lam : ℝ) (Ω : Set X) (μ : Measure X) (f : X → E) : Prop :=
  AEStronglyMeasurable f (μ.restrict Ω) ∧ eDomainMorreySeminorm p lam Ω μ f < ⊤

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemDomainMorrey`. -/
theorem memDomainMorrey_def (p lam : ℝ) (Ω : Set X) (μ : Measure X) (f : X → E) :
    MemDomainMorrey p lam Ω μ f =
      (AEStronglyMeasurable f (μ.restrict Ω) ∧ eDomainMorreySeminorm p lam Ω μ f < ⊤) := (rfl)

@[simp, grind =] theorem memDomainMorrey_iff {p lam : ℝ} {Ω : Set X} {μ : Measure X} {f : X → E} :
    MemDomainMorrey p lam Ω μ f ↔
      AEStronglyMeasurable f (μ.restrict Ω) ∧ eDomainMorreySeminorm p lam Ω μ f < ⊤ := (Iff.rfl)

/-- Congruence of `eDomainMorreySeminorm` under `(μ.restrict Ω)`-a.e. equality. -/
theorem eDomainMorreySeminorm_congr_ae {p lam : ℝ} {Ω : Set X} {μ : Measure X} {f g : X → E}
    (hfg : f =ᵐ[μ.restrict Ω] g) :
    eDomainMorreySeminorm p lam Ω μ f = eDomainMorreySeminorm p lam Ω μ g := by
  simp only [eDomainMorreySeminorm_def]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  congr 2
  exact lintegral_congr_ae ((hfg.filter_mono (ae_mono (Measure.restrict_mono
    Set.inter_subset_right (le_refl μ)))).mono fun _ hy ↦ by dsimp only; rw [hy])

@[simp, grind =] theorem eDomainMorreySeminorm_zero {p : ℝ} (hp : 0 < p) (lam : ℝ) (Ω : Set X)
    (μ : Measure X) : eDomainMorreySeminorm p lam Ω μ (0 : X → E) = 0 := by
  have hp' : 0 < p⁻¹ := inv_pos.mpr hp
  simp [eDomainMorreySeminorm_def, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos hp']

@[simp, grind =] theorem eDomainMorreySeminorm_neg (p lam : ℝ) (Ω : Set X) (μ : Measure X)
    (f : X → E) : eDomainMorreySeminorm p lam Ω μ (-f) = eDomainMorreySeminorm p lam Ω μ f := by
  simp [eDomainMorreySeminorm_def]

@[simp, grind =] theorem eDomainMorreySeminorm_const_smul {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] {p : ℝ} (hp : 0 < p) (lam : ℝ) (Ω : Set X) (μ : Measure X) (c : 𝕜)
    (f : X → E) :
    eDomainMorreySeminorm p lam Ω μ (c • f) = ‖c‖ₑ * eDomainMorreySeminorm p lam Ω μ f := by
  obtain rfl | _ := eq_or_ne c 0
  · simp [hp]
  have hctop : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
  simp only [eDomainMorreySeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have h_int : (∫⁻ y in Metric.ball x r ∩ Ω, ‖(c • f) y‖ₑ ^ p ∂μ) =
      ‖c‖ₑ ^ p * ∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ hctop]
    refine lintegral_congr fun y ↦ ?_
    rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [h_int, ← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (-lam))), mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end Seminorm

/-! ### Two-sided generalized Morrey seminorm bounds for ball indicators -/

section Indicator

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma ofReal_rpow_neg_mul_self {r c n : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-n)) * ENNReal.ofReal (c * r ^ n) = ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]
  congr 1
  rw [show r ^ (-n) * (c * r ^ n) = c * (r ^ (-n) * r ^ n) by ring,
    ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Uniform upper bound on `eGenMorreySeminorm` of `1_{B(a₀, r₀)}` (`C > 1` independent of `a₀`,
`r₀`). -/
theorem eGenMorreySeminorm_indicator_ball_le {μ : Measure X} {n p : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hφ : IsMorreyWeight n p φ) :
    ∃ C > 1, ∀ (a₀ : X) ⦃r₀ : ℝ⦄, 0 < r₀ →
      eGenMorreySeminorm n p φ μ ((Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ))) ≤
        ENNReal.ofReal (C / φ r₀) := by
  obtain ⟨Cμ, hCμ, hball⟩ := hμ.exists_bound
  obtain ⟨C₁, hC₁, hdec⟩ := hφ.almostDecreasing
  obtain ⟨C₂, _, hinc⟩ := hφ.almostIncreasing
  have hp_pos : 0 < p := zero_lt_one.trans_le hφ.one_le_p
  let C : ℝ := max 2 (Cμ ^ (1 / p) * max C₁ C₂)
  refine ⟨C, one_lt_two.trans_le (le_max_left _ _), fun a₀ r₀ hr₀ ↦ ?_⟩
  rw [eGenMorreySeminorm_def]
  refine iSup₂_le fun a r ↦ iSup_le fun hr ↦ ?_
  have hint : ∫⁻ x in Metric.ball a r,
      ‖(Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ p ∂μ =
      μ (Metric.ball a₀ r₀ ∩ Metric.ball a r) := by
    have hfun : (fun x : X ↦ ‖(Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ p) =
        (Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ Metric.ball a₀ r₀ <;> simp [hx, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hfun, lintegral_indicator measurableSet_ball]
    simp [Measure.restrict_apply measurableSet_ball]
  rw [hint]
  have hφr : 0 < φ r := hφ.pos hr
  have hφr₀ : 0 < φ r₀ := hφ.pos hr₀
  rcases le_total r r₀ with hrr₀ | hr₀r
  · have hprod : ENNReal.ofReal (r ^ (-n)) * μ (Metric.ball a₀ r₀ ∩ Metric.ball a r) ≤
        ENNReal.ofReal Cμ :=
      (mul_le_mul_right ((measure_mono Set.inter_subset_right).trans (hball a hr)) _).trans_eq
        (ofReal_rpow_neg_mul_self hr)
    have hinv : (φ r)⁻¹ ≤ C₁ / φ r₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hφr hφr₀, one_mul]; exact hdec hr hrr₀
    calc (ENNReal.ofReal (φ r))⁻¹ *
          (ENNReal.ofReal (r ^ (-n)) * μ (Metric.ball a₀ r₀ ∩ Metric.ball a r)) ^ (1 / p)
        ≤ ENNReal.ofReal (C₁ / φ r₀) * (ENNReal.ofReal Cμ) ^ (1 / p) := by
          rw [← ENNReal.ofReal_inv_of_pos hφr]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hinv)
            (ENNReal.rpow_le_rpow hprod (one_div_nonneg.mpr hp_pos.le))
      _ = ENNReal.ofReal (Cμ ^ (1 / p) * C₁ / φ r₀) := by
          rw [ENNReal.ofReal_rpow_of_pos hCμ, ← ENNReal.ofReal_mul (div_pos hC₁ hφr₀).le]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C / φ r₀) := ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (by positivity)).trans
              (le_max_right _ _)) hφr₀.le)
  · have hprod : (ENNReal.ofReal (r ^ (-n)) * μ (Metric.ball a₀ r₀ ∩ Metric.ball a r)) ^ (1 / p) ≤
        ENNReal.ofReal (Cμ ^ (1 / p) * (r₀ ^ (n / p) * r ^ (-n / p))) := by
      refine (ENNReal.rpow_le_rpow
        (mul_le_mul_right ((measure_mono Set.inter_subset_left).trans (hball a₀ hr₀)) _)
        (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le,
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hr _)
          (mul_pos hCμ (Real.rpow_pos_of_pos hr₀ _)))]
      congr 1
      rw [show r ^ (-n) * (Cμ * r₀ ^ n) = Cμ * (r₀ ^ n * r ^ (-n)) by ring,
        Real.mul_rpow hCμ.le (by positivity),
        Real.mul_rpow (Real.rpow_pos_of_pos hr₀ _).le (Real.rpow_pos_of_pos hr _).le,
        ← Real.rpow_mul hr₀.le, ← Real.rpow_mul hr.le]
      ring_nf
    have hscale : (φ r)⁻¹ * (r₀ ^ (n / p) * r ^ (-n / p)) ≤ C₂ / φ r₀ := by
      have hr_cancel : r ^ (-n / p) * r ^ (n / p) = 1 := by
        rw [← Real.rpow_add hr]; ring_nf; exact Real.rpow_zero r
      rw [inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ hφr hφr₀]
      calc r₀ ^ (n / p) * r ^ (-n / p) * φ r₀ = (r₀ ^ (n / p) * φ r₀) * r ^ (-n / p) := by ring
        _ ≤ C₂ * (r ^ (n / p) * φ r) * r ^ (-n / p) :=
            mul_le_mul_of_nonneg_right (hinc hr₀ hr₀r) (Real.rpow_pos_of_pos hr _).le
        _ = C₂ * φ r * (r ^ (-n / p) * r ^ (n / p)) := by ring
        _ = C₂ * φ r := by rw [hr_cancel, mul_one]
    calc (ENNReal.ofReal (φ r))⁻¹ *
          (ENNReal.ofReal (r ^ (-n)) * μ (Metric.ball a₀ r₀ ∩ Metric.ball a r)) ^ (1 / p)
        ≤ ENNReal.ofReal (φ r)⁻¹ *
            ENNReal.ofReal (Cμ ^ (1 / p) * (r₀ ^ (n / p) * r ^ (-n / p))) := by
          rw [ENNReal.ofReal_inv_of_pos hφr]; exact mul_le_mul_right hprod _
      _ = ENNReal.ofReal (Cμ ^ (1 / p) * ((φ r)⁻¹ * (r₀ ^ (n / p) * r ^ (-n / p)))) := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hφr).le]; congr 1; ring
      _ ≤ ENNReal.ofReal (Cμ ^ (1 / p) * (C₂ / φ r₀)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscale (by positivity))
      _ ≤ ENNReal.ofReal (C / φ r₀) := by
          rw [mul_div_assoc']
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by positivity)).trans
              (le_max_right _ _)) hφr₀.le)

/-- Explicit lower bound on `eGenMorreySeminorm` of `1_{B(a₀, r₀)}` from the `(a₀, r₀)` ball
term. -/
theorem le_eGenMorreySeminorm_indicator_ball {μ : Measure X} {n p : ℝ} {φ : ℝ → ℝ} (a₀ : X) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    (ENNReal.ofReal (φ r₀))⁻¹ * (ENNReal.ofReal (r₀ ^ (-n)) * μ (Metric.ball a₀ r₀)) ^ (1 / p) ≤
      eGenMorreySeminorm n p φ μ ((Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ))) := by
  rw [eGenMorreySeminorm_def]
  refine le_trans ?_ (le_iSup₂_of_le a₀ r₀ (le_iSup_of_le hr₀ le_rfl))
  have hint : ∫⁻ x in Metric.ball a₀ r₀,
      ‖(Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ p ∂μ = μ (Metric.ball a₀ r₀) := by
    rw [setLIntegral_congr_fun measurableSet_ball
      (g := fun _ ↦ (1 : ℝ≥0∞)) (fun x hx ↦ by simp [hx])]
    simp
  rw [hint]

/-- **Two-sided generalized Morrey seminorm bounds for ball indicators**. -/
theorem genMorreySeminorm_indicator_ball_bounds {μ : Measure X} {n p : ℝ} {φ : ℝ → ℝ}
    (hμ : HasBallGrowth μ n) (hφ : IsMorreyWeight n p φ) {a₀ : X} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hpos : 0 < μ (Metric.ball a₀ r₀)) :
    MemGenMorrey n p φ μ ((Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ))) ∧
      ∃ B > 0, ∃ C > 1,
        B / φ r₀ ≤ genMorreySeminorm n p φ μ ((Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ))) ∧
        genMorreySeminorm n p φ μ ((Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ))) ≤ C / φ r₀ := by
  let f := (Metric.ball a₀ r₀).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨C, hC, hupper⟩ := eGenMorreySeminorm_indicator_ball_le hμ hφ
  have hup := hupper a₀ hr₀
  have hmem : MemGenMorrey n p φ μ f :=
    ⟨aestronglyMeasurable_const.indicator measurableSet_ball, hup.trans_lt ENNReal.ofReal_lt_top⟩
  have hφr₀ : 0 < φ r₀ := hφ.pos hr₀
  have hμ_fin : μ (Metric.ball a₀ r₀) ≠ ⊤ := (hμ.measure_ball_lt_top a₀ r₀).ne
  let m₀ : ℝ := (μ (Metric.ball a₀ r₀)).toReal
  have hm₀ : 0 < m₀ := ENNReal.toReal_pos hpos.ne' hμ_fin
  let B : ℝ := (r₀ ^ (-n) * m₀) ^ (1 / p)
  have hB : 0 < B := Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hr₀ _) hm₀) _
  have hlow_e : ENNReal.ofReal (B / φ r₀) ≤ eGenMorreySeminorm n p φ μ f := by
    refine le_trans ?_ (le_eGenMorreySeminorm_indicator_ball a₀ hr₀)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr hφr₀).le, ENNReal.ofReal_inv_of_pos hφr₀]
    have hB_eq : ENNReal.ofReal B =
        (ENNReal.ofReal (r₀ ^ (-n)) * μ (Metric.ball a₀ r₀)) ^ (1 / p) := by
      rw [← ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hr₀ _) hm₀),
        ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr₀ _).le, ENNReal.ofReal_toReal hμ_fin]
    rw [hB_eq]
  refine ⟨hmem, B, hB, C, hC, ?_, ?_⟩
  · have h := ENNReal.toReal_mono hmem.2.ne hlow_e
    rwa [ENNReal.toReal_ofReal (div_pos hB hφr₀).le, ← genMorreySeminorm_def] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rwa [ENNReal.toReal_ofReal (div_pos (zero_lt_one.trans hC) hφr₀).le,
      ← genMorreySeminorm_def] at h

end Indicator

end PaperLib.MeasureTheory
