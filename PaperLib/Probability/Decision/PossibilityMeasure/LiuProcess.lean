/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.PossibilityMeasure.UncertainMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Liu Processes, Independent Families, and Canonical Path Realizations

Foundational definitions and canonical realizations for Liu processes (Liu 2008, 2015) over
axiomatic uncertainty spaces from
`PaperLib.Probability.Decision.PossibilityMeasure.UncertainMeasure`:

1. **Liu process and independent families (`IsLiuProcess`, `IsIndepLiuFamily`)**: continuous-time
   uncertain processes starting at `0` with Lipschitz sample paths, stationary normal increments
   $\mathcal{N}(0, s)$, independent-increment joint tail formulas, and finite-subset product
   independence.
2. **Lipschitz sample path space (`LiuSamplePath`)**: Lipschitz paths $\omega : \mathbb{R} \to
   \mathbb{R}$ anchored at $\omega(0) = 0$ with globally bounded derivative process $\omega'$,
   equipped with linear ray constructors `LiuSamplePath.linear` and two-state step-derivative
   constructors `LiuSamplePath.twoStep`.
3. **Canonical Liu process realization (`stdNormalContour`, `liuPathContour`, `liuMultiContour`,
   `canonicalMultiLiuProcess`)**: explicit construction of an `IsUncertainMeasure` and
   `IsUncertainProd` credibility space on $\iota \to \mathrm{LiuSamplePath}$ for any nonempty index
   type $\iota$, together with exact credibility evaluations $\alpha$ and $1 - \alpha$ for two-sided
   derivative-envelope events on measurable disjoint partitions $T_i^+ \sqcup T_i^- = I_i$.

## Main declarations and source correspondence

- `\label{def:poss-liu-process}` — `PaperLib.ProbabilityTheory.IsLiuProcess`,
  `PaperLib.ProbabilityTheory.isLiuProcess_def`, `PaperLib.ProbabilityTheory.isLiuProcess_iff`,
  `PaperLib.ProbabilityTheory.IsLiuProcess.measure_increments_le`,
  `PaperLib.ProbabilityTheory.IsIndepLiuFamily`, `PaperLib.ProbabilityTheory.isIndepLiuFamily_def`,
  `PaperLib.ProbabilityTheory.isIndepLiuFamily_iff`.
- `\label{def:poss-liu-sample-path}` — `PaperLib.ProbabilityTheory.LiuSamplePath`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.map_zero`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.lipschitzWith`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.measurable_derivFun`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.bounded_deriv`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.toFun_eq_integral`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.intervalIntegrable_derivFun`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.sub_eq_integral`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.ofDeriv`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.ofDeriv_apply`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.ofDeriv_derivFun`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.linear`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.linear_apply`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.linear_derivFun`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.twoStep`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.twoStep_apply`,
  `PaperLib.ProbabilityTheory.LiuSamplePath.twoStep_derivFun`.
- `\label{def:poss-canonical-liu-space}` — `PaperLib.ProbabilityTheory.stdNormalContour`,
  `PaperLib.ProbabilityTheory.stdNormalContour_def`,
  `PaperLib.ProbabilityTheory.stdNormalContour_apply`,
  `PaperLib.ProbabilityTheory.liuPathContour`, `PaperLib.ProbabilityTheory.liuPathContour_def`,
  `PaperLib.ProbabilityTheory.liuPathContour_apply`,
  `PaperLib.ProbabilityTheory.liuPathContour_linear`,
  `PaperLib.ProbabilityTheory.liuPathContour_mem_Icc`,
  `PaperLib.ProbabilityTheory.sSup_range_liuPathContour_eq_one`,
  `PaperLib.ProbabilityTheory.liuMultiContour`, `PaperLib.ProbabilityTheory.liuMultiContour_def`,
  `PaperLib.ProbabilityTheory.liuMultiContour_apply`,
  `PaperLib.ProbabilityTheory.canonicalMultiLiuProcess`,
  `PaperLib.ProbabilityTheory.canonicalMultiLiuProcess_def`,
  `PaperLib.ProbabilityTheory.canonicalMultiLiuProcess_apply`.
- `\label{thm:poss-canonical-liu-realization}` —
  `PaperLib.ProbabilityTheory.isUncertainMeasure_credibilityMeasure_liuPathContour`,
  `PaperLib.ProbabilityTheory.isUncertainMeasure_credibilityMeasure_liuMultiContour`,
  `PaperLib.ProbabilityTheory.isUncertainProd_credibilityMeasure_liuMultiContour`,
  `PaperLib.ProbabilityTheory.isLiuProcess_credibilityMeasure_liuPathContour`,
  `PaperLib.ProbabilityTheory.isLiuProcess_canonicalMultiLiuProcess`,
  `PaperLib.ProbabilityTheory.isIndepLiuFamily_canonicalMultiLiuProcess`,
  `PaperLib.ProbabilityTheory.credibilityMeasure_liuPath_le_envelope`,
  `PaperLib.ProbabilityTheory.credibilityMeasure_liuPath_lt_envelope`,
  `PaperLib.ProbabilityTheory.credibilityMeasure_liuMulti_le_envelope`,
  `PaperLib.ProbabilityTheory.credibilityMeasure_liuMulti_lt_envelope`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set ProbabilityTheory
open scoped NNReal Topology Interval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Axiomatic Liu Processes and Independent Families -/

section LiuProcessAxioms

/-- **Liu process** (Liu 2008): a measurable real-valued uncertain process `(C t)_{t ∈ ℝ}` on an
uncertainty space `(Γ, ℒ, M)` starting at `0`, having Lipschitz-continuous sample paths, having
stationary normal increments `normalUncertainDist 0 s` for `s > 0`, and having independent
increments across any nonempty finite grid `t₀ < t₁ < ... < t_{k+1}`. -/
def IsLiuProcess {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ) (C : ℝ → Γ → ℝ) : Prop :=
  (∀ t, Measurable (C t)) ∧
    (∀ γ, C 0 γ = 0) ∧
    (∀ γ, ∃ K : ℝ≥0, LipschitzWith K (fun t ↦ C t γ)) ∧
    (∀ t s : ℝ, 0 < s →
      uncertainDist M (fun γ ↦ C (t + s) γ - C t γ) = normalUncertainDist 0 s) ∧
    ∀ (k : ℕ) (t : Fin (k + 2) → ℝ), StrictMono t → ∀ B : Fin (k + 1) → Set ℝ,
      (∀ j, MeasurableSet (B j)) →
      M {γ | ∀ j : Fin (k + 1), C (t j.succ) γ - C (t j.castSucc) γ ∈ B j} =
        ⨅ j : Fin (k + 1), M {γ | C (t j.succ) γ - C (t j.castSucc) γ ∈ B j}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsLiuProcess`. -/
theorem isLiuProcess_def {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ) (C : ℝ → Γ → ℝ) :
    IsLiuProcess M C =
      ((∀ t, Measurable (C t)) ∧
        (∀ γ, C 0 γ = 0) ∧
        (∀ γ, ∃ K : ℝ≥0, LipschitzWith K (fun t ↦ C t γ)) ∧
        (∀ t s : ℝ, 0 < s →
          uncertainDist M (fun γ ↦ C (t + s) γ - C t γ) = normalUncertainDist 0 s) ∧
        ∀ (k : ℕ) (t : Fin (k + 2) → ℝ), StrictMono t → ∀ B : Fin (k + 1) → Set ℝ,
          (∀ j, MeasurableSet (B j)) →
          M {γ | ∀ j : Fin (k + 1), C (t j.succ) γ - C (t j.castSucc) γ ∈ B j} =
            ⨅ j : Fin (k + 1), M {γ | C (t j.succ) γ - C (t j.castSucc) γ ∈ B j}) := by
  unfold IsLiuProcess; rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsLiuProcess`. -/
@[grind =]
theorem isLiuProcess_iff {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ) (C : ℝ → Γ → ℝ) :
    IsLiuProcess M C ↔
      (∀ t, Measurable (C t)) ∧
        (∀ γ, C 0 γ = 0) ∧
        (∀ γ, ∃ K : ℝ≥0, LipschitzWith K (fun t ↦ C t γ)) ∧
        (∀ t s : ℝ, 0 < s →
          uncertainDist M (fun γ ↦ C (t + s) γ - C t γ) = normalUncertainDist 0 s) ∧
        ∀ (k : ℕ) (t : Fin (k + 2) → ℝ), StrictMono t → ∀ B : Fin (k + 1) → Set ℝ,
          (∀ j, MeasurableSet (B j)) →
          M {γ | ∀ j : Fin (k + 1), C (t j.succ) γ - C (t j.castSucc) γ ∈ B j} =
            ⨅ j : Fin (k + 1), M {γ | C (t j.succ) γ - C (t j.castSucc) γ ∈ B j} := by
  rw [isLiuProcess_def]

/-- Half-line joint increment formula for any `IsLiuProcess` on a nonempty finite grid
`t₀ < t₁ < ... < t_{k+1}`. -/
theorem IsLiuProcess.measure_increments_le {Γ : Type*} [MeasurableSpace Γ]
    {M : Set Γ → ℝ} {C : ℝ → Γ → ℝ} (hC : IsLiuProcess M C)
    {k : ℕ} {t : Fin (k + 2) → ℝ} (ht : StrictMono t) (x : Fin (k + 1) → ℝ) :
    M {γ | ∀ j : Fin (k + 1), C (t j.succ) γ - C (t j.castSucc) γ ≤ x j} =
      ⨅ j : Fin (k + 1), normalUncertainDist 0 (t j.succ - t j.castSucc) (x j) := by
  change M {γ | ∀ j : Fin (k + 1), C (t j.succ) γ - C (t j.castSucc) γ ∈ Iic (x j)} = _
  rw [hC.2.2.2.2 k t ht (fun j ↦ Iic (x j)) (fun _ ↦ measurableSet_Iic)]
  refine iInf_congr fun j ↦ ?_
  have hs : 0 < t j.succ - t j.castSucc := sub_pos.mpr (ht Fin.castSucc_lt_succ)
  have hstat := congrFun (hC.2.2.2.1 (t j.castSucc) (t j.succ - t j.castSucc) hs) (x j)
  simpa [uncertainDist_apply, add_sub_cancel] using hstat

/-- **Independent family of Liu processes**: each `C i` is a Liu process under `M`, and on every
nonempty finite index subset `S`, finite-dimensional cylinder intersections factor as the infimum
of coordinate cylinder measures. -/
def IsIndepLiuFamily {ι Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ)
    (C : ι → ℝ → Γ → ℝ) : Prop :=
  (∀ i, IsLiuProcess M (C i)) ∧
    ∀ (S : Finset ι), S.Nonempty → ∀ (k : ℕ) (t : ι → Fin k → ℝ) (B : ι → Fin k → Set ℝ),
      (∀ i ∈ S, ∀ j, MeasurableSet (B i j)) →
      M {γ | ∀ i ∈ S, ∀ j, C i (t i j) γ ∈ B i j} =
        ⨅ i : S, M {γ | ∀ j, C i.1 (t i.1 j) γ ∈ B i.1 j}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsIndepLiuFamily`. -/
theorem isIndepLiuFamily_def {ι Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ)
    (C : ι → ℝ → Γ → ℝ) :
    IsIndepLiuFamily M C =
      ((∀ i, IsLiuProcess M (C i)) ∧
        ∀ (S : Finset ι), S.Nonempty → ∀ (k : ℕ) (t : ι → Fin k → ℝ) (B : ι → Fin k → Set ℝ),
          (∀ i ∈ S, ∀ j, MeasurableSet (B i j)) →
          M {γ | ∀ i ∈ S, ∀ j, C i (t i j) γ ∈ B i j} =
            ⨅ i : S, M {γ | ∀ j, C i.1 (t i.1 j) γ ∈ B i.1 j}) := by
  unfold IsIndepLiuFamily; rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsIndepLiuFamily`. -/
@[grind =]
theorem isIndepLiuFamily_iff {ι Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ)
    (C : ι → ℝ → Γ → ℝ) :
    IsIndepLiuFamily M C ↔
      (∀ i, IsLiuProcess M (C i)) ∧
        ∀ (S : Finset ι), S.Nonempty → ∀ (k : ℕ) (t : ι → Fin k → ℝ) (B : ι → Fin k → Set ℝ),
          (∀ i ∈ S, ∀ j, MeasurableSet (B i j)) →
          M {γ | ∀ i ∈ S, ∀ j, C i (t i j) γ ∈ B i j} =
            ⨅ i : S, M {γ | ∀ j, C i.1 (t i.1 j) γ ∈ B i.1 j} := by
  rw [isIndepLiuFamily_def]

end LiuProcessAxioms

/-! ### 2. Lipschitz Sample Paths -/

section SamplePaths

/-- Canonical sample path of a Liu process: a Lipschitz-continuous path $\omega : \mathbb{R} \to
\mathbb{R}$ anchored at $\omega(0) = 0$ paired with a measurable, globally bounded derivative
process $\omega' : \mathbb{R} \to \mathbb{R}$ satisfying $\omega(t) = \int_0^t \omega'(s)\,ds$. -/
@[ext]
structure LiuSamplePath where
  /-- Underlying path `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Derivative process `ω' : ℝ → ℝ`. -/
  derivFun : ℝ → ℝ
  /-- Initial anchoring `ω(0) = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Global Lipschitz continuity of `ω`. -/
  lipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun
  /-- Measurability of `ω'`. -/
  measurable_deriv' : Measurable derivFun
  /-- Global uniform bound on `‖ω'(t)‖`. -/
  bounded_deriv' : ∃ K : ℝ≥0, ∀ t, ‖derivFun t‖ ≤ K
  /-- Fundamental-theorem coupling `ω(t) = ∫ s in 0..t, ω'(s)`. -/
  toFun_eq_integral' : ∀ t : ℝ, toFun t = ∫ s in (0 : ℝ)..t, derivFun s

instance : CoeFun LiuSamplePath (fun _ ↦ ℝ → ℝ) where
  coe ω := ω.toFun

instance : MeasurableSpace LiuSamplePath :=
  MeasurableSpace.comap (fun ω : LiuSamplePath ↦ ω.toFun) inferInstance

namespace LiuSamplePath

@[simp]
theorem map_zero (ω : LiuSamplePath) : ω 0 = 0 := ω.map_zero'

/-- Every `LiuSamplePath` is globally Lipschitz-continuous. -/
theorem lipschitzWith (ω : LiuSamplePath) : ∃ K : ℝ≥0, LipschitzWith K ω := ω.lipschitz'

/-- Every `LiuSamplePath` has a measurable derivative process. -/
theorem measurable_derivFun (ω : LiuSamplePath) : Measurable ω.derivFun := ω.measurable_deriv'

/-- Every `LiuSamplePath` has a globally bounded derivative process. -/
theorem bounded_deriv (ω : LiuSamplePath) : ∃ K : ℝ≥0, ∀ t, ‖ω.derivFun t‖ ≤ K :=
  ω.bounded_deriv'

/-- Fundamental-theorem integral representation `ω(t) = ∫ s in 0..t, ω'(s)`. -/
theorem toFun_eq_integral (ω : LiuSamplePath) (t : ℝ) :
    ω t = ∫ s in (0 : ℝ)..t, ω.derivFun s :=
  ω.toFun_eq_integral' t

/-- The derivative process of any `LiuSamplePath` is interval-integrable on every interval. -/
theorem intervalIntegrable_derivFun (ω : LiuSamplePath) (a b : ℝ) :
    IntervalIntegrable ω.derivFun volume a b := by
  obtain ⟨K, hK⟩ := ω.bounded_deriv
  have hvol : volume ([[a, b]] : Set ℝ) ≠ ⊤ := by
    rw [Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact (Measure.integrableOn_of_bounded hvol ω.measurable_derivFun.aestronglyMeasurable
    (ae_of_all _ hK)).intervalIntegrable

/-- Increments of a `LiuSamplePath` equal interval integrals of its derivative process. -/
theorem sub_eq_integral (ω : LiuSamplePath) (a b : ℝ) :
    ω b - ω a = ∫ s in a..b, ω.derivFun s := by
  rw [ω.toFun_eq_integral b, ω.toFun_eq_integral a]
  exact sub_eq_of_eq_add
    ((intervalIntegral.integral_add_adjacent_intervals
      (ω.intervalIntegrable_derivFun 0 a) (ω.intervalIntegrable_derivFun a b)).symm.trans
      (add_comm _ _))

/-- Construct a `LiuSamplePath` from a measurable, globally bounded derivative process `g` via
`t ↦ ∫ s in 0..t, g s`. -/
def ofDeriv (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ K : ℝ≥0, ∀ t, ‖g t‖ ≤ K) : LiuSamplePath where
  toFun t := ∫ s in (0 : ℝ)..t, g s
  derivFun := g
  map_zero' := intervalIntegral.integral_same
  lipschitz' := by
    obtain ⟨K, hK⟩ := hg_bdd
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
      have hvol : volume ([[a, b]] : Set ℝ) ≠ ⊤ := by
        rw [Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      exact (Measure.integrableOn_of_bounded hvol hg_meas.aestronglyMeasurable
        (ae_of_all _ hK)).intervalIntegrable
    refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : (∫ s in (0 : ℝ)..x, g s) - (∫ s in (0 : ℝ)..y, g s) = ∫ s in y..x, g s :=
      sub_eq_of_eq_add
        ((intervalIntegral.integral_add_adjacent_intervals (hg_int 0 y) (hg_int y x)).symm.trans
          (add_comm _ _))
    rw [hdiff]
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ ↦ hK s)
  measurable_deriv' := hg_meas
  bounded_deriv' := hg_bdd
  toFun_eq_integral' _ := rfl

@[simp]
theorem ofDeriv_apply (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ K : ℝ≥0, ∀ t, ‖g t‖ ≤ K) (t : ℝ) :
    ofDeriv g hg_meas hg_bdd t = ∫ s in (0 : ℝ)..t, g s := by
  unfold ofDeriv; rfl

@[simp]
theorem ofDeriv_derivFun (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ K : ℝ≥0, ∀ t, ‖g t‖ ≤ K) (t : ℝ) :
    (ofDeriv g hg_meas hg_bdd).derivFun t = g t := by
  unfold ofDeriv; rfl

/-- Linear ray `t ↦ c * t` as a `LiuSamplePath` with constant derivative `c`. -/
def linear (c : ℝ) : LiuSamplePath where
  toFun t := c * t
  derivFun _ := c
  map_zero' := mul_zero c
  lipschitz' := ⟨‖c‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right le_rfl (abs_nonneg _)⟩
  measurable_deriv' := measurable_const
  bounded_deriv' := ⟨‖c‖₊, fun _ ↦ le_rfl⟩
  toFun_eq_integral' t := by
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

@[simp]
theorem linear_apply (c t : ℝ) : linear c t = c * t := by
  unfold linear; rfl

@[simp]
theorem linear_derivFun (c t : ℝ) : (linear c).derivFun t = c := by
  unfold linear; rfl

/-- Piecewise-linear path
`t ↦ ∫ s in 0..t, (Tpos.indicator (fun _ ↦ c₁) s + Tposᶜ.indicator (fun _ ↦ c₂) s)` with two-state
derivative `c₁` on a measurable set `Tpos` and `c₂` on `Tposᶜ`. -/
def twoStep {Tpos : Set ℝ} (hTpos : MeasurableSet Tpos) (c₁ c₂ : ℝ) : LiuSamplePath :=
  ofDeriv (fun s ↦ Tpos.indicator (fun _ ↦ c₁) s + Tposᶜ.indicator (fun _ ↦ c₂) s)
    ((measurable_const.indicator hTpos).add (measurable_const.indicator hTpos.compl))
    ⟨max ‖c₁‖₊ ‖c₂‖₊, fun t ↦ by
      by_cases ht : t ∈ Tpos
      · have hnot : t ∉ Tposᶜ := not_not.mpr ht
        simp [ht, hnot]
      · simp [ht]⟩

@[simp]
theorem twoStep_apply {Tpos : Set ℝ} (hTpos : MeasurableSet Tpos) (c₁ c₂ t : ℝ) :
    twoStep hTpos c₁ c₂ t =
      ∫ s in (0 : ℝ)..t, (Tpos.indicator (fun _ ↦ c₁) s + Tposᶜ.indicator (fun _ ↦ c₂) s) := by
  unfold twoStep; rfl

@[simp]
theorem twoStep_derivFun {Tpos : Set ℝ} (hTpos : MeasurableSet Tpos) (c₁ c₂ t : ℝ) :
    (twoStep hTpos c₁ c₂).derivFun t =
      Tpos.indicator (fun _ ↦ c₁) t + Tposᶜ.indicator (fun _ ↦ c₂) t := by
  unfold twoStep; rfl

instance : Inhabited LiuSamplePath := ⟨linear 0⟩

end LiuSamplePath

end SamplePaths

/-! ### 3. Canonical Contour Realization and Derivative-Envelope Measure Theorems -/

section CanonicalRealization

/-- Unimodal standard normal possibility contour
$\rho(x) = 2 \min(\Phi_{0,1}(x),\, 1 - \Phi_{0,1}(x))$ on $\mathbb{R}$. -/
def stdNormalContour (x : ℝ) : ℝ :=
  2 * min (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.stdNormalContour`. -/
theorem stdNormalContour_def :
    stdNormalContour =
      fun x ↦ 2 * min (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x) := by
  unfold stdNormalContour; rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.stdNormalContour`. -/
@[simp, grind =]
theorem stdNormalContour_apply (x : ℝ) :
    stdNormalContour x = 2 * min (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x) := by
  unfold stdNormalContour; rfl

private lemma continuous_stdNormalContour : Continuous stdNormalContour := by
  have hc := isRegularUncertainDist_stdNormalUncertainDist.continuous
  rw [stdNormalContour_def]
  fun_prop

private lemma stdNormalContour_mem_Icc (x : ℝ) : stdNormalContour x ∈ Icc (0 : ℝ) 1 := by
  have hx := isRegularUncertainDist_stdNormalUncertainDist.mem_Icc x
  rw [stdNormalContour_apply]
  exact ⟨mul_nonneg (by norm_num) (le_min hx.1 (sub_nonneg.mpr hx.2)),
    by linarith [min_le_left (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x),
      min_le_right (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x)]⟩

private lemma stdNormalContour_zero : stdNormalContour 0 = 1 := by
  have h0 : stdNormalUncertainDist 0 = 1 / 2 := by
    rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]
    norm_num
  rw [stdNormalContour_apply, h0]
  norm_num

private lemma stdNormalContour_stdNormalInvDist {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    stdNormalContour (stdNormalInvDist α) = 2 * min α (1 - α) := by
  have hval : stdNormalUncertainDist (stdNormalInvDist α) = α := by
    rw [← invUncertainDist_stdNormalUncertainDist_eq hα]
    exact apply_invUncertainDist isRegularUncertainDist_stdNormalUncertainDist hα
  rw [stdNormalContour_apply, hval]

private lemma stdNormalContour_le_of_le_inv {α x : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hx : x ≤ stdNormalInvDist α) :
    stdNormalContour x ≤ 2 * α := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have hΦx : stdNormalUncertainDist x ≤ α :=
    (le_invUncertainDist_iff hreg hα x).mp
      ((invUncertainDist_stdNormalUncertainDist_eq hα).symm ▸ hx)
  rw [stdNormalContour_apply]
  linarith [min_le_left (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x)]

private lemma stdNormalContour_le_of_ge_one_sub_inv {α x : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hx : stdNormalInvDist (1 - α) ≤ x) :
    stdNormalContour x ≤ 2 * α := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hΦx : 1 - α ≤ stdNormalUncertainDist x :=
    (invUncertainDist_le_iff hreg h1α x).mp
      ((invUncertainDist_stdNormalUncertainDist_eq h1α).symm ▸ hx)
  rw [stdNormalContour_apply]
  linarith [min_le_right (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x)]

private lemma stdNormalContour_le_of_gt_inv {α x : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hx : stdNormalInvDist α < x) :
    stdNormalContour x ≤ 2 * (1 - α) := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have hΦx : α < stdNormalUncertainDist x :=
    (invUncertainDist_lt_iff hreg hα x).mp
      ((invUncertainDist_stdNormalUncertainDist_eq hα).symm ▸ hx)
  rw [stdNormalContour_apply]
  linarith [min_le_right (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x)]

private lemma stdNormalContour_le_of_lt_one_sub_inv {α x : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hx : x < stdNormalInvDist (1 - α)) :
    stdNormalContour x ≤ 2 * (1 - α) := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hΦx : stdNormalUncertainDist x < 1 - α :=
    (lt_invUncertainDist_iff hreg h1α x).mp
      ((invUncertainDist_stdNormalUncertainDist_eq h1α).symm ▸ hx)
  rw [stdNormalContour_apply]
  linarith [min_le_left (stdNormalUncertainDist x) (1 - stdNormalUncertainDist x)]

private lemma exists_gt_stdNormalContour_gt (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > x₀, stdNormalContour x₀ - ε / 2 < stdNormalContour c := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (continuous_stdNormalContour.continuousAt (Ioi_mem_nhds (by linarith :
      stdNormalContour x₀ - ε / 2 < stdNormalContour x₀)))
  refine ⟨x₀ + δ / 2, by linarith, hδ (Metric.mem_ball.mpr ?_)⟩
  rw [Real.dist_eq, show x₀ + δ / 2 - x₀ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
  linarith

private lemma exists_lt_stdNormalContour_gt (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c < x₀, stdNormalContour x₀ - ε / 2 < stdNormalContour c := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (continuous_stdNormalContour.continuousAt (Ioi_mem_nhds (by linarith :
      stdNormalContour x₀ - ε / 2 < stdNormalContour x₀)))
  refine ⟨x₀ - δ / 2, by linarith, hδ (Metric.mem_ball.mpr ?_)⟩
  rw [Real.dist_eq, show x₀ - δ / 2 - x₀ = -(δ / 2) by ring, abs_neg,
    abs_of_pos (half_pos hδ_pos)]
  linarith

/-- Path-space possibility contour $\pi_0(\omega) = \inf_{t \in \mathbb{R}} \rho(\omega'(t))$ on
`LiuSamplePath`. -/
def liuPathContour (ω : LiuSamplePath) : ℝ :=
  ⨅ t : ℝ, stdNormalContour (ω.derivFun t)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.liuPathContour`. -/
theorem liuPathContour_def :
    liuPathContour = fun ω ↦ ⨅ t : ℝ, stdNormalContour (ω.derivFun t) := by
  unfold liuPathContour; rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.liuPathContour`. -/
@[simp, grind =]
theorem liuPathContour_apply (ω : LiuSamplePath) :
    liuPathContour ω = ⨅ t : ℝ, stdNormalContour (ω.derivFun t) := by
  unfold liuPathContour; rfl

/-- On linear paths `t ↦ c * t`, `liuPathContour` evaluates to `stdNormalContour c`. -/
theorem liuPathContour_linear (c : ℝ) :
    liuPathContour (LiuSamplePath.linear c) = stdNormalContour c := by
  rw [liuPathContour_apply]
  simp only [LiuSamplePath.linear_derivFun]
  exact ciInf_const

private lemma liuPathContour_twoStep_of_eq {Tpos : Set ℝ} (hTpos : MeasurableSet Tpos)
    {c₁ c₂ v : ℝ} (hv₁ : stdNormalContour c₁ = v) (hv₂ : stdNormalContour c₂ = v) :
    liuPathContour (LiuSamplePath.twoStep hTpos c₁ c₂) = v := by
  rw [liuPathContour_apply]
  have hconst : (fun t : ℝ ↦ stdNormalContour ((LiuSamplePath.twoStep hTpos c₁ c₂).derivFun t)) =
      fun _ ↦ v := by
    ext t
    simp only [LiuSamplePath.twoStep_derivFun]
    by_cases ht : t ∈ Tpos
    · have hnot : t ∉ Tposᶜ := not_not.mpr ht
      simp only [indicator_of_mem ht, indicator_of_notMem hnot, add_zero, hv₁]
    · simp only [indicator_of_notMem ht, indicator_of_mem (show t ∈ Tposᶜ from ht),
        zero_add, hv₂]
  rw [hconst]
  exact ciInf_const

/-- Values of `liuPathContour` lie in `[0, 1]`. -/
theorem liuPathContour_mem_Icc (ω : LiuSamplePath) : liuPathContour ω ∈ Icc (0 : ℝ) 1 := by
  have hbdd : BddBelow (range fun t : ℝ ↦ stdNormalContour (ω.derivFun t)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (stdNormalContour_mem_Icc _).1⟩
  exact ⟨le_ciInf fun t ↦ (stdNormalContour_mem_Icc _).1,
    (ciInf_le hbdd 0).trans (stdNormalContour_mem_Icc _).2⟩

/-- Normalization of `liuPathContour`: `sSup (range liuPathContour) = 1`. -/
theorem sSup_range_liuPathContour_eq_one : sSup (range liuPathContour) = 1 := by
  apply le_antisymm
  · exact csSup_le (range_nonempty _) fun _ ⟨ω, hω⟩ ↦ hω ▸ (liuPathContour_mem_Icc ω).2
  · calc (1 : ℝ) = liuPathContour (LiuSamplePath.linear 0) := by
          rw [liuPathContour_linear, stdNormalContour_zero]
      _ ≤ sSup (range liuPathContour) :=
          le_csSup ⟨1, by rintro _ ⟨ω, rfl⟩; exact (liuPathContour_mem_Icc ω).2⟩
            (mem_range_self _)

/-- Credibility measure on `LiuSamplePath` satisfies Liu's uncertain measure axioms. -/
theorem isUncertainMeasure_credibilityMeasure_liuPathContour :
    IsUncertainMeasure (credibilityMeasure liuPathContour) :=
  isUncertainMeasure_credibilityMeasure liuPathContour_mem_Icc
    sSup_range_liuPathContour_eq_one

/-- Product possibility contour on `ι → LiuSamplePath`. -/
def liuMultiContour {ι : Type*} (ω : ι → LiuSamplePath) : ℝ :=
  prodContour (fun _ : ι ↦ liuPathContour) ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.liuMultiContour`. -/
theorem liuMultiContour_def {ι : Type*} :
    (liuMultiContour : (ι → LiuSamplePath) → ℝ) = prodContour (fun _ : ι ↦ liuPathContour) := by
  unfold liuMultiContour; rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.liuMultiContour`. -/
@[simp, grind =]
theorem liuMultiContour_apply {ι : Type*} (ω : ι → LiuSamplePath) :
    liuMultiContour ω = ⨅ i : ι, liuPathContour (ω i) := by
  rw [liuMultiContour_def, prodContour_apply]

/-- Canonical multi-dimensional Liu process `C i t ω = ω i t` on `ι → LiuSamplePath`. -/
def canonicalMultiLiuProcess {ι : Type*} (i : ι) (t : ℝ) (ω : ι → LiuSamplePath) : ℝ :=
  ω i t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.canonicalMultiLiuProcess`. -/
theorem canonicalMultiLiuProcess_def {ι : Type*} (i : ι) (t : ℝ) :
    (canonicalMultiLiuProcess i t : (ι → LiuSamplePath) → ℝ) = fun ω ↦ ω i t := by
  unfold canonicalMultiLiuProcess; rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.canonicalMultiLiuProcess`. -/
@[simp, grind =]
theorem canonicalMultiLiuProcess_apply {ι : Type*} (i : ι) (t : ℝ) (ω : ι → LiuSamplePath) :
    canonicalMultiLiuProcess i t ω = ω i t := by
  unfold canonicalMultiLiuProcess; rfl

/-- For any nonempty index type `ι`, `credibilityMeasure liuMultiContour` is an
`IsUncertainMeasure`. -/
theorem isUncertainMeasure_credibilityMeasure_liuMultiContour {ι : Type*} [Nonempty ι] :
    IsUncertainMeasure (credibilityMeasure (liuMultiContour (ι := ι))) :=
  isUncertainMeasure_credibilityMeasure_prodContour (fun _ ↦ liuPathContour_mem_Icc)
    (fun _ ↦ sSup_range_liuPathContour_eq_one)

/-- For any nonempty index type `ι`, `credibilityMeasure liuMultiContour` satisfies Liu's Product
Axiom `IsUncertainProd` with respect to coordinate credibility measures. -/
theorem isUncertainProd_credibilityMeasure_liuMultiContour {ι : Type*} [Nonempty ι] :
    IsUncertainProd (credibilityMeasure (liuMultiContour (ι := ι)))
      (fun _ ↦ credibilityMeasure liuPathContour) :=
  isUncertainProd_credibilityMeasure (fun _ ↦ liuPathContour_mem_Icc)
    (fun _ ↦ sSup_range_liuPathContour_eq_one)

private lemma possibilityMeasure_liuPath_eq_one_of_zero_mem {E : Set LiuSamplePath}
    (h0 : LiuSamplePath.linear 0 ∈ E) : possibilityMeasure liuPathContour E = 1 := by
  apply le_antisymm (possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) E)
  calc (1 : ℝ) = liuPathContour (LiuSamplePath.linear 0) := by
        rw [liuPathContour_linear, stdNormalContour_zero]
    _ ≤ possibilityMeasure liuPathContour E :=
        le_possibilityMeasure_of_mem
          (bddAbove_image_of_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) E) h0

private lemma zero_mem_le_envelope {Tpos Tneg : Set ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_ge : 1 / 2 ≤ α) :
    LiuSamplePath.linear 0 ∈
      {ω : LiuSamplePath |
        (∀ t ∈ Tpos, ω.derivFun t ≤ stdNormalInvDist α) ∧
        (∀ t ∈ Tneg, stdNormalInvDist (1 - α) ≤ ω.derivFun t)} := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hΦ0 : stdNormalUncertainDist 0 = 1 / 2 := by
    rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]; norm_num
  have h0_le : 0 ≤ stdNormalInvDist α := by
    rw [← invUncertainDist_stdNormalUncertainDist_eq hα, le_invUncertainDist_iff hreg hα, hΦ0]
    exact hα_ge
  have h1α_le : stdNormalInvDist (1 - α) ≤ 0 := by
    rw [← invUncertainDist_stdNormalUncertainDist_eq h1α, invUncertainDist_le_iff hreg h1α, hΦ0]
    linarith
  exact ⟨fun _ _ ↦ h0_le, fun _ _ ↦ h1α_le⟩

private lemma zero_mem_lt_envelope {Tpos Tneg : Set ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_lt : α < 1 / 2) :
    LiuSamplePath.linear 0 ∈
      {ω : LiuSamplePath |
        (∀ t ∈ Tpos, stdNormalInvDist α < ω.derivFun t) ∧
        (∀ t ∈ Tneg, ω.derivFun t < stdNormalInvDist (1 - α))} := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hΦ0 : stdNormalUncertainDist 0 = 1 / 2 := by
    rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]; norm_num
  have h0_gt : stdNormalInvDist α < 0 := by
    rw [← invUncertainDist_stdNormalUncertainDist_eq hα, invUncertainDist_lt_iff hreg hα, hΦ0]
    exact hα_lt
  have h1α_gt : 0 < stdNormalInvDist (1 - α) := by
    rw [← invUncertainDist_stdNormalUncertainDist_eq h1α, lt_invUncertainDist_iff hreg h1α, hΦ0]
    linarith
  exact ⟨fun _ _ ↦ h0_gt, fun _ _ ↦ h1α_gt⟩

/-- **Single-process closed derivative-envelope credibility theorem**: for any disjoint sets
`Tpos, Tneg ⊆ ℝ` with `(Tpos ∪ Tneg).Nonempty`, `MeasurableSet Tpos`, and any `α ∈ (0, 1)`, the
event that a canonical Liu process has derivative `≤ Φ⁻¹(α)` on `Tpos` and `≥ Φ⁻¹(1 - α)` on `Tneg`
has credibility measure `α`. -/
theorem credibilityMeasure_liuPath_le_envelope {Tpos Tneg : Set ℝ}
    (hne : (Tpos ∪ Tneg).Nonempty) (hTpos : MeasurableSet Tpos) (hdisj : Disjoint Tpos Tneg)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    credibilityMeasure liuPathContour
      {ω : LiuSamplePath |
        (∀ t ∈ Tpos, ω.derivFun t ≤ stdNormalInvDist α) ∧
        (∀ t ∈ Tneg, stdNormalInvDist (1 - α) ≤ ω.derivFun t)} = α := by
  let E : Set LiuSamplePath :=
    {ω : LiuSamplePath |
      (∀ t ∈ Tpos, ω.derivFun t ≤ stdNormalInvDist α) ∧
      (∀ t ∈ Tneg, stdNormalInvDist (1 - α) ≤ ω.derivFun t)}
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hbdd_P : BddAbove (liuPathContour '' E) :=
    bddAbove_image_of_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) E
  have hbdd_Pc : BddAbove (liuPathContour '' Eᶜ) :=
    bddAbove_image_of_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) Eᶜ
  have hbdd_inf : ∀ ω : LiuSamplePath,
      BddBelow (range fun t : ℝ ↦ stdNormalContour (ω.derivFun t)) := fun ω ↦
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (stdNormalContour_mem_Icc _).1⟩
  have hne_cases : Tpos.Nonempty ∨ Tneg.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hne
    exact ht₀.imp (fun h ↦ ⟨t₀, h⟩) (fun h ↦ ⟨t₀, h⟩)
  by_cases hα_half : α ≤ 1 / 2
  · have hPE : possibilityMeasure liuPathContour E = 2 * α := by
      apply le_antisymm
      · rcases E.eq_empty_or_nonempty with hEmp | hneE
        · rw [hEmp, possibilityMeasure_empty]; linarith [hα.1]
        · rw [possibilityMeasure_apply]; refine csSup_le (hneE.image _) ?_
          rintro _ ⟨ω, hω, rfl⟩
          rcases hne_cases with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_le_inv hα (hω.1 t₀ ht₀))
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_ge_one_sub_inv hα (hω.2 t₀ ht₀))
      · let ω_wit := LiuSamplePath.twoStep hTpos (stdNormalInvDist α) (stdNormalInvDist (1 - α))
        have hmem : ω_wit ∈ E := by
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · have hnot : t ∉ Tposᶜ := not_not.mpr ht
            simp only [ω_wit, LiuSamplePath.twoStep_derivFun, indicator_of_mem ht,
              indicator_of_notMem hnot, add_zero, le_rfl]
          · have hnot : t ∉ Tpos := Set.disjoint_right.mp hdisj ht
            simp only [ω_wit, LiuSamplePath.twoStep_derivFun, indicator_of_notMem hnot,
              indicator_of_mem (show t ∈ Tposᶜ from hnot), zero_add, le_rfl]
        have hval₁ : stdNormalContour (stdNormalInvDist α) = 2 * α := by
          rw [stdNormalContour_stdNormalInvDist hα, min_eq_left (by linarith)]
        have hval₂ : stdNormalContour (stdNormalInvDist (1 - α)) = 2 * α := by
          rw [stdNormalContour_stdNormalInvDist h1α, sub_sub_cancel, min_eq_right (by linarith)]
        calc 2 * α = liuPathContour ω_wit :=
              (liuPathContour_twoStep_of_eq hTpos hval₁ hval₂).symm
          _ ≤ possibilityMeasure liuPathContour E := le_possibilityMeasure_of_mem hbdd_P hmem
    have hPEc : possibilityMeasure liuPathContour Eᶜ = 1 := by
      apply le_antisymm (possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) Eᶜ)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rcases hne_cases with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
      · obtain ⟨c, hc_gt, hc_val⟩ := exists_gt_stdNormalContour_gt (stdNormalInvDist α) hε
        have hmem_c : LiuSamplePath.linear c ∈ Eᶜ := fun hE ↦
          hc_gt.not_ge (hE.1 t₀ ht₀)
        have hle_c : stdNormalContour c ≤ possibilityMeasure liuPathContour Eᶜ := by
          simpa only [liuPathContour_linear] using le_possibilityMeasure_of_mem hbdd_Pc hmem_c
        have hmin : min α (1 - α) = α := min_eq_left (by linarith)
        have h0_eq : stdNormalContour (stdNormalInvDist α) = 2 * α := by
          rw [stdNormalContour_stdNormalInvDist hα, hmin]
        by_cases hα_eq : α = 1 / 2
        · linarith
        · have hα_lt : α < 1 / 2 := lt_of_le_of_ne hα_half hα_eq
          have h0_not : LiuSamplePath.linear 0 ∉ E := by
            intro hE
            have h0le := hE.1 t₀ ht₀
            simp only [LiuSamplePath.linear_derivFun] at h0le
            have hlt0 : stdNormalInvDist α < 0 := by
              rw [← invUncertainDist_stdNormalUncertainDist_eq hα,
                invUncertainDist_lt_iff isRegularUncertainDist_stdNormalUncertainDist hα]
              rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]; norm_num; exact hα_lt
            linarith
          have h1 := possibilityMeasure_liuPath_eq_one_of_zero_mem (E := Eᶜ) h0_not
          linarith
      · by_cases hα_eq : α = 1 / 2
        · obtain ⟨c, hc_lt, hc_val⟩ := exists_lt_stdNormalContour_gt (stdNormalInvDist (1 - α)) hε
          have hmem_c : LiuSamplePath.linear c ∈ Eᶜ := fun hE ↦
            hc_lt.not_ge (hE.2 t₀ ht₀)
          have hle_c : stdNormalContour c ≤ possibilityMeasure liuPathContour Eᶜ := by
            simpa only [liuPathContour_linear] using le_possibilityMeasure_of_mem hbdd_Pc hmem_c
          have h0_eq : stdNormalContour (stdNormalInvDist (1 - α)) = 1 := by
            rw [stdNormalContour_stdNormalInvDist h1α, hα_eq]; norm_num
          linarith
        · have hα_lt : α < 1 / 2 := lt_of_le_of_ne hα_half hα_eq
          have h0_not : LiuSamplePath.linear 0 ∉ E := by
            intro hE
            have h0ge := hE.2 t₀ ht₀
            simp only [LiuSamplePath.linear_derivFun] at h0ge
            have hgt0 : 0 < stdNormalInvDist (1 - α) := by
              rw [← invUncertainDist_stdNormalUncertainDist_eq h1α,
                lt_invUncertainDist_iff isRegularUncertainDist_stdNormalUncertainDist h1α]
              rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]; norm_num; linarith
            linarith
          have h1 := possibilityMeasure_liuPath_eq_one_of_zero_mem (E := Eᶜ) h0_not
          linarith
    rw [credibilityMeasure_apply, necessityMeasure_apply, hPE, hPEc]
    ring
  · have hα_gt : 1 / 2 < α := not_le.mp hα_half
    have hPE : possibilityMeasure liuPathContour E = 1 :=
      possibilityMeasure_liuPath_eq_one_of_zero_mem (zero_mem_le_envelope hα hα_gt.le)
    have hPEc : possibilityMeasure liuPathContour Eᶜ = 2 * (1 - α) := by
      apply le_antisymm
      · rcases Eᶜ.eq_empty_or_nonempty with hEmp | hneEc
        · rw [hEmp, possibilityMeasure_empty]; linarith [hα.2]
        · rw [possibilityMeasure_apply]; refine csSup_le (hneEc.image _) ?_
          rintro _ ⟨ω, hω, rfl⟩
          have hnot : (∃ t ∈ Tpos, stdNormalInvDist α < ω.derivFun t) ∨
              (∃ t ∈ Tneg, ω.derivFun t < stdNormalInvDist (1 - α)) := by
            by_contra hall; push Not at hall
            exact hω ⟨hall.1, hall.2⟩
          rcases hnot with ⟨t₀, ht₀, hgt⟩ | ⟨t₀, ht₀, hlt⟩
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_gt_inv hα hgt)
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_lt_one_sub_inv hα hlt)
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        rcases hne_cases with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
        · obtain ⟨c, hc_gt, hc_val⟩ := exists_gt_stdNormalContour_gt (stdNormalInvDist α) hε
          have hmem_c : LiuSamplePath.linear c ∈ Eᶜ := fun hE ↦
            hc_gt.not_ge (hE.1 t₀ ht₀)
          have hle_c : stdNormalContour c ≤ possibilityMeasure liuPathContour Eᶜ := by
            simpa only [liuPathContour_linear] using le_possibilityMeasure_of_mem hbdd_Pc hmem_c
          have h0_eq : stdNormalContour (stdNormalInvDist α) = 2 * (1 - α) := by
            rw [stdNormalContour_stdNormalInvDist hα, min_eq_right (by linarith)]
          linarith
        · obtain ⟨c, hc_lt, hc_val⟩ := exists_lt_stdNormalContour_gt (stdNormalInvDist (1 - α)) hε
          have hmem_c : LiuSamplePath.linear c ∈ Eᶜ := fun hE ↦
            hc_lt.not_ge (hE.2 t₀ ht₀)
          have hle_c : stdNormalContour c ≤ possibilityMeasure liuPathContour Eᶜ := by
            simpa only [liuPathContour_linear] using le_possibilityMeasure_of_mem hbdd_Pc hmem_c
          have h0_eq : stdNormalContour (stdNormalInvDist (1 - α)) = 2 * (1 - α) := by
            rw [stdNormalContour_stdNormalInvDist h1α, sub_sub_cancel, min_eq_left (by linarith)]
          linarith
    rw [credibilityMeasure_apply, necessityMeasure_apply, hPE, hPEc]
    ring

/-- **Single-process strict derivative-envelope credibility theorem**: for any disjoint sets
`Tpos, Tneg ⊆ ℝ` with `(Tpos ∪ Tneg).Nonempty`, `MeasurableSet Tpos`, and any `α ∈ (0, 1)`, the
event that a canonical Liu process has derivative `> Φ⁻¹(α)` on `Tpos` and `< Φ⁻¹(1 - α)` on `Tneg`
has credibility measure `1 - α`. -/
theorem credibilityMeasure_liuPath_lt_envelope {Tpos Tneg : Set ℝ}
    (hne : (Tpos ∪ Tneg).Nonempty) (hTpos : MeasurableSet Tpos) (hdisj : Disjoint Tpos Tneg)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    credibilityMeasure liuPathContour
      {ω : LiuSamplePath |
        (∀ t ∈ Tpos, stdNormalInvDist α < ω.derivFun t) ∧
        (∀ t ∈ Tneg, ω.derivFun t < stdNormalInvDist (1 - α))} = 1 - α := by
  let F : Set LiuSamplePath :=
    {ω : LiuSamplePath |
      (∀ t ∈ Tpos, stdNormalInvDist α < ω.derivFun t) ∧
      (∀ t ∈ Tneg, ω.derivFun t < stdNormalInvDist (1 - α))}
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
  have hbdd_P : BddAbove (liuPathContour '' F) :=
    bddAbove_image_of_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) F
  have hbdd_Pc : BddAbove (liuPathContour '' Fᶜ) :=
    bddAbove_image_of_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) Fᶜ
  have hbdd_inf : ∀ ω : LiuSamplePath,
      BddBelow (range fun t : ℝ ↦ stdNormalContour (ω.derivFun t)) := fun ω ↦
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (stdNormalContour_mem_Icc _).1⟩
  have hne_cases : Tpos.Nonempty ∨ Tneg.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hne
    exact ht₀.imp (fun h ↦ ⟨t₀, h⟩) (fun h ↦ ⟨t₀, h⟩)
  by_cases hα_half : α < 1 / 2
  · have hPF : possibilityMeasure liuPathContour F = 1 :=
      possibilityMeasure_liuPath_eq_one_of_zero_mem (zero_mem_lt_envelope hα hα_half)
    have hPFc : possibilityMeasure liuPathContour Fᶜ = 2 * α := by
      apply le_antisymm
      · rcases Fᶜ.eq_empty_or_nonempty with hEmp | hneFc
        · rw [hEmp, possibilityMeasure_empty]; linarith [hα.1]
        · rw [possibilityMeasure_apply]; refine csSup_le (hneFc.image _) ?_
          rintro _ ⟨ω, hω, rfl⟩
          have hnot : (∃ t ∈ Tpos, ω.derivFun t ≤ stdNormalInvDist α) ∨
              (∃ t ∈ Tneg, stdNormalInvDist (1 - α) ≤ ω.derivFun t) := by
            by_contra hall; push Not at hall
            exact hω ⟨hall.1, hall.2⟩
          rcases hnot with ⟨t₀, ht₀, hle⟩ | ⟨t₀, ht₀, hge⟩
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_le_inv hα hle)
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_ge_one_sub_inv hα hge)
      · rcases hne_cases with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
        · have hmem : LiuSamplePath.linear (stdNormalInvDist α) ∈ Fᶜ := fun hF ↦
            lt_irrefl _ (hF.1 t₀ ht₀)
          calc 2 * α = stdNormalContour (stdNormalInvDist α) := by
                rw [stdNormalContour_stdNormalInvDist hα, min_eq_left (by linarith)]
            _ = liuPathContour (LiuSamplePath.linear (stdNormalInvDist α)) :=
                (liuPathContour_linear _).symm
            _ ≤ possibilityMeasure liuPathContour Fᶜ := le_possibilityMeasure_of_mem hbdd_Pc hmem
        · have hmem : LiuSamplePath.linear (stdNormalInvDist (1 - α)) ∈ Fᶜ := fun hF ↦
            lt_irrefl _ (hF.2 t₀ ht₀)
          calc 2 * α = stdNormalContour (stdNormalInvDist (1 - α)) := by
                rw [stdNormalContour_stdNormalInvDist h1α, sub_sub_cancel,
                  min_eq_right (by linarith)]
            _ = liuPathContour (LiuSamplePath.linear (stdNormalInvDist (1 - α))) :=
                (liuPathContour_linear _).symm
            _ ≤ possibilityMeasure liuPathContour Fᶜ := le_possibilityMeasure_of_mem hbdd_Pc hmem
    rw [credibilityMeasure_apply, necessityMeasure_apply, hPF, hPFc]
    ring
  · have hα_ge : 1 / 2 ≤ α := not_lt.mp hα_half
    have hPF : possibilityMeasure liuPathContour F = 2 * (1 - α) := by
      apply le_antisymm
      · rcases F.eq_empty_or_nonempty with hEmp | hneF
        · rw [hEmp, possibilityMeasure_empty]; linarith [hα.2]
        · rw [possibilityMeasure_apply]; refine csSup_le (hneF.image _) ?_
          rintro _ ⟨ω, hω, rfl⟩
          rcases hne_cases with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_gt_inv hα (hω.1 t₀ ht₀))
          · exact (ciInf_le (hbdd_inf ω) t₀).trans
              (stdNormalContour_le_of_lt_one_sub_inv hα (hω.2 t₀ ht₀))
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨c₁, hc₁_gt, hc₁_val⟩ := exists_gt_stdNormalContour_gt (stdNormalInvDist α) hε
        obtain ⟨c₂, hc₂_lt, hc₂_val⟩ := exists_lt_stdNormalContour_gt (stdNormalInvDist (1 - α)) hε
        let ω_wit := LiuSamplePath.twoStep hTpos c₁ c₂
        have hmem_c : ω_wit ∈ F := by
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · have hnot : t ∉ Tposᶜ := not_not.mpr ht
            simp only [ω_wit, LiuSamplePath.twoStep_derivFun, indicator_of_mem ht,
              indicator_of_notMem hnot, add_zero, hc₁_gt]
          · have hnot : t ∉ Tpos := Set.disjoint_right.mp hdisj ht
            simp only [ω_wit, LiuSamplePath.twoStep_derivFun, indicator_of_notMem hnot,
              indicator_of_mem (show t ∈ Tposᶜ from hnot), zero_add, hc₂_lt]
        have h0₁ : stdNormalContour (stdNormalInvDist α) = 2 * (1 - α) := by
          rw [stdNormalContour_stdNormalInvDist hα, min_eq_right (by linarith)]
        have h0₂ : stdNormalContour (stdNormalInvDist (1 - α)) = 2 * (1 - α) := by
          rw [stdNormalContour_stdNormalInvDist h1α, sub_sub_cancel, min_eq_left (by linarith)]
        have hle_wit : 2 * (1 - α) - ε / 2 ≤ liuPathContour ω_wit := by
          rw [liuPathContour_apply]
          refine le_ciInf fun t ↦ ?_
          simp only [ω_wit, LiuSamplePath.twoStep_derivFun]
          by_cases ht : t ∈ Tpos
          · have hnot : t ∉ Tposᶜ := not_not.mpr ht
            simp only [indicator_of_mem ht, indicator_of_notMem hnot, add_zero]; linarith
          · simp only [indicator_of_notMem ht, indicator_of_mem (show t ∈ Tposᶜ from ht),
              zero_add]; linarith
        have hle_F : liuPathContour ω_wit ≤ possibilityMeasure liuPathContour F :=
          le_possibilityMeasure_of_mem hbdd_P hmem_c
        linarith
    have hPFc : possibilityMeasure liuPathContour Fᶜ = 1 := by
      apply le_antisymm (possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) Fᶜ)
      rcases hne_cases with ⟨t₀, ht₀⟩ | ⟨t₀, ht₀⟩
      · have hmem : LiuSamplePath.linear (stdNormalInvDist α) ∈ Fᶜ := fun hF ↦
          lt_irrefl _ (hF.1 t₀ ht₀)
        rcases eq_or_lt_of_le hα_ge with rfl | hgt
        · calc (1 : ℝ) = stdNormalContour (stdNormalInvDist (1 / 2)) := by
                  rw [stdNormalContour_stdNormalInvDist hα]; norm_num
            _ = liuPathContour (LiuSamplePath.linear (stdNormalInvDist (1 / 2))) :=
                  (liuPathContour_linear _).symm
            _ ≤ possibilityMeasure liuPathContour Fᶜ := le_possibilityMeasure_of_mem hbdd_Pc hmem
        · exact (possibilityMeasure_liuPath_eq_one_of_zero_mem (E := Fᶜ) fun hF ↦ by
            have h0 := zero_mem_le_envelope (Tpos := Tpos) (Tneg := Tneg) hα hgt.le
            linarith [h0.1 t₀ ht₀, hF.1 t₀ ht₀]).ge
      · have hmem : LiuSamplePath.linear (stdNormalInvDist (1 - α)) ∈ Fᶜ := fun hF ↦
          lt_irrefl _ (hF.2 t₀ ht₀)
        rcases eq_or_lt_of_le hα_ge with rfl | hgt
        · calc (1 : ℝ) = stdNormalContour (stdNormalInvDist (1 - 1 / 2)) := by
                  rw [stdNormalContour_stdNormalInvDist h1α]; norm_num
            _ = liuPathContour (LiuSamplePath.linear (stdNormalInvDist (1 - 1 / 2))) :=
                  (liuPathContour_linear _).symm
            _ ≤ possibilityMeasure liuPathContour Fᶜ := le_possibilityMeasure_of_mem hbdd_Pc hmem
        · exact (possibilityMeasure_liuPath_eq_one_of_zero_mem (E := Fᶜ) fun hF ↦ by
            have h0 := zero_mem_le_envelope (Tpos := Tpos) (Tneg := Tneg) hα hgt.le
            linarith [h0.2 t₀ ht₀, hF.2 t₀ ht₀]).ge
    rw [credibilityMeasure_apply, necessityMeasure_apply, hPF, hPFc]
    ring

/-- **Multi-process closed derivative-envelope credibility theorem**: for any nonempty index type
`ι`, any family of disjoint sets `Tpos i, Tneg i ⊆ ℝ` with `(Tpos i ∪ Tneg i).Nonempty` and
`MeasurableSet (Tpos i)`, and any `α ∈ (0, 1)`, the intersection event `⋂ i, Λ_{i1}^+ ∩ Λ_{i1}^-`
has product credibility measure `α`. -/
theorem credibilityMeasure_liuMulti_le_envelope {ι : Type*} [Nonempty ι]
    {Tpos Tneg : ι → Set ℝ} (hne : ∀ i, (Tpos i ∪ Tneg i).Nonempty)
    (hTpos : ∀ i, MeasurableSet (Tpos i)) (hdisj : ∀ i, Disjoint (Tpos i) (Tneg i))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    credibilityMeasure (liuMultiContour (ι := ι))
      {ω : ι → LiuSamplePath | ∀ i,
        (∀ t ∈ Tpos i, (ω i).derivFun t ≤ stdNormalInvDist α) ∧
        (∀ t ∈ Tneg i, stdNormalInvDist (1 - α) ≤ (ω i).derivFun t)} = α := by
  have hrect :
      {ω : ι → LiuSamplePath | ∀ i,
        (∀ t ∈ Tpos i, (ω i).derivFun t ≤ stdNormalInvDist α) ∧
        (∀ t ∈ Tneg i, stdNormalInvDist (1 - α) ≤ (ω i).derivFun t)} =
      Set.univ.pi fun i ↦
        {ω₀ : LiuSamplePath |
          (∀ t ∈ Tpos i, ω₀.derivFun t ≤ stdNormalInvDist α) ∧
          (∀ t ∈ Tneg i, stdNormalInvDist (1 - α) ≤ ω₀.derivFun t)} := by
    ext ω; simp
  rw [hrect, liuMultiContour_def,
    credibilityMeasure_iPi (fun _ ↦ liuPathContour_mem_Icc)
      (fun _ ↦ sSup_range_liuPathContour_eq_one)]
  simp only [credibilityMeasure_liuPath_le_envelope (hne _) (hTpos _) (hdisj _) hα,
    ciInf_const]

/-- **Multi-process strict derivative-envelope credibility theorem**: for any nonempty index type
`ι`, any family of disjoint sets `Tpos i, Tneg i ⊆ ℝ` with `(Tpos i ∪ Tneg i).Nonempty` and
`MeasurableSet (Tpos i)`, and any `α ∈ (0, 1)`, the intersection event `⋂ i, Λ_{i2}^+ ∩ Λ_{i2}^-`
has product credibility measure `1 - α`. -/
theorem credibilityMeasure_liuMulti_lt_envelope {ι : Type*} [Nonempty ι]
    {Tpos Tneg : ι → Set ℝ} (hne : ∀ i, (Tpos i ∪ Tneg i).Nonempty)
    (hTpos : ∀ i, MeasurableSet (Tpos i)) (hdisj : ∀ i, Disjoint (Tpos i) (Tneg i))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    credibilityMeasure (liuMultiContour (ι := ι))
      {ω : ι → LiuSamplePath | ∀ i,
        (∀ t ∈ Tpos i, stdNormalInvDist α < (ω i).derivFun t) ∧
        (∀ t ∈ Tneg i, (ω i).derivFun t < stdNormalInvDist (1 - α))} = 1 - α := by
  have hrect :
      {ω : ι → LiuSamplePath | ∀ i,
        (∀ t ∈ Tpos i, stdNormalInvDist α < (ω i).derivFun t) ∧
        (∀ t ∈ Tneg i, (ω i).derivFun t < stdNormalInvDist (1 - α))} =
      Set.univ.pi fun i ↦
        {ω₀ : LiuSamplePath |
          (∀ t ∈ Tpos i, stdNormalInvDist α < ω₀.derivFun t) ∧
          (∀ t ∈ Tneg i, ω₀.derivFun t < stdNormalInvDist (1 - α))} := by
    ext ω; simp
  rw [hrect, liuMultiContour_def,
    credibilityMeasure_iPi (fun _ ↦ liuPathContour_mem_Icc)
      (fun _ ↦ sSup_range_liuPathContour_eq_one)]
  simp only [credibilityMeasure_liuPath_lt_envelope (hne _) (hTpos _) (hdisj _) hα,
    ciInf_const]

private lemma normalUncertainDist_zero_eq_stdNormal {s x : ℝ} (hs : 0 < s) :
    normalUncertainDist 0 s x = stdNormalUncertainDist (x / s) := by
  rw [stdNormalUncertainDist_apply, normalUncertainDist_apply, normalUncertainDist_apply]
  have hs0 : s ≠ 0 := hs.ne'
  have harg : Real.pi * (0 - x) / (Real.sqrt 3 * s) =
      Real.pi * (0 - x / s) / (Real.sqrt 3 * 1) := by
    rw [zero_sub, zero_sub]
    field_simp
  rw [harg]

private lemma exists_derivFun_le_of_sub_le {ω : LiuSamplePath} {a b c : ℝ} (hab : a < b)
    (h : ω b - ω a ≤ c * (b - a)) : ∃ u ∈ Ioc a b, ω.derivFun u ≤ c := by
  by_contra hnot
  push Not at hnot
  have hint : IntervalIntegrable (fun u ↦ ω.derivFun u - c) volume a b :=
    (ω.intervalIntegrable_derivFun a b).sub intervalIntegrable_const
  have hpos_ae : ∀ᵐ u ∂volume.restrict (Ioc a b), 0 ≤ ω.derivFun u - c :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ sub_nonneg.mpr (hnot u hu).le
  have hsupp : Ioc a b ⊆ Function.support (fun u ↦ ω.derivFun u - c) ∩ Ioc a b := fun u hu ↦
    ⟨sub_ne_zero.mpr (hnot u hu).ne', hu⟩
  have hvol : 0 < volume (Function.support (fun u ↦ ω.derivFun u - c) ∩ Ioc a b) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsupp)
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  have hsetInt : 0 < ∫ u in Ioc a b, (ω.derivFun u - c) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hpos_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint)]
    exact hvol
  rw [← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_sub (ω.intervalIntegrable_derivFun a b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, ← ω.sub_eq_integral a b, mul_comm] at hsetInt
  linarith

private lemma exists_gt_derivFun_of_lt_sub {ω : LiuSamplePath} {a b c : ℝ} (hab : a < b)
    (h : c * (b - a) < ω b - ω a) : ∃ u ∈ Icc a b, c < ω.derivFun u := by
  by_contra hnot
  push Not at hnot
  have hle : ∫ u in a..b, ω.derivFun u ≤ ∫ _ in a..b, c :=
    intervalIntegral.integral_mono_on hab.le (ω.intervalIntegrable_derivFun a b)
      intervalIntegrable_const fun u hu ↦ hnot u hu
  rw [← ω.sub_eq_integral a b, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  linarith

private lemma stdNormalContour_le_of_le {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    stdNormalContour x ≤ stdNormalContour y := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have hΦx : stdNormalUncertainDist x ≤ stdNormalUncertainDist y := hreg.monotone hxy
  have hΦy : stdNormalUncertainDist y ≤ 1 / 2 := by
    have h0 : stdNormalUncertainDist 0 = 1 / 2 := by
      rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]; norm_num
    exact (hreg.monotone hy).trans h0.le
  rw [stdNormalContour_apply, stdNormalContour_apply,
    min_eq_left (by linarith), min_eq_left (by linarith)]
  linarith

private lemma stdNormalContour_le_of_ge {x y : ℝ} (hyx : y ≤ x) (hy : 0 ≤ y) :
    stdNormalContour x ≤ stdNormalContour y := by
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  have hΦx : stdNormalUncertainDist y ≤ stdNormalUncertainDist x := hreg.monotone hyx
  have hΦy : 1 / 2 ≤ stdNormalUncertainDist y := by
    have h0 : stdNormalUncertainDist 0 = 1 / 2 := by
      rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]; norm_num
    exact h0.ge.trans (hreg.monotone hy)
  rw [stdNormalContour_apply, stdNormalContour_apply,
    min_eq_right (by linarith), min_eq_right (by linarith)]
  linarith

private lemma uncertainDist_liuPathContour_sub (t : ℝ) {s : ℝ} (hs : 0 < s) :
    uncertainDist (credibilityMeasure liuPathContour) (fun ω ↦ ω (t + s) - ω t) =
      normalUncertainDist 0 s := by
  ext x
  rw [uncertainDist_apply, normalUncertainDist_zero_eq_stdNormal hs]
  let E : Set LiuSamplePath := {ω : LiuSamplePath | ω (t + s) - ω t ≤ x}
  change credibilityMeasure liuPathContour E = stdNormalUncertainDist (x / s)
  have hbdd_P : BddAbove (liuPathContour '' E) :=
    bddAbove_image_of_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) E
  have hbdd_Pc : BddAbove (liuPathContour '' Eᶜ) :=
    bddAbove_image_of_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) Eᶜ
  have hbdd_inf : ∀ ω : LiuSamplePath,
      BddBelow (range fun u : ℝ ↦ stdNormalContour (ω.derivFun u)) := fun ω ↦
    ⟨0, by rintro _ ⟨u, rfl⟩; exact (stdNormalContour_mem_Icc _).1⟩
  have h0_eq : stdNormalUncertainDist 0 = 1 / 2 := by
    rw [stdNormalUncertainDist_apply, normalUncertainDist_apply]; norm_num
  have hreg := isRegularUncertainDist_stdNormalUncertainDist
  by_cases hx : x ≤ 0
  · have hxs : x / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hs.le
    have hΦ_le : stdNormalUncertainDist (x / s) ≤ 1 / 2 := (hreg.monotone hxs).trans h0_eq.le
    have hsc_eq : stdNormalContour (x / s) = 2 * stdNormalUncertainDist (x / s) := by
      rw [stdNormalContour_apply, min_eq_left (by linarith)]
    have hPE : possibilityMeasure liuPathContour E = 2 * stdNormalUncertainDist (x / s) := by
      apply le_antisymm
      · rcases E.eq_empty_or_nonempty with hEmp | hneE
        · rw [hEmp, possibilityMeasure_empty]
          exact mul_nonneg (by norm_num) (hreg.mem_Icc _).1
        · rw [possibilityMeasure_apply]; refine csSup_le (hneE.image _) ?_
          rintro _ ⟨ω, hω, rfl⟩
          have hsub : ω (t + s) - ω t ≤ (x / s) * ((t + s) - t) := by
            have hmul : (x / s) * ((t + s) - t) = x := by
              rw [add_sub_cancel_left, div_mul_cancel₀ _ hs.ne']
            rw [hmul]
            exact hω
          obtain ⟨u, _, hu⟩ := exists_derivFun_le_of_sub_le (by linarith : t < t + s) hsub
          exact ((ciInf_le (hbdd_inf ω) u).trans (stdNormalContour_le_of_le hu hxs)).trans_eq hsc_eq
      · have hmem : LiuSamplePath.linear (x / s) ∈ E := by
          change (x / s) * (t + s) - (x / s) * t ≤ x
          have : (x / s) * (t + s) - (x / s) * t = x := by
            rw [← mul_sub, add_sub_cancel_left, div_mul_cancel₀ _ hs.ne']
          linarith
        calc 2 * stdNormalUncertainDist (x / s)
              = liuPathContour (LiuSamplePath.linear (x / s)) := by
                rw [liuPathContour_linear, hsc_eq]
          _ ≤ possibilityMeasure liuPathContour E := le_possibilityMeasure_of_mem hbdd_P hmem
    have hPEc : possibilityMeasure liuPathContour Eᶜ = 1 := by
      apply le_antisymm (possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) Eᶜ)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨c, hc_pos, hc_val⟩ := exists_gt_stdNormalContour_gt 0 hε
      have hmem_c : LiuSamplePath.linear c ∈ Eᶜ := by
        change ¬ ((LiuSamplePath.linear c) (t + s) - (LiuSamplePath.linear c) t ≤ x)
        simp only [LiuSamplePath.linear_apply, not_le]
        have hcs : 0 < c * s := mul_pos hc_pos hs
        linarith [show c * (t + s) - c * t = c * s by ring]
      have hle_c : stdNormalContour c ≤ possibilityMeasure liuPathContour Eᶜ := by
        simpa only [liuPathContour_linear] using le_possibilityMeasure_of_mem hbdd_Pc hmem_c
      rw [stdNormalContour_zero] at hc_val
      linarith
    rw [credibilityMeasure_apply, necessityMeasure_apply, hPE, hPEc]
    ring
  · have hx_pos : 0 < x := not_le.mp hx
    have hxs : 0 < x / s := div_pos hx_pos hs
    have hΦ_ge : 1 / 2 ≤ stdNormalUncertainDist (x / s) := h0_eq.ge.trans (hreg.monotone hxs.le)
    have hsc_eq : stdNormalContour (x / s) = 2 * (1 - stdNormalUncertainDist (x / s)) := by
      rw [stdNormalContour_apply, min_eq_right (by linarith)]
    have hPE : possibilityMeasure liuPathContour E = 1 := by
      refine possibilityMeasure_liuPath_eq_one_of_zero_mem ?_
      change LiuSamplePath.linear 0 (t + s) - LiuSamplePath.linear 0 t ≤ x
      simp only [LiuSamplePath.linear_apply, zero_mul, sub_zero]
      exact hx_pos.le
    have hPEc :
        possibilityMeasure liuPathContour Eᶜ = 2 * (1 - stdNormalUncertainDist (x / s)) := by
      apply le_antisymm
      · rcases Eᶜ.eq_empty_or_nonempty with hEmp | hneEc
        · rw [hEmp, possibilityMeasure_empty]
          exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hreg.mem_Icc _).2)
        · rw [possibilityMeasure_apply]; refine csSup_le (hneEc.image _) ?_
          rintro _ ⟨ω, hω, rfl⟩
          have hsub : (x / s) * ((t + s) - t) < ω (t + s) - ω t := by
            have : (x / s) * ((t + s) - t) = x := by
              rw [add_sub_cancel_left, div_mul_cancel₀ _ hs.ne']
            exact this.symm ▸ (not_le.mp hω)
          obtain ⟨u, _, hu⟩ := exists_gt_derivFun_of_lt_sub (by linarith : t < t + s) hsub
          exact ((ciInf_le (hbdd_inf ω) u).trans (stdNormalContour_le_of_ge hu.le hxs.le)).trans_eq
            hsc_eq
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨c, hc_gt, hc_val⟩ := exists_gt_stdNormalContour_gt (x / s) hε
        have hmem_c : LiuSamplePath.linear c ∈ Eᶜ := by
          change ¬ ((LiuSamplePath.linear c) (t + s) - (LiuSamplePath.linear c) t ≤ x)
          simp only [LiuSamplePath.linear_apply, not_le]
          have hlt : x < c * s := by
            have := mul_lt_mul_of_pos_right hc_gt hs
            rwa [div_mul_cancel₀ _ hs.ne'] at this
          linarith [show c * (t + s) - c * t = c * s by ring]
        have hle_c : stdNormalContour c ≤ possibilityMeasure liuPathContour Eᶜ := by
          simpa only [liuPathContour_linear] using le_possibilityMeasure_of_mem hbdd_Pc hmem_c
        linarith
    rw [credibilityMeasure_apply, necessityMeasure_apply, hPE, hPEc]
    ring

private lemma possibilityMeasure_iUnion_fin {Θ : Type*} {π : Θ → ℝ}
    (hπ : ∀ θ, π θ ∈ Icc (0 : ℝ) 1) :
    ∀ {k : ℕ} (A : Fin (k + 1) → Set Θ),
      possibilityMeasure π (⋃ j, A j) = ⨆ j, possibilityMeasure π (A j)
  | 0, A => by
    have hu : (⋃ j : Fin 1, A j) = A 0 := by ext θ; simp
    rw [hu]
    apply le_antisymm
    · exact le_ciSup (Finite.bddAbove_range (fun j : Fin 1 ↦ possibilityMeasure π (A j))) 0
    · exact ciSup_le fun j ↦ by rw [Fin.eq_zero j]
  | k + 1, A => by
    have hunion : (⋃ j : Fin (k + 2), A j) =
        (⋃ j : Fin (k + 1), A j.castSucc) ∪ A (Fin.last _) := by
      ext θ
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨j, hj⟩
        refine Fin.lastCases ?_ (fun j' hj' ↦ Or.inl ⟨j', hj'⟩) j hj
        exact Or.inr
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last _, h⟩
    rw [hunion, possibilityMeasure_union hπ, possibilityMeasure_iUnion_fin hπ]
    apply le_antisymm
    · refine max_le (ciSup_le fun j ↦ le_ciSup (Finite.bddAbove_range (fun i ↦
        possibilityMeasure π (A i))) j.castSucc)
        (le_ciSup (Finite.bddAbove_range (fun i ↦ possibilityMeasure π (A i))) (Fin.last _))
    · refine ciSup_le fun j ↦ ?_
      refine Fin.lastCases (le_max_right _ _) (fun j' ↦ ?_) j
      exact (le_ciSup (Finite.bddAbove_range (fun i : Fin (k + 1) ↦
        possibilityMeasure π (A i.castSucc))) j').trans (le_max_left _ _)

private lemma possibilityMeasure_liuPath_increments {k : ℕ} {t : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (B : Fin (k + 1) → Set ℝ) :
    possibilityMeasure liuPathContour
        {ω : LiuSamplePath | ∀ j : Fin (k + 1), ω (t j.succ) - ω (t j.castSucc) ∈ B j} =
      ⨅ j : Fin (k + 1),
        possibilityMeasure liuPathContour
          {ω : LiuSamplePath | ω (t j.succ) - ω (t j.castSucc) ∈ B j} := by
  let E : Fin (k + 1) → Set LiuSamplePath := fun j ↦
    {ω : LiuSamplePath | ω (t j.succ) - ω (t j.castSucc) ∈ B j}
  have hinter :
      {ω : LiuSamplePath | ∀ j : Fin (k + 1), ω (t j.succ) - ω (t j.castSucc) ∈ B j} =
        ⋂ j, E j := by
    ext ω; simp [E]
  rw [hinter]
  apply le_antisymm
  · refine le_ciInf fun j ↦ possibilityMeasure_mono liuPathContour_mem_Icc (iInter_subset E j)
  · refine le_of_forall_lt fun r hr ↦ ?_
    by_cases hr0 : r < 0
    · exact hr0.trans_le
        (possibilityMeasure_nonneg (fun ω ↦ (liuPathContour_mem_Icc ω).1) (⋂ j, E j))
    have hr_nonneg : 0 ≤ r := not_lt.mp hr0
    have hmem_ex : ∀ j : Fin (k + 1), ∃ ω ∈ E j, r < liuPathContour ω := fun j ↦
      (lt_possibilityMeasure_iff liuPathContour_mem_Icc hr_nonneg).mp
        (lt_of_lt_of_le hr (ciInf_le (Finite.bddBelow_range _) j))
    choose ω_j hω_mem hω_val using hmem_ex
    let I : Fin (k + 1) → Set ℝ := fun j ↦ Ioc (t j.castSucc) (t j.succ)
    let g : ℝ → ℝ := fun s ↦ ∑ j : Fin (k + 1), (I j).indicator (ω_j j).derivFun s
    have hI_disj : ∀ j₁ j₂ : Fin (k + 1), j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      intro s hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : j₁.succ ≤ j₂.castSucc := hlt
        have htle : t j₁.succ ≤ t j₂.castSucc := ht.monotone hle
        linarith [hs₁.2, hs₂.1]
      · have hle : j₂.succ ≤ j₁.castSucc := hlt
        have htle : t j₂.succ ≤ t j₁.castSucc := ht.monotone hle
        linarith [hs₁.1, hs₂.2]
    have hg_meas : Measurable g := Finset.measurable_sum _ fun j _ ↦
      (ω_j j).measurable_derivFun.indicator measurableSet_Ioc
    have hg_bdd : ∃ K : ℝ≥0, ∀ s, ‖g s‖ ≤ K := by
      choose K hK using fun j ↦ (ω_j j).bounded_deriv
      refine ⟨Finset.univ.sup K, fun s ↦ ?_⟩
      by_cases hex : ∃ j₀ : Fin (k + 1), s ∈ I j₀
      · obtain ⟨j₀, hj₀⟩ := hex
        have hsum : g s = (ω_j j₀).derivFun s := by
          simp only [g]
          rw [Finset.sum_eq_single j₀]
          · exact indicator_of_mem hj₀ _
          · intro j _ hne
            have hnot : s ∉ I j := Set.disjoint_left.mp (hI_disj j₀ j hne.symm) hj₀
            exact indicator_of_notMem hnot _
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        rw [hsum]
        exact (hK j₀ s).trans (by exact_mod_cast Finset.le_sup (Finset.mem_univ j₀))
      · push Not at hex
        have hsum : g s = 0 := Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hex j) _
        rw [hsum, norm_zero]
        exact NNReal.coe_nonneg _
    let ω := LiuSamplePath.ofDeriv g hg_meas hg_bdd
    have hω_in : ω ∈ ⋂ j, E j := by
      rw [mem_iInter]
      intro j₀
      have hlt : t j₀.castSucc < t j₀.succ := ht Fin.castSucc_lt_succ
      have heq_sub : ω (t j₀.succ) - ω (t j₀.castSucc) =
          (ω_j j₀) (t j₀.succ) - (ω_j j₀) (t j₀.castSucc) := by
        rw [ω.sub_eq_integral, (ω_j j₀).sub_eq_integral,
          intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [ω, LiuSamplePath.ofDeriv_derivFun, g]
        rw [Finset.sum_eq_single j₀]
        · exact indicator_of_mem hs _
        · intro j _ hne
          have hnot : s ∉ I j := Set.disjoint_left.mp (hI_disj j₀ j hne.symm) hs
          exact indicator_of_notMem hnot _
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      change ω (t j₀.succ) - ω (t j₀.castSucc) ∈ B j₀
      rw [heq_sub]
      exact hω_mem j₀
    have hlt_contour : r < liuPathContour ω := by
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ liuPathContour (ω_j j)
      have hm_le : m ≤ liuPathContour ω := by
        rw [liuPathContour_apply]
        refine le_ciInf fun s ↦ ?_
        simp only [ω, LiuSamplePath.ofDeriv_derivFun]
        by_cases hex : ∃ j₀ : Fin (k + 1), s ∈ I j₀
        · obtain ⟨j₀, hj₀⟩ := hex
          have hsum : g s = (ω_j j₀).derivFun s := by
            simp only [g]
            rw [Finset.sum_eq_single j₀]
            · exact indicator_of_mem hj₀ _
            · intro j _ hne
              have hnot : s ∉ I j := Set.disjoint_left.mp (hI_disj j₀ j hne.symm) hj₀
              exact indicator_of_notMem hnot _
            · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
          rw [hsum]
          have hbdd_j₀ : BddBelow (range fun u : ℝ ↦ stdNormalContour ((ω_j j₀).derivFun u)) :=
            ⟨0, by rintro _ ⟨u, rfl⟩; exact (stdNormalContour_mem_Icc _).1⟩
          exact (Finset.inf'_le (fun j ↦ liuPathContour (ω_j j)) (Finset.mem_univ j₀)).trans
            ((liuPathContour_apply (ω_j j₀)).symm ▸ ciInf_le hbdd_j₀ s)
        · push Not at hex
          have hsum : g s = 0 := Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hex j) _
          rw [hsum, stdNormalContour_zero]
          exact (Finset.inf'_le (fun j ↦ liuPathContour (ω_j j)) (Finset.mem_univ 0)).trans
            (liuPathContour_mem_Icc (ω_j 0)).2
      have hr_lt_m : r < m :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hω_val j
      exact hr_lt_m.trans_le hm_le
    exact hlt_contour.trans_le (le_possibilityMeasure_of_mem
      (bddAbove_image_of_le_one (fun ω₀ ↦ (liuPathContour_mem_Icc ω₀).2) _) hω_in)

/-- The identity process `(t, ω) ↦ ω t` on `LiuSamplePath` is a `LiuProcess` under
`credibilityMeasure liuPathContour`. -/
theorem isLiuProcess_credibilityMeasure_liuPathContour :
    IsLiuProcess (credibilityMeasure liuPathContour) (fun t (ω : LiuSamplePath) ↦ ω t) := by
  refine ⟨fun t ↦ (measurable_pi_apply t).comp (measurable_iff_comap_le.mpr le_rfl),
    fun ω ↦ ω.map_zero, fun ω ↦ ω.lipschitzWith,
    fun t s hs ↦ uncertainDist_liuPathContour_sub t hs, ?_⟩
  intro k t ht B _
  let E : Fin (k + 1) → Set LiuSamplePath := fun j ↦
    {ω : LiuSamplePath | ω (t j.succ) - ω (t j.castSucc) ∈ B j}
  have hset :
      {ω : LiuSamplePath | ∀ j : Fin (k + 1), ω (t j.succ) - ω (t j.castSucc) ∈ B j} =
        ⋂ j, E j := by
    ext ω; simp [E]
  change credibilityMeasure liuPathContour
      {ω : LiuSamplePath | ∀ j : Fin (k + 1), ω (t j.succ) - ω (t j.castSucc) ∈ B j} =
    ⨅ j : Fin (k + 1), credibilityMeasure liuPathContour (E j)
  rw [hset]
  have hP : possibilityMeasure liuPathContour (⋂ j, E j) =
      ⨅ j, possibilityMeasure liuPathContour (E j) := by
    rw [← hset]
    exact possibilityMeasure_liuPath_increments ht B
  have hN : necessityMeasure liuPathContour (⋂ j, E j) =
      ⨅ j, necessityMeasure liuPathContour (E j) := by
    rw [necessityMeasure_apply, compl_iInter,
      possibilityMeasure_iUnion_fin liuPathContour_mem_Icc]
    apply le_antisymm
    · refine le_ciInf fun j ↦ ?_
      rw [necessityMeasure_apply]
      exact sub_le_sub_left (le_ciSup (Finite.bddAbove_range _) j) 1
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      refine ciSup_le fun j ↦ ?_
      have hle : ⨅ i, necessityMeasure liuPathContour (E i) ≤
          necessityMeasure liuPathContour (E j) := ciInf_le (Finite.bddBelow_range _) j
      rw [necessityMeasure_apply] at hle
      linarith
  have hcompl : ∀ {A : Set LiuSamplePath},
      possibilityMeasure liuPathContour A < 1 → necessityMeasure liuPathContour A = 0 := by
    intro A hlt
    have hnorm : possibilityMeasure liuPathContour Aᶜ = 1 := by
      apply le_antisymm (possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) Aᶜ)
      by_contra hltc
      have h1 : possibilityMeasure liuPathContour Aᶜ < 1 := not_le.mp hltc
      have h_univ : possibilityMeasure liuPathContour (A ∪ Aᶜ) < 1 := by
        rw [possibilityMeasure_union liuPathContour_mem_Icc]
        exact max_lt hlt h1
      rw [union_compl_self, possibilityMeasure_univ, sSup_range_liuPathContour_eq_one] at h_univ
      exact lt_irrefl 1 h_univ
    rw [necessityMeasure_apply, hnorm, sub_self]
  by_cases hAll : ∀ j, possibilityMeasure liuPathContour (E j) = 1
  · have hP1 : possibilityMeasure liuPathContour (⋂ j, E j) = 1 := by
      rw [hP]
      apply le_antisymm
      · exact (ciInf_le (Finite.bddBelow_range _) (0 : Fin (k + 1))).trans_eq (hAll 0)
      · exact le_ciInf fun j ↦ (hAll j).ge
    set c_inf := ⨅ j : Fin (k + 1), credibilityMeasure liuPathContour (E j)
    set n_inf := ⨅ j : Fin (k + 1), necessityMeasure liuPathContour (E j)
    rw [credibilityMeasure_apply, hP1, hN]
    change (1 + n_inf) / 2 = c_inf
    apply le_antisymm
    · refine le_ciInf fun j ↦ ?_
      rw [credibilityMeasure_apply, hAll j]
      have hle : 1 + n_inf ≤ 1 + necessityMeasure liuPathContour (E j) :=
        add_le_add_right (ciInf_le (Finite.bddBelow_range _) j) 1
      exact div_le_div_of_nonneg_right hle (by norm_num)
    · have hle_j : ∀ j, 2 * c_inf - 1 ≤ necessityMeasure liuPathContour (E j) := fun j ↦ by
        have hj : c_inf ≤ credibilityMeasure liuPathContour (E j) :=
          ciInf_le (Finite.bddBelow_range _) j
        have hcred : credibilityMeasure liuPathContour (E j) =
            (1 + necessityMeasure liuPathContour (E j)) / 2 := by
          rw [credibilityMeasure_apply, hAll j]
        linarith
      have hinf : 2 * c_inf - 1 ≤ n_inf := le_ciInf hle_j
      linarith
  · push Not at hAll
    obtain ⟨j₀, hj₀⟩ := hAll
    have hj₀_lt : possibilityMeasure liuPathContour (E j₀) < 1 :=
      lt_of_le_of_ne (possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) _) hj₀
    have hN_zero : ∀ j, necessityMeasure liuPathContour (E j) = 0 →
        ⨅ i, necessityMeasure liuPathContour (E i) = 0 := by
      intro j hj
      apply le_antisymm
      · exact (ciInf_le (Finite.bddBelow_range _) j).trans_eq hj
      · exact le_ciInf fun i ↦ necessityMeasure_nonneg (fun ω ↦ (liuPathContour_mem_Icc ω).2) _
    have hNi : (⨅ j, necessityMeasure liuPathContour (E j)) = 0 :=
      hN_zero j₀ (hcompl hj₀_lt)
    rw [credibilityMeasure_apply, hN, hNi, add_zero, hP]
    apply le_antisymm
    · refine le_ciInf fun j ↦ ?_
      rw [credibilityMeasure_apply]
      have hleP : ⨅ i, possibilityMeasure liuPathContour (E i) ≤
          possibilityMeasure liuPathContour (E j) := ciInf_le (Finite.bddBelow_range _) j
      have hnonnegN : 0 ≤ necessityMeasure liuPathContour (E j) :=
        necessityMeasure_nonneg (fun ω ↦ (liuPathContour_mem_Icc ω).2) _
      linarith
    · set c_inf := ⨅ i : Fin (k + 1), credibilityMeasure liuPathContour (E i)
      have hle_j : ∀ j, 2 * c_inf ≤ possibilityMeasure liuPathContour (E j) := by
        intro j
        by_cases hj1 : possibilityMeasure liuPathContour (E j) = 1
        · have hj₀_le : c_inf ≤ credibilityMeasure liuPathContour (E j₀) :=
            ciInf_le (Finite.bddBelow_range _) j₀
          have hj₀_cred : credibilityMeasure liuPathContour (E j₀) =
              possibilityMeasure liuPathContour (E j₀) / 2 := by
            rw [credibilityMeasure_apply, hcompl hj₀_lt, add_zero]
          have hj₀_le1 : possibilityMeasure liuPathContour (E j₀) ≤ 1 :=
            possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) _
          linarith
        · have hj_lt : possibilityMeasure liuPathContour (E j) < 1 :=
            lt_of_le_of_ne (possibilityMeasure_le_one (fun ω ↦ (liuPathContour_mem_Icc ω).2) _) hj1
          have hj_le : c_inf ≤ credibilityMeasure liuPathContour (E j) :=
            ciInf_le (Finite.bddBelow_range _) j
          rw [credibilityMeasure_apply, hcompl hj_lt, add_zero] at hj_le
          linarith
      have hinf : 2 * c_inf ≤ ⨅ j, possibilityMeasure liuPathContour (E j) := le_ciInf hle_j
      linarith

private lemma credibilityMeasure_liuMulti_coord {ι : Type*} [Nonempty ι] (i : ι)
    (E₀ : Set LiuSamplePath) :
    credibilityMeasure (liuMultiContour (ι := ι)) {ω : ι → LiuSamplePath | ω i ∈ E₀} =
      credibilityMeasure liuPathContour E₀ := by
  classical
  have hpi : {ω : ι → LiuSamplePath | ω i ∈ E₀} =
      Set.univ.pi (Function.update (fun _ ↦ Set.univ) i E₀) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hi j
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simp [hj]
    · intro h
      simpa using h i
  rw [hpi, liuMultiContour_def,
    credibilityMeasure_iPi (fun _ ↦ liuPathContour_mem_Icc)
      (fun _ ↦ sSup_range_liuPathContour_eq_one)]
  have hbdd : BddBelow (range fun j : ι ↦
      credibilityMeasure liuPathContour (Function.update (fun _ ↦ Set.univ) i E₀ j)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact credibilityMeasure_nonneg liuPathContour_mem_Icc _⟩
  apply le_antisymm
  · exact (ciInf_le hbdd i).trans_eq (by simp)
  · refine le_ciInf fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj, credibilityMeasure_univ sSup_range_liuPathContour_eq_one]
      exact credibilityMeasure_le_one liuPathContour_mem_Icc E₀

/-- Each coordinate process `canonicalMultiLiuProcess i` is a `LiuProcess` under
`credibilityMeasure liuMultiContour`. -/
theorem isLiuProcess_canonicalMultiLiuProcess {ι : Type*} [Nonempty ι] (i : ι) :
    IsLiuProcess (credibilityMeasure (liuMultiContour (ι := ι)))
      (canonicalMultiLiuProcess i) := by
  have h1d := isLiuProcess_credibilityMeasure_liuPathContour
  refine ⟨fun t ↦ ?_, fun ω ↦ (ω i).map_zero, fun ω ↦ (ω i).lipschitzWith,
    fun t s hs ↦ ?_, fun k t ht B hB ↦ ?_⟩
  · have hcoord : Measurable (fun ω : ι → LiuSamplePath ↦ ω i) := measurable_pi_apply i
    exact (h1d.1 t).comp hcoord
  · ext x
    rw [uncertainDist_apply]
    have hmem :
        {ω : ι → LiuSamplePath | canonicalMultiLiuProcess i (t + s) ω -
          canonicalMultiLiuProcess i t ω ≤ x} =
          {ω : ι → LiuSamplePath | ω i ∈ {ω₀ : LiuSamplePath | ω₀ (t + s) - ω₀ t ≤ x}} := rfl
    rw [hmem, credibilityMeasure_liuMulti_coord]
    have hstat := congrFun (h1d.2.2.2.1 t s hs) x
    simpa [uncertainDist_apply] using hstat
  · have hmem :
        {ω : ι → LiuSamplePath | ∀ j : Fin (k + 1),
          canonicalMultiLiuProcess i (t j.succ) ω -
            canonicalMultiLiuProcess i (t j.castSucc) ω ∈ B j} =
          {ω : ι → LiuSamplePath | ω i ∈
            {ω₀ : LiuSamplePath | ∀ j : Fin (k + 1),
              ω₀ (t j.succ) - ω₀ (t j.castSucc) ∈ B j}} := rfl
    have hmem_j : ∀ j : Fin (k + 1),
        {ω : ι → LiuSamplePath |
          canonicalMultiLiuProcess i (t j.succ) ω -
            canonicalMultiLiuProcess i (t j.castSucc) ω ∈ B j} =
          {ω : ι → LiuSamplePath | ω i ∈
            {ω₀ : LiuSamplePath | ω₀ (t j.succ) - ω₀ (t j.castSucc) ∈ B j}} := fun _ ↦ rfl
    rw [hmem, credibilityMeasure_liuMulti_coord, h1d.2.2.2.2 k t ht B hB]
    refine iInf_congr fun j ↦ ?_
    rw [hmem_j j, credibilityMeasure_liuMulti_coord]

/-- The canonical coordinate family `canonicalMultiLiuProcess` on `ι → LiuSamplePath` is an
`IsIndepLiuFamily` under `credibilityMeasure liuMultiContour`. -/
theorem isIndepLiuFamily_canonicalMultiLiuProcess {ι : Type*} [Nonempty ι] :
    IsIndepLiuFamily (credibilityMeasure (liuMultiContour (ι := ι)))
      canonicalMultiLiuProcess := by
  classical
  refine ⟨fun i ↦ isLiuProcess_canonicalMultiLiuProcess i, ?_⟩
  intro S hS k t B _
  let A : ι → Set LiuSamplePath := fun i ↦
    if i ∈ S then {ω₀ : LiuSamplePath | ∀ j : Fin k, ω₀ (t i j) ∈ B i j} else Set.univ
  have hrect :
      {ω : ι → LiuSamplePath | ∀ i ∈ S, ∀ j : Fin k, canonicalMultiLiuProcess i (t i j) ω ∈ B i j} =
        Set.univ.pi A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      canonicalMultiLiuProcess_apply, A]
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · exact Set.mem_univ _
    · intro h i hi j
      have := h i
      simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at this
      exact this j
  conv_lhs =>
    rw [hrect, liuMultiContour_def,
      credibilityMeasure_iPi (fun _ ↦ liuPathContour_mem_Icc)
        (fun _ ↦ sSup_range_liuPathContour_eq_one)]
  have hcoord : ∀ i ∈ S,
      credibilityMeasure liuPathContour (A i) =
        credibilityMeasure (liuMultiContour (ι := ι))
          {ω : ι → LiuSamplePath | ∀ j : Fin k, canonicalMultiLiuProcess i (t i j) ω ∈ B i j} := by
    intro i hi
    have hset :
        {ω : ι → LiuSamplePath | ∀ j : Fin k, canonicalMultiLiuProcess i (t i j) ω ∈ B i j} =
          {ω : ι → LiuSamplePath | ω i ∈ A i} := by
      ext ω; simp [A, hi]
    rw [hset, credibilityMeasure_liuMulti_coord]
  have hneS : Nonempty S := hS.to_subtype
  have hbdd_i : BddBelow (range fun i : ι ↦ credibilityMeasure liuPathContour (A i)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact credibilityMeasure_nonneg liuPathContour_mem_Icc _⟩
  have hbdd_S : BddBelow (range fun i : S ↦
      credibilityMeasure (liuMultiContour (ι := ι))
        {ω : ι → LiuSamplePath |
          ∀ j : Fin k, canonicalMultiLiuProcess i.1 (t i.1 j) ω ∈ B i.1 j}) :=
    ⟨0, by
      rintro _ ⟨i, rfl⟩
      exact credibilityMeasure_nonneg
        (fun ω ↦ prodContour_mem_Icc (fun _ ↦ liuPathContour_mem_Icc) ω) _⟩
  apply le_antisymm
  · refine le_ciInf fun i ↦ ?_
    rw [← hcoord i.1 i.2]
    exact ciInf_le hbdd_i i.1
  · refine le_ciInf fun i ↦ ?_
    by_cases hi : i ∈ S
    · rw [hcoord i hi]
      exact ciInf_le hbdd_S ⟨i, hi⟩
    · simp only [A, hi, ↓reduceIte, credibilityMeasure_univ sSup_range_liuPathContour_eq_one]
      obtain ⟨i₀, hi₀⟩ := hS
      exact (ciInf_le hbdd_S ⟨i₀, hi₀⟩).trans
        (credibilityMeasure_le_one
          (fun ω ↦ prodContour_mem_Icc (fun _ ↦ liuPathContour_mem_Icc) ω) _)

end CanonicalRealization

end PaperLib.ProbabilityTheory

end
