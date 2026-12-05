module

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Defs

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac

/-!
# Normalized Block Maxima, Partial Limit Laws, and Stochastic Compactness

Normalized block-maximum distributions `normalizedBlockMaxMeasure` and
`normalizedBlockMaxProbMeasure`, partial limit distributions `IsPartialLimitDistAlong` and
`IsPartialLimitDist`, and stochastic compactness `IsStochasticallyCompactAlong` and
`IsStochasticallyCompact`, together with Helly–Bray weak-convergence equivalences in
`ProbabilityMeasure ℝ`, maximum-domain-of-attraction inclusions, and Dirac non-compactness.

## Main declarations

* `ProbabilityTheory.normalizedBlockMaxMeasure`,
  `ProbabilityTheory.normalizedBlockMaxProbMeasure`,
  `ProbabilityTheory.cdf_normalizedBlockMaxMeasure`: canonical normalized `k`-fold sample-maximum
  law on `ℝ` and its cumulative distribution formula.
* `ProbabilityTheory.IsPartialLimitDistAlong`, `ProbabilityTheory.IsPartialLimitDist`,
  `ProbabilityTheory.IsStochasticallyCompactAlong`, `ProbabilityTheory.IsStochasticallyCompact`:
  partial limit distributions and stochastic compactness along subsequences and normalization pairs.
* `ProbabilityTheory.isPartialLimitDistAlong_iff_tendsto_probMeasure`,
  `ProbabilityTheory.isPartialLimitDist_iff_exists_tendsto_probMeasure`,
  `ProbabilityTheory.isStochasticallyCompactAlong_iff_probMeasure`:
  weak-convergence equivalences in `ProbabilityMeasure ℝ`.
* `ProbabilityTheory.InMaxDomainOfAttractionAlong.isStochasticallyCompactAlong`,
  `ProbabilityTheory.InMaxDomainOfAttraction.isStochasticallyCompact`,
  `ProbabilityTheory.not_isStochasticallyCompact_dirac`:
  maximum-domain-of-attraction inclusions and Dirac obstruction.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Normalized Block-Maximum Laws and Stochastic Compactness -/

section BlockMaxDefs

/-- Normalized `k`-fold block-maximum measure of `μ` with scale `a` and shift `b`: for `0 < k`,
the pushforward of `Measure.pi (fun _ : Fin k ↦ μ)` under
`y ↦ (Finset.univ.sup' Finset.univ_nonempty y - b) / a`, and `0` when `k = 0`. -/
noncomputable def normalizedBlockMaxMeasure (μ : Measure ℝ) (k : ℕ) (a b : ℝ) : Measure ℝ :=
  if hk : 0 < k then let _ : NeZero k := ⟨hk.ne'⟩; (Measure.pi fun _ : Fin k ↦ μ).map
    (fun y ↦ (Finset.univ.sup' Finset.univ_nonempty y - b) / a) else 0

/-- Definitional unfolding of `normalizedBlockMaxMeasure`. -/
@[grind =] theorem normalizedBlockMaxMeasure_def (μ : Measure ℝ) (k : ℕ) (a b : ℝ) :
    normalizedBlockMaxMeasure μ k a b = if hk : 0 < k then let _ : NeZero k := ⟨hk.ne'⟩
      (Measure.pi fun _ : Fin k ↦ μ).map
        (fun y ↦ (Finset.univ.sup' Finset.univ_nonempty y - b) / a) else 0 := (rfl)

@[simp, grind =] theorem normalizedBlockMaxMeasure_zero_right (μ : Measure ℝ) (a b : ℝ) :
    normalizedBlockMaxMeasure μ 0 a b = 0 := by simp [normalizedBlockMaxMeasure_def]

@[simp] theorem normalizedBlockMaxMeasure_zero_left (k : ℕ) (a b : ℝ) :
    normalizedBlockMaxMeasure 0 k a b = 0 := by
  rw [normalizedBlockMaxMeasure_def]; split_ifs with hk
  · let _ : NeZero k := ⟨hk.ne'⟩
    have hpi : (Measure.pi fun _ : Fin k ↦ (0 : Measure ℝ)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.pi_univ Set.univ,
        Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simp)]
    rw [hpi, Measure.map_zero]
  · rfl

/-- Evaluation of `normalizedBlockMaxMeasure` for positive block size `[NeZero k]`. -/
theorem normalizedBlockMaxMeasure_eq_map (μ : Measure ℝ) (k : ℕ) [NeZero k] (a b : ℝ) :
    normalizedBlockMaxMeasure μ k a b = (Measure.pi fun _ : Fin k ↦ μ).map
      (fun y ↦ (Finset.univ.sup' Finset.univ_nonempty y - b) / a) := dite_eq_left (NeZero.pos k)

private lemma measurable_finset_sup_pi (k : ℕ) [NeZero k] :
    Measurable (fun y : Fin k → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty y) := by
  simp_rw [Finset.sup'_univ_eq_ciSup]; exact Measurable.iSup fun i ↦ measurable_pi_apply i

/-- Location-scale pushforward factorization of `normalizedBlockMaxMeasure` through the
unnormalized `k`-fold sample maximum `normalizedBlockMaxMeasure μ k 1 0`. -/
theorem normalizedBlockMaxMeasure_eq_map_sub_div (μ : Measure ℝ) {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    normalizedBlockMaxMeasure μ k a b =
      (normalizedBlockMaxMeasure μ k 1 0).map (fun z ↦ (z - b) / a) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  rw [normalizedBlockMaxMeasure_eq_map, normalizedBlockMaxMeasure_eq_map,
    Measure.map_map (by fun_prop) (measurable_finset_sup_pi k |>.sub_const 0 |>.div_const 1)]
  congr 1; ext y; simp

/-- For `[IsProbabilityMeasure μ]` and `0 < k`, `normalizedBlockMaxMeasure μ k a b` is a Borel
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_normalizedBlockMaxMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (a b : ℝ) : IsProbabilityMeasure (normalizedBlockMaxMeasure μ k a b) := by
  let _ : NeZero k := ⟨hk.ne'⟩; rw [normalizedBlockMaxMeasure_eq_map]; infer_instance

/-- Typeclass instance for `normalizedBlockMaxMeasure` when `[IsProbabilityMeasure μ]` and
`[NeZero k]`. -/
instance instIsProbabilityMeasureNormalizedBlockMaxMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) [NeZero k] (a b : ℝ) : IsProbabilityMeasure (normalizedBlockMaxMeasure μ k a b) :=
  isProbabilityMeasure_normalizedBlockMaxMeasure (NeZero.pos k) a b

/-- Bundled `ProbabilityMeasure ℝ` corresponding to `normalizedBlockMaxMeasure μ k a b` when
`[IsProbabilityMeasure μ]` and `0 < k`. -/
noncomputable def normalizedBlockMaxProbMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 0 < k) (a b : ℝ) : ProbabilityMeasure ℝ :=
  ⟨normalizedBlockMaxMeasure μ k a b, isProbabilityMeasure_normalizedBlockMaxMeasure hk a b⟩

/-- Definitional unfolding of `normalizedBlockMaxProbMeasure`. -/
theorem normalizedBlockMaxProbMeasure_def (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 0 < k) (a b : ℝ) : normalizedBlockMaxProbMeasure μ k hk a b =
      ⟨normalizedBlockMaxMeasure μ k a b, isProbabilityMeasure_normalizedBlockMaxMeasure hk a b⟩ :=
  (rfl)

@[simp, grind =] theorem coe_normalizedBlockMaxProbMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 0 < k) (a b : ℝ) :
    ((normalizedBlockMaxProbMeasure μ k hk a b : ProbabilityMeasure ℝ) : Measure ℝ) =
      normalizedBlockMaxMeasure μ k a b := (rfl)

/-- Cumulative distribution function of `normalizedBlockMaxMeasure μ k a b` for `0 < k` and
`0 < a`: equals `cdf μ (b + a * x) ^ k`. -/
theorem cdf_normalizedBlockMaxMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    cdf (normalizedBlockMaxMeasure μ k a b) x = cdf μ (b + a * x) ^ k := by
  let _ : NeZero k := ⟨hk.ne'⟩
  rw [normalizedBlockMaxMeasure_eq_map_sub_div μ hk a b, cdf_map_sub_div_of_pos _ ha b x,
    normalizedBlockMaxMeasure_eq_map]
  have hmap_id : (Measure.pi fun _ : Fin k ↦ μ).map
      (fun y ↦ (Finset.univ.sup' Finset.univ_nonempty y - 0) / 1) =
      (Measure.pi fun _ : Fin k ↦ μ).map (fun y ↦ Finset.univ.sup' Finset.univ_nonempty y) := by
    congr 1; ext y; ring
  rw [hmap_id]
  have hi : iIndepFun (fun i (y : Fin k → ℝ) ↦ y i) (Measure.pi fun _ : Fin k ↦ μ) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  simpa using cdf_max_iid hi (fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ μ) i).hasLaw)
    (b + a * x)

/-- Survival function of `normalizedBlockMaxMeasure μ k a b` for `0 < k` and `0 < a`. -/
theorem survivalFun_normalizedBlockMaxMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 0 < k) {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    survivalFun (normalizedBlockMaxMeasure μ k a b) x = 1 - cdf μ (b + a * x) ^ k := by
  rw [survivalFun_def, cdf_normalizedBlockMaxMeasure μ hk ha b x]

/-- `ν` is the partial limit distribution of normalized sample maxima of `μ` under `(a, b)` along a
strictly increasing block-size subsequence `ns : ℕ → ℕ`. -/
def IsPartialLimitDistAlong (μ : Measure ℝ) (a b : ℕ → ℝ) (ns : ℕ → ℕ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsNonDegenerateLaw ν ∧ (∀ k ≥ 1, 0 < a k) ∧ StrictMono ns ∧
    ∀ x : ℝ, ContinuousAt (cdf ν) x →
      Tendsto (fun j : ℕ ↦ cdf μ (b (ns j) + a (ns j) * x) ^ ns j) atTop (𝓝 (cdf ν x))

/-- Definitional unfolding of `IsPartialLimitDistAlong`. -/
theorem isPartialLimitDistAlong_def (μ : Measure ℝ) (a b : ℕ → ℝ) (ns : ℕ → ℕ) (ν : Measure ℝ) :
    IsPartialLimitDistAlong μ a b ns ν = (IsProbabilityMeasure μ ∧ IsNonDegenerateLaw ν ∧
      (∀ k ≥ 1, 0 < a k) ∧ StrictMono ns ∧ ∀ x : ℝ, ContinuousAt (cdf ν) x →
        Tendsto (fun j : ℕ ↦ cdf μ (b (ns j) + a (ns j) * x) ^ ns j) atTop (𝓝 (cdf ν x))) := (rfl)

@[simp, grind =] theorem isPartialLimitDistAlong_iff {μ : Measure ℝ} {a b : ℕ → ℝ} {ns : ℕ → ℕ}
    {ν : Measure ℝ} : IsPartialLimitDistAlong μ a b ns ν ↔
      IsProbabilityMeasure μ ∧ IsNonDegenerateLaw ν ∧ (∀ k ≥ 1, 0 < a k) ∧ StrictMono ns ∧
        ∀ x : ℝ, ContinuousAt (cdf ν) x →
          Tendsto (fun j : ℕ ↦ cdf μ (b (ns j) + a (ns j) * x) ^ ns j) atTop (𝓝 (cdf ν x)) :=
  Iff.rfl

/-- `IsPartialLimitDistAlong` is preserved upon passing to a further strictly increasing
subsequence `ns ∘ φ`. -/
theorem IsPartialLimitDistAlong.comp_strictMono {μ : Measure ℝ} {a b : ℕ → ℝ} {ns φ : ℕ → ℕ}
    {ν : Measure ℝ} (h : IsPartialLimitDistAlong μ a b ns ν) (hφ : StrictMono φ) :
    IsPartialLimitDistAlong μ a b (ns ∘ φ) ν :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.comp hφ, fun x hx ↦ (h.2.2.2.2 x hx).comp hφ.tendsto_atTop⟩

/-- Equivalence between `IsPartialLimitDistAlong` and weak convergence of
`normalizedBlockMaxProbMeasure` in `ProbabilityMeasure ℝ` along `ns` (when `0 < ns j`). -/
theorem isPartialLimitDistAlong_iff_tendsto_probMeasure {μ : Measure ℝ}
    [hμ : IsProbabilityMeasure μ] {a b : ℕ → ℝ} (ha : ∀ k ≥ 1, 0 < a k) {ns : ℕ → ℕ}
    (hns : StrictMono ns) (hpos : ∀ j, 0 < ns j) {ν : Measure ℝ} [hν : IsProbabilityMeasure ν] :
    IsPartialLimitDistAlong μ a b ns ν ↔ IsNonDegenerateLaw ν ∧
      Tendsto (fun j ↦ normalizedBlockMaxProbMeasure μ (ns j) (hpos j) (a (ns j)) (b (ns j)))
        atTop (𝓝 (⟨ν, hν⟩ : ProbabilityMeasure ℝ)) := by
  let νP : ProbabilityMeasure ℝ := ⟨ν, hν⟩; change _ ↔ _ ∧ Tendsto _ atTop (𝓝 νP)
  rw [isPartialLimitDistAlong_iff, ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  have hcdf_eq (j : ℕ) (x : ℝ) :
      cdf (normalizedBlockMaxProbMeasure μ (ns j) (hpos j) (a (ns j)) (b (ns j)) : Measure ℝ) x =
        cdf μ (b (ns j) + a (ns j) * x) ^ ns j :=
    cdf_normalizedBlockMaxMeasure μ (hpos j) (ha (ns j) (hpos j)) (b (ns j)) x
  exact ⟨fun ⟨_, hnd, _, _, hlim⟩ ↦ ⟨hnd, fun x hx ↦ (hlim x hx).congr fun j ↦ (hcdf_eq j x).symm⟩,
    fun ⟨hnd, hlim⟩ ↦ ⟨hμ, hnd, ha, hns, fun x hx ↦ (hlim x hx).congr fun j ↦ hcdf_eq j x⟩⟩

/-- `ν` is a *partial limit distribution* of normalized sample maxima of `μ` under `(a, b)` if it
arises as `IsPartialLimitDistAlong μ a b ns ν` along some strictly increasing `ns : ℕ → ℕ`. -/
def IsPartialLimitDist (μ : Measure ℝ) (a b : ℕ → ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsNonDegenerateLaw ν ∧ (∀ k ≥ 1, 0 < a k) ∧
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ x : ℝ, ContinuousAt (cdf ν) x →
      Tendsto (fun j : ℕ ↦ cdf μ (b (ns j) + a (ns j) * x) ^ ns j) atTop (𝓝 (cdf ν x))

/-- Definitional unfolding of `IsPartialLimitDist`. -/
theorem isPartialLimitDist_def (μ : Measure ℝ) (a b : ℕ → ℝ) (ν : Measure ℝ) :
    IsPartialLimitDist μ a b ν = (IsProbabilityMeasure μ ∧ IsNonDegenerateLaw ν ∧
      (∀ k ≥ 1, 0 < a k) ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ x : ℝ, ContinuousAt (cdf ν) x →
        Tendsto (fun j : ℕ ↦ cdf μ (b (ns j) + a (ns j) * x) ^ ns j) atTop (𝓝 (cdf ν x))) := (rfl)

@[simp, grind =] theorem isPartialLimitDist_iff {μ : Measure ℝ} {a b : ℕ → ℝ} {ν : Measure ℝ} :
    IsPartialLimitDist μ a b ν ↔ IsProbabilityMeasure μ ∧ IsNonDegenerateLaw ν ∧
      (∀ k ≥ 1, 0 < a k) ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ x : ℝ, ContinuousAt (cdf ν) x →
        Tendsto (fun j : ℕ ↦ cdf μ (b (ns j) + a (ns j) * x) ^ ns j) atTop (𝓝 (cdf ν x)) :=
  Iff.rfl

/-- `IsPartialLimitDistAlong μ a b ns ν` implies `IsPartialLimitDist μ a b ν`. -/
theorem IsPartialLimitDistAlong.isPartialLimitDist {μ : Measure ℝ} {a b : ℕ → ℝ} {ns : ℕ → ℕ}
    {ν : Measure ℝ} (h : IsPartialLimitDistAlong μ a b ns ν) : IsPartialLimitDist μ a b ν :=
  ⟨h.1, h.2.1, h.2.2.1, ns, h.2.2.2.1, h.2.2.2.2⟩

/-- `IsPartialLimitDist μ a b ν` iff `∃ ns, IsPartialLimitDistAlong μ a b ns ν`. -/
theorem isPartialLimitDist_iff_exists_along {μ : Measure ℝ} {a b : ℕ → ℝ} {ν : Measure ℝ} :
    IsPartialLimitDist μ a b ν ↔ ∃ ns : ℕ → ℕ, IsPartialLimitDistAlong μ a b ns ν :=
  ⟨fun ⟨hμ, hν, ha, ns, hns, hlim⟩ ↦ ⟨ns, hμ, hν, ha, hns, hlim⟩,
    fun ⟨_, h⟩ ↦ h.isPartialLimitDist⟩

/-- Characterization of `IsPartialLimitDist` via weak convergence of
`normalizedBlockMaxProbMeasure` in `ProbabilityMeasure ℝ`. -/
theorem isPartialLimitDist_iff_exists_tendsto_probMeasure {μ : Measure ℝ}
    [hμ : IsProbabilityMeasure μ] {a b : ℕ → ℝ} (ha : ∀ k ≥ 1, 0 < a k) {ν : Measure ℝ}
    [hν : IsProbabilityMeasure ν] :
    IsPartialLimitDist μ a b ν ↔ IsNonDegenerateLaw ν ∧
      ∃ (ns : ℕ → ℕ) (hpos : ∀ j, 0 < ns j), StrictMono ns ∧
        Tendsto (fun j ↦ normalizedBlockMaxProbMeasure μ (ns j) (hpos j) (a (ns j)) (b (ns j)))
          atTop (𝓝 (⟨ν, hν⟩ : ProbabilityMeasure ℝ)) := by
  rw [isPartialLimitDist_iff_exists_along]; constructor
  · rintro ⟨ns, h⟩; let ns' : ℕ → ℕ := fun j ↦ ns (j + 1)
    have hns' : StrictMono ns' := h.2.2.2.1.comp (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1)
    have hpos : ∀ j, 0 < ns' j := fun j ↦
      (Nat.zero_le (ns 0)).trans_lt (h.2.2.2.1 (Nat.zero_lt_succ j))
    obtain ⟨hnd, htend⟩ := (isPartialLimitDistAlong_iff_tendsto_probMeasure ha hns' hpos).mp
      (h.comp_strictMono (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1))
    exact ⟨hnd, ns', hpos, hns', htend⟩
  · rintro ⟨hnd, ns, hpos, hns, htend⟩
    exact ⟨ns, (isPartialLimitDistAlong_iff_tendsto_probMeasure ha hns hpos).mpr ⟨hnd, htend⟩⟩

/-- `μ` is *stochastically compact along* `(a, b)` if `μ` is a probability measure, `0 < a k` for
all `k ≥ 1`, and every strictly increasing sequence of block sizes admits a further subsequence
along which normalized block maxima converge weakly to a non-degenerate law. -/
def IsStochasticallyCompactAlong (μ : Measure ℝ) (a b : ℕ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ k ≥ 1, 0 < a k) ∧ ∀ ns : ℕ → ℕ, StrictMono ns →
    ∃ (φ : ℕ → ℕ) (ν : Measure ℝ), IsPartialLimitDistAlong μ a b (ns ∘ φ) ν

/-- Definitional unfolding of `IsStochasticallyCompactAlong`. -/
theorem isStochasticallyCompactAlong_def (μ : Measure ℝ) (a b : ℕ → ℝ) :
    IsStochasticallyCompactAlong μ a b = (IsProbabilityMeasure μ ∧ (∀ k ≥ 1, 0 < a k) ∧
      ∀ ns : ℕ → ℕ, StrictMono ns →
        ∃ (φ : ℕ → ℕ) (ν : Measure ℝ), IsPartialLimitDistAlong μ a b (ns ∘ φ) ν) := (rfl)

@[simp, grind =] theorem isStochasticallyCompactAlong_iff {μ : Measure ℝ} {a b : ℕ → ℝ} :
    IsStochasticallyCompactAlong μ a b ↔ IsProbabilityMeasure μ ∧ (∀ k ≥ 1, 0 < a k) ∧
      ∀ ns : ℕ → ℕ, StrictMono ns →
        ∃ (φ : ℕ → ℕ) (ν : Measure ℝ), IsPartialLimitDistAlong μ a b (ns ∘ φ) ν := Iff.rfl

/-- Characterization of `IsStochasticallyCompactAlong` via weak sequential extraction in
`ProbabilityMeasure ℝ`. -/
theorem isStochasticallyCompactAlong_iff_probMeasure {μ : Measure ℝ} [hμ : IsProbabilityMeasure μ]
    {a b : ℕ → ℝ} (ha : ∀ k ≥ 1, 0 < a k) :
    IsStochasticallyCompactAlong μ a b ↔
      ∀ (ns : ℕ → ℕ) (hpos : ∀ j, 0 < ns j), StrictMono ns →
        ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure ℝ), StrictMono φ ∧
          IsNonDegenerateLaw (ν : Measure ℝ) ∧ Tendsto (fun j ↦
            normalizedBlockMaxProbMeasure μ (ns (φ j)) (hpos (φ j)) (a (ns (φ j)))
              (b (ns (φ j)))) atTop (𝓝 ν) := by
  rw [isStochasticallyCompactAlong_iff]; constructor
  · rintro ⟨_, _, hsc⟩ ns hpos hns; obtain ⟨φ, ν, halong⟩ := hsc ns hns
    let _ : IsProbabilityMeasure ν := halong.2.1.toIsProbabilityMeasure
    have hφ : StrictMono φ := fun i j hij ↦ hns.lt_iff_lt.mp (halong.2.2.2.1 hij)
    obtain ⟨hnd, htend⟩ := (isPartialLimitDistAlong_iff_tendsto_probMeasure ha
      (hns.comp hφ) (fun j ↦ hpos (φ j))).mp halong
    exact ⟨φ, ⟨ν, inferInstance⟩, hφ, hnd, htend⟩
  · intro hprob; refine ⟨hμ, ha, fun ns hns ↦ ?_⟩; let ns' : ℕ → ℕ := fun j ↦ ns (j + 1)
    have hns' : StrictMono ns' := hns.comp (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1)
    have hpos' : ∀ j, 0 < ns' j := fun j ↦
      (Nat.zero_le (ns 0)).trans_lt (hns (Nat.zero_lt_succ j))
    obtain ⟨ψ, νP, hψ, hnd, htend⟩ := hprob ns' hpos' hns'
    let φ : ℕ → ℕ := fun j ↦ ψ j + 1
    have hφ : StrictMono φ := fun _ _ hlt ↦ Nat.add_lt_add_right (hψ hlt) 1
    exact ⟨φ, (νP : Measure ℝ), (isPartialLimitDistAlong_iff_tendsto_probMeasure ha
      (hns.comp hφ) (fun j ↦ hpos' (ψ j))).mpr ⟨hnd, htend⟩⟩

/-- `μ` is *stochastically compact* (de Haan–Resnick, 1984) if
`IsStochasticallyCompactAlong μ a b` holds for some normalizing sequences `a, b : ℕ → ℝ`. -/
def IsStochasticallyCompact (μ : Measure ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, IsStochasticallyCompactAlong μ a b

/-- Definitional unfolding of `IsStochasticallyCompact`. -/
theorem isStochasticallyCompact_def (μ : Measure ℝ) :
    IsStochasticallyCompact μ = ∃ a b : ℕ → ℝ, IsStochasticallyCompactAlong μ a b := (rfl)

@[simp, grind =] theorem isStochasticallyCompact_iff {μ : Measure ℝ} :
    IsStochasticallyCompact μ ↔ ∃ a b : ℕ → ℝ, IsStochasticallyCompactAlong μ a b := Iff.rfl

/-- `IsStochasticallyCompactAlong μ a b` witnesses `IsStochasticallyCompact μ`. -/
theorem IsStochasticallyCompactAlong.isStochasticallyCompact {μ : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStochasticallyCompactAlong μ a b) : IsStochasticallyCompact μ := ⟨a, b, h⟩

/-- Every stochastically compact measure is a Borel probability measure. -/
theorem IsStochasticallyCompact.isProbabilityMeasure {μ : Measure ℝ}
    (h : IsStochasticallyCompact μ) : IsProbabilityMeasure μ := by
  obtain ⟨_, _, hμ, _⟩ := h; exact hμ

/-- Every stochastically compact along `(a, b)` measure admits at least one non-degenerate partial
limit distribution under `(a, b)`. -/
theorem IsStochasticallyCompactAlong.exists_isPartialLimitDist {μ : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStochasticallyCompactAlong μ a b) : ∃ ν : Measure ℝ, IsPartialLimitDist μ a b ν := by
  obtain ⟨_, ν, halong⟩ := h.2.2 id strictMono_id; exact ⟨ν, halong.isPartialLimitDist⟩

/-- Membership in `InMaxDomainOfAttractionAlong μ ν a b` for a non-degenerate limit `ν` implies
`IsPartialLimitDistAlong μ a b ns ν` along every strictly increasing `ns : ℕ → ℕ`. -/
theorem InMaxDomainOfAttractionAlong.isPartialLimitDistAlong {μ : Measure ℝ} (ν : Measure ℝ)
    [hν : IsNonDegenerateLaw ν] {a b : ℕ → ℝ} (h : InMaxDomainOfAttractionAlong μ ν a b)
    {ns : ℕ → ℕ} (hns : StrictMono ns) : IsPartialLimitDistAlong μ a b ns ν := by
  obtain ⟨hμ, _, ha, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp h
  exact ⟨hμ, hν, ha, hns, fun x hx ↦ (hlim x hx).comp hns.tendsto_atTop⟩

/-- Membership in `InMaxDomainOfAttractionAlong μ ν a b` for a non-degenerate limit `ν` implies
`IsPartialLimitDist μ a b ν`. -/
theorem InMaxDomainOfAttractionAlong.isPartialLimitDist {μ : Measure ℝ} (ν : Measure ℝ)
    [IsNonDegenerateLaw ν] {a b : ℕ → ℝ} (h : InMaxDomainOfAttractionAlong μ ν a b) :
    IsPartialLimitDist μ a b ν :=
  (h.isPartialLimitDistAlong ν strictMono_id).isPartialLimitDist

/-- Membership in `InMaxDomainOfAttractionAlong μ ν a b` for a non-degenerate limit `ν` implies
`IsStochasticallyCompactAlong μ a b`. -/
theorem InMaxDomainOfAttractionAlong.isStochasticallyCompactAlong {μ : Measure ℝ} (ν : Measure ℝ)
    [IsNonDegenerateLaw ν] {a b : ℕ → ℝ} (h : InMaxDomainOfAttractionAlong μ ν a b) :
    IsStochasticallyCompactAlong μ a b := by
  obtain ⟨hμ, _, ha, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h
  exact ⟨hμ, ha, fun ns hns ↦ ⟨id, ν, h.isPartialLimitDistAlong ν hns⟩⟩

/-- Membership in `InMaxDomainOfAttraction μ ν` for a non-degenerate limit `ν` implies
`IsStochasticallyCompact μ`. -/
theorem InMaxDomainOfAttraction.isStochasticallyCompact {μ : Measure ℝ} (ν : Measure ℝ)
    [IsNonDegenerateLaw ν] (h : InMaxDomainOfAttraction μ ν) : IsStochasticallyCompact μ := by
  obtain ⟨a, b, hab⟩ := inMaxDomainOfAttraction_iff.mp h
  exact (hab.isStochasticallyCompactAlong ν).isStochasticallyCompact

private lemma exists_continuousAt_cdf_mem_Ioo_of_isNonDegenerateLaw {ν : Measure ℝ}
    [hν : IsNonDegenerateLaw ν] :
    ∃ x : ℝ, ContinuousAt (cdf ν) x ∧ 0 < cdf ν x ∧ cdf ν x < 1 := by
  let _ : IsProbabilityMeasure ν := hν.toIsProbabilityMeasure
  obtain ⟨x₀, hx₀0, hx₀1⟩ := (isNonDegenerateLaw_iff_exists_cdf_mem_Ioo (μ := ν)).mp hν
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((cdf ν).right_continuous x₀).eventually (Iio_mem_nhds hx₀1))
  have hdense : Dense {x : ℝ | ContinuousAt (cdf ν) x} := by
    have hcount : ({x : ℝ | ¬ ContinuousAt (cdf ν) x}).Countable :=
      (cdf ν).mono.countable_not_continuousAt
    simpa [compl_ofPred] using hcount.dense_compl ℝ
  obtain ⟨x, ⟨hx_lo, _⟩, hcont⟩ := hdense.inter_open_nonempty (Ioo x₀ (x₀ + δ)) isOpen_Ioo
    (nonempty_Ioo.mpr (lt_add_of_pos_right x₀ hδ))
  refine ⟨x, hcont, hx₀0.trans_le (monotone_cdf ν hx_lo.le), hsub ⟨?_, hx_lo.le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx_lo)]; linarith

/-- No Dirac point mass `Measure.dirac c` on `ℝ` is stochastically compact. -/
theorem not_isStochasticallyCompact_dirac (c : ℝ) :
    ¬ IsStochasticallyCompact (Measure.dirac c) := by
  rintro ⟨a, b, hsc⟩; obtain ⟨ν, hpart⟩ := hsc.exists_isPartialLimitDist
  obtain ⟨_, hnd, _, ns, hns, hlim⟩ := isPartialLimitDist_iff.mp hpart
  let _ : IsNonDegenerateLaw ν := hnd
  obtain ⟨x, hcont, hx0, hx1⟩ := exists_continuousAt_cdf_mem_Ioo_of_isNonDegenerateLaw (ν := ν)
  obtain ⟨j, hj1, hj0, hjlt1⟩ :=
    (eventually_ge_atTop 1 |>.and ((hlim x hcont).eventually (Ioo_mem_nhds hx0 hx1))).exists
  have hns_pos : 0 < ns j := lt_of_lt_of_le Nat.zero_lt_one (hj1.trans (hns.id_le j))
  rw [cdf_dirac] at hj0 hjlt1; split_ifs at hj0 hjlt1
  · rw [one_pow] at hjlt1; exact lt_irrefl _ hjlt1
  · rw [zero_pow hns_pos.ne'] at hj0; exact lt_irrefl _ hj0

end BlockMaxDefs

end ProbabilityTheory
