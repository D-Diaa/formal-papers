module

public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.OrderClosed

/-!
# Lévy Distance and Symmetric Bernoulli Reference Law

This module introduces the classical Lévy distance `ProbabilityTheory.levyDist` between real
Borel probability measures and the symmetric Bernoulli distribution
`ProbabilityTheory.symBernoulli`, together with metric properties, translation stability,
Strassen-type coupling bounds, two-window concentration inequalities, and tail/atom lower bounds
relative to `symBernoulli`.

## Main declarations

* `ProbabilityTheory.levyDist`: the Lévy distance
  `L(μ, ν) = inf {ε > 0 | ∀ x, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε}`.
* `ProbabilityTheory.levyDist_nonneg`, `ProbabilityTheory.levyDist_le_one`,
  `ProbabilityTheory.levyDist_self`, `ProbabilityTheory.levyDist_symm`,
  `ProbabilityTheory.levyDist_triangle`, `ProbabilityTheory.levyDist_eq_zero_iff`:
  the metric axioms for `levyDist` on real Borel probability measures.
* `ProbabilityTheory.levyDist_le_iff_of_pos`, `ProbabilityTheory.levyDist_le_of_forall_cdf`,
  `ProbabilityTheory.cdf_sub_le_cdf_add_of_levyDist_lt`,
  `ProbabilityTheory.cdf_le_cdf_add_of_levyDist_lt`: order characterizations of `levyDist`.
* `ProbabilityTheory.levyDist_map_add_const_le`,
  `ProbabilityTheory.levyDist_map_add_const_right_le`: translation stability under deterministic
  shifts `x ↦ x + a`.
* `ProbabilityTheory.levyDist_le_of_coupling`: Strassen-type upper bound from a coupling on `ℝ × ℝ`.
* `ProbabilityTheory.symBernoulli`: the symmetric Bernoulli law `(1 / 2) • δ(-1) + (1 / 2) • δ(1)`.
* `ProbabilityTheory.levyDist_symBernoulli_le_of_window_mass`: two-window concentration bound
  `μ([±1 - y, ±1 + y]) ≥ 1 / 2 - δ → L(μ, b) ≤ max y (2 * δ)`.
* `ProbabilityTheory.min_le_levyDist_symBernoulli_of_Ioi`,
  `ProbabilityTheory.min_le_levyDist_symBernoulli_of_Iic`,
  `ProbabilityTheory.min_le_levyDist_symBernoulli_of_half_sub_Iic`,
  `ProbabilityTheory.min_le_levyDist_symBernoulli_of_Iic_sub_half`,
  `ProbabilityTheory.min_le_levyDist_symBernoulli_of_atom_gt_one`: lower bounds on `L(μ, b)` from
  tail masses, sublevel gaps, or isolated atoms away from `±1`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- The Lévy distance between two Borel measures on `ℝ`:
`L(μ, ν) = inf {ε > 0 | ∀ x, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε}`.
For probability measures this defines a metric metrizing weak convergence. -/
def levyDist (μ ν : Measure ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∀ x : ℝ, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε}

/-- Definitional unfolding of `ProbabilityTheory.levyDist`. -/
theorem levyDist_def (μ ν : Measure ℝ) :
    levyDist μ ν =
      sInf {ε : ℝ | 0 < ε ∧ ∀ x : ℝ,
        cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε} := by
  rw [levyDist]

/-- The feasible set defining `levyDist μ ν`. -/
private def levySet (μ ν : Measure ℝ) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ ∀ x : ℝ, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε}

private lemma levyDist_eq_sInf_levySet (μ ν : Measure ℝ) :
    levyDist μ ν = sInf (levySet μ ν) := rfl

private lemma bddBelow_levySet (μ ν : Measure ℝ) : BddBelow (levySet μ ν) :=
  ⟨0, fun _ hε ↦ hε.1.le⟩

private lemma one_mem_levySet (μ ν : Measure ℝ) :
    (1 : ℝ) ∈ levySet μ ν := by
  refine ⟨by norm_num, fun x ↦ ⟨?_, ?_⟩⟩
  · linarith [cdf_nonneg ν x, cdf_le_one μ (x - 1)]
  · linarith [cdf_nonneg μ (x + 1), cdf_le_one ν x]

private lemma nonempty_levySet (μ ν : Measure ℝ) : (levySet μ ν).Nonempty :=
  ⟨1, one_mem_levySet μ ν⟩

private lemma mem_levySet_of_le {μ ν : Measure ℝ} {ε₁ ε₂ : ℝ}
    (h₁ : ε₁ ∈ levySet μ ν) (h₁₂ : ε₁ ≤ ε₂) : ε₂ ∈ levySet μ ν := by
  refine ⟨lt_of_lt_of_le h₁.1 h₁₂, fun x ↦ ?_⟩
  have hx := h₁.2 x
  have hmono := monotone_cdf μ
  constructor
  · have hsub : cdf μ (x - ε₂) ≤ cdf μ (x - ε₁) := hmono (by linarith)
    linarith
  · have hadd : cdf μ (x + ε₁) ≤ cdf μ (x + ε₂) := hmono (by linarith)
    linarith

private lemma mem_levySet_symm {μ ν : Measure ℝ} {ε : ℝ} (hε : ε ∈ levySet μ ν) :
    ε ∈ levySet ν μ := by
  refine ⟨hε.1, fun x ↦ ⟨?_, ?_⟩⟩
  · have h := (hε.2 (x - ε)).2
    have heq : x - ε + ε = x := by ring
    rw [heq] at h
    linarith
  · have h := (hε.2 (x + ε)).1
    have heq : x + ε - ε = x := by ring
    rw [heq] at h
    linarith

/-- The Lévy distance is always nonnegative. -/
theorem levyDist_nonneg (μ ν : Measure ℝ) : 0 ≤ levyDist μ ν := by
  rw [levyDist_eq_sInf_levySet]
  exact Real.sInf_nonneg fun _ hε ↦ hε.1.le

/-- The Lévy distance between any two Borel measures is at most `1`. -/
theorem levyDist_le_one (μ ν : Measure ℝ) :
    levyDist μ ν ≤ 1 := by
  rw [levyDist_eq_sInf_levySet]
  exact csInf_le (bddBelow_levySet μ ν) (one_mem_levySet μ ν)

/-- Upper bound criterion for `levyDist`: if the CDF shift inequality holds at `ε > 0`,
then `levyDist μ ν ≤ ε`. -/
theorem levyDist_le_of_forall_cdf {μ ν : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : ℝ, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε) :
    levyDist μ ν ≤ ε :=
  csInf_le (bddBelow_levySet μ ν) ⟨hε, h⟩

/-- Upper bound criterion for `levyDist` at nonnegative `ε ≥ 0` (including `ε = 0`). -/
theorem levyDist_le_of_forall_cdf_nonneg {μ ν : Measure ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x : ℝ, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε) :
    levyDist μ ν ≤ ε := by
  rcases hε.eq_or_lt with rfl | hpos
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    refine levyDist_le_of_forall_cdf hδ fun x ↦ ?_
    have hx := h x
    simp only [sub_zero, add_zero] at hx
    have hmono := monotone_cdf μ
    exact ⟨by linarith [hmono (by linarith : x - δ ≤ x)],
           by linarith [hmono (by linarith : x ≤ x + δ)]⟩
  · exact levyDist_le_of_forall_cdf hpos h

/-- If `levyDist μ ν < ε`, then the shift inequality holds at `ε`. -/
theorem forall_cdf_of_levyDist_lt {μ ν : Measure ℝ} {ε : ℝ} (hε : levyDist μ ν < ε) :
    ∀ x : ℝ, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε := by
  rw [levyDist_eq_sInf_levySet] at hε
  obtain ⟨δ, hδ, hδlt⟩ := (csInf_lt_iff (bddBelow_levySet μ ν) (nonempty_levySet μ ν)).1 hε
  exact (mem_levySet_of_le hδ hδlt.le).2

/-- Lower CDF inequality from `levyDist μ ν < ε`. -/
theorem cdf_sub_le_cdf_add_of_levyDist_lt {μ ν : Measure ℝ} {ε : ℝ}
    (hε : levyDist μ ν < ε) (x : ℝ) :
    cdf μ (x - ε) - ε ≤ cdf ν x :=
  (forall_cdf_of_levyDist_lt hε x).1

/-- Upper CDF inequality from `levyDist μ ν < ε`. -/
theorem cdf_le_cdf_add_of_levyDist_lt {μ ν : Measure ℝ} {ε : ℝ}
    (hε : levyDist μ ν < ε) (x : ℝ) :
    cdf ν x ≤ cdf μ (x + ε) + ε :=
  (forall_cdf_of_levyDist_lt hε x).2

/-- Reflexivity: `levyDist μ μ = 0`. -/
@[simp]
theorem levyDist_self (μ : Measure ℝ) : levyDist μ μ = 0 := by
  refine le_antisymm ?_ (levyDist_nonneg μ μ)
  refine levyDist_le_of_forall_cdf_nonneg le_rfl fun x ↦ ?_
  simp

/-- Symmetry: `levyDist μ ν = levyDist ν μ`. -/
theorem levyDist_symm (μ ν : Measure ℝ) : levyDist μ ν = levyDist ν μ := by
  rw [levyDist_eq_sInf_levySet, levyDist_eq_sInf_levySet]
  congr 1
  ext ε
  exact ⟨mem_levySet_symm, mem_levySet_symm⟩

private lemma cdf_le_cdf_add_levyDist (μ ν : Measure ℝ) (x : ℝ) :
    cdf ν x ≤ cdf μ (x + levyDist μ ν) + levyDist μ ν := by
  set d := levyDist μ ν
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have harg : Tendsto (fun n : ℕ ↦ x + (d + ((n : ℝ) + 1)⁻¹)) atTop (𝓝[≥] (x + d)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun n : ℕ ↦ (x + d) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (x + d)) := by
        simpa using (tendsto_const_nhds (x := x + d)).add h0
      exact h1.congr fun n ↦ by ring
    · exact Eventually.of_forall fun n ↦ by
        change x + d ≤ x + (d + ((n : ℝ) + 1)⁻¹)
        linarith [inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hrc : ContinuousWithinAt (cdf μ) (Ici (x + d)) (x + d) :=
    (cdf μ).right_continuous (x + d)
  have hd : Tendsto (fun n : ℕ ↦ d + ((n : ℝ) + 1)⁻¹) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := d)).add h0
  have ht := (hrc.tendsto.comp harg).add hd
  refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  exact cdf_le_cdf_add_of_levyDist_lt
    (by linarith [inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)]) x

/-- Attainment of the Lévy infimum: the shifted CDF inequalities hold at `ε = levyDist μ ν`
by right-continuity of `cdf`. -/
theorem forall_cdf_levyDist (μ ν : Measure ℝ) (x : ℝ) :
    cdf μ (x - levyDist μ ν) - levyDist μ ν ≤ cdf ν x ∧
      cdf ν x ≤ cdf μ (x + levyDist μ ν) + levyDist μ ν := by
  refine ⟨?_, cdf_le_cdf_add_levyDist μ ν x⟩
  have h := cdf_le_cdf_add_levyDist ν μ (x - levyDist μ ν)
  rw [levyDist_symm ν μ, sub_add_cancel] at h
  linarith

/-- For `ε > 0`, `levyDist μ ν ≤ ε` iff the shifted CDF inequalities hold at `ε`. -/
theorem levyDist_le_iff_of_pos {μ ν : Measure ℝ} {ε : ℝ} (hε : 0 < ε) :
    levyDist μ ν ≤ ε ↔
      ∀ x : ℝ, cdf μ (x - ε) - ε ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + ε) + ε := by
  refine ⟨fun hle x ↦ ?_, levyDist_le_of_forall_cdf hε⟩
  have h := forall_cdf_levyDist μ ν x
  have hmono := monotone_cdf μ
  exact ⟨by linarith [hmono (by linarith : x - ε ≤ x - levyDist μ ν)],
         by linarith [hmono (by linarith : x + levyDist μ ν ≤ x + ε)]⟩

/-- Triangle inequality for the Lévy distance on Borel measures. -/
theorem levyDist_triangle (μ ν ρ : Measure ℝ) :
    levyDist μ ρ ≤ levyDist μ ν + levyDist ν ρ := by
  refine levyDist_le_of_forall_cdf_nonneg (add_nonneg (levyDist_nonneg μ ν) (levyDist_nonneg ν ρ))
    fun x ↦ ?_
  set d₁ := levyDist μ ν
  set d₂ := levyDist ν ρ
  have h1 := (forall_cdf_levyDist μ ν (x - d₂)).1
  have h2 := (forall_cdf_levyDist ν ρ x).1
  have h3 := (forall_cdf_levyDist μ ν (x + d₂)).2
  have h4 := (forall_cdf_levyDist ν ρ x).2
  constructor
  · have : x - (d₁ + d₂) = x - d₂ - d₁ := by ring
    rw [this]; linarith
  · have : x + (d₁ + d₂) = x + d₂ + d₁ := by ring
    rw [this]; linarith

/-- Definiteness: two probability measures have Lévy distance `0` iff they are equal. -/
theorem levyDist_eq_zero_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    levyDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact levyDist_self μ⟩
  have hcdf : cdf μ = cdf ν := by
    ext x
    have hx := forall_cdf_levyDist μ ν x
    rw [h] at hx
    simp only [sub_zero, add_zero] at hx
    linarith
  exact Measure.eq_of_cdf μ ν hcdf

/-- Deterministic shift stability: translating a probability measure by `a` moves it by at most
`|a|` in Lévy distance. -/
theorem levyDist_map_add_const_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    levyDist (μ.map (· + a)) μ ≤ |a| := by
  refine levyDist_le_of_forall_cdf_nonneg (abs_nonneg a) fun x ↦ ?_
  have hcdf (t : ℝ) : cdf (μ.map (· + a)) t = cdf μ (t - a) := by
    have hm : Measurable (fun y : ℝ ↦ y + a) := measurable_id.add_const a
    rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
      Measure.map_apply hm measurableSet_Iic]
    congr 2
    ext y
    simp [le_sub_iff_add_le]
  rw [hcdf, hcdf]
  have hmono := monotone_cdf μ
  have habs := neg_abs_le a
  have habs' := le_abs_self a
  constructor
  · have h1 : cdf μ (x - |a| - a) ≤ cdf μ x := hmono (by linarith)
    linarith [abs_nonneg a]
  · have h2 : cdf μ x ≤ cdf μ (x + |a| - a) := hmono (by linarith)
    linarith [abs_nonneg a]

/-- Deterministic shift bound against a third Borel measure. -/
theorem levyDist_map_add_const_right_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] (a : ℝ) :
    levyDist μ ν ≤ |a| + levyDist (μ.map (· + a)) ν := by
  calc levyDist μ ν
      ≤ levyDist μ (μ.map (· + a)) + levyDist (μ.map (· + a)) ν :=
        levyDist_triangle μ (μ.map (· + a)) ν
    _ = levyDist (μ.map (· + a)) μ + levyDist (μ.map (· + a)) ν := by
        rw [levyDist_symm]
    _ ≤ |a| + levyDist (μ.map (· + a)) ν := by
        gcongr
        exact levyDist_map_add_const_le μ a

/-- **Strassen-type coupling bound for Lévy distance.** If `π` is a probability measure on `ℝ × ℝ`
with marginals `μ` and `ν`, and `π({(u, v) | |u - v| > y}) ≤ η` for `y ≥ 0`, then
`levyDist μ ν ≤ max y η`. -/
theorem levyDist_le_of_coupling {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π]
    (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = ν)
    {y η : ℝ} (hy : 0 ≤ y)
    (hprob : π.real {p : ℝ × ℝ | y < |p.1 - p.2|} ≤ η) :
    levyDist μ ν ≤ max y η := by
  have : IsProbabilityMeasure μ := by
    rw [← h1]
    exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure ν := by
    rw [← h2]
    exact ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩
  have hcdf_fst (t : ℝ) : cdf μ t = π.real {p : ℝ × ℝ | p.1 ≤ t} := by
    rw [← h1, cdf_eq_real, Measure.real_def, Measure.real_def,
      Measure.map_apply measurable_fst measurableSet_Iic]
    rfl
  have hcdf_snd (t : ℝ) : cdf ν t = π.real {p : ℝ × ℝ | p.2 ≤ t} := by
    rw [← h2, cdf_eq_real, Measure.real_def, Measure.real_def,
      Measure.map_apply measurable_snd measurableSet_Iic]
    rfl
  have h_le_xy (x : ℝ) : cdf μ (x - y) - η ≤ cdf ν x := by
    rw [hcdf_fst, hcdf_snd]
    have hsub : {p : ℝ × ℝ | p.1 ≤ x - y} ⊆
        {p : ℝ × ℝ | p.2 ≤ x} ∪ {p : ℝ × ℝ | y < |p.1 - p.2|} := by
      intro p hp
      have hp1 : p.1 ≤ x - y := hp
      by_cases hdist : y < |p.1 - p.2|
      · exact Or.inr hdist
      · left
        change p.2 ≤ x
        have hle : |p.1 - p.2| ≤ y := not_lt.1 hdist
        have := (abs_le.1 hle).1
        linarith
    have h1' : π.real {p : ℝ × ℝ | p.1 ≤ x - y} ≤
        π.real ({p : ℝ × ℝ | p.2 ≤ x} ∪ {p : ℝ × ℝ | y < |p.1 - p.2|}) :=
      measureReal_mono hsub
    have h2' : π.real ({p : ℝ × ℝ | p.2 ≤ x} ∪ {p : ℝ × ℝ | y < |p.1 - p.2|}) ≤
        π.real {p : ℝ × ℝ | p.2 ≤ x} + π.real {p : ℝ × ℝ | y < |p.1 - p.2|} :=
      measureReal_union_le _ _
    linarith
  have h_ge_xy (x : ℝ) : cdf ν x ≤ cdf μ (x + y) + η := by
    rw [hcdf_fst, hcdf_snd]
    have hsub : {p : ℝ × ℝ | p.2 ≤ x} ⊆
        {p : ℝ × ℝ | p.1 ≤ x + y} ∪ {p : ℝ × ℝ | y < |p.1 - p.2|} := by
      intro p hp
      have hp2 : p.2 ≤ x := hp
      by_cases hdist : y < |p.1 - p.2|
      · exact Or.inr hdist
      · left
        change p.1 ≤ x + y
        have hle : |p.1 - p.2| ≤ y := not_lt.1 hdist
        have := (abs_le.1 hle).2
        linarith
    have h1' : π.real {p : ℝ × ℝ | p.2 ≤ x} ≤
        π.real ({p : ℝ × ℝ | p.1 ≤ x + y} ∪ {p : ℝ × ℝ | y < |p.1 - p.2|}) :=
      measureReal_mono hsub
    have h2' : π.real ({p : ℝ × ℝ | p.1 ≤ x + y} ∪ {p : ℝ × ℝ | y < |p.1 - p.2|}) ≤
        π.real {p : ℝ × ℝ | p.1 ≤ x + y} + π.real {p : ℝ × ℝ | y < |p.1 - p.2|} :=
      measureReal_union_le _ _
    linarith
  set ε := max y η
  refine levyDist_le_of_forall_cdf_nonneg (le_max_of_le_left hy) fun x ↦ ?_
  have hmono := monotone_cdf μ
  have hyε : y ≤ ε := le_max_left y η
  have hηε : η ≤ ε := le_max_right y η
  exact ⟨by linarith [h_le_xy x, hmono (by linarith : x - ε ≤ x - y)],
         by linarith [h_ge_xy x, hmono (by linarith : x + y ≤ x + ε)]⟩

/-! ### Symmetric Bernoulli law and Lévy distance bounds -/

/-- The symmetric Bernoulli distribution `b = (1 / 2) • δ(-1) + (1 / 2) • δ(1)` on `ℝ`,
the Boolean central limit law. -/
def symBernoulli : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.symBernoulli`. -/
theorem symBernoulli_def :
    symBernoulli =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  rw [symBernoulli]

/-- `symBernoulli` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_symBernoulli : IsProbabilityMeasure symBernoulli := by
  refine ⟨?_⟩
  rw [symBernoulli_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Explicit formula for the cumulative distribution function of `symBernoulli`. -/
theorem cdf_symBernoulli (x : ℝ) :
    cdf symBernoulli x = if x < -1 then 0 else if x < 1 then 1 / 2 else 1 := by
  rw [cdf_eq_real, Measure.real_def, symBernoulli_def, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with h1 h2
  · have hn1 : (-1 : ℝ) ∉ Iic x := by simp; linarith
    have hn2 : (1 : ℝ) ∉ Iic x := by simp; linarith
    simp [hn1, hn2]
  · have hm1 : (-1 : ℝ) ∈ Iic x := by simp; linarith
    have hn2 : (1 : ℝ) ∉ Iic x := by simp; linarith
    simp [hm1, hn2]
  · have hm1 : (-1 : ℝ) ∈ Iic x := by simp; linarith
    have hm2 : (1 : ℝ) ∈ Iic x := by simp; linarith
    simp only [indicator_of_mem hm1, indicator_of_mem hm2, Pi.one_apply, smul_eq_mul, mul_one,
      ENNReal.add_halves, ENNReal.toReal_one]

/-- `cdf symBernoulli x = 0` for `x < -1`. -/
@[simp]
theorem cdf_symBernoulli_of_lt_neg_one {x : ℝ} (hx : x < -1) : cdf symBernoulli x = 0 := by
  rw [cdf_symBernoulli, ite_eq_left hx]

/-- `cdf symBernoulli x = 1 / 2` for `-1 ≤ x < 1`. -/
theorem cdf_symBernoulli_of_mem_Ico {x : ℝ} (h1 : -1 ≤ x) (h2 : x < 1) :
    cdf symBernoulli x = 1 / 2 := by
  rw [cdf_symBernoulli, ite_eq_right (not_lt.2 h1), ite_eq_left h2]

/-- `cdf symBernoulli x = 1` for `1 ≤ x`. -/
@[simp]
theorem cdf_symBernoulli_of_one_le {x : ℝ} (hx : 1 ≤ x) : cdf symBernoulli x = 1 := by
  rw [cdf_symBernoulli, ite_eq_right (by linarith), ite_eq_right (not_lt.2 hx)]

/-- Integral against `symBernoulli` is the average of the values at `-1` and `1`. -/
theorem integral_symBernoulli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂symBernoulli = (1 / 2 : ℝ) • f (-1) + (1 / 2 : ℝ) • f 1 := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hi1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp : ‖f (-1)‖ₑ < ⊤)).smul_measure hhalf
  have hi2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp : ‖f 1‖ₑ < ⊤)).smul_measure hhalf
  rw [symBernoulli_def, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

/-- **Two-window concentration bound for Lévy distance to `symBernoulli`.**
If `0 ≤ y ≤ 1 / 2`, `0 ≤ δ`, and both windows `[-1 - y, -1 + y]` and `[1 - y, 1 + y]` carry
mass at least `1 / 2 - δ` under `μ`, then `levyDist μ symBernoulli ≤ max y (2 * δ)`. -/
theorem levyDist_symBernoulli_le_of_window_mass {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {y δ : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hm : 1 / 2 - δ ≤ μ.real (Icc (-1 - y) (-1 + y)))
    (hp : 1 / 2 - δ ≤ μ.real (Icc (1 - y) (1 + y))) :
    levyDist μ symBernoulli ≤ max y (2 * δ) := by
  by_cases hδhalf : 1 / 2 ≤ δ
  · exact (levyDist_le_one μ symBernoulli).trans (le_max_of_le_right (by linarith))
  set Um := Icc (-1 - y) (-1 + y)
  set Up := Icc (1 - y) (1 + y)
  have hdisj : Disjoint Um Up := by
    rw [Set.disjoint_left]
    intro t htm htp
    linarith [htm.2, htp.1]
  have hUm_meas : MeasurableSet Um := measurableSet_Icc
  have hUp_meas : MeasurableSet Up := measurableSet_Icc
  have h_cdf_step (x : ℝ) :
      cdf μ (x - y) - 2 * δ ≤ cdf symBernoulli x ∧
        cdf symBernoulli x ≤ cdf μ (x + y) + 2 * δ := by
    rw [cdf_symBernoulli]
    split_ifs with hx1 hx2
    · constructor
      · have hdisj_l : Disjoint (Iic (x - y)) (Um ∪ Up) := by
          rw [Set.disjoint_left]
          rintro t ht (htm | htp)
          · have : t ≤ x - y := ht
            linarith [htm.1]
          · have : t ≤ x - y := ht
            linarith [htp.1]
        have hsum : μ.real (Iic (x - y)) + (μ.real Um + μ.real Up) ≤ 1 := by
          rw [← measureReal_union hdisj hUp_meas,
            ← measureReal_union hdisj_l (hUm_meas.union hUp_meas)]
          calc μ.real (Iic (x - y) ∪ (Um ∪ Up)) ≤ μ.real univ := measureReal_mono (subset_univ _)
            _ = 1 := by simp [Measure.real_def]
        rw [cdf_eq_real]
        linarith
      · linarith [cdf_nonneg μ (x + y)]
    · constructor
      · have hdisj_r : Disjoint (Iic (x - y)) Up := by
          rw [Set.disjoint_left]
          intro t ht htp
          have : t ≤ x - y := ht
          linarith [htp.1]
        have hsum : μ.real (Iic (x - y)) + μ.real Up ≤ 1 := by
          rw [← measureReal_union hdisj_r hUp_meas]
          calc μ.real (Iic (x - y) ∪ Up) ≤ μ.real univ := measureReal_mono (subset_univ _)
            _ = 1 := by simp [Measure.real_def]
        rw [cdf_eq_real]
        linarith
      · have hsub : Um ⊆ Iic (x + y) := fun t ht ↦ by
          change t ≤ x + y
          linarith [ht.2]
        have hle : μ.real Um ≤ μ.real (Iic (x + y)) := measureReal_mono hsub
        rw [cdf_eq_real]
        linarith
    · constructor
      · linarith [cdf_le_one μ (x - y)]
      · have hsub : Um ∪ Up ⊆ Iic (x + y) := by
          rintro t (ht | ht)
          · change t ≤ x + y; linarith [ht.2]
          · change t ≤ x + y; linarith [ht.2]
        have hle : μ.real Um + μ.real Up ≤ μ.real (Iic (x + y)) := by
          rw [← measureReal_union hdisj hUp_meas]
          exact measureReal_mono hsub
        rw [cdf_eq_real]
        linarith
  set ε := max y (2 * δ)
  refine levyDist_le_of_forall_cdf_nonneg (le_max_of_le_left hy0) fun x ↦ ?_
  have hmono := monotone_cdf μ
  have hyε : y ≤ ε := le_max_left y (2 * δ)
  have hδε : 2 * δ ≤ ε := le_max_right y (2 * δ)
  exact ⟨by linarith [(h_cdf_step x).1, hmono (by linarith : x - ε ≤ x - y)],
         by linarith [(h_cdf_step x).2, hmono (by linarith : x + y ≤ x + ε)]⟩

/-- Upper-tail lower bound on `levyDist μ symBernoulli`: for every `t : ℝ`,
`min (t - 1) (μ.real (Ioi t)) ≤ levyDist μ symBernoulli`. -/
theorem min_le_levyDist_symBernoulli_of_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    min (t - 1) (μ.real (Ioi t)) ≤ levyDist μ symBernoulli := by
  by_contra hlt
  have hlt' : levyDist μ symBernoulli < min (t - 1) (μ.real (Ioi t)) := lt_of_not_ge hlt
  set m := min (t - 1) (μ.real (Ioi t))
  set ε := (levyDist μ symBernoulli + m) / 2
  have hLε : levyDist μ symBernoulli < ε := by dsimp only [ε]; linarith
  have hεm_all : ε < m := by dsimp only [ε]; linarith
  have hεt : ε < t - 1 := lt_of_lt_of_le hεm_all (min_le_left _ _)
  have hεm : ε < μ.real (Ioi t) := lt_of_lt_of_le hεm_all (min_le_right _ _)
  have hcdf := cdf_le_cdf_add_of_levyDist_lt hLε 1
  rw [cdf_symBernoulli_of_one_le le_rfl] at hcdf
  have hmono : cdf μ (1 + ε) ≤ cdf μ t := monotone_cdf μ (by linarith)
  have hcomp : cdf μ t + μ.real (Ioi t) = 1 := by
    rw [cdf_eq_real]
    have hdisj : Disjoint (Iic t) (Ioi t) := Set.disjoint_left.2 fun x h1 h2 ↦ not_lt.2 h1 h2
    rw [← measureReal_union hdisj measurableSet_Ioi, Iic_union_Ioi]
    simp [Measure.real_def]
  linarith

/-- Symmetric lower-tail bound on `levyDist μ symBernoulli`: for every `t : ℝ`,
`min (-1 - t) (μ.real (Iic t)) ≤ levyDist μ symBernoulli`. -/
theorem min_le_levyDist_symBernoulli_of_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    min (-1 - t) (μ.real (Iic t)) ≤ levyDist μ symBernoulli := by
  by_contra hlt
  have hlt' : levyDist μ symBernoulli < min (-1 - t) (μ.real (Iic t)) := lt_of_not_ge hlt
  set m := min (-1 - t) (μ.real (Iic t))
  set ε := (levyDist μ symBernoulli + m) / 2
  have hLε : levyDist μ symBernoulli < ε := by dsimp only [ε]; linarith
  have hεm_all : ε < m := by dsimp only [ε]; linarith
  have hεt : ε < -1 - t := lt_of_lt_of_le hεm_all (min_le_left _ _)
  have hεm : ε < μ.real (Iic t) := lt_of_lt_of_le hεm_all (min_le_right _ _)
  set x := (t + ε + (-1)) / 2
  have hx1 : x < -1 := by dsimp only [x]; linarith
  have hxt : t ≤ x - ε := by dsimp only [x]; linarith
  have hcdf := cdf_sub_le_cdf_add_of_levyDist_lt hLε x
  rw [cdf_symBernoulli_of_lt_neg_one hx1] at hcdf
  have hmono : cdf μ t ≤ cdf μ (x - ε) := monotone_cdf μ hxt
  rw [cdf_eq_real] at hmono
  linarith

/-- Mid-interval mass deficit lower bound: for every `t : ℝ`,
`min (t + 1) (1 / 2 - μ.real (Iic t)) ≤ levyDist μ symBernoulli`. -/
theorem min_le_levyDist_symBernoulli_of_half_sub_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : ℝ) :
    min (t + 1) (1 / 2 - μ.real (Iic t)) ≤ levyDist μ symBernoulli := by
  by_contra hlt
  have hlt' : levyDist μ symBernoulli < min (t + 1) (1 / 2 - μ.real (Iic t)) := lt_of_not_ge hlt
  set m := min (t + 1) (1 / 2 - μ.real (Iic t))
  set ε := (levyDist μ symBernoulli + m) / 2
  have hLε : levyDist μ symBernoulli < ε := by dsimp only [ε]; linarith
  have hεm_all : ε < m := by dsimp only [ε]; linarith
  have hεt : ε < t + 1 := lt_of_lt_of_le hεm_all (min_le_left _ _)
  have hεm : ε < 1 / 2 - μ.real (Iic t) := lt_of_lt_of_le hεm_all (min_le_right _ _)
  have hcdf := cdf_le_cdf_add_of_levyDist_lt hLε (-1)
  rw [cdf_symBernoulli_of_mem_Ico le_rfl (by norm_num)] at hcdf
  have hmono : cdf μ (-1 + ε) ≤ cdf μ t := monotone_cdf μ (by linarith)
  rw [cdf_eq_real μ t] at hmono
  linarith

/-- Mid-interval mass excess lower bound: for every `t : ℝ`,
`min (1 - t) (μ.real (Iic t) - 1 / 2) ≤ levyDist μ symBernoulli`. -/
theorem min_le_levyDist_symBernoulli_of_Iic_sub_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : ℝ) :
    min (1 - t) (μ.real (Iic t) - 1 / 2) ≤ levyDist μ symBernoulli := by
  by_contra hlt
  have hlt' : levyDist μ symBernoulli < min (1 - t) (μ.real (Iic t) - 1 / 2) := lt_of_not_ge hlt
  set m := min (1 - t) (μ.real (Iic t) - 1 / 2)
  set ε := (levyDist μ symBernoulli + m) / 2
  have hLε : levyDist μ symBernoulli < ε := by dsimp only [ε]; linarith
  have hεm_all : ε < m := by dsimp only [ε]; linarith
  have hεt : ε < 1 - t := lt_of_lt_of_le hεm_all (min_le_left _ _)
  have hεm : ε < μ.real (Iic t) - 1 / 2 := lt_of_lt_of_le hεm_all (min_le_right _ _)
  set x := (t + ε + 1) / 2
  have hx1 : x < 1 := by dsimp only [x]; linarith
  have hxt : t ≤ x - ε := by dsimp only [x]; linarith
  have hcdf := cdf_sub_le_cdf_add_of_levyDist_lt hLε x
  have hmono : cdf μ t ≤ cdf μ (x - ε) := monotone_cdf μ hxt
  rw [cdf_eq_real] at hmono
  have hcb : cdf symBernoulli x ≤ 1 / 2 := by
    rw [cdf_symBernoulli]
    split_ifs <;> linarith
  linarith

/-- Atom lower bound above `1`: if `ξ > 1`, then
`min (ξ - 1) (μ.real {ξ}) ≤ levyDist μ symBernoulli`. -/
theorem min_le_levyDist_symBernoulli_of_atom_gt_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ξ : ℝ} (hξ : 1 < ξ) :
    min (ξ - 1) (μ.real {ξ}) ≤ levyDist μ symBernoulli := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set t := max 1 (ξ - δ)
  have htξ : t < ξ := max_lt hξ (by linarith)
  have hsub : {ξ} ⊆ Ioi t := singleton_subset_iff.2 htξ
  have hmass : μ.real {ξ} ≤ μ.real (Ioi t) := measureReal_mono hsub
  have hbound := min_le_levyDist_symBernoulli_of_Ioi (μ := μ) t
  have ht_ge : ξ - 1 - δ ≤ t - 1 := by linarith [le_max_right (1 : ℝ) (ξ - δ)]
  have hmin : min (ξ - 1) (μ.real {ξ}) - δ ≤ min (t - 1) (μ.real (Ioi t)) := by
    refine le_min ?_ ?_
    · linarith [min_le_left (ξ - 1) (μ.real {ξ})]
    · linarith [min_le_right (ξ - 1) (μ.real {ξ})]
  linarith

/-- Non-degenerate concrete evaluation witness: the Lévy distance between `Measure.dirac 0`
and `symBernoulli` equals `1 / 2`. -/
theorem levyDist_dirac_zero_symBernoulli :
    levyDist (Measure.dirac (0 : ℝ)) symBernoulli = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine levyDist_le_of_forall_cdf (by norm_num) fun x ↦ ?_
    have hdir (t : ℝ) : cdf (Measure.dirac (0 : ℝ)) t = if 0 ≤ t then 1 else 0 := by
      rw [cdf_eq_real, Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic]
      by_cases ht : (0 : ℝ) ∈ Iic t
      · simp [ht, show 0 ≤ t from ht]
      · simp [ht, show ¬ 0 ≤ t from ht]
    rw [hdir, hdir, cdf_symBernoulli]
    constructor <;> (split_ifs <;> linarith)
  · have h := min_le_levyDist_symBernoulli_of_Iic_sub_half (μ := Measure.dirac (0 : ℝ)) 0
    have h0 : (Measure.dirac (0 : ℝ)).real (Iic 0) = 1 := by
      rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp
    rw [h0] at h
    norm_num at h
    exact h

end ProbabilityTheory

end
