module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Cumulative Interval Mass, One-Dimensional Measure Grafting, and Grafted Support

This module develops the foundational definitions and regularity, gap-translation, and Lebesgue
measure-conservation theorems for one-dimensional Stieltjes measure grafting along Borel measures
on real intervals:

1. **Cumulative Interval Mass and Stieltjes Grafting Map**: for a measure $\mu$ on $\mathbb{R}$ and
   anchor $a \in \mathbb{R}$, the left-continuous cumulative interval mass
   `MeasureTheory.intervalCDF` ($f(x) = \mu_{\mathbb{R}}((a, x))$) and grafting map
   `MeasureTheory.measureGraft` ($g(x) = x + f(x)$), strict monotonicity on $\mathbb{R}$ and on
   $[a, \infty)$, constancy and isometric translation on open intervals disjoint from a measure
   support $L$, left and right interval-limit laws for finite measures, global continuity under
   `MeasureTheory.NullSingletonClass`, and bijectivity onto $(a, b + f(b))$ and $[a, b + f(b)]$ in
   the atomless case.
2. **Grafted Support Locus and Lebesgue Measure Conservation**: for $a, b \in \mathbb{R}$ and
   $L \subseteq \mathbb{R}$, the grafted locus `MeasureTheory.graftedSupport`
   ($\widehat{L} = (a, b + \mu_{\mathbb{R}}((a, b))) \setminus g((a, b) \setminus L)$), openness of
   the grafted gap union $g((a, b) \setminus L)$ when $\mu((a, b) \setminus L) = 0$ and $L$ is
   closed, exact conservation $\mathrm{Leb}(g((a, b) \setminus L)) = \max(b - a, 0)$ when
   $\mathrm{Leb}((a, b) \cap L) = 0$, the exact fat-Cantor mass formula
   $\mathrm{Leb}(\widehat{L}) = \mu((a, b))$, and empty interior of $\widehat{L}$ when $L$ has
   empty interior and $\mu$ is atomless.

## Main declarations

- `MeasureTheory.intervalCDF`, `MeasureTheory.measureGraft`, `MeasureTheory.graftedSupport`:
  cumulative interval mass, one-dimensional Stieltjes grafting map, and grafted support locus.
- `MeasureTheory.strictMono_measureGraft`, `MeasureTheory.strictMonoOn_measureGraft_Ici`,
  `MeasureTheory.tendsto_intervalCDF_nhdsLT`, `MeasureTheory.tendsto_intervalCDF_nhdsGT`,
  `MeasureTheory.continuous_intervalCDF`, `MeasureTheory.continuous_measureGraft`: monotonicity,
  one-sided limits, and atomless continuity.
- `MeasureTheory.intervalCDF_eq_of_Ioo_subset_compl`,
  `MeasureTheory.image_measureGraft_Ioo_disjoint`, `MeasureTheory.image_measureGraft_Ioo_eq`,
  `MeasureTheory.bijOn_measureGraft_Ioo_of_noAtoms`,
  `MeasureTheory.bijOn_measureGraft_Icc_of_noAtoms`: gap constancy, isometric gap-interval
  translation, and atomless interval bijections.
- `MeasureTheory.isOpen_image_measureGraft_sdiff`,
  `MeasureTheory.volume_image_measureGraft_sdiff`, `MeasureTheory.volume_graftedSupport`,
  `MeasureTheory.volume_real_graftedSupport`, `MeasureTheory.graftedSupport_eq_image_of_noAtoms`,
  `MeasureTheory.interior_graftedSupport_eq_empty`: openness of translated gap unions, Lebesgue
  measure conservation, fat-Cantor mass identity, and empty interior in the atomless case.
-/

@[expose] public section

section IntervalCDFAndGraft

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- Left-continuous cumulative interval mass $f_{\mu, a}(x) := \mu_{\mathbb{R}}((a, x))$ of a
measure $\mu$ on $\mathbb{R}$ anchored at $a \in \mathbb{R}$ (implemented via
`MeasureTheory.Measure.real`, evaluating to $0$ when $x \le a$ or $\mu((a, x)) = \infty$). -/
noncomputable def intervalCDF (μ : Measure ℝ) (a x : ℝ) : ℝ :=
  μ.real (Ioo a x)

/-- Pointwise evaluation formula for `MeasureTheory.intervalCDF`. -/
@[grind =]
lemma intervalCDF_apply (μ : Measure ℝ) (a x : ℝ) : intervalCDF μ a x = μ.real (Ioo a x) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.intervalCDF`. -/
lemma intervalCDF_def (μ : Measure ℝ) (a : ℝ) : intervalCDF μ a = fun x ↦ μ.real (Ioo a x) :=
  rfl

/-- The cumulative interval mass of the zero measure vanishes identically. -/
@[simp, grind =]
lemma intervalCDF_zero (a x : ℝ) : intervalCDF 0 a x = 0 := by
  simp [intervalCDF_apply]

/-- Nonnegative scalar homogeneity of `MeasureTheory.intervalCDF`. -/
@[simp, grind =]
lemma intervalCDF_smul (c : ℝ≥0) (μ : Measure ℝ) (a x : ℝ) :
    intervalCDF (c • μ) a x = c • intervalCDF μ a x := by
  simp [intervalCDF_apply, Measure.real, NNReal.smul_def]

/-- For $x \le a$, `MeasureTheory.intervalCDF` vanishes. -/
lemma intervalCDF_of_le (μ : Measure ℝ) {a x : ℝ} (hx : x ≤ a) : intervalCDF μ a x = 0 := by
  rw [intervalCDF_apply, Ioo_eq_empty (not_lt.mpr hx), measureReal_empty]

/-- At the anchor point $a$, `MeasureTheory.intervalCDF` vanishes: $f_{\mu, a}(a) = 0$. -/
@[simp, grind =]
lemma intervalCDF_self (μ : Measure ℝ) (a : ℝ) : intervalCDF μ a a = 0 :=
  intervalCDF_of_le μ le_rfl

/-- Nonnegativity of `MeasureTheory.intervalCDF`. -/
lemma intervalCDF_nonneg (μ : Measure ℝ) (a x : ℝ) : 0 ≤ intervalCDF μ a x :=
  measureReal_nonneg

/-- Monotonicity of `MeasureTheory.intervalCDF` in its right endpoint for finite measures. -/
lemma monotone_intervalCDF (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Monotone (intervalCDF μ a) :=
  fun _ _ hxy ↦ measureReal_mono (Ioo_subset_Ioo_right hxy)

/-- Interval additivity of `MeasureTheory.intervalCDF` across a point $y \in [a, z]$ with
$\mu(\{y\}) = 0$:
$\mu_{\mathbb{R}}((a, z)) = \mu_{\mathbb{R}}((a, y)) + \mu_{\mathbb{R}}((y, z))$. -/
lemma intervalCDF_add_intervalCDF (μ : Measure ℝ) [IsFiniteMeasure μ] {a y z : ℝ}
    (hay : a ≤ y) (hyz : y ≤ z) (hy0 : μ {y} = 0) :
    intervalCDF μ a y + intervalCDF μ y z = intervalCDF μ a z := by
  rcases eq_or_lt_of_le hay with rfl | hay'
  · rw [intervalCDF_self, zero_add]
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · rw [intervalCDF_self, add_zero]
    · have h_disj : Disjoint (Ioo a y) (Ioo y z) :=
        disjoint_left.mpr fun w hw1 hw2 ↦ (hw1.2.trans hw2.1).false
      have h_union : Ioo a z = (Ioo a y ∪ Ioo y z) ∪ {y} := by
        ext w
        simp only [mem_Ioo, mem_union, mem_singleton_iff]
        refine ⟨fun ⟨haw, hwz⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy w y with hwy | rfl | hyw
          · exact Or.inl (Or.inl ⟨haw, hwy⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hyw, hwz⟩)
        · rcases h with (⟨haw, hwy⟩ | ⟨hyw, hwz⟩) | rfl
          · exact ⟨haw, hwy.trans hyz'⟩
          · exact ⟨hay'.trans hyw, hwz⟩
          · exact ⟨hay', hyz'⟩
      have h_meas : μ (Ioo a z) = μ (Ioo a y ∪ Ioo y z) := by
        refine le_antisymm ?_ (measure_mono (h_union ▸ subset_union_left))
        calc
          μ (Ioo a z) = μ ((Ioo a y ∪ Ioo y z) ∪ {y}) := by rw [h_union]
          _ ≤ μ (Ioo a y ∪ Ioo y z) + μ {y} := measure_union_le _ _
          _ = μ (Ioo a y ∪ Ioo y z) := by rw [hy0, add_zero]
      rw [intervalCDF_apply, intervalCDF_apply, intervalCDF_apply, Measure.real, Measure.real,
        Measure.real, h_meas, measure_union h_disj isOpen_Ioo.measurableSet,
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]

/-- Subinterval subtraction formula for `MeasureTheory.intervalCDF` when $\mu(\{y\}) = 0$. -/
lemma intervalCDF_sub_intervalCDF (μ : Measure ℝ) [IsFiniteMeasure μ] {a y z : ℝ}
    (hay : a ≤ y) (hyz : y ≤ z) (hy0 : μ {y} = 0) :
    intervalCDF μ a z - intervalCDF μ a y = intervalCDF μ y z := by
  linarith [intervalCDF_add_intervalCDF μ hay hyz hy0]

/-- The one-dimensional Stieltjes measure-grafting map
$g_{\mu, a}(x) := x + \mu_{\mathbb{R}}((a, x))$
on $\mathbb{R}$ anchored at $a \in \mathbb{R}$. -/
noncomputable def measureGraft (μ : Measure ℝ) (a x : ℝ) : ℝ :=
  x + intervalCDF μ a x

/-- Pointwise evaluation formula for `MeasureTheory.measureGraft`. -/
@[grind =]
lemma measureGraft_apply (μ : Measure ℝ) (a x : ℝ) :
    measureGraft μ a x = x + intervalCDF μ a x :=
  rfl

/-- Definitional unfolding of `MeasureTheory.measureGraft`. -/
lemma measureGraft_def (μ : Measure ℝ) (a : ℝ) :
    measureGraft μ a = fun x ↦ x + intervalCDF μ a x :=
  rfl

/-- Grafting along the zero measure is the identity map on $\mathbb{R}$. -/
@[simp, grind =]
lemma measureGraft_zero (a x : ℝ) : measureGraft 0 a x = x := by
  simp [measureGraft_apply]

/-- For $x \le a$, `MeasureTheory.measureGraft` fixes $x$. -/
lemma measureGraft_of_le (μ : Measure ℝ) {a x : ℝ} (hx : x ≤ a) : measureGraft μ a x = x := by
  rw [measureGraft_apply, intervalCDF_of_le μ hx, add_zero]

/-- At the anchor point $a$, `MeasureTheory.measureGraft` fixes $a$: $g_{\mu, a}(a) = a$. -/
@[simp, grind =]
lemma measureGraft_self (μ : Measure ℝ) (a : ℝ) : measureGraft μ a a = a :=
  measureGraft_of_le μ le_rfl

/-- Every point $x \in \mathbb{R}$ satisfies $x \le g_{\mu, a}(x)$. -/
lemma le_measureGraft (μ : Measure ℝ) (a x : ℝ) : x ≤ measureGraft μ a x :=
  le_add_of_nonneg_right (intervalCDF_nonneg μ a x)

/-- Strict monotonicity of `MeasureTheory.measureGraft` on $\mathbb{R}$ for finite measures. -/
lemma strictMono_measureGraft (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    StrictMono (measureGraft μ a) :=
  fun _ _ hxy ↦ add_lt_add_of_lt_of_le hxy (monotone_intervalCDF μ a hxy.le)

/-- Strict monotonicity of `MeasureTheory.measureGraft` on $[a, \infty)$ for finite measures. -/
lemma strictMonoOn_measureGraft_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    StrictMonoOn (measureGraft μ a) (Ici a) :=
  (strictMono_measureGraft μ a).strictMonoOn _

/-- `MeasureTheory.measureGraft` maps $(a, b)$ into $(a, b + \mu_{\mathbb{R}}((a, b)))$. -/
lemma measureGraft_mem_Ioo (μ : Measure ℝ) [IsFiniteMeasure μ] {a b x : ℝ} (hx : x ∈ Ioo a b) :
    measureGraft μ a x ∈ Ioo a (b + intervalCDF μ a b) := by
  refine ⟨?_, strictMono_measureGraft μ a hx.2⟩
  simpa [measureGraft_self] using strictMono_measureGraft μ a hx.1

/-- `MeasureTheory.measureGraft` maps $[a, b]$ into $[a, b + \mu_{\mathbb{R}}((a, b))]$. -/
lemma measureGraft_mem_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] {a b x : ℝ} (hx : x ∈ Icc a b) :
    measureGraft μ a x ∈ Icc a (b + intervalCDF μ a b) := by
  refine ⟨?_, (strictMono_measureGraft μ a).monotone hx.2⟩
  simpa [measureGraft_self] using (strictMono_measureGraft μ a).monotone hx.1

private lemma inv_nat_add_one_antitone : Antitone (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) :=
  fun m n hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

private lemma tendsto_nhdsWithin_of_seq_dist {f : ℝ → ℝ} {s : Set ℝ} {x c : ℝ}
    {u : ℕ → ℝ} (hseq : Tendsto (fun n : ℕ ↦ f (u n)) atTop (𝓝 c))
    (hbound : ∀ N : ℕ, ∀ y ∈ s, dist y x < ((N : ℝ) + 1)⁻¹ →
      dist (f y) c ≤ dist (f (u N)) c) :
    Tendsto f (𝓝[s] x) (𝓝 c) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
  exact ⟨((N : ℝ) + 1)⁻¹, by positivity, fun y hy hdist ↦
    (hbound N y hy hdist).trans_lt (hN N le_rfl)⟩

/-- For a finite measure $\mu$ on $\mathbb{R}$, the interval cumulative mass
$x \mapsto \mu_{\mathbb{R}}((a, x))$ is left-continuous at every $x \in \mathbb{R}$. -/
theorem tendsto_intervalCDF_nhdsLT (μ : Measure ℝ) [IsFiniteMeasure μ] (a x : ℝ) :
    Tendsto (intervalCDF μ a) (𝓝[<] x) (𝓝 (intervalCDF μ a x)) := by
  by_cases hax : a < x
  · have h_union : (⋃ n : ℕ, Ioo a (x - ((n : ℝ) + 1)⁻¹)) = Ioo a x := by
      ext z
      simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨n, haz, hzn⟩ ↦ ⟨haz, hzn.trans (sub_lt_self x (by positivity))⟩,
        fun ⟨haz, hzx⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hzx)
      rw [one_div] at hn
      exact ⟨n, haz, by linarith⟩
    have h_mono : Monotone (fun n : ℕ ↦ Ioo a (x - ((n : ℝ) + 1)⁻¹)) :=
      fun _ _ hmn ↦ Ioo_subset_Ioo_right (sub_le_sub_left (inv_nat_add_one_antitone hmn) x)
    have h_seq : Tendsto (fun n : ℕ ↦ intervalCDF μ a (x - ((n : ℝ) + 1)⁻¹)) atTop
        (𝓝 (intervalCDF μ a x)) := by
      have h_m := tendsto_measure_iUnion_atTop (μ := μ) h_mono
      rw [h_union] at h_m
      exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h_m
    refine tendsto_nhdsWithin_of_seq_dist h_seq fun N y hy hdist ↦ ?_
    have hyx : y < x := hy
    have h_Ny : x - ((N : ℝ) + 1)⁻¹ < y := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)] at hdist
      linarith
    have hle1 := monotone_intervalCDF μ a h_Ny.le
    have hle2 := monotone_intervalCDF μ a hyx.le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle2),
      Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle1.trans hle2))]
    linarith
  · have hxa : x ≤ a := not_lt.mp hax
    rw [intervalCDF_of_le μ hxa]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (intervalCDF_of_le μ (hy.le.trans hxa)).symm

/-- Strict left-neighborhood continuity of `MeasureTheory.intervalCDF`. -/
lemma continuousWithinAt_Iio_intervalCDF (μ : Measure ℝ) [IsFiniteMeasure μ] (a x : ℝ) :
    ContinuousWithinAt (intervalCDF μ a) (Iio x) x :=
  tendsto_intervalCDF_nhdsLT μ a x

/-- Closed left-ray continuity of `MeasureTheory.intervalCDF`. -/
lemma continuousWithinAt_Iic_intervalCDF (μ : Measure ℝ) [IsFiniteMeasure μ] (a x : ℝ) :
    ContinuousWithinAt (intervalCDF μ a) (Iic x) x :=
  continuousWithinAt_Iio_iff_Iic.mp (tendsto_intervalCDF_nhdsLT μ a x)

/-- For a finite measure $\mu$ on $\mathbb{R}$, the right limit of `MeasureTheory.intervalCDF` at
$x \in \mathbb{R}$ equals $\mu_{\mathbb{R}}((a, x])$. -/
theorem tendsto_intervalCDF_nhdsGT (μ : Measure ℝ) [IsFiniteMeasure μ] (a x : ℝ) :
    Tendsto (intervalCDF μ a) (𝓝[>] x) (𝓝 (μ.real (Ioc a x))) := by
  have h_inter : (⋂ n : ℕ, Ioo a (x + ((n : ℝ) + 1)⁻¹)) = Ioc a x := by
    ext z
    simp only [mem_iInter, mem_Ioo, mem_Ioc]
    refine ⟨fun h ↦ ⟨(h 0).1, le_of_not_gt fun hxz ↦ ?_⟩,
      fun ⟨haz, hzx⟩ n ↦ ⟨haz, hzx.trans_lt (lt_add_of_pos_right x (by positivity))⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxz)
    rw [one_div] at hn
    linarith [(h n).2]
  have h_anti : Antitone (fun n : ℕ ↦ Ioo a (x + ((n : ℝ) + 1)⁻¹)) :=
    fun _ _ hmn ↦ Ioo_subset_Ioo_right (add_le_add_right (inv_nat_add_one_antitone hmn) x)
  have h_seq : Tendsto (fun n : ℕ ↦ intervalCDF μ a (x + ((n : ℝ) + 1)⁻¹)) atTop
      (𝓝 (μ.real (Ioc a x))) := by
    have h_m := tendsto_measure_iInter_atTop (μ := μ)
      (fun _ ↦ isOpen_Ioo.measurableSet.nullMeasurableSet) h_anti ⟨0, measure_ne_top μ _⟩
    rw [h_inter] at h_m
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h_m
  refine tendsto_nhdsWithin_of_seq_dist h_seq fun N y hy hdist ↦ ?_
  have hxy : x < y := hy
  have hy_N : y < x + ((N : ℝ) + 1)⁻¹ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)] at hdist
    linarith
  have hle1 : μ.real (Ioc a x) ≤ intervalCDF μ a y :=
    measureReal_mono (Ioc_subset_Ioo_right hxy)
  have hle2 := monotone_intervalCDF μ a hy_N.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1),
    Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle1.trans hle2))]
  linarith

/-- Right-limit continuity of `MeasureTheory.intervalCDF` at points $x$ with $\mu(\{x\}) = 0$. -/
lemma tendsto_intervalCDF_nhdsGT_of_measure_singleton_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a x : ℝ} (hx0 : μ {x} = 0) :
    Tendsto (intervalCDF μ a) (𝓝[>] x) (𝓝 (intervalCDF μ a x)) := by
  have h_ioc : μ.real (Ioc a x) = intervalCDF μ a x := by
    rw [intervalCDF_apply, Measure.real, Measure.real, measure_congr (Ioo_ae_eq_Ioc' hx0)]
  simpa only [h_ioc] using tendsto_intervalCDF_nhdsGT μ a x

/-- Pointwise continuity of `MeasureTheory.intervalCDF` at $x$ when $\mu(\{x\}) = 0$. -/
lemma continuousAt_intervalCDF_of_measure_singleton_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a x : ℝ} (hx0 : μ {x} = 0) :
    ContinuousAt (intervalCDF μ a) x :=
  continuousAt_iff_continuous_left'_right'.mpr
    ⟨tendsto_intervalCDF_nhdsLT μ a x,
      tendsto_intervalCDF_nhdsGT_of_measure_singleton_zero μ hx0⟩

/-- For any finite atomless measure $\mu$ on $\mathbb{R}$, `MeasureTheory.intervalCDF` is globally
continuous in its right endpoint on $\mathbb{R}$. -/
theorem continuous_intervalCDF (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (a : ℝ) : Continuous (intervalCDF μ a) :=
  continuous_iff_continuousAt.mpr fun x ↦
    continuousAt_intervalCDF_of_measure_singleton_zero μ (measure_singleton x)

/-- For any finite atomless measure $\mu$ on $\mathbb{R}$, `MeasureTheory.measureGraft` is globally
continuous on $\mathbb{R}$. -/
theorem continuous_measureGraft (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (a : ℝ) : Continuous (measureGraft μ a) :=
  continuous_id.add (continuous_intervalCDF μ a)

/-- Constancy of `MeasureTheory.intervalCDF` across an interval $[u, v]$ whose interior has
$\mu$-measure zero (assuming $\mu(\{u\}) = 0$ when $a < u < x$). -/
lemma intervalCDF_eq_of_measure_Ioo_zero (μ : Measure ℝ)
    {a u v x : ℝ} (hau : a ≤ u) (hx : x ∈ Icc u v) (huv : μ (Ioo u v) = 0)
    (hu0 : u < x → a < u → μ {u} = 0) :
    intervalCDF μ a x = intervalCDF μ a u := by
  rcases eq_or_lt_of_le hx.1 with rfl | hux
  · rfl
  · rcases eq_or_lt_of_le hau with rfl | hau'
    · have h0 : μ (Ioo a x) = 0 := measure_mono_null (Ioo_subset_Ioo_right hx.2) huv
      simp [intervalCDF_apply, Measure.real, h0]
    · have h_sub : Ioo a x ⊆ Ioo a u ∪ {u} ∪ Ioo u v := by
        intro z ⟨haz, hzx⟩
        rcases lt_trichotomy z u with hzu | rfl | huz
        · exact Or.inl (Or.inl ⟨haz, hzu⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨huz, hzx.trans_le hx.2⟩
      have h_le : μ (Ioo a x) ≤ μ (Ioo a u) := by
        calc
          μ (Ioo a x) ≤ μ (Ioo a u ∪ {u} ∪ Ioo u v) := measure_mono h_sub
          _ ≤ μ (Ioo a u ∪ {u}) + μ (Ioo u v) := measure_union_le _ _
          _ ≤ μ (Ioo a u) + μ {u} + μ (Ioo u v) := by gcongr; exact measure_union_le _ _
          _ = μ (Ioo a u) := by simp [hu0 hux hau', huv]
      have h_eq : μ (Ioo a x) = μ (Ioo a u) :=
        le_antisymm h_le (measure_mono (Ioo_subset_Ioo_right hux.le))
      simp [intervalCDF_apply, Measure.real, h_eq]

/-- On any open gap interval $(u, v) \subseteq (a, b)$ disjoint from a set $L$ outside which $\mu$
vanishes on $(a, b)$, `MeasureTheory.intervalCDF` anchored at $a$ is constant on $(u, v]$. -/
theorem intervalCDF_eq_of_Ioo_subset_compl (μ : Measure ℝ)
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv_sub : Ioo u v ⊆ Ioo a b \ L) {x y : ℝ}
    (hx : x ∈ Ioc u v) (hy : y ∈ Ioc u v) :
    intervalCDF μ a x = intervalCDF μ a y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · have hx_uv : x ∈ Ioo u v := ⟨hx.1, hlt.trans_le hy.2⟩
    have hax : a ≤ x := (huv_sub hx_uv).1.1.le
    have hxv0 : μ (Ioo x v) = 0 :=
      measure_mono_null ((Ioo_subset_Ioo_left hx.1.le).trans huv_sub) hμL
    have hx0 : μ {x} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr (huv_sub hx_uv)) hμL
    exact (intervalCDF_eq_of_measure_Ioo_zero μ hax ⟨hxy, hy.2⟩ hxv0 fun _ _ ↦ hx0).symm

/-- On any open gap interval $(u, v) \subseteq (a, b) \setminus L$, `MeasureTheory.measureGraft`
translates $(u, v)$ isometrically onto
$(u + \mu_{\mathbb{R}}((a, v)), v + \mu_{\mathbb{R}}((a, v)))$. -/
theorem image_measureGraft_Ioo_disjoint (μ : Measure ℝ)
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) :
    measureGraft μ a '' Ioo u v = Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v) := by
  have h_eq : ∀ x ∈ Ioo u v, measureGraft μ a x = x + intervalCDF μ a v := fun x hx ↦ by
    rw [measureGraft_apply, intervalCDF_eq_of_Ioo_subset_compl μ hμL huv_sub
      (Ioo_subset_Ioc_self hx) (right_mem_Ioc.mpr huv)]
  rw [image_congr h_eq]
  ext y
  simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨x, ⟨hux, hxv⟩, hx_eq⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hy1, hy2⟩ ↦ ⟨y - intervalCDF μ a v, ⟨by linarith, by linarith⟩, sub_add_cancel _ _⟩⟩

/-- When $\mu(\{u\}) = 0$, `MeasureTheory.measureGraft` translates any open gap
$(u, v) \subseteq (a, b) \setminus L$ onto $(u + f(u), v + f(u))$. -/
theorem image_measureGraft_Ioo_eq (μ : Measure ℝ)
    {a b : ℝ} {L : Set ℝ} (hμL : μ (Ioo a b \ L) = 0)
    {u v : ℝ} (huv : u < v) (huv_sub : Ioo u v ⊆ Ioo a b \ L) (hu0 : μ {u} = 0) :
    measureGraft μ a '' Ioo u v = Ioo (u + intervalCDF μ a u) (v + intervalCDF μ a u) := by
  have hau : a ≤ u := ((Ioo_subset_Ioo_iff huv).mp (huv_sub.trans sdiff_subset)).1
  have hvu : intervalCDF μ a v = intervalCDF μ a u :=
    intervalCDF_eq_of_measure_Ioo_zero μ hau ⟨huv.le, le_rfl⟩
      (measure_mono_null huv_sub hμL) fun _ _ ↦ hu0
  rw [image_measureGraft_Ioo_disjoint μ hμL huv huv_sub, hvu]

/-- For a finite atomless measure $\mu$ on $\mathbb{R}$ and $a < b$, `MeasureTheory.measureGraft`
maps $(a, b)$ onto $(a, b + \mu_{\mathbb{R}}((a, b)))$. -/
theorem image_measureGraft_Ioo_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a < b) :
    measureGraft μ a '' Ioo a b = Ioo a (b + intervalCDF μ a b) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx ↦ measureGraft_mem_Ioo μ hx) fun y hy ↦ ?_
  have hy_mem : y ∈ Icc (measureGraft μ a a) (measureGraft μ a b) := by
    simpa [measureGraft_self, measureGraft_apply] using Ioo_subset_Icc_self hy
  obtain ⟨x, hx_icc, rfl⟩ :=
    intermediate_value_Icc hab.le (continuous_measureGraft μ a).continuousOn hy_mem
  refine ⟨x, ⟨lt_of_le_of_ne hx_icc.1 fun hax ↦ ?_, lt_of_le_of_ne hx_icc.2 fun hxb ↦ ?_⟩, rfl⟩
  · rw [← hax, measureGraft_self] at hy
    exact hy.1.false
  · rw [hxb, measureGraft_apply] at hy
    exact hy.2.false

/-- For a finite atomless measure $\mu$ on $\mathbb{R}$ and $a < b$, `MeasureTheory.measureGraft`
restricts to a bijection from $(a, b)$ onto $(a, b + \mu_{\mathbb{R}}((a, b)))$. -/
theorem bijOn_measureGraft_Ioo_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a < b) :
    BijOn (measureGraft μ a) (Ioo a b) (Ioo a (b + intervalCDF μ a b)) :=
  ⟨fun _ hx ↦ measureGraft_mem_Ioo μ hx,
    (strictMono_measureGraft μ a).injective.injOn,
    (image_measureGraft_Ioo_of_noAtoms μ hab).ge⟩

/-- For a finite atomless measure $\mu$ on $\mathbb{R}$ and $a \le b$, `MeasureTheory.measureGraft`
maps $[a, b]$ onto $[a, b + \mu_{\mathbb{R}}((a, b))]$. -/
theorem image_measureGraft_Icc_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a ≤ b) :
    measureGraft μ a '' Icc a b = Icc a (b + intervalCDF μ a b) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx ↦ measureGraft_mem_Icc μ hx) fun y hy ↦ ?_
  have hy_mem : y ∈ Icc (measureGraft μ a a) (measureGraft μ a b) := by
    simpa [measureGraft_self, measureGraft_apply] using hy
  exact intermediate_value_Icc hab (continuous_measureGraft μ a).continuousOn hy_mem

/-- For a finite atomless measure $\mu$ on $\mathbb{R}$ and $a \le b$, `MeasureTheory.measureGraft`
restricts to a bijection from $[a, b]$ onto $[a, b + \mu_{\mathbb{R}}((a, b))]$. -/
theorem bijOn_measureGraft_Icc_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a ≤ b) :
    BijOn (measureGraft μ a) (Icc a b) (Icc a (b + intervalCDF μ a b)) :=
  ⟨fun _ hx ↦ measureGraft_mem_Icc μ hx,
    (strictMono_measureGraft μ a).injective.injOn,
    (image_measureGraft_Icc_of_noAtoms μ hab).ge⟩

end MeasureTheory

end IntervalCDFAndGraft

section GraftedSupport

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private lemma open_bdd_ordConnected_eq_Ioo {U : Set ℝ} (hU : IsOpen U) (hBelow : BddBelow U)
    (hAbove : BddAbove U) [OrdConnected U] (hne : U.Nonempty) :
    U = Ioo (sInf U) (sSup U) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨h1, h2⟩ ↦ ?_)
  · obtain ⟨l, u, ⟨hlx, hxu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    have hmid1 : (l + x) / 2 ∈ U := hlu ⟨by linarith, by linarith⟩
    have hmid2 : (x + u) / 2 ∈ U := hlu ⟨by linarith, by linarith⟩
    exact ⟨(csInf_le hBelow hmid1).trans_lt (by linarith),
      (by linarith : x < (x + u) / 2).trans_le (le_csSup hAbove hmid2)⟩
  · obtain ⟨y, hyU, hyx⟩ := exists_lt_of_csInf_lt hne h1
    obtain ⟨z, hzU, hxz⟩ := exists_lt_of_lt_csSup hne h2
    exact OrdConnected.out' hyU hzU ⟨hyx.le, hxz.le⟩

/-- The grafted support (or fat-Cantor locus)
$\widehat{L} \subseteq (a, b + \mu_{\mathbb{R}}((a, b)))$
associated to a measure $\mu$ on $\mathbb{R}$, endpoints $a, b \in \mathbb{R}$, and subset
$L \subseteq \mathbb{R}$, defined as the complement in $(a, b + \mu_{\mathbb{R}}((a, b)))$ of the
grafted open-gap union $g_{\mu, a}((a, b) \setminus L)$. -/
noncomputable def graftedSupport (μ : Measure ℝ) (a b : ℝ) (L : Set ℝ) : Set ℝ :=
  Ioo a (b + intervalCDF μ a b) \ measureGraft μ a '' (Ioo a b \ L)

/-- Membership characterization for `MeasureTheory.graftedSupport`. -/
@[simp, grind =]
lemma mem_graftedSupport_iff {μ : Measure ℝ} {a b : ℝ} {L : Set ℝ} {y : ℝ} :
    y ∈ graftedSupport μ a b L ↔
      y ∈ Ioo a (b + intervalCDF μ a b) ∧ y ∉ measureGraft μ a '' (Ioo a b \ L) :=
  Iff.rfl

/-- Definitional unfolding of `MeasureTheory.graftedSupport`. -/
lemma graftedSupport_def (μ : Measure ℝ) (a b : ℝ) (L : Set ℝ) :
    graftedSupport μ a b L = Ioo a (b + intervalCDF μ a b) \ measureGraft μ a '' (Ioo a b \ L) :=
  rfl

/-- Inclusion of `MeasureTheory.graftedSupport` in $(a, b + \mu_{\mathbb{R}}((a, b)))$. -/
lemma graftedSupport_subset_Ioo (μ : Measure ℝ) (a b : ℝ) (L : Set ℝ) :
    graftedSupport μ a b L ⊆ Ioo a (b + intervalCDF μ a b) :=
  sdiff_subset

/-- Degenerate-interval emptiness of `MeasureTheory.graftedSupport` when $b \le a$. -/
lemma graftedSupport_of_ge (μ : Measure ℝ) {a b : ℝ} (hab : b ≤ a) (L : Set ℝ) :
    graftedSupport μ a b L = ∅ := by
  rw [graftedSupport_def, intervalCDF_of_le μ hab, add_zero, Ioo_eq_empty (not_lt.mpr hab),
    empty_sdiff]

private lemma isOpen_ordConnectedComponent_of_isOpen {S : Set ℝ} (hS : IsOpen S) {x : ℝ} :
    IsOpen (ordConnectedComponent S x) :=
  isOpen_iff_mem_nhds.mpr fun z hz ↦ by
    have h_eq : ordConnectedComponent S z = ordConnectedComponent S x :=
      (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hz)).symm
    rw [← h_eq, ordConnectedComponent_mem_nhds]
    exact hS.mem_nhds (ordConnectedComponent_subset hz)

private lemma isOpen_and_volume_image_ordConnectedComponent (μ : Measure ℝ)
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0) {x : ℝ}
    (hx : x ∈ Ioo a b \ L) :
    IsOpen (measureGraft μ a '' ordConnectedComponent (Ioo a b \ L) x) ∧
      volume (measureGraft μ a '' ordConnectedComponent (Ioo a b \ L) x) =
        volume (ordConnectedComponent (Ioo a b \ L) x) := by
  set U := ordConnectedComponent (Ioo a b \ L) x
  have hU_sub : U ⊆ Ioo a b \ L := ordConnectedComponent_subset
  have hU_ioo : U ⊆ Ioo a b := hU_sub.trans sdiff_subset
  have hU_open : IsOpen U := isOpen_ordConnectedComponent_of_isOpen (isOpen_Ioo.sdiff hL)
  have hU_ne : U.Nonempty := nonempty_ordConnectedComponent.mpr hx
  have hU_eq : U = Ioo (sInf U) (sSup U) :=
    open_bdd_ordConnected_eq_Ioo hU_open (bddBelow_Ioo.mono hU_ioo) (bddAbove_Ioo.mono hU_ioo) hU_ne
  obtain ⟨z₀, hz₀⟩ := hU_ne
  rw [hU_eq] at hz₀
  have hlt : sInf U < sSup U := hz₀.1.trans hz₀.2
  have h_sub' : Ioo (sInf U) (sSup U) ⊆ Ioo a b \ L := hU_eq ▸ hU_sub
  set u := sInf U
  set v := sSup U
  have himg : measureGraft μ a '' U =
      Ioo (u + intervalCDF μ a v) (v + intervalCDF μ a v) := by
    nth_rw 1 [hU_eq]
    exact image_measureGraft_Ioo_disjoint μ hμL hlt h_sub'
  refine ⟨himg ▸ isOpen_Ioo, ?_⟩
  rw [himg, hU_eq, Real.volume_Ioo, Real.volume_Ioo]
  congr 1
  ring

/-- When $L \subseteq \mathbb{R}$ is closed and $\mu((a, b) \setminus L) = 0$, the grafted gap
union $g_{\mu, a}((a, b) \setminus L)$ is open in $\mathbb{R}$. -/
theorem isOpen_image_measureGraft_sdiff (μ : Measure ℝ)
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0) :
    IsOpen (measureGraft μ a '' (Ioo a b \ L)) := by
  have h_decomp : Ioo a b \ L = ⋃ x ∈ Ioo a b \ L, ordConnectedComponent (Ioo a b \ L) x :=
    Subset.antisymm (fun x hx ↦ mem_biUnion hx (self_mem_ordConnectedComponent.mpr hx))
      (iUnion₂_subset fun _ _ ↦ ordConnectedComponent_subset)
  rw [h_decomp, image_iUnion₂]
  exact isOpen_biUnion fun x hx ↦
    (isOpen_and_volume_image_ordConnectedComponent μ hL hμL hx).1

/-- Borel measurability of `MeasureTheory.graftedSupport` when $L$ is closed and
$\mu((a, b) \setminus L) = 0$. -/
lemma measurableSet_graftedSupport (μ : Measure ℝ)
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0) :
    MeasurableSet (graftedSupport μ a b L) :=
  isOpen_Ioo.measurableSet.diff (isOpen_image_measureGraft_sdiff μ hL hμL).measurableSet

/-- When $L \subseteq \mathbb{R}$ is closed and $\mu((a, b) \setminus L) = 0$, the grafted locus
$\widehat{L}$ is relatively closed in $(a, b + \mu_{\mathbb{R}}((a, b)))$. -/
theorem closure_graftedSupport_inter_Ioo (μ : Measure ℝ)
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0) :
    closure (graftedSupport μ a b L) ∩ Ioo a (b + intervalCDF μ a b) =
      graftedSupport μ a b L := by
  refine Subset.antisymm (fun y ⟨hy_cl, hy_ioo⟩ ↦ ⟨hy_ioo, fun hy_img ↦ ?_⟩)
    (fun y hy ↦ ⟨subset_closure hy, hy.1⟩)
  have h_open := isOpen_image_measureGraft_sdiff μ hL hμL
  obtain ⟨z, hz_mem, hz_gs⟩ := mem_closure_iff.mp hy_cl _ h_open hy_img
  exact hz_gs.2 hz_mem

/-- When $L \subseteq \mathbb{R}$ is closed, $\mu((a, b) \setminus L) = 0$, and
$\mathrm{Leb}((a, b) \cap L) = 0$, the grafted gap union has Lebesgue measure $\max(b - a, 0)$
(represented in $[0, \infty]$ as `ENNReal.ofReal (b - a)`). -/
theorem volume_image_measureGraft_sdiff (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} {L : Set ℝ} (hL : IsClosed L) (hμL : μ (Ioo a b \ L) = 0)
    (hvolL : volume (Ioo a b ∩ L) = 0) :
    volume (measureGraft μ a '' (Ioo a b \ L)) = ENNReal.ofReal (b - a) := by
  set S := Ioo a b \ L
  set A := ordConnectedSection S
  have hA_sub : A ⊆ S := ordConnectedSection_subset
  have h_union : S = ⋃ x ∈ A, ordConnectedComponent S x := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun _ _ ↦ ordConnectedComponent_subset)
    exact mem_biUnion ⟨⟨z, hz⟩, rfl⟩ (mem_ordConnectedComponent_ordConnectedProj S ⟨z, hz⟩)
  have h_disj : A.PairwiseDisjoint (ordConnectedComponent S) := by
    intro x hx y hy hxy
    rw [Function.onFun, disjoint_iff_forall_ne]
    rintro u hu v hv rfl
    exact hxy (eq_of_mem_ordConnectedSection_of_uIcc_subset hx hy
      (mem_ordConnectedComponent.mp (mem_ordConnectedComponent_trans hu
        (mem_ordConnectedComponent_comm.mp hv))))
  have h_open_comp : ∀ x ∈ A, IsOpen (ordConnectedComponent S x) := fun _ _ ↦
    isOpen_ordConnectedComponent_of_isOpen (isOpen_Ioo.sdiff hL)
  have hA_count : A.Countable := h_disj.countable_of_isOpen h_open_comp fun x hx ↦
    nonempty_ordConnectedComponent.mpr (hA_sub hx)
  have h_disj_img : A.PairwiseDisjoint (fun x ↦ measureGraft μ a '' ordConnectedComponent S x) := by
    intro x hx y hy hxy
    rw [Function.onFun, disjoint_iff_forall_ne]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact disjoint_iff_forall_ne.mp (h_disj hx hy hxy) hu hv
      ((strictMono_measureGraft μ a).injective huv)
  have h_meas_img : ∀ x ∈ A, MeasurableSet (measureGraft μ a '' ordConnectedComponent S x) :=
    fun x hx ↦ (isOpen_and_volume_image_ordConnectedComponent μ hL hμL (hA_sub hx)).1.measurableSet
  have h_meas_comp : ∀ x ∈ A, MeasurableSet (ordConnectedComponent S x) :=
    fun x hx ↦ (h_open_comp x hx).measurableSet
  have h_img_union : measureGraft μ a '' S =
      ⋃ x ∈ A, measureGraft μ a '' ordConnectedComponent S x := by
    nth_rw 1 [h_union]
    rw [image_iUnion₂]
  calc
    volume (measureGraft μ a '' S)
      = volume (⋃ x ∈ A, measureGraft μ a '' ordConnectedComponent S x) := by rw [h_img_union]
    _ = ∑' p : A, volume (measureGraft μ a '' ordConnectedComponent S p.1) :=
          measure_biUnion hA_count h_disj_img h_meas_img
    _ = ∑' p : A, volume (ordConnectedComponent S p.1) :=
          tsum_congr fun p ↦ (isOpen_and_volume_image_ordConnectedComponent μ hL hμL (hA_sub p.2)).2
    _ = volume (⋃ x ∈ A, ordConnectedComponent S x) :=
          (measure_biUnion hA_count h_disj h_meas_comp).symm
    _ = volume S := by rw [← h_union]
    _ = ENNReal.ofReal (b - a) := by
          have h_add := measure_inter_add_sdiff (μ := volume) (Ioo a b) hL.measurableSet
          rw [hvolL, zero_add, Real.volume_Ioo] at h_add
          exact h_add

/-- Exact $[0, \infty]$-valued Lebesgue measure identity for the grafted fat-Cantor locus: when
$a \le b$, $L \subseteq \mathbb{R}$ is closed, $\mu((a, b) \setminus L) = 0$, and
$\mathrm{Leb}((a, b) \cap L) = 0$, we have $\mathrm{Leb}(\widehat{L}) = \mu((a, b))$. -/
theorem volume_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L)
    (hμL : μ (Ioo a b \ L) = 0) (hvolL : volume (Ioo a b ∩ L) = 0) :
    volume (graftedSupport μ a b L) = μ (Ioo a b) := by
  have h_sub : measureGraft μ a '' (Ioo a b \ L) ⊆ Ioo a (b + intervalCDF μ a b) :=
    image_subset_iff.mpr fun x hx ↦ measureGraft_mem_Ioo μ hx.1
  have h_meas : MeasurableSet (measureGraft μ a '' (Ioo a b \ L)) :=
    (isOpen_image_measureGraft_sdiff μ hL hμL).measurableSet
  have h_vol := volume_image_measureGraft_sdiff μ hL hμL hvolL
  have h_fin : volume (measureGraft μ a '' (Ioo a b \ L)) ≠ ⊤ := h_vol ▸ ENNReal.ofReal_ne_top
  rw [graftedSupport_def, measure_sdiff h_sub h_meas.nullMeasurableSet h_fin, h_vol,
    Real.volume_Ioo]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hf : 0 ≤ intervalCDF μ a b := intervalCDF_nonneg μ a b
  have h_eq : b + intervalCDF μ a b - a = (b - a) + intervalCDF μ a b := by ring
  rw [h_eq, ENNReal.ofReal_add hba hf, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top,
    intervalCDF_apply, ofReal_measureReal]

/-- Real-valued Lebesgue measure identity $\mathrm{Leb}_{\mathbb{R}}(\widehat{L}) =
\mu_{\mathbb{R}}((a, b))$ for $a \le b$. -/
theorem volume_real_graftedSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) {L : Set ℝ} (hL : IsClosed L)
    (hμL : μ (Ioo a b \ L) = 0) (hvolL : volume (Ioo a b ∩ L) = 0) :
    volume.real (graftedSupport μ a b L) = μ.real (Ioo a b) := by
  simp only [Measure.real, volume_graftedSupport μ hab hL hμL hvolL]

/-- When $\mu$ is atomless and $a < b$, the grafted locus $\widehat{L}$ coincides directly with
the grafted image $g_{\mu, a}((a, b) \cap L)$ under `MeasureTheory.measureGraft`. -/
theorem graftedSupport_eq_image_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a < b) (L : Set ℝ) :
    graftedSupport μ a b L = measureGraft μ a '' (Ioo a b ∩ L) := by
  rw [graftedSupport_def, ← image_measureGraft_Ioo_of_noAtoms μ hab,
    ← image_sdiff (strictMono_measureGraft μ a).injective]
  congr 1
  ext x
  simp only [Set.mem_sdiff, mem_Ioo, mem_inter_iff]
  tauto

/-- When $\mu$ is atomless, $a < b$, and $L \subseteq \mathbb{R}$ has empty interior, the
fat-Cantor locus $\widehat{L}$ also has empty interior. -/
theorem interior_graftedSupport_eq_empty (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (hab : a < b) {L : Set ℝ} (hint : interior L = ∅) :
    interior (graftedSupport μ a b L) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨l, u, ⟨hly, hyu⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hy)
  have hy_ioo : y ∈ Ioo a (b + intervalCDF μ a b) :=
    graftedSupport_subset_Ioo μ a b L (interior_subset hy)
  rw [← image_measureGraft_Ioo_of_noAtoms μ hab] at hy_ioo
  obtain ⟨x, hx_ab, rfl⟩ := hy_ioo
  have hpre : Ioo a b ∩ (measureGraft μ a ⁻¹' Ioo l u) ⊆ L := by
    intro z ⟨_, hz_lu⟩
    have hz_gs : measureGraft μ a z ∈ graftedSupport μ a b L := hlu hz_lu
    rw [graftedSupport_eq_image_of_noAtoms μ hab L] at hz_gs
    obtain ⟨w, hw, hwz⟩ := hz_gs
    exact ((strictMono_measureGraft μ a).injective hwz) ▸ hw.2
  have hopen_pre : IsOpen (Ioo a b ∩ (measureGraft μ a ⁻¹' Ioo l u)) :=
    isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_measureGraft μ a))
  have hx_int : x ∈ interior L := interior_maximal hpre hopen_pre ⟨hx_ab, hly, hyu⟩
  rw [hint] at hx_int
  exact hx_int

end MeasureTheory

end GraftedSupport
