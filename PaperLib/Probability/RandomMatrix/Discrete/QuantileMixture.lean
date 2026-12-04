module

public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Three-Point Quantile Mixtures for Anti-Concentrated Real Laws

This module establishes the quantile-mixture reduction for real random variables and independent
random matrices with bounded maximum point mass (`MeasureTheory.maxPointMass`,
`ProbabilityTheory.IsIndepBoundedMatrix`) without moment, boundedness, or identical-distribution
assumptions. Every Borel probability measure $\mu$ on $\mathbb{R}$ satisfying $|\mu|_\infty \le p_0
< 1$ admits a separated quantile pair $s < t$ with $\mu((-\infty, s]) \ge \alpha_0$ and
$\mu([t, \infty)) \ge \alpha_0$ at $\alpha_0 = (1 - p_0) / 4$, decomposing $\mu$ as the pushforward
of a product law paired with the canonical three-point index distribution
`ProbabilityTheory.threePointLaw`. Applying Fubini's theorem over the $n^2$ matrix coordinates
reduces upper bounds on $\mathbb{P}(\det M = 0)$ for any `IsIndepBoundedMatrix P M p` ($p \le p_0$)
to uniform upper bounds on finite three-point matrix ensembles with strictly positive step sizes.

## Main declarations

- `ProbabilityTheory.threePointLaw`, `ProbabilityTheory.threePointLaw_def`,
  `ProbabilityTheory.isProbabilityMeasure_threePointLaw`: canonical three-point probability measure
  $(1 - 2 \alpha) \delta_0 + \alpha \delta_1 + \alpha \delta_2$ on `Fin 3` for $0 \le \alpha$ and
  $2 \alpha \le 1$.
- `ProbabilityTheory.threePointCubeMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_threePointCubeMeasure`,
  `ProbabilityTheory.iIndepFun_eval_threePointCubeMeasure`,
  `ProbabilityTheory.threePointCubeMeasure_real_apply_eq_sum`: product measure of `threePointLaw`
  over a finite index type $\iota$ and finite-sum evaluation formula.
- `ProbabilityTheory.threePointEval`, `ProbabilityTheory.maxPointMassRV_threePointEval_le`:
  three-point evaluation map sending $(0, 1, 2) \mapsto (z, a, b)$ and uniform point-mass bound
  $1 - \alpha$ whenever $a \ne b$.
- `ProbabilityTheory.exists_quantile_split_of_maxPointMass_le`: existence of separated thresholds
  $s < t$ in $\mathbb{R}$ with $\mu_{\mathbb{R}}((-\infty, s]) \ge (1 - p_0) / 4$ and
  $\mu_{\mathbb{R}}([t, \infty)) \ge (1 - p_0) / 4$ whenever $|\mu|_\infty \le p_0 < 1$.
- `ProbabilityTheory.exists_threePointEval_mixture_of_maxPointMass_le`: representation of any Borel
  probability measure $\mu$ on $\mathbb{R}$ with $|\mu|_\infty \le p_0 < 1$ as the pushforward of a
  product law coupled with `threePointLaw ((1 - p₀) / 4)` along clamped evaluations satisfying
  $a < b$ pointwise.
- `ProbabilityTheory.IsIndepBoundedMatrix.measureReal_det_eq_zero_le_of_threePointCube`: Fubini
  reduction of $\mathbb{P}(\det M = 0) \le B$ for `IsIndepBoundedMatrix P M p` ($p \le p_0 < 1$) to
  the corresponding determinant-vanishing bound on `threePointCubeMeasure (Fin n × Fin n) ((1 - p₀)
  / 4)` uniformly over deterministic matrices $Z, A, C$ with $A_{i,j} < C_{i,j}$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Canonical Three-Point Law and Finite Cube Product Measure -/

section ThreePointLaw

/-- The canonical three-point measure $(1 - 2\alpha)_+ \delta_0 + \alpha_+ \delta_1 + \alpha_+
\delta_2$ on `Fin 3`. For $0 \le \alpha \le 1/2$, this is a probability measure assigning mass
$1 - 2\alpha$ to $0$ and equal masses $\alpha$ to $1$ and $2$. -/
noncomputable def threePointLaw (α : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (1 - 2 * α) • Measure.dirac 0 +
    ENNReal.ofReal α • Measure.dirac 1 +
    ENNReal.ofReal α • Measure.dirac 2

lemma threePointLaw_def (α : ℝ) :
    threePointLaw α =
      ENNReal.ofReal (1 - 2 * α) • Measure.dirac 0 +
        ENNReal.ofReal α • Measure.dirac 1 +
        ENNReal.ofReal α • Measure.dirac 2 := rfl

@[simp]
lemma threePointLaw_singleton_zero (α : ℝ) :
    threePointLaw α {0} = ENNReal.ofReal (1 - 2 * α) := by
  simp [threePointLaw]

@[simp]
lemma threePointLaw_singleton_one (α : ℝ) :
    threePointLaw α {1} = ENNReal.ofReal α := by
  simp [threePointLaw]

@[simp]
lemma threePointLaw_singleton_two (α : ℝ) :
    threePointLaw α {2} = ENNReal.ofReal α := by
  simp [threePointLaw]

/-- Weight function `Fin 3 → ℝ` giving the real point masses of `threePointLaw α`. -/
def threePointWeight (α : ℝ) : Fin 3 → ℝ
  | 0 => 1 - 2 * α
  | 1 => α
  | 2 => α

@[simp]
lemma threePointWeight_zero (α : ℝ) : threePointWeight α 0 = 1 - 2 * α := rfl

@[simp]
lemma threePointWeight_one (α : ℝ) : threePointWeight α 1 = α := rfl

@[simp]
lemma threePointWeight_two (α : ℝ) : threePointWeight α 2 = α := rfl

lemma threePointWeight_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (k : Fin 3) :
    0 ≤ threePointWeight α k := by
  fin_cases k <;> simp <;> linarith

lemma sum_threePointWeight (α : ℝ) : ∑ k : Fin 3, threePointWeight α k = 1 := by
  simp [Fin.sum_univ_three]
  ring

lemma threePointLaw_singleton {α : ℝ} (k : Fin 3) :
    threePointLaw α {k} = ENNReal.ofReal (threePointWeight α k) := by
  fin_cases k <;> simp

lemma isFiniteMeasure_threePointLaw (α : ℝ) : IsFiniteMeasure (threePointLaw α) := by
  refine ⟨?_⟩
  simp only [threePointLaw_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

/-- For $0 \le \alpha$ and $2 \alpha \le 1$, `threePointLaw α` is a probability measure. -/
lemma isProbabilityMeasure_threePointLaw {α : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) :
    IsProbabilityMeasure (threePointLaw α) := by
  refine ⟨?_⟩
  simp only [threePointLaw_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hα0, ← ENNReal.ofReal_add (by linarith) hα0]
  have h1 : 1 - 2 * α + α + α = 1 := by ring
  rw [h1, ENNReal.ofReal_one]

lemma threePointLaw_real_singleton {α : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (k : Fin 3) :
    (threePointLaw α).real {k} = threePointWeight α k := by
  rw [Measure.real, threePointLaw_singleton,
    ENNReal.toReal_ofReal (threePointWeight_nonneg hα0 hα1 k)]

/-- Product measure of `threePointLaw α` over a finite index type $\iota$. -/
noncomputable def threePointCubeMeasure (ι : Type*) [Fintype ι] (α : ℝ) : Measure (ι → Fin 3) :=
  Measure.pi fun _ : ι ↦ threePointLaw α

lemma threePointCubeMeasure_def (ι : Type*) [Fintype ι] (α : ℝ) :
    threePointCubeMeasure ι α = Measure.pi fun _ : ι ↦ threePointLaw α := rfl

/-- When $0 \le \alpha$ and $2 \alpha \le 1$, `threePointCubeMeasure ι α` is a probability
measure. -/
lemma isProbabilityMeasure_threePointCubeMeasure (ι : Type*) [Fintype ι] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) :
    IsProbabilityMeasure (threePointCubeMeasure ι α) := by
  have : IsProbabilityMeasure (threePointLaw α) := isProbabilityMeasure_threePointLaw hα0 hα1
  unfold threePointCubeMeasure
  infer_instance

/-- Coordinate projections on `threePointCubeMeasure ι α` are mutually independent when
$0 \le \alpha$ and $2 \alpha \le 1$. -/
lemma iIndepFun_eval_threePointCubeMeasure (ι : Type*) [Fintype ι] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) :
    iIndepFun (fun (i : ι) (κ : ι → Fin 3) ↦ κ i) (threePointCubeMeasure ι α) := by
  have : IsProbabilityMeasure (threePointLaw α) := isProbabilityMeasure_threePointLaw hα0 hα1
  simpa [threePointCubeMeasure] using
    iIndepFun_pi (μ := fun _ : ι ↦ threePointLaw α) (X := fun _ k ↦ k)
      (fun _ ↦ aemeasurable_id)

lemma threePointCubeMeasure_singleton {ι : Type*} [Fintype ι] (α : ℝ) (κ : ι → Fin 3) :
    threePointCubeMeasure ι α {κ} = ∏ i : ι, ENNReal.ofReal (threePointWeight α (κ i)) := by
  have hpi : ({κ} : Set (ι → Fin 3)) = Set.univ.pi (fun i ↦ {κ i}) := by
    ext x; simp [funext_iff]
  have : IsFiniteMeasure (threePointLaw α) := isFiniteMeasure_threePointLaw α
  rw [threePointCubeMeasure_def, hpi, Measure.pi_pi]
  simp_rw [threePointLaw_singleton]

lemma threePointCubeMeasure_real_singleton {ι : Type*} [Fintype ι] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (κ : ι → Fin 3) :
    (threePointCubeMeasure ι α).real {κ} = ∏ i : ι, threePointWeight α (κ i) := by
  rw [Measure.real, threePointCubeMeasure_singleton,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ threePointWeight_nonneg hα0 hα1 (κ i)),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ threePointWeight_nonneg hα0 hα1 (κ i))]

/-- Exact finite-sum expansion of `(threePointCubeMeasure ι α).real S` over `κ : ι → Fin 3`. -/
lemma threePointCubeMeasure_real_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (S : Set (ι → Fin 3)) :
    (threePointCubeMeasure ι α).real S =
      ∑ κ : ι → Fin 3, S.indicator (fun κ ↦ ∏ i : ι, threePointWeight α (κ i)) κ := by
  classical
  have : IsProbabilityMeasure (threePointCubeMeasure ι α) :=
    isProbabilityMeasure_threePointCubeMeasure ι hα0 hα1
  let F : Finset (ι → Fin 3) := Finset.univ.filter (· ∈ S)
  have hunion : S = ⋃ κ ∈ F, ({κ} : Set (ι → Fin 3)) := by
    ext κ; simp [F]
  have hdisj : Set.PairwiseDisjoint (↑F) (fun κ : ι → Fin 3 ↦ ({κ} : Set (ι → Fin 3))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hunion, measureReal_biUnion_finset hdisj (fun κ _ ↦ measurableSet_singleton κ)]
  simp_rw [threePointCubeMeasure_real_singleton hα0 hα1]
  rw [Finset.sum_filter]
  congr 1 with κ
  simp [Set.indicator_apply, F]

/-- Three-point value map sending $0 \mapsto z$, $1 \mapsto a$, $2 \mapsto b$. -/
def threePointEval (z a b : ℝ) : Fin 3 → ℝ
  | 0 => z
  | 1 => a
  | 2 => b

@[simp]
lemma threePointEval_zero (z a b : ℝ) : threePointEval z a b 0 = z := rfl

@[simp]
lemma threePointEval_one (z a b : ℝ) : threePointEval z a b 1 = a := rfl

@[simp]
lemma threePointEval_two (z a b : ℝ) : threePointEval z a b 2 = b := rfl

/-- Whenever $a \ne b$ and $0 \le \alpha \le 1/2$, the evaluation `threePointEval z a b` under
`threePointLaw α` has point-mass concentration at most $1 - \alpha$. -/
lemma maxPointMassRV_threePointEval_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1)
    {z a b : ℝ} (hab : a ≠ b) :
    maxPointMassRV (threePointLaw α) (threePointEval z a b) ≤ 1 - α := by
  have : IsProbabilityMeasure (threePointLaw α) := isProbabilityMeasure_threePointLaw hα0 hα1
  have hm : Measurable (threePointEval z a b) := measurable_of_countable _
  rw [maxPointMassRV_eq_iSup _ hm.aemeasurable]
  refine ciSup_le fun y ↦ ?_
  by_cases h1 : a = y <;> by_cases h2 : b = y
  · exact absurd (h1.trans h2.symm) hab
  · by_cases h0 : z = y
    · have hs : {k : Fin 3 | threePointEval z a b k = y} = {0, 1} := by
        ext k; fin_cases k <;> simp [h0, h1, h2]
      have hdisj : Disjoint ({0} : Set (Fin 3)) {1} := by simp
      have hpair : ({0, 1} : Set (Fin 3)) = {0} ∪ {1} := rfl
      rw [hs, hpair, measureReal_union hdisj (measurableSet_singleton 1),
        threePointLaw_real_singleton hα0 hα1 0, threePointLaw_real_singleton hα0 hα1 1]
      simp only [threePointWeight_zero, threePointWeight_one]
      linarith
    · have hs : {k : Fin 3 | threePointEval z a b k = y} = {1} := by
        ext k; fin_cases k <;> simp [h0, h1, h2]
      rw [hs, threePointLaw_real_singleton hα0 hα1 1, threePointWeight_one]
      linarith
  · by_cases h0 : z = y
    · have hs : {k : Fin 3 | threePointEval z a b k = y} = {0, 2} := by
        ext k; fin_cases k <;> simp [h0, h1, h2]
      have hdisj : Disjoint ({0} : Set (Fin 3)) {2} := by simp
      have hpair : ({0, 2} : Set (Fin 3)) = {0} ∪ {2} := rfl
      rw [hs, hpair, measureReal_union hdisj (measurableSet_singleton 2),
        threePointLaw_real_singleton hα0 hα1 0, threePointLaw_real_singleton hα0 hα1 2]
      simp only [threePointWeight_zero, threePointWeight_two]
      linarith
    · have hs : {k : Fin 3 | threePointEval z a b k = y} = {2} := by
        ext k; fin_cases k <;> simp [h0, h1, h2]
      rw [hs, threePointLaw_real_singleton hα0 hα1 2, threePointWeight_two]
      linarith
  · by_cases h0 : z = y
    · have hs : {k : Fin 3 | threePointEval z a b k = y} = {0} := by
        ext k; fin_cases k <;> simp [h0, h1, h2]
      rw [hs, threePointLaw_real_singleton hα0 hα1 0, threePointWeight_zero]
      linarith
    · have hs : {k : Fin 3 | threePointEval z a b k = y} = ∅ := by
        ext k; fin_cases k <;> simp [h0, h1, h2]
      rw [hs, measureReal_empty]
      linarith

end ThreePointLaw

/-! ### Separated Quantiles and Three-Piece Mixture Decomposition -/

section QuantileMixture

private lemma exists_lower_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ s : ℝ, α ≤ μ.real (Iic s) ∧ μ.real (Iio s) ≤ α := by
  let S : Set ℝ := {x : ℝ | α ≤ μ.real (Iic x)}
  have hmono_iUnion : Tendsto (fun k : ℕ ↦ μ (Iic (k : ℝ))) atTop (𝓝 (μ (⋃ k : ℕ, Iic (k : ℝ)))) :=
    tendsto_measure_iUnion_atTop (fun a b hab ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr hab))
  have hiUnion_univ : (⋃ k : ℕ, Iic (k : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  rw [hiUnion_univ, measure_univ] at hmono_iUnion
  have hreal_top : Tendsto (fun k : ℕ ↦ μ.real (Iic (k : ℝ))) atTop (𝓝 1) := by
    change Tendsto (ENNReal.toReal ∘ fun k : ℕ ↦ μ (Iic (k : ℝ))) atTop (𝓝 (ENNReal.toReal 1))
    exact (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hmono_iUnion
  have hne : S.Nonempty := by
    obtain ⟨k, hk⟩ := (hreal_top.eventually (Ioi_mem_nhds hα1)).exists
    exact ⟨k, le_of_lt hk⟩
  have hanti_iInter :
      Tendsto (fun k : ℕ ↦ μ (Iic (-(k : ℝ)))) atTop (𝓝 (μ (⋂ k : ℕ, Iic (-(k : ℝ))))) :=
    tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun a b hab ↦ Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hab)))
      ⟨0, measure_ne_top μ _⟩
  have hiInter_empty : (⋂ k : ℕ, Iic (-(k : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact ⟨k, by linarith⟩
  rw [hiInter_empty, measure_empty] at hanti_iInter
  have hreal_bot : Tendsto (fun k : ℕ ↦ μ.real (Iic (-(k : ℝ)))) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun k : ℕ ↦ μ (Iic (-(k : ℝ)))) atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hanti_iInter
  have hbdd : BddBelow S := by
    obtain ⟨K, hK⟩ := (hreal_bot.eventually (Iio_mem_nhds hα0)).exists
    refine ⟨-(K : ℝ), fun x hx ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : μ.real (Iic x) ≤ μ.real (Iic (-(K : ℝ))) :=
      measureReal_mono (Iic_subset_Iic.mpr hlt.le)
    have hK' : μ.real (Iic (-(K : ℝ))) < α := hK
    have hx' : α ≤ μ.real (Iic x) := hx
    linarith
  let s : ℝ := sInf S
  refine ⟨s, ?_, ?_⟩
  · have hIic_eq : Iic s = ⋂ k : ℕ, Iic (s + 1 / ((k : ℝ) + 1)) := by
      ext x
      simp only [mem_Iic, mem_iInter]
      refine ⟨fun h k ↦ h.trans (le_add_of_nonneg_right (by positivity)), fun h ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      linarith [h k]
    have htend :
        Tendsto (fun k : ℕ ↦ μ (Iic (s + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ (Iic s))) := by
      rw [hIic_eq]
      refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (fun a b hab ↦ Iic_subset_Iic.mpr ?_) ⟨0, measure_ne_top μ _⟩
      gcongr
    have htend_real :
        Tendsto (fun k : ℕ ↦ μ.real (Iic (s + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Iic s))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
    refine ge_of_tendsto htend_real (Eventually.of_forall fun k ↦ ?_)
    have hlt : s < s + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right s (by positivity)
    obtain ⟨x, hxS, hxs⟩ := exists_lt_of_csInf_lt hne hlt
    exact le_trans hxS (measureReal_mono (Iic_subset_Iic.mpr hxs.le))
  · have hIio_eq : Iio s = ⋃ k : ℕ, Iic (s - 1 / ((k : ℝ) + 1)) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (sub_lt_self s (by positivity))⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨k, by linarith⟩
    have htend :
        Tendsto (fun k : ℕ ↦ μ (Iic (s - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ (Iio s))) := by
      rw [hIio_eq]
      refine tendsto_measure_iUnion_atTop (fun a b hab ↦ Iic_subset_Iic.mpr ?_)
      have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by gcongr
      linarith
    have htend_real :
        Tendsto (fun k : ℕ ↦ μ.real (Iic (s - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Iio s))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
    refine le_of_tendsto htend_real (Eventually.of_forall fun k ↦ ?_)
    by_contra hgt
    push Not at hgt
    have hmem : s - 1 / ((k : ℝ) + 1) ∈ S := hgt.le
    have hle : s ≤ s - 1 / ((k : ℝ) + 1) := csInf_le hbdd hmem
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-- **Quantile separation under anti-concentration**: for any Borel probability measure $\mu$ on
$\mathbb{R}$ satisfying `maxPointMass μ ≤ p₀` with $p_0 < 1$, setting $\alpha_0 = (1 - p_0) / 4 >
0$, there exist real thresholds $s < t$ with $\mu_{\mathbb{R}}((-\infty, s]) \ge \alpha_0$ and
$\mu_{\mathbb{R}}([t, \infty)) \ge \alpha_0$. -/
theorem exists_quantile_split_of_maxPointMass_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p₀ : ℝ} (hp₀_lt : p₀ < 1) (hμ : maxPointMass μ ≤ p₀) :
    ∃ s t : ℝ, s < t ∧ (1 - p₀) / 4 ≤ μ.real (Iic s) ∧ (1 - p₀) / 4 ≤ μ.real (Ici t) := by
  have hp₀_nonneg : 0 ≤ p₀ := (maxPointMass_nonneg μ).trans hμ
  set α₀ : ℝ := (1 - p₀) / 4
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; linarith
  have hα₀_lt : α₀ < 1 := by dsimp [α₀]; linarith
  obtain ⟨s, hs_ge, hs_lt⟩ := exists_lower_quantile μ hα₀_pos hα₀_lt
  let μ_neg : Measure ℝ := μ.map Neg.neg
  have : IsProbabilityMeasure μ_neg :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  obtain ⟨u, hu_ge, hu_lt⟩ := exists_lower_quantile μ_neg hα₀_pos hα₀_lt
  have hpre_Iic : Neg.neg ⁻¹' Iic u = Ici (-u) := by ext x; simp
  have hpre_Iio : Neg.neg ⁻¹' Iio u = Ioi (-u) := by ext x; simp
  have ht_ge : α₀ ≤ μ.real (Ici (-u)) := by
    rwa [← hpre_Iic, ← map_measureReal_apply measurable_neg measurableSet_Iic]
  have ht_gt : μ.real (Ioi (-u)) ≤ α₀ := by
    rwa [← hpre_Iio, ← map_measureReal_apply measurable_neg measurableSet_Iio]
  refine ⟨s, -u, ?_, hs_ge, ht_ge⟩
  by_contra hnot
  push Not at hnot
  have hIoi_le : μ.real (Ioi s) ≤ α₀ :=
    (measureReal_mono (Ioi_subset_Ioi hnot)).trans ht_gt
  have hsing_le : μ.real {s} ≤ p₀ := (measureReal_singleton_le_maxPointMass μ s).trans hμ
  have hunion1 : Iio s ∪ {s} = Iic s := Iio_union_right
  have hunion2 : Iic s ∪ Ioi s = univ := Iic_union_Ioi
  have hdisj1 : Disjoint (Iio s) {s} := by simp
  have hdisj2 : Disjoint (Iic s) (Ioi s) := Iic_disjoint_Ioi le_rfl
  have hsum : μ.real univ = μ.real (Iio s) + μ.real {s} + μ.real (Ioi s) := by
    rw [← hunion2, measureReal_union hdisj2 measurableSet_Ioi,
      ← hunion1, measureReal_union hdisj1 (measurableSet_singleton s)]
  rw [probReal_univ] at hsum
  dsimp [α₀] at hs_lt hIoi_le
  linarith

/-- Clamped three-point evaluation map sending `((z, xL, xR), k)` to `z` at `k = 0`, `min xL s` at
`k = 1`, and `max xR t` at `k = 2`. -/
def evalClamped (s t : ℝ) (p : (ℝ × ℝ × ℝ) × Fin 3) : ℝ :=
  threePointEval p.1.1 (min p.1.2.1 s) (max p.1.2.2 t) p.2

lemma measurable_evalClamped (s t : ℝ) : Measurable (evalClamped s t) := by
  have h : evalClamped s t = fun p : (ℝ × ℝ × ℝ) × Fin 3 ↦
      if p.2 = 0 then p.1.1
      else if p.2 = 1 then min p.1.2.1 s
      else max p.1.2.2 t := by
    ext ⟨⟨z, x1, x2⟩, k⟩
    fin_cases k <;> rfl
  rw [h]
  refine Measurable.ite ?_ measurable_fst.fst (Measurable.ite ?_ ?_ ?_)
  · exact measurable_snd (measurableSet_singleton 0)
  · exact measurable_snd (measurableSet_singleton 1)
  · exact measurable_fst.snd.fst.min measurable_const
  · exact measurable_fst.snd.snd.max measurable_const

private lemma normalized_restrict_isProb {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : Set ℝ}
    (hApos : 0 < μ.real A) :
    IsProbabilityMeasure ((ENNReal.ofReal (μ.real A)⁻¹) • μ.restrict A) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ← ENNReal.ofReal_toReal (measure_ne_top μ A),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hApos.le)]
  change ENNReal.ofReal ((μ.real A)⁻¹ * μ.real A) = 1
  rw [inv_mul_cancel₀ hApos.ne', ENNReal.ofReal_one]

private lemma map_min_eq_self_of_restrict_Iic (μ : Measure ℝ) (s : ℝ) :
    let μL := (ENNReal.ofReal (μ.real (Iic s))⁻¹) • μ.restrict (Iic s)
    μL.map (fun x ↦ min x s) = μL := by
  intro μL
  have hcompl : μL (Iic s)ᶜ = 0 := by
    rw [smul_apply, Measure.restrict_apply measurableSet_Iic.compl,
      compl_inter_self, measure_empty, smul_zero]
  have hae : (fun x : ℝ ↦ min x s) =ᵐ[μL] id := by
    filter_upwards [compl_mem_ae_iff.mpr hcompl] with x hx
    rw [compl_compl] at hx
    exact min_eq_left hx
  rw [Measure.map_congr hae, Measure.map_id]

private lemma map_max_eq_self_of_restrict_Ici (μ : Measure ℝ) (t : ℝ) :
    let μR := (ENNReal.ofReal (μ.real (Ici t))⁻¹) • μ.restrict (Ici t)
    μR.map (fun x ↦ max x t) = μR := by
  intro μR
  have hcompl : μR (Ici t)ᶜ = 0 := by
    rw [smul_apply, Measure.restrict_apply measurableSet_Ici.compl,
      compl_inter_self, measure_empty, smul_zero]
  have hae : (fun x : ℝ ↦ max x t) =ᵐ[μR] id := by
    filter_upwards [compl_mem_ae_iff.mpr hcompl] with x hx
    rw [compl_compl] at hx
    exact max_eq_left hx
  rw [Measure.map_congr hae, Measure.map_id]

/-- **Three-point quantile mixture theorem**: every Borel probability measure $\mu$ on $\mathbb{R}$
with `maxPointMass μ ≤ p₀ < 1` is the pushforward of `(Λ.prod (threePointLaw ((1 - p₀) / 4)))`
along `evalClamped s t` for some real thresholds $s < t$ and some Borel probability measure
$\Lambda$ on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
theorem exists_threePointEval_mixture_of_maxPointMass_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p₀ : ℝ} (hp₀_lt : p₀ < 1) (hμ : maxPointMass μ ≤ p₀) :
    ∃ (s t : ℝ) (Λ : Measure (ℝ × ℝ × ℝ)),
      s < t ∧ IsProbabilityMeasure Λ ∧
        (Λ.prod (threePointLaw ((1 - p₀) / 4))).map (evalClamped s t) = μ := by
  have hp₀_nonneg : 0 ≤ p₀ := (maxPointMass_nonneg μ).trans hμ
  set α₀ : ℝ := (1 - p₀) / 4
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; linarith
  have h2α₀_lt : 2 * α₀ < 1 := by dsimp [α₀]; linarith
  obtain ⟨s, t, hst, hs_ge, ht_ge⟩ := exists_quantile_split_of_maxPointMass_le μ hp₀_lt hμ
  have hs_pos : 0 < μ.real (Iic s) := lt_of_lt_of_le hα₀_pos hs_ge
  have ht_pos : 0 < μ.real (Ici t) := lt_of_lt_of_le hα₀_pos ht_ge
  let μL : Measure ℝ := ENNReal.ofReal (μ.real (Iic s))⁻¹ • μ.restrict (Iic s)
  let μR : Measure ℝ := ENNReal.ofReal (μ.real (Ici t))⁻¹ • μ.restrict (Ici t)
  have hprobL : IsProbabilityMeasure μL := normalized_restrict_isProb hs_pos
  have hprobR : IsProbabilityMeasure μR := normalized_restrict_isProb ht_pos
  let wL : ℝ := μ.real (Iic s)
  let wR : ℝ := μ.real (Ici t)
  let A₀ : Set ℝ := Ioo s t
  have hpart_univ : Iic s ∪ A₀ ∪ Ici t = univ := by
    ext x; simp only [A₀, mem_union, mem_Iic, mem_Ioo, mem_Ici, mem_univ, iff_true]
    rcases le_or_gt x s with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_or_ge x t with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hdisj_left : Disjoint (Iic s) A₀ :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
  have hdisj_right : Disjoint (Iic s ∪ A₀) (Ici t) := by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases hx1 with hx1 | hx1
    · linarith [mem_Iic.mp hx1, mem_Ici.mp hx2]
    · linarith [hx1.2, mem_Ici.mp hx2]
  have hw_sum : wL + μ.real A₀ + wR = 1 := by
    have h1 := probReal_univ (μ := μ)
    rw [← hpart_univ, measureReal_union hdisj_right measurableSet_Ici,
      measureReal_union hdisj_left measurableSet_Ioo] at h1
    exact h1
  let ν_raw : Measure ℝ :=
    ENNReal.ofReal (wL - α₀) • μL + μ.restrict A₀ + ENNReal.ofReal (wR - α₀) • μR
  let ν : Measure ℝ := ENNReal.ofReal (1 - 2 * α₀)⁻¹ • ν_raw
  have h12_pos : 0 < 1 - 2 * α₀ := by linarith
  have hprob_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, ν_raw, smul_apply, add_apply, Measure.restrict_apply_univ,
      measure_univ, smul_eq_mul, mul_one]
    have hA₀ : μ A₀ = ENNReal.ofReal (μ.real A₀) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ A₀)).symm
    rw [hA₀, ← ENNReal.ofReal_add (sub_nonneg.mpr hs_ge) measureReal_nonneg,
      ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hs_ge) measureReal_nonneg)
        (sub_nonneg.mpr ht_ge),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h12_pos.le)]
    have hsum_eq : (1 - 2 * α₀)⁻¹ * (wL - α₀ + μ.real A₀ + (wR - α₀)) = 1 := by
      have hnum : wL - α₀ + μ.real A₀ + (wR - α₀) = 1 - 2 * α₀ := by linarith
      rw [hnum, inv_mul_cancel₀ h12_pos.ne']
    rw [hsum_eq, ENNReal.ofReal_one]
  let Λ : Measure (ℝ × ℝ × ℝ) := ν.prod (μL.prod μR)
  have hprob_Λ : IsProbabilityMeasure Λ := by unfold Λ; infer_instance
  have hprob_τ : IsProbabilityMeasure (threePointLaw α₀) :=
    isProbabilityMeasure_threePointLaw hα₀_pos.le h2α₀_lt.le
  refine ⟨s, t, Λ, hst, hprob_Λ, ?_⟩
  have hmin_map : μL.map (fun x ↦ min x s) = μL := map_min_eq_self_of_restrict_Iic μ s
  have hmax_map : μR.map (fun x ↦ max x t) = μR := map_max_eq_self_of_restrict_Ici μ t
  ext E hE
  rw [Measure.map_apply (measurable_evalClamped s t) hE,
    Measure.prod_apply_symm ((measurable_evalClamped s t) hE)]
  have hlhs :
      (∫⁻ k : Fin 3, Λ ((fun w ↦ (w, k)) ⁻¹' (evalClamped s t ⁻¹' E)) ∂threePointLaw α₀) =
        ENNReal.ofReal (1 - 2 * α₀) * ν E + ENNReal.ofReal α₀ * μL E +
          ENNReal.ofReal α₀ * μR E := by
    have h0 : Λ ((fun w ↦ (w, (0 : Fin 3))) ⁻¹' (evalClamped s t ⁻¹' E)) = ν E := by
      have hset : (fun w : ℝ × ℝ × ℝ ↦ (w, (0 : Fin 3))) ⁻¹' (evalClamped s t ⁻¹' E) =
          E ×ˢ univ := by ext ⟨z, x1, x2⟩; simp [evalClamped]
      rw [hset, Measure.prod_prod, measure_univ, mul_one]
    have h1 : Λ ((fun w ↦ (w, (1 : Fin 3))) ⁻¹' (evalClamped s t ⁻¹' E)) = μL E := by
      have hset : (fun w : ℝ × ℝ × ℝ ↦ (w, (1 : Fin 3))) ⁻¹' (evalClamped s t ⁻¹' E) =
          univ ×ˢ (((fun x ↦ min x s) ⁻¹' E) ×ˢ univ) := by
        ext ⟨z, x1, x2⟩; simp [evalClamped]
      rw [hset, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
        one_mul, mul_one, ← Measure.map_apply (measurable_id'.min measurable_const) hE, hmin_map]
    have h2 : Λ ((fun w ↦ (w, (2 : Fin 3))) ⁻¹' (evalClamped s t ⁻¹' E)) = μR E := by
      have hset : (fun w : ℝ × ℝ × ℝ ↦ (w, (2 : Fin 3))) ⁻¹' (evalClamped s t ⁻¹' E) =
          univ ×ˢ (univ ×ˢ ((fun x ↦ max x t) ⁻¹' E)) := by
        ext ⟨z, x1, x2⟩; simp [evalClamped]
      rw [hset, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
        one_mul, one_mul, ← Measure.map_apply (measurable_id'.max measurable_const) hE, hmax_map]
    rw [lintegral_fintype, Fin.sum_univ_three]
    simp only [h0, h1, h2, threePointLaw_singleton_zero, threePointLaw_singleton_one,
      threePointLaw_singleton_two, mul_comm]
  rw [hlhs]
  have hν_cancel : ENNReal.ofReal (1 - 2 * α₀) * ν E = ν_raw E := by
    simp only [ν, smul_apply, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul h12_pos.le, mul_inv_cancel₀ h12_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [hν_cancel]
  simp only [ν_raw, add_apply, smul_apply, smul_eq_mul]
  have hcombineL :
      ENNReal.ofReal (wL - α₀) * μL E + ENNReal.ofReal α₀ * μL E = μ.restrict (Iic s) E := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hs_ge) hα₀_pos.le, sub_add_cancel]
    simp only [μL, smul_apply, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul hs_pos.le, mul_inv_cancel₀ hs_pos.ne',
      ENNReal.ofReal_one, one_mul]
  have hcombineR :
      ENNReal.ofReal (wR - α₀) * μR E + ENNReal.ofReal α₀ * μR E = μ.restrict (Ici t) E := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht_ge) hα₀_pos.le, sub_add_cancel]
    simp only [μR, smul_apply, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul ht_pos.le, mul_inv_cancel₀ ht_pos.ne',
      ENNReal.ofReal_one, one_mul]
  have hrearr :
      ENNReal.ofReal (wL - α₀) * μL E + μ.restrict A₀ E + ENNReal.ofReal (wR - α₀) * μR E +
          ENNReal.ofReal α₀ * μL E + ENNReal.ofReal α₀ * μR E =
        (ENNReal.ofReal (wL - α₀) * μL E + ENNReal.ofReal α₀ * μL E) + μ.restrict A₀ E +
          (ENNReal.ofReal (wR - α₀) * μR E + ENNReal.ofReal α₀ * μR E) := by
    abel
  rw [hrearr, hcombineL, hcombineR]
  simp only [Measure.restrict_apply hE]
  have hdisjE1 : Disjoint (E ∩ Iic s) (E ∩ A₀) :=
    hdisj_left.mono inter_subset_right inter_subset_right
  have hdisjE2 : Disjoint ((E ∩ Iic s) ∪ (E ∩ A₀)) (E ∩ Ici t) := by
    rw [← inter_union_distrib_left]
    exact hdisj_right.mono inter_subset_right inter_subset_right
  rw [← measure_union hdisjE1 (hE.inter measurableSet_Ioo),
    ← measure_union hdisjE2 (hE.inter measurableSet_Ici),
    ← inter_union_distrib_left, ← inter_union_distrib_left, hpart_univ, inter_univ]

/-! ### Matrix Product-Space Fubini Reduction -/

private lemma map_prod_pi_eq_pi_prod {ι : Type*} [Fintype ι]
    (Λ : ι → Measure (ℝ × ℝ × ℝ)) [∀ i, IsProbabilityMeasure (Λ i)]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) :
    ((Measure.pi Λ).prod (threePointCubeMeasure ι α)).map
      (fun (p : (ι → ℝ × ℝ × ℝ) × (ι → Fin 3)) (i : ι) ↦ (p.1 i, p.2 i)) =
      Measure.pi (fun i ↦ (Λ i).prod (threePointLaw α)) := by
  classical
  have hτ : IsProbabilityMeasure (threePointLaw α) := isProbabilityMeasure_threePointLaw hα0 hα1
  have hcube : IsProbabilityMeasure (threePointCubeMeasure ι α) :=
    isProbabilityMeasure_threePointCubeMeasure ι hα0 hα1
  let zipFn : (ι → ℝ × ℝ × ℝ) × (ι → Fin 3) → ι → (ℝ × ℝ × ℝ) × Fin 3 :=
    fun p i ↦ (p.1 i, p.2 i)
  have hm_zip : Measurable zipFn :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm_zip (MeasurableSet.univ_pi hs),
    Measure.prod_apply_symm (hm_zip (MeasurableSet.univ_pi hs))]
  have hslice : ∀ κ : ι → Fin 3,
      (Measure.pi Λ) ((fun w ↦ (w, κ)) ⁻¹' (zipFn ⁻¹' Set.univ.pi s)) =
        ∏ i : ι, Λ i {w : ℝ × ℝ × ℝ | (w, κ i) ∈ s i} := fun κ ↦ by
    have hpre : (fun w : ι → ℝ × ℝ × ℝ ↦ (w, κ)) ⁻¹' (zipFn ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun i ↦ {w : ℝ × ℝ × ℝ | (w, κ i) ∈ s i}) := by
      ext w; simp [zipFn]
    rw [hpre, Measure.pi_pi]
  have hfin_sum :
      (∫⁻ κ : ι → Fin 3,
          (Measure.pi Λ) ((fun w ↦ (w, κ)) ⁻¹' (zipFn ⁻¹' Set.univ.pi s))
          ∂threePointCubeMeasure ι α) =
        ∑ κ : ι → Fin 3,
          threePointCubeMeasure ι α {κ} *
            ∏ i : ι, Λ i {w : ℝ × ℝ × ℝ | (w, κ i) ∈ s i} := by
    rw [lintegral_fintype]
    congr 1 with κ
    rw [hslice κ, mul_comm]
  rw [hfin_sum]
  simp_rw [threePointCubeMeasure_singleton, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k ↦
    ENNReal.ofReal (threePointWeight α k) * Λ i {w | (w, k) ∈ s i})]
  congr 1 with i
  rw [Measure.prod_apply_symm (hs i), lintegral_fintype]
  congr 1 with k
  rw [threePointLaw_singleton, mul_comm]
  rfl

private lemma measurable_det_matrixOf (n : ℕ) :
    Measurable (fun x : (Fin n × Fin n) → ℝ ↦ (Matrix.of fun i j ↦ x (i, j)).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply (σ i, i)).const_mul _

/-- **Fubini reduction to three-point matrices**: let $p_0 < 1$, $\alpha_0 = (1 - p_0) / 4$, and
suppose $B \ge 0$ bounds the singularity probability on `threePointCubeMeasure (Fin n × Fin n) α₀`
for every deterministic triple of $n \times n$ real matrices $(Z, A, C)$ satisfying
$A_{i,j} < C_{i,j}$ for all $i, j$. Then for every probability space $(\Omega, P)$, every
$p \le p_0$, and every $M : \Omega \to \mathrm{Matrix}\, (\mathrm{Fin}\, n)\, (\mathrm{Fin}\, n)\,
\mathbb{R}$ satisfying `IsIndepBoundedMatrix P M p`, one has
$P_{\mathbb{R}}(\det M = 0) \le B$. -/
theorem IsIndepBoundedMatrix.measureReal_det_eq_zero_le_of_threePointCube
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {p p₀ B : ℝ} (hp : p ≤ p₀) (hp₀_lt : p₀ < 1) (hB0 : 0 ≤ B)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIndepBoundedMatrix P M p)
    (hcube : ∀ Z A C : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j : Fin n, A i j < C i j) →
      (threePointCubeMeasure (Fin n × Fin n) ((1 - p₀) / 4)).real
        {κ : (Fin n × Fin n) → Fin 3 |
          (Matrix.of fun i j ↦ threePointEval (Z i j) (A i j) (C i j) (κ (i, j))).det = 0} ≤ B) :
    P.real {ω | (M ω).det = 0} ≤ B := by
  by_cases hn0 : n = 0
  · subst hn0
    have hemp : {ω : Ω | (M ω).det = 0} = ∅ := by ext ω; simp [Matrix.det_isEmpty]
    rw [hemp, measureReal_empty]
    exact hB0
  let ι := Fin n × Fin n
  have hM' : IsIndepBoundedMatrix P M p₀ := hM.mono hp
  let μ : ι → Measure ℝ := fun ij ↦ P.map (fun ω ↦ M ω ij.1 ij.2)
  have hμ_prob : ∀ ij : ι, IsProbabilityMeasure (μ ij) :=
    fun ij ↦ (Measure.isProbabilityMeasure_map_iff (hM'.aemeasurable_entry ij.1 ij.2)).mpr
      inferInstance
  have hμ_mpm : ∀ ij : ι, maxPointMass (μ ij) ≤ p₀ := fun ij ↦ hM'.maxPointMassRV_le ij.1 ij.2
  have hp₀_nonneg : 0 ≤ p₀ := by
    have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    exact (maxPointMass_nonneg (μ (⟨0, h1⟩, ⟨0, h1⟩))).trans (hμ_mpm _)
  let α₀ : ℝ := (1 - p₀) / 4
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; linarith
  have h2α₀_le : 2 * α₀ ≤ 1 := by dsimp [α₀]; linarith
  choose s t Λ hst hΛ_prob hΛ_map using
    fun ij : ι ↦ exists_threePointEval_mixture_of_maxPointMass_le (μ ij) hp₀_lt (hμ_mpm ij)
  have : IsProbabilityMeasure (threePointLaw α₀) :=
    isProbabilityMeasure_threePointLaw hα₀_pos.le h2α₀_le
  have : IsProbabilityMeasure (threePointCubeMeasure ι α₀) :=
    isProbabilityMeasure_threePointCubeMeasure ι hα₀_pos.le h2α₀_le
  let S_det : Set (ι → ℝ) := {x | (Matrix.of fun i j ↦ x (i, j)).det = 0}
  have hS_det : MeasurableSet S_det :=
    (measurable_det_matrixOf n) (measurableSet_singleton 0)
  have hmap_M : P.map (fun ω (ij : ι) ↦ M ω ij.1 ij.2) = Measure.pi μ :=
    hM'.indep_entries.map_fun_eq_pi_map (fun ij ↦ hM'.aemeasurable_entry ij.1 ij.2)
  have hP_eq : P {ω | (M ω).det = 0} = (Measure.pi μ) S_det := by
    have hpre : {ω | (M ω).det = 0} = (fun ω (ij : ι) ↦ M ω ij.1 ij.2) ⁻¹' S_det := by
      ext ω
      have hMat : (Matrix.of fun i j ↦ M ω i j) = M ω := by ext i j; rfl
      simp [S_det, hMat]
    have hm_entries : Measurable (fun ω (ij : ι) ↦ M ω ij.1 ij.2) :=
      Measurable.of_eval fun ij ↦ hM'.measurable_entry ij.1 ij.2
    rw [hpre, ← Measure.map_apply hm_entries hS_det, hmap_M]
  let evalAll : (ι → ℝ × ℝ × ℝ) × (ι → Fin 3) → ι → ℝ :=
    fun p ij ↦ evalClamped (s ij) (t ij) (p.1 ij, p.2 ij)
  have hm_eval : Measurable evalAll :=
    Measurable.of_eval fun ij ↦
      (measurable_evalClamped (s ij) (t ij)).comp
        (((measurable_pi_apply ij).comp measurable_fst).prodMk
          ((measurable_pi_apply ij).comp measurable_snd))
  have hpi_eq : Measure.pi μ =
      ((Measure.pi Λ).prod (threePointCubeMeasure ι α₀)).map evalAll := by
    have h1 : Measure.pi μ =
        (Measure.pi fun ij ↦ (Λ ij).prod (threePointLaw α₀)).map
          (fun q (ij : ι) ↦ evalClamped (s ij) (t ij) (q ij)) := by
      have hmap_coord := Measure.pi_map_pi
        (μ := fun ij ↦ (Λ ij).prod (threePointLaw α₀))
        (f := fun ij ↦ evalClamped (s ij) (t ij))
        (fun ij ↦ (measurable_evalClamped (s ij) (t ij)).aemeasurable)
      have hμ_eq : μ = fun ij ↦
          ((Λ ij).prod (threePointLaw α₀)).map (evalClamped (s ij) (t ij)) :=
        funext fun ij ↦ (hΛ_map ij).symm
      rw [hμ_eq]
      exact hmap_coord.symm
    have hzip := map_prod_pi_eq_pi_prod Λ hα₀_pos.le h2α₀_le
    have hm1 : Measurable (fun (p : (ι → ℝ × ℝ × ℝ) × (ι → Fin 3)) (ij : ι) ↦ (p.1 ij, p.2 ij)) :=
      Measurable.of_eval fun ij ↦
        ((measurable_pi_apply ij).comp measurable_fst).prodMk
          ((measurable_pi_apply ij).comp measurable_snd)
    have hm2 : Measurable (fun (q : ι → (ℝ × ℝ × ℝ) × Fin 3) (ij : ι) ↦
        evalClamped (s ij) (t ij) (q ij)) :=
      Measurable.of_eval fun ij ↦
        (measurable_evalClamped (s ij) (t ij)).comp (measurable_pi_apply ij)
    rw [h1, ← hzip, Measure.map_map hm2 hm1]
    rfl
  have hle_enn : P {ω | (M ω).det = 0} ≤ ENNReal.ofReal B := by
    rw [hP_eq, hpi_eq, Measure.map_apply hm_eval hS_det,
      Measure.prod_apply (hm_eval hS_det)]
    have hslice_le : ∀ w : ι → ℝ × ℝ × ℝ,
        threePointCubeMeasure ι α₀ ((fun κ ↦ (w, κ)) ⁻¹' (evalAll ⁻¹' S_det)) ≤
        ENNReal.ofReal B := fun w ↦ by
      let Z : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (w (i, j)).1
      let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ min (w (i, j)).2.1 (s (i, j))
      let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ max (w (i, j)).2.2 (t (i, j))
      have hAC : ∀ i j : Fin n, A i j < C i j := fun i j ↦
        lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (hst (i, j)) (le_max_right _ _))
      have hreal_le := hcube Z A C hAC
      have hset_eq :
          (fun κ : ι → Fin 3 ↦ (w, κ)) ⁻¹' (evalAll ⁻¹' S_det) =
          {κ : ι → Fin 3 |
            (Matrix.of fun i j ↦ threePointEval (Z i j) (A i j) (C i j) (κ (i, j))).det = 0} := by
        ext κ
        simp [S_det, evalAll, evalClamped, Z, A, C]
      rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    calc
      (∫⁻ w, threePointCubeMeasure ι α₀ ((fun κ ↦ (w, κ)) ⁻¹' (evalAll ⁻¹' S_det))
          ∂Measure.pi Λ)
        ≤ ∫⁻ _w, ENNReal.ofReal B ∂Measure.pi Λ := lintegral_mono hslice_le
      _ = ENNReal.ofReal B := by simp
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr hle_enn
  rwa [ENNReal.toReal_ofReal hB0] at hreal

end QuantileMixture

end ProbabilityTheory
