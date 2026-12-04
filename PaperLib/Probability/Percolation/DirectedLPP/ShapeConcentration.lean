module

public import PaperLib.Probability.Percolation.DirectedLPP.Geodesic
public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.SpinGlassConformalKPZ.BurkeLPP
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Full-Space Directed Last-Passage Percolation: Moments, Upper-Tail Concentration, and Rost Limit

Quantitative moment-generating bounds, superadditivity of expected passage times, uniform
exponential upper-tail concentration above the mean, and diagonal Rost law of large numbers
under standard Lean axioms for full-space directed last-passage percolation on
$\mathbb{Z} \times \mathbb{Z}$:

1. **Expected passage times, moment-generating bounds, and cumulant derivative (`lppMean`)**:
   - `lppMean`, `lppMean_zero_zero`, `lppMean_nonneg`, `lppMean_symm`, `lppMean_superadd`.
   - `integrable_exp_mul_gridLPP`, `integral_exp_mul_gridLPP_le`, `integrable_gridLPP`,
     `exp_mul_lppMean_le_integral_exp`, and `lppMean_le_log_choose_add_mul_log_div`.
   - Cumulant-generating derivative and right-hand slope at zero
     (`hasDerivAt_log_integral_exp_zero`, `tendsto_log_integral_exp_div_zero_right`,
     `tendsto_log_integral_exp_max_zero_div_zero_right`).
2. **Uniform exponential upper-tail concentration (`exists_exp_upper_tail_gridLPP_sub_lppMean`)**:
   - Under a.s. non-negative weights with a finite exponential moment, `gridLPP ω (0, 0) (a, b)`
     exhibits uniform exponential upper-tail decay above `lppMean ρ a b + ε * (a + b)` across all
     `a, b : ℕ` with `1 ≤ a + b`, proved via anti-diagonal bounded differences on truncated
     weights combined with coarse-skeleton exponential Chernoff bounds on excess weights.
3. **Bridge to `directedLastPassageTime` and Rost's diagonal constant `4`**:
   - Deterministic recursion bijection `gridLPP_nat_add_start_eq_directedLastPassageTime`.
   - Convergence in probability `tendsto_measureReal_abs_gridLPP_diag_sub_four_mul` and scaled
     expectation limit `tendsto_lppMean_expMeasure_one_div` to `4` under `expMeasure 1`.

## Main declarations

- `PaperLib.ProbabilityTheory.lppMean`, `PaperLib.ProbabilityTheory.lppMean_zero_zero`,
  `PaperLib.ProbabilityTheory.lppMean_nonneg`, `PaperLib.ProbabilityTheory.lppMean_symm`,
  `PaperLib.ProbabilityTheory.lppMean_superadd`.
- `PaperLib.ProbabilityTheory.integrable_exp_mul_gridLPP`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_gridLPP_le`,
  `PaperLib.ProbabilityTheory.integrable_gridLPP`,
  `PaperLib.ProbabilityTheory.exp_mul_lppMean_le_integral_exp`,
  `PaperLib.ProbabilityTheory.lppMean_le_log_choose_add_mul_log_div`.
- `PaperLib.ProbabilityTheory.hasDerivAt_log_integral_exp_zero`,
  `PaperLib.ProbabilityTheory.tendsto_log_integral_exp_div_zero_right`,
  `PaperLib.ProbabilityTheory.tendsto_log_integral_exp_max_zero_div_zero_right`.
- `PaperLib.ProbabilityTheory.exists_exp_upper_tail_gridLPP_sub_lppMean`.
- `PaperLib.ProbabilityTheory.gridLPP_nat_add_start_eq_directedLastPassageTime`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_gridLPP_diag_sub_four_mul`,
  `PaperLib.ProbabilityTheory.tendsto_lppMean_expMeasure_one_div`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Moments, Exponential Integrability, Superadditivity, and Cumulant Slope -/

section MomentsAndMGF

/-- Expected full-space point-to-point directed last-passage time from `(0, 0)` to `(a, b)` under
the i.i.d. product law `lppMeasure ρ`. -/
noncomputable def lppMean (ρ : Measure ℝ) (a b : ℕ) : ℝ :=
  ∫ ω, gridLPP ω (0, 0) (a, b) ∂lppMeasure ρ

/-- Definitional unfolding of `lppMean`. -/
theorem lppMean_def (ρ : Measure ℝ) (a b : ℕ) :
    lppMean ρ a b = ∫ ω, gridLPP ω (0, 0) (a, b) ∂lppMeasure ρ := by rfl

/-- Expected passage time from `(0, 0)` to `(0, 0)` vanishes identically. -/
@[simp]
theorem lppMean_zero_zero (ρ : Measure ℝ) : lppMean ρ 0 0 = 0 := by
  simp [lppMean_def]

private lemma map_eval_lppMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z : ℤ × ℤ) :
    (lppMeasure ρ).map (fun ω ↦ ω z) = ρ := by
  rw [lppMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℤ × ℤ ↦ ρ) z

private lemma ae_forall_nonneg_lppMeasure {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) :
    ∀ᵐ ω ∂lppMeasure ρ, ∀ z : ℤ × ℤ, 0 ≤ ω z := by
  rw [ae_all_iff]
  intro z
  have hm : AEMeasurable (fun ω : ℤ × ℤ → ℝ ↦ ω z) (lppMeasure ρ) :=
    (measurable_pi_apply z).aemeasurable
  exact (ae_map_iff hm measurableSet_Ici).mp ((map_eval_lppMeasure ρ z).symm ▸ h_nonneg)

/-- Non-negativity of `lppMean` under almost-surely non-negative site weights. -/
theorem lppMean_nonneg (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) (a b : ℕ) :
    0 ≤ lppMean ρ a b := by
  rw [lppMean_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_forall_nonneg_lppMeasure h_nonneg] with ω hω
  exact gridLPP_nonneg fun p _ ↦ hω p

/-- Transpose symmetry of expected passage times: `lppMean ρ b a = lppMean ρ a b`. -/
theorem lppMean_symm (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a b : ℕ) :
    lppMean ρ b a = lppMean ρ a b := by
  rw [lppMean_def, lppMean_def]
  exact (identDistrib_gridLPP_transpose ρ (0, 0) (a, b)).symm.integral_eq

private lemma integrable_exp_mul_max_zero_of_le {ρ : Measure ℝ}
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α c : ℝ} (hcα : c ≤ α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) :
    Integrable (fun r ↦ Real.exp (c * max r 0)) ρ := by
  refine h_exp.mono' (by fun_prop) ?_
  filter_upwards [h_nonneg] with r hr
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, max_eq_left hr]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcα hr)

private lemma integral_exp_mul_max_zero_eq {ρ : Measure ℝ}
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) (c : ℝ) :
    ∫ r, Real.exp (c * max r 0) ∂ρ = ∫ r, Real.exp (c * r) ∂ρ := by
  refine integral_congr_ae ?_
  filter_upwards [h_nonneg] with r hr
  rw [max_eq_left hr]

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert hat
    rw [hfn, Finset.sum_insert hat]
    exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq]⟩

private lemma integrable_and_integral_exp_sum_finset {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {g : ℝ → ℝ} (hg_meas : Measurable g) {c : ℝ}
    (hg_int : Integrable (fun r ↦ Real.exp (c * g r)) ρ) (S : Finset (ℤ × ℤ)) :
    Integrable (fun ω ↦ Real.exp (c * ∑ z ∈ S, g (ω z))) (lppMeasure ρ) ∧
      ∫ ω, Real.exp (c * ∑ z ∈ S, g (ω z)) ∂lppMeasure ρ =
        (∫ r, Real.exp (c * g r) ∂ρ) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    let f₁ : (ℤ × ℤ → ℝ) → ℝ := fun ω ↦ Real.exp (c * g (ω a))
    let f₂ : (ℤ × ℤ → ℝ) → ℝ := fun ω ↦ Real.exp (c * ∑ z ∈ t, g (ω z))
    have hf₁_meas : Measurable f₁ :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (hg_meas.comp (measurable_pi_apply a)))
    have hf₂_meas : Measurable f₂ :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum t fun z _ ↦
          hg_meas.comp (measurable_pi_apply z)))
    have hind : IndepFun f₁ f₂ (lppMeasure ρ) :=
      indepFun_of_dependsOn ρ hf₁_meas hf₂_meas
        (S₁ := ({a} : Set (ℤ × ℤ))) (S₂ := (t : Set (ℤ × ℤ)))
        (fun _ _ hω ↦ by simp [f₁, hω a (Set.mem_singleton a)])
        (fun _ _ hω ↦ congrArg (fun x ↦ Real.exp (c * x))
          (Finset.sum_congr rfl fun z hz ↦ by rw [hω z hz]))
        (Set.disjoint_singleton_left.mpr hat)
    have hmap := map_eval_lppMeasure ρ a
    have hf₁_int : Integrable f₁ (lppMeasure ρ) :=
      (hmap.symm ▸ hg_int).comp_measurable (measurable_pi_apply a)
    have hf₁_eq : ∫ ω, f₁ ω ∂lppMeasure ρ = ∫ r, Real.exp (c * g r) ∂ρ := by
      have hm_exp : AEStronglyMeasurable (fun r ↦ Real.exp (c * g r)) ρ :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas)).aestronglyMeasurable
      have hm_map : AEStronglyMeasurable (fun r ↦ Real.exp (c * g r))
          ((lppMeasure ρ).map (fun ω ↦ ω a)) := hmap.symm ▸ hm_exp
      have h := integral_map (μ := lppMeasure ρ) (measurable_pi_apply a).aemeasurable hm_map
      simpa [f₁, hmap] using h.symm
    have heq_fn : (fun ω ↦ Real.exp (c * ∑ z ∈ insert a t, g (ω z))) = fun ω ↦ f₁ ω * f₂ ω := by
      ext ω; rw [Finset.sum_insert hat, mul_add, Real.exp_add]
    rw [heq_fn, Finset.card_insert_of_notMem hat, pow_succ']
    refine ⟨hind.integrable_mul hf₁_int ih.1, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral hf₁_meas.aestronglyMeasurable
      hf₂_meas.aestronglyMeasurable, hf₁_eq, ih.2]

private lemma gridLPP_le_sum_lppBoxTail_max_zero (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) :
    gridLPP ω u v ≤ ∑ z ∈ lppBoxTail u v, max (ω z) 0 := by
  by_cases h : gridLe u v
  · obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP ω h
    rw [← hw, gridPathWeight_eq_sum_toFinset hγ]
    exact (Finset.sum_le_sum fun p _ ↦ le_max_left _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ hγ.mem_tail_lppBoxTail (List.mem_toFinset.mp hp))
        (fun _ _ _ ↦ le_max_right _ _))
  · rw [gridLPP_of_not_gridLe _ h]
    exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Exponential integrability of `gridLPP ω u v` under `lppMeasure ρ` for `0 ≤ c ≤ α` whenever site
weights are almost surely non-negative and possess an `α`-exponential moment. -/
theorem integrable_exp_mul_gridLPP (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (_hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ)
    (u v : ℤ × ℤ) {c : ℝ} (hc0 : 0 ≤ c) (hcα : c ≤ α) :
    Integrable (fun ω ↦ Real.exp (c * gridLPP ω u v)) (lppMeasure ρ) := by
  have hg_int := integrable_exp_mul_max_zero_of_le h_nonneg hcα h_exp
  have hbox := (integrable_and_integral_exp_sum_finset
    (measurable_id.max measurable_const) hg_int (lppBoxTail u v)).1
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (c * gridLPP ω u v)) (lppMeasure ρ) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_gridLPP measurable_pi_apply u v))).aestronglyMeasurable
  refine hbox.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (gridLPP_le_sum_lppBoxTail_max_zero ω u v) hc0)

/-- Moment-generating function upper bound for `gridLPP ω (0, 0) (a, b)` via union-sum over the
`(a + b).choose a` directed up-right lattice paths. -/
theorem integral_exp_mul_gridLPP_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ)
    (a b : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hcα : c ≤ α) :
    ∫ ω, Real.exp (c * gridLPP ω (0, 0) (a, b)) ∂lppMeasure ρ ≤
      ((a + b).choose a : ℝ) * (∫ r, Real.exp (c * max r 0) ∂ρ) ^ (a + b) := by
  have hg_int := integrable_exp_mul_max_zero_of_le h_nonneg hcα h_exp
  have hg_meas : Measurable fun r : ℝ ↦ max r 0 := measurable_id.max measurable_const
  have huv : gridLe (0, 0) ((a : ℤ), (b : ℤ)) :=
    gridLe_iff.mpr ⟨Nat.cast_nonneg a, Nat.cast_nonneg b⟩
  let pathTerm : List (ℤ × ℤ) → (ℤ × ℤ → ℝ) → ℝ :=
    fun γ ω ↦ Real.exp (c * ∑ z ∈ γ.tail.toFinset, max (ω z) 0)
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum (gridPaths (0, 0) (a, b))
    (f := pathTerm) fun γ _ ↦
      (integrable_and_integral_exp_sum_finset hg_meas hg_int γ.tail.toFinset).1
  have hpath_eq : ∀ γ ∈ gridPaths (0, 0) (a, b),
      ∫ ω, pathTerm γ ω ∂lppMeasure ρ = (∫ r, Real.exp (c * max r 0) ∂ρ) ^ (a + b) := by
    intro γ hγ
    have hup := mem_gridPaths.mp hγ
    have hcard : γ.tail.toFinset.card = a + b := by
      rw [List.toFinset_card_of_nodup hup.tail_nodup, List.length_tail, hup.length_eq]; omega
    rw [(integrable_and_integral_exp_sum_finset hg_meas hg_int γ.tail.toFinset).2, hcard]
  have hpwise : ∀ ω : ℤ × ℤ → ℝ,
      Real.exp (c * gridLPP ω (0, 0) (a, b)) ≤
        ∑ γ ∈ gridPaths (0, 0) (a, b), pathTerm γ ω := by
    intro ω
    obtain ⟨γ₀, hγ₀, hw₀⟩ := exists_geodesic_gridLPP ω huv
    have hle₀ : Real.exp (c * gridLPP ω (0, 0) (a, b)) ≤ pathTerm γ₀ ω := by
      rw [← hw₀, gridPathWeight_eq_sum_toFinset hγ₀]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _) hc0)
    exact hle₀.trans (Finset.single_le_sum (f := fun γ ↦ pathTerm γ ω)
      (fun _ _ ↦ (Real.exp_pos _).le) (mem_gridPaths.mpr hγ₀))
  have hmono := integral_mono
    (integrable_exp_mul_gridLPP ρ h_nonneg hα h_exp _ _ hc0 hcα) hsum_int hpwise
  rw [hsum_eq, Finset.sum_congr rfl hpath_eq, Finset.sum_const, nsmul_eq_mul,
    card_gridPaths huv] at hmono
  refine hmono.trans_eq ?_
  congr 2

/-- Integrability of `gridLPP ω u v` under `lppMeasure ρ` when site weights are almost surely
non-negative and admit an exponential moment. -/
theorem integrable_gridLPP (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) (u v : ℤ × ℤ) :
    Integrable (fun ω ↦ gridLPP ω u v) (lppMeasure ρ) := by
  have hexp_int := integrable_exp_mul_gridLPP ρ h_nonneg hα h_exp u v hα.le le_rfl
  refine (hexp_int.const_mul α⁻¹).mono'
    (measurable_gridLPP measurable_pi_apply u v).aestronglyMeasurable ?_
  filter_upwards [ae_forall_nonneg_lppMeasure h_nonneg] with ω hω
  rw [Real.norm_of_nonneg (gridLPP_nonneg fun p _ ↦ hω p)]
  exact (le_inv_mul_iff₀ hα).mpr (by linarith [Real.add_one_le_exp (α * gridLPP ω u v)])

/-- Superadditivity of expected passage times:
`lppMean ρ a₁ b₁ + lppMean ρ a₂ b₂ ≤ lppMean ρ (a₁ + a₂) (b₁ + b₂)`. -/
theorem lppMean_superadd (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) (a₁ b₁ a₂ b₂ : ℕ) :
    lppMean ρ a₁ b₁ + lppMean ρ a₂ b₂ ≤ lppMean ρ (a₁ + a₂) (b₁ + b₂) := by
  let u : ℤ × ℤ := (0, 0)
  let w : ℤ × ℤ := (a₁, b₁)
  let v : ℤ × ℤ := (((a₁ + a₂ : ℕ) : ℤ), ((b₁ + b₂ : ℕ) : ℤ))
  have huw : gridLe u w := gridLe_iff.mpr ⟨Nat.cast_nonneg a₁, Nat.cast_nonneg b₁⟩
  have hwv : gridLe w v := gridLe_iff.mpr ⟨by dsimp [w, v]; omega, by dsimp [w, v]; omega⟩
  have hshift : ∫ ω, gridLPP ω w v ∂lppMeasure ρ = lppMean ρ a₂ b₂ := by
    have hid := identDistrib_gridLPP_shift ρ (0, 0) (a₂, b₂) (a₁, b₁)
    have hw_eq : ((0, 0) : ℤ × ℤ) + ((a₁ : ℤ), (b₁ : ℤ)) = w := by ext <;> simp [w]
    have hv_eq : ((a₂ : ℤ), (b₂ : ℤ)) + ((a₁ : ℤ), (b₁ : ℤ)) = v := by
      ext <;> simp [v, Nat.cast_add, add_comm]
    rw [hw_eq, hv_eq] at hid
    exact hid.symm.integral_eq
  rw [lppMean_def, ← hshift, lppMean_def,
    ← integral_add (integrable_gridLPP ρ h_nonneg hα h_exp u w)
      (integrable_gridLPP ρ h_nonneg hα h_exp w v)]
  exact integral_mono
    ((integrable_gridLPP ρ h_nonneg hα h_exp u w).add
      (integrable_gridLPP ρ h_nonneg hα h_exp w v))
    (integrable_gridLPP ρ h_nonneg hα h_exp u v)
    fun ω ↦ gridLPP_superadd ω huw hwv

/-- Jensen inequality for the moment-generating function of `gridLPP ω (0, 0) (a, b)`. -/
theorem exp_mul_lppMean_le_integral_exp (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ)
    (a b : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hcα : c ≤ α) :
    Real.exp (c * lppMean ρ a b) ≤
      ∫ ω, Real.exp (c * gridLPP ω (0, 0) (a, b)) ∂lppMeasure ρ := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (c * x)) :=
    convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ c)
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (c * x)) Set.univ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact hconv.map_integral_le hcont isClosed_univ (Filter.Eventually.of_forall fun _ ↦ trivial)
    (integrable_gridLPP ρ h_nonneg hα h_exp (0, 0) (a, b))
    (integrable_exp_mul_gridLPP ρ h_nonneg hα h_exp (0, 0) (a, b) hc0 hcα)

/-- Linear and combinatorial entropy upper bound on `lppMean ρ a b` for `0 < c ≤ α`. -/
theorem lppMean_le_log_choose_add_mul_log_div (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ)
    (a b : ℕ) {c : ℝ} (hc0 : 0 < c) (hcα : c ≤ α) :
    lppMean ρ a b ≤
      (Real.log ((a + b).choose a) +
        (a + b : ℝ) * Real.log (∫ r, Real.exp (c * max r 0) ∂ρ)) / c := by
  have hcomb := (exp_mul_lppMean_le_integral_exp ρ h_nonneg hα h_exp a b hc0.le hcα).trans
    (integral_exp_mul_gridLPP_le ρ h_nonneg hα h_exp a b hc0.le hcα)
  have hchoose_pos : (0 : ℝ) < ((a + b).choose a : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
  have hint_max := integrable_exp_mul_max_zero_of_le h_nonneg hcα h_exp
  have hmgf_one : (1 : ℝ) ≤ ∫ r, Real.exp (c * max r 0) ∂ρ := by
    have h1 : (1 : ℝ) = ∫ _r, (1 : ℝ) ∂ρ := by simp
    rw [h1]
    exact integral_mono (integrable_const 1) hint_max fun r ↦
      Real.one_le_exp (mul_nonneg hc0.le (le_max_right r 0))
  have hmgf_pos : 0 < ∫ r, Real.exp (c * max r 0) ∂ρ := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_mul hchoose_pos.ne' (pow_pos hmgf_pos _).ne', Real.log_pow] at hlog
  rw [le_div_iff₀ hc0]
  push_cast at hlog
  linarith

private lemma zero_mem_interior_integrableExpSet_of_nonneg {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) :
    (0 : ℝ) ∈ interior (integrableExpSet id ρ) := by
  refine mem_interior.mpr ⟨Set.Iio α, fun t (ht : t < α) ↦ ?_, isOpen_Iio, hα⟩
  change Integrable (fun r ↦ Real.exp (t * r)) ρ
  by_cases ht0 : t ≤ 0
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [h_nonneg] with r hr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht0 hr)
  · push Not at ht0
    refine h_exp.mono' (by fun_prop) ?_
    filter_upwards [h_nonneg] with r hr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.le hr)

/-- Derivative of the cumulant-generating function `c ↦ log (∫ r, exp (c * r) ∂ρ)` at `0` equals
the mean `∫ r, r ∂ρ` whenever weights are a.s. non-negative with a positive exponential moment. -/
theorem hasDerivAt_log_integral_exp_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) :
    HasDerivAt (fun c : ℝ ↦ Real.log (∫ r, Real.exp (c * r) ∂ρ)) (∫ r, r ∂ρ) 0 := by
  have h0 := zero_mem_interior_integrableExpSet_of_nonneg h_nonneg hα h_exp
  have hd := (analyticAt_cgf h0).differentiableAt.hasDerivAt
  have hfn : cgf id ρ = fun c : ℝ ↦ Real.log (∫ r, Real.exp (c * r) ∂ρ) := by
    ext c; simp [cgf, mgf]
  have hval : deriv (cgf id ρ) 0 = ∫ r, r ∂ρ := by
    simpa using deriv_cgf_zero h0
  rwa [hval, hfn] at hd

/-- Right-hand limit of `(log ∫ r, exp (c * r) ∂ρ) / c` as `c → 0⁺` equals the mean `∫ r, r ∂ρ`. -/
theorem tendsto_log_integral_exp_div_zero_right (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) :
    Tendsto (fun c : ℝ ↦ Real.log (∫ r, Real.exp (c * r) ∂ρ) / c)
      (𝓝[>] 0) (𝓝 (∫ r, r ∂ρ)) := by
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_log_integral_exp_zero ρ h_nonneg hα h_exp)
  have h0 : Real.log (∫ r : ℝ, Real.exp ((0 : ℝ) * r) ∂ρ) = 0 := by simp
  have heq : (fun t : ℝ ↦ t⁻¹ • (Real.log (∫ r, Real.exp ((0 + t) * r) ∂ρ) -
      Real.log (∫ r, Real.exp ((0 : ℝ) * r) ∂ρ))) =
      fun c : ℝ ↦ Real.log (∫ r, Real.exp (c * r) ∂ρ) / c := by
    ext c; rw [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  rw [heq] at hsl
  exact hsl.mono_left (nhdsWithin_mono 0 fun c (hc : 0 < c) ↦ hc.ne')

/-- Right-hand limit of `(log ∫ r, exp (c * max r 0) ∂ρ) / c` as `c → 0⁺` equals `∫ r, r ∂ρ`. -/
theorem tendsto_log_integral_exp_max_zero_div_zero_right (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) :
    Tendsto (fun c : ℝ ↦ Real.log (∫ r, Real.exp (c * max r 0) ∂ρ) / c)
      (𝓝[>] 0) (𝓝 (∫ r, r ∂ρ)) := by
  have heq : (fun c : ℝ ↦ Real.log (∫ r, Real.exp (c * max r 0) ∂ρ) / c) =
      fun c : ℝ ↦ Real.log (∫ r, Real.exp (c * r) ∂ρ) / c := by
    ext c; rw [integral_exp_mul_max_zero_eq h_nonneg c]
  rw [heq]
  exact tendsto_log_integral_exp_div_zero_right ρ h_nonneg hα h_exp

end MomentsAndMGF

/-! ### 2. Uniform Exponential Upper-Tail Concentration Above `lppMean` -/

section UpperTailConcentration

private def truncWeight (M : ℝ) (ω : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  fun z ↦ min (max (ω z) 0) M

private def excWeight (M : ℝ) (ω : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  fun z ↦ max (ω z - M) 0

private lemma max_zero_eq_trunc_add_exc {M : ℝ} (hM : 0 ≤ M) (r : ℝ) :
    max r 0 = min (max r 0) M + max (r - M) 0 := by
  by_cases hr0 : r ≤ 0
  · rw [max_eq_right hr0, max_eq_right (by linarith), min_eq_left hM, add_zero]
  · push Not at hr0
    rw [max_eq_left hr0.le]
    by_cases hrM : r ≤ M
    · rw [min_eq_left hrM, max_eq_right (by linarith), add_zero]
    · push Not at hrM
      rw [min_eq_right hrM.le, max_eq_left (by linarith)]; ring

private def sliceSite (L a : ℕ) (s : Fin L) (k : Fin (a + 1)) : ℤ × ℤ :=
  ((k.1 : ℤ), (s.1 : ℤ) + 1 - (k.1 : ℤ))

private lemma sliceSite_sum (L a : ℕ) (s : Fin L) (k : Fin (a + 1)) :
    (sliceSite L a s k).1 + (sliceSite L a s k).2 = (s.1 : ℤ) + 1 := by
  dsimp [sliceSite]; ring

private lemma sliceSite_eq_iff {L a : ℕ} {s₁ s₂ : Fin L} {k₁ k₂ : Fin (a + 1)} :
    sliceSite L a s₁ k₁ = sliceSite L a s₂ k₂ ↔ s₁ = s₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hk⟩ ↦ by rw [hs, hk]⟩
  have hk_int : (k₁.1 : ℤ) = (k₂.1 : ℤ) := congrArg Prod.fst h
  have hsum : (sliceSite L a s₁ k₁).1 + (sliceSite L a s₁ k₁).2 =
      (sliceSite L a s₂ k₂).1 + (sliceSite L a s₂ k₂).2 := congrArg (fun p ↦ p.1 + p.2) h
  rw [sliceSite_sum, sliceSite_sum] at hsum
  have hs_int : (s₁.1 : ℤ) = (s₂.1 : ℤ) := by linarith
  exact ⟨Fin.ext (Int.ofNat.inj hs_int), Fin.ext (Int.ofNat.inj hk_int)⟩

private noncomputable def sliceRecon (L a : ℕ) (M : ℝ)
    (y : Fin L → Fin (a + 1) → ℝ) (z : ℤ × ℤ) : ℝ :=
  if h : 1 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ (L : ℤ) ∧ 0 ≤ z.1 ∧ z.1 ≤ (a : ℤ) then
    min (max (y ⟨(z.1 + z.2 - 1).toNat, by omega⟩ ⟨z.1.toNat, by omega⟩) 0) M
  else 0

private noncomputable def sliceLPP (a b : ℕ) (M : ℝ)
    (y : Fin (a + b) → Fin (a + 1) → ℝ) : ℝ :=
  gridLPP (sliceRecon (a + b) a M y) (0, 0) (a, b)

private lemma sliceLPP_comp_eval (a b : ℕ) (M : ℝ) (ω : ℤ × ℤ → ℝ) :
    sliceLPP a b M (fun s k ↦ ω (sliceSite (a + b) a s k)) =
      gridLPP (truncWeight M ω) (0, 0) (a, b) := by
  refine gridLPP_congr fun z hz ↦ ?_
  obtain ⟨hne, h0z, hzab⟩ := mem_lppBoxTail.mp hz
  obtain ⟨hz1, _⟩ := gridLe_iff.mp h0z
  obtain ⟨hza, _⟩ := gridLe_iff.mp hzab
  have hsum_lo : 1 ≤ z.1 + z.2 := by
    by_contra hlt; exact hne (Prod.ext (by omega) (by omega))
  have hsum_hi : z.1 + z.2 ≤ ((a + b : ℕ) : ℤ) := by
    have := sum_coords_le_of_mem_lppBoxTail hz; push_cast; omega
  have hcond : 1 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ ((a + b : ℕ) : ℤ) ∧ 0 ≤ z.1 ∧ z.1 ≤ (a : ℤ) :=
    ⟨hsum_lo, hsum_hi, hz1, hza⟩
  dsimp only [sliceRecon, truncWeight]
  split_ifs
  have hsite :
      sliceSite (a + b) a ⟨(z.1 + z.2 - 1).toNat, by omega⟩ ⟨z.1.toNat, by omega⟩ = z :=
    Prod.ext (by dsimp [sliceSite]; omega) (by dsimp [sliceSite]; omega)
  rw [hsite]

private lemma measurable_sliceLPP (a b : ℕ) (M : ℝ) :
    Measurable (sliceLPP a b M) := by
  refine measurable_gridLPP (fun z ↦ ?_) (0, 0) (a, b)
  by_cases h : 1 ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ ((a + b : ℕ) : ℤ) ∧ 0 ≤ z.1 ∧ z.1 ≤ (a : ℤ)
  · have heq : (fun y : Fin (a + b) → Fin (a + 1) → ℝ ↦ sliceRecon (a + b) a M y z) =
        fun y ↦ min (max (y ⟨(z.1 + z.2 - 1).toNat, by omega⟩ ⟨z.1.toNat, by omega⟩) 0) M := by
      ext y; dsimp only [sliceRecon]; split_ifs; rfl
    rw [heq]
    exact (((measurable_pi_apply _).comp (measurable_pi_apply _)).max measurable_const).min
      measurable_const
  · have heq : (fun y : Fin (a + b) → Fin (a + 1) → ℝ ↦ sliceRecon (a + b) a M y z) =
        fun _ ↦ 0 := by
      ext y; dsimp only [sliceRecon]; split_ifs; rfl
    rw [heq]
    exact measurable_const

private lemma sliceRecon_nonneg_and_le {L a : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (y : Fin L → Fin (a + 1) → ℝ) (z : ℤ × ℤ) :
    0 ≤ sliceRecon L a M y z ∧ sliceRecon L a M y z ≤ M := by
  dsimp only [sliceRecon]
  split_ifs with h
  · exact ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩
  · exact ⟨le_rfl, hM⟩

private lemma hasBoundedDifferences_sliceLPP (a b : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    HasBoundedDifferences (sliceLPP a b M) (fun _ : Fin (a + b) ↦ M) := by
  rw [hasBoundedDifferences_iff]
  have step : ∀ (s : Fin (a + b)) (y y' : Fin (a + b) → Fin (a + 1) → ℝ),
      (∀ t, t ≠ s → y t = y' t) → sliceLPP a b M y - sliceLPP a b M y' ≤ M := by
    intro s y y' hy
    have huv : gridLe (0, 0) ((a : ℤ), (b : ℤ)) :=
      gridLe_iff.mpr ⟨Nat.cast_nonneg a, Nat.cast_nonneg b⟩
    obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP (sliceRecon (a + b) a M y) huv
    have hle' : gridPathWeight (sliceRecon (a + b) a M y') γ ≤ sliceLPP a b M y' :=
      pathWeight_le_gridLPP _ hγ
    have hw1 := gridPathWeight_eq_sum_toFinset hγ (sliceRecon (a + b) a M y)
    have hw2 := gridPathWeight_eq_sum_toFinset hγ (sliceRecon (a + b) a M y')
    have hdiff : sliceLPP a b M y - sliceLPP a b M y' ≤
        ∑ z ∈ γ.tail.toFinset,
          (sliceRecon (a + b) a M y z - sliceRecon (a + b) a M y' z) := by
      rw [Finset.sum_sub_distrib]; dsimp only [sliceLPP] at hle' ⊢; linarith
    have hr : s.1 + 1 < γ.length := by rw [hγ.length_eq]; omega
    have hsum_r : (γ[s.1 + 1]).1 + (γ[s.1 + 1]).2 = (s.1 : ℤ) + 1 := by
      simpa [add_comm] using hγ.sum_coords_getElem hr
    have hterm_le : ∀ z ∈ γ.tail.toFinset,
        sliceRecon (a + b) a M y z - sliceRecon (a + b) a M y' z ≤
          if z = γ[s.1 + 1] then M else 0 := by
      intro z hz
      split_ifs with hzs
      · linarith [(sliceRecon_nonneg_and_le hM y z).2, (sliceRecon_nonneg_and_le hM y' z).1]
      · have hz_mem : z ∈ γ := List.mem_of_mem_tail (List.mem_toFinset.mp hz)
        have hsum_ne : z.1 + z.2 ≠ (s.1 : ℤ) + 1 := fun hsum_eq ↦
          hzs (hγ.eq_getElem_of_mem_sum_coords hz_mem hr (hsum_r.trans hsum_eq.symm)).symm
        have heq_rec : sliceRecon (a + b) a M y z = sliceRecon (a + b) a M y' z := by
          dsimp only [sliceRecon]
          split_ifs with hc
          · have ht_ne : (⟨(z.1 + z.2 - 1).toNat, by omega⟩ : Fin (a + b)) ≠ s := by
              intro hteq
              have hval := congrArg Fin.val hteq
              dsimp only at hval; omega
            rw [hy _ ht_ne]
          · rfl
        linarith
    refine (hdiff.trans (Finset.sum_le_sum hterm_le)).trans ?_
    by_cases hmem : γ[s.1 + 1] ∈ γ.tail.toFinset <;> simp [hmem, hM]
  intro s y y' hy
  exact abs_sub_le_iff.mpr ⟨step s y y' hy, step s y' y fun t ht ↦ (hy t ht).symm⟩

private lemma map_sliceEval_eq_pi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (L a : ℕ) :
    (lppMeasure ρ).map (fun ω (s : Fin L) (k : Fin (a + 1)) ↦ ω (sliceSite L a s k)) =
      Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin (a + 1) ↦ ρ := by
  let X : Fin L → (ℤ × ℤ → ℝ) → (Fin (a + 1) → ℝ) :=
    fun s ω k ↦ ω (sliceSite L a s k)
  have hX_meas : ∀ s, Measurable (X s) :=
    fun _ ↦ Measurable.of_eval fun k ↦ measurable_pi_apply (sliceSite L a _ k)
  have hX_indep : iIndepFun X (lppMeasure ρ) := by
    refine iIndepFun_of_dependsOn ρ hX_meas (S := fun s ↦ Set.range (sliceSite L a s))
      (fun _ _ _ hω ↦ funext fun k ↦ hω _ ⟨k, rfl⟩) (fun s₁ s₂ hne ↦ ?_)
    refine Set.disjoint_left.mpr fun p ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ?_
    have hs1 := sliceSite_sum L a s₁ k₁
    have hs2 := sliceSite_sum L a s₂ k₂
    rw [hk₁] at hs1; rw [hk₂] at hs2
    exact hne (Fin.ext (by omega))
  have hX_law : ∀ s : Fin L, (lppMeasure ρ).map (X s) = Measure.pi fun _ : Fin (a + 1) ↦ ρ := by
    intro s
    let Y : Fin (a + 1) → (ℤ × ℤ → ℝ) → ℝ := fun k ω ↦ ω (sliceSite L a s k)
    have hY_indep : iIndepFun Y (lppMeasure ρ) := by
      refine iIndepFun_of_dependsOn ρ (fun _ ↦ measurable_pi_apply _)
        (S := fun k ↦ {sliceSite L a s k})
        (fun _ _ _ hω ↦ hω _ (Set.mem_singleton _)) (fun k₁ k₂ hne ↦ ?_)
      exact Set.disjoint_singleton.mpr fun heq ↦ hne (sliceSite_eq_iff.mp heq).2
    have hmapY := (iIndepFun_iff_map_fun_eq_pi_map
      fun _ ↦ (measurable_pi_apply _).aemeasurable).mp hY_indep
    have hmarg : (fun k : Fin (a + 1) ↦ (lppMeasure ρ).map (Y k)) = fun _ ↦ ρ :=
      funext fun k ↦ map_eval_lppMeasure ρ (sliceSite L a s k)
    simpa [X, Y, hmarg] using hmapY
  have hmapX := (iIndepFun_iff_map_fun_eq_pi_map fun s ↦ (hX_meas s).aemeasurable).mp hX_indep
  simpa [hX_law] using hmapX

private lemma measureReal_truncWeight_upper_tail (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α : ℝ} (hα : 0 < α)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) {a b : ℕ} (hab : 1 ≤ a + b) :
    (lppMeasure ρ).real
      {ω | lppMean ρ a b + (ε / 2) * (a + b : ℝ) ≤
        gridLPP (truncWeight M ω) (0, 0) (a, b)} ≤
      Real.exp (-(ε ^ 2 / (2 * M ^ 2)) * (a + b : ℝ)) := by
  let L := a + b
  let μ_s : Fin L → Measure (Fin (a + 1) → ℝ) := fun _ ↦ Measure.pi fun _ : Fin (a + 1) ↦ ρ
  let Φ : (ℤ × ℤ → ℝ) → (Fin L → Fin (a + 1) → ℝ) :=
    fun ω s k ↦ ω (sliceSite L a s k)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hΦ_map : (lppMeasure ρ).map Φ = Measure.pi μ_s := map_sliceEval_eq_pi ρ L a
  have hF_meas : Measurable (sliceLPP a b M) := measurable_sliceLPP a b M
  have hbd : HasBoundedDifferences (sliceLPP a b M) (fun _ : Fin L ↦ M) :=
    hasBoundedDifferences_sliceLPP a b hM.le
  have hint_pi : Integrable (sliceLPP a b M) (Measure.pi μ_s) := hbd.integrable μ_s hF_meas
  have hmean_eq : ∫ y, sliceLPP a b M y ∂Measure.pi μ_s =
      ∫ ω, gridLPP (truncWeight M ω) (0, 0) (a, b) ∂lppMeasure ρ := by
    rw [← hΦ_map, integral_map hΦ_meas.aemeasurable hF_meas.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ sliceLPP_comp_eval a b M ω)
  have htrunc_int : Integrable (fun ω ↦ gridLPP (truncWeight M ω) (0, 0) (a, b))
      (lppMeasure ρ) :=
    ((hΦ_map ▸ hint_pi).comp_measurable hΦ_meas).congr
      (Filter.Eventually.of_forall fun ω ↦ sliceLPP_comp_eval a b M ω)
  have hmean_le : ∫ y, sliceLPP a b M y ∂Measure.pi μ_s ≤ lppMean ρ a b := by
    rw [hmean_eq, lppMean_def]
    refine integral_mono_ae htrunc_int (integrable_gridLPP ρ h_nonneg hα h_exp (0, 0) (a, b)) ?_
    filter_upwards [ae_forall_nonneg_lppMeasure h_nonneg] with ω hω
    refine gridLPP_mono_weights fun p _ ↦ ?_
    dsimp only [truncWeight]; rw [max_eq_left (hω p)]; exact min_le_left _ _
  let E : Set (Fin L → Fin (a + 1) → ℝ) :=
    {y | (ε / 2) * (a + b : ℝ) ≤ sliceLPP a b M y - ∫ y', sliceLPP a b M y' ∂Measure.pi μ_s}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (hF_meas.sub measurable_const)
  have hsub : {ω | lppMean ρ a b + (ε / 2) * (a + b : ℝ) ≤
      gridLPP (truncWeight M ω) (0, 0) (a, b)} ⊆ Φ ⁻¹' E := by
    intro ω hω
    change (ε / 2) * (a + b : ℝ) ≤
      sliceLPP a b M (fun s k ↦ ω (sliceSite L a s k)) -
        ∫ y', sliceLPP a b M y' ∂Measure.pi μ_s
    rw [sliceLPP_comp_eval a b M ω]
    rw [Set.mem_ofPred_eq] at hω
    linarith
  have hmcd := hbd.measureReal_sub_integral_ge_le μ_s hF_meas
    (ε := (ε / 2) * (a + b : ℝ)) (by positivity)
  have hprob : (lppMeasure ρ).real
      {ω | lppMean ρ a b + (ε / 2) * (a + b : ℝ) ≤
        gridLPP (truncWeight M ω) (0, 0) (a, b)} ≤ (Measure.pi μ_s).real E := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
    simp only [Measure.real, ← Measure.map_apply hΦ_meas hE_meas, hΦ_map]
  refine hprob.trans (hmcd.trans_eq ?_)
  have hL_pos : (0 : ℝ) < (a + b : ℝ) := by exact_mod_cast (show 0 < a + b by omega)
  have hsum_sq : (∑ _ : Fin L, M ^ 2) = (a + b : ℝ) * M ^ 2 := by simp [L, Nat.cast_add]
  congr 1; rw [hsum_sq]; field_simp [hL_pos.ne', hM.ne']

private def coarsePrefix {q K : ℕ} (δ : Fin q → Fin (K + 1)) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | j + 1 =>
    if hj : j < q then
      ((coarsePrefix δ j).1 + (δ ⟨j, hj⟩ : ℤ),
        (coarsePrefix δ j).2 + (K : ℤ) - (δ ⟨j, hj⟩ : ℤ))
    else coarsePrefix δ j

private def coarsePt (a b K : ℕ) (δ : Fin ((a + b) / K) → Fin (K + 1)) (j : ℕ) : ℤ × ℤ :=
  if j ≤ (a + b) / K then coarsePrefix δ j else ((a : ℤ), (b : ℤ))

private lemma coarsePrefix_sum {q K : ℕ} (δ : Fin q → Fin (K + 1)) :
    ∀ {j : ℕ}, j ≤ q → (coarsePrefix δ j).1 + (coarsePrefix δ j).2 = (j * K : ℤ)
  | 0, _ => by simp [coarsePrefix]
  | j + 1, hj => by
    have hjlt : j < q := by omega
    dsimp only [coarsePrefix]
    split_ifs
    have ih := coarsePrefix_sum δ (Nat.le_of_lt hjlt)
    dsimp only; push_cast; linarith

private lemma card_lppBoxTail_le_of_sum_diff_le {u v : ℤ × ℤ} {K : ℕ}
    (hsum : (v.1 + v.2) - (u.1 + u.2) ≤ (K : ℤ)) :
    (lppBoxTail u v).card ≤ (K + 1) ^ 2 := by
  refine (Finset.card_le_card (lppBoxTail_subset_lppBox u v)).trans ?_
  rw [lppBox_def, Finset.card_product]
  by_cases huv : gridLe u v
  · obtain ⟨h1, h2⟩ := gridLe_iff.mp huv
    rw [Int.card_Icc, Int.card_Icc]
    have hc1 : (v.1 + 1 - u.1).toNat ≤ K + 1 := by omega
    have hc2 : (v.2 + 1 - u.2).toNat ≤ K + 1 := by omega
    simpa [sq] using Nat.mul_le_mul hc1 hc2
  · rw [gridLe_iff, not_and_or] at huv
    rcases huv with h1 | h2 <;> push Not at *
    · simp [Finset.Icc_eq_empty_of_lt h1]
    · simp [Finset.Icc_eq_empty_of_lt h2]

private lemma card_coarseUnion_le (a b : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (δ : Fin ((a + b) / K) → Fin (K + 1)) :
    (Finset.univ.biUnion fun j : Fin ((a + b) / K + 1) ↦
      lppBoxTail (coarsePt a b K δ j.1) (coarsePt a b K δ (j.1 + 1))).card ≤
      ((a + b) / K + 1) * (K + 1) ^ 2 := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ card_lppBoxTail_le_of_sum_diff_le (K := K) ?_).trans_eq ?_
  · have hj_le : j.1 ≤ (a + b) / K := Nat.lt_succ_iff.mp j.2
    have hs1 : (coarsePt a b K δ j.1).1 + (coarsePt a b K δ j.1).2 = (j.1 * K : ℤ) := by
      rw [coarsePt, ite_eq_left_iff.mpr fun h ↦ (h hj_le).elim, coarsePrefix_sum δ hj_le]
    rw [hs1]
    by_cases hjlt : j.1 < (a + b) / K
    · have hs2 : (coarsePt a b K δ (j.1 + 1)).1 + (coarsePt a b K δ (j.1 + 1)).2 =
          ((j.1 * K + K : ℕ) : ℤ) := by
        rw [coarsePt, ite_eq_left_iff.mpr fun h ↦ (h (Nat.succ_le_of_lt hjlt)).elim,
          coarsePrefix_sum δ (Nat.succ_le_of_lt hjlt)]
        push_cast; ring
      rw [hs2]; push_cast; linarith
    · have hjeq : j.1 = (a + b) / K := by omega
      have hs2 : coarsePt a b K δ (j.1 + 1) = ((a : ℤ), (b : ℤ)) := by
        rw [coarsePt, ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [hs2, hjeq]
      have hdiv := Nat.div_add_mod (a + b) K
      have hmod : (a + b) % K < K := Nat.mod_lt (a + b) (by omega)
      have hle_nat : a + b ≤ ((a + b) / K) * K + K := by
        have := Nat.mul_comm K ((a + b) / K); omega
      have hle_int : ((a + b : ℕ) : ℤ) ≤ (((a + b) / K * K + K : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hle_nat
      dsimp only; push_cast at hle_int ⊢; linarith
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma exists_coarseSkeleton_subset {a b K : ℕ} (hK : 1 ≤ K) {γ : List (ℤ × ℤ)}
    (hγ : IsUpRightPath (0, 0) (a, b) γ) :
    ∃ δ : Fin ((a + b) / K) → Fin (K + 1),
      γ.tail.toFinset ⊆ Finset.univ.biUnion fun j : Fin ((a + b) / K + 1) ↦
        lppBoxTail (coarsePt a b K δ j.1) (coarsePt a b K δ (j.1 + 1)) := by
  have hlen : γ.length = a + b + 1 := by rw [hγ.length_eq]; omega
  have hidx : ∀ j ≤ (a + b) / K, j * K < γ.length := fun j hj ↦ by
    have := (Nat.mul_le_mul_right K hj).trans (Nat.div_mul_le_self (a + b) K); omega
  let δ : Fin ((a + b) / K) → Fin (K + 1) := fun j ↦
    ⟨((γ[(j.1 + 1) * K]'(hidx (j.1 + 1) j.2)).1 -
      (γ[j.1 * K]'(hidx j.1 (Nat.le_of_lt j.2))).1).toNat, by
      have hm := hγ.mono_getElem (Nat.mul_le_mul_right K (Nat.le_add_right j.1 1))
        (hidx (j.1 + 1) j.2)
      have hs1 := hγ.sum_coords_getElem (hidx j.1 (Nat.le_of_lt j.2))
      have hs2 := hγ.sum_coords_getElem (hidx (j.1 + 1) j.2)
      have hmul : (((j.1 + 1) * K : ℕ) : ℤ) = ((j.1 * K : ℕ) : ℤ) + (K : ℤ) := by
        rw [Nat.succ_mul]; push_cast; rfl
      rw [hmul] at hs2
      have ⟨h1, h2⟩ := gridLe_iff.mp hm
      dsimp only at hs1 hs2 h1 h2
      omega⟩
  have hpt_eq : ∀ j : ℕ, (hj : j ≤ (a + b) / K) →
      coarsePt a b K δ j = γ[j * K]'(hidx j hj) := by
    intro j hj
    rw [coarsePt, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    induction j with
    | zero => simp [coarsePrefix, hγ.getElem_zero]
    | succ j ih =>
      have hjlt : j < (a + b) / K := Nat.lt_of_succ_le hj
      dsimp only [coarsePrefix]
      split_ifs
      rw [ih (Nat.le_of_lt hjlt)]
      have hm := hγ.mono_getElem (Nat.mul_le_mul_right K (Nat.le_add_right j 1)) (hidx (j + 1) hj)
      have hs1 := hγ.sum_coords_getElem (hidx j (Nat.le_of_lt hjlt))
      have hs2 := hγ.sum_coords_getElem (hidx (j + 1) hj)
      have hmul : (((j + 1) * K : ℕ) : ℤ) = ((j * K : ℕ) : ℤ) + (K : ℤ) := by
        rw [Nat.succ_mul]; push_cast; rfl
      rw [hmul] at hs2
      have h1 := (gridLe_iff.mp hm).1
      dsimp only at hs1 hs2 h1
      have hdx : (δ ⟨j, hjlt⟩ : ℤ) =
          (γ[(j + 1) * K]'(hidx (j + 1) hj)).1 - (γ[j * K]'(hidx j (Nat.le_of_lt hjlt))).1 := by
        dsimp [δ]; omega
      exact Prod.ext (by linarith) (by dsimp; linarith)
  refine ⟨δ, fun z hz ↦ ?_⟩
  have hz_tail : z ∈ γ.tail := List.mem_toFinset.mp hz
  have ⟨r, hr, hzr, hr1⟩ : ∃ (r : ℕ) (hr : r < γ.length), γ[r] = z ∧ 1 ≤ r := by
    cases γ with
    | nil => exact (hγ.ne_nil rfl).elim
    | cons _ xs =>
      simp only [List.tail_cons] at hz_tail
      obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz_tail
      exact ⟨i + 1, by simp only [List.length_cons]; omega, hzi, Nat.succ_pos i⟩
  rw [Finset.mem_biUnion]
  by_cases hrq : r ≤ ((a + b) / K) * K
  · have hjlt : (r - 1) / K < (a + b) / K :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by omega)
    refine ⟨⟨(r - 1) / K, Nat.lt_succ_of_lt hjlt⟩, Finset.mem_univ _, ?_⟩
    have hj_lo : ((r - 1) / K) * K < r := by
      have := Nat.div_mul_le_self (r - 1) K; omega
    have hj_hi : r ≤ ((r - 1) / K + 1) * K := by
      have hdiv := Nat.div_add_mod (r - 1) K
      have hmod := Nat.mod_lt (r - 1) (by omega : 0 < K)
      have := Nat.mul_comm K ((r - 1) / K)
      rw [Nat.succ_mul]; omega
    rw [hpt_eq _ (Nat.le_of_lt hjlt), hpt_eq _ hjlt, ← hzr, mem_lppBoxTail]
    refine ⟨fun heq ↦ ?_, hγ.mono_getElem hj_lo.le hr,
      hγ.mono_getElem hj_hi (hidx _ hjlt)⟩
    have hs_r := hγ.sum_coords_getElem hr
    have hs_j := hγ.sum_coords_getElem (hidx _ (Nat.le_of_lt hjlt))
    rw [heq] at hs_r; omega
  · push Not at hrq
    refine ⟨⟨(a + b) / K, Nat.lt_succ_self _⟩, Finset.mem_univ _, ?_⟩
    have hlast_pt : coarsePt a b K δ ((a + b) / K + 1) = γ[a + b]'(by omega) := by
      rw [coarsePt, ite_eq_right_iff.mpr fun h ↦ by omega]
      simpa [hlen] using hγ.getElem_length_sub_one.symm
    rw [hpt_eq _ le_rfl, hlast_pt, ← hzr, mem_lppBoxTail]
    refine ⟨fun heq ↦ ?_, hγ.mono_getElem hrq.le hr,
      hγ.mono_getElem (by omega : r ≤ a + b) (by omega)⟩
    have hs_r := hγ.sum_coords_getElem hr
    have hs_q := hγ.sum_coords_getElem (hidx _ le_rfl)
    rw [heq] at hs_r; omega

private lemma exists_coarseStep_log_div_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ Real.log (K + 1 : ℝ) / (K : ℝ) ≤ α * ε / 8 := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (32 / (α * ε))
  let m : ℕ := max m₀ 2
  refine ⟨m ^ 2, by dsimp [m]; nlinarith [le_max_right m₀ 2], ?_⟩
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right m₀ 2
  have hm_ge : 32 / (α * ε) ≤ (m : ℝ) := hm₀.trans (by exact_mod_cast le_max_left m₀ 2)
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_le : Real.sqrt ((m : ℝ) ^ 2 + 1) ≤ 2 * (m : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hlog_le : Real.log ((m : ℝ) ^ 2 + 1) ≤ 4 * (m : ℝ) := by
    have hsq : (Real.sqrt ((m : ℝ) ^ 2 + 1)) ^ 2 = (m : ℝ) ^ 2 + 1 :=
      Real.sq_sqrt (by positivity)
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  rw [Nat.cast_pow]
  calc
    Real.log ((m : ℝ) ^ 2 + 1) / ((m : ℝ) ^ 2)
      ≤ (4 * (m : ℝ)) / ((m : ℝ) ^ 2) := div_le_div_of_nonneg_right hlog_le (by positivity)
    _ = 4 / (m : ℝ) := by field_simp [(show (m : ℝ) ≠ 0 by positivity)]
    _ ≤ α * ε / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(div_le_iff₀ (by positivity : 0 < α * ε)).mp hm_ge]

private lemma exists_threshold_mgf_pow_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ M : ℝ, 0 < M ∧
      (∫ r, Real.exp (α * max (r - M) 0) ∂ρ) ^ ((K + 1) ^ 2) ≤
        Real.exp (α * ε * (K : ℝ) / 8) := by
  let F : ℕ → ℝ → ℝ := fun n r ↦ Real.exp (α * max (r - ((n + 1 : ℕ) : ℝ)) 0)
  have hdom_int : Integrable (fun r ↦ Real.exp (α * max r 0)) ρ :=
    integrable_exp_mul_max_zero_of_le h_nonneg le_rfl h_exp
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) ρ := fun _ ↦
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_id.sub measurable_const).max
        measurable_const))).aestronglyMeasurable
  have hF_bnd : ∀ n, ∀ᵐ r ∂ρ, ‖F n r‖ ≤ Real.exp (α * max r 0) := fun n ↦
    Filter.Eventually.of_forall fun r ↦ by
      dsimp only [F]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hα.le)
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n, le_max_left r 0]) (le_max_right r 0)
  have hF_lim : ∀ᵐ r ∂ρ, Tendsto (fun n ↦ F n r) atTop (𝓝 (1 : ℝ)) := by
    refine Filter.Eventually.of_forall fun r ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge r
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
    have hrn : r ≤ (n : ℝ) := hn₀.trans (Nat.cast_le.mpr hn)
    dsimp only [F]
    rw [max_eq_right (by push_cast; linarith), mul_zero, Real.exp_zero]
  have hint_lim : Tendsto (fun n ↦ ∫ r, F n r ∂ρ) atTop (𝓝 1) := by
    simpa using tendsto_integral_of_dominated_convergence _ hF_meas hdom_int hF_bnd hF_lim
  have hpow_lim : Tendsto (fun n ↦ (∫ r, F n r ∂ρ) ^ ((K + 1) ^ 2)) atTop (𝓝 1) := by
    simpa using hint_lim.pow ((K + 1) ^ 2)
  have hexp_gt_one : (1 : ℝ) < Real.exp (α * ε * (K : ℝ) / 8) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨n, hn⟩ := (hpow_lim.eventually (Iio_mem_nhds hexp_gt_one)).exists
  exact ⟨((n + 1 : ℕ) : ℝ), by positivity, le_of_lt hn⟩

private lemma measureReal_excWeight_upper_tail (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r) {α ε M : ℝ} (hα : 0 < α) (hε : 0 < ε) (hM : 0 < M)
    (h_exp : Integrable (fun r ↦ Real.exp (α * r)) ρ) {K : ℕ} (hK : 1 ≤ K)
    (hK_log : Real.log (K + 1 : ℝ) / (K : ℝ) ≤ α * ε / 8)
    (hM_mgf : (∫ r, Real.exp (α * max (r - M) 0) ∂ρ) ^ ((K + 1) ^ 2) ≤
      Real.exp (α * ε * (K : ℝ) / 8))
    (a b : ℕ) :
    (lppMeasure ρ).real
      {ω | (ε / 2) * (a + b : ℝ) ≤ gridLPP (excWeight M ω) (0, 0) (a, b)} ≤
      Real.exp (α * ε * (K : ℝ) / 8) * Real.exp (-(α * ε / 4) * (a + b : ℝ)) := by
  let q := (a + b) / K
  let U : (Fin q → Fin (K + 1)) → Finset (ℤ × ℤ) := fun δ ↦
    Finset.univ.biUnion fun j : Fin (q + 1) ↦
      lppBoxTail (coarsePt a b K δ j.1) (coarsePt a b K δ (j.1 + 1))
  have hg_meas : Measurable fun r : ℝ ↦ max (r - M) 0 :=
    (measurable_id.sub measurable_const).max measurable_const
  have hg_int : Integrable (fun r ↦ Real.exp (α * max (r - M) 0)) ρ := by
    refine (integrable_exp_mul_max_zero_of_le h_nonneg le_rfl h_exp).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hα.le)
    exact max_le (by linarith [le_max_left r 0]) (le_max_right r 0)
  have hmgf_one : (1 : ℝ) ≤ ∫ r, Real.exp (α * max (r - M) 0) ∂ρ := by
    have h1 : (1 : ℝ) = ∫ _r, (1 : ℝ) ∂ρ := by simp
    rw [h1]
    exact integral_mono (integrable_const 1) hg_int fun _ ↦
      Real.one_le_exp (mul_nonneg hα.le (le_max_right _ _))
  have hcover : {ω : ℤ × ℤ → ℝ |
      (ε / 2) * (a + b : ℝ) ≤ gridLPP (excWeight M ω) (0, 0) (a, b)} ⊆
      ⋃ δ ∈ (Finset.univ : Finset (Fin q → Fin (K + 1))),
        {ω : ℤ × ℤ → ℝ | (ε / 2) * (a + b : ℝ) ≤ ∑ z ∈ U δ, max (ω z - M) 0} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    have huv : gridLe (0, 0) ((a : ℤ), (b : ℤ)) :=
      gridLe_iff.mpr ⟨Nat.cast_nonneg a, Nat.cast_nonneg b⟩
    obtain ⟨γ, hγ, hw⟩ := exists_geodesic_gridLPP (excWeight M ω) huv
    obtain ⟨δ, hδ_sub⟩ := exists_coarseSkeleton_subset hK hγ
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq]
    refine ⟨δ, hω.trans ?_⟩
    rw [← hw, gridPathWeight_eq_sum_toFinset hγ]
    exact Finset.sum_le_sum_of_subset_of_nonneg hδ_sub fun _ _ _ ↦ le_max_right _ _
  have hsingle : ∀ δ : Fin q → Fin (K + 1),
      (lppMeasure ρ).real
        {ω : ℤ × ℤ → ℝ | (ε / 2) * (a + b : ℝ) ≤ ∑ z ∈ U δ, max (ω z - M) 0} ≤
        Real.exp (-α * (ε / 2) * (a + b : ℝ)) *
          Real.exp ((α * ε * (K : ℝ) / 8) * ((q : ℝ) + 1)) := by
    intro δ
    obtain ⟨hS_int, hS_eq⟩ := integrable_and_integral_exp_sum_finset hg_meas hg_int (U δ)
    have hsub_exp : {ω : ℤ × ℤ → ℝ | (ε / 2) * (a + b : ℝ) ≤ ∑ z ∈ U δ, max (ω z - M) 0} ⊆
        {ω : ℤ × ℤ → ℝ | Real.exp (α * ((ε / 2) * (a + b : ℝ))) ≤
          Real.exp (α * ∑ z ∈ U δ, max (ω z - M) 0)} := fun _ hω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hα.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hS_int
      (Real.exp (α * ((ε / 2) * (a + b : ℝ))))
    have hpow_le : (∫ r, Real.exp (α * max (r - M) 0) ∂ρ) ^ (U δ).card ≤
        Real.exp ((α * ε * (K : ℝ) / 8) * ((q : ℝ) + 1)) := by
      calc
        (∫ r, Real.exp (α * max (r - M) 0) ∂ρ) ^ (U δ).card
          ≤ (∫ r, Real.exp (α * max (r - M) 0) ∂ρ) ^ ((q + 1) * (K + 1) ^ 2) :=
            pow_le_pow_right₀ hmgf_one (card_coarseUnion_le a b hK δ)
        _ = ((∫ r, Real.exp (α * max (r - M) 0) ∂ρ) ^ ((K + 1) ^ 2)) ^ (q + 1) := by
            rw [mul_comm, pow_mul]
        _ ≤ (Real.exp (α * ε * (K : ℝ) / 8)) ^ (q + 1) :=
            pow_le_pow_left₀ (by positivity) hM_mgf (q + 1)
        _ = Real.exp ((α * ε * (K : ℝ) / 8) * ((q : ℝ) + 1)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hS_eq] at hmarkov
    have hdiv := (le_div_iff₀' (Real.exp_pos (α * ((ε / 2) * (a + b : ℝ))))).mpr
      (hmarkov.trans hpow_le)
    refine (measureReal_mono hsub_exp (measure_ne_top _ _)).trans (hdiv.trans_eq ?_)
    rw [div_eq_inv_mul, ← Real.exp_neg]; congr 2; ring
  have hunion : (lppMeasure ρ).real
      {ω | (ε / 2) * (a + b : ℝ) ≤ gridLPP (excWeight M ω) (0, 0) (a, b)} ≤
      (((K + 1) ^ q : ℕ) : ℝ) *
        (Real.exp (-α * (ε / 2) * (a + b : ℝ)) *
          Real.exp ((α * ε * (K : ℝ) / 8) * ((q : ℝ) + 1))) := by
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun δ _ ↦ hsingle δ).trans_eq ?_
    simp [nsmul_eq_mul]
  refine hunion.trans ?_
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogK : Real.log (K + 1 : ℝ) ≤ (α * ε / 8) * (K : ℝ) := (div_le_iff₀ hK_pos).mp hK_log
  have hqK_le : (q : ℝ) * (K : ℝ) ≤ (a + b : ℝ) := by
    have : ((q * K : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self _ K)
    simpa [Nat.cast_mul, Nat.cast_add] using this
  have hcard_exp : (((K + 1) ^ q : ℕ) : ℝ) ≤ Real.exp ((α * ε / 8) * ((q : ℝ) * (K : ℝ))) := by
    calc
      (((K + 1) ^ q : ℕ) : ℝ)
        = (Real.exp (Real.log (K + 1 : ℝ))) ^ q := by
            rw [Real.exp_log (by positivity)]; push_cast; rfl
      _ = Real.exp ((q : ℝ) * Real.log (K + 1 : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((q : ℝ) * ((α * ε / 8) * (K : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg q))
      _ = Real.exp ((α * ε / 8) * ((q : ℝ) * (K : ℝ))) := by ring_nf
  refine (mul_le_mul_of_nonneg_right hcard_exp (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul_nn : 0 ≤ α * ε / 8 := by positivity
  nlinarith

/-- **Uniform exponential upper-tail concentration above `lppMean`**: for any probability measure
`ρ` on `ℝ` supported on `[0, ∞)` with a finite positive exponential moment, and every `ε > 0`,
there exist constants `C > 0` and `c > 0` (uniform in `a, b : ℕ`) such that for all `a, b : ℕ`
with `1 ≤ a + b`,
`ℙ(gridLPP ω (0, 0) (a, b) ≥ lppMean ρ a b + ε * (a + b)) ≤ C * exp (-c * (a + b))`. -/
theorem exists_exp_upper_tail_gridLPP_sub_lppMean (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h_nonneg : ∀ᵐ r ∂ρ, 0 ≤ r)
    (h_exp : ∃ α : ℝ, 0 < α ∧ Integrable (fun r ↦ Real.exp (α * r)) ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a b : ℕ, 1 ≤ a + b →
      (lppMeasure ρ).real
        {ω | lppMean ρ a b + ε * (a + b : ℝ) ≤ gridLPP ω (0, 0) (a, b)} ≤
        C * Real.exp (-c * (a + b : ℝ)) := by
  obtain ⟨α, hα, hint_α⟩ := h_exp
  obtain ⟨K, hK, hK_log⟩ := exists_coarseStep_log_div_le hα hε
  obtain ⟨M, hM, hM_mgf⟩ := exists_threshold_mgf_pow_le ρ h_nonneg hα hε hint_α hK
  let C₁ : ℝ := Real.exp (α * ε * (K : ℝ) / 8)
  let c₁ : ℝ := ε ^ 2 / (2 * M ^ 2)
  let c₂ : ℝ := α * ε / 4
  refine ⟨1 + C₁, min c₁ c₂, by positivity, lt_min (by positivity) (by positivity), ?_⟩
  intro a b hab
  let A_trunc : Set (ℤ × ℤ → ℝ) :=
    {ω | lppMean ρ a b + (ε / 2) * (a + b : ℝ) ≤ gridLPP (truncWeight M ω) (0, 0) (a, b)}
  let A_exc : Set (ℤ × ℤ → ℝ) :=
    {ω | (ε / 2) * (a + b : ℝ) ≤ gridLPP (excWeight M ω) (0, 0) (a, b)}
  let N_neg : Set (ℤ × ℤ → ℝ) := {ω | ¬ ∀ z : ℤ × ℤ, 0 ≤ ω z}
  have hN_null : lppMeasure ρ N_neg = 0 := ae_iff.mp (ae_forall_nonneg_lppMeasure h_nonneg)
  have hN_real : (lppMeasure ρ).real N_neg = 0 := by
    rw [Measure.real, hN_null, ENNReal.toReal_zero]
  have hsub : {ω | lppMean ρ a b + ε * (a + b : ℝ) ≤ gridLPP ω (0, 0) (a, b)} ⊆
      (A_trunc ∪ A_exc) ∪ N_neg := by
    intro ω hω
    by_cases hnn : ∀ z : ℤ × ℤ, 0 ≤ ω z
    · left
      have hdecomp : ω = truncWeight M ω + excWeight M ω := by
        ext z
        dsimp only [Pi.add_apply, truncWeight, excWeight]
        rw [← max_zero_eq_trunc_add_exc hM.le (ω z), max_eq_left (hnn z)]
      have hsubadd : gridLPP ω (0, 0) (a, b) ≤
          gridLPP (truncWeight M ω) (0, 0) (a, b) +
            gridLPP (excWeight M ω) (0, 0) (a, b) := by
        conv_lhs => rw [hdecomp]
        exact gridLPP_subadd_weights (truncWeight M ω) (excWeight M ω) (0, 0) (a, b)
      rw [Set.mem_ofPred_eq] at hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      simp only [A_trunc, A_exc, Set.mem_ofPred_eq, not_le] at hnot
      linarith
    · exact Or.inr hnn
  have hb_trunc : (lppMeasure ρ).real A_trunc ≤ Real.exp (-c₁ * (a + b : ℝ)) :=
    measureReal_truncWeight_upper_tail ρ h_nonneg hα hint_α hM hε hab
  have hb_exc : (lppMeasure ρ).real A_exc ≤ C₁ * Real.exp (-c₂ * (a + b : ℝ)) :=
    measureReal_excWeight_upper_tail ρ h_nonneg hα hε hM hint_α hK hK_log hM_mgf a b
  have hL_nn : (0 : ℝ) ≤ (a + b : ℝ) := by positivity
  have hexp1 : Real.exp (-c₁ * (a + b : ℝ)) ≤ Real.exp (-min c₁ c₂ * (a + b : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) hL_nn)
  have hexp2 : Real.exp (-c₂ * (a + b : ℝ)) ≤ Real.exp (-min c₁ c₂ * (a + b : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) hL_nn)
  have h1 := (measureReal_mono (μ := lppMeasure ρ) hsub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have h2 := add_le_add (measureReal_union_le (μ := lppMeasure ρ) A_trunc A_exc) (le_of_eq hN_real)
  have h4 := add_le_add hexp1 (mul_le_mul_of_nonneg_left hexp2 (by positivity : 0 ≤ C₁))
  linarith

end UpperTailConcentration

/-! ### 3. Bridge to `directedLastPassageTime` and Rost's Diagonal Constant `4` -/

section RostDiagonalLimit

/-- Deterministic identity relating `gridLPP ω (0, 0) (a, b)` (which excludes the start weight
`ω (0, 0)`) to the `1`-indexed `directedLastPassageTime` at `(a + 1, b + 1)` (which includes all
endpoints along `[1, a + 1] × [1, b + 1]`). -/
theorem gridLPP_nat_add_start_eq_directedLastPassageTime (ω : ℤ × ℤ → ℝ) :
    ∀ a b : ℕ,
      ω (0, 0) + gridLPP ω (0, 0) (a, b) =
        directedLastPassageTime (fun i j ↦ ω ((i : ℤ) - 1, (j : ℤ) - 1)) (a + 1) (b + 1)
  | 0, 0 => by simp [directedLastPassageTime_one_one]
  | 0, b + 1 => by
    have ih := gridLPP_nat_add_start_eq_directedLastPassageTime ω 0 b
    rw [directedLastPassageTime_one_succ, ← ih]
    have hv1 := gridLPP_vert ω (0, 0) b
    have hv2 := gridLPP_vert ω (0, 0) (b + 1)
    simp only [zero_add] at hv1 hv2
    simp only [Nat.cast_zero, hv1, hv2, Finset.sum_range_succ]
    have heq : (((b + 2 : ℕ) : ℤ) - 1) = (b : ℤ) + 1 := by omega
    simp only [Nat.cast_one, sub_self, heq]; ring
  | a + 1, 0 => by
    have ih := gridLPP_nat_add_start_eq_directedLastPassageTime ω a 0
    rw [directedLastPassageTime_succ_one, ← ih]
    have hh1 := gridLPP_horiz ω (0, 0) a
    have hh2 := gridLPP_horiz ω (0, 0) (a + 1)
    simp only [zero_add] at hh1 hh2
    simp only [Nat.cast_zero, hh1, hh2, Finset.sum_range_succ]
    have heq : (((a + 2 : ℕ) : ℤ) - 1) = (a : ℤ) + 1 := by omega
    simp only [Nat.cast_one, sub_self, heq]; ring
  | a + 1, b + 1 => by
    have ih1 := gridLPP_nat_add_start_eq_directedLastPassageTime ω a (b + 1)
    have ih2 := gridLPP_nat_add_start_eq_directedLastPassageTime ω (a + 1) b
    rw [directedLastPassageTime_succ_succ, ← ih1, ← ih2]
    have hdp := gridLPP_dp ω (u := (0, 0)) (v := (((a + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ)))
      (by dsimp; omega) (by dsimp; omega)
    have ha : (((a + 1 : ℕ) : ℤ) - 1) = (a : ℤ) := by omega
    have hb : (((b + 1 : ℕ) : ℤ) - 1) = (b : ℤ) := by omega
    have ha2 : (((a + 2 : ℕ) : ℤ) - 1) = ((a + 1 : ℕ) : ℤ) := by omega
    have hb2 : (((b + 2 : ℕ) : ℤ) - 1) = ((b + 1 : ℕ) : ℤ) := by omega
    rw [hdp, ha, hb, ha2, hb2, ← add_assoc, add_max]

private lemma isIIDExpOneWeights_lppMeasure :
    IsIIDExpOneWeights (lppMeasure (expMeasure 1))
      (fun ω i j ↦ ω ((i : ℤ) - 1, (j : ℤ) - 1)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [isIIDExpOneWeights_iff]
  refine ⟨inferInstance, fun _ _ _ _ ↦
    ⟨(measurable_pi_apply _).aemeasurable, map_eval_lppMeasure (expMeasure 1) _⟩, ?_⟩
  refine iIndepFun_of_dependsOn (expMeasure 1) (fun _ ↦ measurable_pi_apply _)
    (S := fun p : ℕ × ℕ ↦ {(((p.1 + 1 : ℕ) : ℤ) - 1, ((p.2 + 1 : ℕ) : ℤ) - 1)})
    (fun _ _ _ hω ↦ hω _ (Set.mem_singleton _)) (fun p q hne ↦ ?_)
  refine Set.disjoint_singleton.mpr fun heq ↦ hne ?_
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp only at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- **Rost diagonal law of large numbers in probability**: under `lppMeasure (expMeasure 1)`,
`|gridLPP ω (0, 0) (m, m) - 4 * m| / m → 0` in probability as `m → ∞`. -/
theorem tendsto_measureReal_abs_gridLPP_diag_sub_four_mul {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m : ℕ ↦ (lppMeasure (expMeasure 1)).real
        {ω | ε * (m : ℝ) ≤ |gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ)|})
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := lppMeasure (expMeasure 1)
  let W : (ℤ × ℤ → ℝ) → ℕ → ℕ → ℝ := fun ω i j ↦ ω ((i : ℤ) - 1, (j : ℤ) - 1)
  have hW : IsIIDExpOneWeights μ W := isIIDExpOneWeights_lppMeasure
  let η : ℝ := min (ε / 16) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C, hC, hrost⟩ :=
    IsIIDExpOneWeights.measureReal_abs_directedLastPassageTime_sub_ge_le hη0 hη1
  have h0_int : Integrable (fun ω : ℤ × ℤ → ℝ ↦ ω (0, 0)) μ := by
    have hid : Integrable (fun r : ℝ ↦ r) (μ.map (fun ω ↦ ω (0, 0))) := by
      rw [map_eval_lppMeasure (expMeasure 1) (0, 0)]
      simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
    exact hid.comp_measurable (measurable_pi_apply (0, 0))
  have habs_int : Integrable (fun ω : ℤ × ℤ → ℝ ↦ |4 - ω (0, 0)|) μ :=
    ((integrable_const (4 : ℝ)).sub h0_int).norm
  let M₀ : ℝ := max (∫ ω, |4 - ω (0, 0)| ∂μ) 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ m : ℕ, 1 ≤ m →
      μ.real {ω | ε * (m : ℝ) ≤ |gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ)|} ≤
        (C / 4 + 2 * M₀ / ε) / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hLsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 =
        4 * (m : ℝ) + 4 := by
      have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      calc
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2
          = 4 * (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 := by ring
        _ = 4 * (m : ℝ) + 4 := by rw [hsq]; push_cast; ring
    let E₁ : Set (ℤ × ℤ → ℝ) :=
      {ω | η * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
        |directedLastPassageTime (W ω) (m + 1) (m + 1) -
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2|}
    let E₂ : Set (ℤ × ℤ → ℝ) := {ω | (ε / 2) * (m : ℝ) ≤ |4 - ω (0, 0)|}
    have hsub : {ω | ε * (m : ℝ) ≤ |gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ)|} ⊆ E₁ ∪ E₂ := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      have hbij := gridLPP_nat_add_start_eq_directedLastPassageTime ω m m
      have hdiff_eq : gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ) =
          (directedLastPassageTime (W ω) (m + 1) (m + 1) - (4 * (m : ℝ) + 4)) +
            (4 - ω (0, 0)) := by dsimp [W]; linarith
      have htri : |gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ)| ≤
          |directedLastPassageTime (W ω) (m + 1) (m + 1) - (4 * (m : ℝ) + 4)| +
            |4 - ω (0, 0)| := hdiff_eq ▸ abs_add_le _ _
      have hη_le : η * (4 * (m : ℝ) + 4) ≤ (ε / 2) * (m : ℝ) := by
        have h1 : η ≤ ε / 16 := min_le_left _ _
        have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      simp only [E₁, E₂, Set.mem_ofPred_eq, hLsq, not_le] at hnot
      linarith
    have hb₁ : μ.real E₁ ≤ (C / 4) / (m : ℝ) := by
      refine (hrost hW (Nat.succ_pos m) (Nat.succ_pos m)).trans ?_
      rw [hLsq, div_le_div_iff₀ (by positivity) hm_pos]; linarith
    have hb₂ : μ.real E₂ ≤ (2 * M₀ / ε) / (m : ℝ) := by
      have hmark := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) habs_int ((ε / 2) * (m : ℝ))
      have hint_le : ∫ ω, |4 - ω (0, 0)| ∂μ ≤ M₀ := le_max_left _ 1
      have hdiv := (le_div_iff₀' (by positivity : 0 < (ε / 2) * (m : ℝ))).mpr
        (hmark.trans hint_le)
      refine hdiv.trans_eq ?_; field_simp [hε.ne', hm_pos.ne']
    have h1 := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := μ) E₁ E₂)
    linarith [add_div (C / 4) (2 * M₀ / ε) (m : ℝ)]
  have hlim_rhs : Tendsto (fun m : ℕ ↦ (C / 4 + 2 * M₀ / ε) / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C / 4 + 2 * M₀ / ε)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨1, hbound⟩) hlim_rhs

/-- **Rost diagonal expectation limit**: under `expMeasure 1`,
`lppMean (expMeasure 1) m m / m → 4` as `m → ∞`. -/
theorem tendsto_lppMean_expMeasure_one_div :
    Tendsto (fun m : ℕ ↦ lppMean (expMeasure 1) m m / (m : ℝ)) atTop (𝓝 4) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := lppMeasure (expMeasure 1)
  have h_nonneg : ∀ᵐ r ∂expMeasure 1, 0 ≤ r := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with r hr using hr.le
  have h_exp : Integrable (fun r ↦ Real.exp ((1 / 2 : ℝ) * r)) (expMeasure 1) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr (by norm_num)
  have hmgf_half : ∫ r, Real.exp ((1 / 2 : ℝ) * max r 0) ∂expMeasure 1 = 2 := by
    rw [integral_exp_mul_max_zero_eq h_nonneg (1 / 2 : ℝ)]
    have hm := TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by norm_num : (1 / 2 : ℝ) < 1)
    change mgf id (expMeasure 1) (1 / 2) = 2; rw [hm]; norm_num
  have h16_le_exp5 : (16 : ℝ) ≤ Real.exp 5 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (16 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by positivity) h2 5
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hmgf_diag : ∀ m : ℕ,
      ∫ ω, Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m)) ∂μ ≤ Real.exp (5 * (m : ℝ)) := by
    intro m
    have hb := integral_exp_mul_gridLPP_le (expMeasure 1) h_nonneg (by norm_num : (0 : ℝ) < 1 / 2)
      h_exp m m (by norm_num) le_rfl
    rw [hmgf_half] at hb
    have hpow2 : (2 : ℝ) ^ (m + m) = (4 : ℝ) ^ m := by
      rw [show m + m = 2 * m by omega, pow_mul]; norm_num
    have hch : (((m + m).choose m : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
      calc
        (((m + m).choose m : ℕ) : ℝ) ≤ ((2 ^ (m + m) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.choose_le_two_pow (m + m) m)
        _ = (4 : ℝ) ^ m := by push_cast; exact hpow2
    calc
      ∫ ω, Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m)) ∂μ
        ≤ (((m + m).choose m : ℕ) : ℝ) * (2 : ℝ) ^ (m + m) := hb
      _ ≤ (4 : ℝ) ^ m * (4 : ℝ) ^ m := by
          rw [hpow2]; exact mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (16 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      _ ≤ (Real.exp 5) ^ m := pow_le_pow_left₀ (by positivity) h16_le_exp5 m
      _ = Real.exp (5 * (m : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_measureReal_abs_gridLPP_diag_sub_four_mul hδ_pos).eventually
      (Iio_mem_nhds (by positivity : 0 < ε / 80)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (16 / ε)
  refine ⟨max (max N₁ N₂) 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ 1).trans hm
  have hmN₁ : N₁ ≤ m := ((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hm
  have hmN₂ : N₂ ≤ m := ((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h4δm_nn : 0 ≤ (4 + δ) * (m : ℝ) := by positivity
  let S : Set (ℤ × ℤ → ℝ) :=
    {ω | δ * (m : ℝ) ≤ |gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ)|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((measurable_gridLPP measurable_pi_apply (0, 0) (m, m)).sub measurable_const))
  have hX_int : Integrable (fun ω ↦ gridLPP ω (0, 0) (m, m)) μ :=
    integrable_gridLPP (expMeasure 1) h_nonneg (by norm_num : (0 : ℝ) < 1 / 2) h_exp (0, 0) (m, m)
  have hexp_int : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m))) μ :=
    integrable_exp_mul_gridLPP (expMeasure 1) h_nonneg (by norm_num : (0 : ℝ) < 1 / 2)
      h_exp (0, 0) (m, m) (by norm_num) le_rfl
  let gUp : (ℤ × ℤ → ℝ) → ℝ := fun ω ↦
    (4 + δ) * (m : ℝ) + S.indicator (fun _ ↦ 20 * (m : ℝ)) ω +
      4 * Real.exp (-5 * (m : ℝ)) * Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m))
  have hup_ae : ∀ᵐ ω ∂μ, gridLPP ω (0, 0) (m, m) ≤ gUp ω := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [gUp]
    have hind_nn : 0 ≤ S.indicator (fun _ ↦ 20 * (m : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    have hexp_nn :
        0 ≤ 4 * Real.exp (-5 * (m : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m)) := by positivity
    by_cases hx1 : gridLPP ω (0, 0) (m, m) ≤ (4 + δ) * (m : ℝ)
    · linarith
    · push Not at hx1
      by_cases hx2 : gridLPP ω (0, 0) (m, m) ≤ 20 * (m : ℝ)
      · have hmem : ω ∈ S := by
          change δ * (m : ℝ) ≤ |gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ)|
          exact (by linarith : δ * (m : ℝ) ≤ gridLPP ω (0, 0) (m, m) - 4 * (m : ℝ)).trans
            (le_abs_self _)
        rw [Set.indicator_of_mem hmem]
        linarith
      · push Not at hx2
        have h1 : gridLPP ω (0, 0) (m, m) ≤ 4 * Real.exp (gridLPP ω (0, 0) (m, m) / 4) := by
          linarith [Real.add_one_le_exp (gridLPP ω (0, 0) (m, m) / 4)]
        have h2 : (1 : ℝ) ≤ Real.exp (-5 * (m : ℝ)) *
            Real.exp (gridLPP ω (0, 0) (m, m) / 4) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        have h3 : gridLPP ω (0, 0) (m, m) ≤ 4 * Real.exp (-5 * (m : ℝ)) *
            Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m)) := by
          calc
            gridLPP ω (0, 0) (m, m) = gridLPP ω (0, 0) (m, m) * 1 := (mul_one _).symm
            _ ≤ (4 * Real.exp (gridLPP ω (0, 0) (m, m) / 4)) *
                (Real.exp (-5 * (m : ℝ)) * Real.exp (gridLPP ω (0, 0) (m, m) / 4)) :=
                mul_le_mul h1 h2 zero_le_one (by positivity)
            _ = 4 * Real.exp (-5 * (m : ℝ)) *
                Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m)) := by
                rw [show (4 * Real.exp (gridLPP ω (0, 0) (m, m) / 4)) *
                    (Real.exp (-5 * (m : ℝ)) * Real.exp (gridLPP ω (0, 0) (m, m) / 4)) =
                  4 * Real.exp (-5 * (m : ℝ)) *
                    (Real.exp (gridLPP ω (0, 0) (m, m) / 4) *
                      Real.exp (gridLPP ω (0, 0) (m, m) / 4)) by ring, ← Real.exp_add]
                congr 2; ring
        linarith
  have h_ind_int1 : Integrable (fun ω : ℤ × ℤ → ℝ ↦ S.indicator (fun _ ↦ 20 * (m : ℝ)) ω) μ :=
    (integrable_const _).indicator hS_meas
  have h_sum_int1 : Integrable
      (fun ω : ℤ × ℤ → ℝ ↦ (4 + δ) * (m : ℝ) + S.indicator (fun _ ↦ 20 * (m : ℝ)) ω) μ :=
    (integrable_const _).add h_ind_int1
  have h_tail_int : Integrable (fun ω : ℤ × ℤ → ℝ ↦
      4 * Real.exp (-5 * (m : ℝ)) * Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m))) μ :=
    hexp_int.const_mul _
  have hup_int : lppMean (expMeasure 1) m m ≤
      (4 + δ) * (m : ℝ) + 20 * (m : ℝ) * μ.real S + 4 := by
    have hgUp_int : Integrable gUp μ := h_sum_int1.add h_tail_int
    have hi : lppMean (expMeasure 1) m m ≤ ∫ ω, gUp ω ∂μ :=
      integral_mono_ae hX_int hgUp_int hup_ae
    have hgUp_eq : ∫ ω, gUp ω ∂μ =
        (4 + δ) * (m : ℝ) + 20 * (m : ℝ) * μ.real S +
          4 * Real.exp (-5 * (m : ℝ)) *
            ∫ ω, Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m)) ∂μ := by
      dsimp only [gUp]
      rw [integral_add h_sum_int1 h_tail_int, integral_add (integrable_const _) h_ind_int1,
        integral_const_mul (4 * Real.exp (-5 * (m : ℝ))),
        integral_indicator_const _ hS_meas, integral_const]
      simp only [probReal_univ, smul_eq_mul]; ring
    have htail_le : 4 * Real.exp (-5 * (m : ℝ)) *
        ∫ ω, Real.exp ((1 / 2 : ℝ) * gridLPP ω (0, 0) (m, m)) ∂μ ≤ 4 := by
      refine (mul_le_mul_of_nonneg_left (hmgf_diag m) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; simp
    linarith
  let gLo : (ℤ × ℤ → ℝ) → ℝ := fun ω ↦
    (4 - δ) * (m : ℝ) - S.indicator (fun _ ↦ (4 - δ) * (m : ℝ)) ω
  have hlo_ae : ∀ᵐ ω ∂μ, gLo ω ≤ gridLPP ω (0, 0) (m, m) := by
    filter_upwards [ae_forall_nonneg_lppMeasure h_nonneg] with ω hω
    dsimp only [gLo]
    have hx0 : 0 ≤ gridLPP ω (0, 0) (m, m) := gridLPP_nonneg fun p _ ↦ hω p
    by_cases hmem : ω ∈ S
    · rw [Set.indicator_of_mem hmem, sub_self]; exact hx0
    · rw [Set.indicator_of_notMem hmem, sub_zero]
      simp only [S, Set.mem_ofPred_eq, not_le] at hmem
      linarith [(abs_lt.mp hmem).1]
  have h_ind_int2 : Integrable (fun ω : ℤ × ℤ → ℝ ↦ S.indicator (fun _ ↦ (4 - δ) * (m : ℝ)) ω) μ :=
    (integrable_const _).indicator hS_meas
  have hlo_int : (4 - δ) * (m : ℝ) - (4 - δ) * (m : ℝ) * μ.real S ≤
      lppMean (expMeasure 1) m m := by
    have hi : ∫ ω, gLo ω ∂μ ≤ lppMean (expMeasure 1) m m :=
      integral_mono_ae ((integrable_const _).sub h_ind_int2) hX_int hlo_ae
    have hgLo_eq : ∫ ω, gLo ω ∂μ = (4 - δ) * (m : ℝ) - (4 - δ) * (m : ℝ) * μ.real S := by
      dsimp only [gLo]
      rw [integral_sub (integrable_const _) h_ind_int2, integral_indicator_const _ hS_meas]
      simp [smul_eq_mul, mul_comm]
    linarith
  have hprob_lt : μ.real S < ε / 80 := hN₁ m hmN₁
  have h4_div_lt : 4 / (m : ℝ) < ε / 4 := by
    have hm_gt : 16 / ε < (m : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hmN₂)
    rw [div_lt_iff₀ hm_pos]
    linarith [(div_lt_iff₀ hε).mp hm_gt]
  have hdiv_up : lppMean (expMeasure 1) m m / (m : ℝ) < 4 + ε := by
    have h1 := (div_le_div_iff_of_pos_right hm_pos).mpr hup_int
    have h2 : ((4 + δ) * (m : ℝ) + 20 * (m : ℝ) * μ.real S + 4) / (m : ℝ) =
        4 + δ + 20 * μ.real S + 4 / (m : ℝ) := by field_simp [hm_pos.ne']
    rw [h2] at h1; linarith
  have hdiv_lo : 4 - ε < lppMean (expMeasure 1) m m / (m : ℝ) := by
    have h1 := (div_le_div_iff_of_pos_right hm_pos).mpr hlo_int
    have h2 : ((4 - δ) * (m : ℝ) - (4 - δ) * (m : ℝ) * μ.real S) / (m : ℝ) =
        4 - δ - (4 - δ) * μ.real S := by field_simp [hm_pos.ne']
    rw [h2] at h1
    have hprod_le : (4 - δ) * μ.real S ≤ 4 * (ε / 80) := by
      nlinarith [measureReal_nonneg (μ := μ) (s := S)]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end RostDiagonalLimit

end PaperLib.ProbabilityTheory
