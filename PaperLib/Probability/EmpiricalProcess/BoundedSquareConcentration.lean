module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Empirical Concentration for Bounded Function Classes and Cube Covers

Hoeffding's inequality for i.i.d. bounded functions on finite product measures, uniform
concentration over bounded function classes via finite sup-norm nets, explicit coordinate-grid
$\ell^\infty$ covers of hypercubes $[-C, C]^d$, and diagonal empirical realization of bounded
population approximants.

## Main declarations

- `ProbabilityTheory.hoeffding_iid_avg_abs_ge_le`, `ProbabilityTheory.hoeffding_iid_avg_nonneg_le`,
  `ProbabilityTheory.hoeffding_iid_avg_nonneg_gt_le`: two-sided Hoeffding tail bounds for empirical
  averages of i.i.d. bounded observables under finite product measures.
- `ProbabilityTheory.lipschitz_sq_sub_le`, `ProbabilityTheory.uniform_net_dev_le`,
  `ProbabilityTheory.measure_exists_dev_gt_of_finite_net`: quadratic Lipschitz bound, empirical
  deviation perturbation bound, and uniform deviation tail bound from a finite sup-norm net.
- `ProbabilityTheory.exists_finset_cube_linf_cover`: explicit midpoint-grid $\ell^\infty$ covering
  of $[-C, C]^d$ with cardinality at most $(1 + C / \eta)^d$.
- `ProbabilityTheory.exists_empirical_realization_of_tendsto_integral`: diagonalization theorem
  realizing a convergent sequence of bounded population expectations by empirical averages with
  controlled complexity.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Filter
open scoped NNReal Topology

public section

namespace ProbabilityTheory

/-! ### 1. Hoeffding's Inequality for i.i.d. Bounded Functions on Product Measures -/

/-- Two-sided Hoeffding inequality for the empirical average of i.i.d. copies of an
almost-everywhere `[a, b]`-valued observable on a finite product probability space. -/
theorem hoeffding_iid_avg_abs_ge_le
    {α : Type*} [MeasurableSpace α] (qX : Measure α) [IsProbabilityMeasure qX]
    {g : α → ℝ} (hg_meas : AEMeasurable g qX) {a b : ℝ} (hab : a < b)
    (hg_mem : ∀ᵐ x ∂qX, g x ∈ Set.Icc a b) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ qX).real
        {X : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - ∫ x, g x ∂qX|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ qX
  let m : ℝ := ∫ x, g x ∂qX
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hsubG_one : HasSubgaussianMGF (fun x ↦ g x - m) c₀ qX :=
    hasSubgaussianMGF_of_mem_Icc hg_meas hg_mem
  have hsubG_coord : ∀ i : Fin n, HasSubgaussianMGF (fun X : Fin n → α ↦ g (X i) - m) c₀ μ := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) μ qX :=
      measurePreserving_eval (fun _ : Fin n ↦ qX) i
    have hmap : μ.map (Function.eval i) = qX := hmp.map_eq
    have hsubG_map : HasSubgaussianMGF (fun x ↦ g x - m) c₀ (μ.map (Function.eval i)) :=
      hmap ▸ hsubG_one
    exact HasSubgaussianMGF.of_map (Ω' := Fin n → α) (Y := Function.eval i)
      (measurable_pi_apply i).aemeasurable hsubG_map
  have hindep : iIndepFun (fun (i : Fin n) (X : Fin n → α) ↦ g (X i) - m) μ :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ qX) (fun _ ↦ hg_meas.sub_const m)
  have hsubG_sum :
      HasSubgaussianMGF (fun X : Fin n → α ↦ ∑ i : Fin n, (g (X i) - m))
        (∑ _ : Fin n, c₀) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep (fun i _ ↦ hsubG_coord i)
  let c_inv : ℝ≥0 := ⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
  have hsubG_avg :
      HasSubgaussianMGF (fun X : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (g (X i) - m))
        (c_inv * ∑ _ : Fin n, c₀) μ :=
    hsubG_sum.const_mul (n : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_pos : (0 : ℝ≥0) < c_inv * ∑ _ : Fin n, c₀ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc₀_pos : (0 : ℝ≥0) < c₀ := by
      dsimp [c₀]
      have hnn_pos : (0 : ℝ≥0) < ‖b - a‖₊ :=
        NNReal.coe_lt_coe.mp (by simpa [Real.norm_eq_abs, abs_of_pos hba_pos] using hba_pos)
      positivity
    have hinv_pos : (0 : ℝ≥0) < c_inv := by
      change (0 : ℝ) < ((n : ℝ)⁻¹) ^ 2
      positivity
    have hn_nn_pos : (0 : ℝ≥0) < (n : ℝ≥0) := Nat.cast_pos.mpr hn
    exact mul_pos hinv_pos (mul_pos hn_nn_pos hc₀_pos)
  have hfun_eq :
      ∀ X : Fin n → α,
        (n : ℝ)⁻¹ * ∑ i : Fin n, (g (X i) - m) = (n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - m := by
    intro X
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
  have hbound := hsubG_avg.measure_abs_ge_le hc_pos ht
  simp_rw [hfun_eq] at hbound
  have hc_coe :
      ((c_inv * ∑ _ : Fin n, c₀ : ℝ≥0) : ℝ) = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ((b - a) / 2) ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (((c_inv : ℝ≥0) : ℝ) * (((n : ℝ≥0) : ℝ) * ((c₀ : ℝ≥0) : ℝ))) =
      ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ((b - a) / 2) ^ 2)
    have hc₀_coe : ((c₀ : ℝ≥0) : ℝ) = ((b - a) / 2) ^ 2 := by
      change (|b - a| / 2) ^ 2 = ((b - a) / 2) ^ 2
      rw [abs_of_pos hba_pos]
    rw [hc₀_coe]
    rfl
  have hexp_eq :
      -t ^ 2 / (2 * ((c_inv * ∑ _ : Fin n, c₀ : ℝ≥0) : ℝ)) =
        -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    rw [hc_coe]
    field_simp
  rwa [hexp_eq] at hbound

/-- Two-sided Hoeffding inequality for i.i.d. copies of an almost-everywhere `[0, M]`-valued
observable on a finite product probability space. -/
theorem hoeffding_iid_avg_nonneg_le
    {α : Type*} [MeasurableSpace α] (qX : Measure α) [IsProbabilityMeasure qX]
    {g : α → ℝ} (hg_meas : AEMeasurable g qX) {M : ℝ} (hM : 0 < M)
    (hg_bounds : ∀ᵐ x ∂qX, 0 ≤ g x ∧ g x ≤ M) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ qX).real
        {X : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - ∫ x, g x ∂qX|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / M ^ 2) := by
  simpa [sub_zero] using hoeffding_iid_avg_abs_ge_le qX hg_meas hM hg_bounds hn ht

/-- Strict-inequality two-sided Hoeffding tail bound for i.i.d. `[0, M]`-valued observables. -/
theorem hoeffding_iid_avg_nonneg_gt_le
    {α : Type*} [MeasurableSpace α] (qX : Measure α) [IsProbabilityMeasure qX]
    {g : α → ℝ} (hg_meas : AEMeasurable g qX) {M : ℝ} (hM : 0 < M)
    (hg_bounds : ∀ᵐ x ∂qX, 0 ≤ g x ∧ g x ≤ M) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ qX).real
        {X : Fin n → α | t < |(n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - ∫ x, g x ∂qX|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / M ^ 2) := by
  have hsub :
      {X : Fin n → α | t < |(n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - ∫ x, g x ∂qX|} ⊆
        {X : Fin n → α | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - ∫ x, g x ∂qX|} :=
    fun _ (hX : t < _) ↦ le_of_lt hX
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hoeffding_iid_avg_nonneg_le qX hg_meas hM hg_bounds hn ht)

/-! ### 2. Finite Sup-Norm Net Uniform Concentration for Bounded Function Classes -/

/-- Local Lipschitz bound for the squared error $u \mapsto (u - c)^2$ on a $B$-ball around $c$. -/
theorem lipschitz_sq_sub_le {a b c B : ℝ} (ha : |a - c| ≤ B) (hb : |b - c| ≤ B) :
    |(a - c) ^ 2 - (b - c) ^ 2| ≤ 2 * B * |a - b| := by
  have hfac : (a - c) ^ 2 - (b - c) ^ 2 = (a - b) * ((a - c) + (b - c)) := by ring
  rw [hfac, abs_mul]
  have hsum : |(a - c) + (b - c)| ≤ 2 * B := by
    calc |(a - c) + (b - c)| ≤ |a - c| + |b - c| := abs_add_le _ _
    _ ≤ B + B := add_le_add ha hb
    _ = 2 * B := by ring
  calc |a - b| * |(a - c) + (b - c)| ≤ |a - b| * (2 * B) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  _ = 2 * B * |a - b| := mul_comm _ _

/-- Perturbation bound for the empirical-minus-population deviation under a uniform $\varepsilon$
approximation on a full-measure domain. -/
theorem uniform_net_dev_le
    {α : Type*} [MeasurableSpace α] (qX : Measure α) [IsProbabilityMeasure qX]
    {dom : Set α} (hqX_dom : ∀ᵐ x ∂qX, x ∈ dom)
    {h₁ h₂ : α → ℝ} (hh₁ : Integrable h₁ qX) (hh₂ : Integrable h₂ qX)
    {n : ℕ} (hn : 0 < n) {X : Fin n → α} (hX : ∀ i, X i ∈ dom)
    {ε : ℝ} (hclose : ∀ x ∈ dom, |h₁ x - h₂ x| ≤ ε) :
    |(n : ℝ)⁻¹ * (∑ i : Fin n, h₁ (X i)) - ∫ x, h₁ x ∂qX| ≤
      |(n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i)) - ∫ x, h₂ x ∂qX| + 2 * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hemp :
      |(n : ℝ)⁻¹ * (∑ i : Fin n, h₁ (X i)) - (n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i))| ≤ ε := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (h₁ (X i) - h₂ (X i))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |h₁ (X i) - h₂ (X i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, ε := by
          gcongr with i _
          exact hclose (X i) (hX i)
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_pos.ne']
  have hpop : |(∫ x, h₁ x ∂qX) - ∫ x, h₂ x ∂qX| ≤ ε := by
    rw [← integral_sub hh₁ hh₂]
    calc |∫ x, (h₁ x - h₂ x) ∂qX|
        ≤ ∫ x, |h₁ x - h₂ x| ∂qX := abs_integral_le_integral_abs
      _ ≤ ∫ _, ε ∂qX := by
          refine integral_mono_ae (hh₁.sub hh₂).abs (integrable_const ε) ?_
          filter_upwards [hqX_dom] with x hx
          exact hclose x hx
      _ = ε := by simp
  have hsplit :
      (n : ℝ)⁻¹ * (∑ i : Fin n, h₁ (X i)) - ∫ x, h₁ x ∂qX =
        ((n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i)) - ∫ x, h₂ x ∂qX) +
        (((n : ℝ)⁻¹ * (∑ i : Fin n, h₁ (X i)) - (n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i))) -
          ((∫ x, h₁ x ∂qX) - ∫ x, h₂ x ∂qX)) := by ring
  rw [hsplit]
  calc
    |((n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i)) - ∫ x, h₂ x ∂qX) +
        (((n : ℝ)⁻¹ * (∑ i : Fin n, h₁ (X i)) - (n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i))) -
          ((∫ x, h₁ x ∂qX) - ∫ x, h₂ x ∂qX))|
      ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i)) - ∫ x, h₂ x ∂qX| +
          |((n : ℝ)⁻¹ * (∑ i : Fin n, h₁ (X i)) - (n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i))) -
            ((∫ x, h₁ x ∂qX) - ∫ x, h₂ x ∂qX)| := abs_add_le _ _
    _ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i)) - ∫ x, h₂ x ∂qX| +
          (|(n : ℝ)⁻¹ * (∑ i : Fin n, h₁ (X i)) - (n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i))| +
            |(∫ x, h₁ x ∂qX) - ∫ x, h₂ x ∂qX|) := by
          gcongr
          exact abs_sub _ _
    _ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i)) - ∫ x, h₂ x ∂qX| + (ε + ε) := by
          gcongr
    _ = |(n : ℝ)⁻¹ * (∑ i : Fin n, h₂ (X i)) - ∫ x, h₂ x ∂qX| + 2 * ε := by ring

/-- Uniform empirical concentration bound for a family of integrable functions covered by a finite
sup-norm $\varepsilon$-net of almost-everywhere `[0, M]`-valued measurable functions. -/
theorem measure_exists_dev_gt_of_finite_net
    {α : Type*} [MeasurableSpace α] (qX : Measure α) [IsProbabilityMeasure qX]
    {dom : Set α} (hqX_dom : ∀ᵐ x ∂qX, x ∈ dom)
    {n : ℕ} (hn : 0 < n) {M ε t : ℝ} (hM : 0 < M) (ht : 0 ≤ t)
    {ℋ : Set (α → ℝ)} (hℋ_int : ∀ g ∈ ℋ, Integrable g qX)
    {𝒩 : Finset (α → ℝ)}
    (h𝒩_meas : ∀ h ∈ 𝒩, AEMeasurable h qX)
    (h𝒩_bounds : ∀ h ∈ 𝒩, ∀ᵐ x ∂qX, 0 ≤ h x ∧ h x ≤ M)
    (hnet : ∀ g ∈ ℋ, ∃ h ∈ 𝒩, ∀ x ∈ dom, |g x - h x| ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ qX).real
        {X : Fin n → α |
          ∃ g ∈ ℋ, t + 2 * ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - ∫ x, g x ∂qX|} ≤
      2 * (𝒩.card : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2 / M ^ 2) := by
  let μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ qX
  let E : Set (Fin n → α) :=
    {X : Fin n → α |
      ∃ g ∈ ℋ, t + 2 * ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, g (X i)) - ∫ x, g x ∂qX|}
  let U : Set (Fin n → α) :=
    ⋃ h ∈ 𝒩, {X : Fin n → α | t < |(n : ℝ)⁻¹ * (∑ i : Fin n, h (X i)) - ∫ x, h x ∂qX|}
  have h𝒩_int : ∀ h ∈ 𝒩, Integrable h qX := by
    intro h hh
    refine Integrable.of_bound (h𝒩_meas h hh).aestronglyMeasurable M ?_
    filter_upwards [h𝒩_bounds h hh] with x ⟨hx0, hxM⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hxM
  have hae_dom : ∀ᵐ X ∂μ, ∀ i : Fin n, X i ∈ dom := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ qX) i).quasiMeasurePreserving.ae hqX_dom
  have hsub_ae : E ≤ᵐ[μ] U := by
    filter_upwards [hae_dom] with X hX
    rintro ⟨g, hgℋ, hgt⟩
    obtain ⟨h, hh𝒩, hclose⟩ := hnet g hgℋ
    have hdev := uniform_net_dev_le qX hqX_dom (hℋ_int g hgℋ) (h𝒩_int h hh𝒩) hn hX hclose
    exact Set.mem_biUnion hh𝒩 (show t < |(n : ℝ)⁻¹ * (∑ i : Fin n, h (X i)) - ∫ x, h x ∂qX| by
      linarith)
  have hle_U : μ.real E ≤ μ.real U := by
    simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top μ U) (measure_mono_ae hsub_ae)
  calc μ.real E
      ≤ μ.real U := hle_U
    _ ≤ ∑ h ∈ 𝒩, μ.real {X : Fin n → α |
          t < |(n : ℝ)⁻¹ * (∑ i : Fin n, h (X i)) - ∫ x, h x ∂qX|} :=
        measureReal_biUnion_finset_le 𝒩 _
    _ ≤ ∑ _ ∈ 𝒩, (2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / M ^ 2)) := by
        refine Finset.sum_le_sum fun h hh ↦ ?_
        exact hoeffding_iid_avg_nonneg_gt_le qX (h𝒩_meas h hh) hM (h𝒩_bounds h hh) hn ht
    _ = 2 * (𝒩.card : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2 / M ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### 3. Explicit Coordinate-Grid $\ell^\infty$ Cover of Hypercubes $[-C, C]^d$ -/

/-- Explicit finite midpoint-grid $\ell^\infty$ covering of the hypercube $[-C, C]^d$ of radius
$\eta > 0$ with centers inside $[-C, C]^d$ and cardinality at most $(1 + C / \eta)^d$. -/
theorem exists_finset_cube_linf_cover (d : ℕ) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ G : Finset (Fin d → ℝ),
      (∀ β ∈ G, ∀ j : Fin d, |β j| ≤ C) ∧
      (∀ β : Fin d → ℝ, (∀ j : Fin d, |β j| ≤ C) →
        ∃ γ ∈ G, ∀ j : Fin d, |β j - γ j| ≤ η) ∧
      (G.card : ℝ) ≤ (1 + C / η) ^ d := by
  let m : ℕ := ⌊C / η⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le : (m : ℝ) ≤ 1 + C / η := by
    have hfl : (⌊C / η⌋₊ : ℝ) ≤ C / η := Nat.floor_le (div_nonneg hC.le hη.le)
    dsimp [m]
    push_cast
    linarith
  have hstep_le : C / (m : ℝ) ≤ η := by
    have hlt : C / η < (⌊C / η⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (C / η)
    have hm_cast : (m : ℝ) = (⌊C / η⌋₊ : ℝ) + 1 := by
      dsimp [m]
      push_cast
      rfl
    have h1 : C < η * (m : ℝ) := by
      have hdiv : C < (⌊C / η⌋₊ + 1 : ℝ) * η := (div_lt_iff₀ hη).mp hlt
      rw [hm_cast]
      linarith
    exact ((div_lt_iff₀ hm_rpos).mpr (by linarith)).le
  let coord : Fin m → ℝ := fun k ↦ -C + (2 * (k : ℝ) + 1) * (C / (m : ℝ))
  let grid1D : Finset ℝ := Finset.univ.image coord
  have hgrid1D_bdd : ∀ x ∈ grid1D, |x| ≤ C := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
    have hcm_nonneg : 0 ≤ C / (m : ℝ) := div_nonneg hC.le hm_rpos.le
    have hlo : 0 ≤ (2 * (k : ℝ) + 1) * (C / (m : ℝ)) := by positivity
    have hhi : (2 * (k : ℝ) + 1) * (C / (m : ℝ)) ≤ 2 * C := by
      have h2k : 2 * (k : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      calc (2 * (k : ℝ) + 1) * (C / (m : ℝ))
          ≤ (2 * (m : ℝ)) * (C / (m : ℝ)) := mul_le_mul_of_nonneg_right h2k hcm_nonneg
        _ = 2 * C := by field_simp [hm_rpos.ne']
    rw [abs_le]
    constructor <;> dsimp [coord] <;> linarith
  have hgrid1D_cover : ∀ x : ℝ, |x| ≤ C → ∃ y ∈ grid1D, |x - y| ≤ η := by
    intro x hx
    rw [abs_le] at hx
    let u : ℝ := (x + C) / (2 * C) * (m : ℝ)
    have hu_nonneg : 0 ≤ u := by
      dsimp [u]
      have : 0 ≤ x + C := by linarith
      positivity
    have hu_le : u ≤ (m : ℝ) := by
      dsimp [u]
      have hdiv : (x + C) / (2 * C) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      calc (x + C) / (2 * C) * (m : ℝ) ≤ 1 * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv hm_rpos.le
        _ = (m : ℝ) := one_mul _
    let kNat : ℕ := min ⌊u⌋₊ (m - 1)
    have hk_lt : kNat < m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos Nat.one_pos)
    let k : Fin m := ⟨kNat, hk_lt⟩
    have hk_le_u : (k : ℝ) ≤ u := by
      have h1 : (kNat : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast min_le_left ⌊u⌋₊ (m - 1)
      exact h1.trans (Nat.floor_le hu_nonneg)
    have hu_le_k1 : u ≤ (k : ℝ) + 1 := by
      by_cases hcmp : ⌊u⌋₊ ≤ m - 1
      · have hk_eq : kNat = ⌊u⌋₊ := min_eq_left hcmp
        change u ≤ (kNat : ℝ) + 1
        rw [hk_eq]
        exact (Nat.lt_floor_add_one u).le
      · have hk_eq : kNat = m - 1 := min_eq_right (le_of_not_ge hcmp)
        change u ≤ (kNat : ℝ) + 1
        rw [hk_eq]
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos)]
          simp
        rw [hm1]
        exact hu_le
    refine ⟨coord k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, ?_⟩
    have hdiff : x - coord k = (2 * u - (2 * (k : ℝ) + 1)) * (C / (m : ℝ)) := by
      dsimp [coord, u]
      field_simp [hC.ne', hm_rpos.ne']
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hC.le hm_rpos.le)]
    have habs : |2 * u - (2 * (k : ℝ) + 1)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |2 * u - (2 * (k : ℝ) + 1)| * (C / (m : ℝ))
        ≤ 1 * (C / (m : ℝ)) := mul_le_mul_of_nonneg_right habs (div_nonneg hC.le hm_rpos.le)
      _ = C / (m : ℝ) := one_mul _
      _ ≤ η := hstep_le
  classical
  refine ⟨Fintype.piFinset fun _ : Fin d ↦ grid1D, ?_, ?_, ?_⟩
  · intro β hβ j
    exact hgrid1D_bdd (β j) (Fintype.mem_piFinset.mp hβ j)
  · intro β hβ
    have hch : ∀ j : Fin d, ∃ y ∈ grid1D, |β j - y| ≤ η := fun j ↦ hgrid1D_cover (β j) (hβ j)
    refine ⟨fun j ↦ Classical.choose (hch j), ?_, fun j ↦ (Classical.choose_spec (hch j)).2⟩
    exact Fintype.mem_piFinset.mpr fun j ↦ (Classical.choose_spec (hch j)).1
  · have hcard1D : grid1D.card ≤ m := by
      calc grid1D.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
    have hcard : (Fintype.piFinset fun _ : Fin d ↦ grid1D).card ≤ m ^ d := by
      rw [Fintype.card_piFinset]
      calc (∏ _ : Fin d, grid1D.card) = grid1D.card ^ d := by simp
        _ ≤ m ^ d := Nat.pow_le_pow_left hcard1D d
    calc ((Fintype.piFinset fun _ : Fin d ↦ grid1D).card : ℝ)
        ≤ (m : ℝ) ^ d := by exact_mod_cast hcard
      _ ≤ (1 + C / η) ^ d := pow_le_pow_left₀ hm_rpos.le hm_le d

/-! ### 4. Diagonalization / Empirical Realization of Bounded Population Approximants -/

private def thresholdSet (N : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun j ↦ N j ≤ n

private lemma mem_thresholdSet_iff {N : ℕ → ℕ} {n j : ℕ} :
    j ∈ thresholdSet N n ↔ j < n + 1 ∧ N j ≤ n := by
  unfold thresholdSet
  simp

/-- Given a threshold sequence $N : \mathbb{N} \to \mathbb{N}$, return the largest index
$j \le n$ with $N(j) \le n$ (or $0$ if none exists). -/
private def thresholdIndex (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : (thresholdSet N n).Nonempty then (thresholdSet N n).max' h else 0

private lemma thresholdIndex_monotone {N : ℕ → ℕ} : Monotone (thresholdIndex N) := by
  intro n₁ n₂ hn
  dsimp [thresholdIndex]
  have hsub : thresholdSet N n₁ ⊆ thresholdSet N n₂ := by
    intro j hj
    rw [mem_thresholdSet_iff] at hj ⊢
    exact ⟨lt_of_lt_of_le hj.1 (Nat.add_le_add_right hn 1), hj.2.trans hn⟩
  split_ifs with h₁ h₂
  · exact Finset.le_max' (thresholdSet N n₂) _ (hsub (Finset.max'_mem (thresholdSet N n₁) h₁))
  · exact False.elim (h₂ (h₁.mono hsub))
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private lemma thresholdIndex_le_of_ge {N : ℕ → ℕ} {n : ℕ} (hn : N 0 ≤ n) :
    N (thresholdIndex N n) ≤ n := by
  dsimp [thresholdIndex]
  have h0 : 0 ∈ thresholdSet N n := mem_thresholdSet_iff.mpr ⟨Nat.succ_pos n, hn⟩
  have hne : (thresholdSet N n).Nonempty := ⟨0, h0⟩
  simp only [hne, ↓reduceDIte]
  exact (mem_thresholdSet_iff.mp (Finset.max'_mem (thresholdSet N n) hne)).2

private lemma thresholdIndex_tendsto_atTop {N : ℕ → ℕ} (hN : StrictMono N) :
    Tendsto (thresholdIndex N) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro J
  refine ⟨N J, fun n hn ↦ ?_⟩
  dsimp [thresholdIndex]
  have hJ_le_n : J ≤ n := (hN.id_le J).trans hn
  have hJ_mem : J ∈ thresholdSet N n :=
    mem_thresholdSet_iff.mpr ⟨Nat.lt_succ_of_le hJ_le_n, hn⟩
  have hne : (thresholdSet N n).Nonempty := ⟨J, hJ_mem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' (thresholdSet N n) J hJ_mem

private lemma exists_hoeffding_threshold {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 * Real.exp (-a * (n : ℝ)) ≤ ε := by
  have h1 : Tendsto (fun n : ℕ ↦ -a * (n : ℝ)) atTop atBot := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hnat
  have h2 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-a * (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  have hev : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-a * (n : ℝ)) < ε :=
    h2.eventually (Iio_mem_nhds hε)
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ (hN n hn).le⟩

/-- Diagonal empirical realization theorem: given a sequence of almost-everywhere bounded
nonnegative observables whose expectations converge to $L$, a complexity sequence $c$, and a
divergent budget $S(n) \to \infty$, there exist a divergent index schedule $m(n) \to \infty$ and
a positive antitone tolerance $\xi(n) \downarrow 0$ such that eventually $c(m(n)) \le S(n)$ and the
empirical average of $g_{m(n)}$ lies in $(-\infty, L + \xi(n)]$ with probability tending to $1$. -/
theorem exists_empirical_realization_of_tendsto_integral
    {α : Type*} [MeasurableSpace α] (qX : Measure α) [IsProbabilityMeasure qX]
    {g : ℕ → α → ℝ}
    (hg_meas : ∀ m, AEMeasurable (g m) qX)
    (hg_bdd : ∀ m, ∃ M : ℝ, 0 < M ∧ ∀ᵐ x ∂qX, 0 ≤ g m x ∧ g m x ≤ M)
    (c S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    {L : ℝ} (hL : Tendsto (fun m ↦ ∫ x, g m x ∂qX) atTop (nhds L)) :
    ∃ (m : ℕ → ℕ) (ξ : ℕ → ℝ),
      Tendsto m atTop atTop ∧
      Antitone ξ ∧
      (∀ n, 0 < ξ n) ∧
      Tendsto ξ atTop (nhds 0) ∧
      (∀ᶠ n in atTop, c (m n) ≤ S n) ∧
      Tendsto
        (fun n ↦ (Measure.pi fun _ : Fin n ↦ qX).real
          {X : Fin n → α | (n : ℝ)⁻¹ * (∑ i : Fin n, g (m n) (X i)) ≤ L + ξ n})
        atTop (nhds 1) := by
  let ε : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j ↦ by
    dsimp [ε]
    positivity
  have hε_anti : Antitone ε := by
    intro i j hij
    dsimp [ε]
    gcongr
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Step 1: for each `j`, pick `k j ≥ j` with `∫ g (k j) ≤ L + ε j / 2`.
  have hk_ex : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ ∫ x, g k x ∂qX ≤ L + ε j / 2 := by
    intro j
    have hev : ∀ᶠ k : ℕ in atTop, ∫ x, g k x ∂qX < L + ε j / 2 :=
      hL.eventually (Iio_mem_nhds (by linarith [hε_pos j]))
    rcases eventually_atTop.mp hev with ⟨K, hK⟩
    exact ⟨max j K, le_max_left j K, (hK (max j K) (le_max_right j K)).le⟩
  let k : ℕ → ℕ := fun j ↦ Classical.choose (hk_ex j)
  have hk_ge : ∀ j : ℕ, j ≤ k j := fun j ↦ (Classical.choose_spec (hk_ex j)).1
  have hk_int : ∀ j : ℕ, ∫ x, g (k j) x ∂qX ≤ L + ε j / 2 :=
    fun j ↦ (Classical.choose_spec (hk_ex j)).2
  -- Step 2: for each `j`, pick a positive bound `M j` for `g (k j)`.
  let M : ℕ → ℝ := fun j ↦ Classical.choose (hg_bdd (k j))
  have hM_pos : ∀ j : ℕ, 0 < M j := fun j ↦ (Classical.choose_spec (hg_bdd (k j))).1
  have hM_ae : ∀ j : ℕ, ∀ᵐ x ∂qX, 0 ≤ g (k j) x ∧ g (k j) x ≤ M j :=
    fun j ↦ (Classical.choose_spec (hg_bdd (k j))).2
  -- Step 3: for each `j`, pick a sample-size threshold `Nraw j ≥ 1` controlling both `S` and
  -- Hoeffding's tail bound.
  have hNraw_ex :
      ∀ j : ℕ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (∀ n, N₀ ≤ n → c (k j) ≤ S n) ∧
        (∀ n, N₀ ≤ n → 2 * Real.exp (-2 * (n : ℝ) * (ε j / 2) ^ 2 / (M j) ^ 2) ≤ ε j) := by
    intro j
    rcases eventually_atTop.mp (hS.eventually_ge_atTop (c (k j))) with ⟨N₁, hN₁⟩
    have ha_pos : 0 < 2 * (ε j / 2) ^ 2 / (M j) ^ 2 := by
      have h1 := hε_pos j
      have h2 := hM_pos j
      positivity
    rcases exists_hoeffding_threshold ha_pos (hε_pos j) with ⟨N₂, hN₂⟩
    refine ⟨max 1 (max N₁ N₂), le_max_left _ _, ?_, ?_⟩
    · intro n hn
      exact hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hn))
    · intro n hn
      have h := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hn))
      have heq : -(2 * (ε j / 2) ^ 2 / (M j) ^ 2) * (n : ℝ) =
          -2 * (n : ℝ) * (ε j / 2) ^ 2 / (M j) ^ 2 := by ring
      rwa [heq] at h
  let Nraw : ℕ → ℕ := fun j ↦ Classical.choose (hNraw_ex j)
  have hNraw_one : ∀ j, 1 ≤ Nraw j := fun j ↦ (Classical.choose_spec (hNraw_ex j)).1
  have hNraw_S : ∀ j n, Nraw j ≤ n → c (k j) ≤ S n :=
    fun j ↦ (Classical.choose_spec (hNraw_ex j)).2.1
  have hNraw_exp : ∀ j n, Nraw j ≤ n →
      2 * Real.exp (-2 * (n : ℝ) * (ε j / 2) ^ 2 / (M j) ^ 2) ≤ ε j :=
    fun j ↦ (Classical.choose_spec (hNraw_ex j)).2.2
  -- Step 4: make the thresholds strictly increasing.
  let N : ℕ → ℕ := Nat.rec (Nraw 0) (fun j prev ↦ max (prev + 1) (Nraw (j + 1)))
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun j ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ j, Nraw j ≤ N j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  -- Step 5: define `idx`, `m`, `ξ` and verify all six conclusions.
  let idx : ℕ → ℕ := thresholdIndex N
  have hidx_tendsto : Tendsto idx atTop atTop := thresholdIndex_tendsto_atTop hN_strict
  let m : ℕ → ℕ := fun n ↦ k (idx n)
  let ξ : ℕ → ℝ := fun n ↦ ε (idx n)
  refine ⟨m, ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun n ↦ hk_ge (idx n)) hidx_tendsto
  · exact hε_anti.comp_monotone thresholdIndex_monotone
  · exact fun n ↦ hε_pos (idx n)
  · exact hε_tendsto.comp hidx_tendsto
  · refine eventually_atTop.mpr ⟨N 0, fun n hn ↦ ?_⟩
    exact hNraw_S (idx n) n ((hN_ge (idx n)).trans (thresholdIndex_le_of_ge hn))
  · have h_le_one : ∀ n : ℕ,
        (Measure.pi fun _ : Fin n ↦ qX).real
          {X : Fin n → α | (n : ℝ)⁻¹ * (∑ i : Fin n, g (m n) (X i)) ≤ L + ξ n} ≤ 1 := by
      intro n
      have h1 := measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ qX)
        (Set.subset_univ {X : Fin n → α | (n : ℝ)⁻¹ * (∑ i : Fin n, g (m n) (X i)) ≤ L + ξ n})
        (measure_ne_top _ _)
      have huniv : (Measure.pi fun _ : Fin n ↦ qX).real Set.univ = 1 := by simp
      exact h1.trans_eq huniv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n ↦ 1 - ξ n) (h := fun _ ↦ (1 : ℝ))
      (by simpa [sub_zero] using (hε_tendsto.comp hidx_tendsto).const_sub (1 : ℝ))
      tendsto_const_nhds ?_ (Eventually.of_forall h_le_one)
    refine eventually_atTop.mpr ⟨N 0, fun n hn ↦ ?_⟩
    set j : ℕ := idx n
    have hNj_le : Nraw j ≤ n := (hN_ge j).trans (thresholdIndex_le_of_ge hn)
    have hn_pos : 0 < n := lt_of_lt_of_le (hNraw_one j) hNj_le
    let μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ qX
    let A : Set (Fin n → α) :=
      {X : Fin n → α | (n : ℝ)⁻¹ * (∑ i : Fin n, g (k j) (X i)) ≤ L + ε j}
    let B : Set (Fin n → α) :=
      {X : Fin n → α |
        ε j / 2 ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, g (k j) (X i)) - ∫ x, g (k j) x ∂qX|}
    have hF_aem : AEMeasurable (fun X : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (k j) (X i)) μ := by
      refine AEMeasurable.const_mul ?_ (n : ℝ)⁻¹
      have hsum : AEMeasurable (∑ i : Fin n, fun X : Fin n → α ↦ g (k j) (X i)) μ :=
        Finset.aemeasurable_sum Finset.univ fun i _ ↦
          (hg_meas (k j)).comp_quasiMeasurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ qX) i).quasiMeasurePreserving
      have hfun :
          (fun X : Fin n → α ↦ ∑ i : Fin n, g (k j) (X i)) =
            (∑ i : Fin n, fun X : Fin n → α ↦ g (k j) (X i)) := by
        funext X
        simp
      rw [hfun]
      exact hsum
    have hA_nm : NullMeasurableSet A μ := hF_aem.nullMeasurable measurableSet_Iic
    have hAc_sub : Aᶜ ⊆ B := by
      intro X hX
      have hlt : L + ε j < (n : ℝ)⁻¹ * (∑ i : Fin n, g (k j) (X i)) := by
        simpa [A] using hX
      have hint := hk_int j
      change ε j / 2 ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, g (k j) (X i)) - ∫ x, g (k j) x ∂qX|
      have hpos : ε j / 2 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, g (k j) (X i)) - ∫ x, g (k j) x ∂qX := by
        linarith
      exact hpos.trans (le_abs_self _)
    have hcompl_eq : μ.real Aᶜ = 1 - μ.real A := by
      have hadd := measure_add_measure_compl₀ hA_nm (μ := μ)
      have h1 : (μ A).toReal + (μ Aᶜ).toReal = (μ Set.univ).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ), hadd]
      have huniv : (μ Set.univ).toReal = 1 := by simp
      simp only [Measure.real]
      linarith
    have hB_le : μ.real B ≤ ε j := by
      calc μ.real B
          ≤ 2 * Real.exp (-2 * (n : ℝ) * (ε j / 2) ^ 2 / (M j) ^ 2) :=
            hoeffding_iid_avg_nonneg_le qX (hg_meas (k j)) (hM_pos j) (hM_ae j) hn_pos
              (by linarith [hε_pos j])
        _ ≤ ε j := hNraw_exp j n hNj_le
    have hAc_le : μ.real Aᶜ ≤ ε j := (measureReal_mono hAc_sub (measure_ne_top _ _)).trans hB_le
    change 1 - ε j ≤ μ.real A
    linarith

end ProbabilityTheory
