module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact

/-!
# Helly–$L^1$ Convergence and Lipschitz-to-Antitone Approximation

This module develops the unit-interval Lebesgue probability measure
`PaperLib.MeasureTheory.lebesgueUnitIcc`, the tail bound for non-negative antitone functions on
`[0, 1]`, the Helly weak-to-strong $L^1$ and almost-everywhere convergence theorem for uniformly
$L^\infty$-bounded sequences of antitone (and monotone) functions, the decomposition of
non-negative Lipschitz functions on `[0, 1]` into differences of bounded measurable non-negative
antitone functions, the positivity criterion on an open subinterval `(a, b) ⊆ (0, 1)` for
positive-integral differences of antitone functions, and $L^1$ approximation of probability
densities on `[0, 1]` by non-negative Lipschitz probability densities.

## Main definitions

- `PaperLib.MeasureTheory.lebesgueUnitIcc`: normalized Lebesgue measure on `[0, 1]`.

## Main results

- `PaperLib.MeasureTheory.lebesgueUnitIcc_def`,
  `PaperLib.MeasureTheory.isProbabilityMeasure_lebesgueUnitIcc`,
  `PaperLib.MeasureTheory.instNullSingletonClassLebesgueUnitIcc`,
  `PaperLib.MeasureTheory.lebesgueUnitIcc_eq_restrict_Ico`,
  `PaperLib.MeasureTheory.lebesgueUnitIcc_eq_restrict_Ioo`: basic properties and
  boundary-invariant restrictions of `PaperLib.MeasureTheory.lebesgueUnitIcc`.
- `PaperLib.AntitoneOn.apply_le_inv_mul_setIntegral_Icc`,
  `PaperLib.MonotoneOn.apply_le_inv_one_sub_mul_setIntegral_Icc`: tail bounds for non-negative
  antitone and monotone functions on `[0, 1]`.
- `PaperLib.AntitoneOn.exists_subseq_tendsto_ae_and_L1_Icc`,
  `PaperLib.MonotoneOn.exists_subseq_tendsto_ae_and_L1_Icc`: Helly selection with $L^1([0, 1])$
  convergence.
- `PaperLib.AntitoneOn.abs_le_of_eLpNorm_top_le`,
  `PaperLib.MonotoneOn.abs_le_of_eLpNorm_top_le`: pointwise interior bound on `(0, 1)` from an
  $L^\infty$ bound.
- `PaperLib.AntitoneOn.tendsto_ae_and_L1_of_weakTendsto`,
  `PaperLib.MonotoneOn.tendsto_ae_and_L1_of_weakTendsto`: upgrade from weak convergence in
  $L^1([0, 1])$ to a.e. and strong $L^1$ convergence for uniformly bounded sequences of antitone or
  monotone functions.
- `PaperLib.LipschitzOnWith.exists_eq_sub_antitoneOn_Icc`,
  `PaperLib.LipschitzOnWith.exists_eq_sub_monotoneOn_Icc`: decomposition of non-negative Lipschitz
  functions on `[0, 1]` as differences of bounded measurable non-negative antitone or monotone
  functions.
- `PaperLib.MeasureTheory.exists_const_le_Ioo_of_sub_antitoneOn_Ioo_pos`,
  `PaperLib.MeasureTheory.exists_const_le_Ioo_of_sub_antitoneOn_pos`,
  `PaperLib.MeasureTheory.exists_const_le_ae_Ioo_of_sub_antitoneOn_pos`: uniform positive lower
  bound on an open subinterval `(a, b) ⊆ (0, 1)` for positive-integral differences of antitone
  functions.
- `PaperLib.MeasureTheory.exists_lipschitzOn_Icc_integral_abs_sub_lt`: density of non-negative
  Lipschitz probability densities in the space of $L^1([0, 1])$ probability densities.

## References

- A. Lasota and M. C. Mackey, *Chaos, Fractals, and Noise*, 2nd ed., Applied Mathematical
  Sciences 97, Springer-Verlag, New York, 1994, DOI `10.1007/978-1-4612-4286-4`.
- A. Lasota and J. A. Yorke, *Exact dynamical systems and the Frobenius-Perron operator*,
  Trans. Amer. Math. Soc. 273 (1982), no. 1, 375–384, DOI `10.1090/s0002-9947-1982-0664049-x`.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987,
  ISBN `0-07-100276-6`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Polynomial

namespace PaperLib

/-! ### Unit-Interval Lebesgue Probability Measure -/

namespace MeasureTheory

/-- Lebesgue measure restricted to the unit interval `[0, 1] ⊂ ℝ`. -/
noncomputable def lebesgueUnitIcc : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.lebesgueUnitIcc`. -/
theorem lebesgueUnitIcc_def :
    lebesgueUnitIcc = volume.restrict (Icc (0 : ℝ) 1) := by
  rfl

/-- `PaperLib.MeasureTheory.lebesgueUnitIcc` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_lebesgueUnitIcc :
    IsProbabilityMeasure lebesgueUnitIcc :=
  ⟨by rw [lebesgueUnitIcc_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Singletons have zero `PaperLib.MeasureTheory.lebesgueUnitIcc` measure. -/
instance instNullSingletonClassLebesgueUnitIcc :
    NullSingletonClass lebesgueUnitIcc :=
  ⟨fun x ↦ by
    rw [lebesgueUnitIcc_def, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left Real.volume_singleton⟩

/-- `PaperLib.MeasureTheory.lebesgueUnitIcc` agrees with Lebesgue measure restricted to
`[0, 1)`. -/
theorem lebesgueUnitIcc_eq_restrict_Ico :
    lebesgueUnitIcc = volume.restrict (Ico (0 : ℝ) 1) := by
  rw [lebesgueUnitIcc_def, Measure.restrict_congr_set Ico_ae_eq_Icc.symm]

/-- `PaperLib.MeasureTheory.lebesgueUnitIcc` agrees with Lebesgue measure restricted to
`(0, 1)`. -/
theorem lebesgueUnitIcc_eq_restrict_Ioo :
    lebesgueUnitIcc = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [lebesgueUnitIcc_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

end MeasureTheory

open PaperLib.MeasureTheory

/-! ### Tail Bounds, Interior $L^\infty$ Bounds, and Helly–$L^1$ Convergence -/

section TailAndHelly

private lemma integral_lebesgueUnitIcc (φ : ℝ → ℝ) :
    ∫ x, φ x ∂lebesgueUnitIcc = ∫ x in Icc (0 : ℝ) 1, φ x := by
  rw [lebesgueUnitIcc_def]

private lemma integrable_lebesgueUnitIcc_iff {φ : ℝ → ℝ} :
    Integrable φ lebesgueUnitIcc ↔ IntegrableOn φ (Icc (0 : ℝ) 1) := by
  rw [lebesgueUnitIcc_def]; rfl

private lemma aemeasurable_lebesgueUnitIcc_of_antitoneOn {φ : ℝ → ℝ}
    (hφ : AntitoneOn φ (Icc (0 : ℝ) 1)) :
    AEMeasurable φ lebesgueUnitIcc := by
  rw [lebesgueUnitIcc_def]
  exact aemeasurable_restrict_of_antitoneOn measurableSet_Icc hφ

private lemma exists_mem_of_ae_of_measure_pos {μ : Measure ℝ} {s : Set ℝ} {p : ℝ → Prop}
    (hs : 0 < μ s) (hp : ∀ᵐ x ∂μ, p x) : ∃ x ∈ s, p x := by
  by_contra! h
  have hsub : s ⊆ {x | ¬ p x} := fun x hx ↦ h x hx
  exact absurd (measure_mono_null hsub (ae_iff.mp hp)) hs.ne'

private lemma continuousAt_of_continuousWithinAt_Ioo {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hf : ContinuousWithinAt f (Ioo (0 : ℝ) 1) x) :
    ContinuousAt f x :=
  hf.continuousAt (isOpen_Ioo.mem_nhds hx)

private lemma eq_at_continuousAt_of_antitoneOn_ae_eq {f g : ℝ → ℝ}
    (hf : AntitoneOn f (Ioo (0 : ℝ) 1))
    (hae : f =ᵐ[lebesgueUnitIcc] g) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt g x) : f x = g x := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let a : ℝ := max 0 (x - δ)
    have hax : a < x := max_lt hx.1 (sub_lt_self x hδ_pos)
    have hμ : 0 < lebesgueUnitIcc (Ioo a x) := by
      rw [lebesgueUnitIcc_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo (le_max_left _ _) hx.2.le), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hax)
    obtain ⟨t, ht, hft⟩ := exists_mem_of_ae_of_measure_pos hμ hae
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left 0 (x - δ)).trans_lt ht.1, ht.2.trans hx.2⟩
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      linarith [le_max_right 0 (x - δ), ht.1]
    have hgt : g t < g x + ε := by
      have h1 := hδ hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    exact (hf ht01 hx ht.2.le).trans_lt (hft ▸ hgt)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let b : ℝ := min 1 (x + δ)
    have hxb : x < b := lt_min hx.2 (lt_add_of_pos_right x hδ_pos)
    have hμ : 0 < lebesgueUnitIcc (Ioo x b) := by
      rw [lebesgueUnitIcc_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo hx.1.le (min_le_left _ _)), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxb)
    obtain ⟨t, ht, hft⟩ := exists_mem_of_ae_of_measure_pos hμ hae
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans_le (min_le_left 1 (x + δ))⟩
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [min_le_right 1 (x + δ), ht.2]
    have hgt : g x - ε < g t := by
      have h1 := hδ hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    linarith [hf hx ht01 ht.1.le, hft]

private lemma clampEndpoints_antitoneOn_abs_le {M : ℝ} {g : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (g n) (Icc (0 : ℝ) 1))
    (hM : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, |g n x| ≤ M) :
    let g' : ℕ → ℝ → ℝ := fun n x ↦ if x ≤ 0 then M else if 1 ≤ x then -M else g n x
    (∀ n, AntitoneOn (g' n) (Icc (0 : ℝ) 1)) ∧
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |g' n x| ≤ M) ∧
      (∀ n, g' n =ᵐ[lebesgueUnitIcc] g n) := by
  intro g'
  have hM_nonneg : 0 ≤ M := (abs_nonneg (g 0 (1 / 2))).trans (hM 0 (1 / 2) (by norm_num))
  have hg'M : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |g' n x| ≤ M := fun n x _hx ↦ by
    dsimp only [g']
    split_ifs with h0 h1
    · rw [abs_of_nonneg hM_nonneg]
    · rw [abs_neg, abs_of_nonneg hM_nonneg]
    · exact hM n x ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
  refine ⟨fun n x hx y hy hxy ↦ ?_, hg'M, fun n ↦ ?_⟩
  · by_cases hx0 : x ≤ 0
    · have hfx : g' n x = M := by simp [g', hx0]
      rw [hfx]
      exact (abs_le.mp (hg'M n y hy)).2
    · by_cases hy1 : 1 ≤ y
      · have hfy : g' n y = -M := by
          have hy0 : ¬ y ≤ 0 := by linarith [hy.1]
          simp [g', hy0, hy1]
        rw [hfy]
        exact (abs_le.mp (hg'M n x hx)).1
      · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hx0, lt_of_le_of_lt hxy (lt_of_not_ge hy1)⟩
        have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hxIoo.1.trans_le hxy, lt_of_not_ge hy1⟩
        have hgx : g' n x = g n x := by
          simp [g', not_le.mpr hxIoo.1, not_le.mpr hxIoo.2]
        have hgy : g' n y = g n y := by
          simp [g', not_le.mpr hyIoo.1, not_le.mpr hyIoo.2]
        rw [hgx, hgy]
        exact hanti n hx hy hxy
  · rw [lebesgueUnitIcc_eq_restrict_Ioo]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    simp [g', not_le.mpr hx.1, not_le.mpr hx.2]

end TailAndHelly

namespace AntitoneOn

/-- **Antitone tail bound on `[0, 1]`**: if `f : ℝ → ℝ` is antitone and non-negative on
`Set.Icc (0 : ℝ) 1`, then for every `x ∈ Set.Ioc (0 : ℝ) 1`,
`f x ≤ x⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t`. -/
theorem apply_le_inv_mul_setIntegral_Icc {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Icc (0 : ℝ) 1)) (hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    f x ≤ x⁻¹ * ∫ t in Icc (0 : ℝ) 1, f t := by
  have hint : IntegrableOn f (Icc (0 : ℝ) 1) := hanti.integrableOn_isCompact isCompact_Icc
  have hsub : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2
  have hmono_int : x * f x ≤ ∫ t in Icc (0 : ℝ) x, f t := by
    have hconst : ∫ _ in Icc (0 : ℝ) x, f x = x * f x := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hx.1.le, smul_eq_mul]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Icc fun t ht ↦
        hanti (hsub ht) ⟨hx.1.le, hx.2⟩ ht.2
  have hle_total : ∫ t in Icc (0 : ℝ) x, f t ≤ ∫ t in Icc (0 : ℝ) 1, f t :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg) hsub.eventuallySubset
  exact (le_inv_mul_iff₀ hx.1).mpr (hmono_int.trans hle_total)

/-- **Helly–$L^1$ selection theorem on `[0, 1]`**: if `g : ℕ → ℝ → ℝ` is a sequence of antitone
functions on `Set.Icc (0 : ℝ) 1` uniformly bounded in absolute value by `M` on `Set.Icc (0 : ℝ) 1`,
then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and an antitone function
`h₀ : ℝ → ℝ` bounded by `M` on `Set.Icc (0 : ℝ) 1` such that `g (φ k) x → h₀ x` for every
`x ∈ Set.Icc (0 : ℝ) 1` and `∫ x in Set.Icc (0 : ℝ) 1, |g (φ k) x - h₀ x| → 0`. -/
theorem exists_subseq_tendsto_ae_and_L1_Icc {M : ℝ} {g : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (g n) (Icc (0 : ℝ) 1))
    (hM : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |g n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (h₀ : ℝ → ℝ), StrictMono φ ∧ AntitoneOn h₀ (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |h₀ x| ≤ M) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ g (φ k) x) atTop (𝓝 (h₀ x))) ∧
      Tendsto (fun k ↦ ∫ x in Icc (0 : ℝ) 1, |g (φ k) x - h₀ x|) atTop (𝓝 0) := by
  obtain ⟨φ, h₀, hφ, hh₀_anti, hh₀_M, hconv⟩ :=
    _root_.AntitoneOn.exists_subseq_tendsto_Icc hanti hM
  refine ⟨φ, h₀, hφ, hh₀_anti, hh₀_M, hconv, ?_⟩
  have hh₀_meas : AEStronglyMeasurable h₀ lebesgueUnitIcc :=
    (aemeasurable_lebesgueUnitIcc_of_antitoneOn hh₀_anti).aestronglyMeasurable
  have hF_meas : ∀ k, AEStronglyMeasurable (fun x ↦ |g (φ k) x - h₀ x|) lebesgueUnitIcc :=
    fun k ↦ continuous_abs.comp_aestronglyMeasurable
      ((aemeasurable_lebesgueUnitIcc_of_antitoneOn
        (hanti (φ k))).aestronglyMeasurable.sub hh₀_meas)
  have h_bound : ∀ k, ∀ᵐ x ∂lebesgueUnitIcc, ‖|g (φ k) x - h₀ x|‖ ≤ 2 * M := fun k ↦ by
    rw [lebesgueUnitIcc_def]
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    calc
      |g (φ k) x - h₀ x| ≤ |g (φ k) x| + |h₀ x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM (φ k) x hx) (hh₀_M x hx)
      _ = 2 * M := by ring
  have h_lim : ∀ᵐ x ∂lebesgueUnitIcc,
      Tendsto (fun k ↦ |g (φ k) x - h₀ x|) atTop (𝓝 0) := by
    rw [lebesgueUnitIcc_def]
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    simpa only [sub_self, abs_zero] using ((hconv x hx).sub_const (h₀ x)).abs
  have htend := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ 2 * M) hF_meas
    (integrable_const (2 * M)) h_bound h_lim
  simpa only [integral_lebesgueUnitIcc, integral_zero] using htend

/-- **Interior $L^\infty$-to-pointwise bound for antitone functions**: if `f : ℝ → ℝ` is antitone
on `Set.Icc (0 : ℝ) 1` and `eLpNorm f ⊤ lebesgueUnitIcc ≤ ENNReal.ofReal M` with `0 ≤ M`, then
`|f x| ≤ M` for every `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem abs_le_of_eLpNorm_top_le {f : ℝ → ℝ} {M : ℝ}
    (hanti : AntitoneOn f (Icc (0 : ℝ) 1)) (hM : 0 ≤ M)
    (hnorm : eLpNorm f ⊤ lebesgueUnitIcc ≤ ENNReal.ofReal M) :
    ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ M := by
  have hae : ∀ᵐ t ∂lebesgueUnitIcc, |f t| ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f lebesgueUnitIcc] with t ht
    have ht' : ‖f t‖ₑ ≤ ENNReal.ofReal M :=
      ht.trans (eLpNormEssSup_le_eLpNorm_top.trans hnorm)
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at ht'
  intro x hx
  have hμ₁ : 0 < lebesgueUnitIcc (Ioo 0 x) := by
    rw [lebesgueUnitIcc_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right hx.2.le), Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hx.1
  have hμ₂ : 0 < lebesgueUnitIcc (Ioo x 1) := by
    rw [lebesgueUnitIcc_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_left hx.1.le), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx.2)
  obtain ⟨t₁, ht₁, hft₁⟩ := exists_mem_of_ae_of_measure_pos hμ₁ hae
  obtain ⟨t₂, ht₂, hft₂⟩ := exists_mem_of_ae_of_measure_pos hμ₂ hae
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have ht₁Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.le, ht₁.2.le.trans hx.2.le⟩
  have ht₂Icc : t₂ ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le.trans ht₂.1.le, ht₂.2.le⟩
  have hupper : f x ≤ M := (hanti ht₁Icc hxIcc ht₁.2.le).trans (le_trans (le_abs_self _) hft₁)
  have hlower : -M ≤ f x := by
    have := (neg_abs_le (f t₂)).trans (hanti hxIcc ht₂Icc ht₂.1.le)
    linarith [hft₂]
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma exists_subseq_antitoneOn_ae_eq_of_weakTendsto {M : ℝ} {g g' : ℕ → ℝ → ℝ}
    (hg'_anti : ∀ n, AntitoneOn (g' n) (Icc (0 : ℝ) 1))
    (hg'_M : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |g' n x| ≤ M)
    (hg'_ae : ∀ n, g' n =ᵐ[lebesgueUnitIcc] g n)
    {G : ℕ → Lp ℝ 1 lebesgueUnitIcc}
    (hG : ∀ n, (G n : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g n)
    {H : Lp ℝ 1 lebesgueUnitIcc}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) (G n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) H)))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (χ : ℕ → ℕ) (h₁ : ℝ → ℝ), StrictMono χ ∧ AntitoneOn h₁ (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |h₁ x| ≤ M) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ g' (ψ (χ k)) x) atTop (𝓝 (h₁ x))) ∧
      h₁ =ᵐ[lebesgueUnitIcc] (H : ℝ → ℝ) := by
  obtain ⟨θ, hθ_mono, hψθ_mono⟩ := strictMono_subseq_of_tendsto_atTop hψ
  obtain ⟨ξ, h₁, hξ_mono, hh₁_anti, hh₁_M, hconv, hL1⟩ :=
    AntitoneOn.exists_subseq_tendsto_ae_and_L1_Icc (g := fun k ↦ g' (ψ (θ k)))
      (fun k ↦ hg'_anti _) (fun k ↦ hg'_M _)
  refine ⟨θ ∘ ξ, h₁, hθ_mono.comp hξ_mono, hh₁_anti, hh₁_M, hconv, ?_⟩
  have hh₁_int : Integrable h₁ lebesgueUnitIcc :=
    integrable_lebesgueUnitIcc_iff.mpr (hh₁_anti.integrableOn_isCompact isCompact_Icc)
  have hH_int : Integrable (H : ℝ → ℝ) lebesgueUnitIcc := Lp.memLp H |>.integrable le_rfl
  refine hh₁_int.ae_eq_of_forall_setIntegral_eq h₁ (H : ℝ → ℝ) hH_int fun S hs _ ↦ ?_
  have hweak_sub : Tendsto (fun k ↦ ∫ x in S, (G (ψ (θ (ξ k))) : ℝ → ℝ) x ∂lebesgueUnitIcc)
      atTop (𝓝 (∫ x in S, (H : ℝ → ℝ) x ∂lebesgueUnitIcc)) :=
    (Lp.tendsto_setIntegral_of_tendsto_toWeakSpace hweak S).comp
      ((hψθ_mono.comp hξ_mono).tendsto_atTop)
  have hweak_g' : Tendsto (fun k ↦ ∫ x in S, g' (ψ (θ (ξ k))) x ∂lebesgueUnitIcc)
      atTop (𝓝 (∫ x in S, (H : ℝ → ℝ) x ∂lebesgueUnitIcc)) := by
    refine hweak_sub.congr fun k ↦ setIntegral_congr_ae₀ hs.nullMeasurableSet ?_
    filter_upwards [(hG _).trans (hg'_ae _).symm] with x hx _ using hx
  have h_diff_bound : ∀ k, |∫ x in S, g' (ψ (θ (ξ k))) x ∂lebesgueUnitIcc -
      ∫ x in S, h₁ x ∂lebesgueUnitIcc| ≤
      ∫ x in Icc (0 : ℝ) 1, |g' (ψ (θ (ξ k))) x - h₁ x| := fun k ↦ by
    have hg'k_int : Integrable (g' (ψ (θ (ξ k)))) lebesgueUnitIcc :=
      integrable_lebesgueUnitIcc_iff.mpr ((hg'_anti _).integrableOn_isCompact isCompact_Icc)
    rw [← integral_sub hg'k_int.integrableOn hh₁_int.integrableOn]
    calc
      |∫ x in S, (g' (ψ (θ (ξ k))) x - h₁ x) ∂lebesgueUnitIcc|
          ≤ ∫ x in S, |g' (ψ (θ (ξ k))) x - h₁ x| ∂lebesgueUnitIcc := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := lebesgueUnitIcc.restrict S)
            (fun x ↦ g' (ψ (θ (ξ k))) x - h₁ x)
      _ ≤ ∫ x, |g' (ψ (θ (ξ k))) x - h₁ x| ∂lebesgueUnitIcc :=
        setIntegral_le_integral (hg'k_int.sub hh₁_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫ x in Icc (0 : ℝ) 1, |g' (ψ (θ (ξ k))) x - h₁ x| := integral_lebesgueUnitIcc _
  have h_to_h₁ : Tendsto (fun k ↦ ∫ x in S, g' (ψ (θ (ξ k))) x ∂lebesgueUnitIcc)
      atTop (𝓝 (∫ x in S, h₁ x ∂lebesgueUnitIcc)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) h_diff_bound hL1
  exact tendsto_nhds_unique h_to_h₁ hweak_g'

/-- **Helly weak-to-strong $L^1$ and a.e. convergence**: if `g : ℕ → ℝ → ℝ` is a sequence of
antitone functions on `Set.Icc (0 : ℝ) 1` uniformly bounded by `M` on `Set.Ioo (0 : ℝ) 1`,
`G : ℕ → Lp ℝ 1 lebesgueUnitIcc` satisfies `(G n : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g n`, and
`G n` converges weakly in `Lp ℝ 1 lebesgueUnitIcc` to `H`, then `g n x → (H : ℝ → ℝ) x` for
`lebesgueUnitIcc`-a.e. `x`, `G n → H` in `Lp ℝ 1 lebesgueUnitIcc`, and
`∫ x in Set.Icc (0 : ℝ) 1, |g n x - (H : ℝ → ℝ) x| → 0`. -/
theorem tendsto_ae_and_L1_of_weakTendsto {M : ℝ} {g : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (g n) (Icc (0 : ℝ) 1))
    (hM : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, |g n x| ≤ M)
    {G : ℕ → Lp ℝ 1 lebesgueUnitIcc}
    (hG : ∀ n, (G n : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g n)
    {H : Lp ℝ 1 lebesgueUnitIcc}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) (G n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) H))) :
    (∀ᵐ x ∂lebesgueUnitIcc, Tendsto (fun n ↦ g n x) atTop (𝓝 ((H : ℝ → ℝ) x))) ∧
      Tendsto G atTop (𝓝 H) ∧
      Tendsto (fun n ↦ ∫ x in Icc (0 : ℝ) 1, |g n x - (H : ℝ → ℝ) x|) atTop (𝓝 0) := by
  let g' : ℕ → ℝ → ℝ := fun n x ↦ if x ≤ 0 then M else if 1 ≤ x then -M else g n x
  obtain ⟨hg'_anti, hg'_M, hg'_ae⟩ := clampEndpoints_antitoneOn_abs_le hanti hM
  obtain ⟨φ₀, h₀, _, hh₀_anti, hh₀_M, _, hh₀_ae⟩ := exists_subseq_antitoneOn_ae_eq_of_weakTendsto
    hg'_anti hg'_M hg'_ae hG hweak tendsto_id
  let D : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt h₀ (Ioo (0 : ℝ) 1) x}
  have hD_count : D.Countable :=
    (hh₀_anti.mono Ioo_subset_Icc_self).countable_not_continuousWithinAt
  have hD_null : lebesgueUnitIcc D = 0 := hD_count.measure_zero lebesgueUnitIcc
  have hae_conv : ∀ᵐ x ∂lebesgueUnitIcc,
      Tendsto (fun n ↦ g n x) atTop (𝓝 ((H : ℝ → ℝ) x)) := by
    have hIoo_ae : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ Ioo (0 : ℝ) 1 := by
      rw [lebesgueUnitIcc_eq_restrict_Ioo]
      exact ae_restrict_mem measurableSet_Ioo
    have hnotD_ae : ∀ᵐ x ∂lebesgueUnitIcc, x ∉ D := compl_mem_ae_iff.mpr hD_null
    filter_upwards [hIoo_ae, hnotD_ae, hh₀_ae] with x hxIoo hxD hxH
    have hx_cont : ContinuousAt h₀ x :=
      continuousAt_of_continuousWithinAt_Ioo hxIoo
        (by simpa only [D, mem_ofPred_eq, hxIoo, true_and, not_not] using hxD)
    have htend_g' : Tendsto (fun n ↦ g' n x) atTop (𝓝 (h₀ x)) := by
      refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
      obtain ⟨χ, h₁, _, hh₁_anti, _, hconv₁, hh₁_ae⟩ :=
        exists_subseq_antitoneOn_ae_eq_of_weakTendsto hg'_anti hg'_M hg'_ae hG hweak hψ
      have h_eq : h₁ x = h₀ x := eq_at_continuousAt_of_antitoneOn_ae_eq
        (hh₁_anti.mono Ioo_subset_Icc_self) (hh₁_ae.trans hh₀_ae.symm) hxIoo hx_cont
      exact ⟨χ, h_eq ▸ hconv₁ x (Ioo_subset_Icc_self hxIoo)⟩
    have hg_eq_g' : ∀ n, g n x = g' n x := fun n ↦ by
      simp [g', not_le.mpr hxIoo.1, not_le.mpr hxIoo.2]
    simpa only [hg_eq_g', hxH] using htend_g'
  have hH_bound : ∀ᵐ x ∂lebesgueUnitIcc, |(H : ℝ → ℝ) x| ≤ M := by
    have hIcc_ae : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ Icc (0 : ℝ) 1 := by
      rw [lebesgueUnitIcc_def]
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [hh₀_ae, hIcc_ae] with x hx hxIcc
    rw [← hx]
    exact hh₀_M x hxIcc
  have hL1_conv : Tendsto (fun n ↦ ∫ x in Icc (0 : ℝ) 1, |g n x - (H : ℝ → ℝ) x|) atTop (𝓝 0) := by
    have hF_meas : ∀ n, AEStronglyMeasurable (fun x ↦ |g n x - (H : ℝ → ℝ) x|)
        lebesgueUnitIcc := fun n ↦
      continuous_abs.comp_aestronglyMeasurable
        ((aemeasurable_lebesgueUnitIcc_of_antitoneOn
          (hanti n)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable H))
    have h_bound : ∀ n, ∀ᵐ x ∂lebesgueUnitIcc, ‖|g n x - (H : ℝ → ℝ) x|‖ ≤ 2 * M := fun n ↦ by
      have hIoo_ae : ∀ᵐ x ∂lebesgueUnitIcc, x ∈ Ioo (0 : ℝ) 1 := by
        rw [lebesgueUnitIcc_eq_restrict_Ioo]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hIoo_ae, hH_bound] with x hxIoo hxH
      rw [Real.norm_eq_abs, abs_abs]
      calc
        |g n x - (H : ℝ → ℝ) x| ≤ |g n x| + |(H : ℝ → ℝ) x| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM n x hxIoo) hxH
        _ = 2 * M := by ring
    have h_lim : ∀ᵐ x ∂lebesgueUnitIcc,
        Tendsto (fun n ↦ |g n x - (H : ℝ → ℝ) x|) atTop (𝓝 0) := by
      filter_upwards [hae_conv] with x hx
      simpa only [sub_self, abs_zero] using (hx.sub_const ((H : ℝ → ℝ) x)).abs
    have htend := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ 2 * M) hF_meas
      (integrable_const (2 * M)) h_bound h_lim
    simpa only [integral_lebesgueUnitIcc, integral_zero] using htend
  have hLp_conv : Tendsto G atTop (𝓝 H) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hL1_conv.congr fun n ↦ ?_
    rw [L1.norm_eq_integral_norm, ← integral_lebesgueUnitIcc]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G n) H, hG n] with x hsub hxG
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs, hxG, abs_sub_comm]
  exact ⟨hae_conv, hLp_conv, hL1_conv⟩

end AntitoneOn

namespace MonotoneOn

/-- **Monotone tail bound on `[0, 1]`**: if `f : ℝ → ℝ` is monotone non-decreasing and
non-negative on `Set.Icc (0 : ℝ) 1`, then for every `x ∈ Set.Ico (0 : ℝ) 1`,
`f x ≤ (1 - x)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t`. -/
theorem apply_le_inv_one_sub_mul_setIntegral_Icc {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Icc (0 : ℝ) 1)) (hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    f x ≤ (1 - x)⁻¹ * ∫ t in Icc (0 : ℝ) 1, f t := by
  let g : ℝ → ℝ := fun t ↦ f (1 - t)
  have hg_anti : AntitoneOn g (Icc (0 : ℝ) 1) := fun s hs t ht hst ↦
    hmono ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
      ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩ (sub_le_sub_left hst 1)
  have hg_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t := fun t ht ↦
    hnonneg (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have h1x : 1 - x ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_le_self 1 hx.1⟩
  have hbound := AntitoneOn.apply_le_inv_mul_setIntegral_Icc hg_anti hg_nonneg h1x
  have hint_eq : ∫ t in Icc (0 : ℝ) 1, g t = ∫ t in Icc (0 : ℝ) 1, f t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [g]
  simpa only [g, sub_sub_cancel, hint_eq] using hbound

/-- **Helly–$L^1$ selection theorem on `[0, 1]` for monotone sequences**: if `g : ℕ → ℝ → ℝ` is a
sequence of monotone non-decreasing functions on `Set.Icc (0 : ℝ) 1` uniformly bounded in absolute
value by `M` on `Set.Icc (0 : ℝ) 1`, then there exist a strictly increasing subsequence `φ : ℕ → ℕ`
and a monotone non-decreasing function `h₀ : ℝ → ℝ` bounded by `M` on `Set.Icc (0 : ℝ) 1` such that
`g (φ k) x → h₀ x` for every `x ∈ Set.Icc (0 : ℝ) 1` and
`∫ x in Set.Icc (0 : ℝ) 1, |g (φ k) x - h₀ x| → 0`. -/
theorem exists_subseq_tendsto_ae_and_L1_Icc {M : ℝ} {g : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (g n) (Icc (0 : ℝ) 1))
    (hM : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |g n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (h₀ : ℝ → ℝ), StrictMono φ ∧ MonotoneOn h₀ (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |h₀ x| ≤ M) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun k ↦ g (φ k) x) atTop (𝓝 (h₀ x))) ∧
      Tendsto (fun k ↦ ∫ x in Icc (0 : ℝ) 1, |g (φ k) x - h₀ x|) atTop (𝓝 0) := by
  obtain ⟨φ, h₀, hφ, hh₀_anti, hh₀_M, hconv, hL1⟩ :=
    AntitoneOn.exists_subseq_tendsto_ae_and_L1_Icc (g := fun n x ↦ -g n x)
      (fun n ↦ (hmono n).neg) (fun n x hx ↦ by rw [abs_neg]; exact hM n x hx)
  refine ⟨φ, fun x ↦ -h₀ x, hφ, hh₀_anti.neg, fun x hx ↦ by rw [abs_neg]; exact hh₀_M x hx,
    fun x hx ↦ by simpa only [neg_neg] using (hconv x hx).neg, ?_⟩
  refine hL1.congr fun k ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [show -g (φ k) x - h₀ x = -(g (φ k) x - -h₀ x) by ring, abs_neg]

/-- **Interior $L^\infty$-to-pointwise bound for monotone functions**: if `f : ℝ → ℝ` is monotone
non-decreasing on `Set.Icc (0 : ℝ) 1` and `eLpNorm f ⊤ lebesgueUnitIcc ≤ ENNReal.ofReal M`
with `0 ≤ M`, then `|f x| ≤ M` for every `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem abs_le_of_eLpNorm_top_le {f : ℝ → ℝ} {M : ℝ}
    (hmono : MonotoneOn f (Icc (0 : ℝ) 1)) (hM : 0 ≤ M)
    (hnorm : eLpNorm f ⊤ lebesgueUnitIcc ≤ ENNReal.ofReal M) :
    ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ M := by
  have hneg := AntitoneOn.abs_le_of_eLpNorm_top_le hmono.neg hM
    (by change eLpNorm (-f) ⊤ lebesgueUnitIcc ≤ ENNReal.ofReal M; rwa [eLpNorm_neg])
  intro x hx
  simpa only [abs_neg] using hneg x hx

/-- **Helly weak-to-strong $L^1$ and a.e. convergence for monotone sequences**: if
`g : ℕ → ℝ → ℝ` is a sequence of monotone non-decreasing functions on `Set.Icc (0 : ℝ) 1` uniformly
bounded by `M` on `Set.Ioo (0 : ℝ) 1`, `G : ℕ → Lp ℝ 1 lebesgueUnitIcc` satisfies
`(G n : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g n`, and `G n` converges weakly in
`Lp ℝ 1 lebesgueUnitIcc` to `H`, then `g n x → (H : ℝ → ℝ) x` for `lebesgueUnitIcc`-a.e.
`x`, `G n → H` in `Lp ℝ 1 lebesgueUnitIcc`, and
`∫ x in Set.Icc (0 : ℝ) 1, |g n x - (H : ℝ → ℝ) x| → 0`. -/
theorem tendsto_ae_and_L1_of_weakTendsto {M : ℝ} {g : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (g n) (Icc (0 : ℝ) 1))
    (hM : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, |g n x| ≤ M)
    {G : ℕ → Lp ℝ 1 lebesgueUnitIcc}
    (hG : ∀ n, (G n : ℝ → ℝ) =ᵐ[lebesgueUnitIcc] g n)
    {H : Lp ℝ 1 lebesgueUnitIcc}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) (G n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) H))) :
    (∀ᵐ x ∂lebesgueUnitIcc, Tendsto (fun n ↦ g n x) atTop (𝓝 ((H : ℝ → ℝ) x))) ∧
      Tendsto G atTop (𝓝 H) ∧
      Tendsto (fun n ↦ ∫ x in Icc (0 : ℝ) 1, |g n x - (H : ℝ → ℝ) x|) atTop (𝓝 0) := by
  have hG_neg : ∀ n, ((-G n : Lp ℝ 1 lebesgueUnitIcc) : ℝ → ℝ) =ᵐ[lebesgueUnitIcc]
      fun x ↦ -g n x := fun n ↦ by
    filter_upwards [Lp.coeFn_neg (G n), hG n] with x h1 h2
    rw [h1, Pi.neg_apply, h2]
  have hweak_neg : Tendsto
      (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) (-G n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 lebesgueUnitIcc) (-H))) := by
    simpa only [map_neg] using hweak.neg
  obtain ⟨hae, hLp, hL1⟩ := AntitoneOn.tendsto_ae_and_L1_of_weakTendsto
    (g := fun n x ↦ -g n x) (fun n ↦ (hmono n).neg)
    (fun n x hx ↦ by rw [abs_neg]; exact hM n x hx) hG_neg hweak_neg
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae, Lp.coeFn_neg H] with x hx hneg
    rw [hneg, Pi.neg_apply] at hx
    simpa only [neg_neg] using hx.neg
  · simpa only [neg_neg] using hLp.neg
  · refine hL1.congr fun n ↦ integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg H] with x hneg
    rw [hneg, Pi.neg_apply, show -g n x - -(H : ℝ → ℝ) x = -(g n x - (H : ℝ → ℝ) x) by ring,
      abs_neg]

end MonotoneOn

/-! ### Lipschitz-to-Antitone Decomposition, Positivity on Subintervals, and $L^1$ Density -/

namespace LipschitzOnWith

/-- **Lipschitz-to-antitone decomposition on `[0, 1]`**: any non-negative `K`-Lipschitz function
`u : ℝ → ℝ` on `Set.Icc (0 : ℝ) 1` equals `g₁ - g₂` on `Set.Icc (0 : ℝ) 1` for two everywhere
non-negative, uniformly bounded, Borel-measurable functions `g₁, g₂ : ℝ → ℝ` that are antitone on
`Set.Icc (0 : ℝ) 1`. -/
theorem exists_eq_sub_antitoneOn_Icc {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc (0 : ℝ) 1))
    (hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) :
    ∃ g₁ g₂ : ℝ → ℝ,
      (∀ x, 0 ≤ g₁ x) ∧ (∀ x, 0 ≤ g₂ x) ∧
      (∃ M : ℝ, (∀ x, |g₁ x| ≤ M) ∧ (∀ x, |g₂ x| ≤ M)) ∧
      Measurable g₁ ∧ Measurable g₂ ∧
      AntitoneOn g₁ (Icc (0 : ℝ) 1) ∧ AntitoneOn g₂ (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, u x = g₁ x - g₂ x := by
  classical
  let f₁ : ℝ → ℝ := fun x ↦ u x + (K : ℝ) * (1 - x)
  let f₂ : ℝ → ℝ := fun x ↦ (K : ℝ) * (1 - x)
  let g₁ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator f₁
  let g₂ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator f₂
  have hf₂_anti : AntitoneOn f₂ (Icc (0 : ℝ) 1) := fun x _ y _ hxy ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_left hxy 1) K.coe_nonneg
  have hf₁_anti : AntitoneOn f₁ (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    have hlip : u y - u x ≤ (K : ℝ) * (y - x) := by
      have h1 := le_trans (le_abs_self (u y - u x)) (Real.dist_eq (u y) (u x) ▸
        hu.dist_le_mul y hy x hx)
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
    dsimp only [f₁]
    linarith
  have hg₁_nonneg : ∀ x, 0 ≤ g₁ x := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · dsimp only [g₁]
      rw [indicator_of_mem hx]
      exact add_nonneg (hnonneg x hx) (mul_nonneg K.coe_nonneg (sub_nonneg.mpr hx.2))
    · simp [g₁, hx]
  have hg₂_nonneg : ∀ x, 0 ≤ g₂ x := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · dsimp only [g₂]
      rw [indicator_of_mem hx]
      exact mul_nonneg K.coe_nonneg (sub_nonneg.mpr hx.2)
    · simp [g₂, hx]
  have hg₁_anti : AntitoneOn g₁ (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    simpa only [g₁, indicator_of_mem hx, indicator_of_mem hy] using hf₁_anti hx hy hxy
  have hg₂_anti : AntitoneOn g₂ (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    simpa only [g₂, indicator_of_mem hx, indicator_of_mem hy] using hf₂_anti hx hy hxy
  have hf₁_cont : ContinuousOn f₁ (Icc (0 : ℝ) 1) :=
    hu.continuousOn.add (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have hg₁_meas : Measurable g₁ := by
    rw [show g₁ = (Icc (0 : ℝ) 1).piecewise f₁ 0 by exact (Set.piecewise_eq_indicator).symm]
    exact hf₁_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hg₂_meas : Measurable g₂ :=
    (continuous_const.mul (continuous_const.sub continuous_id)).measurable.indicator
      measurableSet_Icc
  let M : ℝ := u 0 + (K : ℝ)
  have hM_nonneg : 0 ≤ M :=
    add_nonneg (hnonneg 0 ⟨le_rfl, zero_le_one⟩) K.coe_nonneg
  have hg₁_bdd : ∀ x, |g₁ x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hg₁_nonneg x)]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simpa [g₁, f₁, hx] using hg₁_anti ⟨le_rfl, zero_le_one⟩ hx hx.1
    · simpa [g₁, hx] using hM_nonneg
  have hg₂_bdd : ∀ x, |g₂ x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hg₂_nonneg x)]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hle : g₂ x ≤ (K : ℝ) := by
        simpa [g₂, f₂, hx] using hg₂_anti ⟨le_rfl, zero_le_one⟩ hx hx.1
      linarith [hnonneg 0 ⟨le_rfl, zero_le_one⟩]
    · simpa [g₂, hx] using hM_nonneg
  refine ⟨g₁, g₂, hg₁_nonneg, hg₂_nonneg, ⟨M, hg₁_bdd, hg₂_bdd⟩,
    hg₁_meas, hg₂_meas, hg₁_anti, hg₂_anti, fun x hx ↦ ?_⟩
  simp [g₁, g₂, f₁, f₂, hx]

/-- **Lipschitz-to-monotone decomposition on `[0, 1]`**: any non-negative `K`-Lipschitz function
`u : ℝ → ℝ` on `Set.Icc (0 : ℝ) 1` equals `g₁ - g₂` on `Set.Icc (0 : ℝ) 1` for two everywhere
non-negative, uniformly bounded, Borel-measurable functions `g₁, g₂ : ℝ → ℝ` that are monotone
non-decreasing on `Set.Icc (0 : ℝ) 1`. -/
theorem exists_eq_sub_monotoneOn_Icc {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc (0 : ℝ) 1))
    (hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) :
    ∃ g₁ g₂ : ℝ → ℝ,
      (∀ x, 0 ≤ g₁ x) ∧ (∀ x, 0 ≤ g₂ x) ∧
      (∃ M : ℝ, (∀ x, |g₁ x| ≤ M) ∧ (∀ x, |g₂ x| ≤ M)) ∧
      Measurable g₁ ∧ Measurable g₂ ∧
      MonotoneOn g₁ (Icc (0 : ℝ) 1) ∧ MonotoneOn g₂ (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, u x = g₁ x - g₂ x := by
  classical
  let f₁ : ℝ → ℝ := fun x ↦ u x + (K : ℝ) * x
  let f₂ : ℝ → ℝ := fun x ↦ (K : ℝ) * x
  let g₁ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator f₁
  let g₂ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator f₂
  have hf₂_mono : MonotoneOn f₂ (Icc (0 : ℝ) 1) := fun x _ y _ hxy ↦
    mul_le_mul_of_nonneg_left hxy K.coe_nonneg
  have hf₁_mono : MonotoneOn f₁ (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    have hlip : u x - u y ≤ (K : ℝ) * (y - x) := by
      have h1 := le_trans (le_abs_self (u x - u y)) (Real.dist_eq (u x) (u y) ▸
        hu.dist_le_mul x hx y hy)
      rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at h1
    dsimp only [f₁]
    linarith
  have hg₁_nonneg : ∀ x, 0 ≤ g₁ x := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · dsimp only [g₁]
      rw [indicator_of_mem hx]
      exact add_nonneg (hnonneg x hx) (mul_nonneg K.coe_nonneg hx.1)
    · simp [g₁, hx]
  have hg₂_nonneg : ∀ x, 0 ≤ g₂ x := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · dsimp only [g₂]
      rw [indicator_of_mem hx]
      exact mul_nonneg K.coe_nonneg hx.1
    · simp [g₂, hx]
  have hg₁_mono : MonotoneOn g₁ (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    simpa only [g₁, indicator_of_mem hx, indicator_of_mem hy] using hf₁_mono hx hy hxy
  have hg₂_mono : MonotoneOn g₂ (Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    simpa only [g₂, indicator_of_mem hx, indicator_of_mem hy] using hf₂_mono hx hy hxy
  have hf₁_cont : ContinuousOn f₁ (Icc (0 : ℝ) 1) :=
    hu.continuousOn.add (continuous_const.mul continuous_id).continuousOn
  have hg₁_meas : Measurable g₁ := by
    rw [show g₁ = (Icc (0 : ℝ) 1).piecewise f₁ 0 by exact (Set.piecewise_eq_indicator).symm]
    exact hf₁_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hg₂_meas : Measurable g₂ :=
    (continuous_const.mul continuous_id).measurable.indicator measurableSet_Icc
  let M : ℝ := u 1 + (K : ℝ)
  have hM_nonneg : 0 ≤ M := add_nonneg (hnonneg 1 ⟨zero_le_one, le_rfl⟩) K.coe_nonneg
  have hg₁_bdd : ∀ x, |g₁ x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hg₁_nonneg x)]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simpa [g₁, f₁, hx] using hg₁_mono hx ⟨zero_le_one, le_rfl⟩ hx.2
    · simpa [g₁, hx] using hM_nonneg
  have hg₂_bdd : ∀ x, |g₂ x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hg₂_nonneg x)]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hle : g₂ x ≤ (K : ℝ) := by
        simpa [g₂, f₂, hx] using hg₂_mono hx ⟨zero_le_one, le_rfl⟩ hx.2
      linarith [hnonneg 1 ⟨zero_le_one, le_rfl⟩]
    · simpa [g₂, hx] using hM_nonneg
  refine ⟨g₁, g₂, hg₁_nonneg, hg₂_nonneg, ⟨M, hg₁_bdd, hg₂_bdd⟩,
    hg₁_meas, hg₂_meas, hg₁_mono, hg₂_mono, fun x hx ↦ ?_⟩
  simp [g₁, g₂, f₁, f₂, hx]

end LipschitzOnWith

namespace MeasureTheory

/-- **Open-subinterval positivity for differences of antitone functions on `(0, 1)`**:
if `g₁, g₂ : ℝ → ℝ` are antitone on `Set.Ioo (0 : ℝ) 1` with
`0 < ∫ x in Set.Ioo (0 : ℝ) 1, (g₁ x - g₂ x)`, then there exist `0 < a < b < 1` and `0 < c` such
that `c ≤ g₁ x - g₂ x` for all `x ∈ Set.Ioo a b`. -/
theorem exists_const_le_Ioo_of_sub_antitoneOn_Ioo_pos {g₁ g₂ : ℝ → ℝ}
    (hg₁ : AntitoneOn g₁ (Ioo (0 : ℝ) 1)) (hg₂ : AntitoneOn g₂ (Ioo (0 : ℝ) 1))
    (hpos : 0 < ∫ x in Ioo (0 : ℝ) 1, (g₁ x - g₂ x)) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < c ∧
      ∀ x ∈ Ioo a b, c ≤ g₁ x - g₂ x := by
  let D : Set ℝ :=
    {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g₁ (Ioo (0 : ℝ) 1) x} ∪
    {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g₂ (Ioo (0 : ℝ) 1) x}
  have hD_count : D.Countable :=
    hg₁.countable_not_continuousWithinAt.union hg₂.countable_not_continuousWithinAt
  have hD_null : volume.restrict (Ioo (0 : ℝ) 1) D = 0 := hD_count.measure_zero _
  have hx₀ : ∃ x₀ ∈ Ioo (0 : ℝ) 1, x₀ ∉ D ∧ 0 < g₁ x₀ - g₂ x₀ := by
    by_contra! hle
    have hae : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), g₁ x - g₂ x ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hD_null]
        with x hx hxD
      exact hle x hx hxD
    exact hpos.not_ge (integral_nonpos_of_ae hae)
  obtain ⟨x₀, hx₀Ioo, hx₀D, hx₀_pos⟩ := hx₀
  have hcont₁ : ContinuousAt g₁ x₀ :=
    continuousAt_of_continuousWithinAt_Ioo hx₀Ioo (by
      by_contra hnc
      exact hx₀D (Or.inl ⟨hx₀Ioo, hnc⟩))
  have hcont₂ : ContinuousAt g₂ x₀ :=
    continuousAt_of_continuousWithinAt_Ioo hx₀Ioo (by
      by_contra hnc
      exact hx₀D (Or.inr ⟨hx₀Ioo, hnc⟩))
  have hcont : ContinuousAt (fun x ↦ g₁ x - g₂ x) x₀ := hcont₁.sub hcont₂
  let c : ℝ := (g₁ x₀ - g₂ x₀) / 2
  have hc : 0 < c := half_pos hx₀_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont c hc
  let a : ℝ := max (x₀ / 2) (x₀ - δ)
  let b : ℝ := min ((x₀ + 1) / 2) (x₀ + δ)
  have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hx₀Ioo.1)
  have hax₀ : a < x₀ := max_lt (half_lt_self hx₀Ioo.1) (sub_lt_self x₀ hδ_pos)
  have hx₀b : x₀ < b := lt_min (by linarith [hx₀Ioo.2]) (lt_add_of_pos_right x₀ hδ_pos)
  have hb_lt : b < 1 := min_lt_of_left_lt (by linarith [hx₀Ioo.2])
  refine ⟨a, b, c, ha_pos, hax₀.trans hx₀b, hb_lt, hc, fun x hx ↦ ?_⟩
  have hdist : dist x x₀ < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith [hx.2, min_le_right ((x₀ + 1) / 2) (x₀ + δ)]
    · linarith [hx.1, le_max_right (x₀ / 2) (x₀ - δ)]
  have h1 := hδ hdist
  rw [Real.dist_eq, abs_lt] at h1
  linarith [show c = (g₁ x₀ - g₂ x₀) / 2 from rfl]

/-- **Open-subinterval positivity for differences of antitone functions on `[0, 1]`**:
if `g₁, g₂ : ℝ → ℝ` are antitone on `Set.Icc (0 : ℝ) 1` with `0 < ∫ x in Set.Icc (0 : ℝ) 1,
(g₁ x - g₂ x)`, then there exist `0 < a < b < 1` and `0 < c` such that `c ≤ g₁ x - g₂ x` for all
`x ∈ Set.Ioo a b`. -/
theorem exists_const_le_Ioo_of_sub_antitoneOn_pos {g₁ g₂ : ℝ → ℝ}
    (hg₁ : AntitoneOn g₁ (Icc (0 : ℝ) 1)) (hg₂ : AntitoneOn g₂ (Icc (0 : ℝ) 1))
    (hpos : 0 < ∫ x in Icc (0 : ℝ) 1, (g₁ x - g₂ x)) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < c ∧
      ∀ x ∈ Ioo a b, c ≤ g₁ x - g₂ x := by
  rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm] at hpos
  exact exists_const_le_Ioo_of_sub_antitoneOn_Ioo_pos
    (hg₁.mono Ioo_subset_Icc_self) (hg₂.mono Ioo_subset_Icc_self) hpos

/-- **Open-subinterval a.e. positivity for functions a.e. equal to a difference of antitone
functions on `[0, 1]`**: if `h =ᵐ[lebesgueUnitIcc] g₁ - g₂` where `g₁, g₂` are antitone on
`Set.Icc (0 : ℝ) 1` and `0 < ∫ x in Set.Icc (0 : ℝ) 1, h x`, then there exist `0 < a < b < 1` and
`0 < c` such that `c ≤ g₁ x - g₂ x` for all `x ∈ Set.Ioo a b` and
`∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), c ≤ h x`. -/
theorem exists_const_le_ae_Ioo_of_sub_antitoneOn_pos {h g₁ g₂ : ℝ → ℝ}
    (hg₁ : AntitoneOn g₁ (Icc (0 : ℝ) 1)) (hg₂ : AntitoneOn g₂ (Icc (0 : ℝ) 1))
    (hh : h =ᵐ[lebesgueUnitIcc] g₁ - g₂)
    (hpos : 0 < ∫ x in Icc (0 : ℝ) 1, h x) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < c ∧
      (∀ x ∈ Ioo a b, c ≤ g₁ x - g₂ x) ∧
      ∀ᵐ x ∂(volume.restrict (Ioo a b)), c ≤ h x := by
  have hpos' : 0 < ∫ x in Icc (0 : ℝ) 1, (g₁ x - g₂ x) := by
    rw [← integral_lebesgueUnitIcc] at hpos ⊢
    change 0 < ∫ x, (g₁ - g₂) x ∂lebesgueUnitIcc
    rwa [← integral_congr_ae hh]
  obtain ⟨a, b, c, ha, hab, hb, hc, hle⟩ :=
    exists_const_le_Ioo_of_sub_antitoneOn_pos hg₁ hg₂ hpos'
  refine ⟨a, b, c, ha, hab, hb, hc, hle, ?_⟩
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.le hb.le)
  have hae_sub : h =ᵐ[volume.restrict (Ioo a b)] g₁ - g₂ := by
    rw [lebesgueUnitIcc_def] at hh
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hh
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sub] with x hx hxeq
  rw [hxeq]
  exact hle x hx

private lemma polynomial_posPart_lipschitzOn_Icc (p : ℝ[X]) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ max (p.eval x) 0) (Icc (0 : ℝ) 1) := by
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty)
    p.derivative.continuous.continuousOn.norm
  let K : ℝ≥0 := Real.toNNReal (max ‖p.derivative.eval x_max‖ 0)
  have hp_lip : LipschitzOnWith K (fun t ↦ p.eval t) (Icc (0 : ℝ) 1) := by
    refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ p.differentiableAt) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Polynomial.deriv]
    exact (hx_max hx).trans ((le_max_left _ 0).trans_eq
      (Real.coe_toNNReal _ (le_max_right _ 0)).symm)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  calc
    dist (max (p.eval x) 0) (max (p.eval y) 0) = |max (p.eval x) 0 - max (p.eval y) 0| :=
      Real.dist_eq _ _
    _ ≤ |p.eval x - p.eval y| := abs_max_sub_max_le_abs _ _ 0
    _ ≤ (K : ℝ) * dist x y := by simpa only [Real.dist_eq] using hp_lip.dist_le_mul x hx y hy

/-- **Density of non-negative Lipschitz probability densities in $L^1([0, 1])$**: for any
`f : ℝ → ℝ` integrable on `Set.Icc (0 : ℝ) 1` with `0 ≤ᵐ[lebesgueUnitIcc] f` and
`∫ x in Set.Icc (0 : ℝ) 1, f x = 1`, and any `ε > 0`, there exist `u : ℝ → ℝ` and `K : ℝ≥0` such
that `LipschitzOnWith K u (Set.Icc (0 : ℝ) 1)`, `∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x`,
`∫ x in Set.Icc (0 : ℝ) 1, u x = 1`, and `∫ x in Set.Icc (0 : ℝ) 1, |f x - u x| < ε`. -/
theorem exists_lipschitzOn_Icc_integral_abs_sub_lt {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1))
    (hnonneg : 0 ≤ᵐ[lebesgueUnitIcc] f)
    (hint : ∫ x in Icc (0 : ℝ) 1, f x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ℝ) (K : ℝ≥0), LipschitzOnWith K u (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) ∧
      ∫ x in Icc (0 : ℝ) 1, u x = 1 ∧
      ∫ x in Icc (0 : ℝ) 1, |f x - u x| < ε := by
  have hreg : lebesgueUnitIcc.WeaklyRegular := by
    rw [lebesgueUnitIcc_def]
    exact Measure.WeaklyRegular.restrict_of_measure_ne_top
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hf' : Integrable f lebesgueUnitIcc := integrable_lebesgueUnitIcc_iff.mpr hf
  let δ : ℝ := min ε 1 / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hg_int, hg_mem⟩ := hf'.exists_boundedContinuous_integral_sub_le hδ
  let g_pos : ℝ → ℝ := fun x ↦ max (g x) 0
  have hg_pos_cont : Continuous g_pos := g.continuous.max continuous_const
  have hg_pos_int : Integrable g_pos lebesgueUnitIcc :=
    integrable_lebesgueUnitIcc_iff.mpr hg_pos_cont.continuousOn.integrableOn_Icc
  have hfg_pos : ∫ x, |f x - g_pos x| ∂lebesgueUnitIcc ≤ δ := by
    have hae : ∀ᵐ x ∂lebesgueUnitIcc, |f x - g_pos x| ≤ |f x - g x| := by
      filter_upwards [hnonneg] with x hx
      by_cases hgx : g x ≤ 0
      · have hgp : g_pos x = 0 := max_eq_right hgx
        rw [hgp, sub_zero, abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (hgx.trans hx))]
        linarith
      · have hgp : g_pos x = g x := max_eq_left (not_le.mp hgx).le
        rw [hgp]
    have h1 : Integrable (fun x ↦ |f x - g_pos x|) lebesgueUnitIcc :=
      (hf'.sub hg_pos_int).abs
    have h2 : Integrable (fun x ↦ |f x - g x|) lebesgueUnitIcc := (hf'.sub hg_mem).abs
    exact (integral_mono_ae h1 h2 hae).trans (by simpa only [Real.norm_eq_abs] using hg_int)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g_pos hg_pos_cont.continuousOn δ hδ
  let v : ℝ → ℝ := fun x ↦ max (p.eval x) 0
  have hv_cont : Continuous v := p.continuous.max continuous_const
  have hv_int : Integrable v lebesgueUnitIcc :=
    integrable_lebesgueUnitIcc_iff.mpr hv_cont.continuousOn.integrableOn_Icc
  have hgv_int : ∫ x, |g_pos x - v x| ∂lebesgueUnitIcc ≤ δ := by
    have hconst : ∫ _ : ℝ, δ ∂lebesgueUnitIcc = δ := by
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    rw [← hconst]
    refine integral_mono_ae (hg_pos_int.sub hv_int).abs (integrable_const δ) ?_
    rw [lebesgueUnitIcc_def]
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    dsimp only
    have hg0 : 0 ≤ g_pos x := le_max_right _ _
    have hpx : |p.eval x - g_pos x| < δ := hp x hx
    by_cases hvp : p.eval x ≤ 0
    · have hv0 : v x = 0 := max_eq_right hvp
      rw [hv0, sub_zero, abs_of_nonneg hg0]
      rw [abs_lt] at hpx
      linarith
    · have hv0 : v x = p.eval x := max_eq_left (not_le.mp hvp).le
      rw [hv0, abs_sub_comm]
      exact hpx.le
  have hfv_int : ∫ x, |f x - v x| ∂lebesgueUnitIcc ≤ 2 * δ := by
    have hle : ∀ x, |f x - v x| ≤ |f x - g_pos x| + |g_pos x - v x| := fun x ↦ by
      simpa only [sub_add_sub_cancel] using abs_add_le (f x - g_pos x) (g_pos x - v x)
    have h1 : Integrable (fun x ↦ |f x - g_pos x|) lebesgueUnitIcc :=
      (hf'.sub hg_pos_int).abs
    have h2 : Integrable (fun x ↦ |g_pos x - v x|) lebesgueUnitIcc :=
      (hg_pos_int.sub hv_int).abs
    calc
      ∫ x, |f x - v x| ∂lebesgueUnitIcc
          ≤ ∫ x, (|f x - g_pos x| + |g_pos x - v x|) ∂lebesgueUnitIcc :=
        integral_mono (hf'.sub hv_int).abs (h1.add h2) hle
      _ = ∫ x, |f x - g_pos x| ∂lebesgueUnitIcc +
            ∫ x, |g_pos x - v x| ∂lebesgueUnitIcc := integral_add h1 h2
      _ ≤ δ + δ := add_le_add hfg_pos hgv_int
      _ = 2 * δ := by ring
  let I : ℝ := ∫ x in Icc (0 : ℝ) 1, v x
  have hI_eq_unit : I = ∫ x, v x ∂lebesgueUnitIcc := (integral_lebesgueUnitIcc v).symm
  have hI_sub : |I - 1| ≤ 2 * δ := by
    have hI_eq : I - 1 = ∫ x, (v x - f x) ∂lebesgueUnitIcc := by
      rw [hI_eq_unit, ← hint, ← integral_lebesgueUnitIcc f, integral_sub hv_int hf']
    rw [hI_eq]
    calc
      |∫ x, (v x - f x) ∂lebesgueUnitIcc|
          ≤ ∫ x, |v x - f x| ∂lebesgueUnitIcc := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := lebesgueUnitIcc) (fun x ↦ v x - f x)
      _ = ∫ x, |f x - v x| ∂lebesgueUnitIcc :=
        integral_congr_ae (ae_of_all _ fun x ↦ abs_sub_comm _ _)
      _ ≤ 2 * δ := hfv_int
  have h2δ_le : 2 * δ ≤ 1 / 4 := by
    dsimp only [δ]
    linarith [min_le_right ε 1]
  have hI_pos : 0 < I := by
    have h1 := (abs_le.mp hI_sub).1
    linarith
  let u : ℝ → ℝ := fun x ↦ I⁻¹ * v x
  obtain ⟨K_p, hv_lip⟩ := polynomial_posPart_lipschitzOn_Icc p
  let c_inv : ℝ≥0 := ⟨I⁻¹, by positivity⟩
  have hu_lip : LipschitzOnWith (c_inv * K_p) u (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    calc
      dist (u x) (u y) = I⁻¹ * dist (v x) (v y) := by
        rw [Real.dist_eq, Real.dist_eq, show u x - u y = I⁻¹ * (v x - v y) by dsimp [u]; ring,
          abs_mul, abs_of_pos (inv_pos.mpr hI_pos)]
      _ ≤ (c_inv : ℝ) * ((K_p : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hv_lip.dist_le_mul x hx y hy) (inv_pos.mpr hI_pos).le
      _ = ((c_inv * K_p : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  have hu_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x := fun x _ ↦
    mul_nonneg (inv_pos.mpr hI_pos).le (le_max_right _ _)
  have hu_int : ∫ x in Icc (0 : ℝ) 1, u x = 1 := by
    dsimp only [u]
    rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  have hu_err : ∫ x in Icc (0 : ℝ) 1, |f x - u x| < ε := by
    have h_pt : ∀ x, |f x - u x| ≤ |f x - v x| + |1 - I⁻¹| * v x := fun x ↦ by
      calc
        |f x - u x| = |(f x - v x) + (1 - I⁻¹) * v x| := by
          congr 1; dsimp [u]; ring
        _ ≤ |f x - v x| + |(1 - I⁻¹) * v x| := abs_add_le _ _
        _ = |f x - v x| + |1 - I⁻¹| * v x := by
          rw [abs_mul, abs_of_nonneg (le_max_right (p.eval x) 0)]
    have h_int_u : Integrable (fun x ↦ |f x - u x|) lebesgueUnitIcc :=
      (hf'.sub (hv_int.const_mul I⁻¹)).abs
    have h1 : Integrable (fun x ↦ |f x - v x|) lebesgueUnitIcc := (hf'.sub hv_int).abs
    have h2 : Integrable (fun x ↦ |1 - I⁻¹| * v x) lebesgueUnitIcc :=
      hv_int.const_mul |1 - I⁻¹|
    have h_mul : |1 - I⁻¹| * I = |I - 1| := by
      calc
        |1 - I⁻¹| * I = |1 - I⁻¹| * |I| := by rw [abs_of_pos hI_pos]
        _ = |(1 - I⁻¹) * I| := (abs_mul _ _).symm
        _ = |I - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hI_pos.ne']
    calc
      ∫ x in Icc (0 : ℝ) 1, |f x - u x|
          = ∫ x, |f x - u x| ∂lebesgueUnitIcc := (integral_lebesgueUnitIcc _).symm
      _ ≤ ∫ x, (|f x - v x| + |1 - I⁻¹| * v x) ∂lebesgueUnitIcc :=
        integral_mono h_int_u (h1.add h2) h_pt
      _ = ∫ x, |f x - v x| ∂lebesgueUnitIcc + |1 - I⁻¹| * I := by
        rw [integral_add h1 h2, integral_const_mul, ← hI_eq_unit]
      _ = ∫ x, |f x - v x| ∂lebesgueUnitIcc + |I - 1| := by rw [h_mul]
      _ ≤ 2 * δ + 2 * δ := add_le_add hfv_int hI_sub
      _ = min ε 1 / 2 := by dsimp only [δ]; ring
      _ < ε := by linarith [min_le_left ε 1]
  exact ⟨u, c_inv * K_p, hu_lip, hu_nonneg, hu_int, hu_err⟩

end MeasureTheory

end PaperLib
