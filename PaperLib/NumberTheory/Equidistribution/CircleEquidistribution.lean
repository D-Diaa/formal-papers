module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Equidistribution on the Additive Circle and Cubic-Block Angle Sequences

This module defines uniform distribution (equidistribution) on the additive circle
`AddCircle (2 * π)` with respect to normalized Haar measure `AddCircle.haarAddCircle`, establishes
equivalence with asymptotic arc-frequency convergence on half-open and closed intervals, and
constructs and analyzes the deterministic cubic-block angle sequence:

1. **Uniform distribution on `AddCircle (2 * π)`**
   (`PaperLib.AddCircle.IsUniformlyDistribOnCircle`): a sequence `θ : ℕ → AddCircle (2 * π)` is
   uniformly distributed if for every continuous `f : C(AddCircle (2 * π), ℝ)`, the Cesàro
   averages `(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k)` converge to
   `∫ t, f t ∂AddCircle.haarAddCircle`.
2. **Cubic-block equidistant sequence** (`PaperLib.AddCircle.cubicBlockOffset`,
   `PaperLib.AddCircle.cubicBlockIndex`, `PaperLib.AddCircle.cubicBlockPos`,
   `PaperLib.AddCircle.cubicBlockAngleReal`, `PaperLib.AddCircle.cubicBlockAngle`): for `m : ℕ`,
   the `m`-th block has length `(m + 3) ^ 3` and steps through the equidistant angles
   `2 * π * j / (m + 3) ^ 3` (`0 ≤ j < (m + 3) ^ 3`). Starting at `3 ^ 3 = 27` avoids the
   degenerate `2 ^ 3 = 8` step `2 * (2 * π / 8) = π / 2` where `cos` vanishes.
3. **Equidistribution and positive cosine product**: `PaperLib.AddCircle.cubicBlockAngle` is
   uniformly distributed on `AddCircle (2 * π)` and its partial cosine products stay uniformly
   bounded away from zero.

## Main definitions

* `PaperLib.AddCircle.IsUniformlyDistribOnCircle`: Weyl equidistribution on `AddCircle (2 * π)`.
* `PaperLib.AddCircle.cubicBlockOffset`, `PaperLib.AddCircle.cubicBlockIndex`,
  `PaperLib.AddCircle.cubicBlockPos`: indexing arithmetic for blocks of length `(m + 3) ^ 3`.
* `PaperLib.AddCircle.cubicBlockAngleReal`, `PaperLib.AddCircle.cubicBlockAngle`: real
  representatives in `[0, 2 * π)` and circle projections of the cubic-block angle sequence.

## Main results

* `PaperLib.AddCircle.isUniformlyDistribOnCircle_iff_Ico`,
  `PaperLib.AddCircle.isUniformlyDistribOnCircle_iff_Icc`: equivalence between continuous-test
  equidistribution and asymptotic arc-frequency convergence on `[a, b)` and `[a, b]`.
* `PaperLib.AddCircle.IsUniformlyDistribOnCircle.tendsto_circleSphereHomeomorph`: pushforward of
  equidistribution to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`.
* `PaperLib.AddCircle.isUniformlyDistribOnCircle_cubicBlockAngle`: equidistribution of the
  cubic-block angle sequence.
* `PaperLib.AddCircle.exists_pos_forall_le_prod_cos_two_mul_sub_cubicBlockAngle`: uniform strictly
  positive lower bound on partial products of `cos (2 * (α_{k+1} - α_k))`.
* `PaperLib.AddCircle.exists_nontrivial_isUniformlyDistribOnCircle`,
  `PaperLib.AddCircle.exists_nontrivial_not_isUniformlyDistribOnCircle`: positive and negative
  nontrivial witnesses.

## References

* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. 77 (1916), 313–352,
  DOI: 10.1007/bf01475864.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  Mathematical Series 32, Princeton University Press, 1972, DOI: 10.1515/9781400883899.
* J. Van Schaftingen, *Universal approximation of symmetrizations by polarizations*, Proc. Amer.
  Math. Soc. 134 (2005), 177–186, DOI: 10.1090/s0002-9939-05-08325-5.
* A. Volčič, *Random Steiner symmetrizations of sets and functions*, Calc. Var. Partial
  Differential Equations 46 (2012), 555–569, DOI: 10.1007/s00526-012-0493-4.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, Boca Raton, 2015,
  DOI: 10.1201/b19172.
-/

public section

noncomputable section

open AddCircle Filter MeasureTheory Real Set Topology
open scoped ENNReal Topology

namespace PaperLib.AddCircle

local instance factTwoPiPosCircleEquidistrib : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### Uniform distribution on `AddCircle (2 * π)` -/

/-- A sequence `θ : ℕ → AddCircle (2 * π)` is *uniformly distributed* on `AddCircle (2 * π)`
if for every continuous `f : C(AddCircle (2 * π), ℝ)`, the Cesàro averages
`(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k)` converge to
`∫ t, f t ∂AddCircle.haarAddCircle`. -/
def IsUniformlyDistribOnCircle (θ : ℕ → AddCircle (2 * π)) : Prop :=
  ∀ f : C(AddCircle (2 * π), ℝ),
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k)) atTop
      (𝓝 (∫ t, f t ∂AddCircle.haarAddCircle))

/-- Definitional unfolding of `IsUniformlyDistribOnCircle`. -/
theorem isUniformlyDistribOnCircle_def (θ : ℕ → AddCircle (2 * π)) :
    IsUniformlyDistribOnCircle θ =
      ∀ f : C(AddCircle (2 * π), ℝ),
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k)) atTop
          (𝓝 (∫ t, f t ∂AddCircle.haarAddCircle)) := by
  rw [IsUniformlyDistribOnCircle]

/-- Equational characterization of `IsUniformlyDistribOnCircle`. -/
@[grind =]
theorem isUniformlyDistribOnCircle_iff (θ : ℕ → AddCircle (2 * π)) :
    IsUniformlyDistribOnCircle θ ↔
      ∀ f : C(AddCircle (2 * π), ℝ),
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k)) atTop
          (𝓝 (∫ t, f t ∂AddCircle.haarAddCircle)) := Iff.rfl

/-- Pushing a uniformly distributed circle sequence forward along `TauCeti.circleSphereHomeomorph`
converges in Cesàro mean to the uniform sphere integral on `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsUniformlyDistribOnCircle.tendsto_circleSphereHomeomorph
    {θ : ℕ → AddCircle (2 * π)} (hθ : IsUniformlyDistribOnCircle θ)
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (TauCeti.circleSphereHomeomorph (θ k)))
      atTop
      (𝓝 (∫ u, g u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) := by
  let f : C(AddCircle (2 * π), ℝ) :=
    ⟨fun t ↦ g (TauCeti.circleSphereHomeomorph t),
      g.continuous.comp TauCeti.circleSphereHomeomorph.continuous⟩
  have hint :
      ∫ t, f t ∂AddCircle.haarAddCircle =
        ∫ u, g u ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable
        g.continuous.aestronglyMeasurable]
    rfl
  rw [← hint]
  exact hθ f

/-! ### Continuous tent / piecewise-linear approximations on `AddCircle (2 * π)` -/

/-- A continuous piecewise-linear bump function on `ℝ`, equal to `1` on `[a, b]` and `0` outside
`(a - δ, b + δ)` for `δ > 0`. -/
private def realTent (a b δ x : ℝ) : ℝ :=
  min 1 (max 0 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)))

private lemma continuous_realTent (a b δ : ℝ) : Continuous (realTent a b δ) := by
  unfold realTent
  fun_prop

private lemma realTent_nonneg (a b δ x : ℝ) : 0 ≤ realTent a b δ x := by
  unfold realTent
  exact le_min zero_le_one (le_max_left 0 _)

private lemma realTent_le_one (a b δ x : ℝ) : realTent a b δ x ≤ 1 :=
  min_le_left _ _

private lemma realTent_eq_one_of_mem_Icc {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Set.Icc a b) :
    realTent a b δ x = 1 := by
  unfold realTent
  have h1 : 1 ≤ (x - (a - δ)) / δ := by
    rw [le_div_iff₀ hδ]; linarith [hx.1]
  have h2 : 1 ≤ ((b + δ) - x) / δ := by
    rw [le_div_iff₀ hδ]; linarith [hx.2]
  have h3 : 1 ≤ min ((x - (a - δ)) / δ) (((b + δ) - x) / δ) := le_min h1 h2
  have h4 : 1 ≤ max 0 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) := le_max_of_le_right h3
  exact min_eq_left h4

private lemma realTent_eq_zero_of_notMem_Ioo {a b δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∉ Set.Ioo (a - δ) (b + δ)) : realTent a b δ x = 0 := by
  unfold realTent
  have hle : min ((x - (a - δ)) / δ) (((b + δ) - x) / δ) ≤ 0 := by
    rcases le_or_gt x (a - δ) with h | h
    · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · have hb : b + δ ≤ x := by
        by_contra hlt
        exact hx ⟨h, lt_of_not_ge hlt⟩
      exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [max_eq_left hle, min_eq_right zero_le_one]

/-- Lifts a continuous function `g : ℝ → ℝ` with `g 0 = g (2 * π)` to a continuous map on
`AddCircle (2 * π)` agreeing with `g` on `[0, 2 * π)`. -/
private def liftIcoContinuous {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (2 * π)))
    (hend : g 0 = g (2 * π)) : C(AddCircle (2 * π), ℝ) :=
  ⟨AddCircle.liftIco (2 * π) 0 g, AddCircle.liftIco_zero_continuous hend hg⟩

private lemma liftIcoContinuous_coe {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (2 * π)))
    (hend : g 0 = g (2 * π)) {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * π)) :
    liftIcoContinuous hg hend (x : AddCircle (2 * π)) = g x :=
  AddCircle.liftIco_coe_apply (p := 2 * π) (a := 0) ⟨hx.1, by linarith [hx.2]⟩

private lemma integral_haarAddCircle_liftIcoContinuous {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 (2 * π))) (hend : g 0 = g (2 * π)) :
    ∫ t : AddCircle (2 * π), liftIcoContinuous hg hend t ∂AddCircle.haarAddCircle =
      (2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), g x := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  congr 1
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 2 * π := by
    rw [ae_iff]
    simp
  exact intervalIntegral.integral_congr_ae (by
    filter_upwards [hae] with x hx hmem
    rw [Set.uIoc_of_le two_pi_pos.le] at hmem
    exact liftIcoContinuous_coe hg hend ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hx⟩)

/-- Arc-indicator characterization of `IsUniformlyDistribOnCircle` on half-open intervals `[a, b)`
inside `[0, 2 * π]`. -/
theorem isUniformlyDistribOnCircle_iff_Ico (θ : ℕ → AddCircle (2 * π)) :
    IsUniformlyDistribOnCircle θ ↔
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * π →
        Tendsto
          (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ))
          atTop (𝓝 ((b - a) / (2 * π))) := by
  constructor
  · intro hθ a b ha hab hb
    -- Handle degenerate case a = b
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp only [Set.Ico_self, Set.indicator_empty, Finset.sum_const_zero, mul_zero, sub_self,
        zero_div]
      exact tendsto_const_nhds
    -- Handle full interval [0, 2π)
    by_cases hfull : a = 0 ∧ b = 2 * π
    · rcases hfull with ⟨rfl, rfl⟩
      have hone : ∀ k : ℕ,
          (Set.Ico (0 : ℝ) (2 * π)).indicator (fun _ ↦ (1 : ℝ))
            (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) = 1 := fun k ↦ by
        have hmem : (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) ∈ Set.Ico 0 (2 * π) := by
          simpa [zero_add] using (AddCircle.equivIco (2 * π) 0 (θ k)).2
        exact Set.indicator_of_mem hmem _
      simp_rw [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_zero,
        div_self two_pi_pos.ne']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (inv_mul_cancel₀ hN').symm
    -- Now a < b and not (a = 0 ∧ b = 2π).
    -- Sandwich the indicator of [a, b) with continuous periodic functions on AddCircle (2π).
    -- Shift by a so the interval becomes [0, L) with 0 < L < 2π.
    let L : ℝ := b - a
    have : 0 < L := sub_pos.mpr hab_lt
    have hL_lt : L < 2 * π := by
      by_contra hge
      push Not at hge
      have ha0 : a = 0 := by linarith
      have hb2 : b = 2 * π := by linarith
      exact hfull ⟨ha0, hb2⟩
    -- Shift θ by -a: φ k = θ k - a
    let φ : ℕ → AddCircle (2 * π) := fun k ↦ θ k - (a : AddCircle (2 * π))
    have hφ_ud : IsUniformlyDistribOnCircle φ := by
      intro f
      let f' : C(AddCircle (2 * π), ℝ) :=
        f.comp ⟨fun t ↦ t - (a : AddCircle (2 * π)), continuous_id.sub continuous_const⟩
      have hint :
          ∫ t, f' t ∂AddCircle.haarAddCircle = ∫ t, f t ∂AddCircle.haarAddCircle := by
        simpa [f', sub_eq_add_neg] using
          (MeasureTheory.integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
            (f : AddCircle (2 * π) → ℝ) (-(a : AddCircle (2 * π))))
      rw [← hint]
      exact hθ f'
    have hmem_iff : ∀ k : ℕ,
        (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) ∈ Set.Ico a b ↔
          (AddCircle.equivIco (2 * π) 0 (φ k) : ℝ) ∈ Set.Ico 0 L := by
      intro k
      set x : ℝ := (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ)
      have hx : x ∈ Set.Ico 0 (2 * π) := by
        simpa [zero_add] using (AddCircle.equivIco (2 * π) 0 (θ k)).2
      have hx_coe : (x : AddCircle (2 * π)) = θ k := AddCircle.coe_equivIco
      have hφ_coe : φ k = ((x - a : ℝ) : AddCircle (2 * π)) := by
        simp [φ, hx_coe, QuotientAddGroup.mk_sub]
      by_cases hxa : a ≤ x
      · have hxa_mem : x - a ∈ Set.Ico 0 (0 + 2 * π) := by
          constructor <;> linarith [hx.1, hx.2]
        have hval : (AddCircle.equivIco (2 * π) 0 (φ k) : ℝ) = x - a := by
          rw [hφ_coe, AddCircle.equivIco_coe_of_mem hxa_mem]
        rw [hval]
        simp only [Set.mem_Ico, L]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      · push Not at hxa
        have hxa_mem : x - a + 2 * π ∈ Set.Ico 0 (0 + 2 * π) := by
          constructor <;> linarith [hx.1, hx.2]
        have hφ_coe' : φ k = ((x - a + 2 * π : ℝ) : AddCircle (2 * π)) := by
          rw [hφ_coe, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
        have hval : (AddCircle.equivIco (2 * π) 0 (φ k) : ℝ) = x - a + 2 * π := by
          rw [hφ_coe', AddCircle.equivIco_coe_of_mem hxa_mem]
        rw [hval]
        simp only [Set.mem_Ico, L]
        constructor
        · intro h; linarith [h.1]
        · intro h; linarith [h.2, hx.1, hb]
    have hsum_eq : ∀ N : ℕ,
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) =
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            (Set.Ico 0 L).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 (φ k) : ℝ) := by
      intro N
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) ∈ Set.Ico a b
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem_iff k).mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem_iff k).mpr h)]
    simp_rw [hsum_eq]
    -- Now prove convergence for [0, L) with 0 < L < 2π using ε-tight continuous brackets.
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (min (L / 4) ((2 * π - L) / 4)) (ε * π / 2)
    have hδ_pos : 0 < δ := by
      have h1 : 0 < L / 4 := by linarith
      have h2 : 0 < (2 * π - L) / 4 := by linarith
      have h3 : 0 < ε * π / 2 := by positivity
      exact lt_min (lt_min h1 h2) h3
    have hδ_L : 2 * δ < L := by
      have : δ ≤ L / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hδ_gap : 2 * δ < 2 * π - L := by
      have : δ ≤ (2 * π - L) / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hδ_eps : 2 * δ / (2 * π) < ε := by
      have hle : δ ≤ ε * π / 2 := min_le_right _ _
      rw [div_lt_iff₀ two_pi_pos]
      nlinarith [Real.pi_pos]
    -- Lower continuous function: tent on [δ, L - δ] with margin δ (vanishes at 0 and 2π)
    let gLo : ℝ → ℝ := realTent δ (L - δ) δ
    have hgLo_cont : ContinuousOn gLo (Set.Icc 0 (2 * π)) :=
      (continuous_realTent _ _ _).continuousOn
    have hgLo_end : gLo 0 = gLo (2 * π) := by
      have h0 : gLo 0 = 0 := realTent_eq_zero_of_notMem_Ioo hδ_pos (by simp [Set.mem_Ioo])
      have h2 : gLo (2 * π) = 0 := realTent_eq_zero_of_notMem_Ioo hδ_pos (by
        simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith)
      rw [h0, h2]
    let fLo : C(AddCircle (2 * π), ℝ) := liftIcoContinuous hgLo_cont hgLo_end
    -- Upper continuous function: 1 - tent on [L + δ, 2π - δ] with margin δ (equals 1 at 0, 2π)
    let gHi : ℝ → ℝ := fun x ↦ 1 - realTent (L + δ) (2 * π - δ) δ x
    have hgHi_cont : ContinuousOn gHi (Set.Icc 0 (2 * π)) :=
      (continuous_const.sub (continuous_realTent _ _ _)).continuousOn
    have hgHi_end : gHi 0 = gHi (2 * π) := by
      have h0 : realTent (L + δ) (2 * π - δ) δ 0 = 0 :=
        realTent_eq_zero_of_notMem_Ioo hδ_pos (by
          simp only [Set.mem_Ioo, not_and]; intro h; linarith)
      have h2 : realTent (L + δ) (2 * π - δ) δ (2 * π) = 0 :=
        realTent_eq_zero_of_notMem_Ioo hδ_pos (by
          simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith)
      simp [gHi, h0, h2]
    let fHi : C(AddCircle (2 * π), ℝ) := liftIcoContinuous hgHi_cont hgHi_end
    have hLo_le : ∀ t : AddCircle (2 * π),
        fLo t ≤ (Set.Ico 0 L).indicator (fun _ ↦ (1 : ℝ))
          (AddCircle.equivIco (2 * π) 0 t : ℝ) := by
      intro t
      set x : ℝ := (AddCircle.equivIco (2 * π) 0 t : ℝ)
      have hx : x ∈ Set.Ico 0 (2 * π) := by
        simpa [zero_add] using (AddCircle.equivIco (2 * π) 0 t).2
      have ht : t = (x : AddCircle (2 * π)) := (AddCircle.coe_equivIco).symm
      rw [ht, liftIcoContinuous_coe hgLo_cont hgLo_end hx]
      by_cases hxL : x ∈ Set.Ico 0 L
      · rw [Set.indicator_of_mem hxL]; exact realTent_le_one _ _ _ _
      · rw [Set.indicator_of_notMem hxL]
        have hnot : x ∉ Set.Ioo (δ - δ) (L - δ + δ) := by
          intro hmem
          exact hxL ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        dsimp [gLo]
        rw [realTent_eq_zero_of_notMem_Ioo hδ_pos hnot]
    have hHi_ge : ∀ t : AddCircle (2 * π),
        (Set.Ico 0 L).indicator (fun _ ↦ (1 : ℝ))
          (AddCircle.equivIco (2 * π) 0 t : ℝ) ≤ fHi t := by
      intro t
      set x : ℝ := (AddCircle.equivIco (2 * π) 0 t : ℝ)
      have hx : x ∈ Set.Ico 0 (2 * π) := by
        simpa [zero_add] using (AddCircle.equivIco (2 * π) 0 t).2
      have ht : t = (x : AddCircle (2 * π)) := (AddCircle.coe_equivIco).symm
      rw [ht, liftIcoContinuous_coe hgHi_cont hgHi_end hx]
      by_cases hxL : x ∈ Set.Ico 0 L
      · rw [Set.indicator_of_mem hxL]
        have hnot : x ∉ Set.Ioo (L + δ - δ) (2 * π - δ + δ) := by
          intro hmem
          linarith [hmem.1, hxL.2]
        simp [gHi, realTent_eq_zero_of_notMem_Ioo hδ_pos hnot]
      · rw [Set.indicator_of_notMem hxL]
        dsimp [gHi]
        linarith [realTent_le_one (L + δ) (2 * π - δ) δ x]
    have hint_Lo :
        L / (2 * π) - 2 * δ / (2 * π) ≤ ∫ t, fLo t ∂AddCircle.haarAddCircle := by
      rw [integral_haarAddCircle_liftIcoContinuous]
      have hge : L - 2 * δ ≤ ∫ x in (0 : ℝ)..(2 * π), gLo x := by
        have hsplit1 : ∫ x in (0 : ℝ)..(2 * π), gLo x =
            (∫ x in (0 : ℝ)..δ, gLo x) + (∫ x in δ..(2 * π), gLo x) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((continuous_realTent _ _ _).intervalIntegrable _ _)
            ((continuous_realTent _ _ _).intervalIntegrable _ _)).symm
        have hsplit2 : ∫ x in δ..(2 * π), gLo x =
            (∫ x in δ..(L - δ), gLo x) + (∫ x in (L - δ)..(2 * π), gLo x) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((continuous_realTent _ _ _).intervalIntegrable _ _)
            ((continuous_realTent _ _ _).intervalIntegrable _ _)).symm
        have hI1 : 0 ≤ ∫ x in (0 : ℝ)..δ, gLo x :=
          intervalIntegral.integral_nonneg hδ_pos.le fun x _ ↦ realTent_nonneg _ _ _ x
        have hI3 : 0 ≤ ∫ x in (L - δ)..(2 * π), gLo x :=
          intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ realTent_nonneg _ _ _ x
        have hI2 : ∫ x in δ..(L - δ), gLo x = L - 2 * δ := by
          have heq : Set.EqOn gLo (fun _ ↦ (1 : ℝ)) (Set.uIcc δ (L - δ)) := by
            intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            exact realTent_eq_one_of_mem_Icc hδ_pos hx
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
            mul_one]
          ring
        linarith
      calc L / (2 * π) - 2 * δ / (2 * π)
        _ = (2 * π)⁻¹ * (L - 2 * δ) := by ring
        _ ≤ (2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), gLo x :=
          mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr two_pi_pos.le)
    have hint_Hi :
        ∫ t, fHi t ∂AddCircle.haarAddCircle ≤ L / (2 * π) + 2 * δ / (2 * π) := by
      rw [integral_haarAddCircle_liftIcoContinuous]
      have hle : ∫ x in (0 : ℝ)..(2 * π), gHi x ≤ L + 2 * δ := by
        have hsub : ∫ x in (0 : ℝ)..(2 * π), gHi x =
            2 * π - ∫ x in (0 : ℝ)..(2 * π), realTent (L + δ) (2 * π - δ) δ x := by
          have h1 := intervalIntegral.integral_sub
            ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 (2 * π))
            ((continuous_realTent (L + δ) (2 * π - δ) δ).intervalIntegrable 0 (2 * π))
          simpa [gHi, intervalIntegral.integral_const, smul_eq_mul] using h1
        have htent_ge : 2 * π - L - 2 * δ ≤
            ∫ x in (0 : ℝ)..(2 * π), realTent (L + δ) (2 * π - δ) δ x := by
          have hsplit1 : ∫ x in (0 : ℝ)..(2 * π), realTent (L + δ) (2 * π - δ) δ x =
              (∫ x in (0 : ℝ)..(L + δ), realTent (L + δ) (2 * π - δ) δ x) +
                (∫ x in (L + δ)..(2 * π), realTent (L + δ) (2 * π - δ) δ x) :=
            (intervalIntegral.integral_add_adjacent_intervals
              ((continuous_realTent _ _ _).intervalIntegrable _ _)
              ((continuous_realTent _ _ _).intervalIntegrable _ _)).symm
          have hsplit2 : ∫ x in (L + δ)..(2 * π), realTent (L + δ) (2 * π - δ) δ x =
              (∫ x in (L + δ)..(2 * π - δ), realTent (L + δ) (2 * π - δ) δ x) +
                (∫ x in (2 * π - δ)..(2 * π), realTent (L + δ) (2 * π - δ) δ x) :=
            (intervalIntegral.integral_add_adjacent_intervals
              ((continuous_realTent _ _ _).intervalIntegrable _ _)
              ((continuous_realTent _ _ _).intervalIntegrable _ _)).symm
          have hI1 : 0 ≤ ∫ x in (0 : ℝ)..(L + δ), realTent (L + δ) (2 * π - δ) δ x :=
            intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ realTent_nonneg _ _ _ x
          have hI3 : 0 ≤ ∫ x in (2 * π - δ)..(2 * π), realTent (L + δ) (2 * π - δ) δ x :=
            intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ realTent_nonneg _ _ _ x
          have hI2 : ∫ x in (L + δ)..(2 * π - δ), realTent (L + δ) (2 * π - δ) δ x =
              2 * π - L - 2 * δ := by
            have heq : Set.EqOn (realTent (L + δ) (2 * π - δ) δ) (fun _ ↦ (1 : ℝ))
                (Set.uIcc (L + δ) (2 * π - δ)) := by
              intro x hx
              rw [Set.uIcc_of_le (by linarith)] at hx
              exact realTent_eq_one_of_mem_Icc hδ_pos hx
            rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
              mul_one]
            ring
          linarith
        linarith
      calc (2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), gHi x
        _ ≤ (2 * π)⁻¹ * (L + 2 * δ) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr two_pi_pos.le)
        _ = L / (2 * π) + 2 * δ / (2 * π) := by ring
    have hη : 0 < ε - 2 * δ / (2 * π) := sub_pos.mpr hδ_eps
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hφ_ud fLo) (ε - 2 * δ / (2 * π)) hη
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hφ_ud fHi) (ε - 2 * δ / (2 * π)) hη
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have h1 := hN₁ N (le_of_max_le_left hN)
    have h2 := hN₂ N (le_of_max_le_right hN)
    rw [Real.dist_eq, abs_lt] at h1 h2
    have havg_lo : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, fLo (φ k) ≤
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          (Set.Ico 0 L).indicator (fun _ ↦ (1 : ℝ))
            (AddCircle.equivIco (2 * π) 0 (φ k) : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hLo_le (φ k))
        (inv_nonneg.mpr (Nat.cast_nonneg N))
    have havg_hi :
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          (Set.Ico 0 L).indicator (fun _ ↦ (1 : ℝ))
            (AddCircle.equivIco (2 * π) 0 (φ k) : ℝ) ≤
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, fHi (φ k) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hHi_ge (φ k))
        (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · -- Converse: arc-frequency convergence implies continuous-test convergence.
    intro harc f
    rw [Metric.tendsto_atTop]
    intro ε hε
    let g : ℝ → ℝ := fun x ↦ f (x : AddCircle (2 * π))
    have hg_cont : Continuous g := f.continuous.comp (AddCircle.continuous_mk' (2 * π))
    have hg_uc : UniformContinuousOn g (Set.Icc 0 (2 * π)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hg_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc (ε / 4) (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * π / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (M : ℝ) := (div_pos two_pi_pos hδ_pos).trans hM
      exact_mod_cast this
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let hstep : ℝ := 2 * π / (M : ℝ)
    have hhstep_pos : 0 < hstep := div_pos two_pi_pos hM_real
    have hhstep_lt : hstep < δ := by
      rw [div_lt_iff₀ hM_real]
      have := (div_lt_iff₀ hδ_pos).mp hM
      linarith
    let pt : ℕ → ℝ := fun j ↦ (j : ℝ) * hstep
    have hpt_le : ∀ j ≤ M, pt j ≤ 2 * π := by
      intro j hj
      have hj' : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
      calc (j : ℝ) * (2 * π / (M : ℝ)) ≤ (M : ℝ) * (2 * π / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hj' hhstep_pos.le
        _ = 2 * π := mul_div_cancel₀ _ hM_real.ne'
    have hpt_nonneg : ∀ j : ℕ, 0 ≤ pt j :=
      fun j ↦ mul_nonneg (Nat.cast_nonneg j) hhstep_pos.le
    have hpt_M : pt M = 2 * π := mul_div_cancel₀ _ hM_real.ne'
    let stepFun : AddCircle (2 * π) → ℝ := fun t ↦
      ∑ j ∈ Finset.range M,
        g (pt j) * (Set.Ico (pt j) (pt (j + 1))).indicator (fun _ ↦ (1 : ℝ))
          (AddCircle.equivIco (2 * π) 0 t : ℝ)
    have hstep_approx : ∀ t : AddCircle (2 * π), |f t - stepFun t| ≤ ε / 4 := by
      intro t
      set x : ℝ := (AddCircle.equivIco (2 * π) 0 t : ℝ)
      have hx : x ∈ Set.Ico 0 (2 * π) := by
        simpa [zero_add] using (AddCircle.equivIco (2 * π) 0 t).2
      have ht : t = (x : AddCircle (2 * π)) := (AddCircle.coe_equivIco).symm
      let j₀ : ℕ := Nat.floor (x / hstep)
      have hj₀_lt : j₀ < M := by
        have hdiv_lt : x / hstep < (M : ℝ) := by
          rw [div_lt_iff₀ hhstep_pos]
          have : (M : ℝ) * hstep = 2 * π := mul_div_cancel₀ _ hM_real.ne'
          linarith [hx.2]
        exact (Nat.floor_lt (div_nonneg hx.1 hhstep_pos.le)).mpr hdiv_lt
      have hx_in : x ∈ Set.Ico (pt j₀) (pt (j₀ + 1)) := by
        constructor
        · have := Nat.floor_le (div_nonneg hx.1 hhstep_pos.le)
          exact (le_div_iff₀ hhstep_pos).mp this
        · have := Nat.lt_floor_add_one (x / hstep)
          have h1 := (div_lt_iff₀ hhstep_pos).mp this
          simpa [pt, Nat.cast_add, Nat.cast_one] using h1
      have hstep_val : stepFun t = g (pt j₀) := by
        dsimp [stepFun]
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem hx_in, mul_one]
        · intro j _ hjne
          have hnot : x ∉ Set.Ico (pt j) (pt (j + 1)) := by
            intro hmem
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · have : ((j + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hlt
              have : pt (j + 1) ≤ pt j₀ := mul_le_mul_of_nonneg_right this hhstep_pos.le
              linarith [hmem.2, hx_in.1]
            · have : ((j₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
              have : pt (j₀ + 1) ≤ pt j := mul_le_mul_of_nonneg_right this hhstep_pos.le
              linarith [hmem.1, hx_in.2]
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hj₀_lt)).elim
      rw [hstep_val, ht]
      change |g x - g (pt j₀)| ≤ ε / 4
      have hdist : dist x (pt j₀) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_in.1)]
        have : pt (j₀ + 1) - pt j₀ = hstep := by
          simp only [pt, Nat.cast_add, Nat.cast_one]; ring
        linarith [hx_in.2]
      exact (Real.dist_eq (g x) (g (pt j₀)) ▸
        hδ x ⟨hx.1, hx.2.le⟩ (pt j₀) ⟨hpt_nonneg j₀, hpt_le j₀ hj₀_lt.le⟩ hdist).le
    have hstep_int : ∫ t, stepFun t ∂AddCircle.haarAddCircle =
        ∑ j ∈ Finset.range M, g (pt j) * ((pt (j + 1) - pt j) / (2 * π)) := by
      have hint_j : ∀ j ∈ Finset.range M,
          Integrable (fun t : AddCircle (2 * π) ↦
            g (pt j) * (Set.Ico (pt j) (pt (j + 1))).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 t : ℝ)) AddCircle.haarAddCircle := by
        intro j _
        have hmeas : Measurable (fun t : AddCircle (2 * π) ↦
            (Set.Ico (pt j) (pt (j + 1))).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 t : ℝ)) :=
          (measurable_const.indicator measurableSet_Ico).comp
            (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * π) 0).measurable)
        refine Integrable.const_mul ?_ _
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs]
        by_cases h : (AddCircle.equivIco (2 * π) 0 t : ℝ) ∈ Set.Ico (pt j) (pt (j + 1))
        · simp [h]
        · simp [h]
      dsimp [stepFun]
      rw [integral_finsetSum _ hint_j]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hmeas_equiv : Measurable (fun t : AddCircle (2 * π) ↦
          (AddCircle.equivIco (2 * π) 0 t : ℝ)) :=
        measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * π) 0).measurable
      have hmap_vol := AddCircle.map_coe_equivIco_volume (T := 2 * π) 0
      rw [AddCircle.integral_haarAddCircle, smul_eq_mul]
      have hch : ∫ t : AddCircle (2 * π),
          (Set.Ico (pt j) (pt (j + 1))).indicator (fun _ ↦ (1 : ℝ))
            (AddCircle.equivIco (2 * π) 0 t : ℝ) =
          ∫ x : ℝ, (Set.Ico (pt j) (pt (j + 1))).indicator (fun _ ↦ (1 : ℝ)) x
            ∂((volume : Measure (AddCircle (2 * π))).map
              (fun t ↦ (AddCircle.equivIco (2 * π) 0 t : ℝ))) := by
        symm
        exact integral_map hmeas_equiv.aemeasurable
          (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
      rw [hch, hmap_vol, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
        Measure.real_def, Measure.restrict_apply measurableSet_Ico]
      have hj_le : j + 1 ≤ M := Finset.mem_range.mp hj
      have hsub : Set.Ico (pt j) (pt (j + 1)) ∩ Set.Ico 0 (0 + 2 * π) =
          Set.Ico (pt j) (pt (j + 1)) := by
        rw [zero_add, Set.inter_eq_left]
        exact Set.Ico_subset_Ico (hpt_nonneg j) (hpt_le (j + 1) hj_le)
      rw [hsub, Real.volume_Ico, ENNReal.toReal_ofReal (by
        simp only [pt, Nat.cast_add, Nat.cast_one]; linarith)]
      ring
    have hstep_tendsto :
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k)) atTop
          (𝓝 (∫ t, stepFun t ∂AddCircle.haarAddCircle)) := by
      have hrewrite : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k)) =
          fun N : ℕ ↦ ∑ j ∈ Finset.range M,
            g (pt j) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
              (Set.Ico (pt j) (pt (j + 1))).indicator (fun _ ↦ (1 : ℝ))
                (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ)) := by
        funext N
        dsimp [stepFun]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
      rw [hrewrite, hstep_int]
      refine tendsto_finsetSum (Finset.range M) fun j hj ↦ ?_
      have hj_le : j + 1 ≤ M := Finset.mem_range.mp hj
      have hpt_mono : pt j ≤ pt (j + 1) := by
        simp only [pt, Nat.cast_add, Nat.cast_one]; linarith
      exact (harc (pt j) (pt (j + 1)) (hpt_nonneg j) hpt_mono (hpt_le (j + 1) hj_le)).const_mul _
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep_tendsto (ε / 4) (by linarith)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN0 : N₀ ≤ N := le_of_max_le_left hN
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h1 : |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k) -
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k)| ≤ ε / 4 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, (f (θ k) - stepFun (θ k))|
        _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |f (θ k) - stepFun (θ k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, (ε / 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hstep_approx (θ k))
            (inv_nonneg.mpr hN_pos.le)
        _ = ε / 4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
    have h2 : |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k) -
        ∫ t, stepFun t ∂AddCircle.haarAddCircle| < ε / 4 := by
      simpa [Real.dist_eq] using hN₀ N hN0
    have h3 :
        |∫ t, f t ∂AddCircle.haarAddCircle - ∫ t, stepFun t ∂AddCircle.haarAddCircle| ≤
          ε / 4 := by
      have hf_int : Integrable (f : AddCircle (2 * π) → ℝ) AddCircle.haarAddCircle :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hs_int : Integrable stepFun AddCircle.haarAddCircle := by
        refine integrable_finsetSum (Finset.range M) fun j _ ↦ ?_
        have hmeas : Measurable (fun t : AddCircle (2 * π) ↦
            (Set.Ico (pt j) (pt (j + 1))).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 t : ℝ)) :=
          (measurable_const.indicator measurableSet_Ico).comp
            (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * π) 0).measurable)
        refine Integrable.const_mul ?_ _
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs]
        by_cases h : (AddCircle.equivIco (2 * π) 0 t : ℝ) ∈ Set.Ico (pt j) (pt (j + 1))
        · simp [h]
        · simp [h]
      rw [← integral_sub hf_int hs_int]
      calc |∫ t, (f t - stepFun t) ∂AddCircle.haarAddCircle|
        _ ≤ ∫ t, |f t - stepFun t| ∂AddCircle.haarAddCircle :=
          abs_integral_le_integral_abs
        _ ≤ ∫ _t, (ε / 4) ∂AddCircle.haarAddCircle :=
          integral_mono (hf_int.sub hs_int).abs (integrable_const _) hstep_approx
        _ = ε / 4 := by simp [measureReal_def]
    rw [Real.dist_eq]
    have htri : |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k) -
        ∫ t, f t ∂AddCircle.haarAddCircle| ≤
        |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k) -
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k)| +
        |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k) -
          ∫ t, stepFun t ∂AddCircle.haarAddCircle| +
        |∫ t, f t ∂AddCircle.haarAddCircle - ∫ t, stepFun t ∂AddCircle.haarAddCircle| := by
      have hdecomp : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k) -
            ∫ t, f t ∂AddCircle.haarAddCircle =
          ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (θ k) -
            (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k)) +
          ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, stepFun (θ k) -
            ∫ t, stepFun t ∂AddCircle.haarAddCircle) -
          (∫ t, f t ∂AddCircle.haarAddCircle -
            ∫ t, stepFun t ∂AddCircle.haarAddCircle) := by ring
      rw [hdecomp]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith

/-- Closed-interval arc-frequency characterization of `IsUniformlyDistribOnCircle`: for every
`0 ≤ a ≤ b ≤ 2π`, the asymptotic proportion of terms in `[a, b]` equals `(b - a) / (2 * π)`. -/
theorem isUniformlyDistribOnCircle_iff_Icc (θ : ℕ → AddCircle (2 * π)) :
    IsUniformlyDistribOnCircle θ ↔
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * π →
        Tendsto
          (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ))
          atTop (𝓝 ((b - a) / (2 * π))) := by
  rw [isUniformlyDistribOnCircle_iff_Ico]
  constructor
  · intro hIco a b ha hab hb
    have hpt_zero : Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ({b} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
            (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ))
        atTop (𝓝 0) := by
      by_cases hb2 : b = 2 * π
      · subst hb2
        have hzero : ∀ k : ℕ,
            ({2 * π} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) = 0 := fun k ↦ by
          have hmem : (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) < 2 * π := by
            simpa [zero_add] using (AddCircle.equivIco (2 * π) 0 (θ k)).2.2
          exact Set.indicator_of_notMem (by simp [hmem.ne]) _
        simp_rw [hzero, Finset.sum_const_zero, mul_zero]
        exact tendsto_const_nhds
      · have hb_lt : b < 2 * π := lt_of_le_of_ne hb hb2
        rw [Metric.tendsto_atTop]
        intro ε hε
        let δ : ℝ := min (2 * π - b) (ε * π)
        have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hb_lt) (by positivity)
        have hbδ_le : b + δ ≤ 2 * π := by
          have : δ ≤ 2 * π - b := min_le_left _ _
          linarith
        have hlim := hIco b (b + δ) (ha.trans hab) (by linarith) hbδ_le
        have hδ_div : (b + δ - b) / (2 * π) ≤ ε / 2 := by
          have hle : δ ≤ ε * π := min_le_right _ _
          rw [add_sub_cancel_left, div_le_iff₀ two_pi_pos]
          linarith
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by linarith)
        refine ⟨N₀, fun N hN ↦ ?_⟩
        have hle_ind : ∀ k : ℕ,
            ({b} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
                (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) ≤
              (Set.Ico b (b + δ)).indicator (fun _ ↦ (1 : ℝ))
                (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) := fun k ↦ by
          by_cases h : (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) = b
          · simp [h, hδ_pos]
          · rw [Set.indicator_of_notMem (by simpa using h)]
            exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one
        have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ({b} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
            (Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
        have hbound : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ({b} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
              (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) ≤
            (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
              (Set.Ico b (b + δ)).indicator (fun _ ↦ (1 : ℝ))
                (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hle_ind k)
            (inv_nonneg.mpr (Nat.cast_nonneg N))
        have hN' := hN₀ N hN
        rw [Real.dist_eq, abs_lt] at hN'
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
        linarith
    have hadd := (hIco a b ha hab hb).add hpt_zero
    rw [add_zero] at hadd
    refine hadd.congr fun N ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set x : ℝ := (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ)
    by_cases h1 : x ∈ Set.Ico a b
    · have h2 : x ∉ ({b} : Set ℝ) := fun hm ↦ h1.2.ne (Set.mem_singleton_iff.mp hm)
      have h3 : x ∈ Set.Icc a b := ⟨h1.1, h1.2.le⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3, add_zero]
    · by_cases h2 : x ∈ ({b} : Set ℝ)
      · have hxb : x = b := Set.mem_singleton_iff.mp h2
        have h3 : x ∈ Set.Icc a b := ⟨hxb ▸ hab, hxb.le⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3, zero_add]
      · have h3 : x ∉ Set.Icc a b := fun hm ↦
          h1 ⟨hm.1, lt_of_le_of_ne hm.2 (fun heq ↦ h2 (Set.mem_singleton_iff.mpr heq))⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          add_zero]
  · intro hIcc a b ha hab hb
    have hpt_zero : Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ({b} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
            (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ))
        atTop (𝓝 0) := by
      have h := hIcc b b (ha.trans hab) le_rfl hb
      simpa [Set.Icc_self, sub_self, zero_div] using h
    have hsub := (hIcc a b ha hab hb).sub hpt_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set x : ℝ := (AddCircle.equivIco (2 * π) 0 (θ k) : ℝ)
    by_cases h1 : x ∈ Set.Ico a b
    · have h2 : x ∉ ({b} : Set ℝ) := fun hm ↦ h1.2.ne (Set.mem_singleton_iff.mp hm)
      have h3 : x ∈ Set.Icc a b := ⟨h1.1, h1.2.le⟩
      rw [Set.indicator_of_mem h3, Set.indicator_of_notMem h2, Set.indicator_of_mem h1, sub_zero]
    · by_cases h2 : x ∈ ({b} : Set ℝ)
      · have hxb : x = b := Set.mem_singleton_iff.mp h2
        have h3 : x ∈ Set.Icc a b := ⟨hxb ▸ hab, hxb.le⟩
        rw [Set.indicator_of_mem h3, Set.indicator_of_mem h2, Set.indicator_of_notMem h1, sub_self]
      · have h3 : x ∉ Set.Icc a b := fun hm ↦
          h1 ⟨hm.1, lt_of_le_of_ne hm.2 (fun heq ↦ h2 (Set.mem_singleton_iff.mpr heq))⟩
        rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h2, Set.indicator_of_notMem h1,
          sub_zero]

/-! ### Cubic-block equidistant angle sequence -/

/-- Starting index `cubicBlockOffset m = ∑ j ∈ Finset.range m, (j + 3) ^ 3` of block `m`
(0-indexed, so block `m` has length `(m + 3) ^ 3 ≥ 27`, ensuring that every consecutive angle step
satisfies `2 * Δ ≤ 4 * π / 27 < π / 2` and hence `Real.cos (2 * Δ) > 0`). -/
def cubicBlockOffset (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (j + 3) ^ 3

/-- Definitional unfolding of `cubicBlockOffset`. -/
theorem cubicBlockOffset_def (m : ℕ) :
    cubicBlockOffset m = ∑ j ∈ Finset.range m, (j + 3) ^ 3 := by
  rw [cubicBlockOffset]

@[simp, grind =]
theorem cubicBlockOffset_zero : cubicBlockOffset 0 = 0 := by
  simp [cubicBlockOffset]

@[simp, grind =]
theorem cubicBlockOffset_succ (m : ℕ) :
    cubicBlockOffset (m + 1) = cubicBlockOffset m + (m + 3) ^ 3 := by
  simp [cubicBlockOffset, Finset.sum_range_succ]

theorem cubicBlockOffset_strictMono : StrictMono cubicBlockOffset :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [cubicBlockOffset_succ]
    exact Nat.lt_add_of_pos_right (pow_pos (by omega : 0 < m + 3) 3)

theorem le_cubicBlockOffset (m : ℕ) : m ≤ cubicBlockOffset m :=
  cubicBlockOffset_strictMono.id_le m

/-- Closed-form identity `4 * cubicBlockOffset m + 36 = ((m + 2) * (m + 3)) ^ 2`. -/
theorem four_mul_cubicBlockOffset_add (m : ℕ) :
    4 * cubicBlockOffset m + 36 = ((m + 2) * (m + 3)) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [cubicBlockOffset_succ]
    nlinarith

/-- The 0-indexed block number `m` containing index `n` (so block `m` has size `(m + 3) ^ 3` and
covers `[cubicBlockOffset m, cubicBlockOffset (m + 1))`). -/
noncomputable def cubicBlockIndex (n : ℕ) : ℕ :=
  Nat.find (⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_cubicBlockOffset (n + 1))⟩ :
    ∃ m : ℕ, n < cubicBlockOffset m) - 1

/-- Definitional unfolding of `cubicBlockIndex`. -/
theorem cubicBlockIndex_def (n : ℕ) :
    cubicBlockIndex n =
      Nat.find (⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_cubicBlockOffset (n + 1))⟩ :
        ∃ m : ℕ, n < cubicBlockOffset m) - 1 := by
  rw [cubicBlockIndex]

theorem cubicBlockOffset_le_self (n : ℕ) :
    cubicBlockOffset (cubicBlockIndex n) ≤ n := by
  let h_ex : ∃ m : ℕ, n < cubicBlockOffset m :=
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_cubicBlockOffset (n + 1))⟩
  let m₁ := Nat.find h_ex
  have hm₁_gt : n < cubicBlockOffset m₁ := Nat.find_spec h_ex
  have hm₁_pos : 0 < m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, cubicBlockOffset_zero] at hm₁_gt
    exact Nat.not_lt_zero n hm₁_gt
  have hprev : ¬ n < cubicBlockOffset (m₁ - 1) :=
    Nat.find_min h_ex (Nat.sub_lt hm₁_pos Nat.one_pos)
  exact Nat.le_of_not_lt hprev

theorem lt_cubicBlockOffset_succ (n : ℕ) :
    n < cubicBlockOffset (cubicBlockIndex n + 1) := by
  let h_ex : ∃ m : ℕ, n < cubicBlockOffset m :=
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_cubicBlockOffset (n + 1))⟩
  let m₁ := Nat.find h_ex
  have hm₁_gt : n < cubicBlockOffset m₁ := Nat.find_spec h_ex
  have hm₁_pos : 0 < m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, cubicBlockOffset_zero] at hm₁_gt
    exact Nat.not_lt_zero n hm₁_gt
  change n < cubicBlockOffset (m₁ - 1 + 1)
  rwa [Nat.sub_add_cancel hm₁_pos]

theorem cubicBlockIndex_eq_iff {n m : ℕ} :
    cubicBlockIndex n = m ↔ cubicBlockOffset m ≤ n ∧ n < cubicBlockOffset (m + 1) := by
  constructor
  · rintro rfl
    exact ⟨cubicBlockOffset_le_self n, lt_cubicBlockOffset_succ n⟩
  · rintro ⟨hle, hlt⟩
    rcases lt_trichotomy (cubicBlockIndex n) m with h | h | h
    · have h1 : cubicBlockIndex n + 1 ≤ m := h
      have h2 := cubicBlockOffset_strictMono.monotone h1
      linarith [lt_cubicBlockOffset_succ n]
    · exact h
    · have h1 : m + 1 ≤ cubicBlockIndex n := h
      have h2 := cubicBlockOffset_strictMono.monotone h1
      linarith [cubicBlockOffset_le_self n]

/-- Position of `n` within its cubic block `cubicBlockIndex n`. -/
noncomputable def cubicBlockPos (n : ℕ) : ℕ :=
  n - cubicBlockOffset (cubicBlockIndex n)

/-- Definitional unfolding of `cubicBlockPos`. -/
theorem cubicBlockPos_def (n : ℕ) :
    cubicBlockPos n = n - cubicBlockOffset (cubicBlockIndex n) := by
  rw [cubicBlockPos]

theorem cubicBlockPos_lt (n : ℕ) :
    cubicBlockPos n < (cubicBlockIndex n + 3) ^ 3 := by
  have h1 := cubicBlockOffset_le_self n
  have h2 := lt_cubicBlockOffset_succ n
  rw [cubicBlockOffset_succ] at h2
  rw [cubicBlockPos_def]
  omega

/-- Real representative in `[0, 2 * π)` of the cubic-block angle sequence: for
`n = cubicBlockOffset m + j` with `0 ≤ j < (m + 3) ^ 3`,
`cubicBlockAngleReal n = 2 * π * j / (m + 3) ^ 3`. -/
noncomputable def cubicBlockAngleReal (n : ℕ) : ℝ :=
  2 * π * (cubicBlockPos n : ℝ) / (((cubicBlockIndex n + 3 : ℕ) : ℝ) ^ 3)

/-- Definitional unfolding of `cubicBlockAngleReal`. -/
theorem cubicBlockAngleReal_def (n : ℕ) :
    cubicBlockAngleReal n =
      2 * π * (cubicBlockPos n : ℝ) / (((cubicBlockIndex n + 3 : ℕ) : ℝ) ^ 3) := by
  rw [cubicBlockAngleReal]

/-- The cubic-block angle sequence in `AddCircle (2 * π)`. -/
noncomputable def cubicBlockAngle (n : ℕ) : AddCircle (2 * π) :=
  (cubicBlockAngleReal n : AddCircle (2 * π))

/-- Definitional unfolding of `cubicBlockAngle`. -/
theorem cubicBlockAngle_def (n : ℕ) :
    cubicBlockAngle n = (cubicBlockAngleReal n : AddCircle (2 * π)) := by
  rw [cubicBlockAngle]

theorem cubicBlockAngleReal_mem_Ico (n : ℕ) :
    cubicBlockAngleReal n ∈ Set.Ico 0 (2 * π) := by
  rw [cubicBlockAngleReal_def]
  have hden_pos : (0 : ℝ) < (((cubicBlockIndex n + 3 : ℕ) : ℝ) ^ 3) := by positivity
  have hnum_lt : (cubicBlockPos n : ℝ) < (((cubicBlockIndex n + 3 : ℕ) : ℝ) ^ 3) := by
    exact_mod_cast cubicBlockPos_lt n
  constructor
  · positivity
  · rw [div_lt_iff₀ hden_pos]
    nlinarith [two_pi_pos]

@[simp, grind =]
theorem equivIco_cubicBlockAngle (n : ℕ) :
    (AddCircle.equivIco (2 * π) 0 (cubicBlockAngle n) : ℝ) = cubicBlockAngleReal n := by
  rw [cubicBlockAngle_def]
  exact AddCircle.equivIco_coe_of_mem (by simpa [zero_add] using cubicBlockAngleReal_mem_Ico n)

theorem cubicBlockAngleReal_of_offset_add {m j : ℕ} (hj : j < (m + 3) ^ 3) :
    cubicBlockAngleReal (cubicBlockOffset m + j) =
      2 * π * (j : ℝ) / (((m + 3 : ℕ) : ℝ) ^ 3) := by
  have hidx : cubicBlockIndex (cubicBlockOffset m + j) = m := by
    rw [cubicBlockIndex_eq_iff, cubicBlockOffset_succ]
    omega
  have hpos : cubicBlockPos (cubicBlockOffset m + j) = j := by
    rw [cubicBlockPos_def, hidx, Nat.add_sub_cancel_left]
  rw [cubicBlockAngleReal_def, hidx, hpos]

/-! ### Equidistribution of `cubicBlockAngle` -/

/-- Exact discrepancy bound for an equidistant grid of size `M ≥ 1` on `[0, 2 * π)`: the number
of grid points `2 * π * j / M` (`0 ≤ j < M`) in `[a, b)` differs from `M * (b - a) / (2 * π)`
by at most `2`. -/
private lemma abs_equidistant_count_sub_le (M : ℕ) (hM : 0 < M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * π) :
    |(∑ j ∈ Finset.range M,
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (2 * π * (j : ℝ) / (M : ℝ))) -
        (M : ℝ) * ((b - a) / (2 * π))| ≤ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let α : ℝ := (M : ℝ) * a / (2 * π)
  let β : ℝ := (M : ℝ) * b / (2 * π)
  have hα_nn : 0 ≤ α := by positivity
  have hαβ : α ≤ β := by
    dsimp [α, β]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hM_pos.le) two_pi_pos.le
  have hβ_le : β ≤ (M : ℝ) := by
    dsimp [β]
    rw [div_le_iff₀ two_pi_pos]
    nlinarith [two_pi_pos]
  let lo : ℕ := Nat.ceil α
  let hi : ℕ := Nat.ceil β
  have hlo_le_hi : lo ≤ hi := Nat.ceil_mono hαβ
  have hhi_le_M : hi ≤ M := Nat.ceil_le.mpr hβ_le
  have hsum_eq :
      ∑ j ∈ Finset.range M,
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (2 * π * (j : ℝ) / (M : ℝ)) =
      ((hi - lo : ℕ) : ℝ) := by
    have hmem_iff : ∀ j ∈ Finset.range M,
        (2 * π * (j : ℝ) / (M : ℝ) ∈ Set.Ico a b) ↔ j ∈ Finset.Ico lo hi := by
      intro j _
      simp only [Set.mem_Ico, Finset.mem_Ico, lo, hi, Nat.ceil_le, Nat.lt_ceil]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · dsimp [α]; rw [div_le_iff₀ two_pi_pos]
          have := (le_div_iff₀ hM_pos).mp h1; linarith
        · dsimp [β]; rw [lt_div_iff₀ two_pi_pos]
          have := (div_lt_iff₀ hM_pos).mp h2; linarith
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hM_pos]
          have := (div_le_iff₀ two_pi_pos).mp h1; linarith
        · rw [div_lt_iff₀ hM_pos]
          have := (lt_div_iff₀ two_pi_pos).mp h2; linarith
    have hfilter :
        ∑ j ∈ Finset.range M,
          (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (2 * π * (j : ℝ) / (M : ℝ)) =
        (((Finset.range M).filter (fun j ↦ j ∈ Finset.Ico lo hi)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases h : j ∈ Finset.Ico lo hi
      · simp [h, (hmem_iff j hj).mpr h]
      · simp [h, mt (hmem_iff j hj).mp h]
    rw [hfilter]
    have hsub : (Finset.range M).filter (fun j ↦ j ∈ Finset.Ico lo hi) = Finset.Ico lo hi := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_iff_right_iff_imp]
      intro hj
      exact lt_of_lt_of_le hj.2 hhi_le_M
    rw [hsub, Nat.card_Ico]
  rw [hsum_eq]
  have hcast : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le_hi
  rw [hcast]
  have hdiff : (M : ℝ) * ((b - a) / (2 * π)) = β - α := by dsimp [α, β]; ring
  rw [hdiff]
  have hlo1 : α ≤ (lo : ℝ) := Nat.le_ceil α
  have hlo2 : (lo : ℝ) < α + 1 := Nat.ceil_lt_add_one hα_nn
  have hhi1 : β ≤ (hi : ℝ) := Nat.le_ceil β
  have hhi2 : (hi : ℝ) < β + 1 := Nat.ceil_lt_add_one (hα_nn.trans hαβ)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Equidistribution of the cubic-block angle sequence**: `cubicBlockAngle` is uniformly
distributed on `AddCircle (2 * π)`. -/
theorem isUniformlyDistribOnCircle_cubicBlockAngle :
    IsUniformlyDistribOnCircle cubicBlockAngle := by
  rw [isUniformlyDistribOnCircle_iff_Ico]
  intro a b ha hab hb
  let ind : ℕ → ℝ := fun k ↦
    (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (cubicBlockAngleReal k)
  have hind_eq : ∀ k : ℕ,
      (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))
        (AddCircle.equivIco (2 * π) 0 (cubicBlockAngle k) : ℝ) = ind k := fun k ↦ by
    simp only [ind, equivIco_cubicBlockAngle]
  simp_rw [hind_eq]
  let c : ℝ := (b - a) / (2 * π)
  have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr hab) two_pi_pos.le
  have hc_le : c ≤ 1 := by
    dsimp [c]; rw [div_le_one two_pi_pos]; linarith
  have hblock_err : ∀ m : ℕ,
      |∑ k ∈ Finset.range (cubicBlockOffset m), ind k - (cubicBlockOffset m : ℝ) * c| ≤
        2 * (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑ k ∈ Finset.range (cubicBlockOffset (m + 1)), ind k =
          (∑ k ∈ Finset.range (cubicBlockOffset m), ind k) +
            ∑ j ∈ Finset.range ((m + 3) ^ 3), ind (cubicBlockOffset m + j) := by
        rw [cubicBlockOffset_succ, Finset.sum_range_add]
      have hblk : ∑ j ∈ Finset.range ((m + 3) ^ 3), ind (cubicBlockOffset m + j) =
          ∑ j ∈ Finset.range ((m + 3) ^ 3),
            (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))
              (2 * π * (j : ℝ) / (((m + 3) ^ 3 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < (m + 3) ^ 3 := Finset.mem_range.mp hj
        simp only [ind, cubicBlockAngleReal_of_offset_add hj', Nat.cast_pow]
      have herr := abs_equidistant_count_sub_le ((m + 3) ^ 3) (pow_pos (by omega : 0 < m + 3) 3)
        ha hab hb
      rw [hsplit, hblk]
      have hcast : (cubicBlockOffset (m + 1) : ℝ) * c =
          (cubicBlockOffset m : ℝ) * c + (((m + 3) ^ 3 : ℕ) : ℝ) * c := by
        rw [cubicBlockOffset_succ, Nat.cast_add]; ring
      rw [hcast]
      have hdecomp :
          (∑ k ∈ Finset.range (cubicBlockOffset m), ind k +
              ∑ j ∈ Finset.range ((m + 3) ^ 3),
                (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))
                  (2 * π * (j : ℝ) / (((m + 3) ^ 3 : ℕ) : ℝ))) -
            ((cubicBlockOffset m : ℝ) * c + (((m + 3) ^ 3 : ℕ) : ℝ) * c) =
          (∑ k ∈ Finset.range (cubicBlockOffset m), ind k - (cubicBlockOffset m : ℝ) * c) +
          (∑ j ∈ Finset.range ((m + 3) ^ 3),
              (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))
                (2 * π * (j : ℝ) / (((m + 3) ^ 3 : ℕ) : ℝ)) -
            (((m + 3) ^ 3 : ℕ) : ℝ) * c) := by ring
      rw [hdecomp]
      calc |(_ + _)| ≤
            |∑ k ∈ Finset.range (cubicBlockOffset m), ind k - (cubicBlockOffset m : ℝ) * c| +
            |∑ j ∈ Finset.range ((m + 3) ^ 3),
              (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))
                (2 * π * (j : ℝ) / (((m + 3) ^ 3 : ℕ) : ℝ)) -
              (((m + 3) ^ 3 : ℕ) : ℝ) * c| := abs_add_le _ _
        _ ≤ 2 * (m : ℝ) + 2 := add_le_add ih herr
        _ = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ind k - c| ≤
        (2 * (cubicBlockIndex N : ℝ) +
          (((cubicBlockIndex N + 3 : ℕ) : ℝ) ^ 3)) / (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let m : ℕ := cubicBlockIndex N
    have hle : cubicBlockOffset m ≤ N := cubicBlockOffset_le_self N
    have hrem_lt : N - cubicBlockOffset m < (m + 3) ^ 3 := cubicBlockPos_lt N
    have hsplit : ∑ k ∈ Finset.range N, ind k =
        (∑ k ∈ Finset.range (cubicBlockOffset m), ind k) +
          ∑ j ∈ Finset.range (N - cubicBlockOffset m), ind (cubicBlockOffset m + j) := by
      have hEq : cubicBlockOffset m + (N - cubicBlockOffset m) = N := Nat.add_sub_of_le hle
      nth_rw 1 [← hEq]
      rw [Finset.sum_range_add]
    have hrem_nn :
        0 ≤ ∑ j ∈ Finset.range (N - cubicBlockOffset m), ind (cubicBlockOffset m + j) :=
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    have hrem_le : ∑ j ∈ Finset.range (N - cubicBlockOffset m), ind (cubicBlockOffset m + j) ≤
        ((N - cubicBlockOffset m : ℕ) : ℝ) := by
      calc ∑ j ∈ Finset.range (N - cubicBlockOffset m), ind (cubicBlockOffset m + j)
        _ ≤ ∑ _j ∈ Finset.range (N - cubicBlockOffset m), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            by_cases h : cubicBlockAngleReal (cubicBlockOffset m + j) ∈ Set.Ico a b
            · simp [ind, h]
            · simp [ind, h]
        _ = ((N - cubicBlockOffset m : ℕ) : ℝ) := by simp
    have hrem_err :
        |∑ j ∈ Finset.range (N - cubicBlockOffset m), ind (cubicBlockOffset m + j) -
          ((N - cubicBlockOffset m : ℕ) : ℝ) * c| ≤ (((m + 3 : ℕ) : ℝ) ^ 3) := by
      have hcast_lt : ((N - cubicBlockOffset m : ℕ) : ℝ) ≤ (((m + 3 : ℕ) : ℝ) ^ 3) := by
        exact_mod_cast hrem_lt.le
      have hprod_le :
          ((N - cubicBlockOffset m : ℕ) : ℝ) * c ≤ ((N - cubicBlockOffset m : ℕ) : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hc_le
      have hprod_nn : 0 ≤ ((N - cubicBlockOffset m : ℕ) : ℝ) * c :=
        mul_nonneg (Nat.cast_nonneg _) hc_nn
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have htotal : |∑ k ∈ Finset.range N, ind k - (N : ℝ) * c| ≤
        2 * (m : ℝ) + (((m + 3 : ℕ) : ℝ) ^ 3) := by
      have hN_cast :
          (N : ℝ) = (cubicBlockOffset m : ℝ) + ((N - cubicBlockOffset m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hle).symm
      rw [hsplit, hN_cast]
      have hdecomp :
          (∑ k ∈ Finset.range (cubicBlockOffset m), ind k +
              ∑ j ∈ Finset.range (N - cubicBlockOffset m), ind (cubicBlockOffset m + j)) -
            ((cubicBlockOffset m : ℝ) + ((N - cubicBlockOffset m : ℕ) : ℝ)) * c =
          (∑ k ∈ Finset.range (cubicBlockOffset m), ind k - (cubicBlockOffset m : ℝ) * c) +
          (∑ j ∈ Finset.range (N - cubicBlockOffset m), ind (cubicBlockOffset m + j) -
            ((N - cubicBlockOffset m : ℕ) : ℝ) * c) := by ring
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add (hblock_err m) hrem_err)
    have hfactor : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ind k - c =
        (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ind k - (N : ℝ) * c) := by
      field_simp [hN_pos.ne']
    rw [hfactor, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right htotal hN_pos.le
  have hidx_top : Tendsto cubicBlockIndex atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨cubicBlockOffset M, fun N hN ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 : cubicBlockIndex N + 1 ≤ M := hlt
    have h2 : cubicBlockOffset (cubicBlockIndex N + 1) ≤ cubicBlockOffset M :=
      cubicBlockOffset_strictMono.monotone h1
    linarith [lt_cubicBlockOffset_succ N]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (128 / ε)
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hidx_top (max M₀ 3)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  let m : ℕ := cubicBlockIndex N
  have hm_ge3 : 3 ≤ m := (le_max_right M₀ 3).trans (hN₀ N hN0)
  have hm_geM : M₀ ≤ m := (le_max_left M₀ 3).trans (hN₀ N hN0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
  have h4N : ((m : ℝ) ^ 4) / 4 ≤ (N : ℝ) := by
    have h4off := four_mul_cubicBlockOffset_add m
    have h4off_r : (4 : ℝ) * (cubicBlockOffset m : ℝ) + 36 =
        (((m : ℝ) + 2) * ((m : ℝ) + 3)) ^ 2 := by
      exact_mod_cast h4off
    have hoff_le : (cubicBlockOffset m : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast cubicBlockOffset_le_self N
    nlinarith [sq_nonneg ((m : ℝ) ^ 2)]
  have hnum_le : 2 * (m : ℝ) + (((m + 3 : ℕ) : ℝ) ^ 3) ≤ 32 * (m : ℝ) ^ 3 := by
    have hcast : (((m + 3 : ℕ) : ℝ) ^ 3) = ((m : ℝ) + 3) ^ 3 := by push_cast; rfl
    rw [hcast]
    nlinarith [sq_nonneg ((m : ℝ) - 3)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hdiv_le : (2 * (m : ℝ) + (((m + 3 : ℕ) : ℝ) ^ 3)) / (N : ℝ) ≤ 128 / (m : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hm_pos]
    calc (2 * (m : ℝ) + (((m + 3 : ℕ) : ℝ) ^ 3)) * (m : ℝ)
      _ ≤ (32 * (m : ℝ) ^ 3) * (m : ℝ) := mul_le_mul_of_nonneg_right hnum_le hm_pos.le
      _ = 128 * (((m : ℝ) ^ 4) / 4) := by ring
      _ ≤ 128 * (N : ℝ) := mul_le_mul_of_nonneg_left h4N (by norm_num)
  have h128_lt : 128 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : 128 / ε < (M₀ : ℝ) := hM₀
    have h2 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_geM
    have h3 : 128 / ε < (m : ℝ) := h1.trans_le h2
    linarith [(div_lt_iff₀ hε).mp h3]
  rw [Real.dist_eq]
  exact ((hbound N hN1).trans hdiv_le).trans_lt h128_lt

/-- Nontrivial positive witness for `IsUniformlyDistribOnCircle`: `cubicBlockAngle` is uniformly
distributed on `AddCircle (2 * π)`. -/
theorem exists_nontrivial_isUniformlyDistribOnCircle :
    ∃ θ : ℕ → AddCircle (2 * π), IsUniformlyDistribOnCircle θ :=
  ⟨cubicBlockAngle, isUniformlyDistribOnCircle_cubicBlockAngle⟩

/-- Nontrivial negative witness for `IsUniformlyDistribOnCircle`: the constant sequence `0` is not
uniformly distributed on `AddCircle (2 * π)`. -/
theorem exists_nontrivial_not_isUniformlyDistribOnCircle :
    ∃ θ : ℕ → AddCircle (2 * π), ¬ IsUniformlyDistribOnCircle θ := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [isUniformlyDistribOnCircle_iff_Ico]
  intro h
  have ht := h π (2 * π) pi_pos.le (by linarith [pi_pos]) le_rfl
  have hzero :
      (Set.Ico π (2 * π)).indicator (fun _ ↦ (1 : ℝ))
        (AddCircle.equivIco (2 * π) 0 (0 : AddCircle (2 * π)) : ℝ) = 0 := by
    have h0 : (AddCircle.equivIco (2 * π) 0 (0 : AddCircle (2 * π)) : ℝ) = 0 := by
      simpa using AddCircle.equivIco_coe_of_mem (p := 2 * π) (a := 0) (y := 0)
        ⟨le_rfl, by linarith [two_pi_pos]⟩
    rw [h0]
    have hnot : (0 : ℝ) ∉ Set.Ico π (2 * π) := fun hm ↦ not_le_of_gt pi_pos hm.1
    exact Set.indicator_of_notMem hnot _
  simp only [hzero, Finset.sum_const_zero, mul_zero] at ht
  have heq : (0 : ℝ) = (2 * π - π) / (2 * π) := tendsto_nhds_unique tendsto_const_nhds ht
  have hpos : 0 < (2 * π - π) / (2 * π) := div_pos (by linarith [pi_pos]) two_pi_pos
  linarith

/-! ### Strictly positive infinite cosine product for `cubicBlockAngleReal` -/

/-- Adjacent step bound for `cubicBlockAngleReal`: for every `k : ℕ`, with
`m = cubicBlockIndex k`,
`1 - 8 * π ^ 2 / ((m + 3) ^ 6)` is at most
`Real.cos (2 * (cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k))`. -/
private lemma one_sub_le_cos_two_mul_sub_cubicBlockAngleReal (k : ℕ) :
    1 - 8 * π ^ 2 / (((cubicBlockIndex k + 3 : ℕ) : ℝ) ^ 6) ≤
      Real.cos (2 * (cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k)) := by
  let m : ℕ := cubicBlockIndex k
  let j : ℕ := cubicBlockPos k
  have hk_eq : k = cubicBlockOffset m + j := (Nat.add_sub_of_le (cubicBlockOffset_le_self k)).symm
  have hj_lt : j < (m + 3) ^ 3 := cubicBlockPos_lt k
  have hstep_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) ^ 3 := by positivity
  by_cases hlast : j + 1 < (m + 3) ^ 3
  · have hΔ : cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k =
        2 * π / (((m + 3 : ℕ) : ℝ) ^ 3) := by
      have hk1 : k + 1 = cubicBlockOffset m + (j + 1) := by omega
      rw [hk1, cubicBlockAngleReal_of_offset_add hlast, hk_eq,
        cubicBlockAngleReal_of_offset_add hj_lt]
      push_cast
      ring
    rw [hΔ]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * (2 * π / (((m + 3 : ℕ) : ℝ) ^ 3)))
    refine le_trans ?_ hcos
    have hsimp : (2 * (2 * π / (((m + 3 : ℕ) : ℝ) ^ 3))) ^ 2 / 2 =
        8 * π ^ 2 / (((m + 3 : ℕ) : ℝ) ^ 6) := by ring
    linarith
  · have hj_eq : j + 1 = (m + 3) ^ 3 := by omega
    have hk1 : k + 1 = cubicBlockOffset (m + 1) + 0 := by
      rw [cubicBlockOffset_succ]; omega
    have h0_lt : 0 < (m + 1 + 3) ^ 3 := pow_pos (by omega : 0 < m + 1 + 3) 3
    have hcur : cubicBlockAngleReal k = 2 * π - 2 * π / (((m + 3 : ℕ) : ℝ) ^ 3) := by
      rw [hk_eq, cubicBlockAngleReal_of_offset_add hj_lt]
      have hj_cast : (j : ℝ) = (((m + 3 : ℕ) : ℝ) ^ 3) - 1 := by
        have : (j : ℝ) + 1 = (((m + 3 : ℕ) : ℝ) ^ 3) := by exact_mod_cast hj_eq
        linarith
      rw [hj_cast]
      field_simp [hstep_pos.ne']
    have hnext : cubicBlockAngleReal (k + 1) = 0 := by
      rw [hk1, cubicBlockAngleReal_of_offset_add h0_lt]
      simp
    have hcos_eq :
        Real.cos (2 * (cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k)) =
          Real.cos (2 * (2 * π / (((m + 3 : ℕ) : ℝ) ^ 3))) := by
      rw [hnext, hcur]
      have harg : 2 * (0 - (2 * π - 2 * π / (((m + 3 : ℕ) : ℝ) ^ 3))) =
          2 * (2 * π / (((m + 3 : ℕ) : ℝ) ^ 3)) - ((2 : ℕ) : ℝ) * (2 * π) := by
        push_cast; ring
      rw [harg, Real.cos_sub_nat_mul_two_pi]
    rw [hcos_eq]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * (2 * π / (((m + 3 : ℕ) : ℝ) ^ 3)))
    refine le_trans ?_ hcos
    have hsimp : (2 * (2 * π / (((m + 3 : ℕ) : ℝ) ^ 3))) ^ 2 / 2 =
        8 * π ^ 2 / (((m + 3 : ℕ) : ℝ) ^ 6) := by ring
    linarith

/-- Elementary inequality `Real.exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h3 : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    have := hprod.trans (mul_le_mul_of_nonneg_left h2 h1.le)
    linarith
  have h4 : (1 - x)⁻¹ ≤ Real.exp (2 * x) := (inv_le_iff_one_le_mul₀ h1).mpr h3
  have h5 : (Real.exp (2 * x))⁻¹ ≤ 1 - x := by
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr h1) h4
  simpa [Real.exp_neg, neg_mul] using h5

/-- **Strictly positive cosine product for `cubicBlockAngleReal`**: there exists `c > 0` such that
for every `n : ℕ`, the partial cosine product
`∏ k ∈ Finset.range n, Real.cos (2 * (cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k))`
is at least `c`. -/
theorem exists_pos_forall_le_prod_cos_two_mul_sub_cubicBlockAngle :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ ∏ k ∈ Finset.range n,
        Real.cos (2 * (cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k)) := by
  let δ : ℕ → ℝ := fun k ↦ 8 * π ^ 2 / (((cubicBlockIndex k + 3 : ℕ) : ℝ) ^ 6)
  have hδ_nn : ∀ k, 0 ≤ δ k := fun _ ↦ by positivity
  have hδ_le_half : ∀ k : ℕ, δ k ≤ 1 / 2 := by
    intro k
    have h3_le : (3 : ℝ) ≤ ((cubicBlockIndex k + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ cubicBlockIndex k + 3)
    have hpow : (729 : ℝ) ≤ ((cubicBlockIndex k + 3 : ℕ) : ℝ) ^ 6 := by
      have h6 : (3 : ℝ) ^ 6 ≤ ((cubicBlockIndex k + 3 : ℕ) : ℝ) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) h3_le 6
      have : (3 : ℝ) ^ 6 = 729 := by norm_num
      linarith
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    have hpi2 : π ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    nlinarith
  have hexp_le_cos : ∀ k : ℕ,
      Real.exp (-2 * δ k) ≤
        Real.cos (2 * (cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k)) := fun k ↦
    (exp_neg_two_mul_le_one_sub (hδ_nn k) (hδ_le_half k)).trans
      (one_sub_le_cos_two_mul_sub_cubicBlockAngleReal k)
  have hsum_block : ∀ M : ℕ,
      ∑ k ∈ Finset.range (cubicBlockOffset M), δ k =
        ∑ m ∈ Finset.range M, 8 * π ^ 2 / (((m + 3 : ℕ) : ℝ) ^ 3) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [cubicBlockOffset_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      have hconst : ∀ j ∈ Finset.range ((M + 3) ^ 3),
          δ (cubicBlockOffset M + j) = 8 * π ^ 2 / (((M + 3 : ℕ) : ℝ) ^ 6) := by
        intro j hj
        have hj' : j < (M + 3) ^ 3 := Finset.mem_range.mp hj
        have hidx : cubicBlockIndex (cubicBlockOffset M + j) = M := by
          rw [cubicBlockIndex_eq_iff, cubicBlockOffset_succ]
          omega
        simp only [δ, hidx]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow]
      have hne : ((M + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
  have hsum_inv_cube_le : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, (1 : ℝ) / (((m + 3 : ℕ) : ℝ) ^ 3) ≤ 1 := by
    intro M
    have hterm : ∀ m ∈ Finset.range M,
        (1 : ℝ) / (((m + 3 : ℕ) : ℝ) ^ 3) ≤
          (1 : ℝ) / ((m + 2 : ℕ) : ℝ) - (1 : ℝ) / ((m + 3 : ℕ) : ℝ) := by
      intro m _
      have h2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      have hdiff : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) - (1 : ℝ) / ((m + 3 : ℕ) : ℝ) =
          1 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
        have hcast : ((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) = 1 := by push_cast; ring
        field_simp [h2.ne', h3.ne']
        linarith
      rw [hdiff]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos h2 h3) ?_
      have hle : ((m + 2 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 2 ≤ m + 3)
      have hge1 : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 3)
      have hsq : ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) ^ 2 := by
        nlinarith
      have hcube : ((m + 3 : ℕ) : ℝ) ^ 2 ≤ ((m + 3 : ℕ) : ℝ) ^ 3 := by nlinarith
      exact hsq.trans hcube
    calc ∑ m ∈ Finset.range M, (1 : ℝ) / (((m + 3 : ℕ) : ℝ) ^ 3)
      _ ≤ ∑ m ∈ Finset.range M,
          ((1 : ℝ) / ((m + 2 : ℕ) : ℝ) - (1 : ℝ) / ((m + 3 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) - (1 : ℝ) / ((M + 2 : ℕ) : ℝ) := by
        simpa only [sub_eq_add_neg] using
          Finset.sum_range_sub' (fun m ↦ (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) M
      _ ≤ 1 := by
        have hnn : 0 ≤ (1 : ℝ) / ((M + 2 : ℕ) : ℝ) := by positivity
        have : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) = 1 / 2 := by norm_num
        linarith
  have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, δ k ≤ 8 * π ^ 2 := by
    intro n
    have hn_le : n ≤ cubicBlockOffset (cubicBlockIndex n + 1) := (lt_cubicBlockOffset_succ n).le
    calc ∑ k ∈ Finset.range n, δ k
      _ ≤ ∑ k ∈ Finset.range (cubicBlockOffset (cubicBlockIndex n + 1)), δ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le) fun k _ _ ↦ hδ_nn k
      _ = ∑ m ∈ Finset.range (cubicBlockIndex n + 1),
            8 * π ^ 2 / (((m + 3 : ℕ) : ℝ) ^ 3) :=
        hsum_block (cubicBlockIndex n + 1)
      _ = (8 * π ^ 2) * ∑ m ∈ Finset.range (cubicBlockIndex n + 1),
          (1 : ℝ) / (((m + 3 : ℕ) : ℝ) ^ 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ (8 * π ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (hsum_inv_cube_le (cubicBlockIndex n + 1)) (by positivity)
      _ = 8 * π ^ 2 := mul_one _
  refine ⟨Real.exp (-16 * π ^ 2), Real.exp_pos _, fun n ↦ ?_⟩
  calc Real.exp (-16 * π ^ 2)
    _ ≤ Real.exp (∑ k ∈ Finset.range n, (-2 * δ k)) := by
      rw [Real.exp_le_exp, ← Finset.mul_sum]
      linarith [hsum_le n]
    _ = ∏ k ∈ Finset.range n, Real.exp (-2 * δ k) := Real.exp_sum _ _
    _ ≤ ∏ k ∈ Finset.range n,
        Real.cos (2 * (cubicBlockAngleReal (k + 1) - cubicBlockAngleReal k)) :=
      Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) (fun k _ ↦ hexp_le_cos k)

end PaperLib.AddCircle
