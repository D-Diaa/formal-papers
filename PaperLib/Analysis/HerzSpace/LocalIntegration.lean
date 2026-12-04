module

public import PaperLib.Analysis.HerzSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.MeanInequalities

/-!
# Local Integrability in Herz Spaces

This module establishes the sharp local integrability theory for homogeneous and inhomogeneous
dyadic Herz spaces on a subset `Ω` of a finite-dimensional real normed space `E` equipped with an
additive Haar measure `μ`:

1. **Parameter criterion (`HerzLocIntegrableCond`)**: `α < n * (1 - 1 / p.toReal)` or
   `α = n * (1 - 1 / p.toReal) ∧ q = 1`, handling `p = (∞ : ℝ≥0∞)` via `p.toReal = 0`.
2. **Inhomogeneous local integrability**: unconditionally for every dimension, `α : ℝ`, `1 ≤ p ≤ ∞`,
   and `0 < q ≤ ∞`, every compact `K ⊆ Ω` satisfies `∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ C * eInhomHerzNorm`,
   whence `MemInhomHerz (μ.restrict Ω) α p q f → LocallyIntegrableOn f Ω μ` for open `Ω`.
3. **Homogeneous local integrability (`iff`)**: when `1 ≤ Module.finrank ℝ E`, `IsOpen Ω`,
   `(0 : E) ∈ Ω`, `Nontrivial F`, `1 ≤ p ≤ ∞`, and `1 ≤ q ≤ ∞`,
   `(∀ f, MemHomHerz (μ.restrict Ω) α p q f → LocallyIntegrableOn f Ω μ) ↔`
   `HerzLocIntegrableCond (Module.finrank ℝ E) α p q`. Away from the origin (`(0 : E) ∉ Ω`),
   local integrability holds unconditionally.
4. **Dimension-`0` erratum (`not_exists_setLIntegral_le_mul_eHomHerzNorm_of_subsingleton`)**:
   when `Subsingleton E`, every homogeneous shell is empty so `eHomHerzNorm` vanishes identically
   and no quantitative `L¹(K)` bound holds on any nonempty compact `K ⊆ Ω`.

See `PaperLib.Analysis.HerzSpace.Mollification` for compact-support density (`thm:herz-density`)
and smooth approximate identity convergence (`thm:herz-mollification`).

## Main declarations

* `MeasureTheory.HerzLocIntegrableCond`: local integrability parameter condition.
* `MeasureTheory.setLIntegral_le_mul_eInhomHerzNorm`,
  `MeasureTheory.MemInhomHerz.locallyIntegrableOn`, `MeasureTheory.MemInhomHerz.locallyIntegrable`:
  unconditional inhomogeneous local integrability.
* `MeasureTheory.setLIntegral_le_mul_eHomHerzNorm`,
  `MeasureTheory.MemHomHerz.locallyIntegrableOn`,
  `MeasureTheory.MemHomHerz.locallyIntegrable`,
  `MeasureTheory.MemHomHerz.locallyIntegrableOn_of_notMem`,
  `MeasureTheory.forall_memHomHerz_imp_locallyIntegrableOn_iff`,
  `MeasureTheory.not_exists_setLIntegral_le_mul_eHomHerzNorm_of_subsingleton`,
  `MeasureTheory.exists_memHomHerz_and_locallyIntegrableOn_volume`: homogeneous local
  integrability characterization, `n = 0` erratum witness, and `[Nontrivial]` positive witness.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Local Integrability Criterion (`prop:herz-local-integrability`) -/

section LocalIntegrability

/-- The critical parameter condition for homogeneous Herz space local integrability at the
origin in dimension `n`: either `α < n * (1 - 1 / p.toReal)` or
`α = n * (1 - 1 / p.toReal) ∧ q = 1`. Note that when `p = (∞ : ℝ≥0∞)`, `p.toReal = 0` and Lean
sets `1 / 0 = 0`, matching `1 - 1 / ∞ = 1`. -/
def HerzLocIntegrableCond (n : ℕ) (α : ℝ) (p q : ℝ≥0∞) : Prop :=
  α < (n : ℝ) * (1 - 1 / p.toReal) ∨ (α = (n : ℝ) * (1 - 1 / p.toReal) ∧ q = 1)

theorem herzLocIntegrableCond_def (n : ℕ) (α : ℝ) (p q : ℝ≥0∞) :
    HerzLocIntegrableCond n α p q =
      (α < (n : ℝ) * (1 - 1 / p.toReal) ∨ (α = (n : ℝ) * (1 - 1 / p.toReal) ∧ q = 1)) := rfl

@[grind =]
theorem herzLocIntegrableCond_iff {n : ℕ} {α : ℝ} {p q : ℝ≥0∞} :
    HerzLocIntegrableCond n α p q ↔
      α < (n : ℝ) * (1 - 1 / p.toReal) ∨ (α = (n : ℝ) * (1 - 1 / p.toReal) ∧ q = 1) := Iff.rfl

@[simp]
theorem herzLocIntegrableCond_top_left {n : ℕ} {α : ℝ} {q : ℝ≥0∞} :
    HerzLocIntegrableCond n α (∞ : ℝ≥0∞) q ↔ α < (n : ℝ) ∨ (α = (n : ℝ) ∧ q = 1) := by
  simp [HerzLocIntegrableCond]

private lemma one_sub_inv_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - 1 / p.toReal := by
  rcases eq_or_ne p (∞ : ℝ≥0∞) with rfl | hp_top
  · simp
  · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (zero_le_one.trans hp1))

private lemma setLIntegral_le_eLpNorm_mul_measure_rpow {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {ν : Measure E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {s : Set E} {f : E → F} (hf : AEStronglyMeasurable f ν) :
    ∫⁻ x in s, ‖f x‖ₑ ∂ν ≤
      ν s ^ (1 - 1 / p.toReal) * eLpNorm f p (ν.restrict s) := by
  have h1 : ∫⁻ x in s, ‖f x‖ₑ ∂ν = eLpNorm f 1 (ν.restrict s) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict]
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.restrict (μ := ν.restrict s)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, one_div_one] at h2
  exact h1 ▸ h2.trans_eq (mul_comm _ _)

private lemma eFamLpNorm_mul_le_conj {ι : Type*}
    (u v : ι → ℝ≥0∞) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∑' i : ι, u i * v i ≤
      (if q = 1 then ⨆ i : ι, u i
       else if q = (∞ : ℝ≥0∞) then ∑' i : ι, u i
       else (∑' i : ι, u i ^ q.toReal.conjExponent) ^ (1 / q.toReal.conjExponent)) *
        eFamLpNorm q v := by
  rcases eq_or_ne q 1 with rfl | hq1
  · simp only [↓reduceIte, eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.rpow_one, one_div_one, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ mul_le_mul_left (le_iSup u i) _
  rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
  · simp only [ENNReal.top_ne_one, ↓reduceIte, eFamLpNorm_exponent_top, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun i ↦ mul_le_mul_right (le_iSup v i) _
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_gt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
  have hqr_gt : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt
  have hhc : q.toReal.conjExponent.HolderConjugate q.toReal :=
    (Real.HolderConjugate.conjExponent hqr_gt).symm
  simp only [hq1, hq_top, ↓reduceIte, eFamLpNorm_eq_tsum hq0 hq_top]
  exact ENNReal.inner_le_Lp_mul_Lq_tsum u v hhc

private lemma tsum_zpow_Iic_lt_top {r : ℝ} (hr : 0 < r) (M : ℤ) :
    ∑' k : ℤ, (if k ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) <
      (∞ : ℝ≥0∞) := by
  have heq : (∑' k : ℤ, if k ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) =
      ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((M - m : ℤ) : ℝ) * r)) := by
    let e : ℕ ≃ {k : ℤ // k ≤ M} :=
      { toFun := fun m ↦ ⟨M - m, by omega⟩
        invFun := fun k ↦ (M - k.1).toNat
        left_inv := fun m ↦ by dsimp; omega
        right_inv := fun k ↦ by ext; dsimp; have := k.2; omega }
    have hsupp : Function.support
        (fun k : ℤ ↦ if k ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) ⊆
        {k : ℤ | k ≤ M} := fun k hk ↦ by
      by_contra hnot
      have hnot' : ¬ k ≤ M := hnot
      exact hk (by dsimp only; rw [ite_eq_right]; exact fun h ↦ absurd h hnot')
    have h1 := tsum_subtype_eq_of_support_subset hsupp
    rw [← h1]
    have h2 : ∑' x : {k : ℤ // k ≤ M},
        (fun k : ℤ ↦ if k ≤ M then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) x.1 =
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((M - m : ℤ) : ℝ) * r)) := by
      rw [← Equiv.tsum_eq e]
      refine tsum_congr fun m ↦ ?_
      simp [e, show M - (m : ℤ) ≤ M by omega]
    exact h2
  rw [heq]
  have hfactor : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((M - m : ℤ) : ℝ) * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((M : ℝ) * r)) * (ENNReal.ofReal ((2 : ℝ) ^ (-r))) ^ m := by
    intro m
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  simp_rw [hfactor, ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact tsum_geometric_lt_top.mpr
    (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hr)))

section GeneralNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mem_herzBall_of_compact {K : Set E} (hK : IsCompact K) :
    ∃ M : ℕ, 0 < M ∧ K ⊆ herzBall E (M : ℤ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨m, hm⟩ := (hlim.eventually_gt_atTop R).exists
  refine ⟨m + 1, Nat.succ_pos m, fun x hx ↦ ?_⟩
  rw [mem_herzBall_iff, dist_zero_right]
  calc ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hx
    _ < (2 : ℝ) ^ m := hm
    _ ≤ (2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) := by
        rw [zpow_natCast]
        exact pow_le_pow_right₀ one_le_two (Nat.le_succ m)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma herzBall_succ_subset_herzBall_zero_union (M : ℕ) :
    herzBall E (M : ℤ) ⊆
      herzBall E 0 ∪ ⋃ k ∈ Finset.range M, herzShell E ((k : ℤ) + 1) := by
  intro x hx
  by_cases hx0 : x ∈ herzBall E 0
  · exact Or.inl hx0
  · refine Or.inr ?_
    have hx_compl : x ∈ (herzBall E 0)ᶜ := hx0
    rw [← iUnion_herzShell_succ_eq_compl_herzBall_zero] at hx_compl
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx_compl
    simp only [mem_iUnion, exists_prop, Finset.mem_range]
    refine ⟨m, ?_, hm⟩
    by_contra hnot
    push Not at hnot
    rw [mem_herzBall_iff] at hx
    rw [mem_herzShell_iff] at hm
    have hpow : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ (((m : ℤ) + 1) - 1) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [hx, hm.1]

/-- Quantitative compact-set `L¹` bound for inhomogeneous Herz spaces on `Ω`:
unconditionally for every dimension, `α : ℝ`, `1 ≤ p ≤ ∞`, and `0 < q ≤ ∞`, every compact
`K ⊆ Ω` admits `C : ℝ≥0` with
`∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ C * eInhomHerzNorm (μ.restrict Ω) α p q f`. -/
theorem setLIntegral_le_mul_eInhomHerzNorm {Ω : Set E} (α : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ f : E → F, AEStronglyMeasurable f (μ.restrict Ω) →
      ∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ C * eInhomHerzNorm (μ.restrict Ω) α p q f := by
  obtain ⟨M, _, hKM⟩ := mem_herzBall_of_compact hK
  let c0 : ℝ≥0∞ := (μ.restrict Ω) (herzBall E 0) ^ (1 - 1 / p.toReal)
  let c (k : ℕ) : ℝ≥0∞ :=
    (μ.restrict Ω) (herzShell E ((k : ℤ) + 1)) ^ (1 - 1 / p.toReal) *
      ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α)))
  have hc0_lt : c0 < (∞ : ℝ≥0∞) := by
    refine ENNReal.rpow_lt_top_of_nonneg (one_sub_inv_toReal_nonneg hp) ?_
    exact ((Measure.restrict_apply_le _ _).trans_lt (by
      rw [herzBall_def, zpow_zero]; exact measure_ball_lt_top)).ne
  have hc_lt (k : ℕ) : c k < (∞ : ℝ≥0∞) := by
    refine ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_sub_inv_toReal_nonneg hp) ?_) ENNReal.ofReal_lt_top
    exact ((Measure.restrict_apply_le _ _).trans_lt
      ((measure_mono (herzShell_subset_herzBall _)).trans_lt (by
        rw [herzBall_def]; exact measure_ball_lt_top))).ne
  let C_enn : ℝ≥0∞ := c0 + ∑ k ∈ Finset.range M, c k
  have hC_lt : C_enn < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr
    ⟨hc0_lt, ENNReal.sum_lt_top.mpr fun k _ ↦ hc_lt k⟩
  refine ⟨C_enn.toNNReal, fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_lt.ne]
  have hK_eq : ∫⁻ x in K, ‖f x‖ₑ ∂μ = ∫⁻ x in K, ‖f x‖ₑ ∂(μ.restrict Ω) := by
    rw [Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKΩ]
  have hsub : K ⊆ herzBall E 0 ∪ ⋃ k ∈ Finset.range M, herzShell E ((k : ℤ) + 1) :=
    hKM.trans (herzBall_succ_subset_herzBall_zero_union M)
  have h0 : ∫⁻ x in herzBall E 0, ‖f x‖ₑ ∂(μ.restrict Ω) ≤
      c0 * eInhomHerzNorm (μ.restrict Ω) α p q f := by
    calc ∫⁻ x in herzBall E 0, ‖f x‖ₑ ∂(μ.restrict Ω)
      _ ≤ c0 * eLpNorm f p ((μ.restrict Ω).restrict (herzBall E 0)) :=
          setLIntegral_le_eLpNorm_mul_measure_rpow hp hf
      _ ≤ c0 * eInhomHerzNorm (μ.restrict Ω) α p q f := by
          rw [eInhomHerzNorm_eq_add_eFamLpNorm]
          exact mul_le_mul_right le_self_add _
  have hk (k : ℕ) : ∫⁻ x in herzShell E ((k : ℤ) + 1), ‖f x‖ₑ ∂(μ.restrict Ω) ≤
      c k * eInhomHerzNorm (μ.restrict Ω) α p q f := by
    let w : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α))
    let w_inv : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α)))
    have hww : w_inv * w = 1 := by
      dsimp [w, w_inv]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    have hnorm : eLpNorm f p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) ≤
        w_inv * eInhomHerzNorm (μ.restrict Ω) α p q f := by
      let u : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p ((μ.restrict Ω).restrict (herzShell E ((m : ℤ) + 1)))
      calc eLpNorm f p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1)))
        _ = w_inv * u k := by dsimp [u, w, w_inv]; rw [← mul_assoc, hww, one_mul]
        _ ≤ w_inv * eFamLpNorm q u := mul_le_mul_right (le_eFamLpNorm hq u k) _
        _ ≤ w_inv * eInhomHerzNorm (μ.restrict Ω) α p q f := by
            rw [eInhomHerzNorm_eq_add_eFamLpNorm]
            exact mul_le_mul_right le_add_self _
    calc ∫⁻ x in herzShell E ((k : ℤ) + 1), ‖f x‖ₑ ∂(μ.restrict Ω)
      _ ≤ (μ.restrict Ω) (herzShell E ((k : ℤ) + 1)) ^ (1 - 1 / p.toReal) *
            eLpNorm f p ((μ.restrict Ω).restrict (herzShell E ((k : ℤ) + 1))) :=
          setLIntegral_le_eLpNorm_mul_measure_rpow hp hf
      _ ≤ (μ.restrict Ω) (herzShell E ((k : ℤ) + 1)) ^ (1 - 1 / p.toReal) *
            (w_inv * eInhomHerzNorm (μ.restrict Ω) α p q f) := mul_le_mul_right hnorm _
      _ = c k * eInhomHerzNorm (μ.restrict Ω) α p q f := by dsimp [c, w_inv]; ring
  have hbi : ∫⁻ x in ⋃ k ∈ Finset.range M, herzShell E ((k : ℤ) + 1),
      ‖f x‖ₑ ∂(μ.restrict Ω) =
      ∑ k ∈ Finset.range M, ∫⁻ x in herzShell E ((k : ℤ) + 1), ‖f x‖ₑ ∂(μ.restrict Ω) :=
    lintegral_biUnion_finset (t := fun k : ℕ ↦ herzShell E ((k : ℤ) + 1))
      (fun j _ k _ hjk ↦ pairwiseDisjoint_herzShell trivial trivial (by omega))
      (fun _ _ ↦ measurableSet_herzShell _) _
  calc ∫⁻ x in K, ‖f x‖ₑ ∂μ
    _ = ∫⁻ x in K, ‖f x‖ₑ ∂(μ.restrict Ω) := hK_eq
    _ ≤ ∫⁻ x in herzBall E 0 ∪ ⋃ k ∈ Finset.range M, herzShell E ((k : ℤ) + 1),
          ‖f x‖ₑ ∂(μ.restrict Ω) := lintegral_mono_set hsub
    _ ≤ ∫⁻ x in herzBall E 0, ‖f x‖ₑ ∂(μ.restrict Ω) +
          ∫⁻ x in ⋃ k ∈ Finset.range M, herzShell E ((k : ℤ) + 1),
            ‖f x‖ₑ ∂(μ.restrict Ω) := lintegral_union_le _ _ _
    _ = ∫⁻ x in herzBall E 0, ‖f x‖ₑ ∂(μ.restrict Ω) +
          ∑ k ∈ Finset.range M, ∫⁻ x in herzShell E ((k : ℤ) + 1), ‖f x‖ₑ ∂(μ.restrict Ω) := by
        rw [hbi]
    _ ≤ c0 * eInhomHerzNorm (μ.restrict Ω) α p q f +
          ∑ k ∈ Finset.range M, c k * eInhomHerzNorm (μ.restrict Ω) α p q f :=
        add_le_add h0 (Finset.sum_le_sum fun k _ ↦ hk k)
    _ = C_enn * eInhomHerzNorm (μ.restrict Ω) α p q f := by
        dsimp [C_enn]; rw [add_mul, Finset.sum_mul]

/-- Unconditional local integrability of inhomogeneous Herz functions on an open set `Ω`:
`MemInhomHerz (μ.restrict Ω) α p q f → LocallyIntegrableOn f Ω μ` for all `α : ℝ`, `1 ≤ p ≤ ∞`,
and `0 < q ≤ ∞`. -/
theorem MemInhomHerz.locallyIntegrableOn {Ω : Set E} (hΩ : IsOpen Ω) {α : ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q) {f : E → F}
    (hf : MemInhomHerz (μ.restrict Ω) α p q f) : LocallyIntegrableOn f Ω μ := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  obtain ⟨C, hC⟩ := setLIntegral_le_mul_eInhomHerzNorm (μ := μ) (F := F) α hp hq hK hKΩ
  have hmeas : AEStronglyMeasurable f (μ.restrict K) :=
    hf.1.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)

/-- Unconditional global local integrability of inhomogeneous Herz functions on `E`. -/
theorem MemInhomHerz.locallyIntegrable {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    {f : E → F} (hf : MemInhomHerz μ α p q f) : LocallyIntegrable f μ := by
  rw [← locallyIntegrableOn_univ]
  exact MemInhomHerz.locallyIntegrableOn isOpen_univ hp hq (by simpa using hf)

/-- Quantitative compact-set `L¹` bound for homogeneous Herz spaces on `Ω` when
`1 ≤ Module.finrank ℝ E`, `1 ≤ p ≤ ∞`, `0 < q ≤ ∞`, and `HerzLocIntegrableCond` holds. -/
theorem setLIntegral_le_mul_eHomHerzNorm {Ω : Set E}
    (hn : 1 ≤ Module.finrank ℝ E) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    (hcond : HerzLocIntegrableCond (Module.finrank ℝ E) α p q)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ f : E → F, AEStronglyMeasurable f (μ.restrict Ω) →
      ∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ C * eHomHerzNorm (μ.restrict Ω) α p q f := by
  let : Nontrivial E := nontrivial_of_finrank_pos hn
  have hzero_null : μ ({0} : Set E) = 0 := measure_singleton 0
  obtain ⟨M, _, hKM⟩ := mem_herzBall_of_compact hK
  let n : ℕ := Module.finrank ℝ E
  let ω_inv : ℝ≥0∞ := μ (Metric.ball (0 : E) 1) ^ (1 - 1 / p.toReal)
  have hω_lt : ω_inv < (∞ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg (one_sub_inv_toReal_nonneg hp) measure_ball_lt_top.ne
  let β : ℝ := (n : ℝ) * (1 - 1 / p.toReal) - α
  let u : ℤ → ℝ≥0∞ := fun k ↦
    if k ≤ (M : ℤ) then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * β)) else 0
  let q_eff : ℝ≥0∞ := max 1 q
  have hq_eff : 1 ≤ q_eff := le_max_left 1 q
  let C_seq : ℝ≥0∞ :=
    if 0 < β then
      if q_eff = 1 then ⨆ k : ℤ, u k
      else if q_eff = (∞ : ℝ≥0∞) then ∑' k : ℤ, u k
      else (∑' k : ℤ, u k ^ q_eff.toReal.conjExponent) ^ (1 / q_eff.toReal.conjExponent)
    else 1
  have hC_seq_lt : C_seq < (∞ : ℝ≥0∞) := by
    dsimp [C_seq]
    split_ifs with hβ hq1 hq_top
    · have hiSup : ⨆ k : ℤ, u k ≤ ENNReal.ofReal ((2 : ℝ) ^ ((M : ℝ) * β)) := by
        refine iSup_le fun k ↦ ?_
        dsimp [u]; split_ifs with hk
        · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hk) hβ.le))
        · exact zero_le
      exact hiSup.trans_lt ENNReal.ofReal_lt_top
    · exact tsum_zpow_Iic_lt_top hβ (M : ℤ)
    · have hq_gt : 1 < q_eff := lt_of_le_of_ne hq_eff (Ne.symm hq1)
      have hqr_gt : 1 < q_eff.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt
      have hc_pos : 0 < q_eff.toReal.conjExponent :=
        (Real.HolderConjugate.conjExponent hqr_gt).symm.pos
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have heq : (fun k : ℤ ↦ u k ^ q_eff.toReal.conjExponent) = fun k : ℤ ↦
          if k ≤ (M : ℤ) then
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β * q_eff.toReal.conjExponent)))
          else 0 := by
        ext k; dsimp [u]; split_ifs
        · rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
            ← Real.rpow_mul two_pos.le, mul_assoc]
        · exact ENNReal.zero_rpow_of_pos hc_pos
      rw [heq]
      exact (tsum_zpow_Iic_lt_top (mul_pos hβ hc_pos) (M : ℤ)).ne
    · exact ENNReal.one_lt_top
  let C_enn : ℝ≥0∞ := ω_inv * C_seq
  have hC_lt : C_enn < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top hω_lt hC_seq_lt
  refine ⟨C_enn.toNNReal, fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_lt.ne]
  have hK_eq : ∫⁻ x in K, ‖f x‖ₑ ∂μ = ∫⁻ x in K, ‖f x‖ₑ ∂(μ.restrict Ω) := by
    rw [Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKΩ]
  have hK_sub : K ⊆ ({0} : Set E) ∪ ⋃ k : ℤ, (if k ≤ (M : ℤ) then herzShell E k else ∅) := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hx_c : x ∈ ({0} : Set E)ᶜ := hx0
      rw [← iUnion_herzShell_eq_compl_zero] at hx_c
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx_c
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hkM : k ≤ (M : ℤ) := by
        by_contra hnot; push Not at hnot
        have hxB : x ∈ herzBall E (M : ℤ) := hKM hx
        rw [mem_herzBall_iff] at hxB
        rw [mem_herzShell_iff] at hk
        linarith [hxB, hk.1,
          zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : (M : ℤ) ≤ k - 1)]
      simpa [hkM] using hk
  have hzero_res : (μ.restrict Ω) ({0} : Set E) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hzero_null) zero_le
  let v : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
    eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k))
  have hterm (k : ℤ) :
      ∫⁻ x in (if k ≤ (M : ℤ) then herzShell E k else ∅), ‖f x‖ₑ ∂(μ.restrict Ω) ≤
        ω_inv * (u k * v k) := by
    by_cases hk : k ≤ (M : ℤ)
    · simp only [hk, ↓reduceIte, u, v]
      have hmeas_le : (μ.restrict Ω) (herzShell E k) ^ (1 - 1 / p.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal)))) * ω_inv := by
        have hm := (Measure.restrict_apply_le Ω (herzShell E k)).trans (measure_herzShell_le μ k)
        calc (μ.restrict Ω) (herzShell E k) ^ (1 - 1 / p.toReal)
          _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) * μ (Metric.ball 0 1)) ^
                (1 - 1 / p.toReal) := ENNReal.rpow_le_rpow hm (one_sub_inv_toReal_nonneg hp)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) ^ (1 - 1 / p.toReal) * ω_inv :=
              ENNReal.mul_rpow_of_nonneg _ _ (one_sub_inv_toReal_nonneg hp)
          _ = _ := by
              congr 1
              rw [ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast,
                ← Real.rpow_mul two_pos.le]
              push_cast; rw [mul_assoc]
      have hpow_eq : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal)))) =
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * β)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
        congr 2; dsimp [β]; ring
      calc ∫⁻ x in herzShell E k, ‖f x‖ₑ ∂(μ.restrict Ω)
        _ ≤ (μ.restrict Ω) (herzShell E k) ^ (1 - 1 / p.toReal) *
              eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k)) :=
            setLIntegral_le_eLpNorm_mul_measure_rpow hp hf
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal)))) * ω_inv) *
              eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k)) :=
            mul_le_mul_left hmeas_le _
        _ = ω_inv * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * β)) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k)))) := by
            rw [hpow_eq]; ring
    · simp [hk, u]
  have hsum : ∑' k : ℤ, u k * v k ≤ C_seq * eHomHerzNorm (μ.restrict Ω) α p q f := by
    by_cases hβ : 0 < β
    · have hC : C_seq =
          if q_eff = 1 then ⨆ k : ℤ, u k
          else if q_eff = (∞ : ℝ≥0∞) then ∑' k : ℤ, u k
          else (∑' k : ℤ, u k ^ q_eff.toReal.conjExponent) ^ (1 / q_eff.toReal.conjExponent) := by
        dsimp [C_seq]; split_ifs <;> rfl
      rw [hC]
      calc ∑' k : ℤ, u k * v k
        _ ≤ _ * eFamLpNorm q_eff v := eFamLpNorm_mul_le_conj u v hq_eff
        _ ≤ _ * eFamLpNorm q v :=
            mul_le_mul_right (eFamLpNorm_le_of_le hq (le_max_right 1 q) v) _
        _ = _ := by rw [← eHomHerzNorm_eq_eFamLpNorm]
    · have hcond_eq : α = (n : ℝ) * (1 - 1 / p.toReal) ∧ q = 1 := by
        rcases hcond with hlt | heq
        · exfalso; exact hβ (sub_pos.mpr hlt)
        · exact heq
      have hβ0 : β = 0 := by dsimp [β]; linarith [hcond_eq.1]
      have hq1 : q = 1 := hcond_eq.2
      have hC : C_seq = 1 := by dsimp [C_seq]; simp only [hβ, ↓reduceIte]
      rw [hC, one_mul]
      calc ∑' k : ℤ, u k * v k
        _ ≤ ∑' k : ℤ, v k := by
            refine tsum_le_tsum fun k ↦ ?_
            dsimp [u]; split_ifs <;> simp [hβ0]
        _ = eHomHerzNorm (μ.restrict Ω) α p q f := by
            rw [hq1, eHomHerzNorm_eq_eFamLpNorm,
              eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top]
            simp [v]
  calc ∫⁻ x in K, ‖f x‖ₑ ∂μ
    _ = ∫⁻ x in K, ‖f x‖ₑ ∂(μ.restrict Ω) := hK_eq
    _ ≤ ∫⁻ x in ({0} : Set E) ∪ ⋃ k : ℤ, (if k ≤ (M : ℤ) then herzShell E k else ∅),
          ‖f x‖ₑ ∂(μ.restrict Ω) := lintegral_mono_set hK_sub
    _ ≤ ∫⁻ x in ({0} : Set E), ‖f x‖ₑ ∂(μ.restrict Ω) +
          ∫⁻ x in ⋃ k : ℤ, (if k ≤ (M : ℤ) then herzShell E k else ∅),
            ‖f x‖ₑ ∂(μ.restrict Ω) := lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k : ℤ, (if k ≤ (M : ℤ) then herzShell E k else ∅),
          ‖f x‖ₑ ∂(μ.restrict Ω) := by
        rw [setLIntegral_measure_zero ({0} : Set E) _ hzero_res, zero_add]
    _ ≤ ∑' k : ℤ, ∫⁻ x in (if k ≤ (M : ℤ) then herzShell E k else ∅),
          ‖f x‖ₑ ∂(μ.restrict Ω) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℤ, ω_inv * (u k * v k) := tsum_le_tsum hterm
    _ = ω_inv * ∑' k : ℤ, u k * v k := ENNReal.tsum_mul_left
    _ ≤ C_enn * eHomHerzNorm (μ.restrict Ω) α p q f := by
        dsimp [C_enn]; rw [mul_assoc]; exact mul_le_mul_right hsum _

/-- Sufficient local integrability for homogeneous Herz spaces on an open set `Ω` when
`1 ≤ Module.finrank ℝ E`, `1 ≤ p ≤ ∞`, `0 < q ≤ ∞`, and `HerzLocIntegrableCond` holds. -/
theorem MemHomHerz.locallyIntegrableOn {Ω : Set E} (hΩ : IsOpen Ω)
    (hn : 1 ≤ Module.finrank ℝ E) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    (hcond : HerzLocIntegrableCond (Module.finrank ℝ E) α p q) {f : E → F}
    (hf : MemHomHerz (μ.restrict Ω) α p q f) : LocallyIntegrableOn f Ω μ := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  obtain ⟨C, hC⟩ := setLIntegral_le_mul_eHomHerzNorm (μ := μ) (F := F) hn hp hq hcond hK hKΩ
  have hmeas : AEStronglyMeasurable f (μ.restrict K) :=
    hf.1.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)

/-- Sufficient global local integrability for homogeneous Herz spaces on `E` when
`1 ≤ Module.finrank ℝ E`, `1 ≤ p ≤ ∞`, `0 < q ≤ ∞`, and `HerzLocIntegrableCond` holds. -/
theorem MemHomHerz.locallyIntegrable (hn : 1 ≤ Module.finrank ℝ E) {α : ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 0 < q) (hcond : HerzLocIntegrableCond (Module.finrank ℝ E) α p q)
    {f : E → F} (hf : MemHomHerz μ α p q f) : LocallyIntegrable f μ := by
  rw [← locallyIntegrableOn_univ]
  exact MemHomHerz.locallyIntegrableOn isOpen_univ hn hp hq hcond (by simpa using hf)

/-- When `(0 : E) ∉ Ω`, every compact `K ⊆ Ω` stays bounded away from `0` and `∞`, so
homogeneous Herz functions on `Ω` are locally integrable on `Ω` for every `α : ℝ`, `1 ≤ p ≤ ∞`,
and `0 < q ≤ ∞`. -/
theorem MemHomHerz.locallyIntegrableOn_of_notMem {Ω : Set E} (hΩ : IsOpen Ω)
    (h0 : (0 : E) ∉ Ω) (α : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q) {f : E → F}
    (hf : MemHomHerz (μ.restrict Ω) α p q f) : LocallyIntegrableOn f Ω μ := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  have h0K : (0 : E) ∉ K := fun h ↦ h0 (hKΩ h)
  have hK_compl : Kᶜ ∈ 𝓝 (0 : E) := hK.isClosed.isOpen_compl.mem_nhds h0K
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp hK_compl
  have hlim_neg : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ (1 / 2 : ℝ) ^ m := by
      ext m; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (hlim_neg.eventually (Iio_mem_nhds hr)).exists
  obtain ⟨M, _, hKM⟩ := mem_herzBall_of_compact hK
  have hK_sub : K ⊆ ⋃ k ∈ Finset.Icc (-(m : ℤ)) (M : ℤ), herzShell E k := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ h0K (h ▸ hx)
    have hx_c : x ∈ ({0} : Set E)ᶜ := hx0
    rw [← iUnion_herzShell_eq_compl_zero] at hx_c
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx_c
    simp only [mem_iUnion, exists_prop, Finset.mem_Icc]
    refine ⟨k, ⟨?_, ?_⟩, hk⟩
    · by_contra hlt; push Not at hlt
      rw [mem_herzShell_iff, dist_zero_right] at hk
      have hxb : x ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖x‖ < (2 : ℝ) ^ k := hk.2
          _ ≤ (2 : ℝ) ^ (-(m : ℤ)) := zpow_le_zpow_right₀ one_le_two (by omega)
          _ < r := hm
      exact hrK hxb hx
    · by_contra hgt; push Not at hgt
      have hxB := hKM hx
      rw [mem_herzBall_iff, dist_zero_right] at hxB
      rw [mem_herzShell_iff, dist_zero_right] at hk
      linarith [hxB, hk.1,
        zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : (M : ℤ) ≤ k - 1)]
  have hmeas : AEStronglyMeasurable f (μ.restrict K) :=
    hf.1.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hK_eq : ∫⁻ x in K, ‖f x‖ₑ ∂μ = ∫⁻ x in K, ‖f x‖ₑ ∂(μ.restrict Ω) := by
    rw [Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKΩ]
  have hk_lt (k : ℤ) : ∫⁻ x in herzShell E k, ‖f x‖ₑ ∂(μ.restrict Ω) < (∞ : ℝ≥0∞) := by
    let w : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α))
    let w_inv : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * α)))
    have hww : w_inv * w = 1 := by
      dsimp [w, w_inv]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    have hnorm_lt : eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k)) < (∞ : ℝ≥0∞) := by
      have hle : eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k)) ≤
          w_inv * eHomHerzNorm (μ.restrict Ω) α p q f := by
        let u : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) *
          eLpNorm f p ((μ.restrict Ω).restrict (herzShell E j))
        calc eLpNorm f p ((μ.restrict Ω).restrict (herzShell E k))
          _ = w_inv * u k := by dsimp [u, w, w_inv]; rw [← mul_assoc, hww, one_mul]
          _ ≤ w_inv * eFamLpNorm q u := mul_le_mul_right (le_eFamLpNorm hq u k) _
          _ = w_inv * eHomHerzNorm (μ.restrict Ω) α p q f := by rw [← eHomHerzNorm_eq_eFamLpNorm]
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
    have hμ_lt : (μ.restrict Ω) (herzShell E k) ^ (1 - 1 / p.toReal) < (∞ : ℝ≥0∞) := by
      refine ENNReal.rpow_lt_top_of_nonneg (one_sub_inv_toReal_nonneg hp) ?_
      exact ((Measure.restrict_apply_le _ _).trans_lt
        ((measure_mono (herzShell_subset_herzBall k)).trans_lt (by
          rw [herzBall_def]; exact measure_ball_lt_top))).ne
    exact (setLIntegral_le_eLpNorm_mul_measure_rpow hp hf.1).trans_lt
      (ENNReal.mul_lt_top hμ_lt hnorm_lt)
  have hbi : ∫⁻ x in ⋃ k ∈ Finset.Icc (-(m : ℤ)) (M : ℤ), herzShell E k,
      ‖f x‖ₑ ∂(μ.restrict Ω) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (M : ℤ), ∫⁻ x in herzShell E k, ‖f x‖ₑ ∂(μ.restrict Ω) :=
    lintegral_biUnion_finset
      (fun j _ k _ hjk ↦ pairwiseDisjoint_herzShell trivial trivial hjk)
      (fun _ _ ↦ measurableSet_herzShell _) _
  rw [hK_eq]
  calc ∫⁻ x in K, ‖f x‖ₑ ∂(μ.restrict Ω)
    _ ≤ ∫⁻ x in ⋃ k ∈ Finset.Icc (-(m : ℤ)) (M : ℤ), herzShell E k,
          ‖f x‖ₑ ∂(μ.restrict Ω) := lintegral_mono_set hK_sub
    _ = ∑ k ∈ Finset.Icc (-(m : ℤ)) (M : ℤ),
          ∫⁻ x in herzShell E k, ‖f x‖ₑ ∂(μ.restrict Ω) := hbi
    _ < (∞ : ℝ≥0∞) := ENNReal.sum_lt_top.mpr fun k _ ↦ hk_lt k

private lemma measure_herzShell_eq (hn : 1 ≤ Module.finrank ℝ E) (k : ℤ) :
    μ (herzShell E k) =
      ENNReal.ofReal ((2 : ℝ) ^ (k * (Module.finrank ℝ E : ℤ)) *
        (1 - (2 : ℝ) ^ (-(Module.finrank ℝ E : ℤ)))) * μ (Metric.ball 0 1) := by
  have hnt : Nontrivial E := nontrivial_of_finrank_pos hn
  have hsub : herzBall E (k - 1) ⊆ herzBall E k := herzBall_mono (by omega)
  have hfin : μ (herzBall E (k - 1)) ≠ (∞ : ℝ≥0∞) := by
    rw [herzBall_def]; exact measure_ball_lt_top.ne
  rw [herzShell_def, measure_sdiff hsub (measurableSet_herzBall (k - 1)).nullMeasurableSet hfin,
    measure_herzBall_eq μ k, measure_herzBall_eq μ (k - 1)]
  have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((k - 1) * (Module.finrank ℝ E : ℤ)) := by positivity
  rw [← ENNReal.sub_mul (fun _ _ ↦ (measure_ball_lt_top (μ := μ) (x := 0) (r := 1)).ne),
    ← ENNReal.ofReal_sub _ hpos2]
  congr 2
  rw [sub_mul, zpow_sub₀ two_ne_zero, one_mul, zpow_neg]
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_herzBall_closed_subset {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E) ∈ Ω) :
    ∃ m₀ : ℤ, m₀ ≤ -2 ∧ Metric.closedBall (0 : E) ((2 : ℝ) ^ m₀) ⊆ Ω := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  have hlim_neg : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ (1 / 2 : ℝ) ^ m := by
      ext m; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (hlim_neg.eventually (Iio_mem_nhds hr)).exists
  refine ⟨-(max m 2 : ℤ), by omega, fun x hx ↦ hrΩ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖x‖ ≤ (2 : ℝ) ^ (-(max m 2 : ℤ)) := hx
    _ ≤ (2 : ℝ) ^ (-(m : ℤ)) := zpow_le_zpow_right₀ one_le_two (by omega)
    _ < r := hm

/-- Necessary and sufficient characterization of local integrability at the origin for homogeneous
Herz spaces (`1 ≤ Module.finrank ℝ E`, `IsOpen Ω`, `(0 : E) ∈ Ω`, `Nontrivial F`,
`1 ≤ p, q ≤ ∞`):
`(∀ f : E → F, MemHomHerz (μ.restrict Ω) α p q f → LocallyIntegrableOn f Ω μ) ↔`
`HerzLocIntegrableCond (Module.finrank ℝ E) α p q`. -/
theorem forall_memHomHerz_imp_locallyIntegrableOn_iff [NormedSpace ℝ F] [Nontrivial F]
    (hn : 1 ≤ Module.finrank ℝ E) {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E) ∈ Ω)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∀ f : E → F, MemHomHerz (μ.restrict Ω) α p q f → LocallyIntegrableOn f Ω μ) ↔
      HerzLocIntegrableCond (Module.finrank ℝ E) α p q := by
  refine ⟨fun h_all ↦ ?_, fun hcond f hf ↦
    hf.locallyIntegrableOn hΩ hn hp (zero_lt_one.trans_le hq) hcond⟩
  by_contra hnot
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let u : F := (‖v₀‖)⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hu_enorm : ‖u‖ₑ = 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one]
    congr 1
    ext; simpa using hu_norm
  obtain ⟨m₀, hm₀, hm₀Ω⟩ := exists_herzBall_closed_subset hΩ h0
  let n : ℕ := Module.finrank ℝ E
  let K : Set E := Metric.closedBall (0 : E) ((2 : ℝ) ^ m₀)
  have hK_cpt : IsCompact K := isCompact_closedBall 0 _
  have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [sub_pos, zpow_neg, inv_lt_one_iff₀]
    right; exact one_lt_zpow₀ one_lt_two (by exact_mod_cast hn)
  let c_sh : ℝ≥0∞ := ENNReal.ofReal (1 - (2 : ℝ) ^ (-(n : ℤ))) * μ (Metric.ball 0 1)
  have hc_sh_pos : 0 < c_sh :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1_sub_pos).ne'
      (measure_ball_pos μ 0 zero_lt_one).ne'
  have hc_sh_lt : c_sh < (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hsh_eq (k : ℤ) : μ (herzShell E k) = ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) * c_sh := by
    rw [measure_herzShell_eq hn k, ENNReal.ofReal_mul (by positivity)]
    dsimp [n, c_sh]; ring
  have hsh_pos (k : ℤ) : 0 < μ (herzShell E k) := by
    rw [hsh_eq]
    have hpow_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) :=
      ENNReal.ofReal_pos.mpr (zpow_pos two_pos _)
    exact ENNReal.mul_pos hpow_pos.ne' hc_sh_pos.ne'
  have hsh_sub_K (k : ℤ) (hk : k ≤ m₀) : herzShell E k ⊆ K := by
    intro x hx
    rw [mem_herzShell_iff, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.le.trans (zpow_le_zpow_right₀ one_le_two hk)
  have hnot_cond : (n : ℝ) * (1 - 1 / p.toReal) < α ∨
      (α = (n : ℝ) * (1 - 1 / p.toReal) ∧ 1 < q) := by
    simp only [HerzLocIntegrableCond, not_or, not_lt, not_and] at hnot
    rcases hnot.1.eq_or_lt with heq | hgt
    · exact Or.inr ⟨heq.symm, lt_of_le_of_ne hq (Ne.symm (hnot.2 heq.symm))⟩
    · exact Or.inl hgt
  rcases hnot_cond with hα_gt | ⟨hα_eq, hq_gt⟩
  · -- Case 1: `α > n * (1 - 1 / p)` with `f(x) = ‖x‖^{-n} 1_{B_{m₀} \ {0}}(x) u`
    let S : Set E := herzBall E m₀ \ ({0} : Set E)
    have hS_meas : MeasurableSet S := (measurableSet_herzBall m₀).diff (measurableSet_singleton 0)
    let f : E → F := S.indicator fun x ↦ (‖x‖ ^ (-(n : ℝ))) • u
    have hf_meas : AEStronglyMeasurable f (μ.restrict Ω) := by
      refine (StronglyMeasurable.indicator ?_ hS_meas).aestronglyMeasurable.restrict
      exact ((continuous_norm.measurable.pow_const (-(n : ℝ))).stronglyMeasurable.smul
        stronglyMeasurable_const)
    have hS_sub_Ω : S ⊆ Ω := fun x hx ↦ hm₀Ω (by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_zero_right]
      exact (mem_herzBall_iff.mp hx.1).le)
    have hf_ind : Ω.indicator f = f := Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxS
      have : x ∉ S := fun hx' ↦ hxS (hS_sub_Ω hx')
      exact hx (by simp [f, this])
    have hf_norm_le (k : ℤ) (hk : k ≤ m₀) :
        eLpNorm f p (μ.restrict (herzShell E k)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ)))) *
            μ (herzShell E k) ^ (1 / p.toReal) := by
      have hbd : ∀ᵐ x ∂(μ.restrict (herzShell E k)),
          ‖f x‖ₑ ≤ ‖(2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ)))‖ₑ := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
        have hxS : x ∈ S := by
          refine ⟨herzBall_mono hk (herzShell_subset_herzBall k hx), fun hx0 ↦ ?_⟩
          rw [mem_herzShell_iff, hx0, dist_self] at hx
          linarith [hx.1, zpow_pos (a := (2 : ℝ)) two_pos (k - 1)]
        simp only [f, Set.indicator_of_mem hxS, eNorm_smul, hu_enorm, mul_one]
        rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mem_herzShell_iff, dist_zero_right] at hx
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos (k - 1)
        calc ‖x‖ ^ (-(n : ℝ))
          _ ≤ ((2 : ℝ) ^ (k - 1)) ^ (-(n : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos h2pos hx.1 (by simp)
          _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ))) := by
              rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
              congr 1; push_cast; ring
      have hres : eLpNorm f p (μ.restrict (herzShell E k)) ≤
          eLpNorm (fun _ : E ↦ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ))))
            p (μ.restrict (herzShell E k)) :=
        eLpNorm_mono_eNorm_ae
          (hf_meas.mono_measure (Measure.restrict_mono (fun x hx ↦ hS_sub_Ω
            ⟨herzBall_mono hk (herzShell_subset_herzBall k hx), fun hx0 ↦ by
              rw [mem_herzShell_iff, hx0, dist_self] at hx
              linarith [hx.1, zpow_pos (a := (2 : ℝ)) two_pos (k - 1)]⟩) le_rfl))
          hbd
      refine hres.trans_eq ?_
      have hne0 : μ.restrict (herzShell E k) ≠ 0 := by
        intro h0m
        have h0s : μ (herzShell E k) = 0 := by
          simpa using congrArg (fun m : Measure E ↦ m (herzShell E k)) h0m
        exact (hsh_pos k).ne' h0s
      rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' hne0, Measure.restrict_apply_univ,
        Real.eNorm_of_nonneg (by positivity)]
    have hf_zero (k : ℤ) (hk : m₀ < k) : eLpNorm f p (μ.restrict (herzShell E k)) = 0 := by
      refine eLpNorm_eq_zero_of_ae_zero ?_
      filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
      have hxS : x ∉ S := fun hxS ↦ by
        rw [mem_herzShell_iff] at hx
        have hxB := mem_herzBall_iff.mp hxS.1
        linarith [hx.1, hxB, zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : m₀ ≤ k - 1)]
      simp [f, hxS]
    have hnorm_lt : eHomHerzNorm (μ.restrict Ω) α p q f < (∞ : ℝ≥0∞) := by
      rw [← eHomHerzNorm_indicator_eq_restrict μ α p q hΩ.measurableSet f, hf_ind]
      let γ : ℝ := α - (n : ℝ) * (1 - 1 / p.toReal)
      have hγ : 0 < γ := sub_pos.mpr hα_gt
      let C₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) * c_sh ^ (1 / p.toReal)
      have hC₁_lt : C₁ < (∞ : ℝ≥0∞) :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc_sh_lt.ne)
      let seq : ℤ → ℝ≥0∞ := fun k ↦
        if k ≤ m₀ then C₁ * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) else 0
      have hle_seq (k : ℤ) : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E k)) ≤ seq k := by
        by_cases hk : k ≤ m₀
        · simp only [seq, hk, ↓reduceIte]
          calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E k))
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ)))) *
                    μ (herzShell E k) ^ (1 / p.toReal)) :=
                mul_le_mul_right (hf_norm_le k hk) _
            _ = C₁ * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) := by
                rw [hsh_eq k, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _),
                  ENNReal.ofReal_mul (by positivity), ← Real.rpow_intCast,
                  ← Real.rpow_mul two_pos.le]
                have hpow_eq : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                    (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (n : ℝ)))) *
                      ENNReal.ofReal ((2 : ℝ) ^ (((k * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal)))) =
                    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                    ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
                  congr 2; push_cast; dsimp [γ]; ring
                dsimp [C₁]
                calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                      (ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) *
                        ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (n : ℝ)))) *
                        (ENNReal.ofReal ((2 : ℝ) ^ (((k * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal))) *
                          c_sh ^ (1 / p.toReal)))
                  _ = (ENNReal.ofReal ((2 : ℝ) ^ (n : ℝ)) * c_sh ^ (1 / p.toReal)) *
                        (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                          (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (n : ℝ)))) *
                            ENNReal.ofReal ((2 : ℝ) ^
                              (((k * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal))))) := by ring
                  _ = _ := by rw [hpow_eq]
        · simp only [seq, hk, ↓reduceIte, hf_zero k (lt_of_not_ge hk), mul_zero, le_refl]
      rw [eHomHerzNorm_eq_eFamLpNorm]
      refine (eFamLpNorm_mono hle_seq).trans_lt ?_
      rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
      · rw [eFamLpNorm_exponent_top]
        have hiSup : ⨆ k : ℤ, seq k ≤ C₁ * ENNReal.ofReal ((2 : ℝ) ^ ((m₀ : ℝ) * γ)) := by
          refine iSup_le fun k ↦ ?_
          dsimp [seq]; split_ifs with hk
          · refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            exact Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hk) hγ.le)
          · exact zero_le
        exact hiSup.trans_lt (ENNReal.mul_lt_top hC₁_lt ENNReal.ofReal_lt_top)
      · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
        have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
        rw [eFamLpNorm_eq_tsum hq0 hq_top]
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
        have hseq_eq : (fun k : ℤ ↦ seq k ^ q.toReal) = fun k : ℤ ↦
            C₁ ^ q.toReal *
              if k ≤ m₀ then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (γ * q.toReal))) else 0 := by
          ext k; dsimp [seq]; split_ifs
          · rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le,
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
              ← Real.rpow_mul two_pos.le, mul_assoc]
          · simp [ENNReal.zero_rpow_of_pos hqr]
        rw [hseq_eq, ENNReal.tsum_mul_left]
        exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hqr.le hC₁_lt.ne)
          (tsum_zpow_Iic_lt_top (mul_pos hγ hqr) m₀)).ne
    have hloc := h_all f ⟨hf_meas, hnorm_lt⟩
    have hK_int : IntegrableOn f K μ :=
      hloc.integrableOn_compact_subset (fun x hx ↦ hm₀Ω hx) hK_cpt
    have hK_lint : ∫⁻ x in K, ‖f x‖ₑ ∂μ < (∞ : ℝ≥0∞) :=
      hasFiniteIntegral_iff_eNorm.mp hK_int.hasFiniteIntegral
    have hK_inf : ∫⁻ x in K, ‖f x‖ₑ ∂μ = (∞ : ℝ≥0∞) := by
      refine top_unique ?_
      let I_neg : Set ℤ := {k : ℤ | k ≤ m₀}
      have hsub_u : ⋃ k : I_neg, herzShell E k.1 ⊆ K :=
        iUnion_subset fun k ↦ hsh_sub_K k.1 k.2
      have hdisj : Pairwise (Function.onFun Disjoint fun k : I_neg ↦ herzShell E k.1) :=
        fun j k hjk ↦ pairwiseDisjoint_herzShell trivial trivial (Subtype.coe_ne_coe.mpr hjk)
      have hterm_ge (k : I_neg) : c_sh ≤ ∫⁻ x in herzShell E k.1, ‖f x‖ₑ ∂μ := by
        calc c_sh
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-((k.1 : ℝ) * (n : ℝ)))) * μ (herzShell E k.1) := by
              rw [hsh_eq k.1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← Real.rpow_intCast, ← Real.rpow_add two_pos]
              push_cast; simp
          _ = ∫⁻ _ in herzShell E k.1, ENNReal.ofReal ((2 : ℝ) ^ (-((k.1 : ℝ) * (n : ℝ)))) ∂μ :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in herzShell E k.1, ‖f x‖ₑ ∂μ := by
              refine setLIntegral_mono_ae' (measurableSet_herzShell k.1) (.of_forall fun x hx ↦ ?_)
              have hxS : x ∈ S := by
                refine ⟨herzBall_mono k.2 (herzShell_subset_herzBall k.1 hx), fun hx0 ↦ ?_⟩
                rw [mem_herzShell_iff, hx0, dist_self] at hx
                linarith [hx.1, zpow_pos (a := (2 : ℝ)) two_pos (k.1 - 1)]
              rw [mem_herzShell_iff, dist_zero_right] at hx
              have hxpos : 0 < ‖x‖ := (zpow_pos two_pos (k.1 - 1)).trans_le hx.1
              simp only [f, Set.indicator_of_mem hxS, eNorm_smul, hu_enorm, mul_one,
                Real.eNorm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow_eq : (2 : ℝ) ^ (-((k.1 : ℝ) * (n : ℝ))) =
                  ((2 : ℝ) ^ (k.1 : ℤ)) ^ (-(n : ℝ)) := by
                rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, mul_neg]
              rw [hpow_eq]
              exact Real.rpow_le_rpow_of_nonpos hxpos hx.2.le (by simp)
      have hinf_sum : (∑' _ : I_neg, c_sh) = (∞ : ℝ≥0∞) := by
        let : Infinite I_neg := Infinite.of_injective
          (fun m : ℕ ↦ (⟨m₀ - m, sub_le_self m₀ (Int.natCast_nonneg m)⟩ : I_neg))
          fun a b hab ↦ by
            have hab' : m₀ - (a : ℤ) = m₀ - (b : ℤ) := congrArg Subtype.val hab
            exact Int.ofNat.inj (sub_right_inj.mp hab')
        exact ENNReal.tsum_const_eq_top_of_ne_zero hc_sh_pos.ne'
      calc (∞ : ℝ≥0∞)
        _ = ∑' _ : I_neg, c_sh := hinf_sum.symm
        _ ≤ ∑' k : I_neg, ∫⁻ x in herzShell E k.1, ‖f x‖ₑ ∂μ := tsum_le_tsum hterm_ge
        _ = ∫⁻ x in ⋃ k : I_neg, herzShell E k.1, ‖f x‖ₑ ∂μ :=
            (lintegral_iUnion (fun (k : I_neg) ↦ measurableSet_herzShell k.1) hdisj _).symm
        _ ≤ ∫⁻ x in K, ‖f x‖ₑ ∂μ := lintegral_mono_set hsub_u
    exact hK_lint.ne hK_inf
  · -- Case 2: `α = n * (1 - 1 / p)` and `1 < q ≤ ∞`
    let a (m : ℕ) : ℝ :=
      ((m + 2 : ℝ))⁻¹ * (2 : ℝ) ^ (-(((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ))
    let f : E → F := fun x ↦ ∑' m : ℕ, (herzShell E (m₀ - m)).indicator (fun _ ↦ a m • u) x
    have hdisj_nat : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ herzShell E (m₀ - m)) :=
      fun i j hij ↦ pairwiseDisjoint_herzShell trivial trivial (fun heq ↦ hij (by omega))
    have hf_partial (x : E) :
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
          (herzShell E (m₀ - m)).indicator (fun _ ↦ a m • u) x) atTop (𝓝 (f x)) := by
      by_cases hx : ∃ m : ℕ, x ∈ herzShell E (m₀ - m)
      · obtain ⟨m₁, hm₁⟩ := hx
        have hsingle : HasSum (fun m : ℕ ↦ (herzShell E (m₀ - m)).indicator (fun _ ↦ a m • u) x)
            (a m₁ • u) := by
          have hs := hasSum_single (f := fun m : ℕ ↦
            (herzShell E (m₀ - m)).indicator (fun _ ↦ a m • u) x) m₁ fun m hm ↦ by
            rw [Set.indicator_of_notMem]
            exact Set.disjoint_left.mp (hdisj_nat hm).symm hm₁
          simpa [Set.indicator_of_mem hm₁] using hs
        have hfeq : f x = a m₁ • u := hsingle.tsum_eq
        rw [hfeq]
        exact hsingle.tendsto_sum_nat
      · push Not at hx
        have hzero : ∀ m : ℕ, (herzShell E (m₀ - m)).indicator (fun _ ↦ a m • u) x = 0 :=
          fun m ↦ Set.indicator_of_notMem (hx m) _
        have hf0 : f x = 0 := by simp [f, hzero]
        rw [hf0]
        simp only [hzero, Finset.sum_const_zero]
        exact tendsto_const_nhds
    have hf_strong : StronglyMeasurable f :=
      stronglyMeasurable_of_tendsto atTop
        (fun N ↦ Finset.stronglyMeasurable_sum (Finset.range N) fun m _ ↦
          stronglyMeasurable_const.indicator (measurableSet_herzShell _))
        (tendsto_pi_nhds.mpr fun x ↦ by
          simpa only [Finset.sum_apply] using hf_partial x)
    have hf_meas : AEStronglyMeasurable f (μ.restrict Ω) := hf_strong.aestronglyMeasurable.restrict
    have hf_supp : ∀ x, x ∉ Ω → f x = 0 := fun x hxΩ ↦ by
      have hzero : ∀ m : ℕ, (herzShell E (m₀ - m)).indicator (fun _ ↦ a m • u) x = 0 := by
        intro m
        rw [Set.indicator_of_notMem]
        intro hxm
        exact hxΩ (hm₀Ω (hsh_sub_K (m₀ - m) (by omega) hxm))
      simp [f, hzero]
    have hf_ind : Ω.indicator f = f := Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxΩ; exact hx (hf_supp x hxΩ)
    have hf_on_shell (m : ℕ) :
        ∀ x ∈ herzShell E (m₀ - m), f x = a m • u := fun x hx ↦ by
      have hsingle : HasSum (fun j : ℕ ↦ (herzShell E (m₀ - j)).indicator (fun _ ↦ a j • u) x)
          (a m • u) := by
        have hs := hasSum_single (f := fun j : ℕ ↦
          (herzShell E (m₀ - j)).indicator (fun _ ↦ a j • u) x) m fun j hj ↦ by
          rw [Set.indicator_of_notMem]
          exact Set.disjoint_left.mp (hdisj_nat hj).symm hx
        simpa [Set.indicator_of_mem hx] using hs
      exact hsingle.tsum_eq
    have hf_off_shell (k : ℤ) (hk : m₀ < k) :
        ∀ x ∈ herzShell E k, f x = 0 := fun x hx ↦ by
      have hzero : ∀ m : ℕ, (herzShell E (m₀ - m)).indicator (fun _ ↦ a m • u) x = 0 := by
        intro m
        rw [Set.indicator_of_notMem]
        exact Set.disjoint_left.mp (pairwiseDisjoint_herzShell trivial trivial (by omega)) hx
      simp [f, hzero]
    have hf_shell_norm (m : ℕ) :
        ENNReal.ofReal ((2 : ℝ) ^ (((m₀ - (m : ℤ) : ℤ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E (m₀ - m))) =
          c_sh ^ (1 / p.toReal) * ENNReal.ofReal ((m + 2 : ℝ)⁻¹) := by
      have hcongr : f =ᵐ[μ.restrict (herzShell E (m₀ - m))] fun _ ↦ a m • u := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell _)] with x hx
        exact hf_on_shell m x hx
      have hne0 : μ.restrict (herzShell E (m₀ - m)) ≠ 0 := by
        intro h0m
        have h0s : μ (herzShell E (m₀ - m)) = 0 := by
          simpa using congrArg (fun ν : Measure E ↦ ν (herzShell E (m₀ - m))) h0m
        exact (hsh_pos (m₀ - m)).ne' h0s
      rw [eLpNorm_congr_ae hcongr, eLpNorm_const _ (zero_lt_one.trans_le hp).ne' hne0,
        Measure.restrict_apply_univ, eNorm_smul, hu_enorm, mul_one,
        Real.eNorm_of_nonneg (by dsimp [a]; positivity), hsh_eq (m₀ - m),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast,
        ← Real.rpow_mul two_pos.le]
      have hpow_eq : ENNReal.ofReal ((2 : ℝ) ^ (((m₀ - (m : ℤ) : ℤ) : ℝ) * α)) *
          (ENNReal.ofReal (a m) *
            ENNReal.ofReal ((2 : ℝ) ^ ((((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal)))) =
          ENNReal.ofReal ((m + 2 : ℝ)⁻¹) := by
        dsimp [a]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : ((m₀ - (m : ℤ) : ℤ) : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal)) +
            (-(((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) +
              (((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal)) = 0 := by
          push_cast; ring
        rw [hα_eq]
        calc (2 : ℝ) ^ (((m₀ - (m : ℤ) : ℤ) : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal))) *
              (((m + 2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ))) *
                (2 : ℝ) ^ ((((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal)))
          _ = (m + 2 : ℝ)⁻¹ * ((2 : ℝ) ^ (((m₀ - (m : ℤ) : ℤ) : ℝ) *
                ((n : ℝ) * (1 - 1 / p.toReal))) *
                ((2 : ℝ) ^ (-(((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ)) *
                  (2 : ℝ) ^ ((((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal)))) := by
              ring
          _ = (m + 2 : ℝ)⁻¹ * (2 : ℝ) ^ (0 : ℝ) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hexp]
          _ = (m + 2 : ℝ)⁻¹ := by simp
      calc ENNReal.ofReal ((2 : ℝ) ^ (((m₀ - (m : ℤ) : ℤ) : ℝ) * α)) *
            (ENNReal.ofReal (a m) *
              (ENNReal.ofReal ((2 : ℝ) ^
                ((((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal))) *
                c_sh ^ (1 / p.toReal)))
        _ = (ENNReal.ofReal ((2 : ℝ) ^ (((m₀ - (m : ℤ) : ℤ) : ℝ) * α)) *
              (ENNReal.ofReal (a m) *
                ENNReal.ofReal ((2 : ℝ) ^
                  ((((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) * (1 / p.toReal))))) *
              c_sh ^ (1 / p.toReal) := by ring
        _ = _ := by rw [hpow_eq, mul_comm]
    have hnorm_lt : eHomHerzNorm (μ.restrict Ω) α p q f < (∞ : ℝ≥0∞) := by
      rw [← eHomHerzNorm_indicator_eq_restrict μ α p q hΩ.measurableSet f, hf_ind,
        eHomHerzNorm_eq_eFamLpNorm]
      have hle_nat : eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E k))) ≤
          eFamLpNorm q (fun m : ℕ ↦ c_sh ^ (1 / p.toReal) * ENNReal.ofReal ((m + 2 : ℝ)⁻¹)) := by
        refine eFamLpNorm_support_subset_le (f := fun m : ℕ ↦ m₀ - m)
          (fun _ _ h ↦ Int.ofNat.inj (sub_right_inj.mp h)) (fun k hk ↦ ?_) (fun m ↦ ?_)
        · have hmk : m₀ < k := by
            by_contra hle; push Not at hle
            exact hk ⟨(m₀ - k).toNat, by dsimp; omega⟩
          have hcongr : f =ᵐ[μ.restrict (herzShell E k)] 0 := by
            filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
            exact hf_off_shell k hmk x hx
          simp [eLpNorm_congr_ae hcongr]
        · exact (hf_shell_norm m).le
      refine hle_nat.trans_lt ?_
      rw [eFamLpNorm_const_mul, ite_eq_right (zero_lt_one.trans_le hq).ne']
      refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc_sh_lt.ne) ?_
      rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
      · rw [eFamLpNorm_exponent_top]
        have hiSup : ⨆ m : ℕ, ENNReal.ofReal ((m + 2 : ℝ)⁻¹) ≤ 1 := by
          refine iSup_le fun m ↦ ENNReal.ofReal_le_one.mpr ?_
          exact inv_le_one_of_one_le₀ (by linarith)
        exact hiSup.trans_lt ENNReal.one_lt_top
      · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
        have hqr : 1 < q.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt
        rw [eFamLpNorm_eq_tsum hq0 hq_top]
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
        have hsum_r : Summable fun m : ℕ ↦ ((m + 2 : ℝ)⁻¹) ^ q.toReal := by
          have hs := (Real.summable_nat_rpow_inv (p := q.toReal)).mpr hqr
          have hs' : Summable fun m : ℕ ↦ (m : ℝ)⁻¹ ^ q.toReal := by
            simpa only [Real.inv_rpow (Nat.cast_nonneg _)] using hs
          simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ)⁻¹ ^ q.toReal) 2).mpr hs'
        have hsum_enn : (∑' m : ℕ, ENNReal.ofReal ((m + 2 : ℝ)⁻¹) ^ q.toReal) < (∞ : ℝ≥0∞) := by
          have hpow_eq (m : ℕ) : ENNReal.ofReal ((m + 2 : ℝ)⁻¹) ^ q.toReal =
              ENNReal.ofReal (((m + 2 : ℝ)⁻¹) ^ q.toReal) :=
            (ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (m + 2 : ℝ)⁻¹))
          simp_rw [hpow_eq]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_r]
          exact ENNReal.ofReal_lt_top
        exact hsum_enn.ne
    have hloc := h_all f ⟨hf_meas, hnorm_lt⟩
    have hK_int : IntegrableOn f K μ :=
      hloc.integrableOn_compact_subset (fun x hx ↦ hm₀Ω hx) hK_cpt
    have hK_lint : ∫⁻ x in K, ‖f x‖ₑ ∂μ < (∞ : ℝ≥0∞) :=
      hasFiniteIntegral_iff_eNorm.mp hK_int.hasFiniteIntegral
    have hK_inf : ∫⁻ x in K, ‖f x‖ₑ ∂μ = (∞ : ℝ≥0∞) := by
      refine top_unique ?_
      have hsub_u : ⋃ m : ℕ, herzShell E (m₀ - m) ⊆ K :=
        iUnion_subset fun m ↦ hsh_sub_K (m₀ - m) (by omega)
      have hterm_eq (m : ℕ) :
          ∫⁻ x in herzShell E (m₀ - m), ‖f x‖ₑ ∂μ = c_sh * ENNReal.ofReal ((m + 2 : ℝ)⁻¹) := by
        rw [setLIntegral_congr_fun (measurableSet_herzShell _) fun x hx ↦ by
          rw [hf_on_shell m x hx]]
        rw [setLIntegral_const, eNorm_smul, hu_enorm, mul_one,
          Real.eNorm_of_nonneg (by dsimp [a]; positivity), hsh_eq (m₀ - m)]
        have heq_m : ENNReal.ofReal (a m) * ENNReal.ofReal ((2 : ℝ) ^ ((m₀ - (m : ℤ)) * (n : ℤ))) =
            ENNReal.ofReal ((m + 2 : ℝ)⁻¹) := by
          dsimp [a]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hz2 : (2 : ℝ) ^ ((m₀ - (m : ℤ)) * (n : ℤ)) =
              (2 : ℝ) ^ (((m₀ - (m : ℤ)) * (n : ℤ) : ℤ) : ℝ) := by
            rw [← Real.rpow_intCast]
          rw [mul_assoc, hz2, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        rw [← heq_m]; ring
      have hsum_div : (∑' m : ℕ, ENNReal.ofReal ((m + 2 : ℝ)⁻¹)) = (∞ : ℝ≥0∞) := by
        by_contra hne
        let b : ℕ → ℝ≥0 := fun m ↦ ⟨(m + 2 : ℝ)⁻¹, by positivity⟩
        have hcoe : (fun m : ℕ ↦ (b m : ℝ≥0∞)) =
            fun m : ℕ ↦ ENNReal.ofReal ((m + 2 : ℝ)⁻¹) := by
          ext m; exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
        have hsum_nn : Summable b :=
          ENNReal.tsum_coe_ne_top_iff_summable.mp (by rw [hcoe]; exact hne)
        have hsum_r : Summable fun m : ℕ ↦ (m + 2 : ℝ)⁻¹ :=
          NNReal.summable_coe.mpr hsum_nn
        have hsum_nat : Summable fun m : ℕ ↦ (m : ℝ)⁻¹ :=
          (summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ)⁻¹) 2).mp
            (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hsum_r)
        exact Real.not_summable_natCast_inv hsum_nat
      calc (∞ : ℝ≥0∞)
        _ = c_sh * ∑' m : ℕ, ENNReal.ofReal ((m + 2 : ℝ)⁻¹) := by
            rw [hsum_div, ENNReal.mul_top hc_sh_pos.ne']
        _ = ∑' m : ℕ, c_sh * ENNReal.ofReal ((m + 2 : ℝ)⁻¹) := ENNReal.tsum_mul_left.symm
        _ = ∑' m : ℕ, ∫⁻ x in herzShell E (m₀ - m), ‖f x‖ₑ ∂μ :=
            tsum_congr fun m ↦ (hterm_eq m).symm
        _ = ∫⁻ x in ⋃ m : ℕ, herzShell E (m₀ - m), ‖f x‖ₑ ∂μ :=
            (lintegral_iUnion (fun m ↦ measurableSet_herzShell _) hdisj_nat _).symm
        _ ≤ ∫⁻ x in K, ‖f x‖ₑ ∂μ := lintegral_mono_set hsub_u
    exact hK_lint.ne hK_inf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Erratum witness in dimension `0` (`Subsingleton E`): when `E` is `Subsingleton`, every
homogeneous dyadic shell is empty so `eHomHerzNorm (μ.restrict Ω) α p q f = 0` for every `f`,
whence no finite constant `C : ℝ≥0` bounds `∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ C * eHomHerzNorm ...`
for any nonempty compact `K ⊆ Ω` and `Nontrivial F`. -/
theorem not_exists_setLIntegral_le_mul_eHomHerzNorm_of_subsingleton [Subsingleton E]
    [Nontrivial F] (Ω : Set E) (α : ℝ) (p q : ℝ≥0∞) :
    ¬ ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ K.Nonempty ∧ ∃ C : ℝ≥0,
      ∀ f : E → F, AEStronglyMeasurable f (μ.restrict Ω) →
        ∫⁻ x in K, ‖f x‖ₑ ∂μ ≤ C * eHomHerzNorm (μ.restrict Ω) α p q f := by
  rintro ⟨K, _, _, hKne, C, hC⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have hmeas : AEStronglyMeasurable (fun _ : E ↦ v₀) (μ.restrict Ω) :=
    aestronglyMeasurable_const
  have hle := hC (fun _ ↦ v₀) hmeas
  have hshell_empty (k : ℤ) : herzShell E k = ∅ := by
    ext x
    simp only [mem_herzShell_iff, dist_zero_right, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hle_x; rw [Subsingleton.elim x 0, norm_zero] at hle_x
    exact absurd hle_x (not_le_of_gt (zpow_pos two_pos _))
  have hnorm0 : eHomHerzNorm (μ.restrict Ω) α p q (fun _ ↦ v₀) = 0 := by
    rw [eHomHerzNorm_eq_eFamLpNorm]
    have hzero : (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (fun _ : E ↦ v₀) p ((μ.restrict Ω).restrict (herzShell E k))) = 0 := by
      ext k; simp [hshell_empty k]
    rw [hzero, eFamLpNorm_eq_eLpNorm_count, eLpNorm_zero]
  rw [hnorm0, mul_zero, nonpos_iff_eq_zero] at hle
  have hK_univ : K = univ := by
    ext y; simp only [mem_univ, iff_true]
    obtain ⟨z, hz⟩ := hKne
    rwa [Subsingleton.elim y z]
  rw [hK_univ, Measure.restrict_univ, lintegral_const, mul_eq_zero] at hle
  rcases hle with hv_zero | hμ_zero
  · exact hv₀ (eNorm_eq_zero.mp hv_zero)
  · exact (isOpen_univ.measure_pos μ univ_nonempty).ne' hμ_zero

/-- `[Nontrivial]` non-vacuity positive witness: on `ℝ` with Lebesgue measure, the indicator of
`(1, 2)` is a nontrivial function belonging to every homogeneous and inhomogeneous Herz space and
locally integrable on `ℝ`. -/
theorem exists_memHomHerz_and_locallyIntegrableOn_volume [Nontrivial F]
    (α : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q) :
    ∃ f : ℝ → F, (∃ x : ℝ, f x ≠ 0) ∧ MemHomHerz volume α p q f ∧
      MemInhomHerz volume α p q f ∧ LocallyIntegrableOn f Set.univ volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let f : ℝ → F := (Set.Ioo (1 : ℝ) 2).indicator fun _ ↦ v
  have hf_meas : AEStronglyMeasurable f volume :=
    (stronglyMeasurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  have hf_sub_shell : Set.Ioo (1 : ℝ) 2 ⊆ herzShell ℝ 1 := fun x hx ↦ by
    rw [mem_herzShell_iff, dist_zero_right, Real.norm_of_nonneg (by linarith [hx.1])]
    norm_num; exact ⟨hx.1.le, hx.2⟩
  have hnorm_hom : eHomHerzNorm volume α p q f < (∞ : ℝ≥0∞) := by
    rw [eHomHerzNorm_eq_eFamLpNorm]
    have hzero (k : ℤ) (hk : k ≠ 1) :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (volume.restrict (herzShell ℝ k)) =
          0 := by
      have hae : f =ᵐ[volume.restrict (herzShell ℝ k)] 0 := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
        have hx_not : x ∉ Set.Ioo (1 : ℝ) 2 := fun hx' ↦
          Set.disjoint_left.mp (pairwiseDisjoint_herzShell trivial trivial hk) hx (hf_sub_shell hx')
        simp [f, hx_not]
      simp [eLpNorm_congr_ae hae]
    have hle : eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (volume.restrict (herzShell ℝ k))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ α) *
          eLpNorm (fun _ : ℝ ↦ v) p (volume.restrict (herzShell ℝ 1)) := by
      have hsingle : (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm f p (volume.restrict (herzShell ℝ k))) =
          fun k : ℤ ↦ if k = 1 then ENNReal.ofReal ((2 : ℝ) ^ α) *
            eLpNorm f p (volume.restrict (herzShell ℝ 1)) else 0 := by
        ext k; split_ifs with hk
        · subst hk; simp
        · exact hzero k hk
      rw [hsingle]
      have hfam_single : eFamLpNorm q (fun k : ℤ ↦ if k = 1 then ENNReal.ofReal ((2 : ℝ) ^ α) *
            eLpNorm f p (volume.restrict (herzShell ℝ 1)) else 0) =
          ENNReal.ofReal ((2 : ℝ) ^ α) * eLpNorm f p (volume.restrict (herzShell ℝ 1)) := by
        rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
        · rw [eFamLpNorm_exponent_top]
          refine le_antisymm (iSup_le fun i ↦ by split_ifs <;> simp)
            (le_iSup_of_le (1 : ℤ) (by simp))
        · rw [eFamLpNorm_eq_tsum hq.ne' hq_top]
          have hpow_ite : (fun k : ℤ ↦ (if k = 1 then ENNReal.ofReal ((2 : ℝ) ^ α) *
                eLpNorm f p (volume.restrict (herzShell ℝ 1)) else 0) ^ q.toReal) =
              fun k : ℤ ↦ if k = 1 then (ENNReal.ofReal ((2 : ℝ) ^ α) *
                eLpNorm f p (volume.restrict (herzShell ℝ 1))) ^ q.toReal else 0 := by
            ext k; split_ifs
            · rfl
            · exact ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq.ne' hq_top)
          have hts : (∑' k : ℤ, if k = (1 : ℤ) then (ENNReal.ofReal ((2 : ℝ) ^ α) *
                eLpNorm f p (volume.restrict (herzShell ℝ 1))) ^ q.toReal else (0 : ℝ≥0∞)) =
              (ENNReal.ofReal ((2 : ℝ) ^ α) *
                eLpNorm f p (volume.restrict (herzShell ℝ 1))) ^ q.toReal :=
            tsum_ite_eq (1 : ℤ) (fun _ ↦ _)
          rw [hpow_ite, hts, ← ENNReal.rpow_mul,
            mul_one_div_cancel (ENNReal.toReal_pos hq.ne' hq_top).ne', ENNReal.rpow_one]
      rw [hfam_single]
      refine mul_le_mul_right (eLpNorm_mono_eNorm_ae hf_meas.restrict
        (.of_forall fun x ↦ eNorm_indicator_le_eNorm_self _ _)) _
    refine hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    let : Fact (volume (herzShell ℝ 1) < ∞) :=
      ⟨(measure_mono (herzShell_subset_herzBall 1)).trans_lt
        (by rw [herzBall_def]; exact measure_ball_lt_top)⟩
    exact (memLp_const v).eLpNorm_lt_top
  have hnorm_inhom : eInhomHerzNorm volume α p q f < (∞ : ℝ≥0∞) := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    have hball0 : eLpNorm f p (volume.restrict (herzBall ℝ 0)) = 0 := by
      refine eLpNorm_eq_zero_of_ae_zero ?_
      filter_upwards [ae_restrict_mem (measurableSet_herzBall 0)] with x hx
      rw [mem_herzBall_iff, zpow_zero, dist_zero_right] at hx
      have hx_not : x ∉ Set.Ioo (1 : ℝ) 2 := fun hx' ↦ by
        rw [Real.norm_eq_abs] at hx
        linarith [hx'.1, le_abs_self x, hx]
      simp [f, hx_not]
    have hzero (k : ℕ) (hk : k ≠ 0) :
        ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (volume.restrict (herzShell ℝ ((k : ℤ) + 1))) = 0 := by
      have hae : f =ᵐ[volume.restrict (herzShell ℝ ((k : ℤ) + 1))] 0 := by
        filter_upwards [ae_restrict_mem (measurableSet_herzShell _)] with x hx
        have hx_not : x ∉ Set.Ioo (1 : ℝ) 2 := fun hx' ↦
          Set.disjoint_left.mp (pairwiseDisjoint_herzShell trivial trivial (by omega))
            hx (hf_sub_shell hx')
        simp [f, hx_not]
      simp [eLpNorm_congr_ae hae]
    have hsingle : (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (volume.restrict (herzShell ℝ ((k : ℤ) + 1)))) =
        fun k : ℕ ↦ if k = 0 then ENNReal.ofReal ((2 : ℝ) ^ α) *
          eLpNorm f p (volume.restrict (herzShell ℝ 1)) else 0 := by
      ext k; split_ifs with hk
      · subst hk; simp
      · exact hzero k hk
    have hfam_single : eFamLpNorm q (fun k : ℕ ↦ if k = 0 then ENNReal.ofReal ((2 : ℝ) ^ α) *
          eLpNorm f p (volume.restrict (herzShell ℝ 1)) else 0) =
        ENNReal.ofReal ((2 : ℝ) ^ α) * eLpNorm f p (volume.restrict (herzShell ℝ 1)) := by
      rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
      · rw [eFamLpNorm_exponent_top]
        refine le_antisymm (iSup_le fun i ↦ by split_ifs <;> simp)
          (le_iSup_of_le 0 (by simp))
      · rw [eFamLpNorm_eq_tsum hq.ne' hq_top]
        have hpow_ite : (fun k : ℕ ↦ (if k = 0 then ENNReal.ofReal ((2 : ℝ) ^ α) *
              eLpNorm f p (volume.restrict (herzShell ℝ 1)) else 0) ^ q.toReal) =
            fun k : ℕ ↦ if k = 0 then (ENNReal.ofReal ((2 : ℝ) ^ α) *
              eLpNorm f p (volume.restrict (herzShell ℝ 1))) ^ q.toReal else 0 := by
          ext k; split_ifs
          · rfl
          · exact ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq.ne' hq_top)
        have hts : (∑' k : ℕ, if k = (0 : ℕ) then (ENNReal.ofReal ((2 : ℝ) ^ α) *
              eLpNorm f p (volume.restrict (herzShell ℝ 1))) ^ q.toReal else (0 : ℝ≥0∞)) =
            (ENNReal.ofReal ((2 : ℝ) ^ α) *
              eLpNorm f p (volume.restrict (herzShell ℝ 1))) ^ q.toReal :=
          tsum_ite_eq (0 : ℕ) (fun _ ↦ _)
        rw [hpow_ite, hts, ← ENNReal.rpow_mul,
          mul_one_div_cancel (ENNReal.toReal_pos hq.ne' hq_top).ne', ENNReal.rpow_one]
    rw [hball0, zero_add, hsingle, hfam_single]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    let : Fact (volume (herzShell ℝ 1) < ∞) :=
      ⟨(measure_mono (herzShell_subset_herzBall 1)).trans_lt
        (by rw [herzBall_def]; exact measure_ball_lt_top)⟩
    have hle_const : eLpNorm f p (volume.restrict (herzShell ℝ 1)) ≤
        eLpNorm (fun _ : ℝ ↦ v) p (volume.restrict (herzShell ℝ 1)) :=
      eLpNorm_mono_eNorm_ae hf_meas.restrict (.of_forall fun x ↦ eNorm_indicator_le_eNorm_self _ _)
    exact hle_const.trans_lt (memLp_const v).eLpNorm_lt_top
  refine ⟨f, ⟨3 / 2, by
      simp [f, Set.indicator_of_mem (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioo 1 2), hv]⟩,
    ⟨hf_meas, hnorm_hom⟩, ⟨hf_meas, hnorm_inhom⟩, ?_⟩
  exact MemInhomHerz.locallyIntegrableOn isOpen_univ hp hq (by simpa using ⟨hf_meas, hnorm_inhom⟩)

end GeneralNormed

end LocalIntegrability

end MeasureTheory
