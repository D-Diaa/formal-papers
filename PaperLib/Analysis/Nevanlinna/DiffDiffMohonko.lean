module

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Algebra.MvPolynomial.Basic

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Mohonko
import PaperLib.Analysis.Nevanlinna.SubnormalShift
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Group.Measure

/-!
# Mohon'ko Zero-Deficiency for Mixed Differential-Difference Polynomials

This module generalizes the Mohon'ko zero-deficiency theorem to arbitrary mixed
differential-difference polynomials
`P(z, h) = ∑_{d ∈ Ω.support} b_d(z) ∏_{r, j} h^{(j)}(z + c_r)^{d(r, j)}`
with meromorphic small-proximity coefficients `m(r, b_d) = S(r, f)` and arbitrary small meromorphic
targets `a` (`T(r, a) = S(r, f)`, `P(·, a) ≠ᶠ 0`, `T(r, P(·, a)) = S(r, f)`).

## Main declarations

* `ValueDistribution.evalDiffDiffPoly`, `ValueDistribution.evalDiffDiffPoly_def`,
  `ValueDistribution.evalDiffDiffPoly_zero`, `ValueDistribution.evalDiffDiffPoly_C`,
  `ValueDistribution.evalDiffDiffPoly_X`
* `ValueDistribution.meromorphic_evalDiffDiffPoly`
* `ValueDistribution.isSmallError_comp_add_of_subnormal`
* `ValueDistribution.isTranscendental_and_isSubnormal_sub_small`
* `ValueDistribution.proximity_sub_inv_isSmallError_of_evalDiffDiffPoly`
* `ValueDistribution.logCounting_sub_zero_sub_isSmallError_of_evalDiffDiffPoly`
-/

@[expose] public section

open Filter MeromorphicOn Metric Real Set Topology
open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Section 1: General Differential-Difference Polynomial Evaluator -/

section Evaluator

/-- Evaluate a general mixed differential-difference polynomial
`Ω : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)` with complex shifts `c : Fin ν → ℂ`
(using shift `0` at index `0 : Fin (ν + 1)` and `c r` at `Fin.succ r`) on the mixed shifted
derivatives `iteratedDeriv p.2.val h (z + Fin.cases 0 c p.1)` of `h : ℂ → ℂ`. -/
noncomputable def evalDiffDiffPoly {ν μ : ℕ}
    (Ω : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)) (c : Fin ν → ℂ)
    (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ d ∈ Ω.support, Ω.coeff d z *
    ∏ p : Fin (ν + 1) × Fin (μ + 1),
      iteratedDeriv p.2.val h (z + Fin.cases 0 c p.1) ^ d p

/-- Definitional unfolding of `ValueDistribution.evalDiffDiffPoly`. -/
theorem evalDiffDiffPoly_def {ν μ : ℕ}
    (Ω : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)) (c : Fin ν → ℂ)
    (h : ℂ → ℂ) (z : ℂ) :
    evalDiffDiffPoly Ω c h z =
      ∑ d ∈ Ω.support, Ω.coeff d z *
        ∏ p : Fin (ν + 1) × Fin (μ + 1),
          iteratedDeriv p.2.val h (z + Fin.cases 0 c p.1) ^ d p := rfl

@[simp]
theorem evalDiffDiffPoly_zero {ν μ : ℕ} (c : Fin ν → ℂ) (h : ℂ → ℂ) (z : ℂ) :
    evalDiffDiffPoly (0 : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)) c h z = 0 := by
  simp [evalDiffDiffPoly]

@[simp]
theorem evalDiffDiffPoly_C {ν μ : ℕ} (b : ℂ → ℂ) (c : Fin ν → ℂ) (h : ℂ → ℂ) (z : ℂ) :
    evalDiffDiffPoly (ν := ν) (μ := μ) (MvPolynomial.C b) c h z = b z := by
  classical
  by_cases hb : b = 0
  · subst hb; simp
  · rw [evalDiffDiffPoly_def, MvPolynomial.support_C, ite_eq_right hb, Finset.sum_singleton]; simp

@[simp]
theorem evalDiffDiffPoly_X {ν μ : ℕ} (p : Fin (ν + 1) × Fin (μ + 1)) (c : Fin ν → ℂ)
    (h : ℂ → ℂ) (z : ℂ) :
    evalDiffDiffPoly (MvPolynomial.X p) c h z =
      iteratedDeriv p.2.val h (z + Fin.cases 0 c p.1) := by
  rw [evalDiffDiffPoly_def, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp only [↓reduceIte, Pi.one_apply, one_mul]
  rw [Finset.prod_eq_single p (fun _ _ hap ↦ by simp [hap])
    (fun hm ↦ absurd (Finset.mem_univ p) hm)]
  simp

private lemma meromorphic_iteratedDeriv {h : ℂ → ℂ} (hh : Meromorphic h) (n : ℕ) :
    Meromorphic (iteratedDeriv n h) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hh
  | succ n ih => simpa [iteratedDeriv_succ] using ih.deriv

/-- If every active coefficient `Ω.coeff d` (`d ∈ Ω.support`) and `a` are meromorphic on `ℂ`, then
`evalDiffDiffPoly Ω c a` is meromorphic on `ℂ`. -/
theorem meromorphic_evalDiffDiffPoly {ν μ : ℕ}
    {Ω : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)} {c : Fin ν → ℂ} {a : ℂ → ℂ}
    (hcoeff : ∀ d ∈ Ω.support, Meromorphic (Ω.coeff d)) (ha_m : Meromorphic a) :
    Meromorphic (evalDiffDiffPoly Ω c a) := by
  have hterm : ∀ d ∈ Ω.support,
      Meromorphic (fun z ↦ Ω.coeff d z *
        ∏ p : Fin (ν + 1) × Fin (μ + 1),
          iteratedDeriv p.2.val a (z + Fin.cases 0 c p.1) ^ d p) := by
    intro d hd
    have hp : ∀ s : Finset (Fin (ν + 1) × Fin (μ + 1)),
        Meromorphic (fun z ↦ ∏ p ∈ s,
          iteratedDeriv p.2.val a (z + Fin.cases 0 c p.1) ^ d p) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simpa using Meromorphic.const (1 : ℂ)
      | insert p t hp_not ih =>
        simp_rw [Finset.prod_insert hp_not]
        have hbase_m : Meromorphic (fun z ↦ iteratedDeriv p.2.val a (z + Fin.cases 0 c p.1)) :=
          Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
            (meromorphic_iteratedDeriv ha_m p.2.val)
        have hpow_m : Meromorphic
            (fun z ↦ iteratedDeriv p.2.val a (z + Fin.cases 0 c p.1) ^ d p) :=
          fun z ↦ (hbase_m z).pow (d p)
        exact hpow_m.fun_mul ih
    exact (hcoeff d hd).fun_mul (hp Finset.univ)
  classical
  have hsum : ∀ s : Finset (Fin (ν + 1) × Fin (μ + 1) →₀ ℕ),
      (∀ d ∈ s, Meromorphic (fun z ↦ Ω.coeff d z *
        ∏ p : Fin (ν + 1) × Fin (μ + 1),
          iteratedDeriv p.2.val a (z + Fin.cases 0 c p.1) ^ d p)) →
      Meromorphic (fun z ↦ ∑ d ∈ s, Ω.coeff d z *
        ∏ p : Fin (ν + 1) × Fin (μ + 1),
          iteratedDeriv p.2.val a (z + Fin.cases 0 c p.1) ^ d p) := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simpa using Meromorphic.const (0 : ℂ)
    | insert d t hd_not ih =>
      intro hs
      simp_rw [Finset.sum_insert hd_not]
      exact (hs d (Finset.mem_insert_self d t)).fun_add
        (ih fun d' hd' ↦ hs d' (Finset.mem_insert_of_mem hd'))
  exact hsum Ω.support hterm

end Evaluator

/-! ### Section 2: Small-Function Subtraction and Shifted Proximity Invariance -/

section SmallFunctions

private lemma hasZeroUpperDensity_add_const {E : Set ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hE : HasZeroUpperDensity E) : HasZeroUpperDensity {r : ℝ | r + s ∈ E} := by
  rw [hasZeroUpperDensity_def] at hE ⊢
  have hcomp : Tendsto (fun R : ℝ ↦ (MeasureTheory.volume (E ∩ Icc 0 (R + s))).toReal / (R + s))
      atTop (𝓝 0) := hE.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hrat : Tendsto (fun R : ℝ ↦ (R + s) / R) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ ↦ 1 + s / R) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by
      dsimp only; rw [add_div, div_self hR.ne'])
  have htop : Tendsto (fun R : ℝ ↦ (MeasureTheory.volume (E ∩ Icc 0 (R + s))).toReal / R)
      atTop (𝓝 0) := by
    have hmul := hcomp.mul hrat; rw [zero_mul] at hmul
    exact hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by
      have hRs : 0 < R + s := by linarith
      dsimp only; field_simp [hR.ne', hRs.ne'])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ div_nonneg ENNReal.toReal_nonneg hR.le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  refine div_le_div_of_nonneg_right ?_ hR.le
  have hfin : MeasureTheory.volume (E ∩ Icc 0 (R + s)) ≠ ⊤ :=
    ((MeasureTheory.measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hsub : {r : ℝ | r + s ∈ E} ∩ Icc 0 R ⊆ (· + s) ⁻¹' (E ∩ Icc 0 (R + s)) :=
    fun r ⟨hrE, hr0, hrR⟩ ↦ ⟨hrE, by linarith, by linarith⟩
  have hmeas : MeasureTheory.volume ({r : ℝ | r + s ∈ E} ∩ Icc 0 R) ≤
      MeasureTheory.volume (E ∩ Icc 0 (R + s)) :=
    (MeasureTheory.measure_mono hsub).trans_eq
      (MeasureTheory.measure_preimage_add_right MeasureTheory.volume s (E ∩ Icc 0 (R + s)))
  exact ENNReal.toReal_mono hfin hmeas

/-- For a transcendental subnormal meromorphic function `f` and nonnegative radial shift `s ≥ 0`,
`IsSmallError f` is closed under translating the radius `r ↦ r + s`. -/
theorem isSmallError_comp_add_of_subnormal {f : ℂ → ℂ} {S : ℝ → ℝ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) {s : ℝ} (hs : 0 ≤ s)
    (hS : IsSmallError f S) : IsSmallError f (fun r ↦ S (r + s)) := by
  obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def f S).mp hS
  obtain ⟨E₂, hE₂, hbd₂⟩ := (isSmallError_def f _).mp
    (characteristic_shift_sub_isSmallError hf hsub hs)
  refine (isSmallError_def f _).mpr
    ⟨{r : ℝ | r + s ∈ E₁} ∪ E₂, hasZeroUpperDensity_union
      (hasZeroUpperDensity_add_const hs hE₁) hE₂, fun ε hε ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hbd₁ (ε / 2) (half_pos hε))
  filter_upwards [eventually_ge_atTop R₀, hbd₂ 1 zero_lt_one] with r hr hsh hrE
  have h1 : |S (r + s)| ≤ (ε / 2) * characteristic f ⊤ (r + s) :=
    hR₀ (r + s) (by linarith) fun h ↦ hrE (Or.inl h)
  have h2 : characteristic f ⊤ (r + s) - characteristic f ⊤ r ≤ 1 * characteristic f ⊤ r :=
    (le_abs_self _).trans (hsh fun h ↦ hrE (Or.inr h))
  nlinarith

private lemma eventually_exists_notMem_Icc_half {E : Set ℝ} (hE : HasZeroUpperDensity E) :
    ∀ᶠ r : ℝ in atTop, ∃ t ∈ Icc (r / 2) r, t ∉ E := by
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp ((hasZeroUpperDensity_def E).mp hE))
    (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (max R₁ 1)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right R₁ 1).trans hr)
  by_contra! hall
  have hmeas : ENNReal.ofReal (r / 2) ≤ MeasureTheory.volume (E ∩ Icc 0 r) := by
    have h1 : MeasureTheory.volume (Icc (r / 2) r) ≤ MeasureTheory.volume (E ∩ Icc 0 r) :=
      MeasureTheory.measure_mono fun t ht ↦ ⟨hall t ht, by linarith [ht.1], ht.2⟩
    rwa [Real.volume_Icc, show r - r / 2 = r / 2 by ring] at h1
  have hfin : MeasureTheory.volume (E ∩ Icc 0 r) ≠ ⊤ :=
    ((MeasureTheory.measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hto := ENNReal.toReal_mono hfin hmeas
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  have hd := hR₁ r ((le_max_left R₁ 1).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hr_pos.le)] at hd
  have hlt := (div_lt_iff₀ hr_pos).mp hd
  linarith

private lemma isTranscendental_of_characteristic_half_le {f g : ℂ → ℂ}
    (hf : IsTranscendental f) (hg_m : Meromorphic g)
    (hlo : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ (r / 2) / 2 ≤ characteristic g ⊤ r) :
    IsTranscendental g := by
  obtain ⟨R_pos, hR_pos⟩ := eventually_atTop.mp ((isTranscendental_def f).mp hf).2.1
  have hf_half_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ (r / 2) :=
    (eventually_ge_atTop (2 * R_pos)).mono fun r hr ↦ hR_pos (r / 2) (by linarith)
  refine (isTranscendental_def g).mpr ⟨hg_m,
    by filter_upwards [hlo, hf_half_pos] with r h1 hpos; linarith, ?_⟩
  have htend : Tendsto (fun r : ℝ ↦ r / 2) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hlim_half : Tendsto (fun r : ℝ ↦ 4 * (log (r / 2) / characteristic f ⊤ (r / 2)) +
      2 * log 2 / characteristic f ⊤ (r / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ 4 * (log (r / 2) / characteristic f ⊤ (r / 2)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (((isTranscendental_def f).mp hf).2.2.comp htend).const_mul 4
    have h2 : Tendsto (fun r : ℝ ↦ 2 * log 2 / characteristic f ⊤ (r / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hf.tendsto_characteristic_top_atTop.comp htend)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_half
    (by filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, hf_half_pos] with r hr1 h1 hpos
        exact div_nonneg (log_nonneg hr1) (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlo, hf_half_pos] with r hr2 h1 hpos
  have hlog_eq : log r = log (r / 2) + log 2 := by
    rw [← log_mul (by positivity) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
  calc log r / characteristic g ⊤ r
      ≤ log r / (characteristic f ⊤ (r / 2) / 2) :=
        div_le_div_of_nonneg_left (log_nonneg (by linarith)) (by linarith) h1
    _ ≤ 4 * (log (r / 2) / characteristic f ⊤ (r / 2)) +
        2 * log 2 / characteristic f ⊤ (r / 2) := by
        rw [hlog_eq]
        have heq : (log (r / 2) + log 2) / (characteristic f ⊤ (r / 2) / 2) =
            2 * (log (r / 2) / characteristic f ⊤ (r / 2)) +
              2 * log 2 / characteristic f ⊤ (r / 2) := by field_simp [hpos.ne']
        rw [heq]
        have hnn : 0 ≤ log (r / 2) / characteristic f ⊤ (r / 2) :=
          div_nonneg (log_nonneg (by linarith)) hpos.le
        linarith

private lemma isSubnormal_of_characteristic_le_two_mul {f g : ℂ → ℂ}
    (hsub : IsSubnormal f) (hg_m : Meromorphic g)
    (hup : ∀ᶠ r : ℝ in atTop, characteristic g ⊤ r ≤ 2 * characteristic f ⊤ (2 * r)) :
    IsSubnormal g := by
  let _ := hg_m
  rw [isSubnormal_def] at hsub ⊢
  have htend : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hlim_two : Tendsto (fun r : ℝ ↦
      2 * (posLog (characteristic f ⊤ (2 * r)) / (2 * r)) + log 2 / r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ 2 * (posLog (characteristic f ⊤ (2 * r)) / (2 * r)))
        atTop (𝓝 0) := by simpa [Function.comp_def] using (hsub.comp htend).const_mul 2
    simpa using h1.add (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_two
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ div_nonneg posLog_nonneg hr.le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hup] with r hr1 h1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hnn : 0 ≤ characteristic g ⊤ r := characteristic_nonneg hr1
  have hpl : posLog (characteristic g ⊤ r) ≤
      posLog (characteristic f ⊤ (2 * r)) + log 2 := by
    have h2 := (posLog_le_posLog (by linarith) h1).trans posLog_mul
    rw [posLog_eq_log (x := (2 : ℝ)) (by rw [abs_of_nonneg zero_le_two]; exact one_le_two)] at h2
    linarith
  calc posLog (characteristic g ⊤ r) / r
      ≤ (posLog (characteristic f ⊤ (2 * r)) + log 2) / r :=
        div_le_div_of_nonneg_right hpl hr_pos.le
    _ = 2 * (posLog (characteristic f ⊤ (2 * r)) / (2 * r)) + log 2 / r := by
        field_simp [hr_pos.ne']

/-- Subtracting a meromorphic small function `a` (`T(r, a) = S(r, f)`) from a transcendental
subnormal meromorphic function `f` preserves `IsTranscendental`, `IsSubnormal`, and the small-error
class `IsSmallError`, with `T(r, f - a) - T(r, f) = S(r, f)`. -/
theorem isTranscendental_and_isSubnormal_sub_small {f a : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (ha_m : Meromorphic a)
    (ha_small : IsSmallError f (characteristic a ⊤)) :
    IsSmallError f (fun r ↦ characteristic (f - a) ⊤ r - characteristic f ⊤ r) ∧
      IsTranscendental (f - a) ∧ IsSubnormal (f - a) ∧
      ∀ S : ℝ → ℝ, IsSmallError (f - a) S ↔ IsSmallError f S := by
  have hg_m : Meromorphic (f - a) := hf.meromorphic.fun_sub ha_m
  have hdiff_le : ∀ r ≥ 1, |characteristic (f - a) ⊤ r - characteristic f ⊤ r| ≤
      characteristic a ⊤ r + 2 * log 2 := fun r hr1 ↦ by
    have hneg_le : characteristic (-a) ⊤ r ≤ characteristic a ⊤ r + log 2 := by
      rw [show -a = (fun _ ↦ (-1 : ℂ)) * a from funext fun z ↦ by simp]
      have h1 := characteristic_mul_top_le_add (Meromorphic.const (-1 : ℂ)) ha_m hr1
      have hc0 : characteristic (fun _ : ℂ ↦ (-1 : ℂ)) ⊤ r = 0 := by simp
      rw [hc0, zero_add] at h1
      linarith [log_nonneg one_le_two]
    have hup : characteristic (f - a) ⊤ r ≤
        characteristic f ⊤ r + characteristic (-a) ⊤ r + log 2 := by
      rw [sub_eq_add_neg]; exact characteristic_add_top_le hf.meromorphic ha_m.neg hr1
    have hlo : characteristic f ⊤ r ≤
        characteristic (f - a) ⊤ r + characteristic a ⊤ r + log 2 := by
      conv_lhs => rw [show f = f - a + a from funext fun z ↦ (sub_add_cancel _ _).symm]
      exact characteristic_add_top_le hg_m ha_m hr1
    rw [abs_le]
    exact ⟨by linarith [log_nonneg one_le_two], by linarith⟩
  have hS : IsSmallError f (fun r ↦ characteristic (f - a) ⊤ r - characteristic f ⊤ r) :=
    IsSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦
        (hdiff_le r hr1).trans (le_abs_self _))
      (ha_small.add (IsSmallError.of_const hf (2 * log 2)))
  obtain ⟨E, hE, hbd_raw⟩ := (isSmallError_def f _).mp hS
  have hbd : ∀ᶠ r : ℝ in atTop, r ∉ E →
      characteristic f ⊤ r / 2 ≤ characteristic (f - a) ⊤ r ∧
        characteristic (f - a) ⊤ r ≤ 2 * characteristic f ⊤ r := by
    filter_upwards [hbd_raw (1 / 2) (by norm_num)] with r hr hrE
    have := abs_le.mp (hr hrE); exact ⟨by linarith, by linarith⟩
  obtain ⟨R_bd, hR_bd⟩ := eventually_atTop.mp hbd
  obtain ⟨R_E, hR_E⟩ := eventually_atTop.mp (eventually_exists_notMem_Icc_half hE)
  have hg_lo_half : ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ (r / 2) / 2 ≤ characteristic (f - a) ⊤ r := by
    filter_upwards [eventually_ge_atTop (max (max (2 * R_bd) R_E) 2)] with r hr
    obtain ⟨t, htIcc, htE⟩ := hR_E r ((le_max_right _ _).trans ((le_max_left _ 2).trans hr))
    have ht_pos : 0 < t := by linarith [le_max_right (max (2 * R_bd) R_E) 2, htIcc.1]
    have hr2_pos : 0 < r / 2 := by linarith [le_max_right (max (2 * R_bd) R_E) 2]
    have ht_R : R_bd ≤ t := by
      have : 2 * R_bd ≤ r := (le_max_left _ _).trans ((le_max_left _ 2).trans hr)
      linarith [htIcc.1]
    have h1 := (hR_bd t ht_R htE).1
    have hmf := characteristic_monotoneOn hf.meromorphic (mem_Ioi.mpr hr2_pos)
      (mem_Ioi.mpr ht_pos) htIcc.1
    have hmg := characteristic_monotoneOn hg_m (mem_Ioi.mpr ht_pos)
      (mem_Ioi.mpr (by linarith [htIcc.2])) htIcc.2
    linarith
  have hg_up_two : ∀ᶠ r : ℝ in atTop,
      characteristic (f - a) ⊤ r ≤ 2 * characteristic f ⊤ (2 * r) := by
    filter_upwards [eventually_ge_atTop (max (max R_bd R_E) 1)] with r hr
    have hr1 : 1 ≤ r := (le_max_right _ 1).trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have h2r_RE : R_E ≤ 2 * r := by
      have : R_E ≤ r := (le_max_right R_bd R_E).trans ((le_max_left _ 1).trans hr)
      linarith
    obtain ⟨t, htIcc, htE⟩ := hR_E (2 * r) h2r_RE
    have hr_le_t : r ≤ t := by linarith [htIcc.1]
    have ht_R : R_bd ≤ t :=
      (((le_max_left R_bd R_E).trans ((le_max_left _ 1).trans hr)).trans hr_le_t)
    have h2 := (hR_bd t ht_R htE).2
    have hmg := characteristic_monotoneOn hg_m (mem_Ioi.mpr hr_pos)
      (mem_Ioi.mpr (hr_pos.trans_le hr_le_t)) hr_le_t
    have hmf := characteristic_monotoneOn hf.meromorphic
      (mem_Ioi.mpr (hr_pos.trans_le hr_le_t)) (mem_Ioi.mpr (by linarith)) htIcc.2
    linarith
  refine ⟨hS, isTranscendental_of_characteristic_half_le hf hg_m hg_lo_half,
    isSubnormal_of_characteristic_le_two_mul hsub hg_m hg_up_two,
    fun S ↦ ⟨fun hSg ↦ ?_, fun hSf ↦ ?_⟩⟩
  · obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def _ S).mp hSg
    refine (isSmallError_def f S).mpr ⟨E₁ ∪ E, hasZeroUpperDensity_union hE₁ hE, fun ε hε ↦ ?_⟩
    filter_upwards [hbd₁ (ε / 2) (half_pos hε), hbd] with r hr₁ hr₂ hrE
    have h1 := hr₁ fun h ↦ hrE (Or.inl h)
    have h2 := (hr₂ fun h ↦ hrE (Or.inr h)).2
    nlinarith
  · obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def f S).mp hSf
    refine (isSmallError_def _ S).mpr ⟨E₁ ∪ E, hasZeroUpperDensity_union hE₁ hE, fun ε hε ↦ ?_⟩
    filter_upwards [hbd₁ (ε / 2) (half_pos hε), hbd] with r hr₁ hr₂ hrE
    have h1 := hr₁ fun h ↦ hrE (Or.inl h)
    have h2 := (hr₂ fun h ↦ hrE (Or.inr h)).1
    nlinarith

private lemma eventually_codiscrete_comp_add {P : ℂ → Prop} (w : ℂ)
    (h : ∀ᶠ u in codiscrete ℂ, P u) : ∀ᶠ z in codiscrete ℂ, P (z + w) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ u in 𝓝[≠] (z + w), P u := h (z + w)
  change ∀ᶠ u in 𝓝[≠] z, P (u + w)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  filter_upwards [(continuousAt_id.add continuousAt_const).preimage_mem_nhds hmem] with u hu hne
  exact hu (by simpa using hne)

private lemma characteristic_iteratedDeriv_isSmallError {f a : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (ha_m : Meromorphic a)
    (ha_small : IsSmallError f (characteristic a ⊤)) (q : ℕ) :
    IsSmallError f (characteristic (iteratedDeriv q a) ⊤) := by
  induction q with
  | zero => simpa [iteratedDeriv_zero] using ha_small
  | succ q ih =>
    have hmq := meromorphic_iteratedDeriv ha_m q
    obtain ⟨C, _, hgg⟩ := proximity_deriv_div_le hmq
    have hshift : IsSmallError f (fun r ↦ characteristic (iteratedDeriv q a) ⊤ (r + 1)) :=
      isSmallError_comp_add_of_subnormal hf hsub zero_le_one ih
    have hlog : IsSmallError f (fun r ↦ C + 2 * log (r + 1)) :=
      (IsSmallError.of_const hf C).add <| IsSmallError.of_isBigO_log hf <| by
        refine Asymptotics.IsBigO.of_bound 4 ?_
        filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
        have hlog1 : 1 ≤ log r := by simpa [log_exp] using log_le_log (exp_pos 1) hr
        have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans hr
        rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (log_nonneg (by linarith))),
          Real.norm_of_nonneg (zero_le_one.trans hlog1)]
        have hle2 : log (r + 1) ≤ log (2 * r) := log_le_log (by linarith) (by linarith)
        rw [log_mul two_ne_zero (by linarith)] at hle2
        have hlog2 : log 2 ≤ 1 := (log_le_sub_one_of_pos two_pos).trans (by norm_num)
        linarith
    refine IsSmallError.of_abs_le ?_
      (((ih.const_mul 2).add (hshift.const_mul 2)).add hlog)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [abs_of_nonneg (characteristic_nonneg hr1), iteratedDeriv_succ]
    have h1 := characteristic_deriv_le_two_mul_add_proximity hmq hr1
    have h2 := hgg hr1 (by linarith : r < r + 1)
    rw [show r + 1 - r = 1 by ring, div_one,
      posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; linarith)] at h2
    have hpl_le : posLog (characteristic (iteratedDeriv q a) ⊤ (r + 1)) ≤
        characteristic (iteratedDeriv q a) ⊤ (r + 1) :=
      (posLog_le_abs _).trans_eq (abs_of_nonneg (characteristic_nonneg (by linarith)))
    exact (by linarith : characteristic (deriv (iteratedDeriv q a)) ⊤ r ≤
      2 * characteristic (iteratedDeriv q a) ⊤ r +
        2 * characteristic (iteratedDeriv q a) ⊤ (r + 1) + (C + 2 * log (r + 1))).trans
      (le_abs_self _)

private lemma proximity_shift_div_le_characteristic_bound {h : ℂ → ℂ} (hh_m : Meromorphic h)
    (w : ℂ) {r : ℝ} (hr : max 1 (2 * (‖w‖ + 1) + 1) ≤ r) :
    let L : ℝ := ‖w‖ + 1
    let K := max |log ‖h 0‖| |log ‖meromorphicTrailingCoeffAt h 0‖|
    proximity (fun z ↦ h (z + w) / h z) ⊤ r ≤
      2 * ‖w‖ * (2 * characteristic h ⊤ (r + (L + 1)) + K) +
        (2 * (L + 1 + ‖w‖) / L) *
          (characteristic h ⊤ (r + (2 * L + 1)) +
            (characteristic h ⊤ (r + (2 * L + 1)) + K)) := by
  intro L K
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_2L : 2 * L + 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_no_divisor_on_sphere hh_m
    (by linarith : 0 < r + L) (by linarith : r + L < r + L + 1)
  have hR_gt : r + L < R := hR_Ioo.1
  have hR_lt : R < r + L + 1 := hR_Ioo.2
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hbase := proximity_shift_div_le hh_m hr_pos (by dsimp [L] at hR_gt; linarith) hR_sph
  have hprox_top : proximity h ⊤ R ≤ characteristic h ⊤ (r + (L + 1)) := by
    have hN : 0 ≤ logCounting h ⊤ R := logCounting_nonneg hR1
    have hm : proximity h ⊤ R ≤ characteristic h ⊤ R := by
      change proximity h ⊤ R ≤ proximity h ⊤ R + logCounting h ⊤ R; linarith
    exact hm.trans (characteristic_monotoneOn hh_m (mem_Ioi.mpr hR_pos)
      (mem_Ioi.mpr (by linarith)) (by linarith))
  have hprox_zero : proximity h 0 R ≤ characteristic h ⊤ (r + (L + 1)) + K := by
    have hN : 0 ≤ logCounting h⁻¹ ⊤ R := logCounting_nonneg hR1
    have hinv : characteristic h⁻¹ ⊤ R ≤ characteristic h ⊤ R + K := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hh_m (R := R))).1]
    rw [← proximity_inv]
    have hm : proximity h⁻¹ ⊤ R ≤ characteristic h⁻¹ ⊤ R := by
      change proximity h⁻¹ ⊤ R ≤ proximity h⁻¹ ⊤ R + logCounting h⁻¹ ⊤ R; linarith
    have hmono := characteristic_monotoneOn hh_m (mem_Ioi.mpr hR_pos)
      (mem_Ioi.mpr (by linarith)) (by linarith : R ≤ r + (L + 1))
    linarith
  have hterm1 : (2 * ‖w‖ / (R - r - ‖w‖)) * (proximity h ⊤ R + proximity h 0 R) ≤
      (2 * ‖w‖) * (2 * characteristic h ⊤ (r + (L + 1)) + K) :=
    mul_le_mul (div_le_self (by positivity) (by dsimp [L] at hR_gt; linarith)) (by linarith)
      (add_nonneg (proximity_nonneg (f := h) (a := ⊤) R)
        (proximity_nonneg (f := h) (a := 0) R)) (by positivity)
  have hn_top : unintegratedCounting h R ≤
      ((R + L) / L) * characteristic h ⊤ (r + (2 * L + 1)) := by
    have h1 := unintegratedCounting_le_mul_logCounting_sub h hR_pos (by linarith : R < R + L)
    rw [add_sub_cancel_left] at h1
    have hN0 : 0 ≤ logCounting h ⊤ R := logCounting_nonneg hR1
    have hN_le : logCounting h ⊤ (R + L) ≤ characteristic h ⊤ (r + (2 * L + 1)) := by
      have hm : 0 ≤ proximity h ⊤ (r + (2 * L + 1)) := proximity_nonneg _
      have hmono : logCounting h ⊤ (R + L) ≤ logCounting h ⊤ (r + (2 * L + 1)) :=
        logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
          (mem_Ioi.mpr (by linarith)) (by linarith : R + L ≤ r + (2 * L + 1))
      change logCounting h ⊤ (R + L) ≤
        proximity h ⊤ (r + (2 * L + 1)) + logCounting h ⊤ (r + (2 * L + 1))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hn_zero : unintegratedCounting h⁻¹ R ≤
      ((R + L) / L) * (characteristic h ⊤ (r + (2 * L + 1)) + K) := by
    have h1 := unintegratedCounting_le_mul_logCounting_sub h⁻¹ hR_pos (by linarith : R < R + L)
    rw [add_sub_cancel_left] at h1
    have hN0 : 0 ≤ logCounting h⁻¹ ⊤ R := logCounting_nonneg hR1
    have hN_le : logCounting h⁻¹ ⊤ (R + L) ≤ characteristic h ⊤ (r + (2 * L + 1)) + K := by
      have hm : 0 ≤ proximity h⁻¹ ⊤ (r + (2 * L + 1)) := proximity_nonneg _
      have hmono : logCounting h⁻¹ ⊤ (R + L) ≤ logCounting h⁻¹ ⊤ (r + (2 * L + 1)) :=
        logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
          (mem_Ioi.mpr (by linarith)) (by linarith : R + L ≤ r + (2 * L + 1))
      have hinv : characteristic h⁻¹ ⊤ (r + (2 * L + 1)) ≤
          characteristic h ⊤ (r + (2 * L + 1)) + K := by
        linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hh_m
          (R := r + (2 * L + 1)))).1]
      have hNT : logCounting h⁻¹ ⊤ (r + (2 * L + 1)) ≤
          characteristic h⁻¹ ⊤ (r + (2 * L + 1)) := by
        change logCounting h⁻¹ ⊤ _ ≤ proximity h⁻¹ ⊤ _ + logCounting h⁻¹ ⊤ _; linarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcoeff2 : ((R - r + ‖w‖) / r) * ((R + L) / L) ≤ 2 * (L + 1 + ‖w‖) / L := by
    have hfrac1 : (R + L) / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith
    have hnum_le : R - r + ‖w‖ ≤ L + 1 + ‖w‖ := by linarith
    rw [show ((R - r + ‖w‖) / r) * ((R + L) / L) =
      ((R + L) / r) * ((R - r + ‖w‖) / L) by field_simp [hr_pos.ne', hL_pos.ne']]
    exact (mul_le_mul hfrac1 (div_le_div_of_nonneg_right hnum_le hL_pos.le)
      (div_nonneg (by linarith [norm_nonneg w]) hL_pos.le) zero_le_two).trans_eq (by ring)
  have hT_nn : 0 ≤ characteristic h ⊤ (r + (2 * L + 1)) +
      (characteristic h ⊤ (r + (2 * L + 1)) + K) := by
    have h1 : 0 ≤ characteristic h ⊤ (r + (2 * L + 1)) := characteristic_nonneg (by linarith)
    have h2 : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
    linarith
  have hterm2 : ((R - r + ‖w‖) / r) * (unintegratedCounting h R + unintegratedCounting h⁻¹ R) ≤
      (2 * (L + 1 + ‖w‖) / L) *
        (characteristic h ⊤ (r + (2 * L + 1)) +
          (characteristic h ⊤ (r + (2 * L + 1)) + K)) := by
    calc ((R - r + ‖w‖) / r) * (unintegratedCounting h R + unintegratedCounting h⁻¹ R)
        ≤ ((R - r + ‖w‖) / r) * (((R + L) / L) *
            (characteristic h ⊤ (r + (2 * L + 1)) +
              (characteristic h ⊤ (r + (2 * L + 1)) + K))) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (by linarith [norm_nonneg w]) hr_pos.le)
      _ = (((R - r + ‖w‖) / r) * ((R + L) / L)) *
            (characteristic h ⊤ (r + (2 * L + 1)) +
              (characteristic h ⊤ (r + (2 * L + 1)) + K)) := by ring
      _ ≤ (2 * (L + 1 + ‖w‖) / L) *
            (characteristic h ⊤ (r + (2 * L + 1)) +
              (characteristic h ⊤ (r + (2 * L + 1)) + K)) :=
          mul_le_mul_of_nonneg_right hcoeff2 hT_nn
  linarith

private lemma proximity_shift_isSmallError {f h : ℂ → ℂ}
    (hf : IsTranscendental f) (hsub : IsSubnormal f) (hh_m : Meromorphic h)
    (hh_small : IsSmallError f (characteristic h ⊤)) (w : ℂ) :
    IsSmallError f (proximity (fun z ↦ h (z + w)) ⊤) := by
  by_cases hzero : h =ᶠ[codiscrete ℂ] 0
  · have hsh0 : (fun z ↦ h (z + w)) =ᶠ[codiscrete ℂ] 0 :=
      eventually_codiscrete_comp_add w hzero
    refine (IsSmallError.zero f).congr_eventually ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [proximity_congr_codiscrete hsh0 (by linarith), proximity_top]
    simp [circleAverage_const]
  · have hntop : ∀ u : ℂ, meromorphicOrderAt h u ≠ ⊤ := fun u hu ↦
      hzero ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hh_m).mp ⟨u, hu⟩)
    have hh_nz : ∀ᶠ z in codiscrete ℂ, h z ≠ 0 :=
      hh_m.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u
    set L : ℝ := ‖w‖ + 1
    have hL_pos : 0 < L := by dsimp [L]; positivity
    set K := max |log ‖h 0‖| |log ‖meromorphicTrailingCoeffAt h 0‖|
    have hS1 := isSmallError_comp_add_of_subnormal hf hsub (s := L + 1) (by linarith) hh_small
    have hS2 := isSmallError_comp_add_of_subnormal hf hsub (s := 2 * L + 1) (by linarith) hh_small
    have hm_div : IsSmallError f (proximity (fun z ↦ h (z + w) / h z) ⊤) :=
      IsSmallError.of_abs_le ((eventually_ge_atTop (max 1 (2 * L + 1))).mono fun r hr ↦ by
        rw [abs_of_nonneg (proximity_nonneg r)]
        exact (proximity_shift_div_le_characteristic_bound hh_m w hr).trans (le_abs_self _))
        ((((hS1.const_mul 2).add (IsSmallError.of_const hf K)).const_mul (2 * ‖w‖)).add
          ((hS2.add (hS2.add (IsSmallError.of_const hf K))).const_mul (2 * (L + 1 + ‖w‖) / L)))
    have hmh : IsSmallError f (proximity h ⊤) :=
      IsSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ by
        rw [abs_of_nonneg (proximity_nonneg r), abs_of_nonneg (characteristic_nonneg hr1)]
        have hN : 0 ≤ logCounting h ⊤ r := logCounting_nonneg hr1
        change proximity h ⊤ r ≤ proximity h ⊤ r + logCounting h ⊤ r; linarith) hh_small
    refine IsSmallError.of_abs_le ?_ (hm_div.add hmh)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    rw [abs_of_nonneg (proximity_nonneg r)]
    have hfac : (fun z ↦ h (z + w)) =ᶠ[codiscrete ℂ] (fun z ↦ h (z + w) / h z) * h :=
      hh_nz.mono fun _ hz ↦ by simp [Pi.mul_apply, div_mul_cancel₀ _ hz]
    have hmul : proximity (fun z ↦ h (z + w)) ⊤ r ≤
        proximity (fun z ↦ h (z + w) / h z) ⊤ r + proximity h ⊤ r := by
      rw [proximity_congr_codiscrete hfac (by linarith)]
      exact proximity_mul_top_le
        ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hh_m).div hh_m) hh_m r
    exact hmul.trans (le_abs_self _)

private lemma isTranscendental_comp_add {g : ℂ → ℂ} (hg_tr : IsTranscendental g)
    (hg_sub : IsSubnormal g) (w : ℂ) : IsTranscendental (fun z ↦ g (z + w)) := by
  let gs : ℂ → ℂ := fun z ↦ g (z + w)
  have hgs_m : Meromorphic gs :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hg_tr.meromorphic
  obtain ⟨E_s, hE_s, hbd_s⟩ := (isSmallError_def g _).mp
    (characteristic_shift_sub_isSmallError_complex hg_tr hg_sub w)
  obtain ⟨R_s, hR_s⟩ := eventually_atTop.mp (hbd_s (1 / 2) (by norm_num))
  obtain ⟨R_E, hR_E⟩ := eventually_atTop.mp (eventually_exists_notMem_Icc_half hE_s)
  refine isTranscendental_of_characteristic_half_le hg_tr hgs_m ?_
  filter_upwards [eventually_ge_atTop (max (max (2 * R_s) R_E) 2)] with r hr
  obtain ⟨t, htIcc, htE⟩ := hR_E r ((le_max_right _ _).trans ((le_max_left _ 2).trans hr))
  have ht_pos : 0 < t := by linarith [le_max_right (max (2 * R_s) R_E) 2, htIcc.1]
  have hr2_pos : 0 < r / 2 := by linarith [le_max_right (max (2 * R_s) R_E) 2]
  have ht_R : R_s ≤ t := by
    have : 2 * R_s ≤ r := (le_max_left _ _).trans ((le_max_left _ 2).trans hr)
    linarith [htIcc.1]
  have h1 := (abs_le.mp (hR_s t ht_R htE)).1
  have hm1 := characteristic_monotoneOn hg_tr.meromorphic (mem_Ioi.mpr hr2_pos)
    (mem_Ioi.mpr ht_pos) htIcc.1
  have hm2 := characteristic_monotoneOn hgs_m (mem_Ioi.mpr ht_pos)
    (mem_Ioi.mpr (by linarith [htIcc.2])) htIcc.2
  linarith

end SmallFunctions

/-! ### Section 3: Mohon'ko Zero-Deficiency for Mixed Differential-Difference Polynomials -/

section MohonkoDiffDiff

private lemma norm_pow_add_sub_pow_le {u v : ℂ} {gM M : ℝ} (hgM : 0 ≤ gM) (hM1 : 1 ≤ M)
    (hu : ‖u‖ ≤ gM * M) (huv : ‖u + v‖ ≤ M) (hv : ‖v‖ ≤ M) (n : ℕ) :
    ‖(u + v) ^ n - v ^ n‖ ≤ gM * (n : ℝ) * M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (u + v) ^ (n + 1) - v ^ (n + 1) = u * (u + v) ^ n + v * ((u + v) ^ n - v ^ n) by ring]
    have h1 : ‖u * (u + v) ^ n‖ ≤ gM * M ^ (n + 1) := by
      rw [norm_mul, norm_pow, pow_succ']
      exact (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) huv n) (by positivity)
        (by positivity)).trans_eq (by ring)
    have h2 : ‖v * ((u + v) ^ n - v ^ n)‖ ≤ gM * (n : ℝ) * M ^ (n + 1) := by
      rw [norm_mul, pow_succ']
      exact (mul_le_mul hv ih (norm_nonneg _) (by linarith)).trans_eq (by ring)
    have := (norm_add_le _ _).trans (add_le_add h1 h2); push_cast; linarith

private lemma norm_prod_sub_prod_le {σ : Type*} (s : Finset σ) {A B : σ → ℂ} {d : σ → ℕ}
    {gM M : ℝ} (hM : 0 ≤ M) (hA : ∀ i ∈ s, ‖A i‖ ≤ M ^ d i) (hB : ∀ i ∈ s, ‖B i‖ ≤ M ^ d i)
    (hAB : ∀ i ∈ s, ‖A i - B i‖ ≤ gM * (d i : ℝ) * M ^ d i) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ gM * (∑ i ∈ s, (d i : ℝ)) * M ^ (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      pow_add, show A a * ∏ i ∈ t, A i - B a * ∏ i ∈ t, B i =
        (A a - B a) * ∏ i ∈ t, A i + B a * (∏ i ∈ t, A i - ∏ i ∈ t, B i) by ring]
    have hprodA : ‖∏ i ∈ t, A i‖ ≤ M ^ (∑ i ∈ t, d i) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      gcongr with i hi; exact hA i (Finset.mem_insert_of_mem hi)
    have h1 : ‖(A a - B a) * ∏ i ∈ t, A i‖ ≤
        gM * (d a : ℝ) * (M ^ d a * M ^ (∑ i ∈ t, d i)) := by
      rw [norm_mul]
      exact (mul_le_mul (hAB a (Finset.mem_insert_self a t)) hprodA (norm_nonneg _)
        ((norm_nonneg _).trans (hAB a (Finset.mem_insert_self a t)))).trans_eq (by ring)
    have h2 : ‖B a * (∏ i ∈ t, A i - ∏ i ∈ t, B i)‖ ≤
        gM * (∑ i ∈ t, (d i : ℝ)) * (M ^ d a * M ^ (∑ i ∈ t, d i)) := by
      rw [norm_mul]
      exact (mul_le_mul (hB a (Finset.mem_insert_self a t))
        (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hAB i (Finset.mem_insert_of_mem hi)))
        (norm_nonneg _) (pow_nonneg hM _)).trans_eq (by ring)
    linarith [norm_add_le ((A a - B a) * ∏ i ∈ t, A i) (B a * (∏ i ∈ t, A i - ∏ i ∈ t, B i))]

private lemma proximity_iteratedDeriv_shift_div_isSmallError {g : ℂ → ℂ}
    (hg_tr : IsTranscendental g) (hg_sub : IsSubnormal g)
    (hg_nz : ∀ᶠ z in codiscrete ℂ, g z ≠ 0) (w : ℂ) (q : ℕ) :
    IsSmallError g (proximity (fun z ↦ iteratedDeriv q g (z + w) / g z) ⊤) := by
  let gs : ℂ → ℂ := fun z ↦ g (z + w)
  have hgs_m : Meromorphic gs :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hg_tr.meromorphic
  have hgs_tr : IsTranscendental gs := isTranscendental_comp_add hg_tr hg_sub w
  have hld_gs := proximity_iteratedDeriv_div_isSmallError hgs_tr q
  have hld_g : IsSmallError g (proximity (fun z ↦ iteratedDeriv q gs z / gs z) ⊤) := by
    obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def gs _).mp hld_gs
    obtain ⟨E₂, hE₂, hbd₂⟩ := (isSmallError_def g _).mp
      (characteristic_shift_sub_isSmallError_complex hg_tr hg_sub w)
    refine (isSmallError_def g _).mpr
      ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
    filter_upwards [hbd₁ (ε / 2) (half_pos hε), hbd₂ 1 zero_lt_one] with r hr₁ hr₂ hrE
    have h1 := hr₁ fun h ↦ hrE (Or.inl h)
    have h2 := (le_abs_self _).trans (hr₂ fun h ↦ hrE (Or.inr h))
    nlinarith
  have hsh_div : IsSmallError g (proximity (fun z ↦ gs z / g z) ⊤) :=
    proximity_shift_div_isSmallError hg_tr hg_sub w
  have hgs_nz : ∀ᶠ z in codiscrete ℂ, gs z ≠ 0 := eventually_codiscrete_comp_add w hg_nz
  have hit_eq : ∀ z, iteratedDeriv q gs z = iteratedDeriv q g (z + w) := by
    have hiter : ∀ (m : ℕ) (z : ℂ),
        iteratedDeriv m (fun x ↦ g (x + w)) z = iteratedDeriv m g (z + w) := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ih =>
        intro z; rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hfun : deriv (iteratedDeriv m (fun x ↦ g (x + w))) z =
            deriv (fun x ↦ iteratedDeriv m g (x + w)) z := by rw [funext ih]
        rw [hfun, deriv_comp_add_const]
    exact hiter q
  refine IsSmallError.of_abs_le ?_ (hld_g.add hsh_div)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  rw [abs_of_nonneg (proximity_nonneg r)]
  have hfac : (fun z ↦ iteratedDeriv q g (z + w) / g z) =ᶠ[codiscrete ℂ]
      (fun z ↦ iteratedDeriv q gs z / gs z) * (fun z ↦ gs z / g z) := by
    filter_upwards [hgs_nz] with z hz
    simp only [Pi.mul_apply, hit_eq z]
    field_simp [hz]
  have hmul : proximity (fun z ↦ iteratedDeriv q g (z + w) / g z) ⊤ r ≤
      proximity (fun z ↦ iteratedDeriv q gs z / gs z) ⊤ r +
        proximity (fun z ↦ gs z / g z) ⊤ r := by
    rw [proximity_congr_codiscrete hfac (by linarith)]
    exact proximity_mul_top_le
      ((meromorphic_iteratedDeriv hgs_m q).div hgs_m) (hgs_m.div hg_tr.meromorphic) r
  exact hmul.trans (le_abs_self _)

private lemma posLog_inv_le_of_evalDiffDiffPoly_zero {ν μ : ℕ}
    {Ω : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)} {c : Fin ν → ℂ}
    {f a : ℂ → ℂ} {z : ℂ} (hΩf : evalDiffDiffPoly Ω c f z = 0)
    (hPanz : evalDiffDiffPoly Ω c a z ≠ 0) (hgz0 : (f - a) z ≠ 0)
    (hang : ∀ p : Fin (ν + 1) × Fin (μ + 1), AnalyticAt ℂ (f - a) (z + Fin.cases 0 c p.1))
    (hana : ∀ p : Fin (ν + 1) × Fin (μ + 1), AnalyticAt ℂ a (z + Fin.cases 0 c p.1))
    (hlt : ‖(f - a) z‖ < 1) :
    let g := f - a
    let Pa := evalDiffDiffPoly Ω c a
    let sh : Fin (ν + 1) → ℂ := Fin.cases 0 c
    let u : Fin (ν + 1) × Fin (μ + 1) → ℂ := fun p ↦ iteratedDeriv p.2.val g (z + sh p.1)
    let v : Fin (ν + 1) × Fin (μ + 1) → ℂ := fun p ↦ iteratedDeriv p.2.val a (z + sh p.1)
    let deg (d : Fin (ν + 1) × Fin (μ + 1) →₀ ℕ) : ℕ :=
      ∑ p : Fin (ν + 1) × Fin (μ + 1), d p
    let Dtot : ℝ := ∑ d ∈ Ω.support, (deg d : ℝ)
    let cardP : ℝ := (Fintype.card (Fin (ν + 1) × Fin (μ + 1)) : ℝ)
    posLog ‖(g z)⁻¹‖ ≤
      (max (log (Ω.support.card : ℝ)) 0 + (∑ d ∈ Ω.support, posLog (deg d : ℝ)) +
        Dtot * (log 2 + log cardP + cardP * log 2)) +
      posLog ‖(Pa z)⁻¹‖ +
      (∑ d ∈ Ω.support, posLog ‖Ω.coeff d z‖) +
      Dtot * (∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖u p / g z‖) +
      Dtot * (∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖v p‖) := by
  intro g Pa sh u v deg Dtot cardP
  let M : ℝ := 1 + ∑ p : Fin (ν + 1) × Fin (μ + 1), (‖u p / g z‖ + ‖v p‖)
  let B : ℝ := ∑ d ∈ Ω.support, ‖Ω.coeff d z‖ * (deg d : ℝ) * M ^ deg d
  have hM1 : 1 ≤ M := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsub_eq : evalDiffDiffPoly Ω c f z - Pa z =
      ∑ d ∈ Ω.support, Ω.coeff d z *
        (∏ p : Fin (ν + 1) × Fin (μ + 1), (u p + v p) ^ d p -
          ∏ p : Fin (ν + 1) × Fin (μ + 1), v p ^ d p) := by
    dsimp only [Pa]
    rw [evalDiffDiffPoly_def, evalDiffDiffPoly_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← mul_sub]; congr 1
    refine congr_arg₂ (· - ·) (Finset.prod_congr rfl fun p _ ↦ ?_) rfl
    have hf_eq : f = fun w ↦ g w + a w := funext fun w ↦ (sub_add_cancel _ _).symm
    rw [hf_eq, iteratedDeriv_fun_add ((hang p).contDiffAt.of_le le_top)
      ((hana p).contDiffAt.of_le le_top)]
  have hdiff_le : ‖evalDiffDiffPoly Ω c f z - Pa z‖ ≤ ‖g z‖ * B := by
    rw [hsub_eq]; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_; rw [norm_mul]
    have hterm : ∀ p : Fin (ν + 1) × Fin (μ + 1),
        ‖u p‖ ≤ ‖g z‖ * M ∧ ‖u p + v p‖ ≤ M ∧ ‖v p‖ ≤ M := fun p ↦ by
      have hsingle : ‖u p / g z‖ + ‖v p‖ ≤ M := by
        have := Finset.single_le_sum
          (f := fun q : Fin (ν + 1) × Fin (μ + 1) ↦ ‖u q / g z‖ + ‖v q‖)
          (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ p)
        dsimp only [M]; linarith
      have hu_eq : ‖u p‖ = ‖g z‖ * ‖u p / g z‖ := by
        rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hgz0)]
      have hu_le : ‖u p‖ ≤ ‖u p / g z‖ := by
        rw [hu_eq]; exact mul_le_of_le_one_left (norm_nonneg _) hlt.le
      refine ⟨?_, (norm_add_le _ _).trans (by linarith), by linarith [norm_nonneg (u p / g z)]⟩
      rw [hu_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (v p)]) (norm_nonneg _)
    have hprod := norm_prod_sub_prod_le
      (Finset.univ : Finset (Fin (ν + 1) × Fin (μ + 1)))
      (A := fun p ↦ (u p + v p) ^ d p) (B := fun p ↦ v p ^ d p) (d := fun p ↦ d p)
      (gM := ‖g z‖) (M := M) (zero_le_one.trans hM1)
      (fun p _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hterm p).2.1 _)
      (fun p _ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hterm p).2.2 _)
      (fun p _ ↦ norm_pow_add_sub_pow_le (norm_nonneg _) hM1 (hterm p).1 (hterm p).2.1
        (hterm p).2.2 (d p))
    rw [show (∑ p : Fin (ν + 1) × Fin (μ + 1), (d p : ℝ)) = (deg d : ℝ) by
      dsimp only [deg]; push_cast; rfl] at hprod
    exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (by ring)
  have hPa_le : ‖Pa z‖ ≤ ‖g z‖ * B := by rwa [hΩf, zero_sub, norm_neg] at hdiff_le
  have hinv_le : ‖(g z)⁻¹‖ ≤ ‖(Pa z)⁻¹‖ * B := by
    rw [norm_inv, norm_inv, inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div,
      div_le_div_iff₀ (norm_pos_iff.mpr hgz0) (norm_pos_iff.mpr hPanz)]
    linarith
  have hpl_inv : posLog ‖(g z)⁻¹‖ ≤ posLog ‖(Pa z)⁻¹‖ + posLog B :=
    (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hinv_le).trans posLog_mul
  have hM_pl : posLog M ≤ log 2 + log cardP + cardP * log 2 +
      ∑ p : Fin (ν + 1) × Fin (μ + 1), (posLog ‖u p / g z‖ + posLog ‖v p‖) := by
    have h1 := posLog_add (x := (1 : ℝ))
      (y := ∑ p : Fin (ν + 1) × Fin (μ + 1), (‖u p / g z‖ + ‖v p‖))
    have hs := posLog_sum (Finset.univ : Finset (Fin (ν + 1) × Fin (μ + 1)))
      (fun p ↦ ‖u p / g z‖ + ‖v p‖)
    rw [Finset.card_univ] at hs
    have hsum : ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog (‖u p / g z‖ + ‖v p‖) ≤
        (∑ p : Fin (ν + 1) × Fin (μ + 1), (posLog ‖u p / g z‖ + posLog ‖v p‖)) +
          cardP * log 2 := by
      calc ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog (‖u p / g z‖ + ‖v p‖)
          ≤ ∑ p : Fin (ν + 1) × Fin (μ + 1),
              ((posLog ‖u p / g z‖ + posLog ‖v p‖) + log 2) :=
            Finset.sum_le_sum fun p _ ↦ by
              linarith [posLog_add (x := ‖u p / g z‖) (y := ‖v p‖)]
        _ = (∑ p : Fin (ν + 1) × Fin (μ + 1), (posLog ‖u p / g z‖ + posLog ‖v p‖)) +
              cardP * log 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [posLog_one, add_zero] at h1
    dsimp only [M, cardP] at *; linarith
  have hB_pl : posLog B ≤ max (log (Ω.support.card : ℝ)) 0 +
      (∑ d ∈ Ω.support, posLog (deg d : ℝ)) +
      (∑ d ∈ Ω.support, posLog ‖Ω.coeff d z‖) +
      Dtot * (log 2 + log cardP + cardP * log 2) +
      Dtot * ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖u p / g z‖ +
      Dtot * ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖v p‖ := by
    have h1 := posLog_sum Ω.support fun d ↦ ‖Ω.coeff d z‖ * (deg d : ℝ) * M ^ deg d
    have h2 : ∑ d ∈ Ω.support, posLog (‖Ω.coeff d z‖ * (deg d : ℝ) * M ^ deg d) ≤
        ∑ d ∈ Ω.support, (posLog ‖Ω.coeff d z‖ + posLog (deg d : ℝ) +
          (deg d : ℝ) * (log 2 + log cardP + cardP * log 2 +
            ∑ p : Fin (ν + 1) × Fin (μ + 1), (posLog ‖u p / g z‖ + posLog ‖v p‖))) :=
      Finset.sum_le_sum fun d _ ↦ by
        linarith [posLog_mul (x := ‖Ω.coeff d z‖ * (deg d : ℝ)) (y := M ^ deg d),
          posLog_mul (x := ‖Ω.coeff d z‖) (y := (deg d : ℝ)),
          posLog_pow (x := M) (n := deg d),
          mul_le_mul_of_nonneg_left hM_pl (Nat.cast_nonneg (deg d))]
    have h3 : (∑ d ∈ Ω.support, (deg d : ℝ) *
          (log 2 + log cardP + cardP * log 2 +
            ∑ p : Fin (ν + 1) × Fin (μ + 1), (posLog ‖u p / g z‖ + posLog ‖v p‖))) =
        Dtot * (log 2 + log cardP + cardP * log 2) +
          Dtot * ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖u p / g z‖ +
          Dtot * ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖v p‖ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      dsimp only [Dtot]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    dsimp only [B]
    linarith [le_max_left (log (Ω.support.card : ℝ)) 0]
  linarith

/-- **Mohon'ko proximity theorem for mixed differential-difference polynomials**: if a
transcendental subnormal meromorphic function `f` solves `evalDiffDiffPoly Ω c f =ᶠ[codiscrete ℂ] 0`
with meromorphic small-proximity coefficients `m(r, Ω.coeff d) = S(r, f)` and `a` is a small
meromorphic target (`T(r, a) = S(r, f)`) with `evalDiffDiffPoly Ω c a` not codiscretely zero and
`T(r, evalDiffDiffPoly Ω c a) = S(r, f)`, then `m(r, 1 / (f - a)) = S(r, f)`. -/
theorem proximity_sub_inv_isSmallError_of_evalDiffDiffPoly {ν μ : ℕ}
    {f a : ℂ → ℂ} (hf : IsTranscendental f) (hsub : IsSubnormal f)
    {c : Fin ν → ℂ} {Ω : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)}
    (hcoeff_m : ∀ d ∈ Ω.support, Meromorphic (Ω.coeff d))
    (hcoeff_prox : ∀ d ∈ Ω.support, IsSmallError f (proximity (Ω.coeff d) ⊤))
    (heq : evalDiffDiffPoly Ω c f =ᶠ[codiscrete ℂ] 0)
    (ha_m : Meromorphic a) (ha_small : IsSmallError f (characteristic a ⊤))
    (hPa_ne : ¬ (evalDiffDiffPoly Ω c a =ᶠ[codiscrete ℂ] 0))
    (hPa_small : IsSmallError f (characteristic (evalDiffDiffPoly Ω c a) ⊤)) :
    IsSmallError f (proximity (f - a)⁻¹ ⊤) := by
  let g : ℂ → ℂ := f - a
  have ⟨_, hg_tr, hg_sub, hg_iff⟩ :=
    isTranscendental_and_isSubnormal_sub_small hf hsub ha_m ha_small
  let Pa := evalDiffDiffPoly Ω c a
  have hPa_m : Meromorphic Pa := meromorphic_evalDiffDiffPoly hcoeff_m ha_m
  have hPa_nz : ∀ᶠ z in codiscrete ℂ, Pa z ≠ 0 :=
    hPa_m.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ hu ↦
      hPa_ne ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hPa_m).mp ⟨u, hu⟩)
  have hg_nz : ∀ᶠ z in codiscrete ℂ, g z ≠ 0 :=
    hg_tr.meromorphic.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ hu ↦
      hg_tr.not_eventuallyEq_codiscrete_const
        ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
          hg_tr.meromorphic).mp ⟨u, hu⟩⟩
  let sh : Fin (ν + 1) → ℂ := Fin.cases 0 c
  let u : Fin (ν + 1) × Fin (μ + 1) → ℂ → ℂ := fun p z ↦ iteratedDeriv p.2.val g (z + sh p.1)
  let v : Fin (ν + 1) × Fin (μ + 1) → ℂ → ℂ := fun p z ↦ iteratedDeriv p.2.val a (z + sh p.1)
  let deg (d : Fin (ν + 1) × Fin (μ + 1) →₀ ℕ) : ℕ := ∑ p : Fin (ν + 1) × Fin (μ + 1), d p
  set Dtot : ℝ := ∑ d ∈ Ω.support, (deg d : ℝ)
  have hsum_deg : 0 ≤ Dtot := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let ι := Unit ⊕ ((Fin (ν + 1) × Fin (μ + 1) →₀ ℕ) ⊕
    ((Fin (ν + 1) × Fin (μ + 1)) ⊕ (Fin (ν + 1) × Fin (μ + 1))))
  let J₁ : Finset ι := {Sum.inl ()}
  let J₂ : Finset ι := Ω.support.map
    ⟨fun d ↦ Sum.inr (Sum.inl d), fun _ _ h ↦ by injection h with h; injection h⟩
  let J₃ : Finset ι := Finset.univ.map
    ⟨fun p ↦ Sum.inr (Sum.inr (Sum.inl p)),
      fun _ _ h ↦ by injection h with h; injection h with h; injection h⟩
  let J₄ : Finset ι := Finset.univ.map
    ⟨fun p ↦ Sum.inr (Sum.inr (Sum.inr p)),
      fun _ _ h ↦ by injection h with h; injection h with h; injection h⟩
  let J : Finset ι := J₁ ∪ J₂ ∪ J₃ ∪ J₄
  have hmem_J₂ : ∀ d, Sum.inr (Sum.inl d) ∈ J → d ∈ Ω.support := fun d hj ↦ by
    rcases Finset.mem_union.mp hj with (h123 | h4)
    · rcases Finset.mem_union.mp h123 with (h12 | h3)
      · rcases Finset.mem_union.mp h12 with (h1 | h2)
        · exact absurd (Finset.mem_singleton.mp h1) fun h ↦ by cases h
        · rcases Finset.mem_map.mp h2 with ⟨d', hd', heq'⟩
          have : d' = d := by injection heq' with h; injection h
          rwa [← this]
      · rcases Finset.mem_map.mp h3 with ⟨_, _, heq'⟩; cases heq'
    · rcases Finset.mem_map.mp h4 with ⟨_, _, heq'⟩; cases heq'
  let H : ι → ℂ → ℂ := fun j ↦ match j with
    | Sum.inl () => Pa⁻¹
    | Sum.inr (Sum.inl d) => Ω.coeff d
    | Sum.inr (Sum.inr (Sum.inl p)) => fun z ↦ u p z / g z
    | Sum.inr (Sum.inr (Sum.inr p)) => v p
  let wt : ι → ℝ := fun j ↦ match j with
    | Sum.inl () | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) | Sum.inr (Sum.inr (Sum.inr _)) => Dtot
  have hHm : ∀ j ∈ J, Meromorphic (H j) := fun j hj ↦ by
    rcases j with ⟨⟩ | (d | (p | p))
    · exact hPa_m.inv
    · exact hcoeff_m d (hmem_J₂ d hj)
    · exact (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
        (meromorphic_iteratedDeriv hg_tr.meromorphic p.2.val)).div hg_tr.meromorphic
    · exact Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr
        (meromorphic_iteratedDeriv ha_m p.2.val)
  have hwt : ∀ j ∈ J, 0 ≤ wt j := fun j _ ↦ by
    rcases j with ⟨⟩ | (_ | (_ | _)) <;> simp [wt, hsum_deg]
  have hHs : ∀ j ∈ J, IsSmallError g (proximity (H j) ⊤) := fun j hj ↦ by
    rcases j with ⟨⟩ | (d | (p | p))
    · rw [hg_iff]
      set KPa := max |log ‖Pa 0‖| |log ‖meromorphicTrailingCoeffAt Pa 0‖|
      refine IsSmallError.of_abs_le ?_ (hPa_small.add (IsSmallError.of_const hf KPa))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [abs_of_nonneg (proximity_nonneg (f := Pa⁻¹) (a := ⊤) r)]
      have hN : 0 ≤ logCounting Pa⁻¹ ⊤ r := logCounting_nonneg hr1
      have hm : proximity Pa⁻¹ ⊤ r ≤ characteristic Pa⁻¹ ⊤ r := by
        change proximity Pa⁻¹ ⊤ r ≤ proximity Pa⁻¹ ⊤ r + logCounting Pa⁻¹ ⊤ r; linarith
      have hinv : characteristic Pa⁻¹ ⊤ r ≤ characteristic Pa ⊤ r + KPa := by
        linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hPa_m (R := r))).1]
      exact (hm.trans hinv).trans (le_abs_self _)
    · exact (hg_iff _).mpr (hcoeff_prox d (hmem_J₂ d hj))
    · exact proximity_iteratedDeriv_shift_div_isSmallError hg_tr hg_sub hg_nz (sh p.1) p.2.val
    · exact (hg_iff _).mpr (proximity_shift_isSmallError hf hsub
        (meromorphic_iteratedDeriv ha_m p.2.val)
        (characteristic_iteratedDeriv_isSmallError hf hsub ha_m ha_small p.2.val) (sh p.1))
  set cardP : ℝ := (Fintype.card (Fin (ν + 1) × Fin (μ + 1)) : ℝ)
  set C₀ : ℝ := max (log (Ω.support.card : ℝ)) 0 + (∑ d ∈ Ω.support, posLog (deg d : ℝ)) +
    Dtot * (log 2 + log cardP + cardP * log 2)
  rw [← hg_iff]
  refine proximity_inv_isSmallError_of_posLog_le hg_tr J H wt hHm hwt hHs C₀ ?_
  have han_g : ∀ᶠ z in codiscrete ℂ,
      ∀ p : Fin (ν + 1) × Fin (μ + 1), AnalyticAt ℂ g (z + sh p.1) :=
    eventually_all.mpr fun p ↦ eventually_codiscrete_comp_add (sh p.1)
      hg_tr.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin
  have han_a : ∀ᶠ z in codiscrete ℂ,
      ∀ p : Fin (ν + 1) × Fin (μ + 1), AnalyticAt ℂ a (z + sh p.1) :=
    eventually_all.mpr fun p ↦ eventually_codiscrete_comp_add (sh p.1)
      ha_m.meromorphicOn.analyticAt_mem_codiscreteWithin
  filter_upwards [heq, hPa_nz, hg_nz, han_g, han_a] with z hΩf hPanz hgz0 hang hana hlt
  have hpt := posLog_inv_le_of_evalDiffDiffPoly_zero hΩf hPanz hgz0 hang hana hlt
  have hd12 : Disjoint J₁ J₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Finset.mem_singleton.mp hx1] at hx2; rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hd13 : Disjoint J₁ J₃ := Finset.disjoint_left.mpr fun x hx1 hx3 ↦ by
    rw [Finset.mem_singleton.mp hx1] at hx3; rcases Finset.mem_map.mp hx3 with ⟨_, _, h⟩; cases h
  have hd23 : Disjoint J₂ J₃ := Finset.disjoint_left.mpr fun x hx2 hx3 ↦ by
    rcases Finset.mem_map.mp hx2 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx3 with ⟨_, _, h⟩; cases h
  have hd14 : Disjoint J₁ J₄ := Finset.disjoint_left.mpr fun x hx1 hx4 ↦ by
    rw [Finset.mem_singleton.mp hx1] at hx4; rcases Finset.mem_map.mp hx4 with ⟨_, _, h⟩; cases h
  have hd24 : Disjoint J₂ J₄ := Finset.disjoint_left.mpr fun x hx2 hx4 ↦ by
    rcases Finset.mem_map.mp hx2 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx4 with ⟨_, _, h⟩; cases h
  have hd34 : Disjoint J₃ J₄ := Finset.disjoint_left.mpr fun x hx3 hx4 ↦ by
    rcases Finset.mem_map.mp hx3 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx4 with ⟨_, _, h⟩; cases h
  have hsumJ : ∑ j ∈ J, wt j * posLog ‖H j z‖ =
      posLog ‖(Pa z)⁻¹‖ + (∑ d ∈ Ω.support, posLog ‖Ω.coeff d z‖) +
        Dtot * (∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖u p z / g z‖) +
        Dtot * (∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖v p z‖) := by
    change ∑ j ∈ J₁ ∪ J₂ ∪ J₃ ∪ J₄, wt j * posLog ‖H j z‖ = _
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12]
    have hs1 : ∑ j ∈ J₁, wt j * posLog ‖H j z‖ = posLog ‖(Pa z)⁻¹‖ := by
      simp [J₁, wt, H, Pi.inv_apply]
    have hs2 : ∑ j ∈ J₂, wt j * posLog ‖H j z‖ = ∑ d ∈ Ω.support, posLog ‖Ω.coeff d z‖ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun d _ ↦ by
        change (1 : ℝ) * posLog ‖Ω.coeff d z‖ = posLog ‖Ω.coeff d z‖; rw [one_mul]
    have hs3 : ∑ j ∈ J₃, wt j * posLog ‖H j z‖ =
        Dtot * ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖u p z / g z‖ := by
      rw [Finset.sum_map, Finset.mul_sum]; rfl
    have hs4 : ∑ j ∈ J₄, wt j * posLog ‖H j z‖ =
        Dtot * ∑ p : Fin (ν + 1) × Fin (μ + 1), posLog ‖v p z‖ := by
      rw [Finset.sum_map, Finset.mul_sum]; rfl
    rw [hs1, hs2, hs3, hs4]
  rw [hsumJ]; dsimp only [C₀]; linarith

/-- **Mohon'ko zero-counting theorem for mixed differential-difference polynomials**: under the
hypotheses of `proximity_sub_inv_isSmallError_of_evalDiffDiffPoly`,
`N(r, 1 / (f - a)) - T(r, f) = S(r, f)`. -/
theorem logCounting_sub_zero_sub_isSmallError_of_evalDiffDiffPoly {ν μ : ℕ}
    {f a : ℂ → ℂ} (hf : IsTranscendental f) (hsub : IsSubnormal f)
    {c : Fin ν → ℂ} {Ω : MvPolynomial (Fin (ν + 1) × Fin (μ + 1)) (ℂ → ℂ)}
    (hcoeff_m : ∀ d ∈ Ω.support, Meromorphic (Ω.coeff d))
    (hcoeff_prox : ∀ d ∈ Ω.support, IsSmallError f (proximity (Ω.coeff d) ⊤))
    (heq : evalDiffDiffPoly Ω c f =ᶠ[codiscrete ℂ] 0)
    (ha_m : Meromorphic a) (ha_small : IsSmallError f (characteristic a ⊤))
    (hPa_ne : ¬ (evalDiffDiffPoly Ω c a =ᶠ[codiscrete ℂ] 0))
    (hPa_small : IsSmallError f (characteristic (evalDiffDiffPoly Ω c a) ⊤)) :
    IsSmallError f (fun r ↦ logCounting (fun z ↦ f z - a z) 0 r - characteristic f ⊤ r) := by
  let g : ℂ → ℂ := f - a
  have ⟨hT_diff, hg_tr, _, _⟩ := isTranscendental_and_isSubnormal_sub_small hf hsub ha_m ha_small
  have hprox := proximity_sub_inv_isSmallError_of_evalDiffDiffPoly hf hsub hcoeff_m hcoeff_prox
    heq ha_m ha_small hPa_ne hPa_small
  set Kg := max |log ‖g 0‖| |log ‖meromorphicTrailingCoeffAt g 0‖|
  have hfmt : IsSmallError f (fun r ↦ characteristic g⁻¹ ⊤ r - characteristic g ⊤ r) :=
    IsSmallError.of_abs_le (Eventually.of_forall fun r ↦ by
      rw [abs_sub_comm]
      exact (characteristic_sub_characteristic_inv_le hg_tr.meromorphic (R := r)).trans
        (le_abs_self Kg)) (IsSmallError.of_const hf Kg)
  have heq_N : (fun r ↦ logCounting (fun z ↦ f z - a z) 0 r - characteristic f ⊤ r) =
      fun r ↦ (characteristic g⁻¹ ⊤ r - characteristic g ⊤ r) +
        (characteristic g ⊤ r - characteristic f ⊤ r) - proximity g⁻¹ ⊤ r := by
    ext r
    change logCounting g 0 r - characteristic f ⊤ r =
      ((proximity g⁻¹ ⊤ r + logCounting g⁻¹ ⊤ r) - characteristic g ⊤ r) +
        (characteristic g ⊤ r - characteristic f ⊤ r) - proximity g⁻¹ ⊤ r
    rw [logCounting_inv]; ring
  exact ((hfmt.add hT_diff).sub hprox).congr_eventually
    (Eventually.of_forall fun r ↦ (congr_fun heq_N r).symm)

end MohonkoDiffDiff

end ValueDistribution
