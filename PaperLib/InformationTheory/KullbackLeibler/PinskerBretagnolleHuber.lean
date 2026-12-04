module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Combined Pinsker and Bretagnolle–Huber KL–TV Profile

This module develops the combined Pinsker and Bretagnolle–Huber concave upper envelope
`Φ(x) = √(min (x / 2) (1 - exp (-x)))` (Pinsker 1964; Bretagnolle–Huber 1978; Polyanskiy–Wu),
establishes its monotonicity, continuity, regime transitions at `log 2` and `2`, concavity on
`[0, ∞)`, and Jensen inequalities for probability integrals and finite averages, and proves the
resulting finite- and extended-real-valued upper bounds for the `[0, 1]`-normalized total-variation
distance `ProbabilityTheory.probTvDist` in terms of `InformationTheory.klDiv`.

All results are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.pinskerBHFun`: the real-valued combined Pinsker and Bretagnolle–Huber profile
  `x ↦ √(min (x / 2) (1 - Real.exp (-x)))`, together with its definitional unfolding
  `InformationTheory.pinskerBHFun_def`, pointwise minimum identity
  `InformationTheory.pinskerBHFun_eq_min_sqrt`, range and monotonicity properties
  (`InformationTheory.pinskerBHFun_zero`, `InformationTheory.pinskerBHFun_nonneg`,
  `InformationTheory.pinskerBHFun_lt_one`, `InformationTheory.pinskerBHFun_le_one`,
  `InformationTheory.pinskerBHFun_pos`, `InformationTheory.pinskerBHFun_eq_zero_iff`,
  `InformationTheory.pinskerBHFun_le_sqrt_half`,
  `InformationTheory.pinskerBHFun_le_sqrt_one_sub_exp`, `InformationTheory.pinskerBHFun_mono`,
  `InformationTheory.pinskerBHFun_continuous`), and explicit regime identities
  `InformationTheory.pinskerBHFun_eq_sqrt_half_of_le_log_two` and
  `InformationTheory.pinskerBHFun_eq_sqrt_one_sub_exp_of_two_le`.
* `InformationTheory.concaveOn_pinskerBHFun`, `InformationTheory.integral_pinskerBHFun_le`,
  `InformationTheory.avg_pinskerBHFun_le`: concavity of `pinskerBHFun` on `[0, ∞)` and its
  continuous and discrete Jensen inequalities.
* `InformationTheory.pinskerBHFunENNReal`: the `ℝ≥0∞`-valued extension mapping `∞ ↦ 1`, with
  `InformationTheory.pinskerBHFunENNReal_def`, `InformationTheory.pinskerBHFunENNReal_top`,
  `InformationTheory.pinskerBHFunENNReal_of_ne_top`, `InformationTheory.pinskerBHFunENNReal_zero`,
  `InformationTheory.pinskerBHFunENNReal_nonneg`, `InformationTheory.pinskerBHFunENNReal_le_one`,
  `InformationTheory.pinskerBHFunENNReal_eq_zero_iff`, and
  `InformationTheory.pinskerBHFunENNReal_mono`.
* `InformationTheory.probTvDist_eq_sSup_measureReal_sub`: variational representation of
  `ProbabilityTheory.probTvDist` as the supremum of `μ.real A - ν.real A` over measurable events.
* `InformationTheory.probTvDist_le_sqrt_half_toReal_klDiv`,
  `InformationTheory.probTvDist_le_sqrt_one_sub_exp_neg_toReal_klDiv`,
  `InformationTheory.probTvDist_le_pinskerBHFun_klDiv`,
  `InformationTheory.probTvDist_le_pinskerBHFunENNReal_klDiv`,
  `InformationTheory.probTvDist_le_pinskerBHFunENNReal_min_klDiv`,
  `InformationTheory.abs_measureReal_sub_le_pinskerBHFunENNReal_klDiv`: Pinsker,
  Bretagnolle–Huber, combined, symmetrized, and eventwise bounds.
* `InformationTheory.exists_pinsker_strictly_tighter_witness`,
  `InformationTheory.exists_bretagnolleHuber_strictly_tighter_witness`: concrete non-degenerate
  Bernoulli witnesses on `Bool` illustrating both strict regimes of the combined bound.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace InformationTheory

/-! ### The real-valued Pinsker and Bretagnolle–Huber profile -/

section RealProfile

/-- The combined Pinsker and Bretagnolle–Huber profile
`x ↦ √(min (x / 2) (1 - exp (-x)))` bounding `[0, 1]`-normalized total-variation distance in terms
of Kullback–Leibler divergence. -/
@[expose] noncomputable def pinskerBHFun (x : ℝ) : ℝ :=
  √(min (x / 2) (1 - Real.exp (-x)))

/-- Definitional unfolding of `pinskerBHFun`. -/
theorem pinskerBHFun_def (x : ℝ) :
    pinskerBHFun x = √(min (x / 2) (1 - Real.exp (-x))) := rfl

/-- The profile `pinskerBHFun` equals the pointwise minimum of the Pinsker bound `√(x / 2)` and the
Bretagnolle–Huber bound `√(1 - exp (-x))`. -/
theorem pinskerBHFun_eq_min_sqrt (x : ℝ) :
    pinskerBHFun x = min √(x / 2) √(1 - Real.exp (-x)) := by
  rw [pinskerBHFun_def]
  exact Monotone.map_min (fun _ _ h ↦ Real.sqrt_le_sqrt h)

/-- At zero divergence, `pinskerBHFun 0 = 0`. -/
@[simp]
theorem pinskerBHFun_zero : pinskerBHFun 0 = 0 := by
  simp [pinskerBHFun_def]

/-- The profile `pinskerBHFun` is everywhere nonnegative. -/
theorem pinskerBHFun_nonneg (x : ℝ) : 0 ≤ pinskerBHFun x :=
  Real.sqrt_nonneg _

/-- The profile `pinskerBHFun` is strictly bounded above by `1` for every real argument. -/
theorem pinskerBHFun_lt_one (x : ℝ) : pinskerBHFun x < 1 := by
  rw [pinskerBHFun_def, Real.sqrt_lt' one_pos]
  have hlt : min (x / 2) (1 - Real.exp (-x)) < 1 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.exp_pos (-x)])
  linarith

/-- The profile `pinskerBHFun` is bounded above by `1` for every real argument. -/
theorem pinskerBHFun_le_one (x : ℝ) : pinskerBHFun x ≤ 1 :=
  (pinskerBHFun_lt_one x).le

/-- The profile `pinskerBHFun` is bounded above by the Pinsker branch `√(x / 2)`. -/
theorem pinskerBHFun_le_sqrt_half (x : ℝ) : pinskerBHFun x ≤ √(x / 2) := by
  rw [pinskerBHFun_eq_min_sqrt]
  exact min_le_left _ _

/-- The profile `pinskerBHFun` is bounded above by the Bretagnolle–Huber branch
`√(1 - exp (-x))`. -/
theorem pinskerBHFun_le_sqrt_one_sub_exp (x : ℝ) :
    pinskerBHFun x ≤ √(1 - Real.exp (-x)) := by
  rw [pinskerBHFun_eq_min_sqrt]
  exact min_le_right _ _

/-- For strictly positive arguments, `pinskerBHFun x` is strictly positive. -/
theorem pinskerBHFun_pos {x : ℝ} (hx : 0 < x) : 0 < pinskerBHFun x := by
  rw [pinskerBHFun_def]
  apply Real.sqrt_pos.mpr
  refine lt_min (by linarith) ?_
  have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- On `[0, ∞)`, `pinskerBHFun x = 0` if and only if `x = 0`. -/
theorem pinskerBHFun_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) :
    pinskerBHFun x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
    exact (pinskerBHFun_pos hpos).ne' h
  · rintro rfl
    exact pinskerBHFun_zero

/-- The profile `pinskerBHFun` is monotone on `[0, ∞)`. -/
theorem pinskerBHFun_mono : MonotoneOn pinskerBHFun (Set.Ici (0 : ℝ)) := by
  intro x _ y _ hxy
  rw [pinskerBHFun_def, pinskerBHFun_def]
  apply Real.sqrt_le_sqrt
  refine min_le_min (by linarith) ?_
  have hexp : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- The profile `pinskerBHFun` is continuous on `ℝ`. -/
theorem pinskerBHFun_continuous : Continuous pinskerBHFun := by
  have h1 : Continuous (fun x : ℝ ↦ x / 2) := continuous_id.div_const 2
  have h2 : Continuous (fun x : ℝ ↦ 1 - Real.exp (-x)) :=
    continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  exact show Continuous (fun x : ℝ ↦ √(min (x / 2) (1 - Real.exp (-x)))) from (h1.min h2).sqrt

private lemma concaveOn_one_sub_exp_neg :
    ConcaveOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ 1 - Real.exp (-x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hconv := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have harg : a * (-x) + b * (-y) = -(a * x + b * y) := by ring
  rw [harg] at hconv
  nlinarith

/-- On `[0, log 2]`, the Pinsker branch is tighter than the Bretagnolle–Huber branch, so
`pinskerBHFun x = √(x / 2)`. -/
theorem pinskerBHFun_eq_sqrt_half_of_le_log_two {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (Real.log 2)) :
    pinskerBHFun x = √(x / 2) := by
  have hg_conc : ConcaveOn ℝ (Set.univ : Set ℝ) (fun t : ℝ ↦ 1 - Real.exp (-t) - t / 2) := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    have h1 := concaveOn_one_sub_exp_neg.2 (mem_univ u) (mem_univ v) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith
  have hmin : min (1 - Real.exp (-(0 : ℝ)) - 0 / 2)
      (1 - Real.exp (-(Real.log 2)) - Real.log 2 / 2) ≤
      1 - Real.exp (-x) - x / 2 :=
    hg_conc.min_le_of_mem_Icc (mem_univ 0) (mem_univ (Real.log 2)) hx
  have h0 : 1 - Real.exp (-(0 : ℝ)) - 0 / 2 = 0 := by simp
  have hlog2 : 0 ≤ 1 - Real.exp (-(Real.log 2)) - Real.log 2 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.log_two_lt_d9]
  have hle : x / 2 ≤ 1 - Real.exp (-x) := by
    have hnn : 0 ≤ 1 - Real.exp (-x) - x / 2 := by
      calc (0 : ℝ) ≤ min (1 - Real.exp (-(0 : ℝ)) - 0 / 2)
              (1 - Real.exp (-(Real.log 2)) - Real.log 2 / 2) := by
            rw [h0]
            exact le_min le_rfl hlog2
        _ ≤ 1 - Real.exp (-x) - x / 2 := hmin
    linarith
  rw [pinskerBHFun_def, min_eq_left hle]

/-- For `2 ≤ x`, the Bretagnolle–Huber branch is tighter than the Pinsker branch, so
`pinskerBHFun x = √(1 - exp (-x))`. -/
theorem pinskerBHFun_eq_sqrt_one_sub_exp_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    pinskerBHFun x = √(1 - Real.exp (-x)) := by
  have hle : 1 - Real.exp (-x) ≤ x / 2 := by
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith
  rw [pinskerBHFun_def, min_eq_right hle]

end RealProfile

/-! ### Concavity and Jensen inequalities -/

section ConcavityAndJensen

private lemma concaveOn_sqrt_comp {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ s g) (hgnn : ∀ x ∈ s, 0 ≤ g x) :
    ConcaveOn ℝ s (fun x ↦ √(g x)) := by
  refine ⟨hg.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := Real.strictConcaveOn_sqrt.concaveOn.2 (hgnn x hx) (hgnn y hy) ha hb hab
  have h2 := hg.2 hx hy ha hb hab
  exact h1.trans (Real.sqrt_le_sqrt h2)

private lemma concaveOn_min {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x ↦ min (f x) (g x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · calc a * min (f x) (g x) + b * min (f y) (g y)
        ≤ a * f x + b * f y := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_left _ _
      _ ≤ f (a * x + b * y) := by simpa [smul_eq_mul] using hf.2 hx hy ha hb hab
  · calc a * min (f x) (g x) + b * min (f y) (g y)
        ≤ a * g x + b * g y := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_right _ _
      _ ≤ g (a * x + b * y) := by simpa [smul_eq_mul] using hg.2 hx hy ha hb hab

/-- The combined Pinsker and Bretagnolle–Huber profile `pinskerBHFun` is concave on `[0, ∞)`. -/
theorem concaveOn_pinskerBHFun : ConcaveOn ℝ (Set.Ici (0 : ℝ)) pinskerBHFun := by
  have h_half : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x / 2) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    linarith
  have h_sqrt_half : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ √(x / 2)) :=
    concaveOn_sqrt_comp h_half (fun x hx ↦ by linarith [mem_Ici.mp hx])
  have h_exp : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 - Real.exp (-x)) :=
    concaveOn_one_sub_exp_neg.subset (subset_univ _) (convex_Ici 0)
  have h_exp_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ 1 - Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hx])
    linarith
  have h_sqrt_exp : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ √(1 - Real.exp (-x))) :=
    concaveOn_sqrt_comp h_exp h_exp_nn
  have hmin : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ min √(x / 2) √(1 - Real.exp (-x))) :=
    concaveOn_min h_sqrt_half h_sqrt_exp
  convert hmin using 1
  ext x
  exact pinskerBHFun_eq_min_sqrt x

/-- Continuous Jensen inequality for `pinskerBHFun`: for any probability measure `μ` and any
integrable `μ`-almost-everywhere nonnegative function `f : α → ℝ`,
`∫ x, pinskerBHFun (f x) ∂μ ≤ pinskerBHFun (∫ x, f x ∂μ)`. -/
theorem integral_pinskerBHFun_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∫ x, pinskerBHFun (f x) ∂μ ≤ pinskerBHFun (∫ x, f x ∂μ) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ -pinskerBHFun x) :=
    concaveOn_pinskerBHFun.neg
  have hcont : ContinuousOn (fun x ↦ -pinskerBHFun x) (Set.Ici (0 : ℝ)) :=
    pinskerBHFun_continuous.neg.continuousOn
  have hcomp_int : Integrable (fun x ↦ pinskerBHFun (f x)) μ := by
    refine Integrable.of_bound (pinskerBHFun_continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (pinskerBHFun_nonneg (f x))]
    exact pinskerBHFun_le_one (f x)
  have hneg_int : Integrable (fun x ↦ -pinskerBHFun (f x)) μ := hcomp_int.neg
  have hjensen := hconv.map_integral_le hcont isClosed_Ici hf0 hf hneg_int
  change -pinskerBHFun (∫ x, f x ∂μ) ≤ ∫ x, -pinskerBHFun (f x) ∂μ at hjensen
  rw [integral_neg] at hjensen
  linarith

/-- Discrete Jensen inequality for `pinskerBHFun` over a nonempty finite average. -/
theorem avg_pinskerBHFun_le {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, pinskerBHFun (a i) ≤
      pinskerBHFun ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_w : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hj := concaveOn_pinskerBHFun.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := a)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hsum_w (fun i _ ↦ mem_Ici.mpr (ha i))
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hj

end ConcavityAndJensen

/-! ### Extended-real-valued profile on `ℝ≥0∞` -/

section ENNRealProfile

/-- The extended-real-valued combined Pinsker and Bretagnolle–Huber profile mapping `d : ℝ≥0∞` to
`1` when `d = ∞` and to `pinskerBHFun d.toReal` otherwise. -/
@[expose] noncomputable def pinskerBHFunENNReal (d : ℝ≥0∞) : ℝ :=
  if d = ∞ then 1 else pinskerBHFun d.toReal

/-- Definitional unfolding of `pinskerBHFunENNReal`. -/
theorem pinskerBHFunENNReal_def (d : ℝ≥0∞) :
    pinskerBHFunENNReal d = if d = ∞ then 1 else pinskerBHFun d.toReal := rfl

/-- At `∞`, the extended profile saturates at `1`. -/
@[simp]
theorem pinskerBHFunENNReal_top : pinskerBHFunENNReal ∞ = 1 := by
  simp [pinskerBHFunENNReal_def]

/-- For finite `d : ℝ≥0∞`, `pinskerBHFunENNReal d = pinskerBHFun d.toReal`. -/
theorem pinskerBHFunENNReal_of_ne_top {d : ℝ≥0∞} (hd : d ≠ ∞) :
    pinskerBHFunENNReal d = pinskerBHFun d.toReal := by
  simp [pinskerBHFunENNReal_def, hd]

/-- At `0`, the extended profile vanishes. -/
@[simp]
theorem pinskerBHFunENNReal_zero : pinskerBHFunENNReal 0 = 0 := by
  simp [pinskerBHFunENNReal_def]

/-- The extended profile is everywhere nonnegative. -/
theorem pinskerBHFunENNReal_nonneg (d : ℝ≥0∞) : 0 ≤ pinskerBHFunENNReal d := by
  rw [pinskerBHFunENNReal_def]
  split_ifs
  · exact zero_le_one
  · exact pinskerBHFun_nonneg _

/-- The extended profile is everywhere bounded above by `1`. -/
theorem pinskerBHFunENNReal_le_one (d : ℝ≥0∞) : pinskerBHFunENNReal d ≤ 1 := by
  rw [pinskerBHFunENNReal_def]
  split_ifs
  · exact le_rfl
  · exact pinskerBHFun_le_one _

/-- The extended profile vanishes if and only if its argument is zero. -/
theorem pinskerBHFunENNReal_eq_zero_iff {d : ℝ≥0∞} :
    pinskerBHFunENNReal d = 0 ↔ d = 0 := by
  by_cases hd : d = ∞
  · subst hd
    simp
  · rw [pinskerBHFunENNReal_of_ne_top hd, pinskerBHFun_eq_zero_iff ENNReal.toReal_nonneg,
      ENNReal.toReal_eq_zero_iff]
    simp [hd]

/-- The extended profile `pinskerBHFunENNReal` is monotone on `ℝ≥0∞`. -/
theorem pinskerBHFunENNReal_mono : Monotone pinskerBHFunENNReal := by
  intro d₁ d₂ hle
  by_cases h₂ : d₂ = ∞
  · subst h₂
    rw [pinskerBHFunENNReal_top]
    exact pinskerBHFunENNReal_le_one d₁
  · have h₁ : d₁ ≠ ∞ := ne_top_of_le_ne_top h₂ hle
    rw [pinskerBHFunENNReal_of_ne_top h₁, pinskerBHFunENNReal_of_ne_top h₂]
    exact pinskerBHFun_mono (mem_Ici.mpr ENNReal.toReal_nonneg)
      (mem_Ici.mpr ENNReal.toReal_nonneg) (ENNReal.toReal_mono h₂ hle)

end ENNRealProfile

/-! ### Variational total variation and combined KL–TV bounds -/

section TVAndKLBounds

variable {α : Type*} [MeasurableSpace α]

private lemma bddAbove_measureReal_sub (μ ν : Measure α) [IsProbabilityMeasure μ] :
    BddAbove {r : ℝ | ∃ A : Set α, MeasurableSet A ∧ r = μ.real A - ν.real A} := by
  refine ⟨1, ?_⟩
  rintro r ⟨A, _, rfl⟩
  have hμ : μ.real A ≤ 1 := by
    have hle : μ A ≤ 1 := (measure_mono (subset_univ A)).trans_eq measure_univ
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ A) ENNReal.one_ne_top).mpr hle
  linarith [measureReal_nonneg (μ := ν) (s := A)]

/-- Variational representation of `[0, 1]`-normalized total-variation distance between probability
measures as the supremum of `μ.real A - ν.real A` over measurable sets `A`. -/
theorem probTvDist_eq_sSup_measureReal_sub (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.probTvDist μ ν =
      sSup {r : ℝ | ∃ A : Set α, MeasurableSet A ∧ r = μ.real A - ν.real A} := by
  set S : Set ℝ := {r : ℝ | ∃ A : Set α, MeasurableSet A ∧ r = μ.real A - ν.real A}
  have hS_ne : S.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hS_bdd : BddAbove S := bddAbove_measureReal_sub μ ν
  have hmass : μ univ = ν univ := by simp
  apply le_antisymm
  · have hc_nonneg : 0 ≤ sSup S := le_csSup hS_bdd ⟨∅, MeasurableSet.empty, by simp⟩
    have hle_add : ∀ A : Set α, MeasurableSet A → μ A ≤ ν A + ENNReal.ofReal (sSup S) := by
      intro A hA
      have hdiff : μ.real A - ν.real A ≤ sSup S := le_csSup hS_bdd ⟨A, hA, rfl⟩
      have hreal : μ.real A ≤ ν.real A + sSup S := by linarith
      calc μ A = ENNReal.ofReal (μ.real A) :=
            (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
        _ ≤ ENNReal.ofReal (ν.real A + sSup S) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (ν.real A) + ENNReal.ofReal (sSup S) :=
            ENNReal.ofReal_add measureReal_nonneg hc_nonneg
        _ = ν A + ENNReal.ofReal (sSup S) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν A)]
    have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal (sSup S) :=
      (MeasureTheory.etvDist_le_two_mul_iff hmass).mpr hle_add
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc_nonneg] at htoReal
    rw [ProbabilityTheory.probTvDist_def, tvDist]
    linarith
  · refine csSup_le hS_ne ?_
    rintro r ⟨A, hA, rfl⟩
    have hetv_eq : etvDist μ ν = 2 * ⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B :=
      MeasureTheory.etvDist_eq_two_mul_iSup_sub hmass
    have hsub_le : 2 * (μ A - ν A) ≤ etvDist μ ν := by
      rw [hetv_eq]
      gcongr
      exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν B) A hA
    have hetv_ne_top : etvDist μ ν ≠ ∞ := by
      have hbound : etvDist μ ν ≤ 2 * (1 : ℝ≥0∞) := by
        rw [MeasureTheory.etvDist_le_two_mul_iff hmass]
        intro B _
        calc μ B ≤ μ univ := measure_mono (subset_univ B)
          _ = 1 := measure_univ
          _ ≤ ν B + 1 := le_add_self
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.one_ne_top) hbound
    have htoReal := ENNReal.toReal_mono hetv_ne_top hsub_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
    have hdiff_le : μ.real A - ν.real A ≤ (μ A - ν A).toReal := by
      rcases le_total (ν A) (μ A) with hle | hle
      · rw [ENNReal.toReal_sub_of_le hle (measure_ne_top μ A)]
        rfl
      · have hle' : μ.real A ≤ ν.real A :=
          (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top ν A)).mpr hle
        linarith [ENNReal.toReal_nonneg (a := μ A - ν A)]
    rw [ProbabilityTheory.probTvDist_def, tvDist]
    linarith

private lemma measureReal_sub_le_probTvDist {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ ProbabilityTheory.probTvDist μ ν := by
  rw [probTvDist_eq_sSup_measureReal_sub]
  exact le_csSup (bddAbove_measureReal_sub μ ν) ⟨A, hA, rfl⟩

/-- **Pinsker's inequality** for `[0, 1]`-normalized total-variation distance: for probability
measures `μ` and `ν` with finite `klDiv μ ν`,
`probTvDist μ ν ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem probTvDist_le_sqrt_half_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    ProbabilityTheory.probTvDist μ ν ≤ √((klDiv μ ν).toReal / 2) := by
  have hetv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
    (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hetv
  have hsq : ProbabilityTheory.probTvDist μ ν ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
    rw [ProbabilityTheory.probTvDist_def, tvDist]
    nlinarith [sq_nonneg (etvDist μ ν).toReal]
  calc ProbabilityTheory.probTvDist μ ν
      = √(ProbabilityTheory.probTvDist μ ν ^ 2) :=
        (Real.sqrt_sq (ProbabilityTheory.probTvDist_nonneg μ ν)).symm
    _ ≤ √((klDiv μ ν).toReal / 2) := Real.sqrt_le_sqrt hsq

/-- **Bretagnolle–Huber inequality** for `[0, 1]`-normalized total-variation distance: for
probability measures `μ` and `ν` with finite `klDiv μ ν`,
`probTvDist μ ν ≤ √(1 - exp (-(klDiv μ ν).toReal))`. -/
theorem probTvDist_le_sqrt_one_sub_exp_neg_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    ProbabilityTheory.probTvDist μ ν ≤ √(1 - Real.exp (-(klDiv μ ν).toReal)) := by
  have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv (μ := μ) (ν := ν) hfin
  have hsq : ProbabilityTheory.probTvDist μ ν ^ 2 ≤ 1 - Real.exp (-(klDiv μ ν).toReal) := by
    rw [ProbabilityTheory.probTvDist_def]
    nlinarith
  calc ProbabilityTheory.probTvDist μ ν
      = √(ProbabilityTheory.probTvDist μ ν ^ 2) :=
        (Real.sqrt_sq (ProbabilityTheory.probTvDist_nonneg μ ν)).symm
    _ ≤ √(1 - Real.exp (-(klDiv μ ν).toReal)) := Real.sqrt_le_sqrt hsq

/-- Combined Pinsker and Bretagnolle–Huber inequality for `[0, 1]`-normalized total-variation
distance whenever `klDiv μ ν ≠ ∞`. -/
theorem probTvDist_le_pinskerBHFun_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    ProbabilityTheory.probTvDist μ ν ≤ pinskerBHFun (klDiv μ ν).toReal := by
  rw [pinskerBHFun_eq_min_sqrt]
  exact le_min (probTvDist_le_sqrt_half_toReal_klDiv hfin)
    (probTvDist_le_sqrt_one_sub_exp_neg_toReal_klDiv hfin)

/-- Unconditional combined Pinsker and Bretagnolle–Huber inequality for all probability measures
`μ` and `ν`, using the extended-real-valued profile `pinskerBHFunENNReal`. -/
theorem probTvDist_le_pinskerBHFunENNReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.probTvDist μ ν ≤ pinskerBHFunENNReal (klDiv μ ν) := by
  by_cases hfin : klDiv μ ν = ∞
  · rw [hfin, pinskerBHFunENNReal_top]
    exact ProbabilityTheory.probTvDist_le_one μ ν
  · rw [pinskerBHFunENNReal_of_ne_top hfin]
    exact probTvDist_le_pinskerBHFun_klDiv hfin

/-- Symmetrized combined Pinsker and Bretagnolle–Huber bound using `min (klDiv μ ν) (klDiv ν μ)`.
-/
theorem probTvDist_le_pinskerBHFunENNReal_min_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.probTvDist μ ν ≤ pinskerBHFunENNReal (min (klDiv μ ν) (klDiv ν μ)) := by
  rcases le_total (klDiv μ ν) (klDiv ν μ) with hle | hle
  · rw [min_eq_left hle]
    exact probTvDist_le_pinskerBHFunENNReal_klDiv
  · rw [min_eq_right hle, ProbabilityTheory.probTvDist_comm]
    exact probTvDist_le_pinskerBHFunENNReal_klDiv

/-- Eventwise combined Pinsker and Bretagnolle–Huber bound for any measurable event `A`. -/
theorem abs_measureReal_sub_le_pinskerBHFunENNReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ pinskerBHFunENNReal (klDiv μ ν) := by
  have h1 : μ.real A - ν.real A ≤ ProbabilityTheory.probTvDist μ ν :=
    measureReal_sub_le_probTvDist hA
  have h2 : ν.real A - μ.real A ≤ ProbabilityTheory.probTvDist μ ν := by
    rw [ProbabilityTheory.probTvDist_comm]
    exact measureReal_sub_le_probTvDist hA
  have habs : |μ.real A - ν.real A| ≤ ProbabilityTheory.probTvDist μ ν :=
    abs_le.mpr ⟨by linarith, h1⟩
  exact habs.trans probTvDist_le_pinskerBHFunENNReal_klDiv

end TVAndKLBounds

/-! ### Non-degenerate witnesses for both strict regimes -/

section Witnesses

/-- Concrete non-degenerate witness on `Bool` in the small-divergence regime
`0 < (klDiv μ ν).toReal < log 2`, where the Pinsker bound is strictly tighter than the
Bretagnolle–Huber bound. -/
theorem exists_pinsker_strictly_tighter_witness :
    ∃ (μ ν : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      klDiv μ ν ≠ ∞ ∧
      0 < (klDiv μ ν).toReal ∧
      (klDiv μ ν).toReal < Real.log 2 ∧
      0 < ProbabilityTheory.probTvDist μ ν ∧
      pinskerBHFun (klDiv μ ν).toReal = √((klDiv μ ν).toReal / 2) ∧
      √((klDiv μ ν).toReal / 2) < √(1 - Real.exp (-(klDiv μ ν).toReal)) := by
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false 1
  let ν : Measure Bool := bernoulliMeasure true false q
  have hq0 : (0 : ℝ) < (q : ℝ) := by norm_num [q]
  have hkl : klDiv μ ν = ENNReal.ofReal (Real.log (4 / 3)) := by
    have h1 : klDiv μ ν = binaryKL 1 q := (binaryKL_def 1 q).symm
    rw [h1, binaryKL_one_left hq0]
    congr 1
    have hinv : (q : ℝ)⁻¹ = (4 / 3 : ℝ) := by norm_num [q]
    rw [← Real.log_inv, hinv]
  have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hfin : klDiv μ ν ≠ ∞ := by
    rw [hkl]
    exact ENNReal.ofReal_ne_top
  have htoReal : (klDiv μ ν).toReal = Real.log (4 / 3) := by
    rw [hkl, ENNReal.toReal_ofReal hlog_pos.le]
  have hlt_log2 : (klDiv μ ν).toReal < Real.log 2 := by
    rw [htoReal]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hmem : (klDiv μ ν).toReal ∈ Set.Icc (0 : ℝ) (Real.log 2) :=
    ⟨by linarith [htoReal, hlog_pos], hlt_log2.le⟩
  have hstrict : (klDiv μ ν).toReal / 2 < 1 - Real.exp (-(klDiv μ ν).toReal) := by
    rw [htoReal, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    have hle : Real.log (4 / 3) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have htv_pos : 0 < ProbabilityTheory.probTvDist μ ν := by
    have hμt : μ.real {true} = 1 := by simp [μ]
    have hνt : ν.real {true} = 3 / 4 := by simp [ν, q]
    have hle := measureReal_sub_le_probTvDist (μ := μ) (ν := ν) (measurableSet_singleton true)
    linarith
  refine ⟨μ, ν, inferInstance, inferInstance, hfin, by linarith, hlt_log2, htv_pos,
    pinskerBHFun_eq_sqrt_half_of_le_log_two hmem, ?_⟩
  exact Real.sqrt_lt_sqrt (by linarith) hstrict

/-- Concrete non-degenerate witness on `Bool` in the large-divergence regime
`2 < (klDiv μ ν).toReal` with `klDiv μ ν ≠ ∞`, where the Bretagnolle–Huber bound is strictly
tighter than `1` and strictly tighter than the Pinsker bound. -/
theorem exists_bretagnolleHuber_strictly_tighter_witness :
    ∃ (μ ν : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      klDiv μ ν ≠ ∞ ∧
      2 < (klDiv μ ν).toReal ∧
      0 < ProbabilityTheory.probTvDist μ ν ∧
      pinskerBHFun (klDiv μ ν).toReal = √(1 - Real.exp (-(klDiv μ ν).toReal)) ∧
      √(1 - Real.exp (-(klDiv μ ν).toReal)) < 1 ∧
      1 < √((klDiv μ ν).toReal / 2) := by
  let q : unitInterval := ⟨1 / 9, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false 1
  let ν : Measure Bool := bernoulliMeasure true false q
  have hq0 : (0 : ℝ) < (q : ℝ) := by norm_num [q]
  have hkl : klDiv μ ν = ENNReal.ofReal (Real.log 9) := by
    have h1 : klDiv μ ν = binaryKL 1 q := (binaryKL_def 1 q).symm
    rw [h1, binaryKL_one_left hq0]
    congr 1
    have hinv : (q : ℝ)⁻¹ = (9 : ℝ) := by norm_num [q]
    rw [← Real.log_inv, hinv]
  have hlog_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hfin : klDiv μ ν ≠ ∞ := by
    rw [hkl]
    exact ENNReal.ofReal_ne_top
  have htoReal : (klDiv μ ν).toReal = Real.log 9 := by
    rw [hkl, ENNReal.toReal_ofReal hlog_pos.le]
  have hgt2 : 2 < (klDiv μ ν).toReal := by
    rw [htoReal, Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 9)]
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [he2]
    nlinarith [Real.exp_pos 1]
  have htv_pos : 0 < ProbabilityTheory.probTvDist μ ν := by
    have hμt : μ.real {true} = 1 := by simp [μ]
    have hνt : ν.real {true} = 1 / 9 := by simp [ν, q]
    have hle := measureReal_sub_le_probTvDist (μ := μ) (ν := ν) (measurableSet_singleton true)
    linarith
  have hbh_lt_one : √(1 - Real.exp (-(klDiv μ ν).toReal)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [Real.exp_pos (-(klDiv μ ν).toReal)]
  have hone_lt_pinsker : 1 < √((klDiv μ ν).toReal / 2) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √((klDiv μ ν).toReal / 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  refine ⟨μ, ν, inferInstance, inferInstance, hfin, hgt2, htv_pos,
    pinskerBHFun_eq_sqrt_one_sub_exp_of_two_le hgt2.le, hbh_lt_one, hone_lt_pinsker⟩

end Witnesses

end InformationTheory
