module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Catoni Comparator Function and Variational Binary KL Representation

The Catoni comparator function (Catoni, 2007) and its core analytic, probabilistic, and
information-theoretic properties used in PAC-Bayes generalization bounds:

* `ProbabilityTheory.catoniFunction`: the two-variable comparator
  `Φ_β(r, s) = -log (1 - (1 - e^(-β)) * s) - β * r`, together with its defining identity
  `catoniFunction_def`, boundary evaluations (`catoniFunction_zero_left`,
  `catoniFunction_zero_right`, `catoniFunction_one_right`), and reflection symmetry
  `catoniFunction_neg_beta`.
* `ProbabilityTheory.one_sub_one_sub_exp_mul_pos`, `ProbabilityTheory.convexOn_catoniFunction`,
  `ProbabilityTheory.continuousOn_catoniFunction`: strict positivity of the logarithmic argument
  on `[0, 1]`, joint convexity, and joint continuity on `ℝ × [0, 1]` for all `β : ℝ`.
* `ProbabilityTheory.convexOn_exp_mul_catoniFunction_mean`,
  `ProbabilityTheory.continuousOn_exp_mul_catoniFunction_mean`: convexity and continuity on the
  unit hypercube `[0, 1]^m` of the exponentiated comparator applied to the empirical mean.
* `ProbabilityTheory.integral_exp_neg_mul_bernoulliMeasure`,
  `ProbabilityTheory.integral_exp_catoniFunction_bernoulli_pi`: exact Bernoulli moment generating
  function identity showing `𝔼[exp(m · Φ_β(r̂, s))] = 1` under `m` i.i.d. `Ber(s)` draws.
* `ProbabilityTheory.catoniFunction_le_binaryKL`,
  `ProbabilityTheory.catoniFunction_le_zero_of_le`,
  `ProbabilityTheory.iSup_catoniFunction_pos_eq_zero_of_le`,
  `ProbabilityTheory.binaryKL_eq_iSup_catoniFunction_of_le`,
  `ProbabilityTheory.binaryKL_eq_iSup_catoniFunction`: the variational characterization of binary
  Kullback–Leibler divergence (Foong–Bruinsma–Burt–Turner, 2021, Lemma E.1) showing that
  `binaryKL r s = ⨆ β : ℝ, ENNReal.ofReal (catoniFunction β r s)` for all `r, s ∈ [0, 1]`,
  and restricting to `β > 0` recovers `binaryKL r s` precisely when `r ≤ s` while collapsing to
  `0` for `s ≤ r`.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Definition, Positivity, and Symmetry of the Catoni Comparator -/

/-- The Catoni comparator function at inverse temperature `β : ℝ` comparing empirical risk `r`
against true risk `s`:
`catoniFunction β r s = -Real.log (1 - (1 - Real.exp (-β)) * s) - β * r`. -/
def catoniFunction (β r s : ℝ) : ℝ :=
  -Real.log (1 - (1 - Real.exp (-β)) * s) - β * r

/-- Definitional unfolding of `catoniFunction`. -/
theorem catoniFunction_def (β r s : ℝ) :
    catoniFunction β r s = -Real.log (1 - (1 - Real.exp (-β)) * s) - β * r := by
  rfl

/-- For every inverse temperature `β : ℝ` and every `s ∈ [0, 1]`, the logarithmic argument
`1 - (1 - Real.exp (-β)) * s` is strictly positive. -/
theorem one_sub_one_sub_exp_mul_pos {β s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - (1 - Real.exp (-β)) * s := by
  have hrew : 1 - (1 - Real.exp (-β)) * s = (1 - s) + Real.exp (-β) * s := by ring
  rw [hrew]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · norm_num
  · have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have h2 : 0 < Real.exp (-β) * s := mul_pos (Real.exp_pos (-β)) hs0
    linarith

@[simp]
theorem catoniFunction_zero_left (r s : ℝ) : catoniFunction 0 r s = 0 := by
  simp [catoniFunction_def]

@[simp]
theorem catoniFunction_zero_right (β r : ℝ) : catoniFunction β r 0 = -(β * r) := by
  simp [catoniFunction_def]

@[simp]
theorem catoniFunction_one_right (β r : ℝ) : catoniFunction β r 1 = β * (1 - r) := by
  rw [catoniFunction_def]
  have h1 : 1 - (1 - Real.exp (-β)) * 1 = Real.exp (-β) := by ring
  rw [h1, Real.log_exp]
  ring

/-- Reflection symmetry of the Catoni comparator under negating the temperature `β` and reflecting
`r ↦ 1 - r`, `s ↦ 1 - s` for `s ∈ [0, 1]`. -/
@[simp]
theorem catoniFunction_neg_beta {β r s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    catoniFunction (-β) r s = catoniFunction β (1 - r) (1 - s) := by
  rw [catoniFunction_def, catoniFunction_def]
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have hpos : 0 < 1 - (1 - Real.exp (-β)) * (1 - s) := one_sub_one_sub_exp_mul_pos hs'
  have hfac :
      1 - (1 - Real.exp (- -β)) * s =
        Real.exp β * (1 - (1 - Real.exp (-β)) * (1 - s)) := by
    have hexp : Real.exp β * Real.exp (-β) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [neg_neg]
    calc
      1 - (1 - Real.exp β) * s = (1 - s) + Real.exp β * s := by ring
      _ = (Real.exp β * Real.exp (-β)) * (1 - s) + Real.exp β * s := by rw [hexp, one_mul]
      _ = Real.exp β * (1 - (1 - Real.exp (-β)) * (1 - s)) := by ring
  rw [hfac, Real.log_mul (Real.exp_pos β).ne' hpos.ne', Real.log_exp]
  ring

/-! ### 2. Convexity and Continuity Properties -/

/-- For every `β : ℝ`, the Catoni comparator `(r, s) ↦ catoniFunction β r s` is jointly convex
on `ℝ × [0, 1]`. -/
theorem convexOn_catoniFunction (β : ℝ) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ catoniFunction β p.1 p.2) := by
  refine ⟨convex_univ.prod (convex_Icc 0 1), ?_⟩
  intro p hp q hq a b ha hb hab
  simp only [catoniFunction_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hp_pos : 0 < 1 - (1 - Real.exp (-β)) * p.2 := one_sub_one_sub_exp_mul_pos hp.2
  have hq_pos : 0 < 1 - (1 - Real.exp (-β)) * q.2 := one_sub_one_sub_exp_mul_pos hq.2
  have haff :
      1 - (1 - Real.exp (-β)) * (a * p.2 + b * q.2) =
        a * (1 - (1 - Real.exp (-β)) * p.2) + b * (1 - (1 - Real.exp (-β)) * q.2) := by
    calc
      1 - (1 - Real.exp (-β)) * (a * p.2 + b * q.2)
          = (a + b) - (1 - Real.exp (-β)) * (a * p.2 + b * q.2) := by rw [hab]
      _ = a * (1 - (1 - Real.exp (-β)) * p.2) + b * (1 - (1 - Real.exp (-β)) * q.2) := by ring
  have hlog :
      a * Real.log (1 - (1 - Real.exp (-β)) * p.2) +
        b * Real.log (1 - (1 - Real.exp (-β)) * q.2) ≤
      Real.log (1 - (1 - Real.exp (-β)) * (a * p.2 + b * q.2)) := by
    rw [haff]
    simpa [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.2 hp_pos hq_pos ha hb hab
  linarith

/-- For every `β : ℝ`, the Catoni comparator `(r, s) ↦ catoniFunction β r s` is jointly
continuous on `ℝ × [0, 1]`. -/
theorem continuousOn_catoniFunction (β : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ catoniFunction β p.1 p.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
  have harg : Continuous (fun p : ℝ × ℝ ↦ 1 - (1 - Real.exp (-β)) * p.2) :=
    continuous_const.sub (continuous_const.mul continuous_snd)
  have hlog :
      ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (1 - (1 - Real.exp (-β)) * p.2))
        (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    harg.continuousOn.log fun p hp ↦ (one_sub_one_sub_exp_mul_pos hp.2).ne'
  have hlin : ContinuousOn (fun p : ℝ × ℝ ↦ β * p.1) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul continuous_fst).continuousOn
  convert hlog.neg.sub hlin using 1
  ext p
  simp [catoniFunction_def]

/-- The exponentiated Catoni comparator evaluated at the empirical mean of `m` coordinates is
convex on the unit hypercube `[0, 1]^m` for all `m : ℕ` and all `lam, β, s : ℝ`. -/
theorem convexOn_exp_mul_catoniFunction_mean (m : ℕ) (lam β s : ℝ) :
    ConvexOn ℝ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
      (fun x ↦ Real.exp (lam * catoniFunction β ((m : ℝ)⁻¹ * ∑ i, x i) s)) := by
  have hconv : Convex ℝ {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab
  refine ⟨hconv, ?_⟩
  intro x _ y _ a b ha hb hab
  have haff :
      lam * catoniFunction β ((m : ℝ)⁻¹ * ∑ i, (a • x + b • y) i) s =
        a * (lam * catoniFunction β ((m : ℝ)⁻¹ * ∑ i, x i) s) +
          b * (lam * catoniFunction β ((m : ℝ)⁻¹ * ∑ i, y i) s) := by
    simp only [catoniFunction_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    set L := Real.log (1 - (1 - Real.exp (-β)) * s)
    set Sx := ∑ i : Fin m, x i
    set Sy := ∑ i : Fin m, y i
    calc
      lam * (-L - β * ((m : ℝ)⁻¹ * (a * Sx + b * Sy)))
          = (a + b) * (lam * (-L)) - lam * β * (m : ℝ)⁻¹ * (a * Sx + b * Sy) := by
              rw [hab]; ring
      _ = a * (lam * (-L - β * ((m : ℝ)⁻¹ * Sx))) +
            b * (lam * (-L - β * ((m : ℝ)⁻¹ * Sy))) := by ring
  dsimp only
  rw [haff]
  simpa [smul_eq_mul] using
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- The exponentiated Catoni comparator evaluated at the empirical mean of `m` coordinates is
continuous on the unit hypercube `[0, 1]^m` for all `m : ℕ` and all `lam, β, s : ℝ`. -/
theorem continuousOn_exp_mul_catoniFunction_mean (m : ℕ) (lam β s : ℝ) :
    ContinuousOn
      (fun x : Fin m → ℝ ↦ Real.exp (lam * catoniFunction β ((m : ℝ)⁻¹ * ∑ i, x i) s))
      {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  have hsum : Continuous (fun x : Fin m → ℝ ↦ ∑ i, x i) := by fun_prop
  have hcat :
      Continuous (fun x : Fin m → ℝ ↦ catoniFunction β ((m : ℝ)⁻¹ * ∑ i, x i) s) := by
    have haux : Continuous
        (fun x : Fin m → ℝ ↦
          -Real.log (1 - (1 - Real.exp (-β)) * s) - β * ((m : ℝ)⁻¹ * ∑ i, x i)) :=
      continuous_const.sub (continuous_const.mul (continuous_const.mul hsum))
    convert haux using 1
    ext x
    simp [catoniFunction_def]
  exact (Real.continuous_exp.comp (continuous_const.mul hcat)).continuousOn

/-! ### 3. Exact Bernoulli Moment Generating Function Identity -/

/-- Exact exponential moment of `y ↦ Real.exp (-β * y)` under the real Bernoulli measure
`bernoulliMeasure (1 : ℝ) 0 s`. -/
theorem integral_exp_neg_mul_bernoulliMeasure (β : ℝ) (s : unitInterval) :
    ∫ y : ℝ, Real.exp (-β * y) ∂(bernoulliMeasure (1 : ℝ) 0 s) =
      1 - (1 - Real.exp (-β)) * (s : ℝ) := by
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul, mul_one, mul_zero, Real.exp_zero]
  ring

/-- Catoni's exact Bernoulli MGF identity: for `m > 0` i.i.d. `Ber(s)` variables with empirical
mean `r̂(x) = m⁻¹ ∑ i, x i`, we have `𝔼[exp(m · catoniFunction β r̂(x) s)] = 1`. -/
theorem integral_exp_catoniFunction_bernoulli_pi {m : ℕ} (hm : 0 < m) (β : ℝ)
    (s : unitInterval) :
    ∫ x : Fin m → ℝ,
      Real.exp ((m : ℝ) * catoniFunction β ((m : ℝ)⁻¹ * ∑ i, x i) s)
      ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 s) = 1 := by
  set c : ℝ := 1 - (1 - Real.exp (-β)) * (s : ℝ)
  have hc : 0 < c := one_sub_one_sub_exp_mul_pos s.2
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hrew :
      (fun x : Fin m → ℝ ↦
        Real.exp ((m : ℝ) * catoniFunction β ((m : ℝ)⁻¹ * ∑ i, x i) s)) =
      fun x : Fin m → ℝ ↦ c⁻¹ ^ m * ∏ i : Fin m, Real.exp (-β * x i) := by
    ext x
    rw [catoniFunction_def]
    have hmul :
        (m : ℝ) * (-Real.log c - β * ((m : ℝ)⁻¹ * ∑ i, x i)) =
          (m : ℝ) * (-Real.log c) + ∑ i : Fin m, (-β * x i) := by
      have hsum : ∑ i : Fin m, (-β * x i) = -(β * ∑ i : Fin m, x i) := by
        rw [← Finset.mul_sum, neg_mul]
      rw [hsum]
      field_simp [hm0]
      ring
    rw [hmul, Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hc, Real.exp_sum]
  rw [hrew, MeasureTheory.integral_const_mul]
  have hprod :
      ∫ x : Fin m → ℝ, ∏ i : Fin m, Real.exp (-β * x i)
        ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure (1 : ℝ) 0 s) =
      ∏ _i : Fin m, ∫ y : ℝ, Real.exp (-β * y) ∂(bernoulliMeasure (1 : ℝ) 0 s) :=
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin m) (y : ℝ) ↦ Real.exp (-β * y))
  rw [hprod]
  simp only [integral_exp_neg_mul_bernoulliMeasure, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]

/-! ### 4. Variational Characterization of Binary KL Divergence -/

/-- Helper algebraic lower bound: for `0 < s < 1`, the Catoni comparator is pointwise bounded
above by the binary KL formula `r * log (r / s) + (1 - r) * log ((1 - r) / (1 - s))`. -/
private theorem catoniFunction_le_binaryKL_real (β : ℝ) (r : unitInterval)
    {s : unitInterval} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    catoniFunction β r s ≤
      (r : ℝ) * Real.log ((r : ℝ) / (s : ℝ)) +
        (1 - (r : ℝ)) * Real.log ((1 - (r : ℝ)) / (1 - (s : ℝ))) := by
  set c : ℝ := 1 - (1 - Real.exp (-β)) * (s : ℝ)
  have hc : 0 < c := one_sub_one_sub_exp_mul_pos s.2
  have hs1' : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  have hc_eq : c = (s : ℝ) * Real.exp (-β) + (1 - (s : ℝ)) := by simp [c]; ring
  rw [catoniFunction_def]
  rcases eq_or_lt_of_le r.2.1 with hr0 | hr0
  · rw [← hr0]
    have hge : 1 ≤ c / (1 - (s : ℝ)) := by
      rw [one_le_div hs1']
      have : 0 < (s : ℝ) * Real.exp (-β) := mul_pos hs0 (Real.exp_pos (-β))
      linarith
    have hlog_nonneg : 0 ≤ Real.log (c / (1 - (s : ℝ))) := Real.log_nonneg hge
    rw [Real.log_div hc.ne' hs1'.ne'] at hlog_nonneg
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, one_mul, one_div, Real.log_inv,
      zero_add]
    linarith
  · rcases eq_or_lt_of_le r.2.2 with hr1 | hr1
    · rw [hr1]
      have hcexp : c * Real.exp β = (s : ℝ) + (1 - (s : ℝ)) * Real.exp β := by
        rw [hc_eq]
        have hexp : Real.exp (-β) * Real.exp β = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc
          ((s : ℝ) * Real.exp (-β) + (1 - (s : ℝ))) * Real.exp β
              = (s : ℝ) * (Real.exp (-β) * Real.exp β) + (1 - (s : ℝ)) * Real.exp β := by ring
          _ = (s : ℝ) + (1 - (s : ℝ)) * Real.exp β := by rw [hexp, mul_one]
      have hge : 1 ≤ (c * Real.exp β) / (s : ℝ) := by
        rw [one_le_div hs0, hcexp]
        have : 0 < (1 - (s : ℝ)) * Real.exp β := mul_pos hs1' (Real.exp_pos β)
        linarith
      have hlog_nonneg : 0 ≤ Real.log ((c * Real.exp β) / (s : ℝ)) := Real.log_nonneg hge
      rw [Real.log_div (mul_pos hc (Real.exp_pos β)).ne' hs0.ne',
        Real.log_mul hc.ne' (Real.exp_pos β).ne', Real.log_exp] at hlog_nonneg
      simp only [sub_self, zero_div, Real.log_zero, mul_zero, add_zero, one_mul, one_div,
        Real.log_inv]
      linarith
    · have hr1' : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
      set p1 : ℝ := (s : ℝ) * Real.exp (-β) / c
      set p0 : ℝ := (1 - (s : ℝ)) / c
      have hp1 : 0 < p1 := div_pos (mul_pos hs0 (Real.exp_pos (-β))) hc
      have hp0 : 0 < p0 := div_pos hs1' hc
      have hp_sum : p1 + p0 = 1 := by
        simp only [p1, p0, ← add_div, ← hc_eq, div_self hc.ne']
      have h1 : Real.log (p1 / (r : ℝ)) ≤ p1 / (r : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp1 hr0)
      have h0 : Real.log (p0 / (1 - (r : ℝ))) ≤ p0 / (1 - (r : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp0 hr1')
      have hmul1 : (r : ℝ) * Real.log (p1 / (r : ℝ)) ≤ p1 - (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hr0.le
        rwa [mul_sub, mul_div_cancel₀ _ hr0.ne', mul_one] at this
      have hmul0 : (1 - (r : ℝ)) * Real.log (p0 / (1 - (r : ℝ))) ≤ p0 - (1 - (r : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h0 hr1'.le
        rwa [mul_sub, mul_div_cancel₀ _ hr1'.ne', mul_one] at this
      have hcomb :
          (r : ℝ) * Real.log (p1 / (r : ℝ)) +
            (1 - (r : ℝ)) * Real.log (p0 / (1 - (r : ℝ))) ≤ 0 := by
        linarith
      have hlog1 :
          Real.log (p1 / (r : ℝ)) =
            -Real.log ((r : ℝ) / (s : ℝ)) - β - Real.log c := by
        have h1' : p1 / (r : ℝ) = ((s : ℝ) / (r : ℝ)) * (Real.exp (-β) / c) := by
          simp only [p1]; ring
        rw [h1', Real.log_mul (div_pos hs0 hr0).ne' (div_pos (Real.exp_pos (-β)) hc).ne',
          Real.log_div (Real.exp_pos (-β)).ne' hc.ne', Real.log_exp,
          ← Real.log_inv ((r : ℝ) / (s : ℝ)), inv_div]
        ring
      have hlog0 :
          Real.log (p0 / (1 - (r : ℝ))) =
            -Real.log ((1 - (r : ℝ)) / (1 - (s : ℝ))) - Real.log c := by
        have h0' : p0 / (1 - (r : ℝ)) = ((1 - (s : ℝ)) / (1 - (r : ℝ))) / c := by
          simp only [p0]; ring
        rw [h0', Real.log_div (div_pos hs1' hr1').ne' hc.ne',
          ← Real.log_inv ((1 - (r : ℝ)) / (1 - (s : ℝ))), inv_div]
      rw [hlog1, hlog0] at hcomb
      linarith

/-- For every inverse temperature `β : ℝ` and all `r, s ∈ [0, 1]`, the Catoni comparator
provides a lower bound on the binary Kullback–Leibler divergence `binaryKL r s`. -/
theorem catoniFunction_le_binaryKL (β : ℝ) (r s : unitInterval) :
    ENNReal.ofReal (catoniFunction β r s) ≤ InformationTheory.binaryKL r s := by
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
  · have hs_eq : s = 0 := Subtype.ext hs0.symm
    rw [hs_eq, InformationTheory.binaryKL_zero_right]
    split_ifs with hr
    · subst hr
      simp
    · exact le_top
  · rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
    · have hs_eq : s = 1 := Subtype.ext hs1
      rw [hs_eq, InformationTheory.binaryKL_one_right]
      split_ifs with hr
      · subst hr
        simp
      · exact le_top
    · rw [InformationTheory.binaryKL_of_pos_of_lt_one r hs0 hs1]
      exact ENNReal.ofReal_le_ofReal (catoniFunction_le_binaryKL_real β r hs0 hs1)

/-- For nonnegative inverse temperature `β ≥ 0` and `s ≤ r`, the Catoni comparator is
nonpositive. -/
theorem catoniFunction_le_zero_of_le {β : ℝ} (hβ : 0 ≤ β) {r s : unitInterval}
    (hrs : (s : ℝ) ≤ (r : ℝ)) :
    catoniFunction β r s ≤ 0 := by
  rw [catoniFunction_def]
  have hpos : 0 < 1 - (1 - Real.exp (-β)) * (s : ℝ) := one_sub_one_sub_exp_mul_pos s.2
  have hexp_conv :
      Real.exp (-β * (s : ℝ)) ≤ 1 - (1 - Real.exp (-β)) * (s : ℝ) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-β))
      (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    have h1 : (s : ℝ) * (-β) = -β * (s : ℝ) := by ring
    have h2 : 1 - (s : ℝ) + (s : ℝ) * Real.exp (-β) = 1 - (1 - Real.exp (-β)) * (s : ℝ) := by
      ring
    rwa [h1, h2] at h
  have hexp_mono : Real.exp (-β * (r : ℝ)) ≤ Real.exp (-β * (s : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hlog : -(β * (r : ℝ)) ≤ Real.log (1 - (1 - Real.exp (-β)) * (s : ℝ)) := by
    rw [Real.le_log_iff_exp_le hpos]
    have hneg : -(β * (r : ℝ)) = -β * (r : ℝ) := by ring
    rw [hneg]
    exact hexp_mono.trans hexp_conv
  linarith

/-- When `s ≤ r`, the supremum of `ENNReal.ofReal (catoniFunction β r s)` over strictly positive
temperatures `β > 0` vanishes identically. -/
theorem iSup_catoniFunction_pos_eq_zero_of_le {r s : unitInterval} (hrs : (s : ℝ) ≤ (r : ℝ)) :
    (⨆ β : {β : ℝ // 0 < β}, ENNReal.ofReal (catoniFunction β.1 r s)) = 0 := by
  refine le_antisymm ?_ zero_le
  refine iSup_le fun β ↦ ?_
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  exact catoniFunction_le_zero_of_le β.2.le hrs

/-- Exact attainment of the interior binary KL formula at the optimal positive temperature
`β₀ = log ((s * (1 - r)) / (r * (1 - s)))` when `0 < r < s < 1`. -/
private theorem catoniFunction_optimal_eq {r s : unitInterval} (hr0 : 0 < (r : ℝ))
    (hrs : (r : ℝ) < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      catoniFunction β₀ r s =
        (r : ℝ) * Real.log ((r : ℝ) / (s : ℝ)) +
          (1 - (r : ℝ)) * Real.log ((1 - (r : ℝ)) / (1 - (s : ℝ))) := by
  have hr1 : (r : ℝ) < 1 := hrs.trans hs1
  have hr1' : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
  have hs0 : 0 < (s : ℝ) := hr0.trans hrs
  have hs1' : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  set num : ℝ := (s : ℝ) * (1 - (r : ℝ))
  set den : ℝ := (r : ℝ) * (1 - (s : ℝ))
  have hnum : 0 < num := mul_pos hs0 hr1'
  have hden : 0 < den := mul_pos hr0 hs1'
  have hgt : 1 < num / den := by
    rw [one_lt_div hden]
    dsimp [num, den]
    nlinarith
  refine ⟨Real.log (num / den), Real.log_pos hgt, ?_⟩
  rw [catoniFunction_def]
  have hexp : Real.exp (-Real.log (num / den)) = den / num := by
    rw [Real.exp_neg, Real.exp_log (div_pos hnum hden), inv_div]
  have harg :
      1 - (1 - Real.exp (-Real.log (num / den))) * (s : ℝ) = (1 - (s : ℝ)) / (1 - (r : ℝ)) := by
    rw [hexp]
    dsimp [num, den]
    field_simp [hs0.ne', hr1'.ne']
    ring
  rw [harg]
  have hlog_ratio :
      Real.log (num / den) =
        -Real.log ((r : ℝ) / (s : ℝ)) + Real.log ((1 - (r : ℝ)) / (1 - (s : ℝ))) := by
    have hsplit : num / den = ((s : ℝ) / (r : ℝ)) * ((1 - (r : ℝ)) / (1 - (s : ℝ))) := by
      dsimp [num, den]
      field_simp [hr0.ne', hs1'.ne']
    rw [hsplit, Real.log_mul (div_pos hs0 hr0).ne' (div_pos hr1' hs1').ne',
      ← Real.log_inv ((r : ℝ) / (s : ℝ)), inv_div]
  have hlog_arg :
      -Real.log ((1 - (s : ℝ)) / (1 - (r : ℝ))) = Real.log ((1 - (r : ℝ)) / (1 - (s : ℝ))) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_arg, hlog_ratio]
  ring

/-- Restricted variational representation of binary KL divergence (Foong–Bruinsma–Burt–Turner,
2021, Lemma E.1): whenever `r ≤ s`, the binary KL divergence equals the supremum of the Catoni
comparator over strictly positive inverse temperatures `β > 0`. -/
theorem binaryKL_eq_iSup_catoniFunction_of_le {r s : unitInterval} (hrs : (r : ℝ) ≤ (s : ℝ)) :
    InformationTheory.binaryKL r s =
      ⨆ β : {β : ℝ // 0 < β}, ENNReal.ofReal (catoniFunction β.1 r s) := by
  refine le_antisymm ?_ (iSup_le fun β ↦ catoniFunction_le_binaryKL β.1 r s)
  rcases eq_or_lt_of_le hrs with heq | hlt
  · have hreq : r = s := Subtype.ext heq
    rw [hreq, InformationTheory.binaryKL_self]
    exact zero_le
  · have hs0 : 0 < (s : ℝ) := lt_of_le_of_lt r.2.1 hlt
    have hr1 : (r : ℝ) < 1 := lt_of_lt_of_le hlt s.2.2
    rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
    · have hs_eq : s = 1 := Subtype.ext hs1
      have hr_ne : r ≠ 1 := fun h ↦ hr1.ne (congrArg Subtype.val h)
      rw [hs_eq, InformationTheory.binaryKL_one_right,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne]
      rw [top_le_iff]
      refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
      have hr1' : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
      set β₀ : ℝ := ((M : ℝ) + 1) / (1 - (r : ℝ))
      have hβ₀ : 0 < β₀ := div_pos (by positivity) hr1'
      refine le_trans ?_ (le_iSup (fun β : {β : ℝ // 0 < β} ↦
        ENNReal.ofReal (catoniFunction β.1 r (1 : unitInterval))) ⟨β₀, hβ₀⟩)
      have hval : catoniFunction β₀ (r : ℝ) ((1 : unitInterval) : ℝ) = (M : ℝ) + 1 := by
        change catoniFunction β₀ (r : ℝ) 1 = (M : ℝ) + 1
        rw [catoniFunction_one_right]
        dsimp [β₀]
        exact div_mul_cancel₀ _ hr1'.ne'
      rw [hval, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rcases eq_or_lt_of_le r.2.1 with hr0 | hr0
      · have hr_eq : r = 0 := Subtype.ext hr0.symm
        rw [hr_eq, InformationTheory.binaryKL_zero_left hs1]
        have hs1' : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
        have h_tendsto :
            Tendsto
              (fun n : ℕ ↦
                ENNReal.ofReal (catoniFunction ((n : ℝ) + 1) ((0 : unitInterval) : ℝ) s))
              atTop (nhds (ENNReal.ofReal (-Real.log (1 - (s : ℝ))))) := by
          have h_nat : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h_exp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp h_nat
          have h_arg :
              Tendsto (fun n : ℕ ↦ 1 - (1 - Real.exp (-((n : ℝ) + 1))) * (s : ℝ))
                atTop (nhds (1 - (s : ℝ))) := by
            have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
              (((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp).mul_const (s : ℝ))
            simpa using h
          have h_log :
              Tendsto
                (fun n : ℕ ↦ -Real.log (1 - (1 - Real.exp (-((n : ℝ) + 1))) * (s : ℝ)))
                atTop (nhds (-Real.log (1 - (s : ℝ)))) :=
            ((Real.continuousAt_log hs1'.ne').tendsto.comp h_arg).neg
          exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_log).congr fun n ↦ by
            simp [catoniFunction_def]
        refine le_of_tendsto h_tendsto (Filter.Eventually.of_forall fun n ↦ ?_)
        exact le_iSup
          (fun β : {β : ℝ // 0 < β} ↦ ENNReal.ofReal (catoniFunction β.1 (0 : unitInterval) s))
          ⟨(n : ℝ) + 1, by positivity⟩
      · rw [InformationTheory.binaryKL_of_pos_of_lt_one r hs0 hs1]
        obtain ⟨β₀, hβ₀, hval⟩ := catoniFunction_optimal_eq hr0 hlt hs1
        rw [← hval]
        exact le_iSup
          (fun β : {β : ℝ // 0 < β} ↦ ENNReal.ofReal (catoniFunction β.1 r s)) ⟨β₀, hβ₀⟩

/-- Full variational representation of binary Kullback–Leibler divergence (Foong–Bruinsma–Burt–
Turner, 2021, Lemma E.1): for ALL `r, s ∈ [0, 1]`, `binaryKL r s` equals the unconstrained
supremum `⨆ β : ℝ, ENNReal.ofReal (catoniFunction β r s)`. -/
theorem binaryKL_eq_iSup_catoniFunction (r s : unitInterval) :
    InformationTheory.binaryKL r s =
      ⨆ β : ℝ, ENNReal.ofReal (catoniFunction β r s) := by
  refine le_antisymm ?_ (iSup_le fun β ↦ catoniFunction_le_binaryKL β r s)
  rcases le_total (r : ℝ) (s : ℝ) with hrs | hsr
  · rw [binaryKL_eq_iSup_catoniFunction_of_le hrs]
    exact iSup_le fun β ↦
      le_iSup (fun b : ℝ ↦ ENNReal.ofReal (catoniFunction b r s)) β.1
  · have hsym : (unitInterval.symm r : ℝ) ≤ (unitInterval.symm s : ℝ) := by
      simp only [unitInterval.coe_symm_eq]
      linarith
    rw [← InformationTheory.binaryKL_symm r s, binaryKL_eq_iSup_catoniFunction_of_le hsym]
    refine iSup_le fun β ↦ ?_
    have hneg :
        catoniFunction β.1 (unitInterval.symm r : ℝ) (unitInterval.symm s : ℝ) =
          catoniFunction (-β.1) (r : ℝ) (s : ℝ) := by
      simp only [unitInterval.coe_symm_eq]
      exact (catoniFunction_neg_beta s.2).symm
    rw [hneg]
    exact le_iSup (fun b : ℝ ↦ ENNReal.ofReal (catoniFunction b r s)) (-β.1)

end ProbabilityTheory
