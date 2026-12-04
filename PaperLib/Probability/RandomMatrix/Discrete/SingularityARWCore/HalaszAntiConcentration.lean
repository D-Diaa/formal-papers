module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Halász and Esseen–LCD Anti-Concentration for Finitely Supported Laws

This module develops reusable anti-concentration and tensorization machinery for linear
combinations of i.i.d. real random variables drawn from a non-degenerate finitely supported
probability law, proved entirely under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.exists_two_distinct_atoms_of_maxPointMass_lt_one`,
  `PaperLib.ProbabilityTheory.finiteSupport_moments`: distinct atoms, finite-sum integration,
  a.e. boundedness, and strict positivity of variance for finitely supported laws.
* `PaperLib.ProbabilityTheory.norm_charFun_le_exp_neg_one_sub_cos`,
  `PaperLib.ProbabilityTheory.norm_charFun_le_exp_neg_torusDist_sq`: symmetrized
  characteristic-function decay bounds.
* `PaperLib.ProbabilityTheory.levyConc_sum_iid_le_halasz_integral`,
  `PaperLib.ProbabilityTheory.levyConc_sum_iid_le_torusNorm_integral`: mean-shifted Halász
  Fourier energy anti-concentration bounds.
* `PaperLib.ProbabilityTheory.levyConc_sum_iid_le_of_leastCommonDenom`,
  `PaperLib.ProbabilityTheory.levyConc_sum_iid_le_of_leastCommonDenom_smul`: mean-shifted
  Esseen–LCD small-ball anti-concentration bounds for unit-vector linear combinations.
* `PaperLib.ProbabilityTheory.exists_levyConc_lt_one_of_maxPointMass_lt_one`: uniform
  constant-radius anti-concentration via symmetrized fourth-moment Paley–Zygmund.
* `PaperLib.ProbabilityTheory.measureReal_sum_sq_le_of_levyConc`,
  `PaperLib.ProbabilityTheory.measureReal_sum_sq_le_of_lt_one`,
  `PaperLib.ProbabilityTheory.exists_measureReal_sum_sq_le_of_lt_one`: Rudelson–Vershynin
  tensorization bounds for sums of squares of independent variables.
* `PaperLib.ProbabilityTheory.not_exists_two_distinct_atoms_dirac`: sharpness on `Measure.dirac 0`.

## References

* G. Halász, *Estimates for the concentration function of combinatorial number theory and
  probability*, Period. Math. Hungar. 8 (1977), 197–211.
* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Adv. Math. 218 (2008), 600–633.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finitely supported non-degenerate discrete laws -/

section FiniteSupport

private lemma sum_measureReal_singleton_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∑ s ∈ S, μ.real {s} = 1 := by
  have h1 : μ (S : Set ℝ) = 1 :=
    (prob_compl_eq_zero_iff (μ := μ) (s := (S : Set ℝ)) S.measurableSet).mp hsupp
  rw [← measureReal_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a), show (⋃ a ∈ S, ({a} : Set ℝ)) = (S : Set ℝ) by ext; simp]
  simp [Measure.real, h1]

/-- Any finitely supported probability measure on `ℝ` with `maxPointMass μ < 1` possesses two
distinct atoms in its support with strictly positive mass. -/
theorem exists_two_distinct_atoms_of_maxPointMass_lt_one (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ}
    (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ s₁ s₂ : ℝ, s₁ ∈ S ∧ s₂ ∈ S ∧ s₁ ≠ s₂ ∧ 0 < μ.real {s₁} ∧ 0 < μ.real {s₂} := by
  have hsum : ∑ s ∈ S, μ.real {s} = 1 := sum_measureReal_singleton_eq_one μ hsupp
  have hex1 : ∃ s₁ ∈ S, 0 < μ.real {s₁} := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun s hs ↦ le_antisymm (hall s hs) measureReal_nonneg]
  obtain ⟨s₁, hs₁S, hp₁⟩ := hex1
  have hp₁_lt : μ.real {s₁} < 1 := (measureReal_singleton_le_maxPointMass μ s₁).trans_lt hμ_lt
  have hsum_erase : ∑ s ∈ S.erase s₁, μ.real {s} = 1 - μ.real {s₁} := by
    linarith [Finset.add_sum_erase S (fun s ↦ μ.real {s}) hs₁S]
  have hex2 : ∃ s₂ ∈ S.erase s₁, 0 < μ.real {s₂} := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun s hs ↦ le_antisymm (hall s hs) measureReal_nonneg]
  obtain ⟨s₂, hs₂E, hp₂⟩ := hex2
  exact ⟨s₁, s₂, hs₁S, Finset.mem_of_mem_erase hs₂E, (Finset.ne_of_mem_erase hs₂E).symm, hp₁, hp₂⟩

/-- Every function `f : ℝ → E` into a normed additive commutative group is Bochner integrable with
respect to any finite measure supported on a finite set `S : Finset ℝ`. -/
theorem integrable_of_finset_support {E : Type*} [NormedAddCommGroup E]
    (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0)
    (f : ℝ → E) :
    Integrable f μ := by
  have hmeas_sum : StronglyMeasurable
      (fun x : ℝ ↦ ∑ s ∈ S, ({s} : Set ℝ).indicator (fun _ ↦ f s) x) :=
    Finset.stronglyMeasurable_fun_sum S fun s _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton s)
  have hmem : ∀ᵐ x ∂μ, x ∈ (S : Set ℝ) := by rw [ae_iff]; exact hsupp
  have hae : (fun x : ℝ ↦ ∑ s ∈ S, ({s} : Set ℝ).indicator (fun _ ↦ f s) x) =ᵐ[μ] f := by
    filter_upwards [hmem] with x hx
    rw [Finset.sum_eq_single x (fun s _ hsx ↦ by
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hsx.symm)])
      (fun hx' ↦ absurd (Finset.mem_coe.mp hx) hx')]; simp
  exact Integrable.of_bound (hmeas_sum.aestronglyMeasurable.congr hae) (∑ s ∈ S, ‖f s‖)
    (hmem.mono fun x hx ↦ Finset.single_le_sum (fun s _ ↦ norm_nonneg (f s)) (Finset.mem_coe.mp hx))

/-- Bochner integral against a finite measure supported on `S : Finset ℝ` equals the finite
weighted sum over `S`. -/
theorem integral_eq_sum_of_finset_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Finset ℝ}
    (hsupp : μ (S : Set ℝ)ᶜ = 0) (f : ℝ → E) :
    ∫ x, f x ∂μ = ∑ s ∈ S, μ.real {s} • f s := by
  have hint : Integrable f μ := integrable_of_finset_support μ hsupp f
  rw [← integral_add_compl S.measurableSet hint, Measure.restrict_eq_zero.mpr hsupp,
    integral_zero_measure, add_zero, show (S : Set ℝ) = ⋃ s ∈ S, ({s} : Set ℝ) by ext; simp,
    integral_biUnion_finset S (fun s _ ↦ measurableSet_singleton s)
      (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ hint.integrableOn)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_singleton s)
    (fun x hx ↦ congrArg f (Set.mem_singleton_iff.mp hx)), setIntegral_const]

/-- Any finite measure supported on a finite set `S : Finset ℝ` is almost everywhere bounded by a
strictly positive constant `B > 0`. -/
theorem exists_ae_abs_le_of_finset_support (μ : Measure ℝ) {S : Finset ℝ}
    (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ B > 0, ∀ᵐ x ∂μ, |x| ≤ B := by
  refine ⟨1 + ∑ s ∈ S, |s|, by positivity, ?_⟩
  have hmem : ∀ᵐ x ∂μ, x ∈ (S : Set ℝ) := by rw [ae_iff]; exact hsupp
  exact hmem.mono fun x hx ↦ by
    linarith [Finset.single_le_sum (fun s _ ↦ abs_nonneg s) (Finset.mem_coe.mp hx)]

/-- Any finitely supported probability measure on `ℝ` with `maxPointMass μ < 1` has strictly
positive variance. -/
theorem integral_sq_sub_mean_pos_of_maxPointMass_lt_one (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ}
    (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    0 < ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hne, hp₁, hp₂⟩ :=
    exists_two_distinct_atoms_of_maxPointMass_lt_one μ hμ_lt hsupp
  set m : ℝ := ∫ y, y ∂μ
  rw [integral_eq_sum_of_finset_support μ hsupp]; simp only [smul_eq_mul]
  have hnn : ∀ s ∈ S, 0 ≤ μ.real {s} * (s - m) ^ 2 := fun s _ ↦
    mul_nonneg measureReal_nonneg (sq_nonneg _)
  by_cases h1 : s₁ = m
  · exact (mul_pos hp₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr (by rwa [← h1, ne_comm])))).trans_le
      (Finset.single_le_sum hnn hs₂)
  · exact (mul_pos hp₁ (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))).trans_le
      (Finset.single_le_sum hnn hs₁)

/-- Summary of finite-support moment properties: first and second moment integrability,
almost-everywhere boundedness, and strict positivity of variance when `maxPointMass μ < 1`. -/
theorem finiteSupport_moments (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Finset ℝ}
    (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    Integrable (id : ℝ → ℝ) μ ∧
      Integrable (fun x : ℝ ↦ x ^ 2) μ ∧
      (∃ B > 0, ∀ᵐ x ∂μ, |x| ≤ B) ∧
      (maxPointMass μ < 1 → 0 < ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ) :=
  ⟨integrable_of_finset_support μ hsupp id,
    integrable_of_finset_support μ hsupp (fun x : ℝ ↦ x ^ 2),
    exists_ae_abs_le_of_finset_support μ hsupp,
    fun hlt ↦ integral_sq_sub_mean_pos_of_maxPointMass_lt_one μ hlt hsupp⟩

end FiniteSupport

/-! ### 2. Symmetrized characteristic-function bounds and Halász energy -/

section HalaszFourier

private lemma cos_add_int_mul_two_pi (x : ℝ) (k : ℤ) :
    Real.cos (x + k * (2 * Real.pi)) = Real.cos x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_two_pi, ih]
  | pred m ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, Real.cos_sub_two_pi, ih]

/-- Sharp quadratic torus-distance lower bound on `1 - cos(2π y)`: for every `y : ℝ`,
`8 * torusDist y ^ 2 ≤ 1 - Real.cos (2 * Real.pi * y)`. -/
theorem eight_mul_torusDist_sq_le_one_sub_cos_two_pi (y : ℝ) :
    8 * torusDist y ^ 2 ≤ 1 - Real.cos (2 * Real.pi * y) := by
  let k : ℤ := round y
  set z : ℝ := y - k
  have hz_abs : |z| = torusDist y := (torusDist_def y).symm
  have hz_le : |z| ≤ 1 / 2 := hz_abs.trans_le (torusDist_le_half y)
  have hper : Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * z) := by
    rw [show 2 * Real.pi * y = 2 * Real.pi * z + k * (2 * Real.pi) by dsimp [z]; ring,
      cos_add_int_mul_two_pi]
  have hcos_eq : 1 - Real.cos (2 * Real.pi * z) = 2 * Real.sin (Real.pi * |z|) ^ 2 := by
    rw [show 2 * Real.pi * z = 2 * (Real.pi * z) by ring, Real.cos_two_mul, Real.cos_sq']
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0]; ring
    · rw [abs_of_neg hz0, mul_neg, Real.sin_neg]; ring
  have hsin_ge : 2 * |z| ≤ Real.sin (Real.pi * |z|) := by
    have h0 : 0 ≤ Real.pi * |z| := mul_nonneg Real.pi_pos.le (abs_nonneg z)
    have h1 : Real.pi * |z| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin h0 h1
    have hEq : 2 / Real.pi * (Real.pi * |z|) = 2 * |z| := by field_simp [Real.pi_ne_zero]
    linarith
  have hsq : 4 * |z| ^ 2 ≤ Real.sin (Real.pi * |z|) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |z|) hsin_ge 2
    linarith
  rw [hper, hcos_eq, ← hz_abs]
  linarith

private lemma norm_charFun_sq_eq_integral_cos (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * (t * x : ℝ)) ∂μ‖ ^ 2 =
      ∫ p : ℝ × ℝ, Real.cos (2 * Real.pi * t * (p.1 - p.2)) ∂(μ.prod μ) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (t * x : ℝ))
  have hφ_norm : ∀ x : ℝ, ‖φ x‖ = 1 := fun x ↦ by
    dsimp [φ]
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((t * x : ℝ) : ℂ) =
        ((2 * Real.pi * (t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hφ_cont : Continuous φ := by
    dsimp [φ]; fun_prop
  have hφ_int : Integrable φ μ :=
    Integrable.of_bound hφ_cont.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ (hφ_norm x).le)
  have hconj_int : Integrable (fun y ↦ starRingEnd ℂ (φ y)) μ :=
    Integrable.of_bound (continuous_star.comp hφ_cont).aestronglyMeasurable 1
      (ae_of_all μ fun y ↦ by simp [hφ_norm y])
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * starRingEnd ℂ (φ p.2)) (μ.prod μ) :=
    hφ_int.mul_prod hconj_int
  have hsq : ‖∫ x, φ x ∂μ‖ ^ 2 = ((∫ x, φ x ∂μ) * starRingEnd ℂ (∫ y, φ y ∂μ)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq, ← integral_conj, ← integral_prod_mul (μ := μ) (ν := μ) φ (fun y ↦ starRingEnd ℂ (φ y))]
  change Complex.reCLM (∫ p : ℝ × ℝ, φ p.1 * starRingEnd ℂ (φ p.2) ∂(μ.prod μ)) = _
  rw [← Complex.reCLM.integral_comp_comm hprod_int]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp [φ, Complex.reCLM]
  rw [← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((t * p.1 : ℝ) : ℂ) +
      (2 : ℂ) * Real.pi * (-Complex.I) * ((t * p.2 : ℝ) : ℂ) =
      ((2 * Real.pi * t * (p.1 - p.2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

/-- **Symmetrized characteristic-function decay bound** for any probability measure `μ` on `ℝ`
with two distinct points `s₁ ≠ s₂`. -/
theorem norm_charFun_le_exp_neg_one_sub_cos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂) (t : ℝ) :
    ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * (t * x : ℝ)) ∂μ‖ ≤
      Real.exp (-μ.real {s₁} * μ.real {s₂} * (1 - Real.cos (2 * Real.pi * t * (s₁ - s₂)))) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ 1 - Real.cos (2 * Real.pi * t * (p.1 - p.2))
  have hg_nn : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_int : Integrable g (μ.prod μ) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn p)]
      linarith [Real.neg_one_le_cos (2 * Real.pi * t * (p.1 - p.2))])
  have h1_sub : 1 - ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * (t * x : ℝ)) ∂μ‖ ^ 2 =
      ∫ p : ℝ × ℝ, g p ∂(μ.prod μ) := by
    rw [norm_charFun_sq_eq_integral_cos μ t]
    have hcos_int : Integrable (fun p : ℝ × ℝ ↦ Real.cos (2 * Real.pi * t * (p.1 - p.2)))
        (μ.prod μ) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsub := integral_sub (integrable_const (1 : ℝ)) hcos_int
    simpa [g, probReal_univ] using hsub.symm
  let A : Set (ℝ × ℝ) := {(s₁, s₂)} ∪ {(s₂, s₁)}
  have hdisj : Disjoint ({(s₁, s₂)} : Set (ℝ × ℝ)) {(s₂, s₁)} := by
    rw [Set.disjoint_singleton]
    intro heq
    exact hne (congrArg Prod.fst heq)
  have hmeas2 : MeasurableSet ({(s₂, s₁)} : Set (ℝ × ℝ)) := measurableSet_singleton _
  have hpair_prod : ∀ a b : ℝ, (μ.prod μ).real {(a, b)} = μ.real {a} * μ.real {b} := fun a b ↦ by
    have hprod_eq : ({(a, b)} : Set (ℝ × ℝ)) = ({a} : Set ℝ) ×ˢ ({b} : Set ℝ) := by
      ext ⟨x, y⟩; simp
    rw [hprod_eq, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hg_symm : g (s₂, s₁) = g (s₁, s₂) := by
    dsimp [g]
    rw [show 2 * Real.pi * t * (s₂ - s₁) = -(2 * Real.pi * t * (s₁ - s₂)) by ring, Real.cos_neg]
  have hsing_int : ∀ q : ℝ × ℝ,
      ∫ p in ({q} : Set (ℝ × ℝ)), g p ∂(μ.prod μ) = (μ.prod μ).real {q} * g q := fun q ↦ by
    rw [setIntegral_congr_fun (measurableSet_singleton q)
      (fun p hp ↦ congrArg g (Set.mem_singleton_iff.mp hp)), setIntegral_const, smul_eq_mul]
  have hlow : 2 * μ.real {s₁} * μ.real {s₂} * g (s₁, s₂) ≤ ∫ p : ℝ × ℝ, g p ∂(μ.prod μ) := by
    calc 2 * μ.real {s₁} * μ.real {s₂} * g (s₁, s₂)
        = (μ.prod μ).real {(s₁, s₂)} * g (s₁, s₂) + (μ.prod μ).real {(s₂, s₁)} * g (s₂, s₁) := by
          rw [hpair_prod s₁ s₂, hpair_prod s₂ s₁, hg_symm]; ring
      _ = (∫ p in ({(s₁, s₂)} : Set (ℝ × ℝ)), g p ∂(μ.prod μ)) +
            ∫ p in ({(s₂, s₁)} : Set (ℝ × ℝ)), g p ∂(μ.prod μ) := by
          rw [hsing_int, hsing_int]
      _ = ∫ p in A, g p ∂(μ.prod μ) :=
          (setIntegral_union hdisj hmeas2 hg_int.integrableOn hg_int.integrableOn).symm
      _ ≤ ∫ p : ℝ × ℝ, g p ∂(μ.prod μ) :=
          setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
  have hsq_le : ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * (t * x : ℝ)) ∂μ‖ ^ 2 ≤
      Real.exp (-2 * μ.real {s₁} * μ.real {s₂} * g (s₁, s₂)) := by
    have h1 : ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * (t * x : ℝ)) ∂μ‖ ^ 2 ≤
        1 - 2 * μ.real {s₁} * μ.real {s₂} * g (s₁, s₂) := by linarith
    have h2 := Real.add_one_le_exp (-2 * μ.real {s₁} * μ.real {s₂} * g (s₁, s₂))
    linarith
  have hsq_rhs : Real.exp (-2 * μ.real {s₁} * μ.real {s₂} * g (s₁, s₂)) =
      (Real.exp (-μ.real {s₁} * μ.real {s₂} * g (s₁, s₂))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq_rhs] at hsq_le
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at hsqrt

/-- **Torus-distance characteristic-function decay bound** for any probability measure `μ` on `ℝ`
with two distinct points `s₁ ≠ s₂`. -/
theorem norm_charFun_le_exp_neg_torusDist_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂) (t : ℝ) :
    ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * (t * x : ℝ)) ∂μ‖ ≤
      Real.exp (-8 * μ.real {s₁} * μ.real {s₂} * torusDist (t * (s₁ - s₂)) ^ 2) := by
  refine (norm_charFun_le_exp_neg_one_sub_cos μ hne t).trans (Real.exp_le_exp.mpr ?_)
  have h8 := eight_mul_torusDist_sq_le_one_sub_cos_two_pi (t * (s₁ - s₂))
  have hpp : 0 ≤ μ.real {s₁} * μ.real {s₂} := mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [show 2 * Real.pi * t * (s₁ - s₂) = 2 * Real.pi * (t * (s₁ - s₂)) by ring]
  nlinarith

private lemma norm_charFun_sum_iid_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ}
    (hX : IsIIDVec P X μ) (v : Fin n → ℝ) (θ : ℝ) :
    ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        ((∑ j : Fin n, X ω j * v j : ℝ) : ℂ)) ∂P‖ =
      ∏ j : Fin n, ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * ((θ * v j * x : ℝ) : ℂ)) ∂μ‖ := by
  let f : Fin n → Ω → ℂ :=
    fun j ω ↦ Complex.exp (2 * Real.pi * Complex.I * ((θ * v j * X ω j : ℝ) : ℂ))
  have hfun : (fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
      ((∑ j : Fin n, X ω j * v j : ℝ) : ℂ))) = fun ω ↦ ∏ j : Fin n, f j ω := by
    ext ω
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hindep : iIndepFun f P :=
    hX.indep_coords.comp (fun j x ↦ Complex.exp (2 * Real.pi * Complex.I * ((θ * v j * x : ℝ) : ℂ)))
      fun j ↦ by fun_prop
  have hmeas : ∀ j : Fin n, AEStronglyMeasurable (f j) P := fun j ↦
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((θ * v j * x : ℝ) : ℂ))).measurable.comp
      (hX.measurable_coord j)).aestronglyMeasurable
  rw [hfun, hindep.integral_fun_prod_eq_prod_integral hmeas, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmap : ∫ ω, f j ω ∂P =
      ∫ x, Complex.exp (2 * Real.pi * Complex.I * ((θ * v j * x : ℝ) : ℂ)) ∂μ := by
    rw [← hX.map_coord j, integral_map (hX.aemeasurable_coord j)]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((θ * v j * x : ℝ) : ℂ))).aestronglyMeasurable
  rw [hmap]

private lemma continuous_charFun_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) :
    Continuous
      (fun θ : ℝ ↦ ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z ω : ℂ)) ∂P) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun θ ↦ ?_) (fun θ ↦ ?_)
    (integrable_const 1) (ae_of_all P fun ω ↦ by fun_prop)
  · exact (((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))).measurable).comp
      hZ).aestronglyMeasurable
  · refine ae_of_all P fun ω ↦ ?_
    rw [show (2 : ℂ) * Real.pi * Complex.I * (θ : ℂ) * (Z ω : ℂ) =
        ((2 * Real.pi * θ * Z ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

private lemma esseen_levyConc_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {δ : ℝ} (hδ : 0 < δ) :
    levyConc Z P δ ≤ 8 * δ * ∫ θ in Set.Icc (-δ⁻¹) δ⁻¹,
      ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z ω : ℂ)) ∂P‖ := by
  refine levyConc_le_of_forall fun t ↦ ?_
  set T : ℝ := Real.pi / δ; have hT : 0 < T := div_pos Real.pi_pos hδ
  have hE : MeasurableSet {ω | |Z ω - t| ≤ δ} :=
    measurableSet_le (continuous_abs.measurable.comp (hZ.sub_const t)) measurable_const
  have hfk_int : Integrable (fun ω ↦ fejerSincKernel T (Z ω - t)) P :=
    (integrable_const (T / (2 * Real.pi))).mono'
      (((continuous_fejerSincKernel T).measurable.comp (hZ.sub_const t)).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (fejerSincKernel_nonneg hT.le _)]
        exact fejerSincKernel_le_div_two_pi hT.le _)
  have hstep1 : P.real {ω | |Z ω - t| ≤ δ} ≤ 8 * δ * ∫ ω, fejerSincKernel T (Z ω - t) ∂P := by
    rw [← integral_indicator_one hE, ← integral_const_mul]
    refine integral_mono ((integrable_const 1).indicator hE) (hfk_int.const_mul _) fun ω ↦ ?_
    by_cases hω : |Z ω - t| ≤ δ
    · rw [Set.indicator_of_mem hω, fejerSincKernel_def]
      have h8T : 8 * δ * (T / (2 * Real.pi)) = 4 := by
        dsimp [T]; field_simp [hδ.ne', Real.pi_pos.ne']; ring
      have hsinc : 2 / Real.pi ≤ Real.sinc (T * (Z ω - t) / 2) := by
        set u : ℝ := T * (Z ω - t) / 2
        have hu : |u| ≤ Real.pi / 2 := by
          dsimp [u, T]
          rw [abs_div, abs_mul, abs_of_pos (div_pos Real.pi_pos hδ),
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω (by positivity))
            two_pos.le).trans_eq (by field_simp [hδ.ne'])
        by_cases hu0 : u = 0
        · rw [hu0, Real.sinc_zero]
          exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
        · have hsc : Real.sinc u = Real.sin |u| / |u| := by
            rw [Real.sinc_of_ne_zero hu0]
            rcases le_or_gt 0 u with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq]
          rw [hsc, le_div_iff₀ (abs_pos.mpr hu0)]; exact Real.mul_le_sin (abs_nonneg u) hu
      have h4 : 1 ≤ 4 * (2 / Real.pi) ^ 2 := by
        have := Real.pi_lt_four
        rw [div_pow, ← mul_div_assoc, one_le_div (sq_pos_of_pos Real.pi_pos)]
        nlinarith [Real.pi_pos]
      calc (1 : ℝ) ≤ 4 * (2 / Real.pi) ^ 2 := h4
        _ ≤ 4 * Real.sinc (T * (Z ω - t) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsinc 2) (by norm_num)
        _ = 8 * δ * (T / (2 * Real.pi) * Real.sinc (T * (Z ω - t) / 2) ^ 2) := by
            rw [← mul_assoc, h8T]
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (by positivity) (fejerSincKernel_nonneg hT.le _)
  let μT : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let g : ℝ → ℝ := fun θ ↦ ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z ω : ℂ)) ∂P‖
  have hg_cont : Continuous g := (continuous_charFun_real hZ).norm
  let F : Ω → ℝ → ℝ := fun ω u ↦ max 0 (min 1 (1 - u / T)) * Real.cos (u * (Z ω - t))
  have hF_meas : Measurable (Function.uncurry F) := by
    have : Measurable fun p : Ω × ℝ ↦ Z p.1 := hZ.comp measurable_fst; fun_prop
  have hF_int : Integrable (Function.uncurry F) (P.prod μT) :=
    ((integrable_const (1 : ℝ)).mul_prod
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))).mono'
      hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, one_mul]
        have h1 : |max 0 (min 1 (1 - p.2 / T))| ≤ 1 :=
          abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min 1 (1 - p.2 / T))],
            max_le zero_le_one (min_le_left _ _)⟩
        exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one (1 : ℝ)))
  have hkern (ω : Ω) : fejerSincKernel T (Z ω - t) = Real.pi⁻¹ * ∫ u, F ω u ∂μT := by
    rw [fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos T (Z ω - t),
      intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    refine congrArg (Real.pi⁻¹ * ·) (setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_)
    have h0 : 0 ≤ 1 - u / T := sub_nonneg.mpr ((div_le_one hT).mpr hu.2)
    have h1 : 1 - u / T ≤ 1 := sub_le_self 1 (div_nonneg hu.1 hT.le)
    simp [F, min_eq_right h1, max_eq_right h0]
  have hinner (u : ℝ) : ∫ ω, F ω u ∂P ≤ g (u / (2 * Real.pi)) := by
    dsimp only [F]; rw [integral_const_mul]
    let z₁ : ℂ := Complex.exp ((-(u * t) : ℝ) * Complex.I)
    let z₂ : Ω → ℂ :=
      fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (u / (2 * Real.pi) : ℝ) * (Z ω : ℂ))
    have hz₂_meas : Measurable z₂ := by dsimp [z₂]; fun_prop
    have hz₂ : Integrable z₂ P := (integrable_const (1 : ℝ)).mono' hz₂_meas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        dsimp [z₂]
        rw [show (2 : ℂ) * Real.pi * Complex.I * (u / (2 * Real.pi) : ℝ) * (Z ω : ℂ) =
          ((2 * Real.pi * (u / (2 * Real.pi)) * Z ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
    have hre (ω : Ω) : Real.cos (u * (Z ω - t)) = (z₁ * z₂ ω).re := by
      dsimp [z₁, z₂]; rw [← Complex.exp_add]
      have h2p : 2 * Real.pi * (u / (2 * Real.pi)) = u := mul_div_cancel₀ u Real.two_pi_pos.ne'
      have harg : (-(u * t) : ℝ) * Complex.I +
          2 * Real.pi * Complex.I * (u / (2 * Real.pi) : ℝ) * (Z ω : ℂ) =
          ((u * (Z ω - t) : ℝ) : ℂ) * Complex.I := by
        rw [show (2 : ℂ) * Real.pi * Complex.I * (u / (2 * Real.pi) : ℝ) =
          ((2 * Real.pi * (u / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I by push_cast; ring, h2p]
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    simp_rw [hre]
    have hlin : ∫ ω, (z₁ * z₂ ω).re ∂P = (z₁ * ∫ ω, z₂ ω ∂P).re := by
      change ∫ ω, Complex.reCLM (z₁ * z₂ ω) ∂P = _
      rw [Complex.reCLM.integral_comp_comm (hz₂.const_mul z₁)]; change (∫ ω, z₁ * z₂ ω ∂P).re = _
      rw [integral_const_mul]
    rw [hlin]
    have h1 : (z₁ * ∫ ω, z₂ ω ∂P).re ≤ g (u / (2 * Real.pi)) :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    by_cases hp : 0 ≤ (z₁ * ∫ ω, z₂ ω ∂P).re
    · exact (mul_le_of_le_one_left hp (max_le zero_le_one (min_le_left _ _))).trans h1
    · exact (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _)
        (le_of_not_ge hp)).trans (norm_nonneg _)
  have hchg : Real.pi⁻¹ * ∫ u, g (u / (2 * Real.pi)) ∂μT = 2 * ∫ θ in (0 : ℝ)..(2 * δ)⁻¹, g θ := by
    change Real.pi⁻¹ * ∫ u in Set.Icc 0 T, g (u / (2 * Real.pi)) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    have hm := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T) (c :=
      (2 * Real.pi)⁻¹)
      g (inv_ne_zero Real.two_pi_pos.ne')
    simp only [inv_inv, mul_zero, smul_eq_mul] at hm
    rw [show (fun x : ℝ ↦ g (x / (2 * Real.pi))) = fun x ↦ g ((2 * Real.pi)⁻¹ * x) by ext; ring_nf,
      hm, show (2 * Real.pi)⁻¹ * T = (2 * δ)⁻¹ by dsimp [T]; field_simp [Real.pi_pos.ne', hδ.ne'],
      ← mul_assoc]
    congr 1; field_simp [Real.pi_pos.ne']
  have hsymm : 2 * ∫ θ in (0 : ℝ)..(2 * δ)⁻¹, g θ ≤ ∫ θ in Set.Icc (-δ⁻¹) δ⁻¹, g θ := by
    have hm : ∫ θ in (0 : ℝ)..(2 * δ)⁻¹, g θ ≤ ∫ θ in (0 : ℝ)..δ⁻¹, g θ :=
      intervalIntegral.integral_mono_interval le_rfl (by positivity)
        (by rw [mul_inv]; linarith [inv_pos.mpr hδ])
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hg_cont.intervalIntegrable _ _)
    have hev : ∀ θ : ℝ, g (-θ) = g θ := fun θ ↦ by
      dsimp only [g]; rw [← RCLike.norm_conj, ← integral_conj]
      refine congrArg norm (integral_congr_ae (ae_of_all P fun ω ↦ ?_))
      dsimp only; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring
    have hneg := intervalIntegral.integral_comp_neg (a := -δ⁻¹) (b := 0) g
    simp only [neg_zero, neg_neg, hev] at hneg
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-δ⁻¹) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 δ⁻¹)
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hδ]), ← hadj, hneg]; linarith
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [hkern, integral_const_mul]; rw [integral_integral_swap hF_int]
  exact (mul_le_mul_of_nonneg_left (integral_mono hF_int.integral_prod_right
    ((hg_cont.comp (continuous_id.div_const _)).integrableOn_Icc) hinner)
    (inv_nonneg.mpr Real.pi_pos.le)).trans (hchg.le.trans hsymm)

/-- **Mean-shifted Halász Fourier energy anti-concentration** for linear combinations of i.i.d.
random variables whose law has two distinct points `s₁ ≠ s₂`. -/
theorem levyConc_sum_iid_le_halasz_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : IsIIDVec P X μ) {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (v : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    levyConc (fun ω ↦ ∑ j : Fin n, X ω j * v j) P r ≤
      8 * r * ∫ θ in Set.Icc (-r⁻¹) r⁻¹,
        Real.exp (-μ.real {s₁} * μ.real {s₂} *
          ∑ j : Fin n, (1 - Real.cos (2 * Real.pi * θ * (s₁ - s₂) * v j))) := by
  have hZ : Measurable (fun ω ↦ ∑ j : Fin n, X ω j * v j) :=
    Finset.measurable_sum _ fun j _ ↦ (hX.measurable_coord j).mul measurable_const
  refine (esseen_levyConc_le hZ hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hintL := ((continuous_charFun_real (P := P) hZ).norm).continuousOn.integrableOn_Icc
    (μ := volume) (a := -r⁻¹) (b := r⁻¹)
  have hintR : IntegrableOn
      (fun θ : ℝ ↦ Real.exp (-μ.real {s₁} * μ.real {s₂} *
        ∑ j : Fin n, (1 - Real.cos (2 * Real.pi * θ * (s₁ - s₂) * v j))))
      (Set.Icc (-r⁻¹) r⁻¹) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (-μ.real {s₁} * μ.real {s₂} *
      ∑ j : Fin n, (1 - Real.cos (2 * Real.pi * θ * (s₁ -
        s₂) * v j)))).continuousOn.integrableOn_Icc
  refine setIntegral_mono_on hintL hintR measurableSet_Icc fun θ _ ↦ ?_
  rw [norm_charFun_sum_iid_eq_prod hX v θ]
  calc ∏ j : Fin n, ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * ((θ * v j * x : ℝ) : ℂ)) ∂μ‖
      ≤ ∏ j : Fin n, Real.exp (-μ.real {s₁} * μ.real {s₂} *
          (1 - Real.cos (2 * Real.pi * (θ * v j) * (s₁ - s₂)))) :=
        Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦
          norm_charFun_le_exp_neg_one_sub_cos μ hne (θ * v j)
    _ = Real.exp (-μ.real {s₁} * μ.real {s₂} *
          ∑ j : Fin n, (1 - Real.cos (2 * Real.pi * θ * (s₁ - s₂) * v j))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by congr 3; ring

/-- **Torus-norm Halász anti-concentration** for linear combinations of i.i.d. random variables
whose law has two distinct points `s₁ ≠ s₂`. -/
theorem levyConc_sum_iid_le_torusNorm_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : IsIIDVec P X μ) {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (v : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    levyConc (fun ω ↦ ∑ j : Fin n, X ω j * v j) P r ≤
      8 * r * ∫ θ in Set.Icc (-r⁻¹) r⁻¹,
        Real.exp (-8 * μ.real {s₁} * μ.real {s₂} *
          torusNorm ((θ * (s₁ - s₂)) • v) ^ 2) := by
  refine (levyConc_sum_iid_le_halasz_integral hX hne v hr).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hintL : IntegrableOn
      (fun θ : ℝ ↦ Real.exp (-μ.real {s₁} * μ.real {s₂} *
        ∑ j : Fin n, (1 - Real.cos (2 * Real.pi * θ * (s₁ - s₂) * v j))))
      (Set.Icc (-r⁻¹) r⁻¹) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (-μ.real {s₁} * μ.real {s₂} *
      ∑ j : Fin n, (1 - Real.cos (2 * Real.pi * θ * (s₁ -
        s₂) * v j)))).continuousOn.integrableOn_Icc
  have hintR : IntegrableOn
      (fun θ : ℝ ↦ Real.exp (-8 * μ.real {s₁} * μ.real {s₂} *
        torusNorm ((θ * (s₁ - s₂)) • v) ^ 2))
      (Set.Icc (-r⁻¹) r⁻¹) := by
    have ht : Continuous (torusNorm (ι := Fin n)) := continuous_torusNorm
    exact (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (-8 * μ.real {s₁} * μ.real {s₂} *
      torusNorm ((θ * (s₁ - s₂)) • v) ^ 2)).continuousOn.integrableOn_Icc
  refine setIntegral_mono_on hintL hintR measurableSet_Icc fun θ _ ↦ Real.exp_le_exp.mpr ?_
  rw [torusNorm_sq]
  have hsum : 8 * ∑ j : Fin n, torusDist (((θ * (s₁ - s₂)) • v) j) ^ 2 ≤
      ∑ j : Fin n, (1 - Real.cos (2 * Real.pi * θ * (s₁ - s₂) * v j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      eight_mul_torusDist_sq_le_one_sub_cos_two_pi (θ * (s₁ - s₂) * v j)
  have hpp : 0 ≤ μ.real {s₁} * μ.real {s₂} := mul_nonneg measureReal_nonneg measureReal_nonneg
  nlinarith

end HalaszFourier

/-! ### 3. Esseen–LCD anti-concentration and constant-radius Paley–Zygmund bound -/

section EsseenLCDAndConstantRadius

private lemma torusNorm_smul_eq_abs {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    torusNorm (a • v) = torusNorm (|a| • v) := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_neg ha, neg_smul, torusNorm_neg]

/-- **Mean-shifted Esseen–LCD small-ball anti-concentration** for unit-vector linear combinations
of i.i.d. random variables drawn from a probability law `μ` with two distinct atoms `s₁ ≠ s₂` of
masses `p₁ = μ.real {s₁} > 0` and `p₂ = μ.real {s₂} > 0`, expressed in terms of
`leastCommonDenom α γ v`. -/
theorem levyConc_sum_iid_le_of_leastCommonDenom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : IsIIDVec P X μ) {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (hp₁ : 0 < μ.real {s₁}) (hp₂ : 0 < μ.real {s₂})
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {v : Fin n → ℝ} (hv : ‖WithLp.toLp 2 v‖ = 1)
    (hD : 0 < leastCommonDenom α γ v) {r : ℝ} (hr : 0 < r) :
    let η : ℝ := 8 * μ.real {s₁} * μ.real {s₂}
    let Δ : ℝ := |s₁ - s₂|
    levyConc (fun ω ↦ ∑ j : Fin n, X ω j * v j) P r ≤
      8 * Real.sqrt (Real.pi / (η * γ ^ 2)) * max (r / Δ) (leastCommonDenom α γ v)⁻¹ +
        16 * Real.exp (-η * α * (n : ℝ)) := by
  intro η Δ
  have hη : 0 < η := by positivity
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set D : ℝ := leastCommonDenom α γ v
  set R : ℝ := Δ * max (r / Δ) D⁻¹
  have hR_pos : 0 < R := by
    have : 0 < max (r / Δ) D⁻¹ := lt_max_of_lt_left (div_pos hr hΔ)
    exact mul_pos hΔ this
  have hr_le_R : r ≤ R := by
    calc r = Δ * (r / Δ) := by field_simp [hΔ.ne']
      _ ≤ Δ * max (r / Δ) D⁻¹ := mul_le_mul_of_nonneg_left (le_max_left _ _) hΔ.le
  have hRinv_mul_Δ : R⁻¹ * Δ ≤ D := by
    have hDinv_le : D⁻¹ ≤ max (r / Δ) D⁻¹ := le_max_right _ _
    have hΔD_le : Δ * D⁻¹ ≤ R := mul_le_mul_of_nonneg_left hDinv_le hΔ.le
    calc R⁻¹ * Δ = Δ * R⁻¹ := mul_comm _ _
      _ ≤ Δ * (Δ * D⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hΔ (inv_pos.mpr hD)) hΔD_le) hΔ.le
      _ = D := by field_simp [hΔ.ne', hD.ne']
  have hbase := (levyConc_mono _ P hr_le_R).trans
    (levyConc_sum_iid_le_torusNorm_integral hX hne v hR_pos)
  set a : ℝ := η * (γ * Δ) ^ 2
  have ha : 0 < a := by positivity
  have hpt : ∀ θ ∈ Set.Ioo (-R⁻¹) R⁻¹, θ ≠ 0 →
      Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2) ≤
        Real.exp (-a * θ ^ 2) + Real.exp (-η * α * (n : ℝ)) := by
    intro θ hθ hθ0
    set t : ℝ := |θ| * Δ
    have ht_pos : 0 < t := mul_pos (abs_pos.mpr hθ0) hΔ
    have hθ_abs : |θ| < R⁻¹ := abs_lt.mpr ⟨hθ.1, hθ.2⟩
    have ht_lt : t < D := (mul_lt_mul_of_pos_right hθ_abs hΔ).trans_le hRinv_mul_Δ
    have htn : min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * (n : ℝ))) ≤
        torusNorm (t • v) :=
      le_torusNorm_of_lt_leastCommonDenom ht_pos ht_lt
    have hnorm_tv : ‖WithLp.toLp 2 (t • v)‖ = t := by
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, hv, mul_one]
    rw [hnorm_tv] at htn
    have htn_eq : torusNorm ((θ * (s₁ - s₂)) • v) = torusNorm (t • v) := by
      rw [torusNorm_smul_eq_abs, abs_mul]
    rw [htn_eq]
    rcases le_total (γ * t) (Real.sqrt (α * (n : ℝ))) with hle | hge
    · rw [min_eq_left hle] at htn
      have hsq : (γ * t) ^ 2 ≤ torusNorm (t • v) ^ 2 :=
        pow_le_pow_left₀ (by positivity) htn 2
      have harg : -η * torusNorm (t • v) ^ 2 ≤ -a * θ ^ 2 := by
        have ht_sq : (γ * t) ^ 2 = (γ * Δ) ^ 2 * θ ^ 2 := by
          dsimp [t]; rw [mul_pow, mul_pow, sq_abs]; ring
        dsimp [a]; nlinarith
      exact (Real.exp_le_exp.mpr harg).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [min_eq_right hge] at htn
      have hsq : α * (n : ℝ) ≤ torusNorm (t • v) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htn 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have harg : -η * torusNorm (t • v) ^ 2 ≤ -η * α * (n : ℝ) := by nlinarith
      exact (Real.exp_le_exp.mpr harg).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hint_lhs : IntegrableOn
      (fun θ : ℝ ↦ Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2))
      (Set.Icc (-R⁻¹) R⁻¹) := by
    have ht : Continuous (torusNorm (ι := Fin n)) := continuous_torusNorm
    exact (by fun_prop : Continuous fun θ : ℝ ↦
      Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2)).continuousOn.integrableOn_Icc
  have hint_g : IntegrableOn (fun θ : ℝ ↦ Real.exp (-a * θ ^ 2)) (Set.Icc (-R⁻¹) R⁻¹) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (-a * θ ^ 2)).continuousOn.integrableOn_Icc
  have hint_c : IntegrableOn (fun _ : ℝ ↦ Real.exp (-η * α * (n : ℝ))) (Set.Icc (-R⁻¹) R⁻¹) :=
    integrableOn_const (by simp)
  have hae_le : (fun θ : ℝ ↦ Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2)) ≤ᵐ[
      volume.restrict (Set.Icc (-R⁻¹) R⁻¹)]
      fun θ : ℝ ↦ Real.exp (-a * θ ^ 2) + Real.exp (-η * α * (n : ℝ)) := by
    have hbad : volume ({-R⁻¹, (0 : ℝ), R⁻¹} : Set ℝ) = 0 :=
      Set.Finite.measure_zero (Set.toFinite _) volume
    have hnotbad : ∀ᵐ θ ∂(volume.restrict (Set.Icc (-R⁻¹) R⁻¹)),
        θ ∉ ({-R⁻¹, (0 : ℝ), R⁻¹} : Set ℝ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∉ ({-R⁻¹, (0 : ℝ), R⁻¹} : Set ℝ) := by
        rw [ae_iff]
        convert hbad using 2
        ext θ; simp; tauto
      filter_upwards [h0] with θ hθ _
      exact hθ
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnotbad] with θ hmem hnb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnb
    exact hpt θ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hnb.1), lt_of_le_of_ne hmem.2 hnb.2.2⟩ hnb.2.1
  have hint_mono : ∫ θ in Set.Icc (-R⁻¹) R⁻¹,
        Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2) ≤
      (∫ θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-a * θ ^ 2)) +
        ∫ _θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-η * α * (n : ℝ)) := by
    calc ∫ θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2)
        ≤ ∫ θ in Set.Icc (-R⁻¹) R⁻¹, (Real.exp (-a * θ ^ 2) + Real.exp (-η * α * (n : ℝ))) :=
          integral_mono_ae hint_lhs (hint_g.add hint_c) hae_le
      _ = (∫ θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-a * θ ^ 2)) +
            ∫ _θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-η * α * (n : ℝ)) :=
          integral_add hint_g hint_c
  have hgauss : ∫ θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-a * θ ^ 2) ≤
      Real.sqrt (Real.pi / (η * γ ^ 2)) / Δ := by
    calc ∫ θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-a * θ ^ 2)
        ≤ ∫ θ : ℝ, Real.exp (-a * θ ^ 2) :=
          setIntegral_le_integral (integrable_exp_neg_mul_sq ha)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ = Real.sqrt (Real.pi / a) := integral_gaussian a
      _ = Real.sqrt (Real.pi / (η * γ ^ 2)) / Δ := by
          have ha_eq : Real.pi / a = (Real.pi / (η * γ ^ 2)) / Δ ^ 2 := by
            dsimp [a]; field_simp [hη.ne', hγ.ne', hΔ.ne']
          rw [ha_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hΔ.le]
  have hconst : ∫ _θ in Set.Icc (-R⁻¹) R⁻¹, Real.exp (-η * α * (n : ℝ)) =
      2 * R⁻¹ * Real.exp (-η * α * (n : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hR_pos])]
    ring
  have hbase' : levyConc (fun ω ↦ ∑ j : Fin n, X ω j * v j) P r ≤
      8 * R * ∫ θ in Set.Icc (-R⁻¹) R⁻¹,
        Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2) := by
    refine hbase.trans_eq (congrArg (8 * R * ·) (setIntegral_congr_fun measurableSet_Icc
      fun θ _ ↦ ?_))
    dsimp [η]; congr 1; ring
  refine hbase'.trans ?_
  calc 8 * R * ∫ θ in Set.Icc (-R⁻¹) R⁻¹,
          Real.exp (-η * torusNorm ((θ * (s₁ - s₂)) • v) ^ 2)
      ≤ 8 * R * (Real.sqrt (Real.pi / (η * γ ^ 2)) / Δ +
          2 * R⁻¹ * Real.exp (-η * α * (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [hint_mono, hgauss, hconst]
    _ = 8 * Real.sqrt (Real.pi / (η * γ ^ 2)) * max (r / Δ) D⁻¹ +
          16 * Real.exp (-η * α * (n : ℝ)) := by
        dsimp [R]
        field_simp [hΔ.ne', hR_pos.ne']; ring

/-- Rescaled form of `levyConc_sum_iid_le_of_leastCommonDenom` expressed directly in terms of
`D = leastCommonDenom α γ (|s₁ - s₂| • v)`. -/
theorem levyConc_sum_iid_le_of_leastCommonDenom_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → Fin n → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : IsIIDVec P X μ) {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂)
    (hp₁ : 0 < μ.real {s₁}) (hp₂ : 0 < μ.real {s₂})
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {v : Fin n → ℝ} (hv : ‖WithLp.toLp 2 v‖ = 1)
    (hD : 0 < leastCommonDenom α γ (|s₁ - s₂| • v)) {r : ℝ} (hr : 0 < r) :
    let η : ℝ := 8 * μ.real {s₁} * μ.real {s₂}
    let Δ : ℝ := |s₁ - s₂|
    levyConc (fun ω ↦ ∑ j : Fin n, X ω j * v j) P r ≤
      (8 * Real.sqrt (Real.pi / (η * γ ^ 2)) / Δ) *
        max r (leastCommonDenom α γ (Δ • v))⁻¹ +
        16 * Real.exp (-η * α * (n : ℝ)) := by
  intro η Δ
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hsmul : leastCommonDenom α γ (Δ • v) = Δ⁻¹ * leastCommonDenom α γ v :=
    leastCommonDenom_smul_pos α γ hΔ v
  have hDv : 0 < leastCommonDenom α γ v := by
    rw [hsmul] at hD
    exact pos_of_mul_pos_right hD (inv_pos.mpr hΔ).le
  have hmain := levyConc_sum_iid_le_of_leastCommonDenom hX hne hp₁ hp₂ hα hγ hv hDv hr
  refine hmain.trans_eq ?_
  have hmax : max (r / Δ) (leastCommonDenom α γ v)⁻¹ =
      max r (leastCommonDenom α γ (Δ • v))⁻¹ / Δ := by
    have hD_eq : (leastCommonDenom α γ v)⁻¹ = (leastCommonDenom α γ (Δ • v))⁻¹ / Δ := by
      rw [hsmul, mul_inv, inv_inv]; field_simp [hΔ.ne']
    rw [hD_eq]
    rcases le_total r (leastCommonDenom α γ (Δ • v))⁻¹ with hle | hge
    · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hΔ.le)]
    · rw [max_eq_left hge, max_eq_left (div_le_div_of_nonneg_right hge hΔ.le)]
  rw [hmax]
  ring

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact hf_a.add (ih hf_t)

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ :=
      integrable_finset_sum_real t hf_t
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a hsum_int, ih hf_t]

private lemma integral_prod_fst {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : Integrable f P) :
    ∫ p : α × α, f p.1 ∂(P.prod P) = ∫ ω, f ω ∂P := by
  rw [integral_prod _ (hf.comp_fst P)]
  simp [probReal_univ]

private lemma integral_prod_snd {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {f : α → ℝ} (hf : Integrable f P) :
    ∫ p : α × α, f p.2 ∂(P.prod P) = ∫ ω, f ω ∂P := by
  rw [integral_prod _ (hf.comp_snd P)]
  simp [probReal_univ]

private lemma quad_index_has_singleton_or_paired {n : ℕ} (i j k l : Fin n) :
    ((i ≠ j ∧ i ≠ k ∧ i ≠ l) ∨ (j ≠ i ∧ j ≠ k ∧ j ≠ l) ∨
      (k ≠ i ∧ k ≠ j ∧ k ≠ l) ∨ (l ≠ i ∧ l ≠ j ∧ l ≠ k)) ∨
    ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · exact Or.inr (Or.inl ⟨rfl, hkl⟩)
    · by_cases hik : i = k
      · subst hik
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨Ne.symm hkl, Ne.symm hkl, Ne.symm hkl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨Ne.symm hik, Ne.symm hik, hkl⟩)))
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hjl⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨Ne.symm hij, Ne.symm hij, hjl⟩))
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hjk⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨Ne.symm hij, hjk, Ne.symm hij⟩))
      · exact Or.inl (Or.inl ⟨hij, hik, hil⟩)

private lemma integral_centered_singleton_mul_three_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    {Z : Ω → Fin n → ℝ}
    (hZ_meas : ∀ j, Measurable (fun ω ↦ Z ω j))
    (hZ_indep : iIndepFun (fun j ω ↦ Z ω j) P)
    (hZ_mean : ∀ j, ∫ ω, Z ω j ∂P = 0)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, Z ω a * (Z ω b * Z ω c * Z ω d) ∂P = 0 := by
  let S₁ : Finset (Fin n) := {a}
  let S₂ : Finset (Fin n) := {b, c, d}
  have hdisj : Disjoint S₁ S₂ := by
    simp only [S₁, S₂, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    exact ⟨hab, hac, had⟩
  have hind : IndepFun (fun ω (i : S₁) ↦ Z ω i.1) (fun ω (i : S₂) ↦ Z ω i.1) P :=
    hZ_indep.indepFun_finset S₁ S₂ hdisj hZ_meas
  let φ₁ : (S₁ → ℝ) → ℝ := fun f ↦ f ⟨a, by simp [S₁]⟩
  let φ₂ : (S₂ → ℝ) → ℝ :=
    fun f ↦ f ⟨b, by simp [S₂]⟩ * f ⟨c, by simp [S₂]⟩ * f ⟨d, by simp [S₂]⟩
  have hφ₁ : Measurable φ₁ := by dsimp [φ₁]; fun_prop
  have hφ₂ : Measurable φ₂ := by dsimp [φ₂]; fun_prop
  have hind_prod : IndepFun (fun ω ↦ Z ω a) (fun ω ↦ Z ω b * Z ω c * Z ω d) P :=
    hind.comp hφ₁ hφ₂
  have hmul := hind_prod.integral_mul_eq_mul_integral (hZ_meas a).aestronglyMeasurable
    (((hZ_meas b).mul (hZ_meas c)).mul (hZ_meas d)).aestronglyMeasurable
  simpa [Pi.mul_apply, hZ_mean a] using hmul

private lemma fourth_moment_centered_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Z : Ω → Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hZ_meas : ∀ j, Measurable (fun ω ↦ Z ω j))
    (hZ_indep : iIndepFun (fun j ω ↦ Z ω j) P)
    (hZ_mean : ∀ j, ∫ ω, Z ω j ∂P = 0)
    (hZ_bd : ∀ j, ∀ᵐ ω ∂P, |Z ω j| ≤ B)
    (v : Fin n → ℝ) :
    ∫ ω, (∑ j : Fin n, Z ω j * v j) ^ 4 ∂P ≤ 3 * B ^ 4 * (∑ j : Fin n, v j ^ 2) ^ 2 := by
  have hint_prod : ∀ i j k l : Fin n,
      Integrable (fun ω ↦ (Z ω i * v i) * (Z ω j * v j) * (Z ω k * v k) * (Z ω l * v l)) P := by
    intro i j k l
    refine Integrable.of_bound
      ((((((hZ_meas i).mul measurable_const).mul ((hZ_meas j).mul measurable_const)).mul
        ((hZ_meas k).mul measurable_const)).mul
        ((hZ_meas l).mul measurable_const)).aestronglyMeasurable)
      (B ^ 4 * (|v i| * |v j| * |v k| * |v l|)) ?_
    filter_upwards [hZ_bd i, hZ_bd j, hZ_bd k, hZ_bd l] with ω hi hj hk hl
    rw [Real.norm_eq_abs]
    simp only [abs_mul]
    have h1 : |Z ω i| * |Z ω j| * |Z ω k| * |Z ω l| ≤ B ^ 4 := by
      calc |Z ω i| * |Z ω j| * |Z ω k| * |Z ω l|
          ≤ B * B * B * B := by
            gcongr
        _ = B ^ 4 := by ring
    calc |Z ω i| * |v i| * (|Z ω j| * |v j|) * (|Z ω k| * |v k|) * (|Z ω l| * |v l|)
        = (|Z ω i| * |Z ω j| * |Z ω k| * |Z ω l|) * (|v i| * |v j| * |v k| * |v l|) := by ring
      _ ≤ B ^ 4 * (|v i| * |v j| * |v k| * |v l|) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hexpand : ∀ ω : Ω, (∑ j : Fin n, Z ω j * v j) ^ 4 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (Z ω i * v i) * (Z ω j * v j) * (Z ω k * v k) * (Z ω l * v l) := by
    intro ω
    let a : Fin n → ℝ := fun j ↦ Z ω j * v j
    change (∑ j, a j) ^ 4 = ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * a k * a l
    calc (∑ j, a j) ^ 4
        = (∑ i, a i) * ((∑ j, a j) * ((∑ k, a k) * (∑ l, a l))) := by ring
      _ = ∑ i, a i * ((∑ j, a j) * ((∑ k, a k) * (∑ l, a l))) := Finset.sum_mul _ _ _
      _ = ∑ i, ∑ j, a i * (a j * ((∑ k, a k) * (∑ l, a l))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ k, a i * (a j * (a k * (∑ l, a l))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * a k * a l := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finset_sum_real _ fun i _ ↦ integrable_finset_sum_real _ fun j _ ↦
    integrable_finset_sum_real _ fun k _ ↦ integrable_finset_sum_real _ fun l _ ↦
      hint_prod i j k l]
  have hterm : ∀ i j k l : Fin n,
      ∫ ω, (Z ω i * v i) * (Z ω j * v j) * (Z ω k * v k) * (Z ω l * v l) ∂P ≤
        B ^ 4 * ((if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) +
          (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) +
          (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0)) := by
    intro i j k l
    have hpull : ∫ ω, (Z ω i * v i) * (Z ω j * v j) * (Z ω k * v k) * (Z ω l * v l) ∂P =
        (v i * v j * v k * v l) * ∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all P fun ω ↦ by ring)
    rw [hpull]
    rcases quad_index_has_singleton_or_paired i j k l with hsing | hpair
    · have hzero : ∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P = 0 := by
        rcases hsing with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have h := integral_centered_singleton_mul_three_eq_zero hZ_meas hZ_indep hZ_mean h1 h2 h3
          simpa [mul_assoc] using h
        · have h := integral_centered_singleton_mul_three_eq_zero hZ_meas hZ_indep hZ_mean h1 h2 h3
          rw [show (fun ω ↦ Z ω i * Z ω j * Z ω k * Z ω l) =
              fun ω ↦ Z ω j * (Z ω i * Z ω k * Z ω l) by ext ω; ring]
          exact h
        · have h := integral_centered_singleton_mul_three_eq_zero hZ_meas hZ_indep hZ_mean h1 h2 h3
          rw [show (fun ω ↦ Z ω i * Z ω j * Z ω k * Z ω l) =
              fun ω ↦ Z ω k * (Z ω i * Z ω j * Z ω l) by ext ω; ring]
          exact h
        · have h := integral_centered_singleton_mul_three_eq_zero hZ_meas hZ_indep hZ_mean h1 h2 h3
          rw [show (fun ω ↦ Z ω i * Z ω j * Z ω k * Z ω l) =
              fun ω ↦ Z ω l * (Z ω i * Z ω j * Z ω k) by ext ω; ring]
          exact h
      rw [hzero, mul_zero]
      refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_) <;>
        split_ifs <;> positivity
    · have habs_int : |∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P| ≤ B ^ 4 := by
        calc |∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P|
            ≤ ∫ ω, |Z ω i * Z ω j * Z ω k * Z ω l| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ω, B ^ 4 ∂P := by
              refine integral_mono_ae ?_ (integrable_const _) ?_
              · refine Integrable.of_bound
                  (continuous_abs.measurable.comp
                    ((((hZ_meas i).mul (hZ_meas j)).mul (hZ_meas k)).mul
                      (hZ_meas l))).aestronglyMeasurable (B ^ 4) ?_
                filter_upwards [hZ_bd i, hZ_bd j, hZ_bd k, hZ_bd l] with ω hi hj hk hl
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_mul, abs_mul]
                calc |Z ω i| * |Z ω j| * |Z ω k| * |Z ω l|
                    ≤ B * B * B * B := by gcongr
                  _ = B ^ 4 := by ring
              · filter_upwards [hZ_bd i, hZ_bd j, hZ_bd k, hZ_bd l] with ω hi hj hk hl
                rw [abs_mul, abs_mul, abs_mul]
                calc |Z ω i| * |Z ω j| * |Z ω k| * |Z ω l|
                    ≤ B * B * B * B := by gcongr
                  _ = B ^ 4 := by ring
          _ = B ^ 4 := by simp [probReal_univ]
      have hle_abs : (v i * v j * v k * v l) * ∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P ≤
          B ^ 4 * |v i * v j * v k * v l| := by
        calc (v i * v j * v k * v l) * ∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P
            ≤ |(v i * v j * v k * v l) * ∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P| := le_abs_self _
          _ = |v i * v j * v k * v l| * |∫ ω, Z ω i * Z ω j * Z ω k * Z ω l ∂P| := abs_mul _ _
          _ ≤ |v i * v j * v k * v l| * B ^ 4 := mul_le_mul_of_nonneg_left habs_int (abs_nonneg _)
          _ = B ^ 4 * |v i * v j * v k * v l| := mul_comm _ _
      refine hle_abs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have heq : |v i * v i * v k * v k| = v i ^ 2 * v k ^ 2 := by
          rw [show v i * v i * v k * v k = v i ^ 2 * v k ^ 2 by ring, abs_of_nonneg (by positivity)]
        rw [heq]; simp only [and_self, ite_true]
        have h1 : 0 ≤ if i = k then v i ^ 2 * v i ^ 2 else 0 := by split_ifs <;> positivity
        linarith
      · have heq : |v i * v j * v i * v j| = v i ^ 2 * v j ^ 2 := by
          rw [show v i * v j * v i * v j = v i ^ 2 * v j ^ 2 by ring, abs_of_nonneg (by positivity)]
        rw [heq]; simp only [and_self, ite_true]
        have h1 : 0 ≤ if i = j then v i ^ 2 * v i ^ 2 else 0 := by split_ifs <;> positivity
        have h2 : 0 ≤ if i = j ∧ j = i then v i ^ 2 * v j ^ 2 else 0 := by split_ifs <;> positivity
        linarith
      · have heq : |v i * v j * v j * v i| = v i ^ 2 * v j ^ 2 := by
          rw [show v i * v j * v j * v i = v i ^ 2 * v j ^ 2 by ring, abs_of_nonneg (by positivity)]
        rw [heq]; simp only [and_self, ite_true]
        have h1 : 0 ≤ if i = j ∧ j = i then v i ^ 2 * v j ^ 2 else 0 := by split_ifs <;> positivity
        linarith
  have hsum_step :
      ∑ i : Fin n, ∫ ω, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (Z ω i * v i) * (Z ω j * v j) * (Z ω k * v k) * (Z ω l * v l) ∂P ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        B ^ 4 * ((if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) +
          (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) +
          (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_finset_sum_real _ fun j _ ↦ integrable_finset_sum_real _ fun k _ ↦
      integrable_finset_sum_real _ fun l _ ↦ hint_prod i j k l]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_finset_sum_real _ fun k _ ↦ integrable_finset_sum_real _ fun l _ ↦
      hint_prod i j k l]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [integral_finset_sum_real _ fun l _ ↦ hint_prod i j k l]
    exact Finset.sum_le_sum fun l _ ↦ hterm i j k l
  refine hsum_step.trans_eq ?_
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) = (∑ i : Fin n, v i ^ 2) ^ 2 := by
    have hinner : ∀ i j k : Fin n, ∑ l : Fin n, (if i = j ∧ k = l then v i ^ 2 * v k ^ 2 else 0) =
        if i = j then v i ^ 2 * v k ^ 2 else 0 := fun i j k ↦ by
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    simp_rw [hinner]
    have hinner2 : ∀ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (if i = j then v i ^ 2 * v k ^ 2 else 0) = v i ^ 2 * ∑ k : Fin n, v k ^ 2 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [Finset.mul_sum]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner2, ← Finset.sum_mul, sq]
  have hs2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) = (∑ i : Fin n, v i ^ 2) ^ 2 := by
    have hinner : ∀ i j k : Fin n, ∑ l : Fin n, (if i = k ∧ j = l then v i ^ 2 * v j ^ 2 else 0) =
        if i = k then v i ^ 2 * v j ^ 2 else 0 := fun i j k ↦ by
      by_cases hik : i = k
      · simp [hik]
      · simp [hik]
    simp_rw [hinner]
    have hinner2 : ∀ i j : Fin n, ∑ k : Fin n, (if i = k then v i ^ 2 * v j ^ 2 else 0) =
        v i ^ 2 * v j ^ 2 := fun i j ↦ by simp
    simp_rw [hinner2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hs3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0) = (∑ i : Fin n, v i ^ 2) ^ 2 := by
    have hinner : ∀ i j k : Fin n, ∑ l : Fin n, (if i = l ∧ j = k then v i ^ 2 * v j ^ 2 else 0) =
        if j = k then v i ^ 2 * v j ^ 2 else 0 := fun i j k ↦ by
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    simp_rw [hinner]
    have hinner2 : ∀ i j : Fin n, ∑ k : Fin n, (if j = k then v i ^ 2 * v j ^ 2 else 0) =
        v i ^ 2 * v j ^ 2 := fun i j ↦ by simp
    simp_rw [hinner2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hs1, hs2, hs3]; ring

private lemma second_moment_centered_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Z : Ω → Fin n → ℝ} {B σ2 : ℝ} (hB : 0 ≤ B)
    (hZ_meas : ∀ j, Measurable (fun ω ↦ Z ω j))
    (hZ_indep : iIndepFun (fun j ω ↦ Z ω j) P)
    (hZ_mean : ∀ j, ∫ ω, Z ω j ∂P = 0)
    (hZ_var : ∀ j, ∫ ω, Z ω j ^ 2 ∂P = σ2)
    (hZ_bd : ∀ j, ∀ᵐ ω ∂P, |Z ω j| ≤ B)
    (v : Fin n → ℝ) :
    ∫ ω, (∑ j : Fin n, Z ω j * v j) ^ 2 ∂P = σ2 * ∑ j : Fin n, v j ^ 2 := by
  have hint_prod : ∀ i j : Fin n, Integrable (fun ω ↦ (Z ω i * v i) * (Z ω j * v j)) P := by
    intro i j
    refine Integrable.of_bound
      ((((hZ_meas i).mul measurable_const).mul
        ((hZ_meas j).mul measurable_const)).aestronglyMeasurable)
      (B ^ 2 * (|v i| * |v j|)) ?_
    filter_upwards [hZ_bd i, hZ_bd j] with ω hi hj
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 : |Z ω i| * |Z ω j| ≤ B ^ 2 := by
      calc |Z ω i| * |Z ω j| ≤ B * B := by gcongr
        _ = B ^ 2 := by ring
    calc |Z ω i| * |v i| * (|Z ω j| * |v j|)
        = (|Z ω i| * |Z ω j|) * (|v i| * |v j|) := by ring
      _ ≤ B ^ 2 * (|v i| * |v j|) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hexpand : ∀ ω : Ω, (∑ j : Fin n, Z ω j * v j) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (Z ω i * v i) * (Z ω j * v j) := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexpand]
  rw [integral_finset_sum_real _ fun i _ ↦ integrable_finset_sum_real _ fun j _ ↦ hint_prod i j]
  have hrow : ∀ i : Fin n, ∫ ω, ∑ j : Fin n, (Z ω i * v i) * (Z ω j * v j) ∂P =
      σ2 * v i ^ 2 := fun i ↦ by
    rw [integral_finset_sum_real _ fun j _ ↦ hint_prod i j, Finset.sum_eq_single i]
    · have heq : (fun ω ↦ (Z ω i * v i) * (Z ω i * v i)) = fun ω ↦ v i ^ 2 * Z ω i ^ 2 := by
        ext ω; ring
      rw [heq, integral_const_mul, hZ_var i, mul_comm]
    · intro j _ hji
      have heq : (fun ω ↦ (Z ω i * v i) * (Z ω j * v j)) =
          fun ω ↦ (v i * v j) * (Z ω i * Z ω j) := by ext ω; ring
      have hmul := (hZ_indep.indepFun hji.symm).integral_mul_eq_mul_integral
        (hZ_meas i).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable
      have h0 : ∫ ω, Z ω i * Z ω j ∂P = 0 := by simpa [Pi.mul_apply, hZ_mean i] using hmul
      rw [heq, integral_const_mul, h0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow, ← Finset.mul_sum]

private lemma paley_zygmund_lower {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {U : α → ℝ} (hU_meas : Measurable U)
    (hU_int : Integrable U Q) (hU2_int : Integrable (fun ω ↦ U ω ^ 2) Q)
    {μ1 C4 : ℝ} (hμ1_pos : 0 < μ1) (hC4_pos : 0 < C4)
    (h1 : 2 * μ1 ≤ ∫ ω, U ω ∂Q) (h2 : ∫ ω, U ω ^ 2 ∂Q ≤ C4) :
    μ1 ^ 2 / C4 ≤ Q.real {ω | μ1 ≤ U ω} := by
  let A : Set α := {ω | μ1 ≤ U ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hU_meas
  have hsplit : ∫ ω, U ω ∂Q = (∫ ω in A, U ω ∂Q) + ∫ ω in Aᶜ, U ω ∂Q :=
    (integral_add_compl hA_meas hU_int).symm
  have hcompl_le : ∫ ω in Aᶜ, U ω ∂Q ≤ μ1 := by
    have hAc_le1 : Q.real Aᶜ ≤ 1 := (measureReal_mono (subset_univ Aᶜ)).trans_eq probReal_univ
    calc ∫ ω in Aᶜ, U ω ∂Q
        ≤ ∫ _ω in Aᶜ, μ1 ∂Q :=
          setIntegral_mono_on hU_int.integrableOn (integrableOn_const (by simp)) hA_meas.compl
            fun ω hω ↦ (not_le.mp hω).le
      _ = Q.real Aᶜ * μ1 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * μ1 := mul_le_mul_of_nonneg_right hAc_le1 hμ1_pos.le
      _ = μ1 := one_mul μ1
  have hIA : μ1 ≤ ∫ ω in A, U ω ∂Q := by linarith
  have hquad : ∀ t : ℝ, 0 ≤ t → 0 ≤ C4 - 2 * t * μ1 + t ^ 2 * Q.real A := by
    intro t ht
    have hint1 : IntegrableOn (fun ω ↦ U ω ^ 2) A Q := hU2_int.integrableOn
    have hint2 : IntegrableOn (fun ω ↦ 2 * t * U ω) A Q := hU_int.integrableOn.const_mul _
    have hint12 : IntegrableOn (fun ω ↦ U ω ^ 2 - 2 * t * U ω) A Q := hint1.sub hint2
    have hint3 : IntegrableOn (fun _ : α ↦ t ^ 2) A Q := integrableOn_const (by simp)
    have hnn : 0 ≤ ∫ ω in A, (U ω - t) ^ 2 ∂Q :=
      setIntegral_nonneg hA_meas fun ω _ ↦ sq_nonneg _
    have hexp : ∫ ω in A, (U ω - t) ^ 2 ∂Q =
        (∫ ω in A, U ω ^ 2 ∂Q) - 2 * t * (∫ ω in A, U ω ∂Q) + t ^ 2 * Q.real A := by
      have hsub_eq : (fun ω ↦ (U ω - t) ^ 2) = fun ω ↦ (U ω ^ 2 - 2 * t * U ω) + t ^ 2 := by
        ext ω; ring
      rw [hsub_eq, integral_add hint12 hint3, integral_sub hint1 hint2,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (Q.real A) (t ^ 2)]
    have hU2_A : ∫ ω in A, U ω ^ 2 ∂Q ≤ C4 :=
      (setIntegral_le_integral hU2_int (ae_of_all Q fun ω ↦ sq_nonneg _)).trans h2
    nlinarith
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q) (s := A)) with hA0 | hApos
  · exfalso
    have h := hquad ((C4 + 1) / (2 * μ1)) (by positivity)
    rw [← hA0, mul_zero, add_zero] at h
    have hsimp : 2 * ((C4 + 1) / (2 * μ1)) * μ1 = C4 + 1 := by field_simp [hμ1_pos.ne']
    linarith
  · have h := hquad (μ1 / Q.real A) (div_pos hμ1_pos hApos).le
    have hsimp : 2 * (μ1 / Q.real A) * μ1 - (μ1 / Q.real A) ^ 2 * Q.real A = μ1 ^ 2 / Q.real A := by
      field_simp [hApos.ne']; ring
    have hdiv : μ1 ^ 2 / Q.real A ≤ C4 := by linarith
    rw [div_le_iff₀ hApos] at hdiv
    exact (div_le_iff₀ hC4_pos).mpr (by linarith)

/-- **Uniform constant-radius anti-concentration** for finitely supported non-degenerate laws:
if `μ` is a probability measure supported on a finite set `S : Finset ℝ` with `maxPointMass μ < 1`,
then there exist `c₀ > 0` and `q₀ ∈ (0, 1)` depending only on `μ` such that for every `n ≥ 1`,
every i.i.d. vector `X` with entry law `μ`, and every unit vector `v : Fin n → ℝ`,
`levyConc (fun ω ↦ ∑ j, X ω j * v j) P c₀ ≤ q₀`. -/
theorem exists_levyConc_lt_one_of_maxPointMass_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ c₀ > 0, ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} (_hn : 1 ≤ n) {X : Ω → Fin n → ℝ} (_hX : IsIIDVec P X μ)
        {v : Fin n → ℝ} (_hv : ‖WithLp.toLp 2 v‖ = 1),
        levyConc (fun ω ↦ ∑ j : Fin n, X ω j * v j) P c₀ ≤ q₀ := by
  set m : ℝ := ∫ y, y ∂μ
  set σ2 : ℝ := ∫ x, (x - m) ^ 2 ∂μ
  have hσ2_pos : 0 < σ2 := integral_sq_sub_mean_pos_of_maxPointMass_lt_one μ hμ_lt hsupp
  obtain ⟨B_raw, hB_raw_pos, hB_raw⟩ := exists_ae_abs_le_of_finset_support μ hsupp
  set B : ℝ := B_raw + |m|
  have hB_pos : 0 < B := by positivity
  have hB_ae : ∀ᵐ x ∂μ, |x - m| ≤ B :=
    hB_raw.mono fun x hx ↦ (abs_sub x m).trans (by linarith)
  have hσ2_le_B2 : σ2 ≤ B ^ 2 := by
    calc σ2 ≤ ∫ _x, B ^ 2 ∂μ := integral_mono_ae (integrable_of_finset_support μ hsupp _)
            (integrable_const _) (hB_ae.mono fun x hx ↦ by
              dsimp only; rw [← sq_abs (x - m)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
      _ = B ^ 2 := by simp [probReal_univ]
  set C4 : ℝ := 48 * B ^ 4
  have hC4_pos : 0 < C4 := by positivity
  have hratio_pos : 0 < σ2 ^ 2 / C4 := div_pos (sq_pos_of_pos hσ2_pos) hC4_pos
  have hratio_lt : σ2 ^ 2 / C4 < 1 := by
    rw [div_lt_one hC4_pos]
    have h4 : σ2 ^ 2 ≤ B ^ 4 := by
      have := pow_le_pow_left₀ hσ2_pos.le hσ2_le_B2 2; linarith
    have : 0 < B ^ 4 := by positivity
    dsimp [C4]; linarith
  set c₀ : ℝ := Real.sqrt σ2 / 4
  set q₀ : ℝ := Real.sqrt (1 - σ2 ^ 2 / C4)
  refine ⟨c₀, by positivity, q₀, Real.sqrt_pos.mpr (by linarith),
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith), ?_⟩
  intro Ω _ P _ n _ X hX v hv
  have hv_sq : ∑ j : Fin n, v j ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_sq_eq] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  let Z : Ω → Fin n → ℝ := fun ω j ↦ X ω j - m
  let S₀ : Ω → ℝ := fun ω ↦ ∑ j : Fin n, Z ω j * v j
  have hZ_meas : ∀ j : Fin n, Measurable (fun ω ↦ Z ω j) := fun j ↦
    (hX.measurable_coord j).sub measurable_const
  have hZ_indep : iIndepFun (fun j ω ↦ Z ω j) P :=
    hX.indep_coords.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub measurable_const
  have hZ_bd : ∀ j : Fin n, ∀ᵐ ω ∂P, |Z ω j| ≤ B := fun j ↦
    ae_of_ae_map (hX.aemeasurable_coord j) ((hX.map_coord j).symm ▸ hB_ae)
  have hZ_mean : ∀ j : Fin n, ∫ ω, Z ω j ∂P = 0 := fun j ↦ by
    have h1 : ∫ ω, Z ω j ∂P = ∫ x, (x - m) ∂μ := by
      rw [← hX.map_coord j]
      exact (integral_map (hX.aemeasurable_coord j)
        (measurable_id.sub measurable_const).aestronglyMeasurable).symm
    have hint_id : Integrable (fun x : ℝ ↦ x) μ := integrable_of_finset_support μ hsupp id
    rw [h1, integral_sub hint_id (integrable_const m)]
    simp [m, probReal_univ]
  have hZ_var : ∀ j : Fin n, ∫ ω, Z ω j ^ 2 ∂P = σ2 := fun j ↦ by
    dsimp [σ2]; rw [← hX.map_coord j]
    exact (integral_map (hX.aemeasurable_coord j)
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable).symm
  have hS₀_meas : Measurable S₀ :=
    Finset.measurable_sum _ fun j _ ↦ (hZ_meas j).mul measurable_const
  have hS₀_bd : ∀ᵐ ω ∂P, |S₀ ω| ≤ B * ∑ j : Fin n, |v j| :=
    (ae_all_iff.mpr hZ_bd).mono fun ω hω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hω j) (abs_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm
  set M : ℝ := B * ∑ j : Fin n, |v j|
  have hS₀_int : Integrable S₀ P :=
    Integrable.of_bound hS₀_meas.aestronglyMeasurable M
      (hS₀_bd.mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  have hS₀_2int : Integrable (fun ω ↦ S₀ ω ^ 2) P :=
    Integrable.of_bound (hS₀_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (hS₀_bd.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hS₀_4int : Integrable (fun ω ↦ S₀ ω ^ 4) P :=
    Integrable.of_bound (hS₀_meas.pow_const 4).aestronglyMeasurable (M ^ 4)
      (hS₀_bd.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
          show S₀ ω ^ 4 = |S₀ ω| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 4)
  have hS₀_mean : ∫ ω, S₀ ω ∂P = 0 := by
    dsimp [S₀]
    have hterm : ∀ j : Fin n, Integrable (fun ω ↦ Z ω j * v j) P := fun j ↦
      Integrable.of_bound ((hZ_meas j).mul measurable_const).aestronglyMeasurable (B * |v j|)
        ((hZ_bd j).mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hω (abs_nonneg _))
    rw [integral_finset_sum_real _ fun j _ ↦ hterm j]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_mul_const, hZ_mean j, zero_mul]
  have hS₀_m2 : ∫ ω, S₀ ω ^ 2 ∂P = σ2 := by
    have h := second_moment_centered_sum hB_pos.le hZ_meas hZ_indep hZ_mean hZ_var hZ_bd v
    rwa [hv_sq, mul_one] at h
  have hS₀_m4 : ∫ ω, S₀ ω ^ 4 ∂P ≤ 3 * B ^ 4 := by
    have h := fourth_moment_centered_sum_le hB_pos.le hZ_meas hZ_indep hZ_mean hZ_bd v
    rwa [hv_sq, one_pow, mul_one] at h
  let U : Ω × Ω → ℝ := fun p ↦ (S₀ p.1 - S₀ p.2) ^ 2
  have hU_meas : Measurable U :=
    ((hS₀_meas.comp measurable_fst).sub (hS₀_meas.comp measurable_snd)).pow_const 2
  have hU_int : Integrable U (P.prod P) := by
    have heq : U = fun p ↦ S₀ p.1 ^ 2 - 2 * (S₀ p.1 * S₀ p.2) + S₀ p.2 ^ 2 := by
      ext p; dsimp [U]; ring
    rw [heq]
    exact ((hS₀_2int.comp_fst P).sub ((hS₀_int.mul_prod hS₀_int).const_mul 2)).add
      (hS₀_2int.comp_snd P)
  have hU2_int : Integrable (fun p ↦ U p ^ 2) (P.prod P) := by
    have hbd : ∀ᵐ p ∂(P.prod P), ‖U p ^ 2‖ ≤ (2 * M) ^ 4 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS₀_bd,
        Measure.quasiMeasurePreserving_snd.ae hS₀_bd] with p hp1 hp2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp [U]
      rw [← pow_mul, show 2 * 2 = 4 by norm_num,
        show (S₀ p.1 - S₀ p.2) ^ 4 = |S₀ p.1 - S₀ p.2| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 4
    exact Integrable.of_bound (hU_meas.pow_const 2).aestronglyMeasurable ((2 * M) ^ 4) hbd
  have hU_m1 : ∫ p, U p ∂(P.prod P) = 2 * σ2 := by
    have h1 : Integrable (fun p : Ω × Ω ↦ S₀ p.1 ^ 2) (P.prod P) := hS₀_2int.comp_fst P
    have h2 : Integrable (fun p : Ω × Ω ↦ S₀ p.2 ^ 2) (P.prod P) := hS₀_2int.comp_snd P
    have h3 : Integrable (fun p : Ω × Ω ↦ 2 * (S₀ p.1 * S₀ p.2)) (P.prod P) :=
      (hS₀_int.mul_prod hS₀_int).const_mul 2
    have h13 : Integrable (fun p : Ω × Ω ↦ S₀ p.1 ^ 2 - 2 * (S₀ p.1 * S₀ p.2)) (P.prod P) :=
      h1.sub h3
    have heq : U = fun p ↦ (S₀ p.1 ^ 2 - 2 * (S₀ p.1 * S₀ p.2)) + S₀ p.2 ^ 2 := by
      ext p; dsimp [U]; ring
    rw [heq, integral_add h13 h2, integral_sub h1 h3, integral_const_mul, integral_prod_mul,
      hS₀_mean, mul_zero, mul_zero, sub_zero, integral_prod_fst hS₀_2int,
      integral_prod_snd hS₀_2int, hS₀_m2]; ring
  have hU_m2 : ∫ p, U p ^ 2 ∂(P.prod P) ≤ C4 := by
    have hpt : ∀ p : Ω × Ω, U p ^ 2 ≤ 8 * (S₀ p.1 ^ 4 + S₀ p.2 ^ 4) := fun p ↦ by
      dsimp [U]; have : 0 ≤ (S₀ p.1 ^ 2 - S₀ p.2 ^ 2) ^ 2 := sq_nonneg _
      have : 0 ≤ (S₀ p.1 + S₀ p.2) ^ 4 := by positivity
      nlinarith
    calc ∫ p, U p ^ 2 ∂(P.prod P)
        ≤ ∫ p, 8 * (S₀ p.1 ^ 4 + S₀ p.2 ^ 4) ∂(P.prod P) :=
          integral_mono hU2_int (((hS₀_4int.comp_fst P).add (hS₀_4int.comp_snd P)).const_mul 8) hpt
      _ = 16 * ∫ ω, S₀ ω ^ 4 ∂P := by
          rw [integral_const_mul, integral_add (hS₀_4int.comp_fst P) (hS₀_4int.comp_snd P),
            integral_prod_fst hS₀_4int, integral_prod_snd hS₀_4int]; ring
      _ ≤ C4 := by dsimp [C4]; linarith
  have hpz := paley_zygmund_lower hU_meas hU_int hU2_int hσ2_pos hC4_pos hU_m1.ge hU_m2
  refine levyConc_le_of_forall fun x ↦ ?_
  let E : Set Ω := {ω | |∑ j : Fin n, X ω j * v j - x| ≤ c₀}
  have hsub : E ×ˢ E ⊆ {p : Ω × Ω | σ2 ≤ U p}ᶜ := by
    rintro ⟨ω₁, ω₂⟩ ⟨h1, h2⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    dsimp [E] at h1 h2
    have hdiff_eq : S₀ ω₁ - S₀ ω₂ =
        (∑ j : Fin n, X ω₁ j * v j - x) - (∑ j : Fin n, X ω₂ j * v j - x) := by
      dsimp [S₀, Z]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    have hU_le : U (ω₁, ω₂) ≤ (2 * c₀) ^ 2 := by
      dsimp [U]; rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (hdiff_eq ▸ (abs_sub _ _).trans (by linarith [h1, h2])) 2
    have h2c : (2 * c₀) ^ 2 = σ2 / 4 := by
      dsimp [c₀]; rw [show 2 * (Real.sqrt σ2 / 4) = Real.sqrt σ2 / 2 by ring, div_pow,
        Real.sq_sqrt hσ2_pos.le]; norm_num
    linarith
  have hprod_le : (P.real E) ^ 2 ≤ 1 - σ2 ^ 2 / C4 := by
    have hmeasA : MeasurableSet {p : Ω × Ω | σ2 ≤ U p} :=
      measurableSet_le measurable_const hU_meas
    calc (P.real E) ^ 2
        = (P.prod P).real (E ×ˢ E) := by
          symm; rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, sq]; rfl
      _ ≤ (P.prod P).real {p : Ω × Ω | σ2 ≤ U p}ᶜ := measureReal_mono hsub
      _ = 1 - (P.prod P).real {p : Ω × Ω | σ2 ≤ U p} := probReal_compl_eq_one_sub hmeasA
      _ ≤ 1 - σ2 ^ 2 / C4 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hprod_le
  rwa [Real.sqrt_sq measureReal_nonneg] at hsqrt

end EsseenLCDAndConstantRadius

/-! ### 4. Rudelson–Vershynin tensorization for sums of squares -/

section Tensorization

/-- **Multi-scale linear small-ball tensorization** (Rudelson–Vershynin): if independent
measurable real random variables `Z j` satisfy `P(|Z j| ≤ r) ≤ K₀ * r` for all `r ≥ r₀ ≥ 0`
with `K₀ > 0`, then for every `R ≥ r₀` with `0 < R`,
`P(∑ j, (Z j)² ≤ R² * m) ≤ (4 * exp 1 * K₀ * R) ^ m`. -/
theorem measureReal_sum_sq_le_of_levyConc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {Z : Fin m → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ j, Measurable (Z j))
    {K₀ r₀ : ℝ} (hK₀ : 0 < K₀) (hr₀ : 0 ≤ r₀)
    (hsmall : ∀ j, ∀ r ≥ r₀, P.real {ω | |Z j ω| ≤ r} ≤ K₀ * r)
    {R : ℝ} (hR_pos : 0 < R) (hR : r₀ ≤ R) :
    P.real {ω | ∑ j : Fin m, (Z j ω) ^ 2 ≤ R ^ 2 * (m : ℝ)} ≤
      (4 * Real.exp 1 * K₀ * R) ^ m := by
  let Y : Fin m → Ω → ℝ := fun j ω ↦ K₀ * Z j ω
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ x ↦ K₀ * x) fun _ ↦ measurable_const.mul measurable_id
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ measurable_const.mul (hZ j)
  have hY_small : ∀ j, ∀ δ ≥ K₀ * r₀, P.real {ω | |Y j ω| ≤ δ} ≤ 1 * δ := fun j δ hδ ↦ by
    have hset : {ω | |Y j ω| ≤ δ} = {ω | |Z j ω| ≤ δ / K₀} := by
      ext ω; simp only [Set.mem_ofPred_eq, Y, abs_mul, abs_of_pos hK₀, le_div_iff₀ hK₀, mul_comm]
    rw [hset, one_mul]
    exact (hsmall j (δ / K₀) ((le_div_iff₀ hK₀).mpr (by linarith))).trans_eq
      (by field_simp [hK₀.ne'])
  have hbase := hY_indep.measureReal_sum_sq_le_of_small_ball hY_meas le_rfl
    (mul_nonneg hK₀.le hr₀) hY_small (mul_le_mul_of_nonneg_left hR hK₀.le)
  have hset_eq : {ω | ∑ j : Fin m, (Y j ω) ^ 2 ≤ (K₀ * R) ^ 2 * (m : ℝ)} =
      {ω | ∑ j : Fin m, (Z j ω) ^ 2 ≤ R ^ 2 * (m : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Y, mul_pow, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_iff_right₀ (sq_pos_of_pos hK₀)
  rw [hset_eq] at hbase
  refine hbase.trans (pow_le_pow_left₀ (by positivity) ?_ m)
  have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num, mul_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he4 (Real.exp_pos 1).le)
    (by positivity)).trans_eq (by ring)

/-- **Constant-threshold exponential tensorization** (explicit closed-form bound): if independent
measurable real random variables `Z j` satisfy `P(|Z j| ≤ c₀) ≤ q₀` with `c₀ > 0` and
`0 ≤ q₀ < 1`, then with `r = c₀² * log((1 + q₀)/2) / (2 * log((1 - q₀)/2)) > 0`,
`P(∑ j, (Z j)² ≤ r * m) ≤ (√((1 + q₀) / 2)) ^ m`. -/
theorem measureReal_sum_sq_le_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {Z : Fin m → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ j, Measurable (Z j))
    {c₀ q₀ : ℝ} (hc₀ : 0 < c₀) (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ < 1)
    (hsmall : ∀ j, P.real {ω | |Z j ω| ≤ c₀} ≤ q₀) :
    P.real {ω | ∑ j : Fin m, (Z j ω) ^ 2 ≤
        (c₀ ^ 2 * Real.log ((1 + q₀) / 2) / (2 * Real.log ((1 - q₀) / 2))) * (m : ℝ)} ≤
      (Real.sqrt ((1 + q₀) / 2)) ^ m := by
  have h1mq : 0 < (1 - q₀) / 2 := by linarith
  have h1pq : 0 < (1 + q₀) / 2 := by linarith
  have hlog1 : Real.log ((1 - q₀) / 2) < 0 := Real.log_neg h1mq (by linarith)
  set s : ℝ := -Real.log ((1 - q₀) / 2) / c₀ ^ 2
  set r : ℝ := c₀ ^ 2 * Real.log ((1 + q₀) / 2) / (2 * Real.log ((1 - q₀) / 2))
  have hbase := hindep.measureReal_sum_sq_le_of_threshold hZ hc₀ hq₀0
    (div_pos (neg_pos.mpr hlog1) (sq_pos_of_pos hc₀)) r hsmall
  refine hbase.trans_eq (congrArg (· ^ m) ?_)
  have hexp_t : Real.exp (-s * c₀ ^ 2) = (1 - q₀) / 2 := by
    rw [show -s * c₀ ^ 2 = Real.log ((1 - q₀) / 2) by dsimp [s]; field_simp [hc₀.ne'],
      Real.exp_log h1mq]
  have hsr : s * r = -Real.log ((1 + q₀) / 2) / 2 := by
    dsimp [s, r]; field_simp [hc₀.ne', hlog1.ne]
  rw [hexp_t, hsr, show q₀ + (1 - q₀) / 2 = (1 + q₀) / 2 by ring]
  set θ : ℝ := (1 + q₀) / 2
  have hsq : Real.exp (Real.log θ / 2) ^ 2 = θ := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log h1pq]
  calc Real.exp (-Real.log θ / 2) * θ
      = Real.exp (-Real.log θ / 2) * Real.exp (Real.log θ) := by rw [Real.exp_log h1pq]
    _ = Real.exp (Real.log θ / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ = Real.sqrt θ := by rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]

/-- **Uniform existential constant-threshold exponential tensorization**: for any `c₀ > 0` and
`0 ≤ q₀ < 1`, there exist `c₁ > 0` and `c₂ > 0` depending only on `(c₀, q₀)` such that for every
family of `m` independent measurable real random variables with `P(|Z j| ≤ c₀) ≤ q₀`,
`P(∑ j, (Z j)² ≤ c₁² * m) ≤ exp(-c₂ * m)`. -/
theorem exists_measureReal_sum_sq_le_of_lt_one {c₀ q₀ : ℝ}
    (hc₀ : 0 < c₀) (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ < 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
      {Z : Fin m → Ω → ℝ}, iIndepFun Z P → (∀ j, Measurable (Z j)) →
      (∀ j, P.real {ω | |Z j ω| ≤ c₀} ≤ q₀) →
      P.real {ω | ∑ j : Fin m, (Z j ω) ^ 2 ≤ c₁ ^ 2 * (m : ℝ)} ≤
        Real.exp (-c₂ * (m : ℝ)) := by
  have h1pq : 0 < (1 + q₀) / 2 := by linarith
  have hlog1 : Real.log ((1 - q₀) / 2) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlog2 : Real.log ((1 + q₀) / 2) < 0 := Real.log_neg h1pq (by linarith)
  set r : ℝ := c₀ ^ 2 * Real.log ((1 + q₀) / 2) / (2 * Real.log ((1 - q₀) / 2))
  have hr : 0 < r := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos hc₀) hlog2)
    (by linarith)
  refine ⟨Real.sqrt r, Real.sqrt_pos.mpr hr, -Real.log ((1 + q₀) / 2) / 2, by linarith, ?_⟩
  intro Ω _ P m Z hindep hZ hsmall
  rw [Real.sq_sqrt hr.le]
  refine (measureReal_sum_sq_le_of_lt_one hindep hZ hc₀ hq₀0 hq₀1 hsmall).trans_eq ?_
  rw [← Real.exp_log (Real.sqrt_pos.mpr h1pq), ← Real.exp_nat_mul, Real.log_sqrt h1pq.le]
  congr 1; ring

end Tensorization

/-! ### 5. Non-degenerate positive and negative witnesses -/

section Witnesses

/-- **Positive witness**: the fair Bernoulli measure `realBernoulliMeasure (1 / 2)` on `ℝ` is
finitely supported on `{0, 1}`, satisfies `maxPointMass < 1`, possesses two distinct atoms `0 ≠ 1`,
has strictly positive variance `1 / 4`, and enjoys uniform constant-radius anti-concentration. -/
private theorem exists_halasz_antiConcentration_witness :
    ∃ (μ : Measure ℝ) (S : Finset ℝ),
      IsProbabilityMeasure μ ∧
      μ (S : Set ℝ)ᶜ = 0 ∧
      maxPointMass μ < 1 ∧
      (0 < ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ) ∧
      ∃ c₀ > 0, ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {n : ℕ}, 1 ≤ n → ∀ {X : Ω → Fin n → ℝ}, IsIIDVec P X μ →
          ∀ {v : Fin n → ℝ}, ‖WithLp.toLp 2 v‖ = 1 →
          levyConc (fun ω ↦ ∑ j : Fin n, X ω j * v j) P c₀ ≤ q₀ := by
  let μ : Measure ℝ := realBernoulliMeasure (1 / 2)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_realBernoulliMeasure (by norm_num) (by norm_num)
  have hsupp : μ (({0, 1} : Finset ℝ) : Set ℝ)ᶜ = 0 := by
    have hS : (({0, 1} : Finset ℝ) : Set ℝ) = {0, 1} := by ext x; simp
    rw [hS]; exact realBernoulliMeasure_compl_zero_one (1 / 2)
  have hlt : maxPointMass μ < 1 := by rw [maxPointMass_realBernoulliMeasure_half]; norm_num
  obtain ⟨c₀, hc₀, q₀, hq₀0, hq₀1, hbound⟩ :=
    exists_levyConc_lt_one_of_maxPointMass_lt_one μ hlt hsupp
  exact ⟨μ, {0, 1}, inferInstance, hsupp, hlt,
    integral_sq_sub_mean_pos_of_maxPointMass_lt_one μ hlt hsupp,
    c₀, hc₀, q₀, hq₀0, hq₀1, hbound⟩

/-- **Negative witness**: the degenerate Dirac measure `Measure.dirac 0` has `maxPointMass = 1`,
zero variance, no pair of distinct atoms, and unit Lévy concentration at every radius `r ≥ 0`. -/
theorem not_exists_two_distinct_atoms_dirac :
    ¬ (∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧ 0 < (Measure.dirac (0 : ℝ)).real {s₁} ∧
        0 < (Measure.dirac (0 : ℝ)).real {s₂}) ∧
      (∫ x, (x - ∫ y, y ∂(Measure.dirac (0 : ℝ))) ^ 2 ∂(Measure.dirac (0 : ℝ))) = 0 ∧
      ∀ r : ℝ, 0 ≤ r → levyConc (id : ℝ → ℝ) (Measure.dirac (0 : ℝ)) r = 1 := by
  refine ⟨?_, by simp, fun r hr ↦ ?_⟩
  · rintro ⟨s₁, s₂, hne, h1, h2⟩
    have hzero : ∀ s : ℝ, 0 < (Measure.dirac (0 : ℝ)).real {s} → s = 0 := fun s hs ↦ by
      by_contra hne0
      have h0 : (Measure.dirac (0 : ℝ)).real {s} = 0 := by
        simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator,
          Set.mem_singleton_iff, Ne.symm hne0]
      linarith
    exact hne ((hzero s₁ h1).trans (hzero s₂ h2).symm)
  · refine le_antisymm (levyConc_le_one id (Measure.dirac 0) r) ?_
    have hle := measureReal_abs_sub_le_levyConc (id : ℝ → ℝ) (Measure.dirac (0 : ℝ)) r 0
    have hmeas : MeasurableSet {ω : ℝ | |(id : ℝ → ℝ) ω - 0| ≤ r} :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
        measurable_const
    have h1 : (Measure.dirac (0 : ℝ)).real {ω | |(id : ℝ → ℝ) ω - 0| ≤ r} = 1 := by
      rw [Measure.real, Measure.dirac_apply' _ hmeas]; simp [Set.indicator, hr]
    linarith

end Witnesses

end PaperLib.ProbabilityTheory
