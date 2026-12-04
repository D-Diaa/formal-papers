module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Pi

/-!
# Dirichlet Mixed Moments and Polynomial Integrals over Real and Complex Unit Spheres

This module establishes exact closed-form monomial integration formulas for the Dirichlet
distribution on the standard simplex and for the normalized uniform probability measures on real and
complex Euclidean unit spheres:

1. **Mixed monomial moments of the Dirichlet distribution**: for any finite nonempty index type `ι`,
   positive shape parameters `a : ι → ℝ` (`0 < a i`), and exponents `k : ι → ℕ`, the mixed moment
   `∫ y, (∏ i, y i ^ k i) ∂dirichletMeasure a` equals
   `(Γ(∑ i, a i) / Γ(∑ i, (a i + k i))) * ∏ i, (Γ(a i + k i) / Γ(a i))`, proved via the
   Gamma-Dirichlet radial independence factorization.
2. **Folland-Weyl polynomial integration over the real unit sphere**: under
   `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)` on
   `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`, any coordinate monomial `∏ i, (u.val i) ^ k i`
   vanishes whenever at least one exponent `k i` is odd, and for even exponents `k i = 2 * m i`
   evaluates in both Gamma and double-factorial form to
   `((|ι| - 2)‼ * ∏ i, (2 * m i - 1)‼) / (|ι| + 2 * ∑ i, m i - 2)‼`.
3. **Monomial `⋆`-integrals over the complex unit sphere**: transporting the uniform sphere law to
   `Metric.sphere (0 : EuclideanSpace ℂ ι) 1` along the canonical real-and-imaginary linear
   isometry, `∏ i, (z.val i) ^ a i * star (z.val i) ^ b i` integrates to `0` whenever `a ≠ b`, and
   `∏ i, ‖z.val i‖ ^ (2 * k i)` evaluates to `((|ι| - 1)! * ∏ i, (k i)!) / (|ι| + ∑ i, k i - 1)!`.

## Main declarations

- `ProbabilityTheory.integral_prod_pow_dirichletMeasure`: exact Gamma-ratio formula for mixed
  monomial moments of `TauCeti.Probability.dirichletMeasure`.
- `ProbabilityTheory.map_pairSum_dirichletMeasure_half`: summing real-and-imaginary coordinate pairs
  maps `dirichletMeasure (fun _ : ι × Bool ↦ 1 / 2)` to `dirichletMeasure (fun _ : ι ↦ 1)`.
- `Metric.integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd`: vanishing of real spherical
  monomial integrals with at least one odd exponent.
- `Metric.integral_prod_pow_two_mul_uniformSphereMeasure_eq_gamma`,
  `Metric.integral_prod_pow_two_mul_uniformSphereMeasure`,
  `Metric.integral_prod_pow_uniformSphereMeasure`: closed-form Gamma and double-factorial formulas
  for real spherical monomial integrals.
- `Metric.complexSphereUniformMeasure`, `Metric.isProbabilityMeasure_complexSphereUniformMeasure`,
  `Metric.integral_prod_pow_mul_star_pow_complexSphereUniformMeasure_eq_zero`,
  `Metric.integral_prod_norm_pow_two_mul_complexSphereUniformMeasure`: uniform probability measure
  and exact `⋆`-monomial integration formulas on the complex unit sphere.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Mixed Monomial Moments of the Dirichlet Distribution -/

/-- **Mixed monomial moments of the Dirichlet distribution.** For positive parameters `a : ι → ℝ`
on a finite nonempty index type `ι` and exponents `k : ι → ℕ`, the expectation of `∏ i, y_i^{k_i}`
under `dirichletMeasure a` equals `(Γ(∑ a_i) / Γ(∑ (a_i + k_i))) * ∏ i, (Γ(a_i + k_i) / Γ(a_i))`. -/
theorem integral_prod_pow_dirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    ∫ y : EuclideanSpace ℝ ι, (∏ i : ι, y i ^ k i) ∂dirichletMeasure a =
      (Real.Gamma (∑ i : ι, a i) / Real.Gamma (∑ i : ι, (a i + (k i : ℝ)))) *
        ∏ i : ι, (Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i)) := by
  classical
  have _ : IsProbabilityMeasure (dirichletMeasure a) := isProbabilityMeasure_dirichletMeasure ha
  let ν : Measure (ι → ℝ) := Measure.pi fun i : ι ↦ gammaMeasure (a i) 1
  let A : ℝ := ∑ i : ι, a i
  let K : ℕ := ∑ i : ι, k i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hmap := map_dirichletNormalize_sum_pi_gammaMeasure ha zero_lt_one
  let F : EuclideanSpace ℝ ι × ℝ → ℝ := fun p ↦ (∏ i : ι, p.1 i ^ k i) * p.2 ^ K
  have hF_meas : AEStronglyMeasurable F ((dirichletMeasure a).prod (gammaMeasure A 1)) := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  have hphi_meas : Measurable (fun x : ι → ℝ ↦ (dirichletNormalize x, ∑ i : ι, x i)) :=
    measurable_dirichletNormalize.prodMk (by fun_prop)
  have hprod :
      ∫ p, F p ∂((dirichletMeasure a).prod (gammaMeasure A 1)) =
        (∫ y : EuclideanSpace ℝ ι, (∏ i : ι, y i ^ k i) ∂dirichletMeasure a) *
          (∫ s : ℝ, s ^ K ∂gammaMeasure A 1) :=
    integral_prod_mul (fun y : EuclideanSpace ℝ ι ↦ ∏ i : ι, y i ^ k i) (fun s : ℝ ↦ s ^ K)
  have hlhs :
      ∫ p, F p ∂((dirichletMeasure a).prod (gammaMeasure A 1)) =
        ∫ x : ι → ℝ, (∏ i : ι, x i ^ k i) ∂ν := by
    rw [← hmap, integral_map hphi_meas.aemeasurable (hmap ▸ hF_meas)]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_sum_pi_gammaMeasure a (fun _ : ι ↦ (1 : ℝ))] with x hxsum
    simp only [F, dirichletNormalize_apply, div_pow, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum]
    have hpow_ne : (∑ j : ι, x j) ^ K ≠ 0 := pow_ne_zero K hxsum.ne'
    exact div_mul_cancel₀ _ hpow_ne
  have hpi :
      ∫ x : ι → ℝ, (∏ i : ι, x i ^ k i) ∂ν =
        ∏ i : ι, (Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i)) := by
    rw [integral_fintype_prod_eq_prod (f := fun i t ↦ t ^ k i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_pow_gammaMeasure (ha i) zero_lt_one (k i)]
    simp
  have hrad :
      ∫ s : ℝ, s ^ K ∂gammaMeasure A 1 = Real.Gamma (A + (K : ℝ)) / Real.Gamma A := by
    rw [integral_pow_gammaMeasure hA zero_lt_one K]
    simp
  have hAK_pos : 0 < A + (K : ℝ) := add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg K)
  have hGammaA_ne : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  have hGammaAK_ne : Real.Gamma (A + (K : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hAK_pos).ne'
  have hsum_eq : A + (K : ℝ) = ∑ i : ι, (a i + (k i : ℝ)) := by
    simp [A, K, Finset.sum_add_distrib]
  have heq :
      (∫ y : EuclideanSpace ℝ ι, (∏ i : ι, y i ^ k i) ∂dirichletMeasure a) *
        (Real.Gamma (A + (K : ℝ)) / Real.Gamma A) =
        ∏ i : ι, (Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i)) := by
    rw [← hrad, ← hprod, hlhs, hpi]
  rw [← hsum_eq]
  calc
    ∫ y : EuclideanSpace ℝ ι, (∏ i : ι, y i ^ k i) ∂dirichletMeasure a
      = (∏ i : ι, (Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i))) /
          (Real.Gamma (A + (K : ℝ)) / Real.Gamma A) :=
        eq_div_of_mul_eq (div_ne_zero hGammaAK_ne hGammaA_ne) heq
    _ = (Real.Gamma A / Real.Gamma (A + (K : ℝ))) *
          ∏ i : ι, (Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i)) := by
        field_simp [hGammaA_ne, hGammaAK_ne]

/-- Summing paired coordinates `(i, false)` and `(i, true)` pushes
`dirichletMeasure (fun _ : ι × Bool ↦ 1 / 2)` forward to `dirichletMeasure (fun _ : ι ↦ 1)`. -/
theorem map_pairSum_dirichletMeasure_half {ι : Type*} [Fintype ι] [Nonempty ι] :
    (dirichletMeasure (fun _ : ι × Bool ↦ (1 / 2 : ℝ))).map
      (fun y : EuclideanSpace ℝ (ι × Bool) ↦
        WithLp.toLp 2 (fun i : ι ↦ y (i, false) + y (i, true))) =
      dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) := by
  classical
  have hpos2 : ∀ _p : ι × Bool, 0 < (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hpos1 : ∀ _i : ι, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  rw [dirichletMeasure_of_pos hpos2, dirichletMeasure_of_pos hpos1]
  let S : EuclideanSpace ℝ (ι × Bool) → EuclideanSpace ℝ ι :=
    fun y ↦ WithLp.toLp 2 (fun i : ι ↦ y (i, false) + y (i, true))
  have hS_meas : Measurable S := by
    unfold S
    fun_prop
  rw [Measure.map_map hS_meas measurable_dirichletNormalize]
  have hf_eq :
      (FunOnFinite.map (M := ℝ) (Prod.fst : ι × Bool → ι)) =
        fun (x : ι × Bool → ℝ) (j : ι) ↦ x (j, false) + x (j, true) := by
    funext x j
    rw [FunOnFinite.map_apply_apply]
    have hfilt : (Finset.univ.filter fun p : ι × Bool ↦ p.1 = j) = {(j, false), (j, true)} := by
      ext ⟨i, b⟩
      cases b <;> simp
    have hne : ((j, false) : ι × Bool) ≠ (j, true) := by simp
    rw [hfilt, Finset.sum_pair hne]
  have hf_meas : Measurable (FunOnFinite.map (M := ℝ) (Prod.fst : ι × Bool → ι)) := by
    rw [hf_eq]
    fun_prop
  have hfun := map_funOnFinite_map_pi_gammaMeasure (f := (Prod.fst : ι × Bool → ι))
    Prod.fst_surjective hpos2 zero_lt_one
  have hsum_half :
      (fun j : ι ↦ gammaMeasure (∑ p : ι × Bool with p.1 = j, (1 / 2 : ℝ)) 1) =
        fun _ : ι ↦ gammaMeasure 1 1 := by
    ext j
    have hfilt : (Finset.univ.filter fun p : ι × Bool ↦ p.1 = j) = {(j, false), (j, true)} := by
      ext ⟨i, b⟩
      cases b <;> simp
    have hne : ((j, false) : ι × Bool) ≠ (j, true) := by simp
    rw [hfilt, Finset.sum_pair hne]
    norm_num
  rw [hsum_half] at hfun
  rw [← hfun, Measure.map_map measurable_dirichletNormalize hf_meas]
  congr 1
  ext x i
  simp only [Function.comp_apply, S, dirichletNormalize_apply, hf_eq]
  have htot : (∑ p : ι × Bool, x p) = ∑ j : ι, (x (j, false) + x (j, true)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_comm]
  change x (i, false) / ∑ j : ι × Bool, x j + x (i, true) / ∑ j : ι × Bool, x j =
    (x (i, false) + x (i, true)) / ∑ j : ι, (x (j, false) + x (j, true))
  rw [← add_div, htot]

end ProbabilityTheory

namespace Metric

/-! ### 2. Monomial Integrals over the Real Unit Sphere -/

private def coordFlipEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun i ↦ if i = i₀ then -x i else x i)
  map_add' x y := by
    ext i
    change (if i = i₀ then -(x i + y i) else x i + y i) =
      (if i = i₀ then -x i else x i) + (if i = i₀ then -y i else y i)
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    by_cases h : i = i₀ <;> simp [h]
  invFun x := WithLp.toLp 2 (fun i ↦ if i = i₀ then -x i else x i)
  left_inv x := by
    ext i
    by_cases h : i = i₀ <;> simp [h]
  right_inv x := by
    ext i
    by_cases h : i = i₀ <;> simp [h]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = i₀ <;> simp [h]

/-- **Vanishing of odd spherical monomial integrals.** On the real unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ ι) 1`, if at least one exponent `k i` is odd, the integral of
`∏ i, (u.val i) ^ k i` against `uniformSphereMeasure` vanishes. -/
theorem integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hodd : ∃ i : ι, Odd (k i)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i : ι, (u.val i) ^ k i)
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  classical
  rcases hodd with ⟨i₀, hi₀⟩
  let f := coordFlipEquiv i₀
  let g : sphere (0 : EuclideanSpace ℝ ι) 1 → sphere (0 : EuclideanSpace ℝ ι) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg_val : ∀ u : sphere (0 : EuclideanSpace ℝ ι) 1, (g u).val = f u.val := fun _ ↦ rfl
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  let ψ : sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun u ↦ ∏ i : ι, (u.val i) ^ k i
  have hψ_meas : AEStronglyMeasurable ψ (uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
    refine Continuous.aestronglyMeasurable ?_
    unfold ψ
    fun_prop
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι)) hg_meas.aemeasurable
    (f.map_uniformSphereMeasure ▸ hψ_meas)
  rw [f.map_uniformSphereMeasure] at hmap
  have hneg : ∀ u : sphere (0 : EuclideanSpace ℝ ι) 1, ψ (g u) = -ψ u := by
    intro u
    dsimp only [ψ]
    rw [hg_val u]
    have hf_app : ∀ i : ι, f u.val i = if i = i₀ then -u.val i else u.val i := fun _ ↦ rfl
    simp_rw [hf_app]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        (∏ x ∈ Finset.univ.erase i₀,
          (if x = i₀ then -u.val x else u.val x) ^ k x) =
          ∏ x ∈ Finset.univ.erase i₀, u.val x ^ k x := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest]
    simp only [↓reduceIte, hi₀.neg_pow, neg_mul]
  simp_rw [hneg, integral_neg] at hmap
  linarith

private lemma gamma_half_add_nat (m : ℕ) :
    Real.Gamma (1 / 2 + (m : ℝ)) / Real.Gamma (1 / 2) =
      ((2 * m - 1).doubleFactorial : ℝ) / (2 : ℝ) ^ m := by
  induction m with
  | zero =>
    have hpos : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [Nat.cast_zero, add_zero, div_self hpos]
    simp
  | succ m ih =>
    have hpos : (1 / 2 : ℝ) + (m : ℝ) ≠ 0 := by positivity
    have hcast : (1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) = ((1 / 2 : ℝ) + (m : ℝ)) + 1 := by
      push_cast; ring
    rw [hcast, Real.Gamma_add_one hpos, mul_div_assoc, ih]
    have hdf : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hdf, Nat.doubleFactorial_add_one]
    push_cast
    ring

private lemma gamma_half_card_ratio (N M : ℕ) (hN : 1 ≤ N) :
    Real.Gamma ((N : ℝ) / 2 + (M : ℝ)) / Real.Gamma ((N : ℝ) / 2) =
      (((N + 2 * M - 2).doubleFactorial : ℝ) / ((N - 2).doubleFactorial : ℝ)) / (2 : ℝ) ^ M := by
  induction M with
  | zero =>
    have hGN : Real.Gamma ((N : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hdf : ((N - 2).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    rw [Nat.cast_zero, add_zero, div_self hGN, Nat.mul_zero, Nat.add_zero, div_self hdf, pow_zero,
      div_one]
  | succ M ih =>
    have hpos : (N : ℝ) / 2 + (M : ℝ) ≠ 0 := by positivity
    have hcast : (N : ℝ) / 2 + ((M + 1 : ℕ) : ℝ) = ((N : ℝ) / 2 + (M : ℝ)) + 1 := by
      push_cast; ring
    rw [hcast, Real.Gamma_add_one hpos, mul_div_assoc, ih]
    have hdf : ((N + 2 * (M + 1) - 2).doubleFactorial : ℝ) =
        ((N + 2 * M : ℕ) : ℝ) * ((N + 2 * M - 2).doubleFactorial : ℝ) := by
      rcases eq_or_lt_of_le hN with rfl | hN2
      · cases M with
        | zero => simp
        | succ M' =>
          have hsub1 : 1 + 2 * (M' + 1 + 1) - 2 = (1 + 2 * (M' + 1) - 2) + 2 := by omega
          have hsub2 : (1 + 2 * (M' + 1) - 2) + 2 = 1 + 2 * (M' + 1) := by omega
          rw [hsub1, Nat.doubleFactorial_add_two, hsub2]
          push_cast; ring
      · have hsub1 : N + 2 * (M + 1) - 2 = (N + 2 * M - 2) + 2 := by omega
        have hsub2 : (N + 2 * M - 2) + 2 = N + 2 * M := by omega
        rw [hsub1, Nat.doubleFactorial_add_two, hsub2]
        push_cast; ring
    rw [hdf, pow_succ]
    have hne : ((N - 2).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    push_cast
    field_simp [hne]

/-- **Gamma-form even monomial integral over the real unit sphere.** -/
theorem integral_prod_pow_two_mul_uniformSphereMeasure_eq_gamma {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ι → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i : ι, (u.val i) ^ (2 * m i))
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2 + ∑ i : ι, (m i : ℝ))) *
        ∏ i : ι, (Real.Gamma (1 / 2 + (m i : ℝ)) / Real.Gamma (1 / 2)) := by
  have hsq := TauCeti.Probability.map_sq_uniformSphereMeasure (ι := ι)
  let sqMap : sphere (0 : EuclideanSpace ℝ ι) 1 → EuclideanSpace ℝ ι :=
    fun u ↦ WithLp.toLp 2 (fun i : ι ↦ (u.val i) ^ 2)
  have hsq_meas : Measurable sqMap := by
    unfold sqMap
    fun_prop
  let g : EuclideanSpace ℝ ι → ℝ := fun y ↦ ∏ i : ι, y i ^ m i
  have hg_meas : AEStronglyMeasurable g (dirichletMeasure (fun _ : ι ↦ (1 / 2 : ℝ))) := by
    refine Continuous.aestronglyMeasurable ?_
    unfold g
    fun_prop
  have hint := integral_map hsq_meas.aemeasurable (hsq ▸ hg_meas)
  rw [hsq, ProbabilityTheory.integral_prod_pow_dirichletMeasure (fun _ ↦ by norm_num) m] at hint
  have hfun :
      (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i : ι, (u.val i) ^ (2 * m i)) =
        fun u ↦ g (sqMap u) := by
    ext u
    simp only [g, sqMap]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact pow_mul (u.val i) 2 (m i)
  rw [hfun, ← hint]
  have hsum1 : (∑ _i : ι, (1 / 2 : ℝ)) = (Fintype.card ι : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  have hsum2 :
      (∑ i : ι, ((1 / 2 : ℝ) + (m i : ℝ))) = (Fintype.card ι : ℝ) / 2 + ∑ i : ι, (m i : ℝ) := by
    rw [Finset.sum_add_distrib, hsum1]
  rw [hsum1, hsum2]

/-- **Folland-Weyl double-factorial formula for even monomials on the real unit sphere.** -/
theorem integral_prod_pow_two_mul_uniformSphereMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ι → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i : ι, (u.val i) ^ (2 * m i))
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (((Fintype.card ι - 2).doubleFactorial : ℝ) *
        ∏ i : ι, ((2 * m i - 1).doubleFactorial : ℝ)) /
        ((Fintype.card ι + 2 * ∑ i : ι, m i - 2).doubleFactorial : ℝ) := by
  rw [integral_prod_pow_two_mul_uniformSphereMeasure_eq_gamma]
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos
  let M : ℕ := ∑ i : ι, m i
  have hsum_cast : (∑ i : ι, (m i : ℝ)) = (M : ℝ) := by simp [M]
  rw [hsum_cast]
  have hrat := gamma_half_card_ratio (Fintype.card ι) M hN
  have hinv :
      Real.Gamma ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2 + (M : ℝ)) =
      (2 : ℝ) ^ M * ((Fintype.card ι - 2).doubleFactorial : ℝ) /
        ((Fintype.card ι + 2 * M - 2).doubleFactorial : ℝ) := by
    have hG1 : 0 < Real.Gamma ((Fintype.card ι : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma ((Fintype.card ι : ℝ) / 2 + (M : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hdf1 : ((Fintype.card ι - 2).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hdf2 : ((Fintype.card ι + 2 * M - 2).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
    rw [← inv_div, hrat]
    field_simp [hG1.ne', hG2.ne', hdf1, hdf2, h2]
  have hprod :
      (∏ i : ι, (Real.Gamma (1 / 2 + (m i : ℝ)) / Real.Gamma (1 / 2))) =
        (∏ i : ι, ((2 * m i - 1).doubleFactorial : ℝ)) / (2 : ℝ) ^ M := by
    simp_rw [gamma_half_add_nat, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hinv, hprod]
  have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hdf2 : ((Fintype.card ι + 2 * M - 2).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hM_def : ∑ i : ι, m i = M := rfl
  rw [hM_def]
  field_simp [h2, hdf2]

/-- **Complete Folland-Weyl monomial integration formula on the real unit sphere.** For arbitrary
exponents `k : ι → ℕ` on a finite nonempty index type `ι`, `∫_{S(ℝ^ι)} ∏ i, u_i^{k_i} dσ(u)` equals
`((|ι| - 2)‼ * ∏ i, (k_i - 1)‼) / (|ι| + ∑ i, k_i - 2)‼` if every `k_i` is even, and `0`
otherwise. -/
theorem integral_prod_pow_uniformSphereMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ι → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1, (∏ i : ι, (u.val i) ^ k i)
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      if ∀ i : ι, Even (k i) then
        (((Fintype.card ι - 2).doubleFactorial : ℝ) *
          ∏ i : ι, ((k i - 1).doubleFactorial : ℝ)) /
          ((Fintype.card ι + ∑ i : ι, k i - 2).doubleFactorial : ℝ)
      else 0 := by
  split_ifs with heven
  · let m : ι → ℕ := fun i ↦ k i / 2
    have hkm : ∀ i : ι, k i = 2 * m i := fun i ↦ by
      rcases heven i with ⟨r, hr⟩
      simp [m, hr]
      omega
    have hsum : (∑ i : ι, k i) = 2 * ∑ i : ι, m i := by
      calc
        (∑ i : ι, k i) = ∑ i : ι, 2 * m i := Finset.sum_congr rfl fun i _ ↦ hkm i
        _ = 2 * ∑ i : ι, m i := (Finset.mul_sum Finset.univ m 2).symm
    have hprod_eq :
        (∏ i : ι, ((2 * m i - 1).doubleFactorial : ℝ)) =
          ∏ i : ι, ((k i - 1).doubleFactorial : ℝ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← hkm i]
    have hint_eq :
        (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∏ i : ι, (u.val i) ^ k i) =
          fun u ↦ ∏ i : ι, (u.val i) ^ (2 * m i) := by
      ext u
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hkm i]
    rw [hint_eq, integral_prod_pow_two_mul_uniformSphereMeasure m, hprod_eq, ← hsum]
  · push Not at heven
    rcases heven with ⟨i₀, hi₀⟩
    exact integral_prod_pow_uniformSphereMeasure_eq_zero_of_odd ⟨i₀, hi₀⟩

/-- Sanity check on `S² ⊂ ℝ³`: `∫_{S²} u₀² dσ = 1 / 3`. -/
theorem integral_sq_coord_uniformSphereMeasure_fin_three :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (u.val 0) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 3 := by
  let k : Fin 3 → ℕ := ![2, 0, 0]
  have hrew :
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (u.val 0) ^ 2) =
        fun u ↦ ∏ i : Fin 3, (u.val i) ^ k i := by
    ext u
    simp [Fin.prod_univ_three, k]
  rw [hrew, integral_prod_pow_uniformSphereMeasure]
  have hev : ∀ i : Fin 3, Even (k i) := by
    intro i
    fin_cases i <;> decide
  simp [hev, Fin.prod_univ_three, Fin.sum_univ_three, k]

/-! ### 3. Monomial `⋆`-Integrals over the Complex Unit Sphere -/

/-- Canonical `ℝ`-linear isometric equivalence between `EuclideanSpace ℂ ι` and
`EuclideanSpace ℝ (ι × Bool)` reading real and imaginary coordinates. -/
def complexToRealPairEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Bool) where
  toFun z := WithLp.toLp 2 fun p : ι × Bool ↦ if p.2 then (z p.1).im else (z p.1).re
  map_add' z w := by
    ext ⟨i, b⟩
    cases b <;> simp
  map_smul' c z := by
    ext ⟨i, b⟩
    cases b <;> simp
  invFun x := WithLp.toLp 2 fun i : ι ↦ ⟨x (i, false), x (i, true)⟩
  left_inv z := by
    ext i
    apply Complex.ext <;> rfl
  right_inv x := by
    ext ⟨i, b⟩
    cases b <;> rfl
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : (z i).re ^ 2 + (z i).im ^ 2 = ‖z i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simpa [add_comm] using hsq

/-- Every `ℝ`-linear isometric equivalence maps the unit sphere at `0` into the unit sphere at
`0`. -/
theorem mem_sphere_of_linearIsometryEquiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    L x ∈ sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm] at hx ⊢
  rw [L.norm_map, hx]

/-- Normalized uniform probability measure on the complex unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ ι) 1`, pushed forward from
`uniformSphereMeasure (EuclideanSpace ℝ (ι × Bool))` along the canonical real-and-imaginary linear
isometry `EuclideanSpace ℝ (ι × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι`. -/
def complexSphereUniformMeasure (ι : Type*) [Fintype ι] :
    Measure (sphere (0 : EuclideanSpace ℂ ι) 1) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (ι × Bool))).map
    (Subtype.map (complexToRealPairEquiv ι).symm
      fun _ hx ↦ mem_sphere_of_linearIsometryEquiv (complexToRealPairEquiv ι).symm hx)

theorem complexSphereUniformMeasure_def (ι : Type*) [Fintype ι] :
    complexSphereUniformMeasure ι =
      (uniformSphereMeasure (EuclideanSpace ℝ (ι × Bool))).map
        (Subtype.map (complexToRealPairEquiv ι).symm
          fun _ hx ↦ mem_sphere_of_linearIsometryEquiv (complexToRealPairEquiv ι).symm hx) := by
  rfl

instance isProbabilityMeasure_complexSphereUniformMeasure (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (complexSphereUniformMeasure ι) := by
  rw [complexSphereUniformMeasure_def]
  have hmeas : Measurable
      (Subtype.map (complexToRealPairEquiv ι).symm
        (fun _ hx ↦ mem_sphere_of_linearIsometryEquiv (complexToRealPairEquiv ι).symm hx)) :=
    (complexToRealPairEquiv ι).symm.continuous.measurable.subtype_map _
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

private def complexCoordPhaseEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (θ : ℝ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun z := WithLp.toLp 2 fun i ↦
    if i = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * z i else z i
  map_add' z w := by
    ext i
    by_cases h : i = i₀ <;> simp [h, mul_add]
  map_smul' c z := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp [Complex.real_smul, mul_left_comm]
    · simp [h]
  invFun z := WithLp.toLp 2 fun i ↦
    if i = i₀ then Complex.exp (-(Complex.I * (θ : ℂ))) * z i else z i
  left_inv z := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp [← mul_assoc, ← Complex.exp_add]
    · simp [h]
  right_inv z := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp [← mul_assoc, ← Complex.exp_add]
    · simp [h]
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = i₀
    · subst h
      have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      simp [hexp]
    · simp [h]

private def realPairPhaseEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (θ : ℝ) :
    EuclideanSpace ℝ (ι × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Bool) :=
  (complexToRealPairEquiv ι).symm.trans <|
    (complexCoordPhaseEquiv i₀ θ).trans (complexToRealPairEquiv ι)

/-- **Vanishing of unbalanced `⋆`-monomial integrals on the complex unit sphere.** Whenever
`a ≠ b`, `∫ z, (∏ i, (z.val i) ^ a i * star (z.val i) ^ b i) ∂complexSphereUniformMeasure ι = 0`. -/
theorem integral_prod_pow_mul_star_pow_complexSphereUniformMeasure_eq_zero
    {ι : Type*} [Fintype ι] {a b : ι → ℕ} (hne : a ≠ b) :
    ∫ z : sphere (0 : EuclideanSpace ℂ ι) 1,
        (∏ i : ι, (z.val i) ^ a i * star (z.val i) ^ b i)
        ∂complexSphereUniformMeasure ι = 0 := by
  classical
  have hex : ∃ i₀ : ι, a i₀ ≠ b i₀ := Function.ne_iff.mp hne
  rcases hex with ⟨i₀, hi₀⟩
  let d : ℤ := (a i₀ : ℤ) - (b i₀ : ℤ)
  have hd : d ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hi₀)
  let θ : ℝ := Real.pi / (2 * |d| : ℝ)
  let rotR := realPairPhaseEquiv i₀ θ
  let gR : sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1 →
      sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1 :=
    Subtype.map rotR fun _ hx ↦ mem_sphere_of_linearIsometryEquiv rotR hx
  have hgR_meas : Measurable gR := rotR.continuous.measurable.subtype_map _
  let toC : sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1 →
      sphere (0 : EuclideanSpace ℂ ι) 1 :=
    Subtype.map (complexToRealPairEquiv ι).symm
      fun _ hx ↦ mem_sphere_of_linearIsometryEquiv (complexToRealPairEquiv ι).symm hx
  have htoC_meas : Measurable toC :=
    (complexToRealPairEquiv ι).symm.continuous.measurable.subtype_map _
  let ψ : sphere (0 : EuclideanSpace ℂ ι) 1 → ℂ :=
    fun z ↦ ∏ i : ι, (z.val i) ^ a i * star (z.val i) ^ b i
  have hψ_meas : AEStronglyMeasurable ψ (complexSphereUniformMeasure ι) := by
    refine Continuous.aestronglyMeasurable ?_
    unfold ψ
    fun_prop
  rw [complexSphereUniformMeasure_def]
  have hint1 := integral_map htoC_meas.aemeasurable hψ_meas
  rw [hint1]
  have hψC_meas :
      AEStronglyMeasurable (fun u ↦ ψ (toC u))
        (uniformSphereMeasure (EuclideanSpace ℝ (ι × Bool))) := by
    refine Continuous.aestronglyMeasurable ?_
    unfold ψ toC
    fun_prop
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ (ι × Bool)))
    hgR_meas.aemeasurable (rotR.map_uniformSphereMeasure ▸ hψC_meas)
  rw [rotR.map_uniformSphereMeasure] at hmap
  let ω : ℂ := Complex.exp (Complex.I * (θ : ℂ)) ^ a i₀ *
    star (Complex.exp (Complex.I * (θ : ℂ))) ^ b i₀
  have htoC_rot :
      ∀ (u : sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1) (i : ι),
        (toC (gR u)).val i =
          if i = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * (toC u).val i else (toC u).val i := by
    intro u i
    have hval : (toC (gR u)).val = complexCoordPhaseEquiv i₀ θ (toC u).val := by
      change (complexToRealPairEquiv ι).symm
        ((complexToRealPairEquiv ι) (complexCoordPhaseEquiv i₀ θ
          ((complexToRealPairEquiv ι).symm u.val))) = _
      exact (complexToRealPairEquiv ι).symm_apply_apply _
    rw [hval]
    rfl
  have hscale : ∀ u : sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1,
      ψ (toC (gR u)) = ω * ψ (toC u) := by
    intro u
    dsimp only [ψ]
    simp_rw [htoC_rot u]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        (∏ x ∈ Finset.univ.erase i₀,
          ((if x = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * (toC u).val x
            else (toC u).val x) ^ a x *
            star (if x = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * (toC u).val x
              else (toC u).val x) ^ b x)) =
          ∏ x ∈ Finset.univ.erase i₀, ((toC u).val x ^ a x * star ((toC u).val x) ^ b x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest]
    simp only [↓reduceIte, mul_pow, star_mul']
    dsimp [ω]
    ring
  simp_rw [hscale, integral_const_mul] at hmap
  have hω_ne_one : ω ≠ 1 := by
    change Complex.exp (Complex.I * (θ : ℂ)) ^ a i₀ *
      star (Complex.exp (Complex.I * (θ : ℂ))) ^ b i₀ ≠ 1
    have hstar : star (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (-(Complex.I * (θ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    let x : ℝ := (d : ℝ) * θ
    have hexp_arg :
        (a i₀ : ℂ) * (Complex.I * (θ : ℂ)) + (b i₀ : ℂ) * -(Complex.I * (θ : ℂ)) =
          (x : ℂ) * Complex.I := by
      simp only [x, d]
      push_cast
      ring
    rw [hexp_arg]
    intro h1
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    have hre : Real.sin x = 0 := by
      have him := congr_arg Complex.im h1
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.one_im] at him
      exact him
    have hd_real_pos : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd)
    have hθ_eq : θ = Real.pi / (2 * |(d : ℝ)|) := by
      simp only [θ, Int.cast_abs]
    have hθ_pos : 0 < θ := by
      rw [hθ_eq]
      exact div_pos Real.pi_pos (mul_pos two_pos hd_real_pos)
    have hval : |x| = Real.pi / 2 := by
      rw [show x = (d : ℝ) * θ from rfl, abs_mul, abs_of_pos hθ_pos, hθ_eq]
      field_simp [hd_real_pos.ne']
    rcases abs_cases x with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq] at hval
      rw [hval, Real.sin_pi_div_two] at hre
      norm_num at hre
    · have hneg : x = -(Real.pi / 2) := by linarith
      rw [hneg, Real.sin_neg, Real.sin_pi_div_two] at hre
      norm_num at hre
  have hsub : (ω - 1) * ∫ u : sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1, ψ (toC u)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (ι × Bool)) = 0 := by
    linear_combination -hmap
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne_one)

/-- **Factorial formula for modulus monomials over the complex unit sphere.** On a finite nonempty
index type `ι`, for any exponents `k : ι → ℕ`,
`∫ z, (∏ i, ‖z.val i‖ ^ (2 * k i)) ∂complexSphereUniformMeasure ι =`
`((|ι| - 1)! * ∏ i, (k i)!) / (|ι| + ∑ i, k i - 1)!`. -/
theorem integral_prod_norm_pow_two_mul_complexSphereUniformMeasure
    {ι : Type*} [Fintype ι] [Nonempty ι] (k : ι → ℕ) :
    ∫ z : sphere (0 : EuclideanSpace ℂ ι) 1, (∏ i : ι, ‖z.val i‖ ^ (2 * k i))
        ∂complexSphereUniformMeasure ι =
      (((Fintype.card ι - 1).factorial : ℝ) * ∏ i : ι, ((k i).factorial : ℝ)) /
        ((Fintype.card ι + ∑ i : ι, k i - 1).factorial : ℝ) := by
  classical
  let e := complexToRealPairEquiv ι
  let gSphere : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1 :=
    Subtype.map e fun _ hz ↦ mem_sphere_of_linearIsometryEquiv e hz
  have hgSphere_meas : Measurable gSphere := e.continuous.measurable.subtype_map _
  let sqPair : sphere (0 : EuclideanSpace ℝ (ι × Bool)) 1 → EuclideanSpace ℝ (ι × Bool) :=
    fun u ↦ WithLp.toLp 2 (fun p : ι × Bool ↦ (u.val p) ^ 2)
  have hsqPair_meas : Measurable sqPair := by
    unfold sqPair
    fun_prop
  let pairSum : EuclideanSpace ℝ (ι × Bool) → EuclideanSpace ℝ ι :=
    fun y ↦ WithLp.toLp 2 (fun i : ι ↦ y (i, false) + y (i, true))
  have hpairSum_meas : Measurable pairSum := by
    unfold pairSum
    fun_prop
  let Φ : sphere (0 : EuclideanSpace ℂ ι) 1 → EuclideanSpace ℝ ι :=
    pairSum ∘ sqPair ∘ gSphere
  have hΦ_meas : Measurable Φ := hpairSum_meas.comp (hsqPair_meas.comp hgSphere_meas)
  have hg_inv :
      (complexSphereUniformMeasure ι).map gSphere =
        uniformSphereMeasure (EuclideanSpace ℝ (ι × Bool)) := by
    rw [complexSphereUniformMeasure_def, Measure.map_map hgSphere_meas
      ((e.symm.continuous.measurable.subtype_map _))]
    have hid :
        (gSphere ∘ Subtype.map e.symm
          fun _ hx ↦ mem_sphere_of_linearIsometryEquiv e.symm hx) = id := by
      ext u : 1
      apply Subtype.ext
      exact e.right_inv u.val
    rw [hid, Measure.map_id]
  have hΦ_map :
      (complexSphereUniformMeasure ι).map Φ =
        dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) := by
    unfold Φ
    rw [← Measure.map_map hpairSum_meas (hsqPair_meas.comp hgSphere_meas),
      ← Measure.map_map hsqPair_meas hgSphere_meas,
      hg_inv,
      TauCeti.Probability.map_sq_uniformSphereMeasure,
      ProbabilityTheory.map_pairSum_dirichletMeasure_half]
  let mon : EuclideanSpace ℝ ι → ℝ := fun y ↦ ∏ i : ι, y i ^ k i
  have hmon_meas : AEStronglyMeasurable mon (dirichletMeasure (fun _ : ι ↦ (1 : ℝ))) := by
    refine Continuous.aestronglyMeasurable ?_
    unfold mon
    fun_prop
  have hint := integral_map hΦ_meas.aemeasurable (hΦ_map ▸ hmon_meas)
  rw [hΦ_map, ProbabilityTheory.integral_prod_pow_dirichletMeasure (fun _ ↦ zero_lt_one) k] at hint
  have hfun :
      (fun z : sphere (0 : EuclideanSpace ℂ ι) 1 ↦ ∏ i : ι, ‖z.val i‖ ^ (2 * k i)) =
        fun z ↦ mon (Φ z) := by
    ext z
    have hg_val : (gSphere z).val = e z.val := rfl
    simp only [mon, Φ, Function.comp_apply, pairSum, sqPair, hg_val, e, complexToRealPairEquiv]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsq : ‖z.val i‖ ^ 2 = (z.val i).re ^ 2 + (z.val i).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [pow_mul, hsq]
    rfl
  rw [hfun, ← hint]
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hsum1 : (∑ _i : ι, (1 : ℝ)) = (Fintype.card ι : ℝ) := by simp
  have hsum2 :
      (∑ i : ι, ((1 : ℝ) + (k i : ℝ))) = ((Fintype.card ι + ∑ i : ι, k i : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, hsum1]
    push_cast; ring
  rw [hsum1, hsum2]
  have hGN : Real.Gamma (Fintype.card ι : ℝ) = ((Fintype.card ι - 1).factorial : ℝ) := by
    have h1 : (Fintype.card ι : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hN).symm
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hGNK :
      Real.Gamma ((Fintype.card ι + ∑ i : ι, k i : ℕ) : ℝ) =
        ((Fintype.card ι + ∑ i : ι, k i - 1).factorial : ℝ) := by
    have h1 : ((Fintype.card ι + ∑ i : ι, k i : ℕ) : ℝ) =
        ((Fintype.card ι + ∑ i : ι, k i - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (le_trans hN (Nat.le_add_right _ _))).symm
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hprod :
      (∏ i : ι, (Real.Gamma ((1 : ℝ) + (k i : ℝ)) / Real.Gamma 1)) =
        ∏ i : ι, ((k i).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.Gamma_one, div_one, add_comm, Real.Gamma_nat_eq_factorial]
  rw [hGN, hGNK, hprod, div_mul_eq_mul_div]

/-- Sanity check on `S¹_ℂ ⊂ ℂ²`: `∫_{S¹_ℂ} ‖z₀‖² dσ = 1 / 2`. -/
theorem integral_norm_sq_coord_complexSphereUniformMeasure_fin_two :
    ∫ z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, ‖z.val 0‖ ^ 2
        ∂complexSphereUniformMeasure (Fin 2) = 1 / 2 := by
  let k : Fin 2 → ℕ := ![1, 0]
  have hrew :
      (fun z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ ‖z.val 0‖ ^ 2) =
        fun z ↦ ∏ i : Fin 2, ‖z.val i‖ ^ (2 * k i) := by
    ext z
    simp [Fin.prod_univ_two, k]
  rw [hrew, integral_prod_norm_pow_two_mul_complexSphereUniformMeasure]
  simp [Fin.prod_univ_two, Fin.sum_univ_two, k]

end Metric
