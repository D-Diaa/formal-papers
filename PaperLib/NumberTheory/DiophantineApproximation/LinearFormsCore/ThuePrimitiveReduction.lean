module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import PaperLib.NumberTheory.DiophantineApproximation.HeightLogForm
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MahlerMeasure
import PaperLib.NumberTheory.Diophantine.ThueMahlerSiegel
import PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.WeilHeight
import PaperLib.NumberTheory.Height.MahlerSeparation
import PaperLib.NumberTheory.LehmerSequence.Archimedean
import PaperLib.NumberTheory.LehmerSequence.CarmichaelFibonacci
import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MahlerMeasure

/-!
# Effective Thue Equation and Lehmer Primitive-Divisor Reductions

This module establishes effective reduction lemmas bridging Thue Diophantine equations and
Lehmer/Lucas primitive-divisor problems to explicit bounds on linear forms in logarithms, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

* `thueClosestFactorConst`: explicit Mahler-measure constant for the closest linear factor of a
  separable Thue form.
* `thueSiegelRatioConst`: explicit Mahler-measure constant controlling the deviation of the Siegel
  ratio from `1`.
* `thueMahlerThreshold`: explicit threshold `Y₀(f, m)` above which the Siegel ratio error is at most
  `1 / 2`.

## Main results

* **Effective Thue reductions**:
  `thue_closest_factor_upper_bound_of_mahler`, `thue_siegel_ratio_sub_one_le_of_mahler`,
  `thue_siegel_logForm_upper_bound`, `absLogHeight₁_le_log_mahlerMeasure_div_natDegree_minpoly`,
  `absLogHeight₁_le_log_mahlerMeasure_of_aeval_eq_zero`, and `thue_root_height_bound`.
* **Lehmer and Lucas primitive-divisor index reductions**:
  `lehmerIntrinsicPart_eq_one_of_not_exists_primitive_divisor`,
  `natAbs_lehmerCyclotomicInt_le_of_lehmerIntrinsicPart_eq_one`,
  `natAbs_lehmerCyclotomicInt_le_of_no_primitive_divisor`,
  `lehmerCyclotomicComplex_norm_le_of_lehmerIntrinsicPart_eq_one`,
  `lehmerCyclotomicComplex_norm_le_of_no_primitive_divisor`,
  `norm_lehmerPair_eq_of_neg_disc`, `abs_log_norm_one_sub_div_pow_sum_le`,
  `exists_divisor_norm_one_sub_pow_le_of_neg_disc`,
  `exists_divisor_linearForm_bound_of_neg_disc`,
  `real_lehmer_sqrt_totient_log_bound_of_no_primitive_divisor`,
  `index_le_twelve_of_lehmerIntrinsicPart_eq_one_of_real`,
  `index_le_twelve_of_no_primitive_divisor_of_real`, and
  `lucas_index_le_twelve_of_no_primitive_divisor_of_real`.

## References

* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge Studies in
  Advanced Mathematics 146, Cambridge University Press, 2015.
* Yu. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. 539 (2001), 75–122.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open scoped BigOperators ArithmeticFunction.Moebius
open Polynomial PaperLib.NumberField.BakerThueMahler

section EffectiveThueReduction

private noncomputable def mahlerRootSepLB (f : ℤ[X]) : ℝ :=
  Real.sqrt 3 /
    ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
      (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1))

private lemma map_intCast_complex_ne_zero {f : ℤ[X]} (hf : f ≠ 0) :
    f.map (Int.castRingHom ℂ) ≠ 0 :=
  fun h0 ↦ hf (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h0))

private lemma mahlerRootSepLB_pos {f : ℤ[X]} (hn : 2 ≤ f.natDegree) :
    0 < mahlerRootSepLB f := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hM_pos : 0 < (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.mahlerMeasure_pos_of_ne_zero (map_intCast_complex_ne_zero hf_ne)
  have _hn_pos : (0 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < f.natDegree)
  rw [mahlerRootSepLB]
  positivity

private lemma mahlerRootSepLB_lt_norm_sub {K : Type*} [Field K] (σ : K →+* ℂ)
    {f : ℤ[X]} (hn : 2 ≤ f.natDegree) (hsep : (f.map (Int.castRingHom ℂ)).Separable)
    {n : ℕ} (_hdeg : f.natDegree = n) (α : Fin n → K) (hinj : Function.Injective α)
    (hroot : ∀ i, Polynomial.aeval (α i) f = 0) {i j : Fin n} (hij : i ≠ j) :
    mahlerRootSepLB f < ‖σ (α i) - σ (α j)‖ := by
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hfC_ne : fC ≠ 0 := map_intCast_complex_ne_zero hf_ne
  have hisRoot : ∀ k : Fin n, fC.IsRoot (σ (α k)) := fun k ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    have h1 := congrArg σ (hroot k)
    rw [map_zero, Polynomial.aeval_def] at h1
    simpa [Polynomial.eval₂_map, RingHom.comp_apply] using h1
  have hne : σ (α i) ≠ σ (α j) := fun heq ↦ hij (hinj (σ.injective heq))
  have hsep_lb := Polynomial.mahler_lower_bound_rootSeparation_int hsep hn
  exact hsep_lb.trans_le (Polynomial.rootSeparation_le_norm_sub hfC_ne (hisRoot i) (hisRoot j) hne)

private lemma norm_sub_le_two_mul_mahlerMeasure_int {K : Type*} [Field K] (σ : K →+* ℂ)
    {f : ℤ[X]} (hf : f ≠ 0) {n : ℕ} (α : Fin n → K)
    (hroot : ∀ i, Polynomial.aeval (α i) f = 0) (j k : Fin n) :
    ‖σ (α j) - σ (α k)‖ ≤ 2 * (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hfC_ne : fC ≠ 0 := map_intCast_complex_ne_zero hf
  have hdeg_eq : fC.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hlc_ge : (1 : ℝ) ≤ ‖fC.leadingCoeff‖ := by
    rw [Polynomial.leadingCoeff, hdeg_eq, Polynomial.coeff_map, Int.coe_castRingHom,
      Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have hisRoot : ∀ i : Fin n, fC.IsRoot (σ (α i)) := fun i ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    have h1 := congrArg σ (hroot i)
    rw [map_zero, Polynomial.aeval_def] at h1
    simpa [Polynomial.eval₂_map, RingHom.comp_apply] using h1
  have hnorm_le_M : ∀ i : Fin n, ‖σ (α i)‖ ≤ fC.mahlerMeasure := fun i ↦ by
    have hmem : σ (α i) ∈ fC.roots := (Polynomial.mem_roots hfC_ne).mpr (hisRoot i)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
    have hs_ge : 1 ≤ (s.map fun z : ℂ ↦ max 1 ‖z‖).prod :=
      Multiset.one_le_prod fun x hx ↦ by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
        exact le_max_left 1 ‖z‖
    have hle_max : max 1 ‖σ (α i)‖ ≤ fC.mahlerMeasure := by
      rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hs, Multiset.map_cons,
        Multiset.prod_cons]
      have h1 : max 1 ‖σ (α i)‖ ≤ ‖fC.leadingCoeff‖ * max 1 ‖σ (α i)‖ :=
        le_mul_of_one_le_left (by positivity) hlc_ge
      calc max 1 ‖σ (α i)‖ ≤ ‖fC.leadingCoeff‖ * max 1 ‖σ (α i)‖ := h1
        _ ≤ ‖fC.leadingCoeff‖ * (max 1 ‖σ (α i)‖ * (s.map fun z : ℂ ↦ max 1 ‖z‖).prod) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_right (by positivity) hs_ge
    exact (le_max_right 1 _).trans hle_max
  calc ‖σ (α j) - σ (α k)‖ ≤ ‖σ (α j)‖ + ‖σ (α k)‖ := norm_sub_le _ _
    _ ≤ fC.mahlerMeasure + fC.mahlerMeasure := add_le_add (hnorm_le_M j) (hnorm_le_M k)
    _ = 2 * fC.mahlerMeasure := by ring

/-- Explicit Mahler-measure constant for the closest linear factor of a binary Thue equation
`a₀ * ∏ i, (x - α i * y) = m`. -/
@[expose] noncomputable def thueClosestFactorConst (f : ℤ[X]) (a₀Norm mAbs : ℝ) : ℝ :=
  ((2 : ℝ) * (f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
      (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1) / Real.sqrt 3) ^
    (f.natDegree - 1) * mAbs / a₀Norm

/-- Definitional unfolding lemma for `thueClosestFactorConst`. -/
theorem thueClosestFactorConst_def (f : ℤ[X]) (a₀Norm mAbs : ℝ) :
    thueClosestFactorConst f a₀Norm mAbs =
      ((2 : ℝ) * (f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1) / Real.sqrt 3) ^
        (f.natDegree - 1) * mAbs / a₀Norm := rfl

/-- Explicit Mahler-measure constant controlling the deviation `‖γ₀ - 1‖` of the Siegel ratio from
`1` in a Thue equation of degree `n ≥ 3`. -/
@[expose] noncomputable def thueSiegelRatioConst (f : ℤ[X]) (a₀Norm mAbs : ℝ) : ℝ :=
  (2 : ℝ) ^ (f.natDegree + 1) * (f.map (Int.castRingHom ℂ)).mahlerMeasure * mAbs *
    ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
      (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1) / Real.sqrt 3) ^
      (f.natDegree + 1) / a₀Norm

/-- Definitional unfolding lemma for `thueSiegelRatioConst`. -/
theorem thueSiegelRatioConst_def (f : ℤ[X]) (a₀Norm mAbs : ℝ) :
    thueSiegelRatioConst f a₀Norm mAbs =
      (2 : ℝ) ^ (f.natDegree + 1) * (f.map (Int.castRingHom ℂ)).mahlerMeasure * mAbs *
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1) / Real.sqrt 3) ^
          (f.natDegree + 1) / a₀Norm := rfl

/-- Explicit Mahler-measure threshold `Y₀(f, m)` above which the Siegel ratio error is at most
`1 / 2`. -/
@[expose] noncomputable def thueMahlerThreshold (f : ℤ[X]) (a₀Norm mAbs : ℝ) : ℝ :=
  (2 * thueSiegelRatioConst f a₀Norm mAbs) ^ (1 / (f.natDegree : ℝ))

/-- Definitional unfolding lemma for `thueMahlerThreshold`. -/
theorem thueMahlerThreshold_def (f : ℤ[X]) (a₀Norm mAbs : ℝ) :
    thueMahlerThreshold f a₀Norm mAbs =
      (2 * thueSiegelRatioConst f a₀Norm mAbs) ^ (1 / (f.natDegree : ℝ)) := rfl

/-- Evaluating `thueClosestFactorConst` at `mAbs = 0` yields `0`. -/
@[simp]
theorem thueClosestFactorConst_zero_right (f : ℤ[X]) (a₀Norm : ℝ) :
    thueClosestFactorConst f a₀Norm 0 = 0 := by
  simp [thueClosestFactorConst_def]

/-- Evaluating `thueSiegelRatioConst` at `mAbs = 0` yields `0`. -/
@[simp]
theorem thueSiegelRatioConst_zero_right (f : ℤ[X]) (a₀Norm : ℝ) :
    thueSiegelRatioConst f a₀Norm 0 = 0 := by
  simp [thueSiegelRatioConst_def]

/-- Evaluating `thueMahlerThreshold` at `mAbs = 0` yields `0` when `1 ≤ f.natDegree`. -/
@[simp]
theorem thueMahlerThreshold_zero_right {f : ℤ[X]} (hf : 1 ≤ f.natDegree) (a₀Norm : ℝ) :
    thueMahlerThreshold f a₀Norm 0 = 0 := by
  have hne : ((f.natDegree : ℝ))⁻¹ ≠ 0 := by
    have : (0 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast hf
    positivity
  simp only [thueMahlerThreshold_def, thueSiegelRatioConst_zero_right, mul_zero, one_div]
  exact Real.zero_rpow hne

/-- Nonnegativity of `thueClosestFactorConst` for nonnegative `a₀Norm` and `mAbs`. -/
theorem thueClosestFactorConst_nonneg (f : ℤ[X]) {a₀Norm mAbs : ℝ}
    (ha : 0 ≤ a₀Norm) (hm : 0 ≤ mAbs) :
    0 ≤ thueClosestFactorConst f a₀Norm mAbs := by
  rw [thueClosestFactorConst_def]
  have hM : 0 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := Polynomial.mahlerMeasure_nonneg _
  positivity

/-- Nonnegativity of `thueSiegelRatioConst` for nonnegative `a₀Norm` and `mAbs`. -/
theorem thueSiegelRatioConst_nonneg (f : ℤ[X]) {a₀Norm mAbs : ℝ}
    (ha : 0 ≤ a₀Norm) (hm : 0 ≤ mAbs) :
    0 ≤ thueSiegelRatioConst f a₀Norm mAbs := by
  rw [thueSiegelRatioConst_def]
  have hM : 0 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := Polynomial.mahlerMeasure_nonneg _
  positivity

/-- Monotonicity of `thueClosestFactorConst` in `mAbs` and `a₀Norm`. -/
@[gcongr]
theorem thueClosestFactorConst_le_thueClosestFactorConst (f : ℤ[X]) {a₀₁ a₀₂ m₁ m₂ : ℝ}
    (ha₁ : 0 < a₀₁) (ha : a₀₁ ≤ a₀₂) (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂) :
    thueClosestFactorConst f a₀₂ m₁ ≤ thueClosestFactorConst f a₀₁ m₂ := by
  rw [thueClosestFactorConst_def, thueClosestFactorConst_def]
  have hM : 0 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := Polynomial.mahlerMeasure_nonneg _
  have hm₂ : 0 ≤ m₂ := hm₁.trans hm
  gcongr

/-- Monotonicity of `thueSiegelRatioConst` in `mAbs` and `a₀Norm`. -/
@[gcongr]
theorem thueSiegelRatioConst_le_thueSiegelRatioConst (f : ℤ[X]) {a₀₁ a₀₂ m₁ m₂ : ℝ}
    (ha₁ : 0 < a₀₁) (ha : a₀₁ ≤ a₀₂) (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂) :
    thueSiegelRatioConst f a₀₂ m₁ ≤ thueSiegelRatioConst f a₀₁ m₂ := by
  rw [thueSiegelRatioConst_def, thueSiegelRatioConst_def]
  have hM : 0 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := Polynomial.mahlerMeasure_nonneg _
  have hm₂ : 0 ≤ m₂ := hm₁.trans hm
  gcongr

/-- Monotonicity of `thueMahlerThreshold` in `mAbs` and `a₀Norm`. -/
@[gcongr]
theorem thueMahlerThreshold_le_thueMahlerThreshold (f : ℤ[X]) {a₀₁ a₀₂ m₁ m₂ : ℝ}
    (ha₁ : 0 < a₀₁) (ha : a₀₁ ≤ a₀₂) (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂) :
    thueMahlerThreshold f a₀₂ m₁ ≤ thueMahlerThreshold f a₀₁ m₂ := by
  rw [thueMahlerThreshold_def, thueMahlerThreshold_def]
  have hnn : 0 ≤ 2 * thueSiegelRatioConst f a₀₂ m₁ :=
    mul_nonneg (by norm_num) (thueSiegelRatioConst_nonneg f (ha₁.le.trans ha) hm₁)
  gcongr

/-- Effective Mahler-measure upper bound on the closest linear factor `x - α i₀ * y` of a binary
Thue equation `a₀ * ∏ i, (x - α i * y) = m` for a separable integer polynomial `f` of degree
`n ≥ 2`. -/
theorem thue_closest_factor_upper_bound_of_mahler {K : Type*} [Field K] (σ : K →+* ℂ)
    (f : ℤ[X]) {n : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree = n)
    (hsep : (f.map (Int.castRingHom ℂ)).Separable)
    (α : Fin n → K) (hinj : Function.Injective α) (hroot : ∀ i, Polynomial.aeval (α i) f = 0)
    (a₀ : K) (ha₀ : a₀ ≠ 0) (m x y : ℤ) (hy : 1 ≤ |y|)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = (m : K))
    {i₀ : Fin n} (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖) :
    ‖σ ((x : K) - α i₀ * (y : K))‖ ≤
      thueClosestFactorConst f ‖σ a₀‖ |(m : ℝ)| * |(y : ℝ)| ^ (-((n : ℤ) - 1)) := by
  have hy_ne : y ≠ 0 := by rintro rfl; norm_num at hy
  have _hy_pos : (0 : ℝ) < |(y : ℝ)| := by
    have : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    linarith
  have ha₀_pos : 0 < ‖σ a₀‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha₀)
  have hsep_pos : 0 < mahlerRootSepLB f := mahlerRootSepLB_pos (hdeg ▸ hn)
  have hprod_lb : mahlerRootSepLB f ^ (n - 1) ≤
      ∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖ := by
    have hcard : (Finset.univ.erase i₀).card = n - 1 := by simp
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hsep_pos.le) fun i hi ↦
      (mahlerRootSepLB_lt_norm_sub σ (hdeg ▸ hn) hsep hdeg α hinj hroot
        (Finset.ne_of_mem_erase hi).symm).le
  have _hprod_pos : 0 < mahlerRootSepLB f ^ (n - 1) := pow_pos hsep_pos _
  have hsmall := siegel_smallest_factor_upper_bound σ α a₀ (m : K) x y hfac hmin ha₀ hinj hy_ne
  rw [map_intCast, Complex.norm_intCast] at hsmall
  have hpow_zpow : |(y : ℝ)| ^ (-((n : ℤ) - 1)) = (|(y : ℝ)| ^ (n - 1))⁻¹ := by
    rw [show -((n : ℤ) - 1) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hC_eq : thueClosestFactorConst f ‖σ a₀‖ |(m : ℝ)| =
      (2 : ℝ) ^ (n - 1) * |(m : ℝ)| / (‖σ a₀‖ * mahlerRootSepLB f ^ (n - 1)) := by
    rw [thueClosestFactorConst_def, mahlerRootSepLB, hdeg, div_pow]
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hM_pos : 0 < (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
      Polynomial.mahlerMeasure_pos_of_ne_zero
        (map_intCast_complex_ne_zero (fun h0 ↦ by simp [h0] at hdeg; omega))
    have _hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set D : ℝ := (n : ℝ) ^ (((n : ℝ) + 2) / 2) *
      (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (n - 1)
    have hD_ne : D ≠ 0 := by positivity
    rw [show 2 * (n : ℝ) ^ (((n : ℝ) + 2) / 2) *
        (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (n - 1) = 2 * D by dsimp [D]; ring,
      mul_pow, div_pow]
    field_simp [ha₀_pos.ne', hsqrt_ne, hD_ne]
  calc ‖σ ((x : K) - α i₀ * (y : K))‖
      ≤ (2 : ℝ) ^ (n - 1) * |(m : ℝ)| /
          (‖σ a₀‖ * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) *
            |(y : ℝ)| ^ (n - 1)) := hsmall
    _ ≤ (2 : ℝ) ^ (n - 1) * |(m : ℝ)| /
          (‖σ a₀‖ * mahlerRootSepLB f ^ (n - 1) * |(y : ℝ)| ^ (n - 1)) := by
        gcongr
    _ = thueClosestFactorConst f ‖σ a₀‖ |(m : ℝ)| * |(y : ℝ)| ^ (-((n : ℤ) - 1)) := by
        rw [hC_eq, hpow_zpow]
        ring

/-- Effective Mahler-measure bound on `‖γ₀ - 1‖` for the Siegel ratio `γ₀` associated to roots
`α i₀, α j, α k` (with `j ≠ i₀` and `k ≠ i₀`) of a separable integer polynomial `f` of degree
`n ≥ 3`. -/
theorem thue_siegel_ratio_sub_one_le_of_mahler {K : Type*} [Field K] (σ : K →+* ℂ)
    (f : ℤ[X]) {n : ℕ} (hn : 3 ≤ n) (hdeg : f.natDegree = n)
    (hsep : (f.map (Int.castRingHom ℂ)).Separable)
    (α : Fin n → K) (hinj : Function.Injective α) (hroot : ∀ i, Polynomial.aeval (α i) f = 0)
    (a₀ : K) (ha₀ : a₀ ≠ 0) (m x y : ℤ) (hy : 1 ≤ |y|)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = (m : K))
    {i₀ j k : Fin n}
    (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖)
    (hji : j ≠ i₀) (hki : k ≠ i₀) :
    ‖((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
        ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))) - 1‖ ≤
      thueSiegelRatioConst f ‖σ a₀‖ |(m : ℝ)| * |(y : ℝ)| ^ (-(n : ℤ)) := by
  have hy_ne : y ≠ 0 := by rintro rfl; norm_num at hy
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg; omega
  have ha₀_pos : 0 < ‖σ a₀‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha₀)
  have hsep_pos : 0 < mahlerRootSepLB f := mahlerRootSepLB_pos (by omega)
  have hji_lb : mahlerRootSepLB f ≤ ‖σ (α j) - σ (α i₀)‖ :=
    (mahlerRootSepLB_lt_norm_sub σ (by omega) hsep hdeg α hinj hroot hji).le
  have hik_lb : mahlerRootSepLB f ≤ ‖σ (α i₀) - σ (α k)‖ :=
    (mahlerRootSepLB_lt_norm_sub σ (by omega) hsep hdeg α hinj hroot hki.symm).le
  have hprod_lb : mahlerRootSepLB f ^ (n - 1) ≤
      ∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖ := by
    have hcard : (Finset.univ.erase i₀).card = n - 1 := by simp
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hsep_pos.le) fun i hi ↦
      (mahlerRootSepLB_lt_norm_sub σ (by omega) hsep hdeg α hinj hroot
        (Finset.ne_of_mem_erase hi).symm).le
  have hnum_ub : ‖σ (α j) - σ (α k)‖ ≤ 2 * (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    norm_sub_le_two_mul_mahlerMeasure_int σ hf_ne α hroot j k
  have hratio := siegel_ratio_sub_one_le σ α a₀ (m : K) x y hfac hmin hji hki ha₀ hinj hy_ne
  rw [map_intCast, Complex.norm_intCast] at hratio
  have hden_lb :
      ‖σ a₀‖ * mahlerRootSepLB f * mahlerRootSepLB f * mahlerRootSepLB f ^ (n - 1) *
          |(y : ℝ)| ^ n ≤
        ‖σ a₀‖ * ‖σ (α j) - σ (α i₀)‖ * ‖σ (α i₀) - σ (α k)‖ *
          (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ n := by
    gcongr
  have hpow_n1 : mahlerRootSepLB f * mahlerRootSepLB f * mahlerRootSepLB f ^ (n - 1) =
      mahlerRootSepLB f ^ (n + 1) := by
    rw [mul_assoc, ← pow_succ', ← pow_succ', show n - 1 + 1 + 1 = n + 1 by omega]
  have _hy_pos : (0 : ℝ) < |(y : ℝ)| := by
    have : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    linarith
  have hM_pos : 0 < (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.mahlerMeasure_pos_of_ne_zero (map_intCast_complex_ne_zero hf_ne)
  have hC_eq : thueSiegelRatioConst f ‖σ a₀‖ |(m : ℝ)| =
      (2 : ℝ) ^ n * (2 * (f.map (Int.castRingHom ℂ)).mahlerMeasure) * |(m : ℝ)| /
        (‖σ a₀‖ * mahlerRootSepLB f ^ (n + 1)) := by
    rw [thueSiegelRatioConst_def, mahlerRootSepLB, hdeg, div_pow]
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have _hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set D : ℝ := (n : ℝ) ^ (((n : ℝ) + 2) / 2) *
      (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (n - 1)
    have hD_ne : D ≠ 0 := by positivity
    rw [div_pow, show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 by rw [pow_succ]]
    field_simp [ha₀_pos.ne', hsqrt_ne, hD_ne]
  have hnum_nn : 0 ≤ (2 : ℝ) ^ n * (2 * (f.map (Int.castRingHom ℂ)).mahlerMeasure) * |(m : ℝ)| := by
    positivity
  have hden_pos : 0 < ‖σ a₀‖ * mahlerRootSepLB f * mahlerRootSepLB f *
      mahlerRootSepLB f ^ (n - 1) * |(y : ℝ)| ^ n := by
    positivity
  calc ‖((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
          ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))) - 1‖
      ≤ (2 : ℝ) ^ n * ‖σ (α j) - σ (α k)‖ * |(m : ℝ)| /
          (‖σ a₀‖ * ‖σ (α j) - σ (α i₀)‖ * ‖σ (α i₀) - σ (α k)‖ *
            (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ n) := hratio
    _ ≤ (2 : ℝ) ^ n * (2 * (f.map (Int.castRingHom ℂ)).mahlerMeasure) * |(m : ℝ)| /
          (‖σ a₀‖ * mahlerRootSepLB f * mahlerRootSepLB f * mahlerRootSepLB f ^ (n - 1) *
            |(y : ℝ)| ^ n) := by
        refine div_le_div₀ hnum_nn ?_ hden_pos hden_lb
        gcongr
    _ = thueSiegelRatioConst f ‖σ a₀‖ |(m : ℝ)| * |(y : ℝ)| ^ (-(n : ℤ)) := by
        rw [show ‖σ a₀‖ * mahlerRootSepLB f * mahlerRootSepLB f * mahlerRootSepLB f ^ (n - 1) *
            |(y : ℝ)| ^ n =
            ‖σ a₀‖ * (mahlerRootSepLB f * mahlerRootSepLB f * mahlerRootSepLB f ^ (n - 1)) *
              |(y : ℝ)| ^ n by ring,
          hpow_n1, hC_eq, zpow_neg, zpow_natCast]
        ring

/-- Effective Thue reduction to a linear form in logarithms: once `|(y : ℝ)|` exceeds the explicit
Mahler threshold `thueMahlerThreshold f ‖σ a₀‖ |(m : ℝ)|`, any multiplicative decomposition
`∏ t, γ t ^ b t` of the Siegel ratio satisfies
`‖logForm σ γ b + 2πi m₀‖ ≤ (3 / 2) * C₂ * |y| ^ (-n)` for some `m₀ : ℤ`. -/
theorem thue_siegel_logForm_upper_bound {K : Type*} [Field K] (σ : K →+* ℂ)
    (f : ℤ[X]) {n : ℕ} (hn : 3 ≤ n) (hdeg : f.natDegree = n)
    (hsep : (f.map (Int.castRingHom ℂ)).Separable)
    (α : Fin n → K) (hinj : Function.Injective α) (hroot : ∀ i, Polynomial.aeval (α i) f = 0)
    (a₀ : K) (ha₀ : a₀ ≠ 0) (m x y : ℤ) (hm : m ≠ 0) (hy : 1 ≤ |y|)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = (m : K))
    {i₀ j k : Fin n}
    (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖)
    (hji : j ≠ i₀) (hki : k ≠ i₀)
    {r : ℕ} (γ : Fin r → K) (b : Fin r → ℤ) (hγ : ∀ t, γ t ≠ 0)
    (hdecomp : ∏ t, γ t ^ b t =
      ((α k - α i₀) * ((x : K) - α j * (y : K))) /
        ((α j - α i₀) * ((x : K) - α k * (y : K))))
    (hy_large : thueMahlerThreshold f ‖σ a₀‖ |(m : ℝ)| ≤ |(y : ℝ)|) :
    ∃ m₀ : ℤ,
      ‖logForm σ γ b + (2 * Real.pi * m₀ : ℂ) * Complex.I‖ ≤
        (3 / 2 : ℝ) * thueSiegelRatioConst f ‖σ a₀‖ |(m : ℝ)| * |(y : ℝ)| ^ (-(n : ℤ)) := by
  have hsig : ∏ t, σ (γ t) ^ b t =
      ((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
        ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))) := by
    have h1 := congrArg σ hdecomp
    rw [map_prod] at h1
    have hprod : ∏ t, σ (γ t ^ b t) = ∏ t, σ (γ t) ^ b t :=
      Finset.prod_congr rfl fun t _ ↦ map_zpow₀ σ (γ t) (b t)
    rw [hprod] at h1
    simpa only [map_div₀, map_mul, map_sub] using h1
  have hsub := thue_siegel_ratio_sub_one_le_of_mahler σ f hn hdeg hsep α hinj hroot
    a₀ ha₀ m x y hy hfac hmin hji hki
  rw [← hsig] at hsub
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg; omega
  have hfC_ne : f.map (Int.castRingHom ℂ) ≠ 0 := map_intCast_complex_ne_zero hf_ne
  have hM_pos : 0 < (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.mahlerMeasure_pos_of_ne_zero hfC_ne
  have _hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have ha₀_pos : 0 < ‖σ a₀‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha₀)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC₂_pos : 0 < thueSiegelRatioConst f ‖σ a₀‖ |(m : ℝ)| := by
    rw [thueSiegelRatioConst_def, hdeg]
    positivity
  have hT_nn : 0 ≤ thueMahlerThreshold f ‖σ a₀‖ |(m : ℝ)| := by
    rw [thueMahlerThreshold_def]
    exact Real.rpow_nonneg (by linarith) _
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by
    have : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy
    linarith
  have hy_pow_ge : 2 * thueSiegelRatioConst f ‖σ a₀‖ |(m : ℝ)| ≤ |(y : ℝ)| ^ n := by
    have hpow := Real.rpow_le_rpow hT_nn hy_large hn_pos.le
    rw [thueMahlerThreshold_def, hdeg, ← Real.rpow_mul (by linarith),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  have hhalf : thueSiegelRatioConst f ‖σ a₀‖ |(m : ℝ)| * |(y : ℝ)| ^ (-(n : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hy_pos n)]
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_int_norm_logForm_add_two_pi_I_le σ γ b hγ (hsub.trans hhalf)
  refine ⟨m₀, hm₀.trans ?_⟩
  nlinarith

/-- Absolute logarithmic Weil height bound for any root `α` of a nonzero integer polynomial `f`
in terms of the minimal polynomial degree `[(ℚ(α) : ℚ)]` and `Real.log (mahlerMeasure f)`. -/
theorem absLogHeight₁_le_log_mahlerMeasure_div_natDegree_minpoly {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : IsAlgebraic ℚ α) {f : ℤ[X]} (hf : f ≠ 0)
    (hroot : Polynomial.aeval α f = 0) :
    NumberField.absLogHeight₁ α ≤
      Real.log ((f.map (Int.castRingHom ℂ)).mahlerMeasure) / ((minpoly ℚ α).natDegree : ℝ) := by
  have hdvd : TauCeti.primitiveMinpoly α ∣ f :=
    (TauCeti.primitiveMinpoly_dvd_iff hα).mpr hroot
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq_ne : q ≠ 0 := fun h0 ↦ hf (by rw [hq_eq, h0, mul_zero])
  have hmap : f.map (Int.castRingHom ℂ) =
      (TauCeti.primitiveMinpoly α).map (Int.castRingHom ℂ) * q.map (Int.castRingHom ℂ) := by
    rw [hq_eq, Polynomial.map_mul]
  have hM_mul : (f.map (Int.castRingHom ℂ)).mahlerMeasure =
      TauCeti.mahlerMeasure α * (q.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [hmap, Polynomial.mahlerMeasure_mul, TauCeti.mahlerMeasure_def α]
  have hM_ge : TauCeti.mahlerMeasure α ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [hM_mul]
    exact le_mul_of_one_le_right (zero_le_one.trans (TauCeti.one_le_mahlerMeasure α))
      (Polynomial.one_le_mahlerMeasure_of_ne_zero hq_ne)
  have hlog : Real.log (TauCeti.mahlerMeasure α) ≤
      Real.log ((f.map (Int.castRingHom ℂ)).mahlerMeasure) :=
    Real.log_le_log (zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure α)) hM_ge
  rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α] at hlog
  have hdeg_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos hα.isIntegral
  exact (le_div_iff₀' hdeg_pos).mpr hlog

/-- Absolute logarithmic Weil height bound for any root `α` of a nonzero integer polynomial `f` in
a number field `K`. -/
theorem absLogHeight₁_le_log_mahlerMeasure_of_aeval_eq_zero {K : Type*} [Field K] [NumberField K]
    {α : K} {f : ℤ[X]} (hf : f ≠ 0) (hroot : Polynomial.aeval α f = 0) :
    NumberField.absLogHeight₁ α ≤ Real.log ((f.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  have hα : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  have hle := absLogHeight₁_le_log_mahlerMeasure_div_natDegree_minpoly hα hf hroot
  have hdeg_ge : (1 : ℝ) ≤ ((minpoly ℚ α).natDegree : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos hα.isIntegral
  have hM_ge1 : (1 : ℝ) ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hf
  exact hle.trans (div_le_self (Real.log_nonneg hM_ge1) hdeg_ge)

/-- Mahler-measure height bound for roots `α : Fin n → K` of an irreducible integer polynomial `f`
of degree `n ≥ 1`. -/
theorem thue_root_height_bound {K : Type*} [Field K] [NumberField K]
    (f : ℤ[X]) (hf_irr : Irreducible f) {n : ℕ} (_hn : 1 ≤ n) (hdeg : f.natDegree = n)
    (α : Fin n → K) (hroot : ∀ i, Polynomial.aeval (α i) f = 0) (i : Fin n) :
    NumberField.absLogHeight₁ (α i) ≤
      Real.log ((f.map (Int.castRingHom ℂ)).mahlerMeasure) / (n : ℝ) := by
  have hα : IsAlgebraic ℚ (α i) := Algebra.IsAlgebraic.isAlgebraic (α i)
  have hdvd : TauCeti.primitiveMinpoly (α i) ∣ f :=
    (TauCeti.primitiveMinpoly_dvd_iff hα).mpr (hroot i)
  have hprim_deg : 1 ≤ (TauCeti.primitiveMinpoly (α i)).natDegree := by
    rw [TauCeti.natDegree_primitiveMinpoly]
    exact minpoly.natDegree_pos hα.isIntegral
  have hprim_not_unit : ¬ IsUnit (TauCeti.primitiveMinpoly (α i)) := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hassoc : Associated (TauCeti.primitiveMinpoly (α i)) f :=
    ((hf_irr.dvd_iff.mp hdvd).resolve_left hprim_not_unit).symm
  have hdeg_eq : (minpoly ℚ (α i)).natDegree = n := by
    rw [← TauCeti.natDegree_primitiveMinpoly (α i), ← hdeg]
    rcases hassoc with ⟨u, hu⟩
    have hu_deg : (u : ℤ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hu_eq : (u : ℤ[X]) = Polynomial.C ((u : ℤ[X]).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hu_deg
    have hu_ne0 : (u : ℤ[X]).coeff 0 ≠ 0 := by
      intro h0
      have : (u : ℤ[X]) = 0 := by rw [hu_eq, h0, Polynomial.C_0]
      exact u.ne_zero this
    rw [← hu, hu_eq, Polynomial.natDegree_mul_C hu_ne0]
  simpa [hdeg_eq] using
    absLogHeight₁_le_log_mahlerMeasure_div_natDegree_minpoly hα hf_irr.ne_zero (hroot i)

end EffectiveThueReduction

section LehmerAndLucasPrimitiveDivisorReduction

private lemma lehmerSeqInt_not_dvd_of_lt_lehmerRank {c₁ c₂ : ℤ} {p i : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime p c₂.natAbs) (hi : 1 ≤ i)
    (hilt : i < lehmerRank c₁ c₂ p) :
    ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i := fun hdvd ↦ by
  have hle := lehmerRank_le_of_dvd hp.one_lt.le hcop hi hdvd
  omega

/-- If `lehmerSeqInt c₁ c₂ k` has no prime primitive divisor (`p ∣ u_k` and `p ∤ u_i` for
`1 ≤ i < k`), then the intrinsic primitive part `lehmerIntrinsicPart c₁ c₂ k` equals `1`. -/
theorem lehmerIntrinsicPart_eq_one_of_not_exists_primitive_divisor
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 1 ≤ k)
    (hnoprim : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i) :
    lehmerIntrinsicPart c₁ c₂ k = 1 := by
  by_contra hne1
  have hpos := lehmerIntrinsicPart_pos c₁ c₂ k
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hfac_pos : 0 < (lehmerIntrinsicPart c₁ c₂ k).factorization p :=
    hp.factorization_pos_of_dvd (by omega) hpdvd
  rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η hk hp] at hfac_pos
  have hrk : lehmerRank c₁ c₂ p = k := by
    by_contra hne
    simp [hne] at hfac_pos
  have hcop : Nat.Coprime p c₂.natAbs :=
    (pos_and_coprime_of_lehmerRank_pos (hrk ▸ hk)).2
  have hdvd_k : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k :=
    hrk ▸ dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop
  exact hnoprim ⟨p, hp, hdvd_k, fun i hi hik ↦
    lehmerSeqInt_not_dvd_of_lt_lehmerRank hp hcop hi (hrk ▸ hik)⟩

/-- Sharp Stewart upper bound `(lehmerCyclotomicInt c₁ c₂ k).natAbs ≤ (k / Nat.gcd k 3).maxPrimeFac`
for `k ≥ 13` when `lehmerIntrinsicPart c₁ c₂ k = 1`. -/
theorem natAbs_lehmerCyclotomicInt_le_maxPrimeFac_of_lehmerIntrinsicPart_eq_one
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 13 ≤ k)
    (hpi : lehmerIntrinsicPart c₁ c₂ k = 1) :
    (lehmerCyclotomicInt c₁ c₂ k).natAbs ≤ (k / Nat.gcd k 3).maxPrimeFac := by
  have hmul := IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
    ζ η (c₁ := c₁) (c₂ := c₂) k
  rw [hpi, mul_one] at hmul
  rw [hmul]
  exact IsLehmerPair.lehmerExtrinsicFactor_le_maxPrimeFac ζ η hk

/-- Upper bound `(lehmerCyclotomicInt c₁ c₂ k).natAbs ≤ k / Nat.gcd k 3` for `k ≥ 13` when
`lehmerIntrinsicPart c₁ c₂ k = 1`. -/
theorem natAbs_lehmerCyclotomicInt_le_of_lehmerIntrinsicPart_eq_one
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 13 ≤ k)
    (hpi : lehmerIntrinsicPart c₁ c₂ k = 1) :
    (lehmerCyclotomicInt c₁ c₂ k).natAbs ≤ k / Nat.gcd k 3 :=
  (natAbs_lehmerCyclotomicInt_le_maxPrimeFac_of_lehmerIntrinsicPart_eq_one (ζ := ζ) (η := η)
    hk hpi).trans Nat.maxPrimeFac_le

/-- Effective Stewart upper bound `(lehmerCyclotomicInt c₁ c₂ k).natAbs ≤ k / Nat.gcd k 3` for
`k ≥ 13` whenever `lehmerSeqInt c₁ c₂ k` admits no prime primitive divisor. -/
theorem natAbs_lehmerCyclotomicInt_le_of_no_primitive_divisor
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 13 ≤ k)
    (hnoprim : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i) :
    (lehmerCyclotomicInt c₁ c₂ k).natAbs ≤ k / Nat.gcd k 3 :=
  natAbs_lehmerCyclotomicInt_le_of_lehmerIntrinsicPart_eq_one (ζ := ζ) (η := η) hk
    (lehmerIntrinsicPart_eq_one_of_not_exists_primitive_divisor (ζ := ζ) (η := η) (by omega)
      hnoprim)

/-- Complex cyclotomic norm upper bound `‖lehmerCyclotomicComplex ζ η k‖ ≤ k` for `k ≥ 13` when
`lehmerIntrinsicPart c₁ c₂ k = 1`. -/
theorem lehmerCyclotomicComplex_norm_le_of_lehmerIntrinsicPart_eq_one
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 13 ≤ k)
    (hpi : lehmerIntrinsicPart c₁ c₂ k = 1) :
    ‖lehmerCyclotomicComplex ζ η k‖ ≤ (k : ℝ) := by
  rw [← IsLehmerPair.cast_lehmerCyclotomicInt ζ η c₁ c₂ (by omega), Complex.norm_intCast,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast (natAbs_lehmerCyclotomicInt_le_of_lehmerIntrinsicPart_eq_one
    (ζ := ζ) (η := η) hk hpi).trans (Nat.div_le_self k _)

/-- Complex cyclotomic norm upper bound `‖lehmerCyclotomicComplex ζ η k‖ ≤ k` for `k ≥ 13` when
`lehmerSeqInt c₁ c₂ k` admits no prime primitive divisor. -/
theorem lehmerCyclotomicComplex_norm_le_of_no_primitive_divisor
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : 13 ≤ k)
    (hnoprim : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i) :
    ‖lehmerCyclotomicComplex ζ η k‖ ≤ (k : ℝ) :=
  lehmerCyclotomicComplex_norm_le_of_lehmerIntrinsicPart_eq_one (ζ := ζ) (η := η) hk
    (lehmerIntrinsicPart_eq_one_of_not_exists_primitive_divisor (ζ := ζ) (η := η) (by omega)
      hnoprim)

/-- Unit-circle / conjugate-root characterization for negative-discriminant Lehmer pairs
(`0 < c₁` and `c₁ - 4 * c₂ < 0`): `η` is the complex conjugate of `ζ`, `‖ζ‖ = ‖η‖ = √c₂`,
`‖η / ζ‖ = 1`, and `2 ≤ c₂`. -/
theorem norm_lehmerPair_eq_of_neg_disc {ζ η : ℂ} {c₁ c₂ : ℤ} [hP : IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : c₁ - 4 * c₂ < 0) :
    ‖ζ‖ = ‖η‖ ∧ ‖ζ‖ = Real.sqrt (c₂ : ℝ) ∧ ‖η / ζ‖ = 1 ∧ 2 ≤ c₂ ∧
      η = starRingEnd ℂ ζ := by
  have hc₂_pos : 0 < c₂ := by omega
  set r₁ : ℝ := Real.sqrt (c₁ : ℝ)
  set r₂ : ℝ := Real.sqrt ((4 * c₂ - c₁ : ℤ) : ℝ)
  have hr₁_sq : r₁ ^ 2 = (c₁ : ℝ) := Real.sq_sqrt (by exact_mod_cast hc₁.le)
  have hr₂_sq : r₂ ^ 2 = ((4 * c₂ - c₁ : ℤ) : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ 4 * c₂ - c₁))
  have hadd_sq : (ζ + η) ^ 2 = (r₁ : ℂ) ^ 2 := by
    rw [hP.add_sq_eq, ← Complex.ofReal_pow, hr₁_sq]
    norm_cast
  have hsub_sq : (ζ - η) ^ 2 = ((r₂ : ℂ) * Complex.I) ^ 2 := by
    have h1 : (ζ - η) ^ 2 = (ζ + η) ^ 2 - 4 * (ζ * η) := by ring
    rw [h1, hP.add_sq_eq, hP.mul_eq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr₂_sq]
    push_cast
    ring
  have hconj : starRingEnd ℂ ζ = η := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hadd_sq with hadd | hadd <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsub_sq with hsub | hsub
    · have hζ : ζ = ((r₁ : ℂ) + (r₂ : ℂ) * Complex.I) / 2 := by linear_combination (hadd + hsub) / 2
      have hη : η = ((r₁ : ℂ) - (r₂ : ℂ) * Complex.I) / 2 := by linear_combination (hadd - hsub) / 2
      rw [hζ, hη]
      simp [map_div₀, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg,
        mul_neg]
    · have hζ : ζ = ((r₁ : ℂ) - (r₂ : ℂ) * Complex.I) / 2 := by linear_combination (hadd + hsub) / 2
      have hη : η = ((r₁ : ℂ) + (r₂ : ℂ) * Complex.I) / 2 := by linear_combination (hadd - hsub) / 2
      rw [hζ, hη]
      simp [map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg, mul_neg]
    · have hζ : ζ = (-(r₁ : ℂ) + (r₂ : ℂ) * Complex.I) / 2 := by
        linear_combination (hadd + hsub) / 2
      have hη : η = (-(r₁ : ℂ) - (r₂ : ℂ) * Complex.I) / 2 := by
        linear_combination (hadd - hsub) / 2
      rw [hζ, hη]
      simp [map_div₀, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        sub_eq_add_neg, mul_neg]
    · have hζ : ζ = (-(r₁ : ℂ) - (r₂ : ℂ) * Complex.I) / 2 := by
        linear_combination (hadd + hsub) / 2
      have hη : η = (-(r₁ : ℂ) + (r₂ : ℂ) * Complex.I) / 2 := by
        linear_combination (hadd - hsub) / 2
      rw [hζ, hη]
      simp [map_div₀, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg,
        mul_neg]
  have hnorm_eq : ‖ζ‖ = ‖η‖ := by rw [← hconj, Complex.norm_conj]
  have hmul_norm : ‖ζ‖ * ‖η‖ = (c₂ : ℝ) := by
    have h1 := congrArg norm hP.mul_eq
    rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, abs_of_pos hc₂_pos] at h1
    exact h1
  have hnorm_sqrt : ‖ζ‖ = Real.sqrt (c₂ : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg ζ), sq, ← hmul_norm, hnorm_eq]
  have hζ_ne : ζ ≠ 0 := IsLehmerPair.zeta_ne_zero ζ η c₁ c₂
  have hdiv_norm : ‖η / ζ‖ = 1 := by
    rw [norm_div, ← hnorm_eq, div_self (norm_ne_zero_iff.mpr hζ_ne)]
  have hc₂_ge2 : 2 ≤ c₂ := by
    have h1lt : 1 < ‖ζ‖ := IsLehmerPair.one_lt_norm_zeta η c₁ c₂
    have hc₂_gt1 : (1 : ℝ) < (c₂ : ℝ) := by
      rw [← hmul_norm, ← hnorm_eq]
      nlinarith
    have hc₂_int : (1 : ℤ) < c₂ := by exact_mod_cast hc₂_gt1
    omega
  exact ⟨hnorm_eq, hnorm_sqrt, hdiv_norm, hc₂_ge2, hconj.symm⟩

/-- Archimedean Möbius sum-deviation and positive-Möbius-term lower bound for `k ≥ 1`:
`Real.log ‖φ_k(ζ, η)‖ = φ(k) log ‖ζ‖ + ∑ d ∣ k, μ(k / d) log ‖1 - (η / ζ)^d‖` and for unit-circle
ratios (`‖η / ζ‖ = 1`),
`φ(k) log ‖ζ‖ - log ‖φ_k(ζ, η)‖ ≤ τ(k) log 2 + ∑ d ∣ k, μ(k / d) = 1, (-log ‖1 - (η / ζ)^d‖)`. -/
theorem abs_log_norm_one_sub_div_pow_sum_le {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂]
    (hc₁ : 0 < c₁) (hdisc : c₁ - 4 * c₂ < 0) {k : ℕ} (hk : 1 ≤ k) :
    Real.log ‖lehmerCyclotomicComplex ζ η k‖ =
        (k.totient : ℝ) * Real.log ‖ζ‖ +
          ∑ d ∈ k.divisors, (μ (k / d) : ℝ) * Real.log ‖1 - (η / ζ) ^ d‖ ∧
      (k.totient : ℝ) * Real.log ‖ζ‖ - Real.log ‖lehmerCyclotomicComplex ζ η k‖ ≤
        (k.divisors.card : ℝ) * Real.log 2 +
          ∑ d ∈ k.divisors.filter (fun d ↦ μ (k / d) = 1), (-Real.log ‖1 - (η / ζ) ^ d‖) := by
  have hdecomp := IsLehmerPair.log_norm_lehmerCyclotomicComplex_eq (ζ := ζ) (η := η) c₁ c₂ hk
  refine ⟨hdecomp, ?_⟩
  obtain ⟨_, _, hdiv_norm, _⟩ := norm_lehmerPair_eq_of_neg_disc (ζ := ζ) (η := η) hc₁ hdisc
  set u : ℂ := η / ζ
  set P : Finset ℕ := k.divisors.filter (fun d ↦ μ (k / d) = 1)
  set N : Finset ℕ := k.divisors.filter (fun d ↦ μ (k / d) ≠ 1)
  have hsplit : ∑ d ∈ k.divisors, (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖ =
      (∑ d ∈ P, (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖) +
        ∑ d ∈ N, (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖ :=
    (Finset.sum_filter_add_sum_filter_not k.divisors (fun d ↦ μ (k / d) = 1)
      (fun d ↦ (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖)).symm
  have hP_eq : ∑ d ∈ P, (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖ =
      ∑ d ∈ P, Real.log ‖1 - u ^ d‖ := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [(Finset.mem_filter.mp hd).2]
    simp
  have hN_lb : -((N.card : ℝ) * Real.log 2) ≤
      ∑ d ∈ N, (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖ := by
    have hterm : ∀ d ∈ N, -Real.log 2 ≤ (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖ := by
      intro d hd
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hne1 : u ^ d ≠ 1 := by
        intro h1
        have hinv : (ζ / η) ^ d = 1 := by
          have : ζ / η = u⁻¹ := by simp [u]
          rw [this, inv_pow, h1, inv_one]
        exact IsLehmerPair.div_pow_ne_one (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) hd_pos hinv
      have hpos_norm : 0 < ‖1 - u ^ d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)
      have hle2 : ‖1 - u ^ d‖ ≤ 2 := by
        calc ‖1 - u ^ d‖ ≤ ‖(1 : ℂ)‖ + ‖u ^ d‖ := norm_sub_le _ _
          _ = 1 + ‖u‖ ^ d := by rw [norm_one, norm_pow]
          _ = 2 := by rw [hdiv_norm, one_pow]; norm_num
      have hlog_le2 : Real.log ‖1 - u ^ d‖ ≤ Real.log 2 := Real.log_le_log hpos_norm hle2
      have hmu_ne : μ (k / d) ≠ 1 := (Finset.mem_filter.mp hd).2
      have hmu_le : |μ (k / d)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      have hmu_cases : μ (k / d) = -1 ∨ μ (k / d) = 0 := by
        have h1 := abs_le.mp hmu_le
        omega
      rcases hmu_cases with hm1 | h0
      · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]; linarith
      · rw [h0, Int.cast_zero, zero_mul, neg_nonpos]; exact Real.log_nonneg (by norm_num)
    calc -((N.card : ℝ) * Real.log 2) = ∑ _d ∈ N, (-Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ N, (μ (k / d) : ℝ) * Real.log ‖1 - u ^ d‖ := Finset.sum_le_sum hterm
  have hN_card : (N.card : ℝ) ≤ (k.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hN_log_le : (N.card : ℝ) * Real.log 2 ≤ (k.divisors.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hN_card (Real.log_nonneg (by norm_num))
  rw [hdecomp, hsplit, hP_eq]
  have hsum_neg : -(∑ d ∈ P, Real.log ‖1 - u ^ d‖) = ∑ d ∈ P, (-Real.log ‖1 - u ^ d‖) := by
    rw [Finset.sum_neg_distrib]
  linarith

/-- If a negative-discriminant Lehmer pair satisfies `‖φ_k(ζ, η)‖ ≤ k` and `k` exceeds the
divisor-log threshold, then some divisor `d ∣ k` with `μ (k / d) = 1` makes `‖1 - (η / ζ)^d‖`
exponentially small in `√(k / 2) log ‖ζ‖ / τ(k)`. -/
theorem exists_divisor_norm_one_sub_pow_le_of_neg_disc {ζ η : ℂ} {c₁ c₂ : ℤ}
    [IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) (hdisc : c₁ - 4 * c₂ < 0)
    {k : ℕ} (hk : 1 ≤ k) (hnorm : ‖lehmerCyclotomicComplex ζ η k‖ ≤ (k : ℝ))
    (hthresh : (k.divisors.card : ℝ) * Real.log 2 ≤
      Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ - Real.log (k : ℝ)) :
    ∃ d ∈ k.divisors, μ (k / d) = 1 ∧
      ‖1 - (η / ζ) ^ d‖ ≤
        2 * Real.exp (-(Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ - Real.log (k : ℝ)) /
          (k.divisors.card : ℝ)) := by
  have hsum := (abs_log_norm_one_sub_div_pow_sum_le (ζ := ζ) (η := η) hc₁ hdisc hk).2
  have hφ_pos : 0 < ‖lehmerCyclotomicComplex ζ η k‖ :=
    norm_pos_iff.mpr (IsLehmerPair.lehmerCyclotomicComplex_ne_zero (ζ := ζ) (η := η) c₁ c₂ hk)
  have hlog_φ_le : Real.log ‖lehmerCyclotomicComplex ζ η k‖ ≤ Real.log (k : ℝ) :=
    Real.log_le_log hφ_pos hnorm
  have htot_lb : Real.sqrt ((k : ℝ) / 2) ≤ (k.totient : ℝ) := Real.sqrt_div_two_le_totient hk
  have hζ_gt1 : 1 < ‖ζ‖ := IsLehmerPair.one_lt_norm_zeta η c₁ c₂
  have hlog_ζ_pos : 0 < Real.log ‖ζ‖ := Real.log_pos hζ_gt1
  set S₀ : ℝ := Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ - Real.log (k : ℝ)
  set P : Finset ℕ := k.divisors.filter (fun d ↦ μ (k / d) = 1)
  have hS₀_le : S₀ - (k.divisors.card : ℝ) * Real.log 2 ≤
      ∑ d ∈ P, (-Real.log ‖1 - (η / ζ) ^ d‖) := by
    have h1 : Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ ≤ (k.totient : ℝ) * Real.log ‖ζ‖ :=
      mul_le_mul_of_nonneg_right htot_lb hlog_ζ_pos.le
    linarith
  have hk_mem_P : k ∈ P := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, by omega⟩, ?_⟩
    rw [Nat.div_self hk]
    simp
  have hP_nonempty : P.Nonempty := ⟨k, hk_mem_P⟩
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hP_nonempty)
  have hD_pos : (0 : ℝ) < (k.divisors.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨k, Nat.mem_divisors_self k (by omega)⟩
  obtain ⟨d, hdP, hd_ge⟩ : ∃ d ∈ P,
      (S₀ - (k.divisors.card : ℝ) * Real.log 2) / (P.card : ℝ) ≤
        -Real.log ‖1 - (η / ζ) ^ d‖ := by
    by_contra! hlt
    have hsum_lt : ∑ d ∈ P, (-Real.log ‖1 - (η / ζ) ^ d‖) <
        ∑ _d ∈ P, (S₀ - (k.divisors.card : ℝ) * Real.log 2) / (P.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hP_nonempty hlt
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hP_pos.ne'] at hsum_lt
    linarith
  have hP_le_D : (P.card : ℝ) ≤ (k.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hdiv_le : (S₀ - (k.divisors.card : ℝ) * Real.log 2) / (k.divisors.card : ℝ) ≤
      (S₀ - (k.divisors.card : ℝ) * Real.log 2) / (P.card : ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hthresh) hP_pos hP_le_D
  have hlog_ub : Real.log ‖1 - (η / ζ) ^ d‖ ≤
      -(S₀ - (k.divisors.card : ℝ) * Real.log 2) / (k.divisors.card : ℝ) := by
    rw [neg_div]
    linarith
  have hd_div : d ∈ k.divisors := (Finset.mem_filter.mp hdP).1
  have hd_mu : μ (k / d) = 1 := (Finset.mem_filter.mp hdP).2
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
  have hne1 : (η / ζ) ^ d ≠ 1 := by
    intro h1
    have hinv : (ζ / η) ^ d = 1 := by
      have : ζ / η = (η / ζ)⁻¹ := by simp
      rw [this, inv_pow, h1, inv_one]
    exact IsLehmerPair.div_pow_ne_one (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) hd_pos hinv
  have hnorm_pos : 0 < ‖1 - (η / ζ) ^ d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)
  have hexp_le := Real.exp_le_exp.mpr hlog_ub
  rw [Real.exp_log hnorm_pos] at hexp_le
  have hexp_eq : Real.exp (-(S₀ - (k.divisors.card : ℝ) * Real.log 2) / (k.divisors.card : ℝ)) =
      2 * Real.exp (-S₀ / (k.divisors.card : ℝ)) := by
    rw [show -(S₀ - (k.divisors.card : ℝ) * Real.log 2) / (k.divisors.card : ℝ) =
        Real.log 2 + (-S₀ / (k.divisors.card : ℝ)) by field_simp [hD_pos.ne']; ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  rw [hexp_eq] at hexp_le
  exact ⟨d, hd_div, hd_mu, hexp_le⟩

/-- Reduction of the complex (negative-discriminant) Lehmer primitive-divisor problem to a linear
form in two logarithms `|d * θ - 2 * m * π| ≤ 3 * exp(...)`, where `θ = (η / ζ).arg`. -/
theorem exists_divisor_linearForm_bound_of_neg_disc {ζ η : ℂ} {c₁ c₂ : ℤ}
    [IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) (hdisc : c₁ - 4 * c₂ < 0)
    {k : ℕ} (hk : 13 ≤ k)
    (hnoprim : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i)
    (hthresh : (k.divisors.card : ℝ) * (2 * Real.log 2) ≤
      Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ - Real.log (k : ℝ)) :
    ∃ d ∈ k.divisors, μ (k / d) = 1 ∧ ∃ m : ℤ,
      |(d : ℝ) * (η / ζ).arg - 2 * (m : ℝ) * Real.pi| ≤
        3 * Real.exp (-(Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ - Real.log (k : ℝ)) /
          (k.divisors.card : ℝ)) := by
  have hnorm : ‖lehmerCyclotomicComplex ζ η k‖ ≤ (k : ℝ) :=
    lehmerCyclotomicComplex_norm_le_of_no_primitive_divisor hk hnoprim
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hthresh1 : (k.divisors.card : ℝ) * Real.log 2 ≤
      Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ - Real.log (k : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k.divisors.card]
  obtain ⟨d, hd_div, hd_mu, hd_norm⟩ :=
    exists_divisor_norm_one_sub_pow_le_of_neg_disc hc₁ hdisc (by omega) hnorm hthresh1
  obtain ⟨_, _, hdiv_norm, _⟩ := norm_lehmerPair_eq_of_neg_disc (ζ := ζ) (η := η) hc₁ hdisc
  have hD_pos : (0 : ℝ) < (k.divisors.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨k, Nat.mem_divisors_self k (by omega)⟩
  set S₀ : ℝ := Real.sqrt ((k : ℝ) / 2) * Real.log ‖ζ‖ - Real.log (k : ℝ)
  have hexp_le_quarter : Real.exp (-S₀ / (k.divisors.card : ℝ)) ≤ 1 / 4 := by
    have hdiv : 2 * Real.log 2 ≤ S₀ / (k.divisors.card : ℝ) :=
      (le_div_iff₀ hD_pos).mpr (by rw [mul_comm]; exact hthresh)
    have hneg : -S₀ / (k.divisors.card : ℝ) ≤ -(Real.log 4) := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [neg_div]
      linarith
    calc Real.exp (-S₀ / (k.divisors.card : ℝ)) ≤ Real.exp (-(Real.log 4)) :=
          Real.exp_le_exp.mpr hneg
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hhalf : ‖(η / ζ) ^ d - 1‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    exact hd_norm.trans (by linarith)
  set z : ℂ := ((d : ℝ) * (η / ζ).arg : ℝ) * Complex.I
  have hexp_z : Complex.exp z = (η / ζ) ^ d := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I (η / ζ)
    rw [hdiv_norm, Complex.ofReal_one, one_mul] at hpolar
    calc Complex.exp z = Complex.exp ((d : ℂ) * ((η / ζ).arg * Complex.I)) := by
          simp only [z]; push_cast; ring_nf
      _ = Complex.exp ((η / ζ).arg * Complex.I) ^ d := Complex.exp_nat_mul _ d
      _ = (η / ζ) ^ d := by rw [hpolar]
  obtain ⟨m₀, hm₀⟩ := exists_int_norm_add_two_pi_I_le_of_norm_cexp_sub_one_le
    (show ‖Complex.exp z - 1‖ ≤ 1 / 2 by rwa [hexp_z])
  rw [hexp_z, norm_sub_rev] at hm₀
  refine ⟨d, hd_div, hd_mu, -m₀, ?_⟩
  have hnorm_lin : ‖z + (2 * Real.pi * (m₀ : ℂ)) * Complex.I‖ =
      |(d : ℝ) * (η / ζ).arg - 2 * ((-m₀ : ℤ) : ℝ) * Real.pi| := by
    have hfac : z + (2 * Real.pi * (m₀ : ℂ)) * Complex.I =
        (((d : ℝ) * (η / ζ).arg - 2 * ((-m₀ : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_lin]
  exact hm₀.trans (by linarith)

end LehmerAndLucasPrimitiveDivisorReduction

section RealEffectiveIndexReduction

private lemma sum_Ico_pow_mul_one_sub' (r : ℝ) (k : ℕ) :
    (1 - r) * ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d = r - r ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    ring

private lemma sum_divisors_abs_log_one_sub_lt_one_of_norm_eq {z : ℂ}
    (hz : ‖z‖ = (3 - Real.sqrt 5) / 2) {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, |Real.log ‖1 - z ^ d‖| < 1 := by
  set r : ℝ := ‖z‖
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_pos : 0 < r := by rw [hz]; linarith
  have hr_lt1 : r < 1 := by rw [hz]; linarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have h1mr_sq : (1 - r) ^ 2 = r := by
    rw [hz]
    nlinarith [hs5_sq]
  have hterm_le : ∀ d : ℕ, 1 ≤ d → |Real.log ‖1 - z ^ d‖| ≤ r ^ d / (1 - r) := by
    intro d hd
    have hrd_pos : 0 < r ^ d := pow_pos hr_pos d
    have hrd_le_r : r ^ d ≤ r := pow_le_of_le_one hr_pos.le hr_lt1.le (by omega)
    have hrd_lt1 : r ^ d < 1 := hrd_le_r.trans_lt hr_lt1
    have h1mrd_pos : 0 < 1 - r ^ d := sub_pos.mpr hrd_lt1
    have hlb : 1 - r ^ d ≤ ‖1 - z ^ d‖ := by
      have htri : (1 : ℝ) - ‖z ^ d‖ ≤ ‖(1 : ℂ) - z ^ d‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (z ^ d)
      simpa [norm_pow] using htri
    have hub : ‖1 - z ^ d‖ ≤ 1 + r ^ d := by
      have htri : ‖(1 : ℂ) - z ^ d‖ ≤ 1 + ‖z ^ d‖ := by
        simpa using norm_sub_le (1 : ℂ) (z ^ d)
      simpa [norm_pow] using htri
    have hnorm_pos : 0 < ‖1 - z ^ d‖ := h1mrd_pos.trans_le hlb
    have hlog_ub : Real.log ‖1 - z ^ d‖ ≤ r ^ d / (1 - r) := by
      have h1 : Real.log ‖1 - z ^ d‖ ≤ Real.log (1 + r ^ d) := Real.log_le_log hnorm_pos hub
      have h2 : Real.log (1 + r ^ d) ≤ r ^ d := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + r ^ d)]
      have h3 : r ^ d ≤ r ^ d / (1 - r) := le_div_self hrd_pos.le h1mr_pos (by linarith)
      exact (h1.trans h2).trans h3
    have hlog_lb : -(r ^ d / (1 - r)) ≤ Real.log ‖1 - z ^ d‖ := by
      have h1 : Real.log (1 - r ^ d) ≤ Real.log ‖1 - z ^ d‖ := Real.log_le_log h1mrd_pos hlb
      have hinv : -Real.log (1 - r ^ d) = Real.log ((1 - r ^ d)⁻¹) := (Real.log_inv _).symm
      have h2 : Real.log ((1 - r ^ d)⁻¹) ≤ (1 - r ^ d)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mrd_pos)
      have h3 : (1 - r ^ d)⁻¹ - 1 = r ^ d / (1 - r ^ d) := by
        field_simp [h1mrd_pos.ne']; ring
      have h4 : r ^ d / (1 - r ^ d) ≤ r ^ d / (1 - r) :=
        div_le_div_of_nonneg_left hrd_pos.le h1mr_pos (by linarith)
      linarith
    exact abs_le.mpr ⟨hlog_lb, hlog_ub⟩
  have hsub_ico : k.divisors ⊆ Finset.Ico 1 (k + 1) := fun d hd ↦
    Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.lt_succ_of_le (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd))⟩
  have hsum_div_le : ∑ d ∈ k.divisors, |Real.log ‖1 - z ^ d‖| ≤
      ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d / (1 - r) :=
    (Finset.sum_le_sum fun d hd ↦ hterm_le d (Nat.pos_of_mem_divisors hd)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun d _ _ ↦
        div_nonneg (pow_nonneg hr_pos.le d) h1mr_pos.le)
  have hsum_ico : ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d / (1 - r) = 1 - r ^ k := by
    have hdiv_sum : ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d / (1 - r) =
        (∑ d ∈ Finset.Ico 1 (k + 1), r ^ d) / (1 - r) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv_sum, div_eq_iff h1mr_pos.ne']
    calc ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d
        = ((1 - r) * ∑ d ∈ Finset.Ico 1 (k + 1), r ^ d) / (1 - r) :=
          (mul_div_cancel_left₀ _ h1mr_pos.ne').symm
      _ = (r - r ^ (k + 1)) / (1 - r) := by rw [sum_Ico_pow_mul_one_sub' r k]
      _ = (1 - r ^ k) * (1 - r) := by
          rw [div_eq_iff h1mr_pos.ne', mul_assoc, ← sq, h1mr_sq, pow_succ]
          ring
  have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
  linarith

private lemma norm_dualFibEta_div_fibZeta_eq :
    ‖dualFibLehmerEta / fibLehmerZeta‖ = (3 - Real.sqrt 5) / 2 := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [norm_div, dualFibLehmerEta_def, norm_neg, fibLehmerEta_def, fibLehmerZeta_def,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (by linarith), abs_of_pos (by linarith)]
  field_simp [show (1 + Real.sqrt 5) ≠ 0 by linarith]
  nlinarith [hs5_sq]

/-- Effective archimedean totient-logarithm reduction for real Lehmer pairs (`0 < c₁`,
`0 < c₁ - 4 * c₂`): if `k ≥ 13` and `lehmerSeqInt c₁ c₂ k` has no prime primitive divisor, then
`√(k / 2) * log ((1 + √5) / 2) - 1 < log k`. -/
theorem real_lehmer_sqrt_totient_log_bound_of_no_primitive_divisor
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂)
    {k : ℕ} (hk : 13 ≤ k)
    (hnoprim : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i) :
    Real.sqrt ((k : ℝ) / 2) * Real.log ((1 + Real.sqrt 5) / 2) - 1 < Real.log (k : ℝ) := by
  have hnorm_ub : ‖lehmerCyclotomicComplex ζ η k‖ ≤ (k : ℝ) :=
    lehmerCyclotomicComplex_norm_le_of_no_primitive_divisor hk hnoprim
  have hφ_pos : 0 < ‖lehmerCyclotomicComplex ζ η k‖ :=
    norm_pos_iff.mpr (IsLehmerPair.lehmerCyclotomicComplex_ne_zero (ζ := ζ) (η := η) c₁ c₂
      (by omega))
  have hlog_ub : Real.log ‖lehmerCyclotomicComplex ζ η k‖ ≤ Real.log (k : ℝ) :=
    Real.log_le_log hφ_pos hnorm_ub
  have hfib_zeta_norm : ‖fibLehmerZeta‖ = (1 + Real.sqrt 5) / 2 := by
    have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [fibLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hlog_zeta_pos : 0 < Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [← hfib_zeta_norm]
    exact Real.log_pos (IsLehmerPair.one_lt_norm_zeta fibLehmerEta 1 (-1))
  have htot_lb : Real.sqrt ((k : ℝ) / 2) ≤ (k.totient : ℝ) :=
    Real.sqrt_div_two_le_totient (by omega)
  have hpw := IsLehmerPair.norm_lehmerCyclotomicComplex_piecewise_le_of_real
    (ζ := ζ) (η := η) hc₁ hdisc k
  have hlog_lb : (k.totient : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - 1 <
      Real.log ‖lehmerCyclotomicComplex ζ η k‖ := by
    by_cases hc₂ : c₂ < 0
    · simp only [hc₂, ↓reduceIte] at hpw
      have hfib_pos : 0 < ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta k‖ :=
        norm_pos_iff.mpr (IsLehmerPair.lehmerCyclotomicComplex_ne_zero
          (ζ := fibLehmerZeta) (η := fibLehmerEta) 1 (-1) (by omega))
      have h1 := Real.lt_log_norm_lehmerCyclotomicComplex_fibLehmer (k := k) (by omega)
      rw [hfib_zeta_norm] at h1
      exact h1.trans_le (Real.log_le_log hfib_pos hpw)
    · simp only [hc₂, ↓reduceIte] at hpw
      have hdual_pos : 0 < ‖lehmerCyclotomicComplex fibLehmerZeta dualFibLehmerEta k‖ :=
        norm_pos_iff.mpr (IsLehmerPair.lehmerCyclotomicComplex_ne_zero
          (ζ := fibLehmerZeta) (η := dualFibLehmerEta) 5 1 (by omega))
      have habs := IsLehmerPair.abs_log_norm_lehmerCyclotomicComplex_sub_le
        (ζ := fibLehmerZeta) (η := dualFibLehmerEta) 5 1 (r := k) (by omega)
      have herr := sum_divisors_abs_log_one_sub_lt_one_of_norm_eq
        norm_dualFibEta_div_fibZeta_eq (k := k) (by omega)
      have hneg := neg_le_abs
        (Real.log ‖lehmerCyclotomicComplex fibLehmerZeta dualFibLehmerEta k‖ -
          (k.totient : ℝ) * Real.log ‖fibLehmerZeta‖)
      have h1 : (k.totient : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - 1 <
          Real.log ‖lehmerCyclotomicComplex fibLehmerZeta dualFibLehmerEta k‖ := by
        rw [← hfib_zeta_norm]
        linarith
      exact h1.trans_le (Real.log_le_log hdual_pos hpw)
  have hmul : Real.sqrt ((k : ℝ) / 2) * Real.log ((1 + Real.sqrt 5) / 2) ≤
      (k.totient : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) :=
    mul_le_mul_of_nonneg_right htot_lb hlog_zeta_pos.le
  linarith

/-- Effective index bound for real Lehmer pairs (`0 < c₁`, `0 < c₁ - 4 * c₂`): if
`lehmerIntrinsicPart c₁ c₂ k = 1`, then `k ≤ 12`. -/
theorem index_le_twelve_of_lehmerIntrinsicPart_eq_one_of_real
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂)
    {k : ℕ} (hpi : lehmerIntrinsicPart c₁ c₂ k = 1) :
    k ≤ 12 := by
  by_contra! hk
  have h1 := IsLehmerPair.one_lt_lehmerIntrinsicPart_of_real (ζ := ζ) (η := η) hc₁ hdisc hk
  omega

/-- Effective index bound for real Lehmer pairs (`0 < c₁`, `0 < c₁ - 4 * c₂`): if
`lehmerSeqInt c₁ c₂ k` admits no prime primitive divisor, then `k ≤ 12`. -/
theorem index_le_twelve_of_no_primitive_divisor_of_real
    {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂)
    {k : ℕ}
    (hnoprim : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧
      ∀ i : ℕ, 1 ≤ i → i < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ i) :
    k ≤ 12 := by
  by_contra! hk
  have hpi := lehmerIntrinsicPart_eq_one_of_not_exists_primitive_divisor (ζ := ζ) (η := η)
    (by omega) hnoprim
  have hle := natAbs_lehmerCyclotomicInt_le_maxPrimeFac_of_lehmerIntrinsicPart_eq_one
    (ζ := ζ) (η := η) hk hpi
  have hlt := IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real
    (ζ := ζ) (η := η) hc₁ hdisc hk
  omega

/-- Effective index bound for real Lucas pairs (`0 < P ^ 2 - 4 * Q`): if `lucasSeqInt P Q m`
admits no `IsLucasPrimitiveDivisor P Q m ℓ`, then `m ≤ 12`. -/
theorem lucas_index_le_twelve_of_no_primitive_divisor_of_real
    {γ δ : ℂ} {P Q : ℤ} [IsLucasPair γ δ P Q] (hdisc : 0 < P ^ 2 - 4 * Q) {m : ℕ}
    (hnoprim : ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q m ℓ) :
    m ≤ 12 := by
  by_contra! hm
  exact hnoprim (IsLucasPair.exists_isLucasPrimitiveDivisor_of_real γ δ hdisc hm)

end RealEffectiveIndexReduction

section NonDegenerateWitnesses

-- Positive non-vacuity witness 1: effective real Lehmer index reduction on the Fibonacci pair
-- `(1, -1)` at `k = 12`.
example :
    lehmerIntrinsicPart 1 (-1) 12 = 1 ∧ (12 : ℕ) ≤ 12 := by
  refine ⟨lehmerIntrinsicPart_fib_twelve, ?_⟩
  exact index_le_twelve_of_lehmerIntrinsicPart_eq_one_of_real (ζ := fibLehmerZeta)
    (η := fibLehmerEta) (c₁ := 1) (c₂ := -1) (by decide) (by decide)
    lehmerIntrinsicPart_fib_twelve

-- Positive non-vacuity witness 2: negative-discriminant Lehmer pair `(1, 2)` with roots
-- `(1 ± i√7) / 2` satisfies `‖ζ‖ = ‖η‖ = √2`, `‖η / ζ‖ = 1`, and the exact cyclotomic norm
-- upper bound `‖lehmerCyclotomicComplex ζ η 13‖ ≤ 13`.
example :
    let ζ : ℂ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
    let η : ℂ := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
    ‖ζ‖ = ‖η‖ ∧ ‖ζ‖ = Real.sqrt 2 ∧ ‖η / ζ‖ = 1 ∧ ‖lehmerCyclotomicComplex ζ η 13‖ ≤ 13 := by
  intro ζ η
  have hs7_sq : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hadd_sq : (ζ + η) ^ 2 = (1 : ℂ) := by dsimp [ζ, η]; ring
  have hmul : ζ * η = (2 : ℂ) := by
    dsimp [ζ, η]
    calc (((1 : ℝ) + Complex.I * Real.sqrt 7) / 2) * (((1 : ℝ) - Complex.I * Real.sqrt 7) / 2)
        = (1 - Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2) / 4 := by push_cast; ring
      _ = 2 := by rw [Complex.I_sq, hs7_sq]; norm_num
  have hζ_ne : ζ ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ two_ne_zero)
  have hη_ne : η ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ two_ne_zero)
  have hnorm_eq : ‖η‖ = ‖ζ‖ := by
    have hconj : starRingEnd ℂ ζ = η := by
      dsimp [ζ, η]; simp [sub_eq_add_neg, map_ofNat]
    rw [← hconj, Complex.norm_conj]
  have hP : IsLehmerPair ζ η 1 2 := by
    refine ⟨by simpa using hadd_sq, by simpa using hmul, by decide, by decide, by decide,
      hnorm_eq.le, fun {m} hm hpow ↦ ?_⟩
    set z : ℂ := ζ / η
    have hz_int : IsIntegral ℤ z :=
      ⟨X ^ m - 1, monic_X_pow_sub_C 1 (by omega), by simp [hpow]⟩
    have hz_inv_int : IsIntegral ℤ z⁻¹ := by
      have : z⁻¹ = z ^ (m - 1) := by
        have hmul_z : z * z ^ (m - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hm, hpow]
        exact (eq_inv_of_mul_eq_one_right hmul_z).symm
      exact this ▸ hz_int.pow (m - 1)
    have hsum_eq : z + z⁻¹ = ((-3 / 2 : ℚ) : ℂ) := by
      rw [inv_div]; dsimp [z]; push_cast
      have h1 : ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) := by ring
      field_simp [hζ_ne, hη_ne]; rw [h1, hadd_sq, hmul]; norm_num
    have hrat_c : IsIntegral ℤ ((-3 / 2 : ℚ) : ℂ) := by
      rw [← hsum_eq]
      exact hz_int.add hz_inv_int
    have hrat : IsIntegral ℤ (-3 / 2 : ℚ) :=
      (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hrat_c
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
    simp only [eq_intCast] at hn
    have h2n : (2 * n : ℤ) = -3 := by exact_mod_cast (by linarith [hn] : (2 * n : ℚ) = -3)
    omega
  obtain ⟨h1, h2, h3, _⟩ :=
    norm_lehmerPair_eq_of_neg_disc (ζ := ζ) (η := η) (c₁ := 1) (c₂ := 2) (by decide) (by decide)
  have hu13 : lehmerSeqInt 1 2 13 = -1 := by decide
  have hnoprim : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 2 13 ∧
      ∀ i : ℕ, 1 ≤ i → i < 13 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 2 i := by
    rintro ⟨p, hp, hdvd, -⟩
    rw [hu13] at hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
  refine ⟨h1, ?_, h3, ?_⟩
  · norm_num at h2
    exact h2
  · exact lehmerCyclotomicComplex_norm_le_of_no_primitive_divisor (ζ := ζ) (η := η)
      (by decide) hnoprim

end NonDegenerateWitnesses

end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
