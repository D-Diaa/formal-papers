module

public import PaperLib.NumberTheory.Sieve.IdealSelberg
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Gauss-Reduced Lattice Counting and Imaginary Quadratic Order Selberg Sieve

This module develops 2D Gauss-reduced lattice bases and uniform disk lattice-point counting in
$\mathbb{C}$, uniform-in-ideal lattice-point counts in orders $\mathcal{O}$ of imaginary quadratic
number fields, and the resulting ideal-theoretic Selberg $\Lambda^2$ upper-bound sieve for
imaginary quadratic orders.

## Main declarations

- **2D Gauss-reduced lattice bases & uniform disk counting**:
  `Complex.exists_gauss_reduced_basis`, `Complex.abs_ncard_lattice_closedBall_sub_le`
- **Imaginary quadratic order norm finsets & ideal counts**: `NumberField.orderNormFinset`,
  `NumberField.mem_orderNormFinset_iff`, `NumberField.orderNormDensity`,
  `NumberField.orderNormDensity_def`, `NumberField.orderNormDensity_pos`,
  `NumberField.card_order_inter_ideal_eq_zero_of_lt`,
  `NumberField.card_order_inter_ideal_le_bound`,
  `NumberField.abs_card_order_inter_ideal_sub_le`
- **Imaginary quadratic order Selberg sieve**: `NumberField.card_squarefree_normProd_le`,
  `NumberField.order_sifted_card_le`, `NumberField.order_sifted_card_le_exp_add_rpow`
-/

public section

open scoped NumberField

/-! ### Part 1: 2D Gauss-Reduced Lattice Bases and Uniform Disk Counting in $\mathbb{C}$ -/

namespace Complex

open MeasureTheory

private lemma det_im_conj_mul (u v : ℂ) : (starRingEnd ℂ u * v).im = u.re * v.im - u.im * v.re := by
  simp [Complex.mul_im, sub_eq_add_neg]

private lemma gauss_det_lower {v₁ v₂ : ℂ} (h12 : ‖v₁‖ ≤ ‖v₂‖)
    (hred : |(v₁ * starRingEnd ℂ v₂).re| ≤ (1 / 2 : ℝ) * ‖v₁‖ ^ 2) :
    (Real.sqrt 3 / 2) * (‖v₁‖ * ‖v₂‖) ≤ |(starRingEnd ℂ v₁ * v₂).im| := by
  have hre : (v₁ * starRingEnd ℂ v₂).re = v₁.re * v₂.re + v₁.im * v₂.im := by simp [Complex.mul_re]
  have hnsq : (v₁.re * v₂.re + v₁.im * v₂.im) ^ 2 + (starRingEnd ℂ v₁ * v₂).im ^ 2 =
      ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
    rw [det_im_conj_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]; ring
  have hsq1 : (v₁.re * v₂.re + v₁.im * v₂.im) ^ 2 ≤ ((1 / 2 : ℝ) * ‖v₁‖ ^ 2) ^ 2 := by
    rw [← hre, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
  have h1 : (v₁.re * v₂.re + v₁.im * v₂.im) ^ 2 ≤ (1 / 4 : ℝ) * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) := by
    nlinarith [sq_nonneg (‖v₁‖ ^ 2), pow_le_pow_left₀ (norm_nonneg _) h12 2]
  have hsq : ((Real.sqrt 3 / 2) * (‖v₁‖ * ‖v₂‖)) ^ 2 ≤ |(starRingEnd ℂ v₁ * v₂).im| ^ 2 := by
    rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow]; linarith
  nlinarith [abs_nonneg (starRingEnd ℂ v₁ * v₂).im,
    mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) (by norm_num : (0 : ℝ) ≤ 2))
      (mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂))]

private lemma gauss_norm_ge_second {v₁ v₂ : ℂ} (hv₁ : 0 < ‖v₁‖) (h12 : ‖v₁‖ ≤ ‖v₂‖)
    (hred : |(v₁ * starRingEnd ℂ v₂).re| ≤ (1 / 2 : ℝ) * ‖v₁‖ ^ 2) (a b : ℝ) :
    (Real.sqrt 3 / 2) * |b| * ‖v₂‖ ≤ ‖(a : ℂ) * v₁ + (b : ℂ) * v₂‖ := by
  have him : (starRingEnd ℂ v₁ * ((a : ℂ) * v₁ + (b : ℂ) * v₂)).im =
      b * (starRingEnd ℂ v₁ * v₂).im := by simp [mul_add, Complex.mul_im, Complex.mul_re]; ring
  have h1 : |b| * |(starRingEnd ℂ v₁ * v₂).im| ≤ ‖v₁‖ * ‖(a : ℂ) * v₁ + (b : ℂ) * v₂‖ :=
    calc |b| * |(starRingEnd ℂ v₁ * v₂).im|
        = |(starRingEnd ℂ v₁ * ((a : ℂ) * v₁ + (b : ℂ) * v₂)).im| := by rw [him, abs_mul]
      _ ≤ ‖starRingEnd ℂ v₁ * ((a : ℂ) * v₁ + (b : ℂ) * v₂)‖ := Complex.abs_im_le_norm _
      _ = ‖v₁‖ * ‖(a : ℂ) * v₁ + (b : ℂ) * v₂‖ := by rw [norm_mul, Complex.norm_conj]
  nlinarith [gauss_det_lower h12 hred, abs_nonneg b]

/-- **Existence of a 2D Gauss-reduced basis** for any rank-$2$ discrete lattice
$\mathbb{Z} w_1 + \mathbb{Z} w_2 \subset \mathbb{C}$ of covolume
$\Delta = |\mathrm{Im}(\overline{w_1} w_2)| > 0$. -/
theorem exists_gauss_reduced_basis {w₁ w₂ : ℂ} (hΔ : (starRingEnd ℂ w₁ * w₂).im ≠ 0) :
    ∃ v₁ v₂ : ℂ,
      (∀ z : ℂ, (∃ a b : ℤ, z = a * w₁ + b * w₂) ↔ (∃ a b : ℤ, z = a * v₁ + b * v₂)) ∧
      |(starRingEnd ℂ v₁ * v₂).im| = |(starRingEnd ℂ w₁ * w₂).im| ∧
      0 < ‖v₁‖ ∧ ‖v₁‖ ≤ ‖v₂‖ ∧ |(v₁ * starRingEnd ℂ v₂).re| ≤ (1 / 2 : ℝ) * ‖v₁‖ ^ 2 ∧
      (∀ a b : ℤ, (a, b) ≠ (0, 0) → ‖v₁‖ ≤ ‖(a : ℂ) * v₁ + (b : ℂ) * v₂‖) := by
  have hΔpos : 0 < |(starRingEnd ℂ w₁ * w₂).im| := abs_pos.mpr hΔ
  have hcoord : ∀ a b : ℤ, ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ≤ ‖w₁‖ →
      |((a : ℤ) : ℝ)| ≤ ‖w₁‖ * ‖w₂‖ / |(starRingEnd ℂ w₁ * w₂).im| ∧
      |((b : ℤ) : ℝ)| ≤ ‖w₁‖ * ‖w₁‖ / |(starRingEnd ℂ w₁ * w₂).im| := fun a b hab ↦ by
    have h1 : |((b : ℤ) : ℝ)| * |(starRingEnd ℂ w₁ * w₂).im| ≤ ‖w₁‖ * ‖w₁‖ := by
      rw [← abs_mul, show (b : ℝ) * (starRingEnd ℂ w₁ * w₂).im =
          (starRingEnd ℂ w₁ * ((a : ℂ) * w₁ + (b : ℂ) * w₂)).im by
        simp [mul_add, Complex.mul_im, Complex.mul_re]; ring]
      exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]; gcongr)
    have h2 : |((a : ℤ) : ℝ)| * |(starRingEnd ℂ w₁ * w₂).im| ≤ ‖w₁‖ * ‖w₂‖ := by
      rw [← abs_mul, ← abs_neg, show -((a : ℝ) * (starRingEnd ℂ w₁ * w₂).im) =
          (starRingEnd ℂ w₂ * ((a : ℂ) * w₁ + (b : ℂ) * w₂)).im by
        simp [mul_add, Complex.mul_im, Complex.mul_re]; ring]
      exact (Complex.abs_im_le_norm _).trans
        (by rw [norm_mul, Complex.norm_conj, mul_comm ‖w₁‖]; gcongr)
    exact ⟨(le_div_iff₀ hΔpos).mpr h2, (le_div_iff₀ hΔpos).mpr h1⟩
  let B : ℝ := max (‖w₁‖ * ‖w₂‖ / |(starRingEnd ℂ w₁ * w₂).im|)
    (‖w₁‖ * ‖w₁‖ / |(starRingEnd ℂ w₁ * w₂).im|)
  let M : ℤ := ⌈B⌉ + 1
  have hB_le_M : B ≤ (M : ℝ) := by
    have := Int.le_ceil B; simp only [M, Int.cast_add, Int.cast_one]; linarith
  have hM1 : 1 ≤ M := by
    have : (0 : ℤ) ≤ ⌈B⌉ := Int.ceil_nonneg (le_max_of_le_right (by positivity))
    omega
  let S : Finset (ℤ × ℤ) := ((Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M)).filter (· ≠ (0, 0))
  have h10 : (1, 0) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq,
      one_ne_zero, and_true, not_false_eq_true, and_true]; omega
  obtain ⟨⟨a₀, b₀⟩, hpS, hpmin⟩ :=
    S.exists_min_image (fun p : ℤ × ℤ ↦ ‖(p.1 : ℂ) * w₁ + (p.2 : ℂ) * w₂‖) ⟨(1, 0), h10⟩
  have hab_ne : (a₀, b₀) ≠ (0, 0) := (Finset.mem_filter.mp hpS).2
  set v₁ : ℂ := (a₀ : ℂ) * w₁ + (b₀ : ℂ) * w₂
  have hv₁_min : ∀ a b : ℤ, (a, b) ≠ (0, 0) → ‖v₁‖ ≤ ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ := fun a b hab ↦
    if hle : ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ≤ ‖w₁‖ then by
      obtain ⟨ha, hb⟩ := hcoord a b hle
      have haM : |a| ≤ M := by exact_mod_cast ha.trans ((le_max_left _ _).trans hB_le_M)
      have hbM : |b| ≤ M := by exact_mod_cast hb.trans ((le_max_right _ _).trans hB_le_M)
      exact hpmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp haM), Finset.mem_Icc.mpr (abs_le.mp hbM)⟩, hab⟩)
    else by
      have h1 := hpmin (1, 0) h10
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1; linarith
  have hv₁_pos : 0 < ‖v₁‖ := by
    rw [norm_pos_iff]; intro h0
    have him1 : (starRingEnd ℂ w₁ * v₁).im = (b₀ : ℝ) * (starRingEnd ℂ w₁ * w₂).im := by
      simp [v₁, mul_add, Complex.mul_im, Complex.mul_re]; ring
    have him2 : (starRingEnd ℂ w₂ * v₁).im = -((a₀ : ℝ) * (starRingEnd ℂ w₁ * w₂).im) := by
      simp [v₁, mul_add, Complex.mul_im, Complex.mul_re]; ring
    rw [h0, mul_zero, Complex.zero_im] at him1 him2
    exact hab_ne (Prod.ext
      (by exact_mod_cast (mul_eq_zero.mp (neg_eq_zero.mp him2.symm)).resolve_right hΔ)
      (by exact_mod_cast (mul_eq_zero.mp him1.symm).resolve_right hΔ))
  have hgcd : Int.gcd a₀ b₀ = 1 := by
    set g := Int.gcd a₀ b₀
    have hg0 : g ≠ 0 := fun h ↦ hab_ne (Prod.ext (by simpa [g, h] using Int.gcd_dvd_left a₀ b₀)
      (by simpa [g, h] using Int.gcd_dvd_right a₀ b₀))
    by_contra hg1
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a₀ b₀; obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a₀ b₀
    have hab' : (a', b') ≠ (0, 0) := fun h ↦ by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hab_ne (Prod.ext (by simpa using ha') (by simpa using hb'))
    have hnorm : ‖v₁‖ = (g : ℝ) * ‖(a' : ℂ) * w₁ + (b' : ℂ) * w₂‖ := by
      have ha'' : (a₀ : ℂ) = (g : ℂ) * (a' : ℂ) := by exact_mod_cast ha'
      have hb'' : (b₀ : ℂ) = (g : ℂ) * (b' : ℂ) := by exact_mod_cast hb'
      rw [show v₁ = (g : ℂ) * ((a' : ℂ) * w₁ + (b' : ℂ) * w₂) by
        dsimp only [v₁]; rw [ha'', hb'']; ring, norm_mul, Complex.norm_natCast]
    nlinarith [hv₁_min a' b' hab', (show (2 : ℝ) ≤ g by exact_mod_cast (show 2 ≤ g by omega))]
  let c₀ : ℤ := -Int.gcdB a₀ b₀; let d₀ : ℤ := Int.gcdA a₀ b₀
  have hdet_int : a₀ * d₀ - b₀ * c₀ = 1 := by
    have h := Int.gcd_eq_gcd_ab a₀ b₀; rw [hgcd, Nat.cast_one] at h; dsimp only [c₀, d₀]; linarith
  let u₂ : ℂ := (c₀ : ℂ) * w₁ + (d₀ : ℂ) * w₂
  let q : ℤ := round ((u₂ * starRingEnd ℂ v₁).re / ‖v₁‖ ^ 2)
  let c₁ : ℤ := c₀ - q * a₀; let d₁ : ℤ := d₀ - q * b₀; let v₂ : ℂ := u₂ - (q : ℂ) * v₁
  have hv₂_eq : v₂ = (c₁ : ℂ) * w₁ + (d₁ : ℂ) * w₂ := by
    simp only [v₂, u₂, v₁, c₁, d₁, Int.cast_sub, Int.cast_mul]; ring
  have hdet1 : a₀ * d₁ - b₀ * c₁ = 1 := by dsimp only [c₁, d₁]; linarith
  have hlat : ∀ z : ℂ, (∃ a b : ℤ, z = a * w₁ + b * w₂) ↔ (∃ a b : ℤ, z = a * v₁ + b * v₂) :=
    fun z ↦ ⟨fun ⟨a, b, hz⟩ ↦ ⟨a * d₁ - b * c₁, b * a₀ - a * b₀, by
        have h1 : (a₀ * d₁ - b₀ * c₁ : ℂ) = 1 := by exact_mod_cast hdet1
        rw [hz, hv₂_eq]; simp only [v₁, Int.cast_sub, Int.cast_mul]
        linear_combination -(a * w₁ + b * w₂) * h1⟩,
      fun ⟨a, b, hz⟩ ↦ ⟨a * a₀ + b * c₁, a * b₀ + b * d₁, by
        rw [hz, hv₂_eq]; simp only [v₁, Int.cast_add, Int.cast_mul]; ring⟩⟩
  have hdet_eq : |(starRingEnd ℂ v₁ * v₂).im| = |(starRingEnd ℂ w₁ * w₂).im| := by
    rw [show (starRingEnd ℂ v₁ * v₂).im =
        ((a₀ * d₁ - b₀ * c₁ : ℤ) : ℝ) * (starRingEnd ℂ w₁ * w₂).im by
      rw [hv₂_eq]; simp only [v₁, map_add, map_mul, map_intCast, Int.cast_sub, Int.cast_mul,
        mul_add, add_mul, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.conj_re, Complex.conj_im]; ring, hdet1, Int.cast_one, one_mul]
  have hred : |(v₁ * starRingEnd ℂ v₂).re| ≤ (1 / 2 : ℝ) * ‖v₁‖ ^ 2 := by
    have hvv : (v₁ * starRingEnd ℂ v₁).re = ‖v₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
    have hre : (v₁ * starRingEnd ℂ v₂).re = (u₂ * starRingEnd ℂ v₁).re - (q : ℝ) * ‖v₁‖ ^ 2 := by
      rw [show (v₁ * starRingEnd ℂ v₂).re = (v₂ * starRingEnd ℂ v₁).re by
        simp [Complex.mul_re]; ring]
      simp [v₂, sub_mul, mul_assoc, Complex.mul_re, hvv]
    have hv1sq : 0 < ‖v₁‖ ^ 2 := sq_pos_of_pos hv₁_pos
    have hmul : |(u₂ * starRingEnd ℂ v₁).re / ‖v₁‖ ^ 2 - (q : ℝ)| * |‖v₁‖ ^ 2| ≤
        (1 / 2 : ℝ) * ‖v₁‖ ^ 2 := by
      rw [abs_of_pos hv1sq]; exact mul_le_mul_of_nonneg_right (abs_sub_round _) hv1sq.le
    rw [hre]; rwa [← abs_mul, sub_mul, div_mul_cancel₀ _ hv1sq.ne'] at hmul
  have hv₁_min' : ∀ a b : ℤ, (a, b) ≠ (0, 0) → ‖v₁‖ ≤ ‖(a : ℂ) * v₁ + (b : ℂ) * v₂‖ := by
    intro a b hab
    rw [show (a : ℂ) * v₁ + (b : ℂ) * v₂ =
        ((a * a₀ + b * c₁ : ℤ) : ℂ) * w₁ + ((a * b₀ + b * d₁ : ℤ) : ℂ) * w₂ by
      rw [hv₂_eq]; simp only [v₁, Int.cast_add, Int.cast_mul]; ring]
    refine hv₁_min (a * a₀ + b * c₁) (a * b₀ + b * d₁) fun h ↦ hab ?_
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (by linear_combination d₁ * h1 - c₁ * h2 - a * hdet1)
      (by linear_combination -b₀ * h1 + a₀ * h2 - b * hdet1)
  exact ⟨v₁, v₂, hlat, hdet_eq, hv₁_pos, by simpa using hv₁_min' 0 1 (by decide), hred, hv₁_min'⟩

private lemma gauss_closedBall_volume_bounds {v₁ v₂ : ℂ} (hΔ_pos : 0 < |(starRingEnd ℂ v₁ * v₂).im|)
    {R : ℝ} (hS_fin : {p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ R}.Finite) :
    ({p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ R}.ncard : ℝ) *
        |(starRingEnd ℂ v₁ * v₂).im| ≤ Real.pi * (R + (‖v₁‖ + ‖v₂‖)) ^ 2 ∧
      Real.pi * (max (R - (‖v₁‖ + ‖v₂‖)) 0) ^ 2 ≤
        ({p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ R}.ncard : ℝ) *
          |(starRingEnd ℂ v₁ * v₂).im| := by
  let Δ := |(starRingEnd ℂ v₁ * v₂).im|; let d := ‖v₁‖ + ‖v₂‖
  let S := {p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ R}
  let L : ℂ →ₗ[ℝ] ℂ :=
    LinearMap.smulRight (LinearMap.proj (0 : Fin 2) ∘ₗ Complex.basisOneI.equivFun.toLinearMap) v₁ +
    LinearMap.smulRight (LinearMap.proj (1 : Fin 2) ∘ₗ Complex.basisOneI.equivFun.toLinearMap) v₂
  have hL_apply : ∀ z : ℂ, L z = (z.re : ℂ) * v₁ + (z.im : ℂ) * v₂ := fun z ↦ by
    simp [L, Complex.real_smul]
  have hL_det : |LinearMap.det L| = Δ := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI,
      show LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L =
        Matrix.of ![![v₁.re, v₂.re], ![v₁.im, v₂.im]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, hL_apply],
      Matrix.det_fin_two]
    dsimp only [Δ]; rw [det_im_conj_mul]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; ring
  have hdet0 : LinearMap.det L ≠ 0 := fun h ↦ hΔ_pos.ne' (hL_det.symm.trans (by rw [h, abs_zero]))
  let Q₀ : Set ℂ := Complex.equivRealProdCLM ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
  have hQ₀_meas : MeasurableSet Q₀ :=
    (measurableSet_Ico.prod measurableSet_Ico).preimage
      Complex.equivRealProdCLM.continuous.measurable
  have hQ₀_vol : volume Q₀ = 1 := by
    rw [show volume Q₀ = volume (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) by
      simpa [Q₀, Complex.measurableEquivRealProd] using
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one, one_mul]
  let P : Set ℂ := L '' Q₀
  have hP_vol : volume P = ENNReal.ofReal Δ := by
    rw [Measure.addHaar_image_linearMap, hL_det, hQ₀_vol, mul_one]
  have hP_meas : MeasurableSet P := by
    let e := (LinearMap.equivOfDetNeZero L hdet0).toContinuousLinearEquiv
    rw [show P = e.symm ⁻¹' Q₀ by
      ext z; simp only [P, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, show L x = e x from rfl, e.symm_apply_apply],
        fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩]
    exact hQ₀_meas.preimage e.symm.continuous.measurable
  let cell : ℤ × ℤ → Set ℂ := fun p ↦ ((p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂ + ·) '' P
  have hcell_pre : ∀ p, cell p = (fun z ↦ (-((p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂)) + z) ⁻¹' P :=
    fun p ↦ by
      ext z; simp only [cell, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by rwa [show -((p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂) + z = y by
          linear_combination -hyz],
        fun hz ↦ ⟨-((p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂) + z, hz, by ring⟩⟩
  have hcell_disj : Pairwise fun p q ↦ Disjoint (cell p) (cell q) := by
    intro p q hpq; rw [Set.disjoint_left]
    rintro z ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, heq⟩
    have hLshift : ∀ (u : ℂ) (r : ℤ × ℤ),
        L (u + (r.1 : ℂ) + (r.2 : ℂ) * Complex.I) = (r.1 : ℂ) * v₁ + (r.2 : ℂ) * v₂ + L u :=
      fun u r ↦ by
        simp only [hL_apply, Complex.add_re, Complex.add_im, Complex.intCast_re,
          Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, sub_zero, add_zero, Complex.ofReal_add, Complex.ofReal_intCast]; ring
    have hxy : x + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I = y + (q.1 : ℂ) + (q.2 : ℂ) * Complex.I :=
      (LinearMap.equivOfDetNeZero L hdet0).injective
        (show L (x + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = L (y + (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
          by rw [hLshift x p, hLshift y q]; exact heq.symm)
    have hre : x.re + (p.1 : ℝ) = y.re + (q.1 : ℝ) := by
      simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hxy
    have him : x.im + (p.2 : ℝ) = y.im + (q.2 : ℝ) := by
      simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hxy
    rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
    simp only [Set.mem_Ico, Complex.equivRealProdCLM_apply] at hx1 hx2 hy1 hy2
    have h1 : p.1 - q.1 < 1 := by exact_mod_cast (by linarith : (p.1 : ℝ) - (q.1 : ℝ) < 1)
    have h2 : q.1 - p.1 < 1 := by exact_mod_cast (by linarith : (q.1 : ℝ) - (p.1 : ℝ) < 1)
    have h3 : p.2 - q.2 < 1 := by exact_mod_cast (by linarith : (p.2 : ℝ) - (q.2 : ℝ) < 1)
    have h4 : q.2 - p.2 < 1 := by exact_mod_cast (by linarith : (q.2 : ℝ) - (p.2 : ℝ) < 1)
    exact hpq (Prod.ext (by omega) (by omega))
  have hP_norm : ∀ y ∈ P, ‖y‖ ≤ d := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    simp only [Set.mem_Ico, Complex.equivRealProdCLM_apply] at hx1 hx2; rw [hL_apply]
    refine (norm_add_le ((x.re : ℂ) * v₁) ((x.im : ℂ) * v₂)).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hx1.1, abs_of_nonneg hx2.1]
    dsimp only [d]; nlinarith [norm_nonneg v₁, norm_nonneg v₂]
  let Sf : Finset (ℤ × ℤ) := hS_fin.toFinset
  have hSf_card : (Sf.card : ℝ) = (S.ncard : ℝ) := Set.ncard_eq_toFinset_card S hS_fin ▸ rfl
  have hvol_union : volume (⋃ p ∈ Sf, cell p) = (Sf.card : ENNReal) * ENNReal.ofReal Δ := by
    rw [measure_biUnion_finset (fun _ _ _ _ h ↦ hcell_disj h)
          (fun p _ ↦ by rw [hcell_pre p]; exact hP_meas.preimage (measurable_const_add _)),
      Finset.sum_congr rfl
        (fun p _ ↦ by rw [hcell_pre p, MeasureTheory.measure_preimage_add, hP_vol]),
      Finset.sum_const, nsmul_eq_mul]
  change (S.ncard : ℝ) * Δ ≤ Real.pi * (R + d) ^ 2 ∧
    Real.pi * (max (R - d) 0) ^ 2 ≤ (S.ncard : ℝ) * Δ
  refine ⟨?_, ?_⟩
  · by_cases hRd0 : 0 ≤ R + d
    · have hmeas := measure_mono (μ := volume)
        (show (⋃ p ∈ Sf, cell p) ⊆ Metric.closedBall (0 : ℂ) (R + d) from fun z hz ↦ by
          rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, y, hy, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_add_le _ _).trans
            (add_le_add ((Set.Finite.mem_toFinset hS_fin).mp hp) (hP_norm y hy)))
      rw [hvol_union, Complex.volume_closedBall] at hmeas
      have hΔ0 : 0 ≤ Δ := hΔ_pos.le
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hΔ0,
        ENNReal.toReal_ofReal hRd0, hSf_card, mul_comm Real.pi]
        using ENNReal.toReal_mono (by finiteness) hmeas
    · have hS0 : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        hRd0 (by linarith [(norm_nonneg ((p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂)).trans hp,
          show 0 ≤ d by dsimp only [d]; positivity])
      rw [hS0, Set.ncard_empty, Nat.cast_zero, zero_mul]; positivity
  · by_cases hRd : d ≤ R
    · have hsub : Metric.closedBall (0 : ℂ) (R - d) ⊆ ⋃ p ∈ Sf, cell p := fun z hz ↦ by
        let w := (LinearMap.equivOfDetNeZero L hdet0).symm z
        let p : ℤ × ℤ := (⌊w.re⌋, ⌊w.im⌋); let x : ℂ := ⟨w.re - (p.1 : ℝ), w.im - (p.2 : ℝ)⟩
        have hxQ : x ∈ Q₀ := by
          simp only [Q₀, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
            Complex.equivRealProdCLM_apply, x, p]
          exact ⟨⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩,
            ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩⟩
        have hz_eq : (p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂ + L x = z := by
          have hLw : L w = z := (LinearMap.equivOfDetNeZero L hdet0).apply_symm_apply z
          rw [← hLw, hL_apply, hL_apply]; simp only [x, Complex.ofReal_sub, Complex.ofReal_intCast]
          ring
        have hpS : p ∈ Sf := by
          rw [Set.Finite.mem_toFinset]
          have hz_le : ‖z‖ ≤ R - d := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          exact (show ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ ‖z‖ + ‖L x‖ by
            rw [show (p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂ = z - L x by linear_combination hz_eq]
            exact norm_sub_le _ _).trans (by linarith [hP_norm (L x) ⟨x, hxQ, rfl⟩])
        exact Set.mem_iUnion₂.mpr ⟨p, hpS, L x, ⟨x, hxQ, rfl⟩, hz_eq⟩
      rw [max_eq_left (sub_nonneg.mpr hRd)]
      have hmeas := measure_mono (μ := volume) hsub
      rw [hvol_union, Complex.volume_closedBall] at hmeas
      have hΔ0 : 0 ≤ Δ := hΔ_pos.le
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hΔ0,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hRd), hSf_card, mul_comm Real.pi]
        using ENNReal.toReal_mono (by finiteness) hmeas
    · rw [max_eq_right (by linarith : R - d ≤ 0), zero_pow (by norm_num), mul_zero]; positivity

/-- **Uniform 2D Gauss-reduced lattice disk counting theorem.** For any Gauss-reduced basis
$(v_1, v_2)$ of a rank-$2$ lattice in $\mathbb{C}$ with $\Delta = |\mathrm{Im}(\overline{v_1} v_2)|$
and any $R \ge 0$,
$|\#\{(a, b) \in \mathbb{Z}^2 : \|a v_1 + b v_2\| \le R\} - \pi R^2 / \Delta|
  \le 28 \pi (R / \|v_1\| + 1)$. -/
theorem abs_ncard_lattice_closedBall_sub_le {v₁ v₂ : ℂ} (hv₁ : 0 < ‖v₁‖) (h12 : ‖v₁‖ ≤ ‖v₂‖)
    (hred : |(v₁ * starRingEnd ℂ v₂).re| ≤ (1 / 2 : ℝ) * ‖v₁‖ ^ 2) {R : ℝ} (hR : 0 ≤ R) :
    let Δ := |(starRingEnd ℂ v₁ * v₂).im|
    |(({p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ R}).ncard : ℝ) -
        Real.pi * R ^ 2 / Δ| ≤ (28 * Real.pi) * (R / ‖v₁‖ + 1) := by
  intro Δ
  have hv₂ : 0 < ‖v₂‖ := lt_of_lt_of_le hv₁ h12
  have hΔ_ge : (Real.sqrt 3 / 2) * (‖v₁‖ * ‖v₂‖) ≤ Δ := gauss_det_lower h12 hred
  have hsq3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set S : Set (ℤ × ℤ) := {p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ R}
  have hS_fin : S.Finite := by
    let Mb := ⌈2 * R / (Real.sqrt 3 * ‖v₂‖)⌉; let Ma := ⌈(R + ‖v₂‖ * (Mb : ℝ)) / ‖v₁‖⌉
    refine ((Set.finite_Icc (-Ma) Ma).prod (Set.finite_Icc (-Mb) Mb)).subset fun ⟨a, b⟩ hab ↦ ?_
    have hab' : ‖(a : ℂ) * v₁ + (b : ℂ) * v₂‖ ≤ R := hab
    have hb_abs : |(b : ℝ)| ≤ 2 * R / (Real.sqrt 3 * ‖v₂‖) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(gauss_norm_ge_second hv₁ h12 hred (a : ℝ) (b : ℝ)).trans (by simpa using hab')]
    have ha_abs : |(a : ℝ)| * ‖v₁‖ ≤ R + |(b : ℝ)| * ‖v₂‖ := by
      have h1 : ‖(a : ℂ) * v₁‖ ≤ ‖(a : ℂ) * v₁ + (b : ℂ) * v₂‖ + ‖(b : ℂ) * v₂‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le ((a : ℂ) * v₁ + (b : ℂ) * v₂) ((b : ℂ) * v₂)
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast] at h1; linarith
    have ha_le : |(a : ℝ)| ≤ (R + ‖v₂‖ * (Mb : ℝ)) / ‖v₁‖ := by
      rw [le_div_iff₀ hv₁]; nlinarith [norm_nonneg v₂, hb_abs.trans (Int.le_ceil _)]
    exact ⟨Set.mem_Icc.mpr (abs_le.mp (by exact_mod_cast ha_le.trans (Int.le_ceil _))),
      Set.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hb_abs.trans (Int.le_ceil _)))⟩
  by_cases hcase : 2 * R ≤ ‖v₂‖
  · have hb0 : ∀ p ∈ S, p.2 = 0 := fun ⟨a, b⟩ hab ↦ by
      by_contra hbne
      have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hbne
      have hgb : (Real.sqrt 3 / 2) * |(b : ℝ)| * ‖v₂‖ ≤ R := by
        simpa using (gauss_norm_ge_second hv₁ h12 hred (a : ℝ) (b : ℝ)).trans hab
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb1
        (show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity)) hv₂.le]
    have hcard_le : (S.ncard : ℝ) ≤ 2 * (R / ‖v₁‖) + 1 := by
      let m : ℕ := ⌊R / ‖v₁‖⌋₊
      have hsub : S ⊆ (fun a : ℤ ↦ (a, (0 : ℤ))) '' (Finset.Icc (-(m : ℤ)) (m : ℤ) : Set ℤ) := by
        intro ⟨a, b⟩ hab; have hbz : b = 0 := hb0 (a, b) hab; subst hbz
        have hab' : ‖(a : ℂ) * v₁ + ((0 : ℤ) : ℂ) * v₂‖ ≤ R := hab
        have haR : |(a : ℝ)| ≤ R / ‖v₁‖ := by
          rw [le_div_iff₀ hv₁]; simpa [norm_mul, Complex.norm_intCast] using hab'
        have ham : a.natAbs ≤ m := Nat.le_floor (by simpa [Nat.cast_natAbs, Int.cast_abs] using haR)
        exact ⟨a, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, rfl⟩
      have hnc : S.ncard ≤ 2 * m + 1 :=
        (Set.ncard_le_ncard hsub (Set.Finite.image _ (Finset.finite_toSet _))).trans
          ((Set.ncard_image_le (Finset.finite_toSet _)).trans
            (by rw [Set.ncard_coe_finset, Int.card_Icc]; omega))
      linarith [(show (S.ncard : ℝ) ≤ 2 * (m : ℝ) + 1 by exact_mod_cast hnc),
        Nat.floor_le (div_nonneg hR hv₁.le)]
    have hmain_le : Real.pi * R ^ 2 / Δ ≤ Real.pi * (R / ‖v₁‖) := by
      rw [div_le_iff₀ hΔ_pos]
      have hΔ1 : ‖v₁‖ * R ≤ Δ := by
        have h1 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcase hv₁.le)
          (show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity)).trans hΔ_ge
        nlinarith [mul_nonneg hv₁.le hR]
      exact (by field_simp : Real.pi * R ^ 2 = Real.pi * (R / ‖v₁‖) * (‖v₁‖ * R)).trans_le
        (mul_le_mul_of_nonneg_left hΔ1 (by positivity))
    rw [abs_le]; constructor <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) S.ncard, div_nonneg hR hv₁.le,
        show (0 : ℝ) ≤ Real.pi * R ^ 2 / Δ by positivity]
  · have hcase' : ‖v₂‖ < 2 * R := lt_of_not_ge hcase
    let d : ℝ := ‖v₁‖ + ‖v₂‖
    obtain ⟨hupper_vol, hlower_vol⟩ := gauss_closedBall_volume_bounds hΔ_pos hS_fin
    change (S.ncard : ℝ) * Δ ≤ Real.pi * (R + d) ^ 2 at hupper_vol
    change Real.pi * (max (R - d) 0) ^ 2 ≤ (S.ncard : ℝ) * Δ at hlower_vol
    have hRd_div : R * d / Δ ≤ 4 * (R / ‖v₁‖) := by
      rw [div_le_iff₀ hΔ_pos]
      have h1 : R * d ≤ 2 * (R / ‖v₁‖) * (‖v₁‖ * ‖v₂‖) := by
        calc R * d ≤ R * (2 * ‖v₂‖) := mul_le_mul_of_nonneg_left (by dsimp only [d]; linarith) hR
          _ = 2 * (R / ‖v₁‖) * (‖v₁‖ * ‖v₂‖) := by field_simp [hv₁.ne']
      have h2 : ‖v₁‖ * ‖v₂‖ ≤ 2 * Δ := by nlinarith [mul_nonneg hv₁.le hv₂.le]
      nlinarith [show (0 : ℝ) ≤ 2 * (R / ‖v₁‖) by positivity]
    have hd2_div : d ^ 2 / Δ ≤ 16 * (R / ‖v₁‖) := by
      linarith [show d ^ 2 / Δ ≤ (4 * R) * d / Δ by rw [sq]; gcongr; linarith,
        show (4 * R) * d / Δ = 4 * (R * d / Δ) by ring]
    have hup : (S.ncard : ℝ) - Real.pi * R ^ 2 / Δ ≤ (28 * Real.pi) * (R / ‖v₁‖ + 1) := by
      nlinarith [(le_div_iff₀ hΔ_pos).mpr hupper_vol, Real.pi_pos, div_nonneg hR hv₁.le,
        show Real.pi * (R + d) ^ 2 / Δ - Real.pi * R ^ 2 / Δ =
          Real.pi * (2 * (R * d / Δ) + d ^ 2 / Δ) by ring]
    have hlo : -(28 * Real.pi) * (R / ‖v₁‖ + 1) ≤ (S.ncard : ℝ) - Real.pi * R ^ 2 / Δ := by
      have h1 : Real.pi * (max (R - d) 0) ^ 2 / Δ ≤ (S.ncard : ℝ) :=
        (div_le_iff₀ hΔ_pos).mpr hlower_vol
      by_cases hRd : d ≤ R
      · rw [max_eq_left (sub_nonneg.mpr hRd)] at h1
        nlinarith [Real.pi_pos, div_nonneg hR hv₁.le, show (0 : ℝ) ≤ d ^ 2 / Δ by positivity,
          show Real.pi * R ^ 2 / Δ - Real.pi * (R - d) ^ 2 / Δ =
            Real.pi * (2 * (R * d / Δ) - d ^ 2 / Δ) by ring]
      · have hR2 : R ^ 2 / Δ ≤ 4 * (R / ‖v₁‖) :=
          (show R ^ 2 / Δ ≤ R * d / Δ by rw [sq]; gcongr; linarith).trans hRd_div
        nlinarith [Real.pi_pos, div_nonneg hR hv₁.le, Nat.cast_nonneg (α := ℝ) S.ncard,
          show Real.pi * R ^ 2 / Δ = Real.pi * (R ^ 2 / Δ) by ring]
    exact abs_le.mpr ⟨by linarith, hup⟩

end Complex

/-! ### Part 2: Uniform Ideal Lattice-Point Counting in Imaginary Quadratic Orders -/

namespace NumberField

open IsDedekindDomain TauCeti.GlobalNumberFields

section ImaginaryQuadraticOrders

private lemma exists_imag_quad_embedding {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (hreal : InfinitePlace.nrRealPlaces F = 0) :
    ∃ φ : F →+* ℂ, (∀ F' : F →+* ℂ, F' = φ ∨ F' = ComplexEmbedding.conjugate φ) ∧
      (∀ a : 𝓞 F, ((Algebra.norm ℤ a : ℤ) : ℝ) = ‖φ (a : F)‖ ^ 2) ∧
      (∀ L : Submodule ℤ (𝓞 F), L.cardQuot ≠ 0 → ∃ b : Module.Basis (Fin 2) ℤ L,
        |(starRingEnd ℂ (φ ((b 0 : L) : 𝓞 F)) * φ ((b 1 : L) : 𝓞 F)).im| =
          (L.cardQuot : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)| / 2) := by
  classical
  have : IsTotallyComplex F := nrRealPlaces_eq_zero_iff.mp hreal
  have hnrC : InfinitePlace.nrComplexPlaces F = 1 :=
    InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hdeg
  have hcard_ip : Fintype.card (InfinitePlace F) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, hnrC]
  obtain ⟨w₀, _⟩ := Fintype.card_eq_one_iff.mp hcard_ip
  let φ : F →+* ℂ := w₀.embedding
  have hconj_ne : ComplexEmbedding.conjugate φ ≠ φ := fun h ↦
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.mpr h)
  have hcard_emb : Fintype.card (F →+* ℂ) = 2 := by rw [Embeddings.card F ℂ, hdeg]
  have huniv_emb : (Finset.univ : Finset (F →+* ℂ)) = {φ, ComplexEmbedding.conjugate φ} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, hcard_emb, Finset.card_pair hconj_ne.symm])).symm
  have hmem_emb : ∀ ψ : F →+* ℂ, ψ = φ ∨ ψ = ComplexEmbedding.conjugate φ := fun ψ ↦ by
    have hψ := Finset.mem_univ ψ
    rw [huniv_emb, Finset.mem_insert, Finset.mem_singleton] at hψ; exact hψ
  have hnorm : ∀ a : 𝓞 F, ((Algebra.norm ℤ a : ℤ) : ℝ) = ‖φ (a : F)‖ ^ 2 := fun a ↦ by
    have hprodC : (algebraMap ℚ ℂ) (Algebra.norm ℚ (a : F)) =
        φ (a : F) * (starRingEnd ℂ) (φ (a : F)) := by
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (a : F),
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun ψ : F →+* ℂ ↦ ψ (a : F)) _
          (fun _ ↦ rfl)]
      change ∏ ψ ∈ (Finset.univ : Finset (F →+* ℂ)), ψ (a : F) = _
      rw [huniv_emb, Finset.prod_pair hconj_ne.symm, ComplexEmbedding.conjugate_coe_eq]
    refine Complex.ofReal_injective ?_
    have hq : (algebraMap ℚ ℂ) (Algebra.norm ℚ (a : F)) = ((Algebra.norm ℤ a : ℤ) : ℂ) := by
      rw [← Algebra.coe_norm_int a]; simp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← hprodC, hq]; norm_cast
  refine ⟨φ, hmem_emb, hnorm, fun L hL ↦ ?_⟩
  have hfinL : Finite (𝓞 F ⧸ L) := Nat.finite_of_card_ne_zero (by rwa [← Submodule.cardQuot_apply])
  have hrkO : Module.finrank ℤ (𝓞 F) = 2 := by rw [RingOfIntegers.rank, hdeg]
  have hrkL : Module.finrank ℤ L = 2 := by rw [(Submodule.finiteQuotient_iff L).mp hfinL, hrkO]
  let bL : Module.Basis (Fin 2) ℤ L := (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
    (by rw [← Module.finrank_eq_card_chooseBasisIndex, hrkL, Fintype.card_fin]))
  refine ⟨bL, ?_⟩
  have hdiscrQ := L.discr_eq_cardQuot_sq_mul_discr bL (by rw [Fintype.card_fin, hrkO])
  let e : Fin 2 ≃ (F →ₐ[ℚ] ℂ) :=
    (Equiv.ofBijective (fun i : Fin 2 ↦ if i = 0 then φ else ComplexEmbedding.conjugate φ)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hconj_ne.symm],
         by rw [Fintype.card_fin, hcard_emb]⟩)).trans (RingHom.equivRatAlgHom F ℂ)
  have hdet_sq := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun i : Fin 2 ↦ algebraMap (𝓞 F) F (bL i : 𝓞 F)) e
  rw [hdiscrQ] at hdet_sq
  let u₀ : ℂ := φ ((bL 0 : L) : 𝓞 F); let u₁ : ℂ := φ ((bL 1 : L) : 𝓞 F)
  have hmat : Algebra.embeddingsMatrixReindex ℚ ℂ
      (fun i : Fin 2 ↦ algebraMap (𝓞 F) F (bL i : 𝓞 F)) e =
      Matrix.of ![![u₀, starRingEnd ℂ u₀], ![u₁, starRingEnd ℂ u₁]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Algebra.embeddingsMatrixReindex, e, u₀, u₁, RingHom.equivRatAlgHom,
        ComplexEmbedding.conjugate_coe_eq]
  have hdet_val : (Matrix.of ![![u₀, starRingEnd ℂ u₀], ![u₁, starRingEnd ℂ u₁]] :
      Matrix (Fin 2) (Fin 2) ℂ).det = -2 * Complex.I * ((starRingEnd ℂ u₀ * u₁).im : ℂ) := by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, u₀, u₁]; ring
  have hnorm_eq : (L.cardQuot : ℝ) ^ 2 * |(NumberField.discr F : ℝ)| =
      4 * |(starRingEnd ℂ u₀ * u₁).im| ^ 2 := by
    calc (L.cardQuot : ℝ) ^ 2 * |(NumberField.discr F : ℝ)|
        = ‖(algebraMap ℚ ℂ) ((L.cardQuot : ℚ) ^ 2 * (NumberField.discr F : ℚ))‖ := by
          rw [map_mul, map_pow, map_natCast, map_intCast, norm_mul, norm_pow,
            Complex.norm_natCast, Complex.norm_intCast]
      _ = 4 * |(starRingEnd ℂ u₀ * u₁).im| ^ 2 := by
          rw [hdet_sq, hmat, hdet_val, norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; ring
  refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg _)]; linarith

private lemma order_inter_ideal_cardQuot {F : Type*} [Field F] [NumberField F]
    (O : NumberFieldOrder F) {d : Ideal (𝓞 F)} (hd : d ≠ ⊥) :
    let L : Submodule ℤ (𝓞 F) := Subalgebra.toSubmodule O.toRingOfIntegers ⊓ d.restrictScalars ℤ
    L.cardQuot ≠ 0 ∧ Ideal.absNorm d ≤ L.cardQuot ∧ L.cardQuot ≤ O.index * Ideal.absNorm d ∧
      (IsCoprime d O.conductor → L.cardQuot = O.index * Ideal.absNorm d) := by
  intro L
  let H : AddSubgroup (𝓞 F) := (Subalgebra.toSubmodule O.toRingOfIntegers).toAddSubgroup
  let K : AddSubgroup (𝓞 F) := (d.restrictScalars ℤ).toAddSubgroup
  have hH : H.index = O.index := O.index_eq_addSubgroup_index.symm
  have hK : K.index = Ideal.absNorm d := (Ideal.absNorm_eq_index d).symm
  have hL : L.cardQuot = (H ⊓ K).index := rfl
  have hKne : K.index ≠ 0 := by rw [hK]; exact Ideal.absNorm_eq_zero_iff.not.mpr hd
  have hLne : L.cardQuot ≠ 0 := by
    rw [hL]; exact AddSubgroup.index_inf_ne_zero (hH ▸ O.index_ne_zero) hKne
  have hdvd : Ideal.absNorm d ∣ L.cardQuot := by
    rw [hL, AddSubgroup.index_inf, hK]; exact dvd_mul_left _ _
  refine ⟨hLne, Nat.le_of_dvd (Nat.pos_of_ne_zero hLne) hdvd,
    by rw [hL, ← hH, ← hK]; exact AddSubgroup.index_inf_le, fun hcop ↦ ?_⟩
  have hsup : K ⊔ H = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have htop : x ∈ d ⊔ O.conductor := by rw [Ideal.isCoprime_iff_sup_eq.mp hcop]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨y, hy, z, hz, rfl⟩
    exact AddSubgroup.mem_sup.mpr ⟨y, hy, z, O.conductor_le_toRingOfIntegers hz, rfl⟩
  rw [hL, AddSubgroup.index_inf, ← AddSubgroup.relIndex_sup_right K H, hsup,
    AddSubgroup.relIndex_top_right, hH, hK]

/-- Finite set of nonzero elements $\alpha \in \mathcal{O}$ (viewed in $\mathcal{O}_F$) of an order
$\mathcal{O}$ in an imaginary quadratic field $F$ satisfying $N_{F/\mathbb{Q}}(\alpha) \le B$. -/
noncomputable def orderNormFinset {F : Type*} [Field F] [NumberField F]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) (B : ℝ) : Finset (𝓞 F) := by
  classical
  have hfin : {α : 𝓞 F | α ∈ O.toRingOfIntegers ∧ α ≠ 0 ∧ (Algebra.norm ℤ α : ℝ) ≤ B}.Finite := by
    obtain ⟨φ, hmem_emb, hnorm, _⟩ := exists_imag_quad_embedding hdeg hreal
    let R := Real.sqrt (max B 0)
    refine ((Embeddings.finite_of_norm_le F ℂ R).preimage (Subtype.coe_injective.injOn)).subset
      fun α ⟨_, _, hB⟩ ↦ ⟨α.2, fun ψ ↦ ?_⟩
    have hφR : ‖φ (α : F)‖ ≤ R := by
      have hαn : ((Algebra.norm ℤ α : ℤ) : ℝ) = ‖φ (α : F)‖ ^ 2 := hnorm α
      rw [← Real.sqrt_sq (norm_nonneg _), ← hαn]
      exact Real.sqrt_le_sqrt (hB.trans (le_max_left B 0))
    rcases hmem_emb ψ with rfl | rfl
    · exact hφR
    · rwa [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  exact hfin.toFinset

/-- Membership in `NumberField.orderNormFinset`. -/
@[simp]
lemma mem_orderNormFinset_iff {F : Type*} [Field F] [NumberField F]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) (B : ℝ) (α : 𝓞 F) :
    α ∈ orderNormFinset O hdeg hreal B ↔
      α ∈ O.toRingOfIntegers ∧ α ≠ 0 ∧ (Algebra.norm ℤ α : ℝ) ≤ B := by
  unfold orderNormFinset; simp

/-- Norm density constant $c_{\mathcal{O}} = 2\pi / ([\mathcal{O}_F : \mathcal{O}]\sqrt{|d_F|})$
governing lattice-point counts in an imaginary quadratic order $\mathcal{O}$. -/
@[expose] noncomputable def orderNormDensity {F : Type*} [Field F] [NumberField F]
    (O : NumberFieldOrder F) : ℝ :=
  2 * Real.pi / ((O.index : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)|)

/-- Definitional unfolding of `NumberField.orderNormDensity`. -/
lemma orderNormDensity_def {F : Type*} [Field F] [NumberField F] (O : NumberFieldOrder F) :
    orderNormDensity O =
      2 * Real.pi / ((O.index : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)|) := rfl

/-- The norm density $c_{\mathcal{O}}$ of any number field order is strictly positive. -/
lemma orderNormDensity_pos {F : Type*} [Field F] [NumberField F] (O : NumberFieldOrder F) :
    0 < orderNormDensity O := by
  rw [orderNormDensity_def]
  have h1 : (0 : ℝ) < O.index := Nat.cast_pos.mpr (Nat.pos_of_ne_zero O.index_ne_zero)
  have h2 : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  positivity

/-- For any ideal $\mathfrak{d} \subseteq \mathcal{O}_F$, every nonzero element
$\alpha \in \mathfrak{d}$ in an imaginary quadratic field has $N(\alpha) \ge N(\mathfrak{d})$, so
the count below $B < N(\mathfrak{d})$ vanishes. -/
theorem card_order_inter_ideal_eq_zero_of_lt {F : Type*} [Field F] [NumberField F]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) {d : Ideal (𝓞 F)} [DecidablePred (· ∈ d)]
    {B : ℝ} (hB : B < Ideal.absNorm d) :
    ((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro α hα hαd
  obtain ⟨φ, _, hnorm, _⟩ := exists_imag_quad_embedding hdeg hreal
  rcases (mem_orderNormFinset_iff O hdeg hreal B α).mp hα with ⟨_, hne, hle⟩
  have hNdvd : Ideal.absNorm d ∣ (Algebra.norm ℤ α).natAbs := by
    rw [← Ideal.absNorm_span_singleton]
    exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem d).mpr hαd))
  have hNpos : (Algebra.norm ℤ α).natAbs ≠ 0 := fun h0 ↦ hne (RingOfIntegers.ext (φ.injective (by
    have hφ0 : ‖φ (α : F)‖ ^ 2 = 0 := by simpa [Int.natAbs_eq_zero.mp h0] using (hnorm α).symm
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hφ0))))
  have h1 : (Ideal.absNorm d : ℝ) ≤ ((Algebra.norm ℤ α).natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hNpos) hNdvd
  rw [Nat.cast_natAbs, Int.cast_abs,
    abs_of_nonneg ((sq_nonneg ‖φ (α : F)‖).trans_eq (hnorm α).symm)] at h1
  linarith

private lemma order_inter_ideal_disk_count {F : Type*} [Field F] [NumberField F]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) {d : Ideal (𝓞 F)} [DecidablePred (· ∈ d)]
    (hd : d ≠ ⊥) {B : ℝ} (hB : 0 ≤ B) :
    let L : Submodule ℤ (𝓞 F) := Subalgebra.toSubmodule O.toRingOfIntegers ⊓ d.restrictScalars ℤ
    let Δ := (L.cardQuot : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)| / 2
    |((((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card : ℝ) - Real.pi * B / Δ)| ≤
      (28 * Real.pi + 1) * (Real.sqrt (B / Ideal.absNorm d) + 1) := by
  classical
  intro L Δ
  obtain ⟨φ, _, hnorm, hbasis⟩ := exists_imag_quad_embedding hdeg hreal
  obtain ⟨hLne, _, _, _⟩ := order_inter_ideal_cardQuot O hd
  obtain ⟨bL, hcov⟩ := hbasis L hLne
  let w₁ : ℂ := φ ((bL 0 : L) : 𝓞 F); let w₂ : ℂ := φ ((bL 1 : L) : 𝓞 F)
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    have h1 : (0 : ℝ) < L.cardQuot := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLne)
    have h2 : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
    positivity
  obtain ⟨v₁, v₂, hlat, hdet_eq, hv₁_pos, h12, hred, _⟩ := Complex.exists_gauss_reduced_basis
    (w₁ := w₁) (w₂ := w₂) fun h ↦ hΔ_pos.ne' (by dsimp only [Δ]; rw [← hcov, h, abs_zero])
  have hΔv : |(starRingEnd ℂ v₁ * v₂).im| = Δ := hdet_eq.trans hcov
  have hv₁_ge : Real.sqrt (Ideal.absNorm d) ≤ ‖v₁‖ := by
    obtain ⟨a, b, hv₁_ab⟩ := (hlat v₁).mpr ⟨1, 0, by simp⟩
    let αL : L := a • bL 0 + b • bL 1
    have hφα : φ ((αL : 𝓞 F) : F) = v₁ := by
      simp only [αL, Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul,
        map_add, map_mul, map_intCast]; exact hv₁_ab.symm
    have hdvd : Ideal.absNorm d ∣ (Algebra.norm ℤ (αL : 𝓞 F)).natAbs := by
      rw [← Ideal.absNorm_span_singleton]
      exact map_dvd Ideal.absNorm
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem d).mpr αL.2.2))
    have hNpos : (Algebra.norm ℤ (αL : 𝓞 F)).natAbs ≠ 0 := fun h0 ↦ hv₁_pos.ne' (sq_eq_zero_iff.mp
      (by simpa [hφα, Int.natAbs_eq_zero.mp h0] using (hnorm (αL : 𝓞 F)).symm))
    have h1 : (Ideal.absNorm d : ℝ) ≤ ‖v₁‖ ^ 2 := by
      rw [← hφα, ← hnorm (αL : 𝓞 F)]
      have hle : (Ideal.absNorm d : ℝ) ≤ ((Algebra.norm ℤ (αL : 𝓞 F)).natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hNpos) hdvd
      rwa [Nat.cast_natAbs, Int.cast_abs,
        abs_of_nonneg ((sq_nonneg ‖φ ((αL : 𝓞 F) : F)‖).trans_eq (hnorm _).symm)] at hle
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
  let R := Real.sqrt B; have hR : 0 ≤ R := Real.sqrt_nonneg B
  let S : Set (ℤ × ℤ) := {p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ R}
  have hcard_eq : (S.ncard : ℝ) =
      (((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card : ℝ) + 1 := by
    let Fset := (orderNormFinset O hdeg hreal B).filter (· ∈ d)
    let f : ℤ × ℤ → ℂ := fun p ↦ (p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂
    have hf_inj : Function.Injective f := fun p q hpq ↦ by
      have hsub : ((p.1 - q.1 : ℤ) : ℂ) * v₁ + ((p.2 - q.2 : ℤ) : ℂ) * v₂ = 0 := by
        dsimp only [f] at hpq; push_cast; linear_combination hpq
      have him1 :
          (starRingEnd ℂ v₁ * (((p.1 - q.1 : ℤ) : ℂ) * v₁ + ((p.2 - q.2 : ℤ) : ℂ) * v₂)).im =
          ((p.2 - q.2 : ℤ) : ℝ) * (starRingEnd ℂ v₁ * v₂).im := by
        simp [mul_add, Complex.mul_im, Complex.mul_re]; ring
      have him2 :
          (starRingEnd ℂ v₂ * (((p.1 - q.1 : ℤ) : ℂ) * v₁ + ((p.2 - q.2 : ℤ) : ℂ) * v₂)).im =
          -(((p.1 - q.1 : ℤ) : ℝ) * (starRingEnd ℂ v₁ * v₂).im) := by
        simp [mul_add, Complex.mul_im, Complex.mul_re]; ring
      rw [hsub, mul_zero, Complex.zero_im] at him1 him2
      have hne : (starRingEnd ℂ v₁ * v₂).im ≠ 0 := fun h ↦ hΔ_pos.ne' (by rw [← hΔv, h, abs_zero])
      exact Prod.ext (sub_eq_zero.mp (by
          exact_mod_cast (mul_eq_zero.mp (neg_eq_zero.mp him2.symm)).resolve_right hne))
        (sub_eq_zero.mp (by exact_mod_cast (mul_eq_zero.mp him1.symm).resolve_right hne))
    let Tset : Finset ℂ := insert 0 (Fset.image fun α : 𝓞 F ↦ φ (α : F))
    have h0_notMem : (0 : ℂ) ∉ Fset.image (fun α : 𝓞 F ↦ φ (α : F)) := by
      simp only [Finset.mem_image, Fset, Finset.mem_filter, mem_orderNormFinset_iff]
      rintro ⟨α, ⟨⟨_, hne, _⟩, _⟩, h0⟩
      exact hne (RingOfIntegers.ext (φ.injective (by simpa using h0)))
    have hT_card : Tset.card = Fset.card + 1 := by
      rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_image_of_injective _
        (fun x y hxy ↦ RingOfIntegers.ext (φ.injective hxy))]
    have himg : f '' S = (Tset : Set ℂ) := by
      ext z; simp only [Set.mem_image, S, Set.mem_ofPred_eq, Tset, Finset.coe_insert,
        Set.mem_insert_iff, Finset.coe_image, Fset, Finset.coe_filter, mem_orderNormFinset_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        obtain ⟨c, e, hce⟩ := (hlat (f (a, b))).mpr ⟨a, b, rfl⟩
        let αL : L := c • bL 0 + e • bL 1
        have hφα : φ ((αL : 𝓞 F) : F) = f (a, b) := by
          simp only [αL, Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul,
            map_add, map_mul, map_intCast]; exact hce.symm
        by_cases hz : f (a, b) = 0
        · exact Or.inl hz
        · refine Or.inr ⟨(αL : 𝓞 F), ⟨⟨αL.2.1, fun h0 ↦ hz (by simp [← hφα, h0]), ?_⟩, αL.2.2⟩, hφα⟩
          rw [hnorm, hφα]; exact (pow_le_pow_left₀ (norm_nonneg _) hab 2).trans_eq (Real.sq_sqrt hB)
      · rintro (rfl | ⟨α, ⟨⟨hαO, _, hαB⟩, hαd⟩, rfl⟩)
        · exact ⟨(0, 0), by simp [hR], by simp [f]⟩
        · let αL : L := ⟨α, hαO, hαd⟩
          have hφw : φ (α : F) = (bL.repr αL 0 : ℂ) * w₁ + (bL.repr αL 1 : ℂ) * w₂ := by
            have h1 : α = bL.repr αL 0 • (bL 0 : 𝓞 F) + bL.repr αL 1 • (bL 1 : 𝓞 F) := by
              have hval := congrArg (Subtype.val : L → 𝓞 F) (bL.sum_repr αL).symm
              rwa [Fin.sum_univ_two] at hval
            rw [h1]; simp [zsmul_eq_mul, w₁, w₂]
          obtain ⟨a, b, hab⟩ := (hlat (φ (α : F))).mp ⟨bL.repr αL 0, bL.repr αL 1, hφw⟩
          refine ⟨(a, b), ?_, hab.symm⟩
          rw [← hab, ← Real.sqrt_sq (norm_nonneg _), ← hnorm α]; exact Real.sqrt_le_sqrt hαB
    rw [← Set.ncard_image_of_injective S hf_inj, himg, Set.ncard_coe_finset, hT_card]
    push_cast; ring
  have hgauss := Complex.abs_ncard_lattice_closedBall_sub_le hv₁_pos h12 hred hR
  dsimp only at hgauss; rw [hΔv, Real.sq_sqrt hB, hcard_eq] at hgauss
  have hNd_pos : (0 : ℝ) < Ideal.absNorm d :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd))
  have hR_div : R / ‖v₁‖ ≤ Real.sqrt (B / Ideal.absNorm d) := by
    rw [Real.sqrt_div hB]; exact div_le_div_of_nonneg_left hR (Real.sqrt_pos.mpr hNd_pos) hv₁_ge
  set X := (((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card : ℝ) - Real.pi * B / Δ
  have htri := abs_sub_le X (X + 1) 0
  rw [show X - (X + 1) = -1 by ring, sub_zero, sub_zero, abs_neg, abs_one,
    show X + 1 = (((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card : ℝ) + 1 -
      Real.pi * B / Δ by ring] at htri
  nlinarith [Real.pi_pos, Real.sqrt_nonneg (B / Ideal.absNorm d)]

/-- **Uniform upper bound for lattice points in ideals of an imaginary quadratic order** (with NO
$+ 1$ error term): `#(A_O(B) ∩ d) ≤ C_O * B / N(d)` for every nonzero ideal `d` and `B ≥ 0`. -/
theorem card_order_inter_ideal_le_bound {F : Type*} [Field F] [NumberField F]
    [∀ I : Ideal (𝓞 F), DecidablePred (· ∈ I)]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) :
    ∃ C > (0 : ℝ), ∀ (d : Ideal (𝓞 F)), d ≠ ⊥ → ∀ {B : ℝ}, 0 ≤ B →
      (((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card : ℝ) ≤
        C * B / Ideal.absNorm d := by
  have hd_pos : (0 : ℝ) < Real.sqrt |(NumberField.discr F : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))
  let C : ℝ := 2 * Real.pi / Real.sqrt |(NumberField.discr F : ℝ)| + 2 * (28 * Real.pi + 1)
  refine ⟨C, by positivity, fun d hd {B} hB ↦ ?_⟩
  have hNd_pos : (0 : ℝ) < Ideal.absNorm d :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd))
  by_cases hlt : B < Ideal.absNorm d
  · rw [card_order_inter_ideal_eq_zero_of_lt O hdeg hreal hlt, Nat.cast_zero]; positivity
  · have hq1 : 1 ≤ B / Ideal.absNorm d := (one_le_div hNd_pos).mpr (le_of_not_gt hlt)
    have hsq_le : Real.sqrt (B / Ideal.absNorm d) ≤ B / Ideal.absNorm d := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    obtain ⟨_, hNd_le, _, _⟩ := order_inter_ideal_cardQuot O hd
    let L : Submodule ℤ (𝓞 F) := Subalgebra.toSubmodule O.toRingOfIntegers ⊓ d.restrictScalars ℤ
    let Δ := (L.cardQuot : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)| / 2
    have hmain_le : Real.pi * B / Δ ≤
        (2 * Real.pi / Real.sqrt |(NumberField.discr F : ℝ)|) * (B / Ideal.absNorm d) := by
      dsimp only [Δ]
      have hLge : (Ideal.absNorm d : ℝ) ≤ L.cardQuot := by exact_mod_cast hNd_le
      rw [show Real.pi * B / ((L.cardQuot : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)| / 2) =
        (2 * Real.pi / Real.sqrt |(NumberField.discr F : ℝ)|) * (B / L.cardQuot) by field_simp]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB hNd_pos hLge) (by positivity)
    have herr : (((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card : ℝ) - Real.pi * B / Δ ≤
        (28 * Real.pi + 1) * (Real.sqrt (B / Ideal.absNorm d) + 1) :=
      (abs_le.mp (order_inter_ideal_disk_count O hdeg hreal hd hB)).2
    rw [show C * B / Ideal.absNorm d = C * (B / Ideal.absNorm d) by ring]; dsimp only [C]
    nlinarith [Real.pi_pos]

/-- **Uniform asymptotic for lattice points in ideals coprime to the conductor** of an imaginary
quadratic order $\mathcal{O}$:
$|#(A_{\mathcal{O}}(B) \cap \mathfrak{d}) - c_{\mathcal{O}} B / N(\mathfrak{d})|
  \le C_{\mathcal{O}} (\sqrt{B / N(\mathfrak{d})} + 1)$. -/
theorem abs_card_order_inter_ideal_sub_le {F : Type*} [Field F] [NumberField F]
    [∀ I : Ideal (𝓞 F), DecidablePred (· ∈ I)]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) :
    ∃ C > (0 : ℝ), ∀ (d : Ideal (𝓞 F)), d ≠ ⊥ → IsCoprime d O.conductor → ∀ {B : ℝ}, 0 ≤ B →
      |(((orderNormFinset O hdeg hreal B).filter (· ∈ d)).card : ℝ) -
          orderNormDensity O * B / Ideal.absNorm d| ≤
        C * (Real.sqrt (B / Ideal.absNorm d) + 1) := by
  refine ⟨28 * Real.pi + 1, by positivity, fun d hd hcop {B} hB ↦ ?_⟩
  obtain ⟨_, _, _, hEq⟩ := order_inter_ideal_cardQuot O hd
  have hmain : Real.pi * B /
      (((Subalgebra.toSubmodule O.toRingOfIntegers ⊓ d.restrictScalars ℤ).cardQuot : ℝ) *
        Real.sqrt |(NumberField.discr F : ℝ)| / 2) =
      orderNormDensity O * B / Ideal.absNorm d := by
    rw [hEq hcop, Nat.cast_mul, orderNormDensity_def]
    have h1 : (O.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr O.index_ne_zero
    have h2 : (Ideal.absNorm d : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hd)
    have h3 : Real.sqrt |(NumberField.discr F : ℝ)| ≠ 0 :=
      (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
    field_simp
  simpa [hmain] using order_inter_ideal_disk_count O hdeg hreal hd hB

end ImaginaryQuadraticOrders

/-! ### Part 3: Squarefree Ideal Count and Complete Imaginary Quadratic Order Selberg Sieve -/

section OrderSelbergSieve

open scoped nonZeroDivisors

/-- **Linear-logarithmic upper bound on squarefree prime-ideal products of norm $\le z$** in any
number field $F$. -/
theorem card_squarefree_normProd_le (F : Type*) [Field F] [NumberField F] :
    ∃ C > (0 : ℝ), ∀ (Q : Finset (HeightOneSpectrum (𝓞 F))) {z : ℝ}, 1 ≤ z →
      ((Q.powerset.filter fun T ↦ (normProd T : ℝ) ≤ z).card : ℝ) ≤
        C * z * (Real.log z + 1) := by
  obtain ⟨b⟩ := TauCeti.idealCount_linearBounds F
  refine ⟨max b.upper 1, by positivity, fun Q {z} hz ↦ ?_⟩
  have hinj : ((Q.powerset.filter fun T ↦ (normProd T : ℝ) ≤ z).card : ℝ) ≤
      ((TauCeti.idealsLE F z).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn
      (fun T ↦ (⟨idealProd T, mem_nonZeroDivisors_iff_ne_zero.mpr (idealProd_ne_bot T)⟩ :
        (Ideal (𝓞 F))⁰))
      (fun T hT ↦ (TauCeti.mem_normLE _).mpr (by
        simpa [absNorm_idealProd] using (Finset.mem_filter.mp hT).2))
      (fun S _ T _ hST ↦ idealProd_injective (congrArg Subtype.val hST))
  have hlin : ((TauCeti.idealsLE F z).card : ℝ) ≤ b.upper * z := by
    rw [← Nat.card_eq_finsetCard (TauCeti.idealsLE F z)]
    simpa [TauCeti.idealsLE] using b.card_le z hz
  calc ((Q.powerset.filter fun T ↦ (normProd T : ℝ) ≤ z).card : ℝ)
      ≤ max b.upper 1 * z * 1 := by
        rw [mul_one]
        exact hinj.trans (hlin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    _ ≤ max b.upper 1 * z * (Real.log z + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg hz]) (by positivity)

/-- **Complete Imaginary Quadratic Order Selberg Upper-Bound Sieve.** For an order $\mathcal{O}$ in
an imaginary quadratic field $F$, every finite set $Q$ of prime ideals coprime to
$\mathfrak{f}_{\mathcal{O}}$, $B \ge 2$, and $z \ge 1$, the sifted count is bounded by
$c_{\mathcal{O}} B / V(Q, N^{-1}, z) + C'_{\mathcal{O}} z^2 (\log z + 1)^2 (\sqrt{B} + 1)$. -/
theorem order_sifted_card_le {F : Type*} [Field F] [NumberField F]
    [∀ I : Ideal (𝓞 F), DecidablePred (· ∈ I)]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) :
    ∃ C > (0 : ℝ), ∀ (Q : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ p ∈ Q, IsCoprime p.asIdeal O.conductor) → ∀ {B z : ℝ}, 2 ≤ B → 1 ≤ z →
        (((orderNormFinset O hdeg hreal B).filter fun α ↦ ∀ p ∈ Q, α ∉ p.asIdeal).card : ℝ) ≤
          (orderNormDensity O * B) /
              idealSelbergDenom Q (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) z +
            C * z ^ 2 * (Real.log z + 1) ^ 2 * (Real.sqrt B + 1) := by
  let _ : DecidableEq (HeightOneSpectrum (𝓞 F)) := Classical.decEq _
  obtain ⟨C₁, hC₁, hasymp⟩ := abs_card_order_inter_ideal_sub_le O hdeg hreal
  obtain ⟨C₂, hC₂, hsqf⟩ := card_squarefree_normProd_le F
  refine ⟨C₁ * C₂ ^ 2, by positivity, fun Q hQcop {B z} hB hz ↦ ?_⟩
  let A := orderNormFinset O hdeg hreal B
  let ν : HeightOneSpectrum (𝓞 F) → ℝ := fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹
  have hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1 := fun p _ ↦ by
    have h2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
    exact ⟨by positivity, inv_lt_one_iff₀.mpr (Or.inr (by linarith))⟩
  have hsieve := idealSelberg_upper_bound_ideal A (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    Q (fun I α ↦ α ∈ I) (fun T α _ ↦ mem_idealProd_iff T α) hν hz (orderNormDensity O * B)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsieve
  refine hsieve.trans (add_le_add_right ?_ _)
  let D := Q.powerset.filter fun T ↦ (normProd T : ℝ) ≤ z
  have herr_term : ∀ T₁ ∈ D, ∀ T₂ ∈ D,
      |(((A.filter fun a ↦ a ∈ idealProd (T₁ ∪ T₂)).card : ℝ) -
          nuProd ν (T₁ ∪ T₂) * (orderNormDensity O * B))| ≤ C₁ * (Real.sqrt B + 1) := by
    intro T₁ hT₁ T₂ hT₂; let U := T₁ ∪ T₂
    have hUQ : U ⊆ Q := Finset.union_subset
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1)
    have hcopU : IsCoprime (idealProd U) O.conductor := by
      rw [idealProd_def]; exact IsCoprime.prod_left fun p hp ↦ hQcop p (hUQ hp)
    rw [show nuProd ν U * (orderNormDensity O * B) =
        orderNormDensity O * B / Ideal.absNorm (idealProd U) by
      dsimp only [ν]; rw [absNorm_idealProd, nuProd_def, normProd_def, Nat.cast_prod,
        Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]]
    refine (hasymp (idealProd U) (idealProd_ne_bot U) hcopU (by linarith)).trans ?_
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm (idealProd U) := by
      rw [absNorm_idealProd]; exact_mod_cast one_le_normProd U
    nlinarith [Real.sqrt_le_sqrt (div_le_self (by linarith : 0 ≤ B) hN1)]
  calc ∑ T₁ ∈ D, ∑ T₂ ∈ D,
        |(((A.filter fun a ↦ a ∈ idealProd (T₁ ∪ T₂)).card : ℝ) -
            nuProd ν (T₁ ∪ T₂) * (orderNormDensity O * B))|
      ≤ ∑ _T₁ ∈ D, ∑ _T₂ ∈ D, C₁ * (Real.sqrt B + 1) :=
        Finset.sum_le_sum fun T₁ hT₁ ↦ Finset.sum_le_sum fun T₂ hT₂ ↦ herr_term T₁ hT₁ T₂ hT₂
    _ = (D.card : ℝ) ^ 2 * (C₁ * (Real.sqrt B + 1)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C₂ * z * (Real.log z + 1)) ^ 2 * (C₁ * (Real.sqrt B + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hsqf Q hz) 2)
          (by positivity)
    _ = C₁ * C₂ ^ 2 * z ^ 2 * (Real.log z + 1) ^ 2 * (Real.sqrt B + 1) := by ring

/-- **Ready-to-use $z = B^{1/6}$ Selberg sieve corollary** for imaginary quadratic orders: if
$k \ge 2$, $y \ge 1$, $y^k \le B^{1/6}$, and $5 \sum_{p \in Q,\, N(p) \le y} (N(p) - 1)^{-1} \le k$,
then the sifted count is bounded by
$C_{\mathcal{O}} (B \exp(-\sum_{p \in Q,\, N(p) \le y} N(p)^{-1}) + B^{5/6} (\log B + 1)^2)$. -/
theorem order_sifted_card_le_exp_add_rpow {F : Type*} [Field F] [NumberField F]
    [∀ I : Ideal (𝓞 F), DecidablePred (· ∈ I)]
    (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
    (hreal : InfinitePlace.nrRealPlaces F = 0) :
    ∃ C > (0 : ℝ), ∀ (Q : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ p ∈ Q, IsCoprime p.asIdeal O.conductor) →
      ∀ {B y : ℝ} {k : ℕ}, 2 ≤ B → 2 ≤ k → 1 ≤ y → y ^ k ≤ B ^ (1 / 6 : ℝ) →
        5 * ∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y,
            ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹ ≤ k →
        (((orderNormFinset O hdeg hreal B).filter fun α ↦ ∀ p ∈ Q, α ∉ p.asIdeal).card : ℝ) ≤
          C * (B * Real.exp (-∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y,
              (Ideal.absNorm p.asIdeal : ℝ)⁻¹) +
            B ^ (5 / 6 : ℝ) * (Real.log B + 1) ^ 2) := by
  obtain ⟨C₁, hC₁, hsift⟩ := order_sifted_card_le O hdeg hreal
  let C := max (2 * orderNormDensity O) (2 * C₁)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun Q hQcop {B y k} hB hk hy hyk hM ↦ ?_⟩
  let z := B ^ (1 / 6 : ℝ); have hB0 : 0 ≤ B := by linarith
  have hz1 : 1 ≤ z := Real.one_le_rpow (by linarith) (by norm_num)
  have hbase := hsift Q hQcop hB hz1
  have hdenom := idealSelbergDenom_ge_half_exp Q hk hy hyk hM
  let S := ∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹
  have hmain : (orderNormDensity O * B) /
      idealSelbergDenom Q (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) z ≤
      (2 * orderNormDensity O) * (B * Real.exp (-S)) := by
    have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.exp S := by positivity
    calc (orderNormDensity O * B) / idealSelbergDenom Q (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) z
        ≤ (orderNormDensity O * B) / ((1 / 2 : ℝ) * Real.exp S) :=
          div_le_div_of_nonneg_left (mul_nonneg (orderNormDensity_pos O).le hB0) hhalf_pos hdenom
      _ = (2 * orderNormDensity O) * (B * Real.exp (-S)) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos S).ne']
  have hlogz : Real.log z + 1 ≤ Real.log B + 1 := by
    rw [Real.log_rpow (by linarith : 0 < B)]; linarith [Real.log_nonneg (show 1 ≤ B by linarith)]
  have hz2_sqrt : z ^ 2 * (Real.sqrt B + 1) ≤ 2 * B ^ (5 / 6 : ℝ) := by
    have hz2 : z ^ 2 = B ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hB0]; norm_num
    have hmul : B ^ (1 / 3 : ℝ) * B ^ (1 / 2 : ℝ) = B ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add (by linarith : 0 < B)]; norm_num
    rw [hz2, Real.sqrt_eq_rpow B]
    exact (mul_le_mul_of_nonneg_left
      (by linarith [Real.one_le_rpow (show 1 ≤ B by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)] :
        B ^ (1 / 2 : ℝ) + 1 ≤ 2 * B ^ (1 / 2 : ℝ))
      (by positivity)).trans_eq (by rw [← mul_left_comm, hmul])
  have herr : C₁ * z ^ 2 * (Real.log z + 1) ^ 2 * (Real.sqrt B + 1) ≤
      (2 * C₁) * (B ^ (5 / 6 : ℝ) * (Real.log B + 1) ^ 2) := by
    have hlog_sq : (Real.log z + 1) ^ 2 ≤ (Real.log B + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hz1]) hlogz 2
    calc C₁ * z ^ 2 * (Real.log z + 1) ^ 2 * (Real.sqrt B + 1)
        = C₁ * (z ^ 2 * (Real.sqrt B + 1)) * (Real.log z + 1) ^ 2 := by ring
      _ ≤ C₁ * (2 * B ^ (5 / 6 : ℝ)) * (Real.log B + 1) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz2_sqrt hC₁.le) hlog_sq
            (sq_nonneg _) (by positivity)
      _ = (2 * C₁) * (B ^ (5 / 6 : ℝ) * (Real.log B + 1) ^ 2) := by ring
  linarith [mul_le_mul_of_nonneg_right (le_max_left (2 * orderNormDensity O) (2 * C₁))
      (by positivity : 0 ≤ B * Real.exp (-S)),
    mul_le_mul_of_nonneg_right (le_max_right (2 * orderNormDensity O) (2 * C₁))
      (by positivity : 0 ≤ B ^ (5 / 6 : ℝ) * (Real.log B + 1) ^ 2)]

/-! ### Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for `Complex.exists_gauss_reduced_basis` and
`Complex.abs_ncard_lattice_closedBall_sub_le` on the Gaussian integer lattice $\mathbb{Z}[i]$. -/
lemma gauss_lattice_nonvacuity :
    ∃ v₁ v₂ : ℂ, 0 < ‖v₁‖ ∧ ‖v₁‖ ≤ ‖v₂‖ ∧
      |(v₁ * starRingEnd ℂ v₂).re| ≤ (1 / 2 : ℝ) * ‖v₁‖ ^ 2 ∧
      |(starRingEnd ℂ v₁ * v₂).im| = 1 ∧
      |(({p : ℤ × ℤ | ‖(p.1 : ℂ) * v₁ + (p.2 : ℂ) * v₂‖ ≤ 1}).ncard : ℝ) - Real.pi| ≤
        56 * Real.pi := by
  obtain ⟨v₁, v₂, hlat, hdet, hv₁, h12, hred, _⟩ :=
    Complex.exists_gauss_reduced_basis (w₁ := 1) (w₂ := Complex.I) (by simp)
  have hdet1 : |(starRingEnd ℂ v₁ * v₂).im| = 1 := by simpa using hdet
  have hv₁_ge : 1 ≤ ‖v₁‖ := by
    obtain ⟨a, b, hab⟩ := (hlat v₁).mpr ⟨1, 0, by simp⟩
    have hne : (a, b) ≠ (0, 0) := fun h ↦
      hv₁.ne' (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [hab])
    have hsq : 1 ≤ ‖v₁‖ ^ 2 := by
      rw [hab, ← Complex.normSq_eq_norm_sq, show Complex.normSq ((a : ℂ) * 1 + (b : ℂ) * Complex.I)
        = (a ^ 2 + b ^ 2 : ℤ) by simp [Complex.normSq_apply]; ring]
      exact_mod_cast (show (1 : ℤ) ≤ a ^ 2 + b ^ 2 by
        by_cases ha : a = 0
        · nlinarith [Int.one_le_abs (fun hb ↦ hne (Prod.ext ha hb)), sq_abs b]
        · nlinarith [Int.one_le_abs ha, sq_abs a, sq_nonneg b])
    exact Real.sqrt_one.symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hv₁.le))
  refine ⟨v₁, v₂, hv₁, h12, hred, hdet1, ?_⟩
  have hbd := Complex.abs_ncard_lattice_closedBall_sub_le hv₁ h12 hred zero_le_one
  dsimp only at hbd; rw [hdet1, one_pow, mul_one, div_one] at hbd
  nlinarith [div_le_one_of_le₀ hv₁_ge hv₁.le, Real.pi_pos]

/-- Concrete non-vacuity witness for `NumberField.orderNormFinset`,
`NumberField.orderNormDensity`, and `NumberField.order_sifted_card_le` on the maximal order of
the Gaussian rationals $\mathbb{Q}(i) = \mathbb{Q}(\zeta_4)$. -/
lemma imagQuad_order_sieve_nonvacuity :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : ∀ I : Ideal (𝓞 F), DecidablePred (· ∈ I))
      (O : NumberFieldOrder F) (hdeg : Module.finrank ℚ F = 2)
      (hreal : InfinitePlace.nrRealPlaces F = 0),
      (orderNormFinset O hdeg hreal 2).Nonempty ∧ 0 < orderNormDensity O ∧
      ∃ C > (0 : ℝ),
        (((orderNormFinset O hdeg hreal 2).filter
            fun α ↦ ∀ p ∈ (∅ : Finset (HeightOneSpectrum (𝓞 F))), α ∉ p.asIdeal).card : ℝ) ≤
          (orderNormDensity O * 2) /
              idealSelbergDenom (∅ : Finset (HeightOneSpectrum (𝓞 F)))
                (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) 1 +
            C * (1 : ℝ) ^ 2 * (Real.log 1 + 1) ^ 2 * (Real.sqrt 2 + 1) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hdeg : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 4) (K := ℚ) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide))]; decide
  have : IsTotallyComplex (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isTotallyComplex (CyclotomicField 4 ℚ) (n := 4) (by decide)
  have hreal : InfinitePlace.nrRealPlaces (CyclotomicField 4 ℚ) = 0 :=
    IsTotallyComplex.nrRealPlaces_eq_zero (CyclotomicField 4 ℚ)
  let O := maximalNumberFieldOrder (CyclotomicField 4 ℚ)
  let _ : ∀ I : Ideal (𝓞 (CyclotomicField 4 ℚ)), DecidablePred (· ∈ I) :=
    fun _ ↦ Classical.decPred _
  obtain ⟨C, hC, hsift⟩ := order_sifted_card_le O hdeg hreal
  refine ⟨CyclotomicField 4 ℚ, inferInstance, inferInstance, fun _ ↦ Classical.decPred _, O,
    hdeg, hreal, ⟨1, ?_⟩, orderNormDensity_pos O, C, hC, hsift ∅ (by simp) le_rfl le_rfl⟩
  rw [mem_orderNormFinset_iff]; refine ⟨O.toRingOfIntegers.one_mem, one_ne_zero, ?_⟩
  rw [map_one]; norm_num

end OrderSelbergSieve

end NumberField
