module

public import PaperLib.NumberTheory.DiophantineApproximation.HeightLogForm
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentInterpolationDet
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.Height.SInteger
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.DiophantineApproximation.BakerDavenportLattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Siegel Identities, Dirichlet Unit Bounds, and Effective Thue–Mahler Reduction

This module develops the structural bridge from binary Thue and Thue–Mahler Diophantine
equations to linear forms in logarithms, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Canonical Siegel three-root identities and archimedean closeness bounds**: exact algebraic
   Siegel identities (`siegel_three_root_identity`, `siegel_unit_equation`) and quantitative upper
   bounds on the archimedean deviation of Siegel ratios from `1`.
2. **Effective linear-form interface, Dirichlet unit-lattice coordinate bounds, and general
   Thue / Thue–Mahler `S`-unit reductions**: the `HasEffectiveLogFormBound` interface (with an
   unconditional instantiation via Laurent's two-logarithm theorem), operator-norm unit exponent
   bounds from `NumberField.Units.basisOfIsMaxRank`, general closed-form exponent and height
   reductions, and canonical `S`-unit ideal-support theorems for monic Thue–Mahler forms.
3. **Unconditional rank-one / two-logarithm effective Siegel exponent bound**: combining
   `laurent_one_log_and_pi_I` and `pethoDeWeger_sq_log` for an explicit closed-form bound.

## References

* A. Baker, *Contributions to the theory of diophantine equations I. On the representation of
  integers by binary forms*, Philos. Trans. Roy. Soc. London Ser. A **263** (1968), 173–191,
  doi:10.1098/rsta.1968.0010.
* T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge Tracts in
  Mathematics **87**, Cambridge University Press, 1986, doi:10.1017/cbo9780511566042.
* K. Győry and K. Yu, *Bounds for the solutions of $S$-unit equations and decomposable form
  equations*, Acta Arith. **123** (2006), 9–41, doi:10.4064/aa123-1-2.
* M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith.
  **133** (2008), 325–348, doi:10.4064/aa133-4-3.
* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge Studies in
  Advanced Mathematics **146**, Cambridge University Press, 2015,
  doi:10.1017/cbo9781316160749.
-/

public section

namespace PaperLib.NumberField.BakerThueMahler

/-! ### 1. Canonical Siegel Three-Root Identity and Archimedean Closeness Bounds -/

section SiegelIdentity

/-- Siegel's canonical three-root linear identity over any commutative ring. -/
theorem siegel_three_root_identity {R : Type*} [CommRing R] (α₁ α₂ α₃ x y : R) :
    (α₂ - α₃) * (x - α₁ * y) + (α₃ - α₁) * (x - α₂ * y) + (α₁ - α₂) * (x - α₃ * y) = 0 := by
  ring

/-- Siegel's unit-equation form of the three-root identity over a field. -/
theorem siegel_unit_equation {K : Type*} [Field K] {α₁ α₂ α₃ x y : K}
    (h12 : α₂ ≠ α₁) (h3 : x - α₃ * y ≠ 0) :
    ((α₂ - α₃) * (x - α₁ * y)) / ((α₂ - α₁) * (x - α₃ * y)) +
      ((α₃ - α₁) * (x - α₂ * y)) / ((α₂ - α₁) * (x - α₃ * y)) = 1 := by
  rw [← add_div, div_eq_one_iff_eq (mul_ne_zero (sub_ne_zero.mpr h12) h3)]; ring

/-- Archimedean separation lower bound relative to a minimal linear factor `x - α i₀ * y`. -/
theorem siegel_archimedean_factor_lower_bound {K : Type*} [Field K] (σ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) (x y : ℤ) {i₀ : Fin n}
    (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖) (j : Fin n) :
    (1 / 2 : ℝ) * ‖σ (α i₀) - σ (α j)‖ * |(y : ℝ)| ≤ ‖σ ((x : K) - α j * (y : K))‖ := by
  have hdiff : (σ (α i₀) - σ (α j)) * (y : ℂ) =
      σ ((x : K) - α j * (y : K)) - σ ((x : K) - α i₀ * (y : K)) := by
    simp only [map_sub, map_mul, map_intCast]; ring
  have hnorm_eq : ‖σ (α i₀) - σ (α j)‖ * |(y : ℝ)| =
      ‖σ ((x : K) - α j * (y : K)) - σ ((x : K) - α i₀ * (y : K))‖ := by
    rw [← hdiff, norm_mul, Complex.norm_intCast]
  linarith [norm_sub_le (σ ((x : K) - α j * (y : K))) (σ ((x : K) - α i₀ * (y : K))), hmin j]

/-- Archimedean upper bound on the minimal linear factor `x - α i₀ * y` of a binary form
`a₀ * ∏ i, (x - α i * y) = F_val`. -/
theorem siegel_smallest_factor_upper_bound {K : Type*} [Field K] (σ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) (a₀ F_val : K) (x y : ℤ)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = F_val)
    {i₀ : Fin n} (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖)
    (ha₀ : a₀ ≠ 0) (hinj : Function.Injective α) (hy : y ≠ 0) :
    ‖σ ((x : K) - α i₀ * (y : K))‖ ≤
      (2 : ℝ) ^ (n - 1) * ‖σ F_val‖ /
        (‖σ a₀‖ * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ (n - 1)) := by
  have hnorm_fac : ‖σ a₀‖ * (‖σ ((x : K) - α i₀ * (y : K))‖ *
      ∏ i ∈ Finset.univ.erase i₀, ‖σ ((x : K) - α i * (y : K))‖) = ‖σ F_val‖ := by
    have h1 := congrArg (fun t : K ↦ ‖σ t‖) hfac
    simp only [map_mul, map_prod, norm_mul, norm_prod] at h1
    rwa [Finset.mul_prod_erase Finset.univ (fun i ↦ ‖σ ((x : K) - α i * (y : K))‖)
      (Finset.mem_univ i₀)]
  have hprod_lb : (1 / 2 : ℝ) ^ (n - 1) * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) *
      |(y : ℝ)| ^ (n - 1) ≤ ∏ i ∈ Finset.univ.erase i₀, ‖σ ((x : K) - α i * (y : K))‖ := by
    rw [show (1 / 2 : ℝ) ^ (n - 1) * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) *
        |(y : ℝ)| ^ (n - 1) =
        ∏ i ∈ Finset.univ.erase i₀, ((1 / 2 : ℝ) * ‖σ (α i₀) - σ (α i)‖ * |(y : ℝ)|) by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      siegel_archimedean_factor_lower_bound σ α x y hmin i
  have ha₀_pos : 0 < ‖σ a₀‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha₀)
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy)
  have hsep_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖ :=
    Finset.prod_pos fun i hi ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      (Finset.ne_of_mem_erase hi) (hinj (σ.injective h.symm)))
  rw [le_div_iff₀ (mul_pos (mul_pos ha₀_pos hsep_pos) (pow_pos hy_pos _))]
  have hmul : ‖σ ((x : K) - α i₀ * (y : K))‖ *
      (‖σ a₀‖ * ((1 / 2 : ℝ) ^ (n - 1) * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) *
        |(y : ℝ)| ^ (n - 1))) ≤ ‖σ F_val‖ := by
    calc _ ≤ ‖σ ((x : K) - α i₀ * (y : K))‖ *
            (‖σ a₀‖ * ∏ i ∈ Finset.univ.erase i₀, ‖σ ((x : K) - α i * (y : K))‖) := by gcongr
      _ = ‖σ a₀‖ * (‖σ ((x : K) - α i₀ * (y : K))‖ *
            ∏ i ∈ Finset.univ.erase i₀, ‖σ ((x : K) - α i * (y : K))‖) := by ring
      _ = ‖σ F_val‖ := hnorm_fac
  have h2pow : (2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
  have hscaled := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) by positivity)
  linarith [show ‖σ ((x : K) - α i₀ * (y : K))‖ *
      (‖σ a₀‖ * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ (n - 1)) =
      (2 : ℝ) ^ (n - 1) * (‖σ ((x : K) - α i₀ * (y : K))‖ * (‖σ a₀‖ * ((1 / 2 : ℝ) ^ (n - 1) *
        (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ (n - 1)))) by
    linear_combination -(‖σ ((x : K) - α i₀ * (y : K))‖ * ‖σ a₀‖ *
      (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ (n - 1)) * h2pow]

/-- Quantitative archimedean proximity bound for the Siegel ratio associated to two non-minimal
roots `α j, α k` relative to the closest root `α i₀`. -/
theorem siegel_ratio_sub_one_le {K : Type*} [Field K] (σ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) (a₀ F_val : K) (x y : ℤ)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = F_val)
    {i₀ j k : Fin n}
    (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖)
    (hji : j ≠ i₀) (hki : k ≠ i₀) (ha₀ : a₀ ≠ 0) (hinj : Function.Injective α) (hy : y ≠ 0) :
    ‖((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
        ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))) - 1‖ ≤
      (2 : ℝ) ^ n * ‖σ (α j) - σ (α k)‖ * ‖σ F_val‖ /
        (‖σ a₀‖ * ‖σ (α j) - σ (α i₀)‖ * ‖σ (α i₀) - σ (α k)‖ *
          (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ n) := by
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy)
  have hji_ne : σ (α j) - σ (α i₀) ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hinj (σ.injective h))
  have hik_ne : σ (α i₀) - σ (α k) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hki (hinj (σ.injective h.symm))
  have hfk_lb := siegel_archimedean_factor_lower_bound σ α x y hmin k
  have hfk_pos : 0 < ‖σ ((x : K) - α k * (y : K))‖ :=
    lt_of_lt_of_le (by have := norm_pos_iff.mpr hik_ne; positivity) hfk_lb
  have halg : ((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
      ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))) - 1 =
      -((σ (α j) - σ (α k)) * σ ((x : K) - α i₀ * (y : K))) /
        ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))) := by
    rw [div_sub_one (mul_ne_zero hji_ne (norm_pos_iff.mp hfk_pos))]
    congr 1; simp only [map_sub, map_mul, map_intCast]; ring
  rw [halg, norm_div, norm_neg, norm_mul, norm_mul]
  have hsmall := siegel_smallest_factor_upper_bound σ α a₀ F_val x y hfac hmin ha₀ hinj hy
  have ha₀_pos : 0 < ‖σ a₀‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha₀)
  have hji_pos : 0 < ‖σ (α j) - σ (α i₀)‖ := norm_pos_iff.mpr hji_ne
  have hik_pos : 0 < ‖σ (α i₀) - σ (α k)‖ := norm_pos_iff.mpr hik_ne
  have hsep_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖ :=
    Finset.prod_pos fun i hi ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      (Finset.ne_of_mem_erase hi) (hinj (σ.injective h.symm)))
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i₀).ne'
  have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
  have hypow : |(y : ℝ)| ^ n = |(y : ℝ)| ^ (n - 1) * |(y : ℝ)| := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
  calc _ ≤ ‖σ (α j) - σ (α k)‖ * ((2 : ℝ) ^ (n - 1) * ‖σ F_val‖ /
            (‖σ a₀‖ * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖) * |(y : ℝ)| ^ (n - 1))) /
          (‖σ (α j) - σ (α i₀)‖ * ((1 / 2 : ℝ) * ‖σ (α i₀) - σ (α k)‖ * |(y : ℝ)|)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))
          (by positivity) (mul_le_mul_of_nonneg_left hfk_lb hji_pos.le)
    _ = _ := by
        rw [h2pow, hypow]
        field_simp [ha₀_pos.ne', hji_pos.ne', hik_pos.ne', hsep_pos.ne', hy_pos.ne']

private lemma siegel_ratio_ne_one {K : Type*} [Field K] (σ : K →+* ℂ)
    {n : ℕ} (α : Fin n → K) (a₀ F_val : K) (x y : ℤ)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = F_val)
    {i₀ j k : Fin n}
    (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖)
    (hji : j ≠ i₀) (hki : k ≠ i₀) (hjk : j ≠ k)
    (hF : F_val ≠ 0) (hinj : Function.Injective α) (hy : y ≠ 0) :
    ((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
      ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))) ≠ 1 := by
  intro h1
  have hji_ne : σ (α j) - σ (α i₀) ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hinj (σ.injective h))
  have hik_ne : σ (α i₀) - σ (α k) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hki (hinj (σ.injective h.symm))
  have hfk_pos : 0 < ‖σ ((x : K) - α k * (y : K))‖ :=
    lt_of_lt_of_le (by have := norm_pos_iff.mpr hik_ne; positivity)
      (siegel_archimedean_factor_lower_bound σ α x y hmin k)
  have hnum0 : -(σ (α j) - σ (α k)) * σ ((x : K) - α i₀ * (y : K)) = 0 := by
    have h0 := sub_eq_zero.mpr
      ((div_eq_one_iff_eq (mul_ne_zero hji_ne (norm_pos_iff.mp hfk_pos))).mp h1)
    rw [show (σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K)) -
        (σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K)) =
        -(σ (α j) - σ (α k)) * σ ((x : K) - α i₀ * (y : K)) by
      simp only [map_sub, map_mul, map_intCast]; ring] at h0
    exact h0
  rw [neg_mul, neg_eq_zero] at hnum0
  rcases mul_eq_zero.mp hnum0 with hjk0 | hi0
  · exact hjk (hinj (σ.injective (sub_eq_zero.mp hjk0)))
  · have hi0' : (x : K) - α i₀ * (y : K) = 0 := σ.injective (by rwa [map_zero])
    exact hF (by rw [← hfac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      hi0', zero_mul, mul_zero])

end SiegelIdentity

/-! ### 2. Effective Linear-Form Interface, Unit-Lattice Bounds, and S-Unit Reductions -/

section EffectiveLogFormInterface

/-- Canonical Baker/Matveev/Laurent lower-bound interface for multiplicative generators `γ`. -/
def HasEffectiveLogFormBound {K : Type*} [Field K] (σ : K →+* ℂ)
    {r : ℕ} (γ : Fin r → K) (C κ : ℝ) : Prop :=
  ∀ b : Fin r → ℤ, (∏ i, σ (γ i) ^ b i) ≠ 1 →
    Real.exp (-C *
        (max (Real.log (max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ))) 1) ^ κ) ≤
      ‖(∏ i, σ (γ i) ^ b i) - 1‖

/-- Definitional unfolding lemma for `HasEffectiveLogFormBound`. -/
theorem HasEffectiveLogFormBound_def {K : Type*} [Field K] (σ : K →+* ℂ)
    {r : ℕ} (γ : Fin r → K) (C κ : ℝ) :
    HasEffectiveLogFormBound σ γ C κ ↔
      ∀ b : Fin r → ℤ, (∏ i, σ (γ i) ^ b i) ≠ 1 →
        Real.exp (-C *
            (max (Real.log (max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ))) 1) ^ κ) ≤
          ‖(∏ i, σ (γ i) ^ b i) - 1‖ := Iff.rfl

/-- Unconditional instantiation of `HasEffectiveLogFormBound` (`κ = 2`) for any two
multiplicatively independent positive algebraic numbers via `laurent_two_log_real_int`. -/
theorem hasEffectiveLogFormBound_of_laurent_two_log {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℝ) {α₁ α₂ : K} (hα₁ : 0 < σ α₁) (hα₂ : 0 < σ α₂)
    (hindep : ∀ m n : ℤ, α₁ ^ m * α₂ ^ n = 1 → m = 0 ∧ n = 0) :
    HasEffectiveLogFormBound (Complex.ofRealHom.comp σ) ![α₁, α₂]
      (400 * laurentConst (Module.finrank ℚ K) * modifiedLogHeightReal σ α₁ *
        modifiedLogHeightReal σ α₂ + 1) 2 := by
  intro b hprod
  set B : ℝ := max 1 ((Finset.univ.sup fun i : Fin 2 ↦ (b i).natAbs : ℕ) : ℝ)
  set M : ℝ := max (Real.log B) 1
  set C₀ : ℝ := laurentConst (Module.finrank ℚ K) * modifiedLogHeightReal σ α₁ *
    modifiedLogHeightReal σ α₂
  rw [show 400 * laurentConst (Module.finrank ℚ K) * modifiedLogHeightReal σ α₁ *
    modifiedLogHeightReal σ α₂ + 1 = 400 * C₀ + 1 by ring, Real.rpow_two]
  have hB1 : 1 ≤ B := le_max_left _ _
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMsq : 1 ≤ M ^ 2 := by nlinarith
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (mul_nonneg (by rw [laurentConst_def]; positivity)
    (modifiedLogHeightReal_nonneg σ α₁)) (modifiedLogHeightReal_nonneg σ α₂)
  have hprod_eq : (∏ i : Fin 2, (Complex.ofRealHom.comp σ) (![α₁, α₂] i) ^ b i) =
      (((σ α₁ ^ b 0 * σ α₂ ^ b 1 : ℝ) : ℂ)) := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_mul,
      Complex.ofReal_zpow]
  have hb_ne : -b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra h; push Not at h; apply hprod
    rw [hprod_eq, show b 0 = 0 by omega, h.2]; simp only [zpow_zero, mul_one, Complex.ofReal_one]
  set Λ : ℝ := (b 1 : ℝ) * Real.log (σ α₂) - ((-b 0 : ℤ) : ℝ) * Real.log (σ α₁)
  have hexp_Λ : Real.exp Λ = σ α₁ ^ b 0 * σ α₂ ^ b 1 := by
    simp only [Λ, Real.exp_sub]
    rw [mul_comm (b 1 : ℝ), ← Real.rpow_def_of_pos hα₂, Real.rpow_intCast,
      mul_comm ((-b 0 : ℤ) : ℝ), ← Real.rpow_def_of_pos hα₁, Real.rpow_intCast,
      zpow_neg, div_inv_eq_mul, mul_comm]
  rw [show ‖(∏ i : Fin 2, (Complex.ofRealHom.comp σ) (![α₁, α₂] i) ^ b i) - 1‖ =
      |Real.exp Λ - 1| by
    rw [hprod_eq, ← hexp_Λ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]]
  refine le_trans ?_ (min_half_div_two_le_abs_exp_sub_one Λ)
  have hexp_inv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine le_min (le_trans (Real.exp_le_exp.mpr (by nlinarith)) hexp_inv) ?_
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ hprod (by
    rw [hprod_eq, ← hexp_Λ, h0, Real.exp_zero, Complex.ofReal_one])
  have hlaur := laurent_two_log_real_int σ hα₁ hα₂ hindep hb_ne
  have h1 := one_le_finrank_mul_modifiedLogHeightReal σ α₂
  have h2 := one_le_finrank_mul_modifiedLogHeightReal σ α₁
  have hB'_le : laurentBPrimeReal σ α₁ α₂ (-b 0).natAbs (b 1).natAbs ≤ 2 * B := by
    rw [laurentBPrimeReal_def, Int.natAbs_neg]
    have hb0 : ((b 0).natAbs : ℝ) ≤ B := le_trans (by
      exact_mod_cast
        Finset.le_sup (f := fun i : Fin 2 ↦ (b i).natAbs) (Finset.mem_univ (0 : Fin 2)))
      (le_max_right 1 _)
    have hb1 : ((b 1).natAbs : ℝ) ≤ B := le_trans (by
      exact_mod_cast
        Finset.le_sup (f := fun i : Fin 2 ↦ (b i).natAbs) (Finset.mem_univ (1 : Fin 2)))
      (le_max_right 1 _)
    linarith [div_le_self (show (0 : ℝ) ≤ ((b 0).natAbs : ℝ) by positivity) h1,
      div_le_self (show (0 : ℝ) ≤ ((b 1).natAbs : ℝ) by positivity) h2]
  have hB'_pos : 0 < laurentBPrimeReal σ α₁ α₂ (-b 0).natAbs (b 1).natAbs := by
    rw [laurentBPrimeReal_def, Int.natAbs_neg]
    rcases hb_ne with h0 | h1'
    · have hp : (0 : ℝ) < ((b 0).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (neg_ne_zero.mp h0)
      linarith [div_pos hp (by linarith : (0 : ℝ) < (Module.finrank ℚ K : ℝ) *
        modifiedLogHeightReal σ α₂), div_nonneg (show (0 : ℝ) ≤ ((b 1).natAbs : ℝ) by positivity)
        (by linarith : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeightReal σ α₁)]
    · have hp : (0 : ℝ) < ((b 1).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr h1'
      linarith [div_pos hp (by linarith : (0 : ℝ) < (Module.finrank ℚ K : ℝ) *
        modifiedLogHeightReal σ α₁), div_nonneg (show (0 : ℝ) ≤ ((b 0).natAbs : ℝ) by positivity)
        (by linarith : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeightReal σ α₂)]
  have hmax_le : max (Real.log (laurentBPrimeReal σ α₁ α₂ (-b 0).natAbs (b 1).natAbs))
      laurentLogFloor ≤ 20 * M := by
    rw [laurentLogFloor_def]
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    refine max_le (le_trans (Real.log_le_log hB'_pos hB'_le) ?_) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith [le_max_left (Real.log B) 1]
  have hmax_nn : 0 ≤ max (Real.log (laurentBPrimeReal σ α₁ α₂ (-b 0).natAbs (b 1).natAbs))
      laurentLogFloor := by
    rw [laurentLogFloor_def]; exact le_trans (by norm_num) (le_max_right _ _)
  have hΛ_lb : Real.exp (-400 * C₀ * M ^ 2) ≤ |Λ| := by
    rw [← Real.exp_log (abs_pos.mpr hΛ_ne)]
    refine Real.exp_le_exp.mpr ?_
    have hlaur' : -C₀ *
        (max (Real.log (laurentBPrimeReal σ α₁ α₂ (-b 0).natAbs (b 1).natAbs))
          laurentLogFloor) ^ 2 ≤ Real.log |Λ| := by
      simpa only [C₀, Λ, neg_mul] using hlaur
    have hsq : (max (Real.log (laurentBPrimeReal σ α₁ α₂ (-b 0).natAbs (b 1).natAbs))
        laurentLogFloor) ^ 2 ≤ 400 * M ^ 2 := by nlinarith
    nlinarith [hlaur']
  calc Real.exp (-(400 * C₀ + 1) * M ^ 2) = Real.exp (-400 * C₀ * M ^ 2) * Real.exp (-M ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-400 * C₀ * M ^ 2) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    _ ≤ |Λ| * (1 / 2) := mul_le_mul hΛ_lb hexp_inv (Real.exp_pos _).le (abs_nonneg _)
    _ = |Λ| / 2 := by ring

end EffectiveLogFormInterface

section UnitLatticeBounds

/-- Operator norm of the coordinate map associated to a maximal-rank unit family in Dirichlet's
logarithmic space. -/
noncomputable def unitLatticeNorm {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {u : Fin (NumberField.Units.rank K) → (NumberField.RingOfIntegers K)ˣ}
    (hu : NumberField.Units.IsMaxRank u) : ℝ :=
  ‖((NumberField.Units.basisOfIsMaxRank hu).equivFunL :
      NumberField.Units.dirichletUnitTheorem.logSpace K →L[ℝ]
        (Fin (NumberField.Units.rank K) → ℝ))‖

/-- Definitional unfolding lemma for `unitLatticeNorm`. -/
theorem unitLatticeNorm_def {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {u : Fin (NumberField.Units.rank K) → (NumberField.RingOfIntegers K)ˣ}
    (hu : NumberField.Units.IsMaxRank u) :
    unitLatticeNorm hu =
      ‖((NumberField.Units.basisOfIsMaxRank hu).equivFunL :
          NumberField.Units.dirichletUnitTheorem.logSpace K →L[ℝ]
            (Fin (NumberField.Units.rank K) → ℝ))‖ := by rfl

/-- `unitLatticeNorm` is non-negative. -/
theorem unitLatticeNorm_nonneg {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {u : Fin (NumberField.Units.rank K) → (NumberField.RingOfIntegers K)ˣ}
    (hu : NumberField.Units.IsMaxRank u) : 0 ≤ unitLatticeNorm hu := norm_nonneg _

/-- Dirichlet unit-lattice coordinate bound for any unit `x = ζ * ∏ i, u i ^ b i` with `ζ`
torsion and `u` of maximal rank. -/
theorem unit_exponent_le_unitLatticeNorm_mul_max_log {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {u : Fin (NumberField.Units.rank K) → (NumberField.RingOfIntegers K)ˣ}
    (hu : NumberField.Units.IsMaxRank u) {x ζ : (NumberField.RingOfIntegers K)ˣ}
    (hζ : ζ ∈ NumberField.Units.torsion K) {b : Fin (NumberField.Units.rank K) → ℤ}
    (hx : x = ζ * ∏ i, u i ^ b i) (i : Fin (NumberField.Units.rank K)) :
    |(b i : ℝ)| ≤
      unitLatticeNorm hu *
        (2 * (Finset.univ.sup' Finset.univ_nonempty
          fun w : NumberField.InfinitePlace K ↦ |Real.log (w (x : K))|)) := by
  let B := NumberField.Units.basisOfIsMaxRank hu
  have hlog_x : NumberField.Units.logEmbedding K (Additive.ofMul x) = ∑ j, (b j : ℝ) • B j := by
    rw [hx, ofMul_mul, map_add,
      NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr hζ, zero_add,
      ofMul_prod, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofMul_zpow, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
      NumberField.Units.basisOfIsMaxRank_apply hu j]
  have hequiv : (B.equivFunL : NumberField.Units.dirichletUnitTheorem.logSpace K →L[ℝ]
      (Fin (NumberField.Units.rank K) → ℝ))
      (NumberField.Units.logEmbedding K (Additive.ofMul x)) = fun j ↦ (b j : ℝ) := by
    rw [hlog_x]
    change B.equivFun (∑ k, (b k : ℝ) • B k) = fun j ↦ (b j : ℝ)
    rw [← B.equivFun_symm_apply (fun j ↦ (b j : ℝ))]
    exact B.equivFun.apply_symm_apply _
  have hM_nn : 0 ≤ 2 * (Finset.univ.sup' Finset.univ_nonempty
      fun w : NumberField.InfinitePlace K ↦ |Real.log (w (x : K))|) := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
    linarith [le_trans (abs_nonneg _) (Finset.le_sup' (fun w : NumberField.InfinitePlace K ↦
      |Real.log (w (x : K))|) (Finset.mem_univ w₀))]
  have hlog_norm : ‖NumberField.Units.logEmbedding K (Additive.ofMul x)‖ ≤
      2 * (Finset.univ.sup' Finset.univ_nonempty
        fun w : NumberField.InfinitePlace K ↦ |Real.log (w (x : K))|) := by
    rw [pi_norm_le_iff_of_nonneg hM_nn]; intro w
    rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hmult : (w.val.mult : ℝ) ≤ 2 := by
      unfold NumberField.InfinitePlace.mult; split_ifs <;> norm_num
    have hsup := Finset.le_sup'
      (fun w' : NumberField.InfinitePlace K ↦ |Real.log (w' (x : K))|) (Finset.mem_univ w.val)
    nlinarith [abs_nonneg (Real.log (w.val (x : K)))]
  calc |(b i : ℝ)| = ‖(fun j ↦ (b j : ℝ)) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(fun j ↦ (b j : ℝ))‖ := norm_le_pi_norm (fun j ↦ (b j : ℝ)) i
    _ = ‖(B.equivFunL : NumberField.Units.dirichletUnitTheorem.logSpace K →L[ℝ]
            (Fin (NumberField.Units.rank K) → ℝ))
          (NumberField.Units.logEmbedding K (Additive.ofMul x))‖ := by rw [hequiv]
    _ ≤ unitLatticeNorm hu * ‖NumberField.Units.logEmbedding K (Additive.ofMul x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ unitLatticeNorm hu * (2 * (Finset.univ.sup' Finset.univ_nonempty
          fun w : NumberField.InfinitePlace K ↦ |Real.log (w (x : K))|)) :=
        mul_le_mul_of_nonneg_left hlog_norm (unitLatticeNorm_nonneg hu)

end UnitLatticeBounds

section GeneralEffectiveReduction

/-- Explicit closed-form upper bound on the exponent height `B = max 1 (sup |b i|)` derived from
`HasEffectiveLogFormBound` via Pethő–de Weger's lemma. -/
noncomputable def effectiveSUnitExponentBound (C κ A c : ℝ) : ℝ :=
  let C' := max C (c * (4 * κ ^ 2) ^ κ)
  2 * (Real.log A / c) + 2 ^ (κ + 1) * (C' / c) * (Real.log (2 * C' / c)) ^ κ

/-- Definitional unfolding lemma for `effectiveSUnitExponentBound`. -/
theorem effectiveSUnitExponentBound_def (C κ A c : ℝ) :
    effectiveSUnitExponentBound C κ A c =
      2 * (Real.log A / c) +
        2 ^ (κ + 1) * (max C (c * (4 * κ ^ 2) ^ κ) / c) *
          (Real.log (2 * max C (c * (4 * κ ^ 2) ^ κ) / c)) ^ κ := by rfl

/-- General effective `S`-unit exponent bound from `HasEffectiveLogFormBound`. -/
theorem effective_sUnit_exponent_bound_of_logFormBound {K : Type*} [Field K] (σ : K →+* ℂ)
    {r : ℕ} (γ : Fin r → K) {C κ A c : ℝ} (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hc : 0 < c)
    (hbound : HasEffectiveLogFormBound σ γ C κ) {b : Fin r → ℤ}
    (hprod : (∏ i, σ (γ i) ^ b i) ≠ 1)
    (hsmall : ‖(∏ i, σ (γ i) ^ b i) - 1‖ ≤
      A * Real.exp (-c * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ))) :
    max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤
      effectiveSUnitExponentBound C κ A c := by
  set B : ℝ := max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ)
  set C' : ℝ := max C (c * (4 * κ ^ 2) ^ κ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hpow_ge : (4 : ℝ) ≤ (4 * κ ^ 2) ^ κ := by
    calc (4 : ℝ) ≤ 4 * κ ^ 2 := by nlinarith
      _ = (4 * κ ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (4 * κ ^ 2) ^ κ := Real.rpow_le_rpow_of_exponent_le (by nlinarith) hκ
  have hC'_div_ge : (4 * κ ^ 2) ^ κ ≤ C' / c := by
    rw [le_div_iff₀ hc, mul_comm]; exact le_max_right C (c * (4 * κ ^ 2) ^ κ)
  have hC'_cond : (4 * κ ^ 2) ^ κ < 2 * (C' / c) := by linarith
  have hineq := le_trans (hbound b hprod) hsmall
  by_cases hlog : Real.log B ≤ 1
  · have hB_le_e : B ≤ Real.exp 1 := (Real.log_le_iff_le_exp (by linarith)).mp hlog
    have h2C_ge : (8 : ℝ) ≤ 2 * C' / c := by
      have : 4 ≤ C' / c := le_trans hpow_ge hC'_div_ge
      linarith [show 2 * C' / c = 2 * (C' / c) by ring]
    have hlog_pow_ge : (1 : ℝ) ≤ (Real.log (2 * C' / c)) ^ κ :=
      Real.one_le_rpow ((Real.le_log_iff_exp_le (by linarith)).mpr
        (by linarith [Real.exp_one_lt_three])) (by linarith)
    have h2pow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (κ + 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (κ + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have ha_nn : 0 ≤ 2 * (Real.log A / c) := by have := Real.log_nonneg hA; positivity
    rw [effectiveSUnitExponentBound_def]
    have h1 : (16 : ℝ) ≤ 2 ^ (κ + 1) * (C' / c) := by nlinarith
    nlinarith [Real.exp_one_lt_three]
  · push Not at hlog
    rw [max_eq_left hlog.le] at hineq
    have hlog_pow_nn : 0 ≤ (Real.log B) ^ κ := Real.rpow_nonneg (by linarith) κ
    have hC_le_C' : C ≤ C' := le_max_left _ _
    rw [effectiveSUnitExponentBound_def]
    exact pethoDeWeger_exp_vs_log_pow hc hκ hA hC'_cond
      (le_trans (Real.exp_le_exp.mpr (by nlinarith)) hineq)

private lemma abs_x_le_of_smallest_factor {K : Type*} [Field K] (σ : K →+* ℂ) (α₀ : K)
    (x y : ℤ) {M : ℝ} (hsmall : ‖σ ((x : K) - α₀ * (y : K))‖ ≤ M) :
    |(x : ℝ)| ≤ M + ‖σ α₀‖ * |(y : ℝ)| := by
  have hrew : (x : ℂ) = σ ((x : K) - α₀ * (y : K)) + σ α₀ * (y : ℂ) := by
    simp only [map_sub, map_mul, map_intCast]; ring
  rw [← Complex.norm_intCast x, hrew]
  calc ‖σ ((x : K) - α₀ * (y : K)) + σ α₀ * (y : ℂ)‖
      ≤ ‖σ ((x : K) - α₀ * (y : K))‖ + ‖σ α₀ * (y : ℂ)‖ := norm_add_le _ _
    _ = ‖σ ((x : K) - α₀ * (y : K))‖ + ‖σ α₀‖ * |(y : ℝ)| := by rw [norm_mul, Complex.norm_intCast]
    _ ≤ M + ‖σ α₀‖ * |(y : ℝ)| := by linarith

/-- Explicit closed-form height bound for a binary Thue equation `a₀ * ∏ i, (x - α i * y) = F_val`
from a linear-form lower bound `HasEffectiveLogFormBound` on the Siegel ratio. -/
theorem effective_thue_height_bound_of_logFormBound {K : Type*} [Field K] (σ : K →+* ℂ)
    {n r : ℕ} (α : Fin n → K) (a₀ F_val : K) (x y : ℤ)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = F_val)
    {i₀ j k : Fin n}
    (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖)
    (hji : j ≠ i₀) (hki : k ≠ i₀) (hjk : j ≠ k)
    (ha₀ : a₀ ≠ 0) (hF : F_val ≠ 0) (hinj : Function.Injective α) (hy : y ≠ 0)
    (γ : Fin r → K) (b : Fin r → ℤ) {C κ c₀ C₀ C₁ C₂ : ℝ}
    (hκ : 1 ≤ κ) (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁)
    (hbound : HasEffectiveLogFormBound σ γ C κ)
    (hdecomp : ∏ t, σ (γ t) ^ b t =
      ((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
        ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))))
    (hlog_lb : c₀ * max 1 ((Finset.univ.sup fun t ↦ (b t).natAbs : ℕ) : ℝ) - C₀ ≤
      Real.log |(y : ℝ)|)
    (hlog_ub : Real.log |(y : ℝ)| ≤
      C₁ * max 1 ((Finset.univ.sup fun t ↦ (b t).natAbs : ℕ) : ℝ) + C₂) :
    let K_siegel : ℝ :=
      (2 : ℝ) ^ n * ‖σ (α j) - σ (α k)‖ * ‖σ F_val‖ /
        (‖σ a₀‖ * ‖σ (α j) - σ (α i₀)‖ * ‖σ (α i₀) - σ (α k)‖ *
          (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖))
    let K_small : ℝ :=
      (2 : ℝ) ^ (n - 1) * ‖σ F_val‖ /
        (‖σ a₀‖ * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖))
    let B_max : ℝ :=
      effectiveSUnitExponentBound C κ (max 1 (K_siegel * Real.exp ((n : ℝ) * C₀)))
        ((n : ℝ) * c₀)
    max |(x : ℝ)| |(y : ℝ)| ≤
      K_small + (1 + ‖σ (α i₀)‖) * Real.exp (C₁ * B_max + C₂) := by
  intro K_siegel K_small B_max
  set B : ℝ := max 1 ((Finset.univ.sup fun t ↦ (b t).natAbs : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fin.pos i₀
  have hy_ge_one : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := lt_of_lt_of_le zero_lt_one hy_ge_one
  have hprod_ne : (∏ t, σ (γ t) ^ b t) ≠ 1 := by
    rw [hdecomp]; exact siegel_ratio_ne_one σ α a₀ F_val x y hfac hmin hji hki hjk hF hinj hy
  have hratio := siegel_ratio_sub_one_le σ α a₀ F_val x y hfac hmin hji hki ha₀ hinj hy
  rw [← hdecomp] at hratio
  have hsep_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hK_nn : 0 ≤ K_siegel := div_nonneg (by positivity) (mul_nonneg (by positivity) hsep_nn)
  have hypow_ge : Real.exp ((n : ℝ) * (c₀ * B - C₀)) ≤ |(y : ℝ)| ^ n := by
    rw [← Real.exp_log hy_pos, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_lb hn_pos.le)
  have hsmall_exp : ‖(∏ t, σ (γ t) ^ b t) - 1‖ ≤
      max 1 (K_siegel * Real.exp ((n : ℝ) * C₀)) * Real.exp (-((n : ℝ) * c₀) * B) := by
    calc ‖(∏ t, σ (γ t) ^ b t) - 1‖ ≤ K_siegel / |(y : ℝ)| ^ n := by
          simpa only [K_siegel, div_div] using hratio
      _ ≤ K_siegel / Real.exp ((n : ℝ) * (c₀ * B - C₀)) :=
          div_le_div_of_nonneg_left hK_nn (Real.exp_pos _) hypow_ge
      _ = K_siegel * Real.exp ((n : ℝ) * C₀) * Real.exp (-((n : ℝ) * c₀) * B) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ max 1 (K_siegel * Real.exp ((n : ℝ) * C₀)) * Real.exp (-((n : ℝ) * c₀) * B) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hB_le := effective_sUnit_exponent_bound_of_logFormBound σ γ hκ (le_max_left _ _)
    (mul_pos hn_pos hc₀) hbound hprod_ne hsmall_exp
  have hy_le : |(y : ℝ)| ≤ Real.exp (C₁ * B_max + C₂) := by
    rw [← Real.exp_log hy_pos]; exact Real.exp_le_exp.mpr (le_trans hlog_ub (by nlinarith))
  have hK_small_nn : 0 ≤ K_small := by positivity
  have hsmall_fac : ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ K_small := by
    have h1 := siegel_smallest_factor_upper_bound σ α a₀ F_val x y hfac hmin ha₀ hinj hy
    calc ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ K_small / |(y : ℝ)| ^ (n - 1) := by
          simpa only [K_small, div_div] using h1
      _ ≤ K_small / 1 := div_le_div_of_nonneg_left hK_small_nn zero_lt_one (one_le_pow₀ hy_ge_one)
      _ = K_small := div_one _
  have hx_le := abs_x_le_of_smallest_factor σ (α i₀) x y hsmall_fac
  have hexp_pos := Real.exp_pos (C₁ * B_max + C₂)
  refine max_le ?_ ?_
  · calc |(x : ℝ)| ≤ K_small + ‖σ (α i₀)‖ * |(y : ℝ)| := hx_le
      _ ≤ K_small + ‖σ (α i₀)‖ * Real.exp (C₁ * B_max + C₂) := by gcongr
      _ ≤ K_small + (1 + ‖σ (α i₀)‖) * Real.exp (C₁ * B_max + C₂) := by linarith
  · nlinarith [norm_nonneg (σ (α i₀)), hexp_pos]

end GeneralEffectiveReduction

section ThueMahlerSUnits

/-- The set of nonzero prime ideals of `𝓞 K` lying above rational integers in `S`. -/
def thueMahlerPrimeSet (K : Type*) [Field K] (S : Finset ℕ) :
    Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  {v | ∃ p ∈ S, (p : NumberField.RingOfIntegers K) ∈ v.asIdeal}

/-- Definitional membership characterization for `thueMahlerPrimeSet`. -/
@[simp]
theorem mem_thueMahlerPrimeSet {K : Type*} [Field K] (S : Finset ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    v ∈ thueMahlerPrimeSet K S ↔ ∃ p ∈ S, (p : NumberField.RingOfIntegers K) ∈ v.asIdeal :=
  Iff.rfl

/-- The enlarged prime-ideal set containing primes above `S` together with primes dividing the
pairwise differences of three roots `α₁, α₂, α₃ ∈ 𝓞 K`. -/
def thueMahlerSiegelPrimeSet (K : Type*) [Field K] (S : Finset ℕ)
    (α₁ α₂ α₃ : NumberField.RingOfIntegers K) :
    Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  thueMahlerPrimeSet K S ∪ {v | α₂ - α₃ ∈ v.asIdeal ∨ α₃ - α₁ ∈ v.asIdeal ∨ α₂ - α₁ ∈ v.asIdeal}

/-- Definitional membership characterization for `thueMahlerSiegelPrimeSet`. -/
@[simp]
theorem mem_thueMahlerSiegelPrimeSet {K : Type*} [Field K] (S : Finset ℕ)
    (α₁ α₂ α₃ : NumberField.RingOfIntegers K)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    v ∈ thueMahlerSiegelPrimeSet K S α₁ α₂ α₃ ↔
      v ∈ thueMahlerPrimeSet K S ∨
        (α₂ - α₃ ∈ v.asIdeal ∨ α₃ - α₁ ∈ v.asIdeal ∨ α₂ - α₁ ∈ v.asIdeal) := Iff.rfl

/-- For a monic integer polynomial `g` of degree `n` with algebraic integer root `α ∈ 𝓞 K`,
the linear factor `x - α * y` divides `g.homogenize n (x, y)` in `𝓞 K`. -/
theorem thueMahler_linear_factor_dvd_eval {K : Type*} [Field K]
    (g : Polynomial ℤ) {n : ℕ} (hg_monic : g.Monic) (hg_deg : g.natDegree = n)
    (α : NumberField.RingOfIntegers K) (hroot : Polynomial.aeval α g = 0) (x y : ℤ) :
    ((x : NumberField.RingOfIntegers K) - α * (y : NumberField.RingOfIntegers K)) ∣
      ((MvPolynomial.eval ![x, y] (g.homogenize n) : ℤ) : NumberField.RingOfIntegers K) := by
  let ι : ℤ →+* NumberField.RingOfIntegers K := Int.castRingHom (NumberField.RingOfIntegers K)
  let gO : Polynomial (NumberField.RingOfIntegers K) := g.map ι
  have hrootO : gO.IsRoot α := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    have hι : algebraMap ℤ (NumberField.RingOfIntegers K) = ι := Subsingleton.elim _ _
    rwa [Polynomial.aeval_def, hι] at hroot
  have hdvd_hom := Polynomial.homogenize_dvd (Polynomial.dvd_iff_isRoot.mpr hrootO)
  rw [Polynomial.natDegree_X_sub_C, hg_monic.natDegree_map, hg_deg] at hdvd_hom
  have heval_dvd := map_dvd (MvPolynomial.eval ![(x : NumberField.RingOfIntegers K),
    (y : NumberField.RingOfIntegers K)]) hdvd_hom
  have hL : MvPolynomial.eval ![(x : NumberField.RingOfIntegers K),
      (y : NumberField.RingOfIntegers K)] ((Polynomial.X - Polynomial.C α).homogenize 1) =
      (x : NumberField.RingOfIntegers K) - α * (y : NumberField.RingOfIntegers K) := by
    rw [Polynomial.homogenize_sub, Polynomial.homogenize_X one_ne_zero, Polynomial.homogenize_C]
    simp only [Nat.sub_self, pow_zero, mul_one, pow_one, map_sub, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hR : MvPolynomial.eval ![(x : NumberField.RingOfIntegers K),
      (y : NumberField.RingOfIntegers K)] (gO.homogenize n) =
      ((MvPolynomial.eval ![x, y] (g.homogenize n) : ℤ) : NumberField.RingOfIntegers K) := by
    rw [show gO.homogenize n = MvPolynomial.map ι (g.homogenize n) from
      Polynomial.homogenize_map ι g n, MvPolynomial.eval_map]
    have hhom := (MvPolynomial.hom_eval₂ (g.homogenize n) (RingHom.id ℤ) ι ![x, y]).symm
    simp only [MvPolynomial.eval₂_id] at hhom
    change MvPolynomial.eval₂ ι ![(x : NumberField.RingOfIntegers K),
      (y : NumberField.RingOfIntegers K)] (g.homogenize n) =
      ι (MvPolynomial.eval ![x, y] (g.homogenize n))
    rw [← hhom]; congr 1; ext i; fin_cases i <;> rfl
  rwa [hL, hR] at heval_dvd

private lemma adicAbv_eq_one_of_not_mem_ideal {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    {a : NumberField.RingOfIntegers K} (ha : a ∉ v.asIdeal) :
    NumberField.HeightOneSpectrum.adicAbv K v (a : K) = 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def,
    show (a : K) = algebraMap (NumberField.RingOfIntegers K) K a from rfl,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr ha, map_one]
  rfl

/-- Every linear factor `x - α * y` of a Thue–Mahler solution supported on primes in `S` is an
`S_K`-unit in `K`, with trivial `v`-adic absolute value at every finite place `v ∉ S_K`. -/
theorem thueMahler_linear_factor_mem_sUnit {K : Type*} [Field K] [NumberField K]
    (g : Polynomial ℤ) {n : ℕ} (hg_monic : g.Monic) (hg_deg : g.natDegree = n)
    (α : NumberField.RingOfIntegers K) (hroot : Polynomial.aeval α g = 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p ≠ 0) (z : ℕ → ℕ) (x y : ℤ)
    (heq : |MvPolynomial.eval ![x, y] (g.homogenize n)| = ∏ p ∈ S, (p : ℤ) ^ (z p)) :
    (∀ v ∉ thueMahlerPrimeSet K S,
      NumberField.HeightOneSpectrum.adicAbv K v ((x : K) - (α : K) * (y : K)) = 1) ∧
    ∃ u : (thueMahlerPrimeSet K S).unit K,
      ((u : Kˣ) : K) = (x : K) - (α : K) * (y : K) := by
  set E : ℤ := MvPolynomial.eval ![x, y] (g.homogenize n)
  have hprod_ne : (∏ p ∈ S, (p : ℤ) ^ (z p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (Int.natCast_ne_zero.mpr (hS p hp))
  have hE_ne : E ≠ 0 := fun h0 ↦ hprod_ne (by rw [h0, abs_zero] at heq; exact heq.symm)
  have hdvdO := thueMahler_linear_factor_dvd_eval g hg_monic hg_deg α hroot x y
  have hneO : ((x : NumberField.RingOfIntegers K) - α * (y : NumberField.RingOfIntegers K)) ≠ 0 :=
    fun h0 ↦ hE_ne (Int.cast_eq_zero.mp (zero_dvd_iff.mp (h0 ▸ hdvdO)))
  have hcoe : algebraMap (NumberField.RingOfIntegers K) K
      ((x : NumberField.RingOfIntegers K) - α * (y : NumberField.RingOfIntegers K)) =
      (x : K) - (α : K) * (y : K) := by
    simp only [map_sub, map_mul, map_intCast]
  have hneK : (x : K) - (α : K) * (y : K) ≠ 0 := fun h0 ↦
    hneO (IsFractionRing.injective (NumberField.RingOfIntegers K) K
      (by rw [hcoe, h0, map_zero]))
  have hval : ∀ v ∉ thueMahlerPrimeSet K S,
      NumberField.HeightOneSpectrum.adicAbv K v ((x : K) - (α : K) * (y : K)) = 1 := by
    intro v hv
    rw [← hcoe]
    refine adicAbv_eq_one_of_not_mem_ideal v fun hmem ↦ ?_
    obtain ⟨q, hq⟩ := hdvdO
    have hE_mem : (E : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
      rw [hq]; exact v.asIdeal.mul_mem_right q hmem
    have hprod_mem : (∏ p ∈ S, (p : NumberField.RingOfIntegers K) ^ (z p)) ∈ v.asIdeal := by
      rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
      · rwa [← (show (E : NumberField.RingOfIntegers K) =
          ∏ p ∈ S, (p : NumberField.RingOfIntegers K) ^ (z p) by exact_mod_cast hpos)]
      · rw [← (show -(E : NumberField.RingOfIntegers K) =
          ∏ p ∈ S, (p : NumberField.RingOfIntegers K) ^ (z p) by
            have : -E = ∏ p ∈ S, (p : ℤ) ^ (z p) := by linarith
            exact_mod_cast this)]
        exact v.asIdeal.neg_mem hE_mem
    obtain ⟨p, hpS, hpow_mem⟩ := v.isPrime.prod_mem_iff.mp hprod_mem
    exact hv ⟨p, hpS, v.isPrime.mem_of_pow_mem (z p) hpow_mem⟩
  exact ⟨hval, NumberField.exists_sUnit_coe_eq hneK hval⟩

/-- Canonical Thue–Mahler `S`-unit equation: for three distinct roots `α₁, α₂, α₃ ∈ 𝓞 K` of `g`,
both Siegel ratios lie in `(thueMahlerSiegelPrimeSet K S α₁ α₂ α₃).unit K` and sum to `1`. -/
theorem thueMahler_siegel_sUnit_identity {K : Type*} [Field K] [NumberField K]
    (g : Polynomial ℤ) {n : ℕ} (hg_monic : g.Monic) (hg_deg : g.natDegree = n)
    {α₁ α₂ α₃ : NumberField.RingOfIntegers K}
    (h12 : α₂ ≠ α₁) (h23 : α₂ ≠ α₃) (h31 : α₃ ≠ α₁)
    (hr1 : Polynomial.aeval α₁ g = 0) (hr2 : Polynomial.aeval α₂ g = 0)
    (hr3 : Polynomial.aeval α₃ g = 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p ≠ 0) (z : ℕ → ℕ) (x y : ℤ)
    (heq : |MvPolynomial.eval ![x, y] (g.homogenize n)| = ∏ p ∈ S, (p : ℤ) ^ (z p)) :
    ∃ u v : (thueMahlerSiegelPrimeSet K S α₁ α₂ α₃).unit K,
      ((u : Kˣ) : K) =
        (((α₂ : K) - (α₃ : K)) * ((x : K) - (α₁ : K) * (y : K))) /
          (((α₂ : K) - (α₁ : K)) * ((x : K) - (α₃ : K) * (y : K))) ∧
      ((v : Kˣ) : K) =
        (((α₃ : K) - (α₁ : K)) * ((x : K) - (α₂ : K) * (y : K))) /
          (((α₂ : K) - (α₁ : K)) * ((x : K) - (α₃ : K) * (y : K))) ∧
      ((u : Kˣ) : K) + ((v : Kˣ) : K) = 1 := by
  obtain ⟨hv1, ⟨u1, hu1⟩⟩ :=
    thueMahler_linear_factor_mem_sUnit g hg_monic hg_deg α₁ hr1 S hS z x y heq
  obtain ⟨hv2, ⟨u2, hu2⟩⟩ :=
    thueMahler_linear_factor_mem_sUnit g hg_monic hg_deg α₂ hr2 S hS z x y heq
  obtain ⟨hv3, ⟨u3, hu3⟩⟩ :=
    thueMahler_linear_factor_mem_sUnit g hg_monic hg_deg α₃ hr3 S hS z x y heq
  have hx1 : (x : K) - (α₁ : K) * (y : K) ≠ 0 := by rw [← hu1]; exact Units.ne_zero _
  have hx2 : (x : K) - (α₂ : K) * (y : K) ≠ 0 := by rw [← hu2]; exact Units.ne_zero _
  have hx3 : (x : K) - (α₃ : K) * (y : K) ≠ 0 := by rw [← hu3]; exact Units.ne_zero _
  have h12K : (α₂ : K) ≠ (α₁ : K) := fun h ↦ h12 (Subtype.ext h)
  have h23K : (α₂ : K) ≠ (α₃ : K) := fun h ↦ h23 (Subtype.ext h)
  have h31K : (α₃ : K) ≠ (α₁ : K) := fun h ↦ h31 (Subtype.ext h)
  have hsub_val : ∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
      (a b : NumberField.RingOfIntegers K), a - b ∉ w.asIdeal →
      NumberField.HeightOneSpectrum.adicAbv K w ((a : K) - (b : K)) = 1 := fun w a b hab ↦ by
    have h := adicAbv_eq_one_of_not_mem_ideal w hab
    rwa [show ((a - b : NumberField.RingOfIntegers K) : K) = (a : K) - (b : K) from
      map_sub (algebraMap (NumberField.RingOfIntegers K) K) a b] at h
  obtain ⟨u, hu⟩ := NumberField.exists_sUnit_coe_eq (S := thueMahlerSiegelPrimeSet K S α₁ α₂ α₃)
    (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h23K) hx1) (mul_ne_zero (sub_ne_zero.mpr h12K) hx3))
    (fun w hw ↦ by
      rw [mem_thueMahlerSiegelPrimeSet] at hw; push Not at hw
      simp only [map_div₀, map_mul, hsub_val w α₂ α₃ hw.2.1, hsub_val w α₂ α₁ hw.2.2.2,
        hv1 w hw.1, hv3 w hw.1, mul_one, div_one])
  obtain ⟨v, hv⟩ := NumberField.exists_sUnit_coe_eq (S := thueMahlerSiegelPrimeSet K S α₁ α₂ α₃)
    (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h31K) hx2) (mul_ne_zero (sub_ne_zero.mpr h12K) hx3))
    (fun w hw ↦ by
      rw [mem_thueMahlerSiegelPrimeSet] at hw; push Not at hw
      simp only [map_div₀, map_mul, hsub_val w α₃ α₁ hw.2.2.1, hsub_val w α₂ α₁ hw.2.2.2,
        hv2 w hw.1, hv3 w hw.1, mul_one, div_one])
  exact ⟨u, v, hu, hv, by rw [hu, hv]; exact siegel_unit_equation h12K hx3⟩

/-- Effective Thue–Mahler height and prime-exponent bound from `HasEffectiveLogFormBound`. -/
theorem effective_thueMahler_height_bound {K : Type*} [Field K] (σ : K →+* ℂ)
    {n r : ℕ} (α : Fin n → K) (a₀ : K) (F_int : ℤ) (x y : ℤ)
    (hfac : a₀ * ∏ i : Fin n, ((x : K) - α i * (y : K)) = (F_int : K))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) (z : ℕ → ℕ)
    (hF_mahler : |F_int| = ∏ p ∈ S, (p : ℤ) ^ (z p))
    {i₀ j k : Fin n}
    (hmin : ∀ i, ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ ‖σ ((x : K) - α i * (y : K))‖)
    (hji : j ≠ i₀) (hki : k ≠ i₀) (hjk : j ≠ k)
    (ha₀ : a₀ ≠ 0) (hinj : Function.Injective α) (hy : y ≠ 0)
    (γ : Fin r → K) (b : Fin r → ℤ) {C κ c₁ C₁ C₂ C₃ : ℝ}
    (hκ : 1 ≤ κ) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂)
    (hbound : HasEffectiveLogFormBound σ γ C κ)
    (hdecomp : ∏ t, σ (γ t) ^ b t =
      ((σ (α k) - σ (α i₀)) * σ ((x : K) - α j * (y : K))) /
        ((σ (α j) - σ (α i₀)) * σ ((x : K) - α k * (y : K))))
    (hgap : c₁ * max 1 ((Finset.univ.sup fun t ↦ (b t).natAbs : ℕ) : ℝ) - C₁ ≤
      (n : ℝ) * Real.log |(y : ℝ)| - ∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ))
    (hheight_ub :
      max (Real.log |(y : ℝ)|) (∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ)) ≤
        C₂ * max 1 ((Finset.univ.sup fun t ↦ (b t).natAbs : ℕ) : ℝ) + C₃) :
    let K_siegel : ℝ :=
      (2 : ℝ) ^ n * ‖σ (α j) - σ (α k)‖ /
        (‖σ a₀‖ * ‖σ (α j) - σ (α i₀)‖ * ‖σ (α i₀) - σ (α k)‖ *
          (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖))
    let K_small : ℝ :=
      (2 : ℝ) ^ (n - 1) /
        (‖σ a₀‖ * (∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖))
    let B_max : ℝ :=
      effectiveSUnitExponentBound C κ (max 1 (K_siegel * Real.exp C₁)) c₁
    max |(x : ℝ)| |(y : ℝ)| ≤
        (K_small + 1 + ‖σ (α i₀)‖) * Real.exp (C₂ * B_max + C₃) ∧
      ∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ) ≤ C₂ * B_max + C₃ := by
  intro K_siegel K_small B_max
  set B : ℝ := max 1 ((Finset.univ.sup fun t ↦ (b t).natAbs : ℕ) : ℝ)
  have hF_norm : ‖σ (F_int : K)‖ = Real.exp (∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ)) := by
    rw [map_intCast, Complex.norm_intCast, Real.exp_sum]
    have hcast : |(F_int : ℝ)| = ∏ p ∈ S, ((p : ℝ) ^ (z p)) := by
      have h1 : ((|F_int| : ℤ) : ℝ) = ((∏ p ∈ S, (p : ℤ) ^ (z p) : ℤ) : ℝ) := by
        exact_mod_cast hF_mahler
      simpa only [Int.cast_abs, Int.cast_prod, Int.cast_pow, Int.cast_natCast] using h1
    rw [hcast]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [mul_comm, ← Real.rpow_def_of_pos (by exact_mod_cast hS p hp), Real.rpow_natCast]
  have hF_ne : (F_int : K) ≠ 0 := fun h0 ↦
    (Real.exp_pos _).ne' (by have := congrArg (fun t : K ↦ ‖σ t‖) h0
                             rwa [hF_norm, map_zero, norm_zero] at this)
  have hy_ge_one : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := lt_of_lt_of_le zero_lt_one hy_ge_one
  have hprod_ne : (∏ t, σ (γ t) ^ b t) ≠ 1 := by
    rw [hdecomp]; exact siegel_ratio_ne_one σ α a₀ (F_int : K) x y hfac hmin hji hki hjk hF_ne
      hinj hy
  have hratio := siegel_ratio_sub_one_le σ α a₀ (F_int : K) x y hfac hmin hji hki ha₀ hinj hy
  rw [← hdecomp] at hratio
  have hsep_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, ‖σ (α i₀) - σ (α i)‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hK_nn : 0 ≤ K_siegel := div_nonneg (by positivity) (mul_nonneg (by positivity) hsep_nn)
  have hsmall_exp :
      ‖(∏ t, σ (γ t) ^ b t) - 1‖ ≤ max 1 (K_siegel * Real.exp C₁) * Real.exp (-c₁ * B) := by
    have hdiv_eq : ‖σ (F_int : K)‖ / |(y : ℝ)| ^ n =
        Real.exp ((∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ)) - (n : ℝ) * Real.log |(y : ℝ)|) := by
      rw [hF_norm, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hy_pos]
    have hratio' : ‖(∏ t, σ (γ t) ^ b t) - 1‖ ≤ K_siegel * (‖σ (F_int : K)‖ / |(y : ℝ)| ^ n) :=
      le_trans hratio (by simp only [K_siegel]; exact le_of_eq (by ring))
    calc ‖(∏ t, σ (γ t) ^ b t) - 1‖
        ≤ K_siegel * Real.exp ((∑ p ∈ S, (z p : ℝ) * Real.log (p : ℝ)) -
            (n : ℝ) * Real.log |(y : ℝ)|) := by rwa [← hdiv_eq]
      _ ≤ K_siegel * Real.exp (C₁ - c₁ * B) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK_nn
      _ = K_siegel * Real.exp C₁ * Real.exp (-c₁ * B) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ max 1 (K_siegel * Real.exp C₁) * Real.exp (-c₁ * B) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hB_le := effective_sUnit_exponent_bound_of_logFormBound σ γ hκ (le_max_left _ _) hc₁
    hbound hprod_ne hsmall_exp
  have hM_le := le_trans hheight_ub (show C₂ * B + C₃ ≤ C₂ * B_max + C₃ by nlinarith)
  have hsum_le := le_trans (le_max_right _ _) hM_le
  have hy_le : |(y : ℝ)| ≤ Real.exp (C₂ * B_max + C₃) := by
    rw [← Real.exp_log hy_pos]; exact Real.exp_le_exp.mpr (le_trans (le_max_left _ _) hM_le)
  have hF_le : ‖σ (F_int : K)‖ ≤ Real.exp (C₂ * B_max + C₃) := by
    rw [hF_norm]; exact Real.exp_le_exp.mpr hsum_le
  have hK_small_nn : 0 ≤ K_small := by positivity
  have hsmall_fac : ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ K_small * Real.exp (C₂ * B_max + C₃) := by
    have h1 := siegel_smallest_factor_upper_bound σ α a₀ (F_int : K) x y hfac hmin ha₀ hinj hy
    calc ‖σ ((x : K) - α i₀ * (y : K))‖ ≤ K_small * ‖σ (F_int : K)‖ / |(y : ℝ)| ^ (n - 1) :=
          le_trans h1 (by simp only [K_small]; exact le_of_eq (by ring))
      _ ≤ K_small * ‖σ (F_int : K)‖ / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg hK_small_nn (norm_nonneg _)) zero_lt_one
            (one_le_pow₀ hy_ge_one)
      _ = K_small * ‖σ (F_int : K)‖ := div_one _
      _ ≤ K_small * Real.exp (C₂ * B_max + C₃) := mul_le_mul_of_nonneg_left hF_le hK_small_nn
  have hx_le := abs_x_le_of_smallest_factor σ (α i₀) x y hsmall_fac
  have hexp_pos := Real.exp_pos (C₂ * B_max + C₃)
  refine ⟨max_le ?_ ?_, hsum_le⟩
  · calc |(x : ℝ)| ≤ K_small * Real.exp (C₂ * B_max + C₃) + ‖σ (α i₀)‖ * |(y : ℝ)| := hx_le
      _ ≤ K_small * Real.exp (C₂ * B_max + C₃) +
            ‖σ (α i₀)‖ * Real.exp (C₂ * B_max + C₃) := by gcongr
      _ ≤ (K_small + 1 + ‖σ (α i₀)‖) * Real.exp (C₂ * B_max + C₃) := by linarith
  · nlinarith [norm_nonneg (σ (α i₀)), hexp_pos]

end ThueMahlerSUnits

/-! ### 3. Unconditional Rank-One / Two-Logarithm Effective Siegel Exponent Bound -/

section RankOneEffectiveBound

/-- Explicit closed-form effective upper bound on exponents `k ≥ 1` satisfying
`‖σ ζ * (σ α) ^ k - 1‖ ≤ A * exp (-c * k)` where `ζ ^ d_ζ = 1` and `α` is not a root of unity. -/
noncomputable def rankOneSiegelBound {L : Type*} [Field L] [NumberField L]
    (σ : L →+* ℂ) (α : L) (d_ζ : ℕ) (A c : ℝ) : ℝ :=
  let C_L : ℝ :=
    laurentConst (Module.finrank ℚ L) * modifiedLogHeight σ α * modifiedLogHeight σ (-1)
  let C_B : ℝ := (2 + ‖Complex.log (σ α)‖) * (d_ζ : ℝ)
  let a₀ : ℝ := (Real.log (4 * (d_ζ : ℝ) * A) + 2 * C_L * (Real.log C_B + 20) ^ 2) / c
  let b₀ : ℝ := max (2 * C_L / c) 129
  2 * a₀ + 8 * b₀ * (Real.log (2 * b₀)) ^ 2

/-- Definitional unfolding lemma for `rankOneSiegelBound`. -/
theorem rankOneSiegelBound_def {L : Type*} [Field L] [NumberField L]
    (σ : L →+* ℂ) (α : L) (d_ζ : ℕ) (A c : ℝ) :
    rankOneSiegelBound σ α d_ζ A c =
      2 * ((Real.log (4 * (d_ζ : ℝ) * A) +
          2 * (laurentConst (Module.finrank ℚ L) * modifiedLogHeight σ α *
            modifiedLogHeight σ (-1)) *
          (Real.log ((2 + ‖Complex.log (σ α)‖) * (d_ζ : ℝ)) + 20) ^ 2) / c) +
        8 * max (2 * (laurentConst (Module.finrank ℚ L) * modifiedLogHeight σ α *
            modifiedLogHeight σ (-1)) / c) 129 *
          (Real.log (2 * max (2 * (laurentConst (Module.finrank ℚ L) * modifiedLogHeight σ α *
            modifiedLogHeight σ (-1)) / c) 129)) ^ 2 := by rfl

private lemma norm_pow_sub_one_le_two_mul {u : ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hu : ‖u - 1‖ ≤ 1 / (4 * (d : ℝ))) :
    ‖u ^ d - 1‖ ≤ 2 * (d : ℝ) * ‖u - 1‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu_norm : ‖u‖ ≤ 1 + 1 / (4 * (d : ℝ)) := by
    have h1 := norm_sub_norm_le u 1; rw [norm_one] at h1; linarith
  have hpow2 : (1 + 1 / (4 * (d : ℝ))) ^ d ≤ 2 := by
    have h1 : (1 + 1 / (4 * (d : ℝ))) ^ d ≤ Real.exp (1 / 4) := by
      calc (1 + 1 / (4 * (d : ℝ))) ^ d
          ≤ (Real.exp (1 / (4 * (d : ℝ)))) ^ d :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (1 / (4 * (d : ℝ)))]) d
        _ = Real.exp ((d : ℝ) * (1 / (4 * (d : ℝ)))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp (1 / 4) := by congr 1; field_simp [hd_pos.ne']
    refine le_trans h1 (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) ?_)
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_three]
  rw [← geom_sum_mul u d, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hbase_ge : (1 : ℝ) ≤ 1 + 1 / (4 * (d : ℝ)) := by
    linarith [show (0 : ℝ) ≤ 1 / (4 * (d : ℝ)) by positivity]
  calc ‖∑ j ∈ Finset.range d, u ^ j‖ ≤ ∑ j ∈ Finset.range d, ‖u‖ ^ j :=
        le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun j _ ↦ norm_pow u j))
    _ ≤ ∑ _j ∈ Finset.range d, (2 : ℝ) := Finset.sum_le_sum fun j hj ↦
        le_trans (pow_le_pow_left₀ (norm_nonneg u) hu_norm j)
          (le_trans (pow_le_pow_right₀ hbase_ge (Finset.mem_range.mp hj).le) hpow2)
    _ = 2 * (d : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Unconditional rank-one effective Siegel exponent bound (zero oracles): combining Laurent's
complex two-logarithm theorem `laurent_one_log_and_pi_I` with `pethoDeWeger_sq_log`. -/
theorem effective_rank_one_siegel_exponent_bound {L : Type*} [Field L] [NumberField L]
    (σ : L →+* ℂ) {α ζ : L} (hα : α ≠ 0) (hNoRoot : ∀ m : ℤ, m ≠ 0 → α ^ m ≠ 1)
    {d_ζ : ℕ} (hd : 1 ≤ d_ζ) (hζ : ζ ^ d_ζ = 1)
    {A c : ℝ} (hA : 1 ≤ A) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    (hineq : ‖σ ζ * (σ α) ^ k - 1‖ ≤ A * Real.exp (-c * (k : ℝ))) :
    (k : ℝ) ≤ rankOneSiegelBound σ α d_ζ A c := by
  set C_L : ℝ :=
    laurentConst (Module.finrank ℚ L) * modifiedLogHeight σ α * modifiedLogHeight σ (-1)
  set C_B : ℝ := (2 + ‖Complex.log (σ α)‖) * (d_ζ : ℝ)
  set a₀ : ℝ := (Real.log (4 * (d_ζ : ℝ) * A) + 2 * C_L * (Real.log C_B + 20) ^ 2) / c
  set b₀ : ℝ := max (2 * C_L / c) 129
  have hd_pos : (0 : ℝ) < (d_ζ : ℝ) := by exact_mod_cast hd
  have hd_ge : (1 : ℝ) ≤ (d_ζ : ℝ) := by exact_mod_cast hd
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC_L_nn : 0 ≤ C_L := mul_nonneg (mul_nonneg (by rw [laurentConst_def]; positivity)
    (modifiedLogHeight_nonneg σ α)) (modifiedLogHeight_nonneg σ (-1))
  have hlog4_pos : 0 ≤ Real.log (4 * (d_ζ : ℝ) * A) := Real.log_nonneg (by nlinarith)
  have h2CL_nn : 0 ≤ 2 * C_L * (Real.log C_B + 20) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC_L_nn) (sq_nonneg _)
  have ha₀_nn : 0 ≤ a₀ := div_nonneg (by linarith) hc.le
  have hb₀_gt : (128 : ℝ) < b₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb₀_term_nn : 0 ≤ 8 * b₀ * (Real.log (2 * b₀)) ^ 2 := by positivity
  by_cases hbig : 1 / (4 * (d_ζ : ℝ)) < A * Real.exp (-c * (k : ℝ))
  · have hexp_lt : Real.exp (c * (k : ℝ)) < 4 * (d_ζ : ℝ) * A := by
      have hmul := mul_lt_mul_of_pos_right hbig (Real.exp_pos (c * (k : ℝ)))
      rw [mul_assoc, ← Real.exp_add, show -c * (k : ℝ) + c * (k : ℝ) = 0 by ring, Real.exp_zero,
        mul_one] at hmul
      have hmul2 := mul_lt_mul_of_pos_left hmul (show (0 : ℝ) < 4 * (d_ζ : ℝ) by positivity)
      linarith [show 4 * (d_ζ : ℝ) * (1 / (4 * (d_ζ : ℝ)) * Real.exp (c * (k : ℝ))) =
        Real.exp (c * (k : ℝ)) by field_simp [hd_pos.ne']]
    have hck_lt : c * (k : ℝ) < Real.log (4 * (d_ζ : ℝ) * A) := by
      rw [← Real.log_exp (c * (k : ℝ))]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hk_le_a₀ : (k : ℝ) ≤ a₀ := (le_div_iff₀ hc).mpr (by linarith)
    rw [rankOneSiegelBound_def]
    change (k : ℝ) ≤ 2 * a₀ + 8 * b₀ * (Real.log (2 * b₀)) ^ 2; linarith
  · push Not at hbig
    set u : ℂ := σ ζ * (σ α) ^ k
    have hu_small : ‖u - 1‖ ≤ 1 / (4 * (d_ζ : ℝ)) := le_trans hineq hbig
    have hu_pow : u ^ d_ζ = (σ α) ^ (d_ζ * k) := by
      simp only [u, mul_pow, ← map_pow, hζ, map_one, one_mul, ← pow_mul, mul_comm k d_ζ]
    have hu_pow_sub := norm_pow_sub_one_le_two_mul hd hu_small
    have hu_pow_half : ‖u ^ d_ζ - 1‖ ≤ 1 / 2 := le_trans (le_trans hu_pow_sub
      (mul_le_mul_of_nonneg_left hu_small (by positivity)))
      (le_of_eq (by field_simp [hd_pos.ne']; ring))
    set z : ℂ := ((d_ζ * k : ℕ) : ℂ) * Complex.log (σ α)
    have hexp_z : Complex.exp z = u ^ d_ζ := by
      rw [hu_pow, Complex.exp_nat_mul, Complex.exp_log ((map_ne_zero σ).mpr hα)]
    obtain ⟨m, hm⟩ := exists_int_norm_add_two_pi_I_le_of_norm_cexp_sub_one_le
      (show ‖Complex.exp z - 1‖ ≤ 1 / 2 by rwa [hexp_z])
    rw [hexp_z] at hm
    set b₁ : ℤ := ((d_ζ * k : ℕ) : ℤ)
    set b₂ : ℤ := -2 * m
    set Λ : ℂ := (b₂ : ℂ) * (Real.pi * Complex.I) - (b₁ : ℂ) * Complex.log (σ α)
    have hΛ_eq : Λ = -(z + (2 * Real.pi * (m : ℂ)) * Complex.I) := by
      simp only [Λ, z, b₁, b₂]; push_cast; ring
    have hΛ_norm_le : ‖Λ‖ ≤ 3 * (d_ζ : ℝ) * A * Real.exp (-c * (k : ℝ)) := by
      rw [hΛ_eq, norm_neg]
      calc ‖z + (2 * Real.pi * (m : ℂ)) * Complex.I‖ ≤ (3 / 2 : ℝ) * ‖u ^ d_ζ - 1‖ := hm
        _ ≤ (3 / 2 : ℝ) * (2 * (d_ζ : ℝ) * (A * Real.exp (-c * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left (le_trans hu_pow_sub
              (mul_le_mul_of_nonneg_left hineq (by positivity))) (by norm_num)
        _ = 3 * (d_ζ : ℝ) * A * Real.exp (-c * (k : ℝ)) := by ring
    have hΛ_le_one : ‖Λ‖ ≤ 1 := by rw [hΛ_eq, norm_neg]; linarith
    have hb₁_ne : b₁ ≠ 0 := by
      have hnat : d_ζ * k ≠ 0 := (Nat.mul_pos hd hk).ne'
      exact Int.natCast_ne_zero.mpr hnat
    have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by
      have hz_eq : z = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hΛ_eq, neg_eq_zero] at h0; rw [eq_neg_of_add_eq_zero_left h0]; push_cast; ring
      have hu1 : u ^ d_ζ = 1 := by rw [← hexp_z, hz_eq, Complex.exp_int_mul_two_pi_mul_I]
      rw [hu_pow, ← map_pow] at hu1
      exact hNoRoot b₁ hb₁_ne (by
        rw [show b₁ = ((d_ζ * k : ℕ) : ℤ) from rfl, zpow_natCast]
        exact σ.injective (by rwa [map_one]))
    have hb₂_le : (b₂.natAbs : ℝ) ≤ (1 + ‖Complex.log (σ α)‖) * (d_ζ : ℝ) * (k : ℝ) := by
      have hpi_gt : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have h1 : (b₂.natAbs : ℝ) * Real.pi = ‖(b₂ : ℂ) * (Real.pi * Complex.I)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, ← Int.cast_abs, ← Int.natCast_natAbs]
        simp only [Int.cast_natCast]
      have hb1_norm : ‖(b₁ : ℂ)‖ = (d_ζ : ℝ) * (k : ℝ) := by
        have hcoe : (b₁ : ℂ) = (((d_ζ * k : ℕ) : ℝ) : ℂ) := by simp only [b₁]; push_cast; rfl
        rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
          Nat.cast_mul]
      have h3 : ‖(b₂ : ℂ) * (Real.pi * Complex.I)‖ ≤
          1 + (d_ζ : ℝ) * (k : ℝ) * ‖Complex.log (σ α)‖ := by
        rw [show (b₂ : ℂ) * (Real.pi * Complex.I) = Λ + (b₁ : ℂ) * Complex.log (σ α) by
          simp only [Λ]; ring]
        calc ‖Λ + (b₁ : ℂ) * Complex.log (σ α)‖ ≤ ‖Λ‖ + ‖(b₁ : ℂ) * Complex.log (σ α)‖ :=
              norm_add_le _ _
          _ ≤ 1 + (d_ζ : ℝ) * (k : ℝ) * ‖Complex.log (σ α)‖ := by rw [norm_mul, hb1_norm]; linarith
      nlinarith
    have h1 := one_le_finrank_mul_modifiedLogHeight σ (-1)
    have h2 := one_le_finrank_mul_modifiedLogHeight σ α
    have hB'_le : laurentBPrime σ α (-1) b₁.natAbs b₂.natAbs ≤ C_B * (k : ℝ) := by
      rw [laurentBPrime_def]
      have hb1_eq : (b₁.natAbs : ℝ) = (d_ζ : ℝ) * (k : ℝ) := by
        have hnat : b₁.natAbs = d_ζ * k := by simp only [b₁, Int.natAbs_natCast]
        rw [hnat, Nat.cast_mul]
      linarith [div_le_self (show (0 : ℝ) ≤ (b₁.natAbs : ℝ) by positivity) h1,
        div_le_self (show (0 : ℝ) ≤ (b₂.natAbs : ℝ) by positivity) h2,
        show C_B * (k : ℝ) = (d_ζ : ℝ) * (k : ℝ) +
          (1 + ‖Complex.log (σ α)‖) * (d_ζ : ℝ) * (k : ℝ) by simp only [C_B]; ring]
    have hB'_pos : 0 < laurentBPrime σ α (-1) b₁.natAbs b₂.natAbs := by
      rw [laurentBPrime_def]
      have hb1_pos : (0 : ℝ) < (b₁.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb₁_ne
      linarith [div_pos hb1_pos (by linarith : (0 : ℝ) < (Module.finrank ℚ L : ℝ) *
        modifiedLogHeight σ (-1)), div_nonneg (show (0 : ℝ) ≤ (b₂.natAbs : ℝ) by positivity)
        (by linarith : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) * modifiedLogHeight σ α)]
    have hCB_ge : (2 : ℝ) ≤ C_B := by have := norm_nonneg (Complex.log (σ α)); nlinarith
    have hlogCB_nn : 0 ≤ Real.log C_B := Real.log_nonneg (by linarith)
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge
    set M_L : ℝ := max (Real.log (laurentBPrime σ α (-1) b₁.natAbs b₂.natAbs)) laurentLogFloor
    have hmax_le : M_L ≤ (Real.log C_B + 20) + Real.log (k : ℝ) := by
      simp only [M_L, laurentLogFloor_def]
      refine max_le (le_trans (Real.log_le_log hB'_pos hB'_le) ?_) (by linarith)
      rw [Real.log_mul (by linarith) (by linarith)]; linarith
    have hmax_nn : 0 ≤ M_L := by
      simp only [M_L, laurentLogFloor_def]; exact le_trans (by norm_num) (le_max_right _ _)
    have hsq_le : M_L ^ 2 ≤ 2 * (Real.log C_B + 20) ^ 2 + 2 * (Real.log (k : ℝ)) ^ 2 := by
      have h1' : M_L ^ 2 ≤ ((Real.log C_B + 20) + Real.log (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hmax_nn hmax_le 2
      nlinarith [sq_nonneg ((Real.log C_B + 20) - Real.log (k : ℝ))]
    have hlaur : -C_L * M_L ^ 2 ≤ Real.log ‖Λ‖ := by
      simpa only [C_L, M_L, neg_mul] using laurent_one_log_and_pi_I σ hα hNoRoot hb₁_ne hΛ_ne
    have hlogΛ_ub : Real.log ‖Λ‖ ≤ Real.log (4 * (d_ζ : ℝ) * A) - c * (k : ℝ) := by
      have h1' := Real.log_le_log (norm_pos_iff.mpr hΛ_ne) hΛ_norm_le
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1'
      have h34 : Real.log (3 * (d_ζ : ℝ) * A) ≤ Real.log (4 * (d_ζ : ℝ) * A) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have hCL_sq : C_L * M_L ^ 2 ≤
        2 * C_L * (Real.log C_B + 20) ^ 2 + 2 * C_L * (Real.log (k : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_le hC_L_nn
      linarith
    have hck : c * (k : ℝ) ≤ (Real.log (4 * (d_ζ : ℝ) * A) + 2 * C_L * (Real.log C_B + 20) ^ 2) +
        (2 * C_L) * (Real.log (k : ℝ)) ^ 2 := by linarith
    have hk_boot : (k : ℝ) ≤ a₀ + b₀ * (Real.log (k : ℝ)) ^ 2 := by
      have hdiv : (k : ℝ) ≤ a₀ + (2 * C_L / c) * (Real.log (k : ℝ)) ^ 2 := by
        rw [show a₀ + (2 * C_L / c) * (Real.log (k : ℝ)) ^ 2 =
            ((Real.log (4 * (d_ζ : ℝ) * A) + 2 * C_L * (Real.log C_B + 20) ^ 2) +
              (2 * C_L) * (Real.log (k : ℝ)) ^ 2) / c by simp only [a₀]; ring]
        exact (le_div_iff₀ hc).mpr (by linarith [hck])
      have hb_le : (2 * C_L / c) * (Real.log (k : ℝ)) ^ 2 ≤ b₀ * (Real.log (k : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left (2 * C_L / c) 129) (sq_nonneg _)
      linarith
    rw [rankOneSiegelBound_def]
    exact pethoDeWeger_sq_log ha₀_nn hb₀_gt hk_boot

end RankOneEffectiveBound

section Witnesses

/- Concrete non-vacuity witness for `HasEffectiveLogFormBound` on `ℚ` with generators `(2, 3)`
via Laurent's two-logarithm theorem. -/
example :
    ∃ C > 0, HasEffectiveLogFormBound (Complex.ofRealHom.comp (Rat.castHom ℝ)) ![(2 : ℚ), 3] C 2 :=
  ⟨400 * laurentConst (Module.finrank ℚ ℚ) *
      modifiedLogHeightReal (Rat.castHom ℝ) (2 : ℚ) *
      modifiedLogHeightReal (Rat.castHom ℝ) (3 : ℚ) + 1,
    by
      have h1 : 0 ≤ laurentConst (Module.finrank ℚ ℚ) := by rw [laurentConst_def]; positivity
      have h2 := modifiedLogHeightReal_nonneg (Rat.castHom ℝ) (2 : ℚ)
      have h3 := modifiedLogHeightReal_nonneg (Rat.castHom ℝ) (3 : ℚ)
      positivity,
    hasEffectiveLogFormBound_of_laurent_two_log (Rat.castHom ℝ)
      (by norm_num) (by norm_num) two_three_mul_independent⟩

end Witnesses

end PaperLib.NumberField.BakerThueMahler
