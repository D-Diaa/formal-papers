/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Analytic.WeightedPowerSeries.Weierstrass
public import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Differential Calculus, Substitution Bounds, and Quantitative Inversion in Weighted Power Series

This module develops formal differential calculus, shrinking-radius Cauchy derivative estimates,
jet seminorms, order-$M$ tail decay and truncation contractivity, formal substitution norm
estimates, and quantitative Neumann-series inversion on weighted $\ell^1$ and polydisk $\ell^1$
Banach algebras of formal power series under standard Lean axioms.

## Main declarations

- **Formal chain rules and mixed partial derivatives (`PaperLib.MvPowerSeries`)**:
  `PaperLib.MvPowerSeries.pderiv_powerSeries_subst`,
  `PaperLib.MvPowerSeries.pderiv_mvPowerSeries_subst` (complementing `PowerSeries.pderiv_subst`
  and `MvPowerSeries.pderiv_subst`), `PaperLib.MvPowerSeries.mixedPartial`,
  `PaperLib.MvPowerSeries.coeff_mixedPartial`, `PaperLib.MvPowerSeries.constantCoeff_mixedPartial`,
  `PaperLib.MvPowerSeries.mixedPartial_zero`, `PaperLib.MvPowerSeries.mixedPartial_single_one`,
  `PaperLib.MvPowerSeries.mixedPartial_add_index`, `PaperLib.MvPowerSeries.mixedPartial_comm`, and
  linearity (`PaperLib.MvPowerSeries.mixedPartial_add`, `PaperLib.MvPowerSeries.mixedPartial_neg`,
  `PaperLib.MvPowerSeries.mixedPartial_sub`, `PaperLib.MvPowerSeries.mixedPartial_smul`).
- **Cauchy derivative estimates (`PaperLib.PowerSeries`)**:
  `PaperLib.PowerSeries.hasWeightedL1_iterate_derivative`,
  `PaperLib.PowerSeries.weightedL1Norm_iterate_derivative_le`,
  `PaperLib.PowerSeries.weightedL1Norm_iterate_derivative_le_succ`,
  `PaperLib.PowerSeries.hasWeightedL1_derivative`,
  `PaperLib.PowerSeries.weightedL1Norm_derivative_le`,
  `PaperLib.PowerSeries.hasPolydiskL1_mixedPartial`,
  `PaperLib.PowerSeries.polydiskL1Norm_mixedPartial_le`,
  `PaperLib.PowerSeries.polydiskL1Norm_mixedPartial_le_succ`,
  `PaperLib.PowerSeries.polydiskL1Norm_const_mixedPartial_le`,
  `PaperLib.PowerSeries.hasPolydiskL1_pderiv`, and
  `PaperLib.PowerSeries.polydiskL1Norm_pderiv_le`.
- **Jet norms (`PaperLib.PowerSeries`)**:
  `PaperLib.PowerSeries.jetWeightedL1Norm`, `PaperLib.PowerSeries.jetPolydiskL1Norm`, component
  bounds `PaperLib.PowerSeries.weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm` and
  `PaperLib.PowerSeries.polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm`, monotonicity in radius
  and jet order, seminorm properties, and shrinking-radius Cauchy jet bounds
  `PaperLib.PowerSeries.jetWeightedL1Norm_scale_le`,
  `PaperLib.PowerSeries.jetPolydiskL1Norm_scale_le`,
  `PaperLib.PowerSeries.jetPolydiskL1Norm_scale_le_of_le`, and
  `PaperLib.PowerSeries.jetPolydiskL1Norm_const_scale_le`.
- **Order-$M$ tail decay and truncation contractivity (`PaperLib.PowerSeries`)**:
  `PaperLib.PowerSeries.HasWeightedL1.tTrunc`,
  `PaperLib.PowerSeries.weightedL1Norm_tTrunc_le`,
  `PaperLib.PowerSeries.weightedL1Norm_sub_tTrunc_le`,
  `PaperLib.PowerSeries.weightedL1Norm_geomWeight_scale_le_of_coeff_eq_zero`,
  `PaperLib.PowerSeries.weightedL1Norm_geomWeight_sub_tTrunc_scale_le`,
  `PaperLib.PowerSeries.hasPolydiskL1_truncTotal`,
  `PaperLib.PowerSeries.polydiskL1Norm_truncTotal_le`,
  `PaperLib.PowerSeries.polydiskL1Norm_sub_truncTotal_le`,
  `PaperLib.PowerSeries.polydiskL1Norm_scale_le_of_coeff_eq_zero`, and
  `PaperLib.PowerSeries.polydiskL1Norm_sub_truncTotal_scale_le`.
- **Formal substitution norm bounds (`PaperLib.PowerSeries`)**:
  `PaperLib.PowerSeries.hasPolydiskL1_pow`, `PaperLib.PowerSeries.polydiskL1Norm_pow_le`,
  `PaperLib.PowerSeries.hasPolydiskL1_subst_of_le`,
  `PaperLib.PowerSeries.polydiskL1Norm_subst_le`,
  `PaperLib.PowerSeries.hasPolydiskL1_mvSubst_of_le`,
  `PaperLib.PowerSeries.polydiskL1Norm_mvSubst_le`,
  `PaperLib.PowerSeries.hasWeightedL1_subst_of_le`, and
  `PaperLib.PowerSeries.weightedL1Norm_subst_le`.
- **Quantitative Neumann-series inversion and sharpness (`PaperLib.PowerSeries`)**:
  `PaperLib.PowerSeries.isUnit_and_weightedL1Norm_inverse_le`,
  `PaperLib.PowerSeries.isUnit_and_polydiskL1Norm_inverse_le`, and the equality-attaining witness
  `PaperLib.PowerSeries.polydiskL1Norm_inverse_one_sub_X_eq`.

## References

- S. Grabiner, *Weighted Shifts and Banach Algebras of Power Series*, Amer. J. Math. **97** (1975),
  no. 1, 16–42.
- G. N. Raney, *Functional Composition Patterns and Power Series Reversion*, Trans. Amer. Math.
  Soc. **94** (1960), 441–451.
- W. Balser, *Formal Power Series and Linear Systems of Meromorphic Ordinary Differential
  Equations*, Springer, 2000.
-/

public section

noncomputable section

open Finset Filter Topology
open scoped ENNReal

/-! ### Formal chain rules and mixed partial derivatives -/

namespace PaperLib.MvPowerSeries

section ChainRule

/-- Formal chain rule for substituting a constant-term-free multivariate formal power series `g`
into a univariate formal power series `q`:
`pderiv i (q.subst g) = (derivative q).subst g * pderiv i g`. -/
theorem pderiv_powerSeries_subst {σ R : Type*} [CommRing R] {i : σ} {g : _root_.MvPowerSeries σ R}
    (hg : _root_.MvPowerSeries.constantCoeff g = 0) (q : _root_.PowerSeries R) :
    _root_.MvPowerSeries.pderiv i (_root_.PowerSeries.subst g q) =
      _root_.PowerSeries.subst g (_root_.PowerSeries.derivative q) *
        _root_.MvPowerSeries.pderiv i g :=
  _root_.PowerSeries.pderiv_subst (_root_.PowerSeries.HasSubst.of_constantCoeff_zero hg) q i

/-- Formal chain rule for substituting a finite tuple `g` of constant-term-free multivariate
formal power series into a multivariate formal power series `F`:
`pderiv i (F.subst g) = ∑ j, (pderiv j F).subst g * pderiv i (g j)`. -/
theorem pderiv_mvPowerSeries_subst {σ τ R : Type*} [CommRing R] [Fintype τ] {i : σ}
    {g : τ → _root_.MvPowerSeries σ R} (hg : ∀ j, _root_.MvPowerSeries.constantCoeff (g j) = 0)
    (F : _root_.MvPowerSeries τ R) :
    _root_.MvPowerSeries.pderiv i (_root_.MvPowerSeries.subst g F) =
      ∑ j : τ, _root_.MvPowerSeries.subst g (_root_.MvPowerSeries.pderiv j F) *
        _root_.MvPowerSeries.pderiv i (g j) :=
  _root_.MvPowerSeries.pderiv_subst (_root_.MvPowerSeries.hasSubst_of_constantCoeff_zero hg) F i

end ChainRule

section MixedPartial

/-- The formal mixed partial derivative $\partial^\alpha f$ of a multivariate formal power series
indexed by a multi-index `α : σ →₀ ℕ`, multiplying `coeff (m + α) f` by
`∏ i, (m i + 1).ascFactorial (α i)`. -/
@[expose]
def mixedPartial {σ R : Type*} [Fintype σ] [CommSemiring R] (α : σ →₀ ℕ)
    (f : _root_.MvPowerSeries σ R) : _root_.MvPowerSeries σ R :=
  fun m ↦ (∏ i : σ, ((m i + 1).ascFactorial (α i) : R)) * _root_.MvPowerSeries.coeff (m + α) f

theorem mixedPartial_def {σ R : Type*} [Fintype σ] [CommSemiring R] (α : σ →₀ ℕ)
    (f : _root_.MvPowerSeries σ R) :
    mixedPartial α f =
      fun m ↦ (∏ i : σ, ((m i + 1).ascFactorial (α i) : R)) * _root_.MvPowerSeries.coeff (m +
        α) f :=
  rfl

@[simp]
theorem coeff_mixedPartial {σ R : Type*} [Fintype σ] [CommSemiring R] (α : σ →₀ ℕ)
    (f : _root_.MvPowerSeries σ R) (m : σ →₀ ℕ) :
    _root_.MvPowerSeries.coeff m (mixedPartial α f) =
      (∏ i : σ, ((m i + 1).ascFactorial (α i) : R)) * _root_.MvPowerSeries.coeff (m + α) f :=
  rfl

@[simp]
theorem constantCoeff_mixedPartial {σ R : Type*} [Fintype σ] [CommSemiring R] (α : σ →₀ ℕ)
    (f : _root_.MvPowerSeries σ R) :
    _root_.MvPowerSeries.constantCoeff (mixedPartial α f) =
      (∏ i : σ, ((α i).factorial : R)) * _root_.MvPowerSeries.coeff α f := by
  rw [← _root_.MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_mixedPartial, zero_add]
  simp [Nat.one_ascFactorial]

/-- The order-zero mixed partial derivative is the identity. -/
@[simp]
theorem mixedPartial_zero {σ R : Type*} [Fintype σ] [CommSemiring R]
    (f : _root_.MvPowerSeries σ R) : mixedPartial 0 f = f := by
  ext m; simp

/-- Differentiating with respect to a unit basis multi-index `Finsupp.single i 1` agrees with
`MvPowerSeries.pderiv i`. -/
@[simp]
theorem mixedPartial_single_one {σ R : Type*} [Fintype σ] [CommSemiring R] (i : σ)
    (f : _root_.MvPowerSeries σ R) :
    mixedPartial (Finsupp.single i 1) f = _root_.MvPowerSeries.pderiv i f := by
  classical
  ext m
  rw [coeff_mixedPartial, _root_.MvPowerSeries.coeff_pderiv,
    Finset.prod_eq_single i (fun j _ hji ↦ by simp [Finsupp.single_eq_of_ne hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp [Nat.ascFactorial_succ, mul_comm]

/-- Composition law for formal mixed partial derivatives:
`mixedPartial (α + β) f = mixedPartial α (mixedPartial β f)`. -/
theorem mixedPartial_add_index {σ R : Type*} [Fintype σ] [CommSemiring R] (α β : σ →₀ ℕ)
    (f : _root_.MvPowerSeries σ R) :
    mixedPartial (α + β) f = mixedPartial α (mixedPartial β f) := by
  ext m
  rw [coeff_mixedPartial, coeff_mixedPartial, coeff_mixedPartial, ← mul_assoc, add_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.add_apply]
  rw [← Nat.cast_mul, show m i + α i + 1 = m i + 1 + α i by omega,
    Nat.ascFactorial_mul_ascFactorial]

/-- Formal mixed partial derivatives commute:
`mixedPartial α (mixedPartial β f) = mixedPartial β (mixedPartial α f)`. -/
theorem mixedPartial_comm {σ R : Type*} [Fintype σ] [CommSemiring R] (α β : σ →₀ ℕ)
    (f : _root_.MvPowerSeries σ R) :
    mixedPartial α (mixedPartial β f) = mixedPartial β (mixedPartial α f) := by
  rw [← mixedPartial_add_index, add_comm, mixedPartial_add_index]

@[simp]
theorem mixedPartial_zero_right {σ R : Type*} [Fintype σ] [CommSemiring R] (α : σ →₀ ℕ) :
    mixedPartial α (0 : _root_.MvPowerSeries σ R) = 0 := by
  ext m; simp

@[simp]
theorem mixedPartial_add {σ R : Type*} [Fintype σ] [CommSemiring R] (α : σ →₀ ℕ)
    (f g : _root_.MvPowerSeries σ R) :
    mixedPartial α (f + g) = mixedPartial α f + mixedPartial α g := by
  ext m; simp [mul_add]

@[simp]
theorem mixedPartial_neg {σ R : Type*} [Fintype σ] [CommRing R] (α : σ →₀ ℕ)
    (f : _root_.MvPowerSeries σ R) :
    mixedPartial α (-f) = -mixedPartial α f := by
  ext m; simp

@[simp]
theorem mixedPartial_sub {σ R : Type*} [Fintype σ] [CommRing R] (α : σ →₀ ℕ)
    (f g : _root_.MvPowerSeries σ R) :
    mixedPartial α (f - g) = mixedPartial α f - mixedPartial α g := by
  ext m; simp [mul_sub]

@[simp]
theorem mixedPartial_smul {σ A R : Type*} [Fintype σ] [Semiring A] [CommSemiring R]
    [Module A R] [IsScalarTower A R R] [SMulCommClass A R R] (α : σ →₀ ℕ) (c : A)
    (f : _root_.MvPowerSeries σ R) :
    mixedPartial α (c • f) = c • mixedPartial α f := by
  ext m; simp [mul_smul_comm]

end MixedPartial

end PaperLib.MvPowerSeries

/-! ### Cauchy derivative bounds, jet norms, tail decay, substitution, and Neumann inversion -/

namespace PaperLib.PowerSeries

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hga

private lemma tsum_comp_le_of_injective {α β : Type*} {u : β → ℝ} (hu0 : ∀ b, 0 ≤ u b)
    (hu : Summable u) {e : α → β} (he : Function.Injective e) :
    Summable (fun a ↦ u (e a)) ∧ (∑' a, u (e a)) ≤ ∑' b, u b := by
  classical
  have hue : Summable (fun a ↦ u (e a)) := hu.comp_injective he
  refine ⟨hue, hue.tsum_le_of_sum_le fun s ↦ ?_⟩
  rw [← Finset.sum_image (f := u) (g := e) fun _ _ _ _ h ↦ he h]
  exact hu.sum_le_tsum (s.image e) fun b _ ↦ hu0 b

private lemma ascFactorial_mul_pow_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k m : ℕ) :
    ((k + 1).ascFactorial m : ℝ) * γ ^ k ≤ (m.factorial : ℝ) * (1 - γ)⁻¹ ^ m := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hbinom : (1 - γ) ^ m * γ ^ k * ((k + m).choose m : ℝ) ≤ 1 := by
    have hmem : m ∈ Finset.range (k + m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left m k))
    have hle := Finset.single_le_sum
      (f := fun j ↦ (1 - γ) ^ j * γ ^ (k + m - j) * ((k + m).choose j : ℝ))
      (fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg h1γ.le _) (pow_nonneg hγ0 _))
        (Nat.cast_nonneg _)) hmem
    rw [← add_pow, sub_add_cancel, one_pow] at hle
    simpa [Nat.add_sub_cancel] using hle
  have hcancel : (1 - γ) ^ m * (1 - γ)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h1γ.ne', one_pow]
  have hchoose : ((k + m).choose m : ℝ) * γ ^ k ≤ (1 - γ)⁻¹ ^ m :=
    calc ((k + m).choose m : ℝ) * γ ^ k
        = (((k + m).choose m : ℝ) * γ ^ k) * ((1 - γ) ^ m * (1 - γ)⁻¹ ^ m) := by
          rw [hcancel, mul_one]
      _ = ((1 - γ) ^ m * γ ^ k * ((k + m).choose m : ℝ)) * (1 - γ)⁻¹ ^ m := by ring
      _ ≤ 1 * (1 - γ)⁻¹ ^ m :=
          mul_le_mul_of_nonneg_right hbinom (pow_nonneg (inv_nonneg.mpr h1γ.le) m)
      _ = (1 - γ)⁻¹ ^ m := one_mul _
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)

private lemma prod_factorial_le_factorial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ≤ (∑ i ∈ s, f i).factorial := by
  classical
  have hmul : ∀ x y : ℕ, x.factorial * y.factorial ≤ (x + y).factorial := by
    intro x y
    induction y with
    | zero => simp
    | succ y ih =>
      have hxy : x + (y + 1) = (x + y) + 1 := by omega
      rw [hxy, Nat.factorial_succ y, Nat.factorial_succ (x + y)]
      calc x.factorial * ((y + 1) * y.factorial)
          = (y + 1) * (x.factorial * y.factorial) := by ring
        _ ≤ (x + y + 1) * (x + y).factorial := Nat.mul_le_mul (by omega) ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (hmul (f a) _)

section CauchyBounds

private lemma iterate_derivative_weightedL1_and_le {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (m : ℕ) {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    HasWeightedL1 (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative^[m] q) ∧
      weightedL1Norm (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative^[m] q) ≤
        (m.factorial : ℝ) * ((1 - γ) * ρ)⁻¹ ^ m * weightedL1Norm (geomWeight ρ) q := by
  let C : ℝ := (m.factorial : ℝ) * ((1 - γ) * ρ)⁻¹ ^ m
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (inv_nonneg.mpr (mul_pos h1γ hρ).le) m)
  let u : ℕ → ℝ := fun j ↦ ‖_root_.PowerSeries.coeff j q‖ * geomWeight ρ j
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le j)
  obtain ⟨hshift_sum, hshift_le⟩ :=
    tsum_comp_le_of_injective hu0 hq (add_left_injective m)
  have hterm : ∀ k : ℕ,
      ‖_root_.PowerSeries.coeff k (_root_.PowerSeries.derivative^[m] q)‖ * geomWeight (γ * ρ) k ≤
        C * u (k + m) := by
    intro k
    rw [_root_.PowerSeries.coeff_iterate_derivative, norm_mul, Complex.norm_natCast, geomWeight_def,
      mul_pow]
    have hρk : ρ ^ k = ρ⁻¹ ^ m * geomWeight ρ (k + m) := by
      rw [geomWeight_def, pow_add, mul_comm (ρ ^ k), ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hρ.ne', one_pow, one_mul]
    calc ((k + 1).ascFactorial m : ℝ) * ‖_root_.PowerSeries.coeff (k + m) q‖ * (γ ^ k * ρ ^ k)
        = (((k + 1).ascFactorial m : ℝ) * γ ^ k) *
            (ρ⁻¹ ^ m * (‖_root_.PowerSeries.coeff (k + m) q‖ * geomWeight ρ (k + m))) := by
          rw [hρk]; ring
      _ ≤ ((m.factorial : ℝ) * (1 - γ)⁻¹ ^ m) * (ρ⁻¹ ^ m * u (k + m)) :=
          mul_le_mul (ascFactorial_mul_pow_le hγ0 hγ1 k m) le_rfl
            (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) m) (hu0 (k + m)))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr h1γ.le) m))
      _ = C * u (k + m) := by dsimp [C]; rw [mul_inv, mul_pow]; ring
  have hsum : HasWeightedL1 (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative^[m] q) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg hγ0 hρ.le) k))
      hterm (hshift_sum.mul_left C)
  refine ⟨hsum, ?_⟩
  calc weightedL1Norm (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative^[m] q)
      ≤ ∑' k : ℕ, C * u (k + m) := hsum.tsum_le_tsum hterm (hshift_sum.mul_left C)
    _ = C * ∑' k : ℕ, u (k + m) := tsum_mul_left
    _ ≤ C * weightedL1Norm (geomWeight ρ) q := mul_le_mul_of_nonneg_left hshift_le hC0

/-- Shrinking-radius summability of iterated formal derivatives in `weightedL1Norm`. -/
theorem hasWeightedL1_iterate_derivative {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (m : ℕ) {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    HasWeightedL1 (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative^[m] q) :=
  (iterate_derivative_weightedL1_and_le hρ hγ0 hγ1 m hq).1

/-- Quantitative Cauchy bound for the `m`-th formal derivative on `geomWeight (γ * ρ)`. -/
theorem weightedL1Norm_iterate_derivative_le {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (m : ℕ) {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    weightedL1Norm (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative^[m] q) ≤
      (m.factorial : ℝ) * ((1 - γ) * ρ)⁻¹ ^ m * weightedL1Norm (geomWeight ρ) q :=
  (iterate_derivative_weightedL1_and_le hρ hγ0 hγ1 m hq).2

/-- Weakened `(1 - γ)⁻¹ ^ (m + 1) * ρ⁻¹ ^ m` form of the univariate Cauchy derivative bound. -/
theorem weightedL1Norm_iterate_derivative_le_succ {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (m : ℕ) {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    weightedL1Norm (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative^[m] q) ≤
      (m.factorial : ℝ) * (1 - γ)⁻¹ ^ (m + 1) * ρ⁻¹ ^ m *
        weightedL1Norm (geomWeight ρ) q := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1le : 1 ≤ (1 - γ)⁻¹ := one_le_inv₀ h1γ |>.mpr (sub_le_self 1 hγ0)
  refine (weightedL1Norm_iterate_derivative_le hρ hγ0 hγ1 m hq).trans ?_
  rw [mul_inv, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (inv_nonneg.mpr hρ.le) m))
    (tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le j))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1le (Nat.le_succ m)) (Nat.cast_nonneg _)

/-- Shrinking-radius summability of the first formal derivative in `weightedL1Norm`. -/
theorem hasWeightedL1_derivative {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    HasWeightedL1 (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative q) := by
  simpa using hasWeightedL1_iterate_derivative hρ hγ0 hγ1 1 hq

/-- Quantitative Cauchy bound for the first formal derivative in `weightedL1Norm`. -/
theorem weightedL1Norm_derivative_le {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    weightedL1Norm (geomWeight (γ * ρ)) (_root_.PowerSeries.derivative q) ≤
      ((1 - γ) * ρ)⁻¹ * weightedL1Norm (geomWeight ρ) q := by
  simpa using weightedL1Norm_iterate_derivative_le hρ hγ0 hγ1 1 hq

private lemma mixedPartial_polydiskL1_and_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : Fin n →₀ ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    HasPolydiskL1 (fun i ↦ γ * r i) (PaperLib.MvPowerSeries.mixedPartial α f) ∧
      polydiskL1Norm (fun i ↦ γ * r i) (PaperLib.MvPowerSeries.mixedPartial α f) ≤
        (∏ i : Fin n, ((α i).factorial : ℝ) * ((1 - γ) * r i)⁻¹ ^ (α i)) *
          polydiskL1Norm r f := by
  let C : ℝ := ∏ i : Fin n, ((α i).factorial : ℝ) * ((1 - γ) * r i)⁻¹ ^ (α i)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC0 : 0 ≤ C := Finset.prod_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (mul_pos h1γ (hr i)).le) _)
  let u : (Fin n →₀ ℕ) → ℝ := fun m ↦ ‖_root_.MvPowerSeries.coeff m f‖ * polydiskWeight r m
  have hu0 : ∀ m, 0 ≤ u m := fun m ↦
    mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg (fun i ↦ (hr i).le) m)
  obtain ⟨hshift_sum, hshift_le⟩ :=
    tsum_comp_le_of_injective hu0 hf (add_left_injective α)
  have hterm : ∀ m : Fin n →₀ ℕ,
      ‖_root_.MvPowerSeries.coeff m (PaperLib.MvPowerSeries.mixedPartial α f)‖ *
          polydiskWeight (fun i ↦ γ * r i) m ≤ C * u (m + α) := by
    intro m
    rw [PaperLib.MvPowerSeries.coeff_mixedPartial, norm_mul, norm_prod]
    have hprod : (∏ i : Fin n, ‖((m i + 1).ascFactorial (α i) : ℂ)‖) *
          polydiskWeight (fun i ↦ γ * r i) m ≤
        C * polydiskWeight r (m + α) := by
      have hLHS : (∏ i : Fin n, ‖((m i + 1).ascFactorial (α i) : ℂ)‖) *
            polydiskWeight (fun i ↦ γ * r i) m =
          ∏ i : Fin n, ‖((m i + 1).ascFactorial (α i) : ℂ)‖ * (γ * r i) ^ (m i) := by
        rw [polydiskWeight_def, Finset.prod_mul_distrib]
      have hRHS : C * polydiskWeight r (m + α) =
          ∏ i : Fin n, (((α i).factorial : ℝ) * ((1 - γ) * r i)⁻¹ ^ (α i)) *
            r i ^ ((m + α) i) := by
        rw [polydiskWeight_def, ← Finset.prod_mul_distrib]
      rw [hLHS, hRHS]
      refine prod_le_prod_nonneg Finset.univ
        (fun i _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg hγ0 (hr i).le) _))
        fun i _ ↦ ?_
      rw [Complex.norm_natCast, mul_pow, Finsupp.add_apply]
      have hri : r i ^ (m i) = (r i)⁻¹ ^ (α i) * r i ^ (m i + α i) := by
        rw [pow_add, mul_comm (r i ^ (m i)), ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (hr i).ne', one_pow, one_mul]
      calc ((m i + 1).ascFactorial (α i) : ℝ) * (γ ^ (m i) * r i ^ (m i))
          = (((m i + 1).ascFactorial (α i) : ℝ) * γ ^ (m i)) *
              ((r i)⁻¹ ^ (α i) * r i ^ (m i + α i)) := by rw [hri]; ring
        _ ≤ (((α i).factorial : ℝ) * (1 - γ)⁻¹ ^ (α i)) *
              ((r i)⁻¹ ^ (α i) * r i ^ (m i + α i)) :=
            mul_le_mul_of_nonneg_right (ascFactorial_mul_pow_le hγ0 hγ1 (m i) (α i))
              (mul_nonneg (pow_nonneg (inv_nonneg.mpr (hr i).le) _) (pow_nonneg (hr i).le _))
        _ = (((α i).factorial : ℝ) * ((1 - γ) * r i)⁻¹ ^ (α i)) * r i ^ (m i + α i) := by
            rw [mul_inv, mul_pow]; ring
    calc (∏ i : Fin n, ‖((m i + 1).ascFactorial (α i) : ℂ)‖) *
            ‖_root_.MvPowerSeries.coeff (m + α) f‖ * polydiskWeight (fun i ↦ γ * r i) m
        = ((∏ i : Fin n, ‖((m i + 1).ascFactorial (α i) : ℂ)‖) *
            polydiskWeight (fun i ↦ γ * r i) m) * ‖_root_.MvPowerSeries.coeff (m + α) f‖ := by ring
      _ ≤ (C * polydiskWeight r (m + α)) * ‖_root_.MvPowerSeries.coeff (m + α) f‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = C * u (m + α) := by dsimp [u]; ring
  have hsum : HasPolydiskL1 (fun i ↦ γ * r i) (PaperLib.MvPowerSeries.mixedPartial α f) :=
    Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (norm_nonneg _)
        (polydiskWeight_nonneg (fun i ↦ mul_nonneg hγ0 (hr i).le) m))
      hterm (hshift_sum.mul_left C)
  refine ⟨hsum, ?_⟩
  calc polydiskL1Norm (fun i ↦ γ * r i) (PaperLib.MvPowerSeries.mixedPartial α f)
      ≤ ∑' m : Fin n →₀ ℕ, C * u (m + α) := hsum.tsum_le_tsum hterm (hshift_sum.mul_left C)
    _ = C * ∑' m : Fin n →₀ ℕ, u (m + α) := tsum_mul_left
    _ ≤ C * polydiskL1Norm r f := mul_le_mul_of_nonneg_left hshift_le hC0

/-- Shrinking-radius summability of formal mixed partial derivatives in `polydiskL1Norm`. -/
theorem hasPolydiskL1_mixedPartial {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : Fin n →₀ ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    HasPolydiskL1 (fun i ↦ γ * r i) (PaperLib.MvPowerSeries.mixedPartial α f) :=
  (mixedPartial_polydiskL1_and_le hr hγ0 hγ1 α hf).1

/-- Quantitative Cauchy bound for formal mixed partial derivatives in `polydiskL1Norm`. -/
theorem polydiskL1Norm_mixedPartial_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : Fin n →₀ ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    polydiskL1Norm (fun i ↦ γ * r i) (PaperLib.MvPowerSeries.mixedPartial α f) ≤
      (∏ i : Fin n, ((α i).factorial : ℝ) * ((1 - γ) * r i)⁻¹ ^ (α i)) *
        polydiskL1Norm r f :=
  (mixedPartial_polydiskL1_and_le hr hγ0 hγ1 α hf).2

/-- Weakened `(1 - γ)⁻¹ ^ (α i + 1) * (r i)⁻¹ ^ (α i)` form of the multivariate Cauchy bound. -/
theorem polydiskL1Norm_mixedPartial_le_succ {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : Fin n →₀ ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    polydiskL1Norm (fun i ↦ γ * r i) (PaperLib.MvPowerSeries.mixedPartial α f) ≤
      (∏ i : Fin n, ((α i).factorial : ℝ) * (1 - γ)⁻¹ ^ (α i + 1) * (r i)⁻¹ ^ (α i)) *
        polydiskL1Norm r f := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1le : 1 ≤ (1 - γ)⁻¹ := one_le_inv₀ h1γ |>.mpr (sub_le_self 1 hγ0)
  refine (polydiskL1Norm_mixedPartial_le hr hγ0 hγ1 α hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (polydiskL1Norm_nonneg (fun i ↦ (hr i).le) f)
  refine prod_le_prod_nonneg Finset.univ
    (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (inv_nonneg.mpr (mul_pos h1γ (hr i)).le) _)) fun i _ ↦ ?_
  rw [mul_inv, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1le (Nat.le_succ (α i))) (Nat.cast_nonneg _))
    (pow_nonneg (inv_nonneg.mpr (hr i).le) _)

/-- Isotropic Cauchy bound for formal mixed partial derivatives on equal radii `fun _ ↦ ρ`. -/
theorem polydiskL1Norm_const_mixedPartial_le {n : ℕ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (α : Fin n →₀ ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 (fun _ ↦ ρ) f) :
    polydiskL1Norm (fun _ ↦ γ * ρ) (PaperLib.MvPowerSeries.mixedPartial α f) ≤
      (∏ i : Fin n, ((α i).factorial : ℝ)) * ((1 - γ) * ρ)⁻¹ ^ (∑ i : Fin n, α i) *
        polydiskL1Norm (fun _ ↦ ρ) f := by
  refine (polydiskL1Norm_mixedPartial_le (fun _ ↦ hρ) hγ0 hγ1 α hf).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Shrinking-radius summability of a first-order partial derivative `MvPowerSeries.pderiv i`. -/
theorem hasPolydiskL1_pderiv {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i : Fin n) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    HasPolydiskL1 (fun j ↦ γ * r j) (_root_.MvPowerSeries.pderiv i f) := by
  rw [← PaperLib.MvPowerSeries.mixedPartial_single_one]
  exact hasPolydiskL1_mixedPartial hr hγ0 hγ1 (Finsupp.single i 1) hf

/-- Quantitative Cauchy bound for a first-order partial derivative `MvPowerSeries.pderiv i`. -/
theorem polydiskL1Norm_pderiv_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i : Fin n) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    polydiskL1Norm (fun j ↦ γ * r j) (_root_.MvPowerSeries.pderiv i f) ≤
      ((1 - γ) * r i)⁻¹ * polydiskL1Norm r f := by
  rw [← PaperLib.MvPowerSeries.mixedPartial_single_one]
  refine (polydiskL1Norm_mixedPartial_le hr hγ0 hγ1 (Finsupp.single i 1) hf).trans_eq ?_
  rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Finsupp.single_eq_of_ne hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

end CauchyBounds

/-! ### Univariate and multivariate jet norms -/

section JetNorms

/-- Order-`l` univariate weighted $\ell^1$ jet norm: supremum over `0 ≤ m ≤ l` of
`weightedL1Norm (geomWeight ρ) (PowerSeries.derivative^[m] q)`. -/
@[expose]
def jetWeightedL1Norm (ρ : ℝ) (l : ℕ) (q : _root_.PowerSeries ℂ) : ℝ :=
  (Finset.range (l + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ l)⟩ fun m ↦
    weightedL1Norm (geomWeight ρ) (_root_.PowerSeries.derivative^[m] q)

theorem jetWeightedL1Norm_def (ρ : ℝ) (l : ℕ) (q : _root_.PowerSeries ℂ) :
    jetWeightedL1Norm ρ l q =
      (Finset.range (l + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ l)⟩ fun m ↦
        weightedL1Norm (geomWeight ρ) (_root_.PowerSeries.derivative^[m] q) :=
  rfl

/-- Every iterated derivative of order `m ≤ l` is bounded by `jetWeightedL1Norm ρ l q`. -/
theorem weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm (ρ : ℝ) {m l : ℕ} (hm : m ≤ l)
    (q : _root_.PowerSeries ℂ) :
    weightedL1Norm (geomWeight ρ) (_root_.PowerSeries.derivative^[m] q) ≤ jetWeightedL1Norm ρ l q :=
  Finset.le_sup' (fun k ↦ weightedL1Norm (geomWeight ρ) (_root_.PowerSeries.derivative^[k] q))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- The order-zero norm `weightedL1Norm (geomWeight ρ) q` is bounded by `jetWeightedL1Norm`. -/
theorem weightedL1Norm_le_jetWeightedL1Norm (ρ : ℝ) (l : ℕ) (q : _root_.PowerSeries ℂ) :
    weightedL1Norm (geomWeight ρ) q ≤ jetWeightedL1Norm ρ l q := by
  simpa using weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm ρ (Nat.zero_le l) q

@[simp]
theorem jetWeightedL1Norm_zero_order (ρ : ℝ) (q : _root_.PowerSeries ℂ) :
    jetWeightedL1Norm ρ 0 q = weightedL1Norm (geomWeight ρ) q := by
  simp [jetWeightedL1Norm]

@[simp]
theorem jetWeightedL1Norm_zero_right (ρ : ℝ) (l : ℕ) :
    jetWeightedL1Norm ρ l 0 = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    (by simpa using weightedL1Norm_le_jetWeightedL1Norm ρ l 0)

/-- Nonnegativity of `jetWeightedL1Norm` for nonnegative radius `ρ`. -/
theorem jetWeightedL1Norm_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (l : ℕ) (q : _root_.PowerSeries ℂ) :
    0 ≤ jetWeightedL1Norm ρ l q :=
  (tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ j)).trans
    (weightedL1Norm_le_jetWeightedL1Norm ρ l q)

/-- Monotonicity of `jetWeightedL1Norm` in the jet order `l`. -/
theorem jetWeightedL1Norm_mono_order (ρ : ℝ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (q : _root_.PowerSeries ℂ) :
    jetWeightedL1Norm ρ l₁ q ≤ jetWeightedL1Norm ρ l₂ q :=
  Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hl 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ l₁)⟩

/-- Monotonicity of `jetWeightedL1Norm` in the radius `ρ`. -/
theorem jetWeightedL1Norm_mono_radius {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) {l : ℕ}
    {q : _root_.PowerSeries ℂ}
    (hq : ∀ m ≤ l, HasWeightedL1 (geomWeight ρ₂) (_root_.PowerSeries.derivative^[m] q)) :
    jetWeightedL1Norm ρ₁ l q ≤ jetWeightedL1Norm ρ₂ l q := by
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (weightedL1Norm_le_mul_of_le_mul (fun j ↦ pow_nonneg hρ₁ j)
    (fun j ↦ by rw [one_mul]; exact pow_le_pow_left₀ hρ₁ hle j)
    (hq m hm_le)).trans ?_
  rw [one_mul]
  exact weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm ρ₂ hm_le q

private lemma iterate_derivative_add (m : ℕ) (q₁ q₂ : _root_.PowerSeries ℂ) :
    _root_.PowerSeries.derivative^[m] (q₁ + q₂) =
      _root_.PowerSeries.derivative^[m] q₁ + _root_.PowerSeries.derivative^[m] q₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma iterate_derivative_neg (m : ℕ) (q : _root_.PowerSeries ℂ) :
    _root_.PowerSeries.derivative^[m] (-q) = -_root_.PowerSeries.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']

@[simp]
theorem jetWeightedL1Norm_neg (ρ : ℝ) (l : ℕ) (q : _root_.PowerSeries ℂ) :
    jetWeightedL1Norm ρ l (-q) = jetWeightedL1Norm ρ l q := by
  simp [jetWeightedL1Norm]

@[simp]
theorem jetWeightedL1Norm_smul (ρ : ℝ) (l : ℕ) (c : ℂ) (q : _root_.PowerSeries ℂ) :
    jetWeightedL1Norm ρ l (c • q) = ‖c‖ * jetWeightedL1Norm ρ l q := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun m hm ↦ ?_
      rw [_root_.PowerSeries.iterate_derivative_smul, weightedL1Norm_smul]
      exact mul_le_mul_of_nonneg_left
        (weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm ρ
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) q) hc_pos.le
    · rw [← le_inv_mul_iff₀ hc_pos]
      refine Finset.sup'_le _ _ fun m hm ↦ ?_
      have hmem := weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm ρ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (c • q)
      rw [_root_.PowerSeries.iterate_derivative_smul, weightedL1Norm_smul] at hmem
      exact (le_inv_mul_iff₀ hc_pos).mpr hmem

/-- Subadditivity of `jetWeightedL1Norm`. -/
theorem jetWeightedL1Norm_add_le {ρ : ℝ} (hρ : 0 ≤ ρ) {l : ℕ} {q₁ q₂ : _root_.PowerSeries ℂ}
    (hq₁ : ∀ m ≤ l, HasWeightedL1 (geomWeight ρ) (_root_.PowerSeries.derivative^[m] q₁))
    (hq₂ : ∀ m ≤ l, HasWeightedL1 (geomWeight ρ) (_root_.PowerSeries.derivative^[m] q₂)) :
    jetWeightedL1Norm ρ l (q₁ + q₂) ≤
      jetWeightedL1Norm ρ l q₁ + jetWeightedL1Norm ρ l q₂ := by
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [iterate_derivative_add]
  exact (weightedL1Norm_add_le (fun j ↦ pow_nonneg hρ j) (hq₁ m hm_le) (hq₂ m hm_le)).trans
    (add_le_add (weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm ρ hm_le q₁)
      (weightedL1Norm_iterate_derivative_le_jetWeightedL1Norm ρ hm_le q₂))

/-- Subtraction triangle inequality for `jetWeightedL1Norm`. -/
theorem jetWeightedL1Norm_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) {l : ℕ} {q₁ q₂ : _root_.PowerSeries ℂ}
    (hq₁ : ∀ m ≤ l, HasWeightedL1 (geomWeight ρ) (_root_.PowerSeries.derivative^[m] q₁))
    (hq₂ : ∀ m ≤ l, HasWeightedL1 (geomWeight ρ) (_root_.PowerSeries.derivative^[m] q₂)) :
    jetWeightedL1Norm ρ l (q₁ - q₂) ≤
      jetWeightedL1Norm ρ l q₁ + jetWeightedL1Norm ρ l q₂ := by
  rw [sub_eq_add_neg, ← jetWeightedL1Norm_neg ρ l q₂]
  exact jetWeightedL1Norm_add_le hρ hq₁ fun m hm ↦ by
    rw [iterate_derivative_neg]; exact (hq₂ m hm).neg

/-- Shrinking-radius Cauchy estimate for `jetWeightedL1Norm`. -/
theorem jetWeightedL1Norm_scale_le {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (l : ℕ) {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    jetWeightedL1Norm (γ * ρ) l q ≤
      (l.factorial : ℝ) * max (((1 - γ) * ρ)⁻¹) 1 ^ l *
        weightedL1Norm (geomWeight ρ) q := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have ha0 : 0 ≤ ((1 - γ) * ρ)⁻¹ := inv_nonneg.mpr (mul_pos h1γ hρ).le
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (weightedL1Norm_iterate_derivative_le hρ hγ0 hγ1 m hq).trans ?_
  refine mul_le_mul_of_nonneg_right ?_
    (tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le j))
  refine mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hm_le)) ?_
    (pow_nonneg ha0 m) (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ ha0 (le_max_left _ 1) m).trans
    (pow_le_pow_right₀ (le_max_right _ 1) hm_le)

/-- Shrinking-radius Cauchy estimate for `jetWeightedL1Norm` when `ρ ≤ 1`. -/
theorem jetWeightedL1Norm_scale_le_of_le_one {ρ γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (l : ℕ) {q : _root_.PowerSeries ℂ}
    (hq : HasWeightedL1 (geomWeight ρ) q) :
    jetWeightedL1Norm (γ * ρ) l q ≤
      (l.factorial : ℝ) * ((1 - γ) * ρ)⁻¹ ^ l * weightedL1Norm (geomWeight ρ) q := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hle1 : (1 - γ) * ρ ≤ 1 := by
    calc (1 - γ) * ρ ≤ 1 * 1 := mul_le_mul (sub_le_self 1 hγ0) hρ1 hρ.le zero_le_one
      _ = 1 := one_mul 1
  have hmax : max (((1 - γ) * ρ)⁻¹) 1 = ((1 - γ) * ρ)⁻¹ :=
    max_eq_left (one_le_inv₀ (mul_pos h1γ hρ) |>.mpr hle1)
  have h := jetWeightedL1Norm_scale_le hρ hγ0 hγ1 l hq
  rwa [hmax] at h

/-- Order-`l` multivariate polydisk $\ell^1$ jet norm: supremum over `0 ≤ m ≤ l` and
`α ∈ Finset.finsuppAntidiag Finset.univ m` of `polydiskL1Norm r (mixedPartial α f)`. -/
@[expose]
def jetPolydiskL1Norm {n : ℕ} (r : Fin n → ℝ) (l : ℕ) (f : _root_.MvPowerSeries (Fin n) ℂ) : ℝ :=
  ((Finset.range (l + 1)).biUnion fun m ↦ Finset.finsuppAntidiag Finset.univ m).sup'
    ⟨0, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ l),
      by simp [Finset.finsuppAntidiag_zero]⟩⟩
    fun α ↦ polydiskL1Norm r (PaperLib.MvPowerSeries.mixedPartial α f)

theorem jetPolydiskL1Norm_def {n : ℕ} (r : Fin n → ℝ) (l : ℕ)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    jetPolydiskL1Norm r l f =
      ((Finset.range (l + 1)).biUnion fun m ↦ Finset.finsuppAntidiag Finset.univ m).sup'
        ⟨0, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ l),
          by simp [Finset.finsuppAntidiag_zero]⟩⟩
        fun α ↦ polydiskL1Norm r (PaperLib.MvPowerSeries.mixedPartial α f) :=
  rfl

private lemma mem_jetAntidiag_iff {n l : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ ((Finset.range (l + 1)).biUnion fun m ↦ Finset.finsuppAntidiag Finset.univ m) ↔
      (∑ i : Fin n, α i) ≤ l := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hm_range, hα⟩
    rw [Finset.mem_finsuppAntidiag] at hα
    exact hα.1 ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
  · intro hle
    exact ⟨∑ i : Fin n, α i, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
      Finset.mem_finsuppAntidiag.mpr ⟨rfl, Finset.subset_univ _⟩⟩

/-- Every mixed partial derivative of total order `∑ i, α i ≤ l` is bounded by
`jetPolydiskL1Norm r l f`. -/
theorem polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm {n : ℕ} (r : Fin n → ℝ)
    {α : Fin n →₀ ℕ} {l : ℕ} (hα : (∑ i : Fin n, α i) ≤ l)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    polydiskL1Norm r (PaperLib.MvPowerSeries.mixedPartial α f) ≤ jetPolydiskL1Norm r l f :=
  Finset.le_sup' (fun β ↦ polydiskL1Norm r (PaperLib.MvPowerSeries.mixedPartial β f))
    (mem_jetAntidiag_iff.mpr hα)

/-- The order-zero norm `polydiskL1Norm r f` is bounded by `jetPolydiskL1Norm r l f`. -/
theorem polydiskL1Norm_le_jetPolydiskL1Norm {n : ℕ} (r : Fin n → ℝ) (l : ℕ)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    polydiskL1Norm r f ≤ jetPolydiskL1Norm r l f := by
  simpa using polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm r (α := 0) (by simp) f

@[simp]
theorem jetPolydiskL1Norm_zero_order {n : ℕ} (r : Fin n → ℝ)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    jetPolydiskL1Norm r 0 f = polydiskL1Norm r f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun α hα ↦ ?_
    have h0 : α = 0 := by
      have hsum := Nat.eq_zero_of_le_zero (mem_jetAntidiag_iff.mp hα)
      exact Finsupp.ext fun i ↦ Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    subst h0; simp
  · exact polydiskL1Norm_le_jetPolydiskL1Norm r 0 f

@[simp]
theorem jetPolydiskL1Norm_zero_right {n : ℕ} (r : Fin n → ℝ) (l : ℕ) :
    jetPolydiskL1Norm r l 0 = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    (by simpa using polydiskL1Norm_le_jetPolydiskL1Norm r l 0)

/-- Nonnegativity of `jetPolydiskL1Norm` for nonnegative radii `r`. -/
theorem jetPolydiskL1Norm_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (l : ℕ)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    0 ≤ jetPolydiskL1Norm r l f :=
  (polydiskL1Norm_nonneg hr f).trans (polydiskL1Norm_le_jetPolydiskL1Norm r l f)

/-- Monotonicity of `jetPolydiskL1Norm` in the jet order `l`. -/
theorem jetPolydiskL1Norm_mono_order {n : ℕ} (r : Fin n → ℝ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    jetPolydiskL1Norm r l₁ f ≤ jetPolydiskL1Norm r l₂ f :=
  Finset.sup'_le _ _ fun _ hα ↦
    polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm r ((mem_jetAntidiag_iff.mp hα).trans hl) f

/-- Monotonicity of `jetPolydiskL1Norm` in the polydisk radii `r`. -/
theorem jetPolydiskL1Norm_mono_radius {n : ℕ} {r₁ r₂ : Fin n → ℝ} (hr₁ : ∀ i, 0 ≤ r₁ i)
    (hle : ∀ i, r₁ i ≤ r₂ i) {l : ℕ} {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : ∀ α : Fin n →₀ ℕ, (∑ i, α i) ≤ l →
      HasPolydiskL1 r₂ (PaperLib.MvPowerSeries.mixedPartial α f)) :
    jetPolydiskL1Norm r₁ l f ≤ jetPolydiskL1Norm r₂ l f :=
  Finset.sup'_le _ _ fun α hα ↦
    (polydiskL1Norm_mono hr₁ hle (hf α (mem_jetAntidiag_iff.mp hα))).trans
      (polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm r₂ (mem_jetAntidiag_iff.mp hα) f)

@[simp]
theorem jetPolydiskL1Norm_neg {n : ℕ} (r : Fin n → ℝ) (l : ℕ)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    jetPolydiskL1Norm r l (-f) = jetPolydiskL1Norm r l f := by
  simp [jetPolydiskL1Norm]

@[simp]
theorem jetPolydiskL1Norm_smul {n : ℕ} (r : Fin n → ℝ) (l : ℕ) (c : ℂ)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    jetPolydiskL1Norm r l (c • f) = ‖c‖ * jetPolydiskL1Norm r l f := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun α hα ↦ ?_
      rw [PaperLib.MvPowerSeries.mixedPartial_smul, polydiskL1Norm_smul]
      exact mul_le_mul_of_nonneg_left
        (polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm r (mem_jetAntidiag_iff.mp hα) f)
        hc_pos.le
    · rw [← le_inv_mul_iff₀ hc_pos]
      refine Finset.sup'_le _ _ fun α hα ↦ ?_
      have hmem := polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm r
        (mem_jetAntidiag_iff.mp hα) (c • f)
      rw [PaperLib.MvPowerSeries.mixedPartial_smul, polydiskL1Norm_smul] at hmem
      exact (le_inv_mul_iff₀ hc_pos).mpr hmem

/-- Subadditivity of `jetPolydiskL1Norm`. -/
theorem jetPolydiskL1Norm_add_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {l : ℕ}
    {f₁ f₂ : _root_.MvPowerSeries (Fin n) ℂ}
    (hf₁ : ∀ α : Fin n →₀ ℕ, (∑ i, α i) ≤ l →
      HasPolydiskL1 r (PaperLib.MvPowerSeries.mixedPartial α f₁))
    (hf₂ : ∀ α : Fin n →₀ ℕ, (∑ i, α i) ≤ l →
      HasPolydiskL1 r (PaperLib.MvPowerSeries.mixedPartial α f₂)) :
    jetPolydiskL1Norm r l (f₁ + f₂) ≤
      jetPolydiskL1Norm r l f₁ + jetPolydiskL1Norm r l f₂ := by
  refine Finset.sup'_le _ _ fun α hα ↦ ?_
  have hα_le := mem_jetAntidiag_iff.mp hα
  rw [PaperLib.MvPowerSeries.mixedPartial_add]
  exact (polydiskL1Norm_add_le hr (hf₁ α hα_le) (hf₂ α hα_le)).trans
    (add_le_add (polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm r hα_le f₁)
      (polydiskL1Norm_mixedPartial_le_jetPolydiskL1Norm r hα_le f₂))

/-- Subtraction triangle inequality for `jetPolydiskL1Norm`. -/
theorem jetPolydiskL1Norm_sub_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {l : ℕ}
    {f₁ f₂ : _root_.MvPowerSeries (Fin n) ℂ}
    (hf₁ : ∀ α : Fin n →₀ ℕ, (∑ i, α i) ≤ l →
      HasPolydiskL1 r (PaperLib.MvPowerSeries.mixedPartial α f₁))
    (hf₂ : ∀ α : Fin n →₀ ℕ, (∑ i, α i) ≤ l →
      HasPolydiskL1 r (PaperLib.MvPowerSeries.mixedPartial α f₂)) :
    jetPolydiskL1Norm r l (f₁ - f₂) ≤
      jetPolydiskL1Norm r l f₁ + jetPolydiskL1Norm r l f₂ := by
  rw [sub_eq_add_neg, ← jetPolydiskL1Norm_neg r l f₂]
  exact jetPolydiskL1Norm_add_le hr hf₁ fun α hα ↦ by
    rw [PaperLib.MvPowerSeries.mixedPartial_neg]; exact (hf₂ α hα).neg

/-- Anisotropic shrinking-radius Cauchy estimate for `jetPolydiskL1Norm`. -/
theorem jetPolydiskL1Norm_scale_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (l : ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    jetPolydiskL1Norm (fun i ↦ γ * r i) l f ≤
      (l.factorial : ℝ) * (∏ i : Fin n, max (((1 - γ) * r i)⁻¹) 1 ^ l) *
        polydiskL1Norm r f := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine Finset.sup'_le _ _ fun α hα ↦ ?_
  have hα_le : (∑ i : Fin n, α i) ≤ l := mem_jetAntidiag_iff.mp hα
  refine (polydiskL1Norm_mixedPartial_le hr hγ0 hγ1 α hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (polydiskL1Norm_nonneg (fun i ↦ (hr i).le) f)
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul ?_ ?_
    (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (inv_nonneg.mpr (mul_pos h1γ (hr i)).le) _) (Nat.cast_nonneg _)
  · exact_mod_cast (prod_factorial_le_factorial_sum Finset.univ α).trans
      (Nat.factorial_le hα_le)
  · refine prod_le_prod_nonneg Finset.univ
      (fun i _ ↦ pow_nonneg (inv_nonneg.mpr (mul_pos h1γ (hr i)).le) _) fun i _ ↦ ?_
    have hai : α i ≤ l :=
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)).trans hα_le
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos h1γ (hr i)).le)
      (le_max_left _ 1) (α i)).trans (pow_le_pow_right₀ (le_max_right _ 1) hai)

/-- Shrinking-radius Cauchy estimate for `jetPolydiskL1Norm` under a uniform lower bound
`r₀ ≤ r i` on the polydisk radii. -/
theorem jetPolydiskL1Norm_scale_le_of_le {n : ℕ} {r : Fin n → ℝ} {r₀ γ : ℝ} (hr₀ : 0 < r₀)
    (hr : ∀ i, r₀ ≤ r i) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (l : ℕ)
    {f : _root_.MvPowerSeries (Fin n) ℂ} (hf : HasPolydiskL1 r f) :
    jetPolydiskL1Norm (fun i ↦ γ * r i) l f ≤
      (l.factorial : ℝ) * max (((1 - γ) * r₀)⁻¹) 1 ^ l * polydiskL1Norm r f := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr_pos : ∀ i, 0 < r i := fun i ↦ lt_of_lt_of_le hr₀ (hr i)
  refine Finset.sup'_le _ _ fun α hα ↦ ?_
  have hα_le : (∑ i : Fin n, α i) ≤ l := mem_jetAntidiag_iff.mp hα
  refine (polydiskL1Norm_mixedPartial_le hr_pos hγ0 hγ1 α hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (polydiskL1Norm_nonneg (fun i ↦ (hr_pos i).le) f)
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul ?_ ?_
    (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (inv_nonneg.mpr (mul_pos h1γ (hr_pos i)).le) _) (Nat.cast_nonneg _)
  · exact_mod_cast (prod_factorial_le_factorial_sum Finset.univ α).trans
      (Nat.factorial_le hα_le)
  · calc ∏ i : Fin n, ((1 - γ) * r i)⁻¹ ^ (α i)
        ≤ ∏ i : Fin n, max (((1 - γ) * r₀)⁻¹) 1 ^ (α i) := by
          refine prod_le_prod_nonneg Finset.univ
            (fun i _ ↦ pow_nonneg (inv_nonneg.mpr (mul_pos h1γ (hr_pos i)).le) _)
            fun i _ ↦ pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos h1γ (hr_pos i)).le) ?_ _
          exact (inv_anti₀ (mul_pos h1γ hr₀)
            (mul_le_mul_of_nonneg_left (hr i) h1γ.le)).trans (le_max_left _ 1)
      _ = max (((1 - γ) * r₀)⁻¹) 1 ^ (∑ i : Fin n, α i) := Finset.prod_pow_eq_pow_sum ..
      _ ≤ max (((1 - γ) * r₀)⁻¹) 1 ^ l := pow_le_pow_right₀ (le_max_right _ 1) hα_le

/-- Isotropic shrinking-radius Cauchy estimate for `jetPolydiskL1Norm` on `fun _ ↦ ρ`. -/
theorem jetPolydiskL1Norm_const_scale_le {n : ℕ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (l : ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 (fun _ ↦ ρ) f) :
    jetPolydiskL1Norm (fun _ ↦ γ * ρ) l f ≤
      (l.factorial : ℝ) * max (((1 - γ) * ρ)⁻¹) 1 ^ l *
        polydiskL1Norm (fun _ ↦ ρ) f :=
  jetPolydiskL1Norm_scale_le_of_le hρ (fun _ ↦ le_rfl) hγ0 hγ1 l hf

end JetNorms

/-! ### Order-$M$ tail decay and truncation contractivity -/

section TailDecay

/-- Degree-`< M` truncation preserves `HasWeightedL1` for nonnegative weights. -/
theorem HasWeightedL1.tTrunc {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (M : ℕ) {q : _root_.PowerSeries ℂ}
    (hq : HasWeightedL1 w q) : HasWeightedL1 w (tTrunc M q) := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (hw j)) (fun j ↦ ?_) hq
  rw [coeff_tTrunc]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) (hw j)

/-- Contractivity of degree-`< M` truncation `tTrunc M` in `weightedL1Norm`. -/
theorem weightedL1Norm_tTrunc_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (M : ℕ)
    {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 w q) :
    weightedL1Norm w (tTrunc M q) ≤ weightedL1Norm w q := by
  refine (hq.tTrunc hw M).tsum_le_tsum (fun j ↦ ?_) hq
  rw [coeff_tTrunc]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) (hw j)

/-- Contractivity of the tail projection `q - tTrunc M q` in `weightedL1Norm`. -/
theorem weightedL1Norm_sub_tTrunc_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (M : ℕ)
    {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 w q) :
    weightedL1Norm w (q - tTrunc M q) ≤ weightedL1Norm w q := by
  refine (hq.sub hw (hq.tTrunc hw M)).tsum_le_tsum (fun j ↦ ?_) hq
  rw [map_sub, coeff_tTrunc]
  split_ifs
  · simp only [sub_self, norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) (hw j)
  · simp

/-- Order-`M` shrinking-radius decay in `weightedL1Norm` for univariate series whose
coefficients below degree `M` vanish. -/
theorem weightedL1Norm_geomWeight_scale_le_of_coeff_eq_zero {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {M : ℕ} {q : _root_.PowerSeries ℂ}
    (hq : HasWeightedL1 (geomWeight ρ) q) (hzero : ∀ k < M, _root_.PowerSeries.coeff k q = 0) :
    weightedL1Norm (geomWeight (γ * ρ)) q ≤
      γ ^ M * weightedL1Norm (geomWeight ρ) q := by
  have hq_scale : HasWeightedL1 (geomWeight (γ * ρ)) q :=
    hq.mono_of_le_mul (fun k ↦ pow_nonneg (mul_nonneg hγ0 hρ) k) fun k ↦ by
      rw [one_mul]
      exact pow_le_pow_left₀ (mul_nonneg hγ0 hρ)
        (by simpa using mul_le_mul_of_nonneg_right hγ1 hρ) k
  rw [weightedL1Norm_def, weightedL1Norm_def, ← tsum_mul_left]
  refine hq_scale.tsum_le_tsum (fun k ↦ ?_) (hq.mul_left (γ ^ M))
  by_cases hk : k < M
  · simp [hzero k hk]
  · push Not at hk
    rw [geomWeight_def, geomWeight_def, mul_pow, ← mul_assoc, mul_comm (‖_‖) (γ ^ k), mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0 hγ1 hk)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hρ k))

/-- Order-`M` shrinking-radius tail estimate for `q - tTrunc M q`. -/
theorem weightedL1Norm_geomWeight_sub_tTrunc_scale_le {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (M : ℕ) {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    weightedL1Norm (geomWeight (γ * ρ)) (q - tTrunc M q) ≤
      γ ^ M * weightedL1Norm (geomWeight ρ) q := by
  refine (weightedL1Norm_geomWeight_scale_le_of_coeff_eq_zero hρ hγ0 hγ1
    (hq.sub (fun j ↦ pow_nonneg hρ j) (hq.tTrunc (fun j ↦ pow_nonneg hρ j) M))
    fun k hk ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (weightedL1Norm_sub_tTrunc_le (fun j ↦ pow_nonneg hρ j) M hq)
      (pow_nonneg hγ0 M))
  rw [map_sub, coeff_tTrunc, ite_eq_left_iff.mpr fun h ↦ absurd hk h, sub_self]

/-- Any total-degree-`< M` polynomial truncation `MvPowerSeries.truncTotal M f` belongs to
`HasPolydiskL1 r`. -/
theorem hasPolydiskL1_truncTotal {n : ℕ} (r : Fin n → ℝ) (M : ℕ)
    (f : _root_.MvPowerSeries (Fin n) ℂ) :
    HasPolydiskL1 r (_root_.MvPowerSeries.truncTotal M f : _root_.MvPowerSeries (Fin n) ℂ) := by
  refine summable_of_ne_finset_zero (s :=
    (_root_.MvPowerSeries.truncTotal M f).support) fun α hα ↦ ?_
  rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hα, norm_zero, zero_mul]

/-- Contractivity of total-degree-`< M` truncation `MvPowerSeries.truncTotal M` in
`polydiskL1Norm`. -/
theorem polydiskL1Norm_truncTotal_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (M : ℕ)
    {f : _root_.MvPowerSeries (Fin n) ℂ} (hf : HasPolydiskL1 r f) :
    polydiskL1Norm r (_root_.MvPowerSeries.truncTotal M f : _root_.MvPowerSeries (Fin n) ℂ) ≤
      polydiskL1Norm r f := by
  refine (hasPolydiskL1_truncTotal r M f).tsum_le_tsum (fun α ↦ ?_) hf
  rw [MvPolynomial.coeff_coe, _root_.MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr α)

/-- Contractivity of the homogeneous tail `f - truncTotal M f` in `polydiskL1Norm`. -/
theorem polydiskL1Norm_sub_truncTotal_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (M : ℕ)
    {f : _root_.MvPowerSeries (Fin n) ℂ} (hf : HasPolydiskL1 r f) :
    polydiskL1Norm r (f - (_root_.MvPowerSeries.truncTotal M f : _root_.MvPowerSeries (Fin n) ℂ)) ≤
      polydiskL1Norm r f := by
  refine (hf.sub hr (hasPolydiskL1_truncTotal r M f)).tsum_le_tsum (fun α ↦ ?_) hf
  rw [map_sub, MvPolynomial.coeff_coe, _root_.MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs
  · simp only [sub_self, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr α)
  · simp

/-- Order-`M` shrinking-radius decay in `polydiskL1Norm` for multivariate series whose
coefficients of total degree `< M` vanish. -/
theorem polydiskL1Norm_scale_le_of_coeff_eq_zero {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {M : ℕ} {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f)
    (hzero : ∀ m : Fin n →₀ ℕ, (∑ i, m i) < M → _root_.MvPowerSeries.coeff m f = 0) :
    polydiskL1Norm (fun i ↦ γ * r i) f ≤ γ ^ M * polydiskL1Norm r f := by
  have hf_scale : HasPolydiskL1 (fun i ↦ γ * r i) f :=
    hf.mono (fun i ↦ mul_nonneg hγ0 (hr i)) fun i ↦ by
      simpa using mul_le_mul_of_nonneg_right hγ1 (hr i)
  rw [polydiskL1Norm_def, polydiskL1Norm_def, ← tsum_mul_left]
  refine hf_scale.tsum_le_tsum (fun m ↦ ?_) (hf.mul_left (γ ^ M))
  by_cases hm : (∑ i : Fin n, m i) < M
  · simp [hzero m hm]
  · push Not at hm
    have hw : polydiskWeight (fun i ↦ γ * r i) m =
        γ ^ (∑ i : Fin n, m i) * polydiskWeight r m := by
      simp only [polydiskWeight_def, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    rw [hw, ← mul_assoc, mul_comm (‖_‖) (γ ^ _), mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0 hγ1 hm)
      (mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr m))

/-- Order-`M` shrinking-radius tail estimate for `f - truncTotal M f`. -/
theorem polydiskL1Norm_sub_truncTotal_scale_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (M : ℕ) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) :
    polydiskL1Norm (fun i ↦ γ * r i)
        (f - (_root_.MvPowerSeries.truncTotal M f : _root_.MvPowerSeries (Fin n) ℂ)) ≤
      γ ^ M * polydiskL1Norm r f := by
  refine (polydiskL1Norm_scale_le_of_coeff_eq_zero hr hγ0 hγ1
    (hf.sub hr (hasPolydiskL1_truncTotal r M f)) fun m hm ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (polydiskL1Norm_sub_truncTotal_le hr M hf) (pow_nonneg hγ0 M))
  have hdeg : m.degree < M := by
    change (∑ i ∈ m.support, m i) < M
    rw [Finset.sum_subset (Finset.subset_univ m.support)
      fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi]
    exact hm
  rw [map_sub, MvPolynomial.coeff_coe, _root_.MvPowerSeries.coeff_truncTotal_eq_ite,
    ite_eq_left_iff.mpr fun h ↦ absurd hdeg h, sub_self]

end TailDecay

/-! ### Formal substitution norm bounds -/

section SubstitutionBounds

private lemma hasPolydiskL1_pow_and_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {g : _root_.MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) (k : ℕ) :
    HasPolydiskL1 r (g ^ k) ∧ polydiskL1Norm r (g ^ k) ≤ polydiskL1Norm r g ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨ih.1.mul hr hg, (polydiskL1Norm_mul_le hr ih.1 hg).trans
      (mul_le_mul_of_nonneg_right ih.2 (polydiskL1Norm_nonneg hr g))⟩

/-- Closure of `HasPolydiskL1` under natural powers. -/
theorem hasPolydiskL1_pow {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {g : _root_.MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) (k : ℕ) :
    HasPolydiskL1 r (g ^ k) :=
  (hasPolydiskL1_pow_and_le hr hg k).1

/-- Power submultiplicativity of `polydiskL1Norm`. -/
theorem polydiskL1Norm_pow_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {g : _root_.MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) (k : ℕ) :
    polydiskL1Norm r (g ^ k) ≤ polydiskL1Norm r g ^ k :=
  (hasPolydiskL1_pow_and_le hr hg k).2

private lemma weightedSum_of_finsum_bound {κ ι : Type*} {wt : ι → ℝ} (hwt : ∀ i, 0 ≤ wt i)
    {c W : κ → ℝ} (hc0 : ∀ k, 0 ≤ c k) (hW0 : ∀ k, 0 ≤ W k)
    (hsumW : Summable fun k ↦ c k * W k) {a : κ → ι → ℂ}
    (ha : ∀ k, Summable fun i ↦ ‖a k i‖ * wt i)
    (ha_le : ∀ k, (∑' i, ‖a k i‖ * wt i) ≤ W k) {b : ι → ℂ}
    (hb : ∀ i : ι, ∃ s : Finset κ,
      ‖b i‖ * wt i ≤ ∑ k ∈ s, c k * (‖a k i‖ * wt i)) :
    (Summable fun i ↦ ‖b i‖ * wt i) ∧ (∑' i, ‖b i‖ * wt i) ≤ ∑' k, c k * W k := by
  let A : κ → ι → ℝ≥0∞ := fun k i ↦ ENNReal.ofReal (c k * (‖a k i‖ * wt i))
  have hi_le : ∀ i : ι, ENNReal.ofReal (‖b i‖ * wt i) ≤ ∑' k : κ, A k i := by
    intro i
    obtain ⟨s, hs⟩ := hb i
    calc ENNReal.ofReal (‖b i‖ * wt i)
        ≤ ENNReal.ofReal (∑ k ∈ s, c k * (‖a k i‖ * wt i)) := ENNReal.ofReal_le_ofReal hs
      _ = ∑ k ∈ s, A k i := ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          mul_nonneg (hc0 k) (mul_nonneg (norm_nonneg _) (hwt i))
      _ ≤ ∑' k : κ, A k i := sum_le_tsum s
  have htonelli :
      (∑' i : ι, ENNReal.ofReal (‖b i‖ * wt i)) ≤ ENNReal.ofReal (∑' k : κ, c k * W k) := by
    calc ∑' i : ι, ENNReal.ofReal (‖b i‖ * wt i)
        ≤ ∑' i : ι, ∑' k : κ, A k i := tsum_le_tsum hi_le
      _ = ∑' k : κ, ∑' i : ι, A k i := tsum_comm
      _ ≤ ∑' k : κ, ENNReal.ofReal (c k * W k) := by
          refine tsum_le_tsum fun k ↦ ?_
          have hk_eq : (∑' i : ι, A k i) =
              ENNReal.ofReal (c k * ∑' i : ι, ‖a k i‖ * wt i) := by
            dsimp [A]
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun i ↦ mul_nonneg (hc0 k) (mul_nonneg (norm_nonneg _) (hwt i)))
              ((ha k).mul_left (c k)), tsum_mul_left]
          rw [hk_eq]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ha_le k) (hc0 k))
      _ = ENNReal.ofReal (∑' k : κ, c k * W k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hc0 k) (hW0 k)) hsumW).symm
  have hM0 : 0 ≤ ∑' k : κ, c k * W k := tsum_nonneg fun k ↦ mul_nonneg (hc0 k) (hW0 k)
  have hfin : ∀ t : Finset ι, ∑ i ∈ t, ‖b i‖ * wt i ≤ ∑' k : κ, c k * W k := by
    intro t
    refine (ENNReal.ofReal_le_ofReal_iff hM0).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hwt i)]
    exact (sum_le_tsum t).trans htonelli
  have hsumB : Summable fun i ↦ ‖b i‖ * wt i :=
    summable_of_sum_le (fun i ↦ mul_nonneg (norm_nonneg _) (hwt i)) hfin
  exact ⟨hsumB, hsumB.tsum_le_of_sum_le hfin⟩

private lemma subst_polydiskL1_and_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {g : _root_.MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g)
    (hg0 : _root_.MvPowerSeries.constantCoeff g = 0) (hle : polydiskL1Norm r g ≤ ρ)
    {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    HasPolydiskL1 r (_root_.PowerSeries.subst g q) ∧
      polydiskL1Norm r (_root_.PowerSeries.subst g q) ≤ weightedL1Norm (geomWeight ρ) q := by
  refine weightedSum_of_finsum_bound (polydiskWeight_nonneg hr)
    (c := fun k : ℕ ↦ ‖_root_.PowerSeries.coeff k q‖) (W := geomWeight ρ)
    (fun _ ↦ norm_nonneg _) (fun k ↦ pow_nonneg hρ k) hq
    (a := fun k α ↦ _root_.MvPowerSeries.coeff α (g ^ k))
    (fun k ↦ hasPolydiskL1_pow hr hg k)
    (fun k ↦ (polydiskL1Norm_pow_le hr hg k).trans
      (pow_le_pow_left₀ (polydiskL1Norm_nonneg hr g) hle k))
    fun α ↦ ⟨Finset.range (α.degree + 1), ?_⟩
  rw [_root_.PowerSeries.coeff_subst_eq_sum_range_degree hg0 q α]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (polydiskWeight_nonneg hr α)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ le_of_eq (by rw [smul_eq_mul, norm_mul, mul_assoc])

/-- Summability of univariate-into-multivariate formal substitution `PowerSeries.subst g q` in
`polydiskL1Norm`. -/
theorem hasPolydiskL1_subst_of_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {g : _root_.MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g)
    (hg0 : _root_.MvPowerSeries.constantCoeff g = 0) (hle : polydiskL1Norm r g ≤ ρ)
    {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    HasPolydiskL1 r (_root_.PowerSeries.subst g q) :=
  (subst_polydiskL1_and_le hr hρ hg hg0 hle hq).1

/-- Norm bound `polydiskL1Norm r (q.subst g) ≤ weightedL1Norm (geomWeight ρ) q` when
`polydiskL1Norm r g ≤ ρ`. -/
theorem polydiskL1Norm_subst_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {g : _root_.MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g)
    (hg0 : _root_.MvPowerSeries.constantCoeff g = 0) (hle : polydiskL1Norm r g ≤ ρ)
    {q : _root_.PowerSeries ℂ} (hq : HasWeightedL1 (geomWeight ρ) q) :
    polydiskL1Norm r (_root_.PowerSeries.subst g q) ≤ weightedL1Norm (geomWeight ρ) q :=
  (subst_polydiskL1_and_le hr hρ hg hg0 hle hq).2

private lemma finsuppProd_pow_polydiskL1_and_le {n d : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {ρ : Fin d → ℝ} {g : Fin d → _root_.MvPowerSeries (Fin n) ℂ}
    (hg : ∀ j, HasPolydiskL1 r (g j)) (hle : ∀ j, polydiskL1Norm r (g j) ≤ ρ j)
    (m : Fin d →₀ ℕ) :
    HasPolydiskL1 r (m.prod fun j e ↦ (g j) ^ e) ∧
      polydiskL1Norm r (m.prod fun j e ↦ (g j) ^ e) ≤ polydiskWeight ρ m := by
  have hprod_eq : (m.prod fun j e ↦ (g j) ^ e) = ∏ j : Fin d, (g j) ^ (m j) :=
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ fun j _ ↦ pow_zero _
  rw [hprod_eq, polydiskWeight_def]
  suffices ∀ s : Finset (Fin d),
      HasPolydiskL1 r (∏ j ∈ s, (g j) ^ (m j)) ∧
        polydiskL1Norm r (∏ j ∈ s, (g j) ^ (m j)) ≤ ∏ j ∈ s, ρ j ^ (m j) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hgj := hasPolydiskL1_pow_and_le hr (hg j) (m j)
    have hgj_le : polydiskL1Norm r ((g j) ^ (m j)) ≤ ρ j ^ (m j) :=
      hgj.2.trans (pow_le_pow_left₀ (polydiskL1Norm_nonneg hr (g j)) (hle j) (m j))
    refine ⟨hgj.1.mul hr ih.1, (polydiskL1Norm_mul_le hr hgj.1 ih.1).trans ?_⟩
    exact mul_le_mul hgj_le ih.2 (polydiskL1Norm_nonneg hr _)
      (pow_nonneg ((polydiskL1Norm_nonneg hr (g j)).trans (hle j)) _)

private lemma mvSubst_polydiskL1_and_le {n d : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {ρ : Fin d → ℝ} (hρ : ∀ j, 0 ≤ ρ j) {g : Fin d → _root_.MvPowerSeries (Fin n) ℂ}
    (hg : ∀ j, HasPolydiskL1 r (g j)) (hg0 : ∀ j, _root_.MvPowerSeries.constantCoeff (g j) = 0)
    (hle : ∀ j, polydiskL1Norm r (g j) ≤ ρ j) {F : _root_.MvPowerSeries (Fin d) ℂ}
    (hF : HasPolydiskL1 ρ F) :
    HasPolydiskL1 r (_root_.MvPowerSeries.subst g F) ∧
      polydiskL1Norm r (_root_.MvPowerSeries.subst g F) ≤ polydiskL1Norm ρ F := by
  have ha : _root_.MvPowerSeries.HasSubst g :=
    _root_.MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  refine weightedSum_of_finsum_bound (polydiskWeight_nonneg hr)
    (c := fun m : Fin d →₀ ℕ ↦ ‖_root_.MvPowerSeries.coeff m F‖) (W := polydiskWeight ρ)
    (fun _ ↦ norm_nonneg _) (polydiskWeight_nonneg hρ) hF
    (a := fun m α ↦ _root_.MvPowerSeries.coeff α (m.prod fun j e ↦ (g j) ^ e))
    (fun m ↦ (finsuppProd_pow_polydiskL1_and_le hr hg hle m).1)
    (fun m ↦ (finsuppProd_pow_polydiskL1_and_le hr hg hle m).2)
    fun α ↦ ?_
  have hfin := _root_.MvPowerSeries.coeff_subst_finite ha F α
  refine ⟨hfin.toFinset, ?_⟩
  rw [_root_.MvPowerSeries.coeff_subst ha F α, finsum_eq_sum _ hfin]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (polydiskWeight_nonneg hr α)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ ↦ le_of_eq (by rw [smul_eq_mul, norm_mul, mul_assoc])

/-- Summability of multivariate formal substitution `MvPowerSeries.subst g F` in
`polydiskL1Norm`. -/
theorem hasPolydiskL1_mvSubst_of_le {n d : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {ρ : Fin d → ℝ} (hρ : ∀ j, 0 ≤ ρ j) {g : Fin d → _root_.MvPowerSeries (Fin n) ℂ}
    (hg : ∀ j, HasPolydiskL1 r (g j)) (hg0 : ∀ j, _root_.MvPowerSeries.constantCoeff (g j) = 0)
    (hle : ∀ j, polydiskL1Norm r (g j) ≤ ρ j) {F : _root_.MvPowerSeries (Fin d) ℂ}
    (hF : HasPolydiskL1 ρ F) :
    HasPolydiskL1 r (_root_.MvPowerSeries.subst g F) :=
  (mvSubst_polydiskL1_and_le hr hρ hg hg0 hle hF).1

/-- Norm bound `polydiskL1Norm r (F.subst g) ≤ polydiskL1Norm ρ F` when
`∀ j, polydiskL1Norm r (g j) ≤ ρ j`. -/
theorem polydiskL1Norm_mvSubst_le {n d : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {ρ : Fin d → ℝ} (hρ : ∀ j, 0 ≤ ρ j) {g : Fin d → _root_.MvPowerSeries (Fin n) ℂ}
    (hg : ∀ j, HasPolydiskL1 r (g j)) (hg0 : ∀ j, _root_.MvPowerSeries.constantCoeff (g j) = 0)
    (hle : ∀ j, polydiskL1Norm r (g j) ≤ ρ j) {F : _root_.MvPowerSeries (Fin d) ℂ}
    (hF : HasPolydiskL1 ρ F) :
    polydiskL1Norm r (_root_.MvPowerSeries.subst g F) ≤ polydiskL1Norm ρ F :=
  (mvSubst_polydiskL1_and_le hr hρ hg hg0 hle hF).2

private lemma subst_weightedL1_and_le {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    {g q : _root_.PowerSeries ℂ} (hg : HasWeightedL1 (geomWeight r) g)
    (hg0 : _root_.PowerSeries.constantCoeff g = 0) (hle : weightedL1Norm (geomWeight r) g ≤ ρ)
    (hq : HasWeightedL1 (geomWeight ρ) q) :
    HasWeightedL1 (geomWeight r) (_root_.PowerSeries.subst g q) ∧
      weightedL1Norm (geomWeight r) (_root_.PowerSeries.subst g q) ≤
        weightedL1Norm (geomWeight ρ) q := by
  have hgpow : ∀ k : ℕ, HasWeightedL1 (geomWeight r) (g ^ k) ∧
      weightedL1Norm (geomWeight r) (g ^ k) ≤ ρ ^ k := by
    intro k
    induction k with
    | zero => simp [weightedL1Norm_one (by simp [geomWeight_def] : geomWeight r 0 = 1)]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      by_cases hr0 : r = 0
      · subst hr0
        have hz : ∀ p : _root_.PowerSeries ℂ,
            HasWeightedL1 (geomWeight 0) p ∧
              weightedL1Norm (geomWeight 0) p = ‖_root_.PowerSeries.constantCoeff p‖ := by
          intro p
          refine ⟨summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_, ?_⟩
          · simp [geomWeight_def, zero_pow (by simpa using hj : j ≠ 0)]
          · rw [weightedL1Norm_def, tsum_eq_single 0 fun j hj ↦ by
              simp [geomWeight_def, zero_pow hj]]
            simp [geomWeight_def]
        refine ⟨(hz (g ^ k * g)).1, ?_⟩
        have h1 := ih.2; have h2 := hle
        rw [(hz (g ^ k)).2] at h1; rw [(hz g).2] at h2
        rw [(hz (g ^ k * g)).2, map_mul, norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hρ k)
      · have hw := isSubmultiplicativeWeight_geomWeight (lt_of_le_of_ne hr (Ne.symm hr0))
        exact ⟨ih.1.mul hw hg, (weightedL1Norm_mul_le hw ih.1 hg).trans
          (mul_le_mul ih.2 hle (tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr j))
            (pow_nonneg hρ k))⟩
  refine weightedSum_of_finsum_bound (wt := geomWeight r) (fun j ↦ pow_nonneg hr j)
    (c := fun k : ℕ ↦ ‖_root_.PowerSeries.coeff k q‖) (W := geomWeight ρ)
    (fun _ ↦ norm_nonneg _) (fun k ↦ pow_nonneg hρ k) hq
    (a := fun k j ↦ _root_.PowerSeries.coeff j (g ^ k))
    (fun k ↦ (hgpow k).1) (fun k ↦ (hgpow k).2)
    fun j ↦ ⟨Finset.range (j + 1), ?_⟩
  rw [_root_.PowerSeries.coeff_subst_eq_sum_range q hg0 j]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr j)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ le_of_eq (by rw [smul_eq_mul, norm_mul, geomWeight_def,
    mul_assoc])

/-- Summability of univariate formal substitution `PowerSeries.subst g q` in
`weightedL1Norm (geomWeight r)`. -/
theorem hasWeightedL1_subst_of_le {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    {g q : _root_.PowerSeries ℂ} (hg : HasWeightedL1 (geomWeight r) g)
    (hg0 : _root_.PowerSeries.constantCoeff g = 0) (hle : weightedL1Norm (geomWeight r) g ≤ ρ)
    (hq : HasWeightedL1 (geomWeight ρ) q) :
    HasWeightedL1 (geomWeight r) (_root_.PowerSeries.subst g q) :=
  (subst_weightedL1_and_le hr hρ hg hg0 hle hq).1

/-- Norm bound `weightedL1Norm (geomWeight r) (q.subst g) ≤ weightedL1Norm (geomWeight ρ) q`. -/
theorem weightedL1Norm_subst_le {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    {g q : _root_.PowerSeries ℂ} (hg : HasWeightedL1 (geomWeight r) g)
    (hg0 : _root_.PowerSeries.constantCoeff g = 0) (hle : weightedL1Norm (geomWeight r) g ≤ ρ)
    (hq : HasWeightedL1 (geomWeight ρ) q) :
    weightedL1Norm (geomWeight r) (_root_.PowerSeries.subst g q) ≤
      weightedL1Norm (geomWeight ρ) q :=
  (subst_weightedL1_and_le hr hρ hg hg0 hle hq).2

end SubstitutionBounds

/-! ### Quantitative Neumann-series inversion and sharpness -/

section NeumannInversion

private lemma isUnit_and_norm_inverse_le_of_algHom {B R : Type*} [NormedCommRing B]
    [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B] [CommRing R] [Algebra ℂ R]
    (φ : B →ₐ[ℂ] R) {s₀ : ℂ} (hs₀ : s₀ ≠ 0) {δ : ℝ} (hδ : δ < 1) (f : B)
    (hclose : ‖f - algebraMap ℂ B s₀‖ ≤ δ * ‖s₀‖) :
    ∃ v : B, IsUnit (φ f) ∧ Ring.inverse (φ f) = φ v ∧ ‖v‖ ≤ ((1 - δ) * ‖s₀‖)⁻¹ := by
  let u : B := s₀⁻¹ • f
  let t : B := 1 - u
  have ht_eq : t = -(s₀⁻¹ • (f - algebraMap ℂ B s₀)) := by
    dsimp [t, u]
    rw [smul_sub, neg_sub, Algebra.smul_def s₀⁻¹ (algebraMap ℂ B s₀), ← map_mul,
      inv_mul_cancel₀ hs₀, map_one]
  have hs₀_pos : 0 < ‖s₀‖ := norm_pos_iff.mpr hs₀
  have ht_le : ‖t‖ ≤ δ := by
    rw [ht_eq, norm_neg]
    calc ‖s₀⁻¹ • (f - algebraMap ℂ B s₀)‖
        ≤ ‖s₀⁻¹‖ * ‖f - algebraMap ℂ B s₀‖ := norm_smul_le _ _
      _ ≤ ‖s₀‖⁻¹ * (δ * ‖s₀‖) := by
          rw [norm_inv]
          exact mul_le_mul_of_nonneg_left hclose (inv_nonneg.mpr hs₀_pos.le)
      _ = δ := by field_simp [hs₀_pos.ne']
  have hδ0 : 0 ≤ δ := (norm_nonneg t).trans ht_le
  have ht_pow : ∀ k : ℕ, ‖t ^ k‖ ≤ δ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih ht_le (norm_nonneg _) (pow_nonneg hδ0 k))
  have hgeom : Summable fun k : ℕ ↦ δ ^ k := summable_geometric_of_lt_one hδ0 hδ
  have hnorm_sum : Summable fun k : ℕ ↦ ‖t ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht_pow hgeom
  let uUnit : Bˣ := Units.oneSub t (lt_of_le_of_lt ht_le hδ)
  have hu_inv_norm : ‖((uUnit⁻¹ : Bˣ) : B)‖ ≤ (1 - δ)⁻¹ := by
    change ‖∑' k : ℕ, t ^ k‖ ≤ (1 - δ)⁻¹
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum ht_pow hgeom).trans_eq (tsum_geometric_of_lt_one hδ0 hδ))
  let v : B := s₀⁻¹ • ((uUnit⁻¹ : Bˣ) : B)
  have hu_eq : (uUnit : B) = u := sub_sub_cancel 1 u
  have hmul : f * v = 1 := by
    have hf_eq : f = s₀ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hs₀, one_smul]
    rw [hf_eq, smul_mul_smul_comm, mul_inv_cancel₀ hs₀, one_smul, ← hu_eq, uUnit.mul_inv]
  have hfv : φ f * φ v = 1 := by rw [← map_mul, hmul, map_one]
  let fUnit : Rˣ := ⟨φ f, φ v, hfv, mul_comm (φ f) (φ v) ▸ hfv⟩
  have hinv_eq : Ring.inverse (φ f) = φ v := by
    change Ring.inverse (fUnit : R) = φ v
    rw [Ring.inverse_unit]; rfl
  refine ⟨v, fUnit.isUnit, hinv_eq, ?_⟩
  calc ‖v‖ ≤ ‖s₀⁻¹‖ * ‖((uUnit⁻¹ : Bˣ) : B)‖ := norm_smul_le _ _
    _ ≤ ‖s₀‖⁻¹ * (1 - δ)⁻¹ := by
        rw [norm_inv]
        exact mul_le_mul_of_nonneg_left hu_inv_norm (inv_nonneg.mpr hs₀_pos.le)
    _ = ((1 - δ) * ‖s₀‖)⁻¹ := by rw [mul_inv, mul_comm]

/-- Quantitative Neumann-series inversion in `weightedL1Norm` for any submultiplicative weight
sequence `w`: if `s₀ ≠ 0`, `δ < 1`, and `weightedL1Norm w (f - C s₀) ≤ δ * ‖s₀‖`, then `f` is
a unit in `PowerSeries ℂ`, `Ring.inverse f` belongs to `HasWeightedL1 w`, and
`weightedL1Norm w (Ring.inverse f) ≤ ((1 - δ) * ‖s₀‖)⁻¹`. -/
theorem isUnit_and_weightedL1Norm_inverse_le {w : ℕ → ℝ} (hw : IsSubmultiplicativeWeight w)
    {s₀ : ℂ} (hs₀ : s₀ ≠ 0) {δ : ℝ} (hδ : δ < 1) {f : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) (hclose : weightedL1Norm w (f - _root_.PowerSeries.C s₀) ≤ δ * ‖s₀‖) :
    IsUnit f ∧ HasWeightedL1 w (Ring.inverse f) ∧
      weightedL1Norm w (Ring.inverse f) ≤ ((1 - δ) * ‖s₀‖)⁻¹ := by
  obtain ⟨v, hu, hinv, hnorm⟩ :=
    isUnit_and_norm_inverse_le_of_algHom (weightedPowerSeriesSubalgebra w hw).val
      hs₀ hδ ⟨f, hf⟩
      (by simpa [WeightedPowerSeries.norm_def, _root_.PowerSeries.algebraMap_apply] using hclose)
  exact ⟨hu, hinv ▸ v.2, hinv ▸ hnorm⟩

/-- Quantitative Neumann-series inversion in `polydiskL1Norm`: if `∀ i, 0 < r i`, `s₀ ≠ 0`,
`δ < 1`, and `polydiskL1Norm r (f - C s₀) ≤ δ * ‖s₀‖`, then `f` is a unit in
`MvPowerSeries (Fin n) ℂ`, `Ring.inverse f` belongs to `HasPolydiskL1 r`, and
`polydiskL1Norm r (Ring.inverse f) ≤ ((1 - δ) * ‖s₀‖)⁻¹`. -/
theorem isUnit_and_polydiskL1Norm_inverse_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {s₀ : ℂ} (hs₀ : s₀ ≠ 0) {δ : ℝ} (hδ : δ < 1) {f : _root_.MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f)
    (hclose : polydiskL1Norm r (f - _root_.MvPowerSeries.C s₀) ≤ δ * ‖s₀‖) :
    IsUnit f ∧ HasPolydiskL1 r (Ring.inverse f) ∧
      polydiskL1Norm r (Ring.inverse f) ≤ ((1 - δ) * ‖s₀‖)⁻¹ := by
  obtain ⟨v, hu, hinv, hnorm⟩ :=
    isUnit_and_norm_inverse_le_of_algHom (polydiskSubalgebra r hr).val
      hs₀ hδ ⟨f, hf⟩
      (by simpa [PolydiskPowerSeries.norm_def, _root_.MvPowerSeries.algebraMap_apply] using hclose)
  exact ⟨hu, hinv ▸ v.2, hinv ▸ hnorm⟩

/-- Sharpness witness for quantitative Neumann-series inversion: on radius `ρ ∈ (0, 1)` in one
variable, `1 - X₀` has perturbation norm `ρ` from `1`, and `Ring.inverse (1 - X₀)` has polydisk
$\ell^1$ norm equal to `(1 - ρ)⁻¹`. -/
theorem polydiskL1Norm_inverse_one_sub_X_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    polydiskL1Norm (fun _ : Fin 1 ↦ ρ)
        (Ring.inverse (1 - _root_.MvPowerSeries.X (0 : Fin 1) : _root_.MvPowerSeries (Fin 1) ℂ)) =
      (1 - ρ)⁻¹ := by
  let g : _root_.MvPowerSeries (Fin 1) ℂ := fun _ ↦ 1
  have hmul : (1 - _root_.MvPowerSeries.X (0 : Fin 1) : _root_.MvPowerSeries (Fin 1) ℂ) * g =
    1 := by
    ext α
    rw [sub_mul, one_mul, map_sub]
    by_cases hα : α 0 = 0
    · have h0 : α = 0 := Finsupp.ext fun i ↦ by fin_cases i; exact hα
      subst h0
      simp only [_root_.MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        _root_.MvPowerSeries.constantCoeff_X, zero_mul, sub_zero,
          _root_.MvPowerSeries.constantCoeff_one]
      rfl
    · have h0 : α ≠ 0 := fun h ↦ hα (by simp [h])
      have hX : _root_.MvPowerSeries.coeff α (_root_.MvPowerSeries.X (0 : Fin 1) * g) = 1 := by
        have hdecomp : α = Finsupp.single 0 1 + (α - Finsupp.single 0 1) :=
          Finsupp.ext fun i ↦ by fin_cases i; simp; omega
        rw [hdecomp, _root_.MvPowerSeries.X_def, _root_.MvPowerSeries.coeff_add_monomial_mul]
        change (1 : ℂ) * 1 = 1; ring
      rw [hX, _root_.MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
      change (1 : ℂ) - 1 = 0; ring
  let u : (_root_.MvPowerSeries (Fin 1) ℂ)ˣ :=
    ⟨1 - _root_.MvPowerSeries.X 0, g, hmul, mul_comm (1 - _root_.MvPowerSeries.X 0) g ▸ hmul⟩
  have hinv : Ring.inverse (1 -
    _root_.MvPowerSeries.X (0 : Fin 1) : _root_.MvPowerSeries (Fin 1) ℂ) = g := by
    change Ring.inverse (u : _root_.MvPowerSeries (Fin 1) ℂ) = g
    rw [Ring.inverse_unit]; rfl
  rw [hinv, polydiskL1Norm_def]
  let e : ℕ ≃ (Fin 1 →₀ ℕ) :=
    { toFun := fun k ↦ Finsupp.single 0 k
      invFun := fun α ↦ α 0
      left_inv := fun k ↦ by simp
      right_inv := fun α ↦ Finsupp.ext fun i ↦ by fin_cases i; simp }
  rw [← e.tsum_eq]
  have hterm : (fun k : ℕ ↦ ‖_root_.MvPowerSeries.coeff (e k) g‖ *
      polydiskWeight (fun _ : Fin 1 ↦ ρ) (e k)) = fun k : ℕ ↦ ρ ^ k := by
    ext k
    change ‖(1 : ℂ)‖ * polydiskWeight (fun _ : Fin 1 ↦ ρ) (Finsupp.single 0 k) = ρ ^ k
    simp
  rw [hterm, tsum_geometric_of_lt_one hρ0.le hρ1]

end NeumannInversion

end PaperLib.PowerSeries
