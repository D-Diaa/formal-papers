module

public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator

/-!
# Regularized Logarithmic Quintic Period and Canonical Mirror Map

The regularized logarithmic Dwork quintic period tail `g₁(z) = ∑_{n ≥ 1} bₙ zⁿ` with
`bₙ = 5 aₙ ∑_{k=n+1}^{5n} 1/k`, its inhomogeneous Picard–Fuchs differential equation, the
normalized period ratio `g₁ / ϖ₀`, and the canonical mirror coordinate
`q_mir(z) = z exp(g₁(z) / ϖ₀(z)) = z + 770 z² + 1014275 z³ + ⋯`.

## Main declarations

- `AlgebraicGeometry.coeff_mul_three`, `AlgebraicGeometry.coeff_of_mul_eq`,
  `AlgebraicGeometry.coeff_subst_of_constantCoeff_zero`.
- `AlgebraicGeometry.quinticLogPeriodCoeff`, `AlgebraicGeometry.quinticLogPeriodCoeff_succ_rel`,
  `AlgebraicGeometry.quinticLogPeriodSeries`,
  `AlgebraicGeometry.quinticPicardFuchsOp_quinticLogPeriodSeries`.
- `AlgebraicGeometry.quinticMirrorRatio`, `AlgebraicGeometry.quinticMirrorCoord`,
  `AlgebraicGeometry.eulerTheta_quinticMirrorCoord`,
  `AlgebraicGeometry.coeff_zero_quinticMirrorCoord`,
  `AlgebraicGeometry.coeff_one_quinticMirrorCoord`,
  `AlgebraicGeometry.coeff_two_quinticMirrorCoord`,
  `AlgebraicGeometry.coeff_three_quinticMirrorCoord`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace AlgebraicGeometry

section LogarithmicPeriodAndMirrorMap

/-- Power-series coefficient helper for degrees `0`, `1`, `2` of a product `a * b`. -/
theorem coeff_mul_three {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 ∧
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 ∧
    (a * b).coeff 2 =
      a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1 + a.coeff 2 * b.coeff 0 := by
  have ha0 : Finset.antidiagonal 0 = ({(0, 0)} : Finset (ℕ × ℕ)) := by decide
  have ha1 : Finset.antidiagonal 1 = ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by decide
  have ha2 : Finset.antidiagonal 2 = ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by decide
  refine ⟨?_, ?_, ?_⟩ <;> rw [PowerSeries.coeff_mul]
  · rw [ha0]; simp
  · rw [ha1]; rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  · rw [ha2]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]

/-- Coefficient solver up to degree `2` for `f * g = h` when `g` has constant term `1`. -/
theorem coeff_of_mul_eq {R : Type*} [CommRing R] {f g h : R⟦X⟧}
    (hmul : f * g = h) (hg0 : g.constantCoeff = 1) :
    f.coeff 0 = h.coeff 0 ∧
    f.coeff 1 = h.coeff 1 - f.coeff 0 * g.coeff 1 ∧
    f.coeff 2 = h.coeff 2 - f.coeff 0 * g.coeff 2 - f.coeff 1 * g.coeff 1 := by
  have hg0' : g.coeff 0 = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  obtain ⟨m0, m1, m2⟩ := coeff_mul_three f g
  rw [hmul, hg0', mul_one] at m0 m1 m2
  refine ⟨m0.symm, ?_, ?_⟩
  · linear_combination -m1
  · linear_combination -m2

/-- Degree-`0`, `1`, `2` Taylor expansion of `f.subst u` for any `u ∈ R⟦X⟧` with `u(0) = 0`. -/
theorem coeff_subst_of_constantCoeff_zero {R : Type*} [CommRing R]
    {u f : R⟦X⟧} (hu : u.constantCoeff = 0) :
    PowerSeries.coeff 0 (f.subst u) = f.coeff 0 ∧
    PowerSeries.coeff 1 (f.subst u) = f.coeff 1 * u.coeff 1 ∧
    PowerSeries.coeff 2 (f.subst u) =
      f.coeff 1 * u.coeff 2 + f.coeff 2 * u.coeff 1 ^ 2 := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr hu
  have hpow : ∀ k d, k < d → PowerSeries.coeff k (u ^ d) = 0 := by
    intro k d hkd
    rw [hv, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hkd)]
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_subst' hsub, finsum_eq_single _ 0]
    · simp
    · intro d hd; simp [hpow 0 d (Nat.pos_of_ne_zero hd)]
  · rw [PowerSeries.coeff_subst' hsub, finsum_eq_single _ 1]
    · simp
    · intro d hd
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · simp [hpow 1 d (by omega)]
  · rw [PowerSeries.coeff_subst' hsub,
      finsum_eq_sum_of_support_subset _ (s := ({1, 2} : Finset ℕ))]
    · rw [Finset.sum_insert (by decide), Finset.sum_singleton, pow_one, smul_eq_mul, smul_eq_mul]
      obtain ⟨_, _, m2⟩ := coeff_mul_three u u
      have hu0 : u.coeff 0 = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff]
      rw [sq, m2, hu0]; ring
    · intro d hd
      rw [Function.mem_support, smul_eq_mul] at hd
      rcases d with _ | _ | _ | d
      · exact False.elim (hd (by simp))
      · simp
      · simp
      · exact False.elim (hd (by rw [hpow 2 (d + 3) (by omega), mul_zero]))

/-- Coefficient `bₙ = 5 aₙ ∑_{k=n+1}^{5n} 1/k ∈ ℚ` of the regularized logarithmic Dwork quintic
period tail `g₁(z) = ∑_{n ≥ 1} bₙ zⁿ` (vanishing at `n = 0` since `Icc 1 0 = ∅`). -/
def quinticLogPeriodCoeff (n : ℕ) : ℚ :=
  5 * (quinticPeriodCoeff n : ℚ) * ∑ k ∈ Finset.Icc (n + 1) (5 * n), (1 / (k : ℚ))

/-- Definitional harmonic-sum formula for `quinticLogPeriodCoeff`. -/
theorem quinticLogPeriodCoeff_def (n : ℕ) :
    quinticLogPeriodCoeff n =
      5 * (quinticPeriodCoeff n : ℚ) * ∑ k ∈ Finset.Icc (n + 1) (5 * n), (1 / (k : ℚ)) :=
  rfl

/-- Initial logarithmic period coefficient `b₀ = 0`. -/
@[simp, grind =]
theorem quinticLogPeriodCoeff_zero : quinticLogPeriodCoeff 0 = 0 := by simp [quinticLogPeriodCoeff]

/-- First logarithmic period coefficient `b₁ = 600 (1/2 + 1/3 + 1/4 + 1/5) = 770`. -/
@[simp, grind =]
theorem quinticLogPeriodCoeff_one : quinticLogPeriodCoeff 1 = 770 := by
  rw [quinticLogPeriodCoeff, quinticPeriodCoeff_one]
  have h : Finset.Icc 2 5 = ({2, 3, 4, 5} : Finset ℕ) := by decide
  rw [h]
  norm_num

/-- Second logarithmic period coefficient `b₂ = 5 · 113400 ∑_{k=3}^{10} 1/k = 810225`. -/
@[simp, grind =]
theorem quinticLogPeriodCoeff_two : quinticLogPeriodCoeff 2 = 810225 := by
  rw [quinticLogPeriodCoeff, quinticPeriodCoeff_two]
  have h : Finset.Icc 3 10 = ({3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [h]
  norm_num

/-- Harmonic-sum telescoping identity shifting `∑_{k=n+1}^{5n} 5/k` to `n + 1`. -/
private lemma harmonic_shift_quintic (n : ℕ) :
    5 * ∑ k ∈ Finset.Icc (n + 2) (5 * n + 5), (1 / (k : ℚ)) =
      5 * ∑ k ∈ Finset.Icc (n + 1) (5 * n), (1 / (k : ℚ)) - 4 / (n + 1 : ℚ) +
        (5 / (5 * n + 1 : ℚ) + 5 / (5 * n + 2 : ℚ) +
          5 / (5 * n + 3 : ℚ) + 5 / (5 * n + 4 : ℚ)) := by
  have hleft :
      ∑ k ∈ Finset.Icc (n + 1) (5 * n + 5), (1 / (k : ℚ)) =
        1 / (n + 1 : ℚ) + ∑ k ∈ Finset.Icc (n + 2) (5 * n + 5), (1 / (k : ℚ)) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : n + 1 ≤ 5 * n + 5),
      Finset.sum_insert (by simp)]
    push_cast
    rfl
  have hright :
      ∑ k ∈ Finset.Icc (n + 1) (5 * n + 5), (1 / (k : ℚ)) =
        ∑ k ∈ Finset.Icc (n + 1) (5 * n), (1 / (k : ℚ)) +
          (1 / (5 * n + 1 : ℚ) + 1 / (5 * n + 2 : ℚ) + 1 / (5 * n + 3 : ℚ) +
            1 / (5 * n + 4 : ℚ) + 1 / (5 * n + 5 : ℚ)) := by
    iterate 5 rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring
  have h5 : (5 : ℚ) * (1 / (5 * (n : ℚ) + 5)) = 1 / ((n : ℚ) + 1) := by
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [show 5 * (n : ℚ) + 5 = 5 * ((n : ℚ) + 1) by ring]
    field_simp
  linear_combination 5 * hright - 5 * hleft + h5

/-- Exact inhomogeneous recurrence
`(n + 1)⁴ b_{n+1} - Q_PF(n) bₙ = -4(n + 1)³ a_{n+1} + Q'_PF(n) aₙ`
for the logarithmic quintic period coefficients. -/
theorem quinticLogPeriodCoeff_succ_rel (n : ℕ) :
    ((n + 1) ^ 4) • quinticLogPeriodCoeff (n + 1) -
      quinticPicardFuchsPoly.eval (n : ℤ) • quinticLogPeriodCoeff n =
    (-4 : ℤ) • (((n + 1) ^ 3) • (quinticPeriodCoeff (n + 1) : ℚ)) +
      (Polynomial.derivative quinticPicardFuchsPoly).eval (n : ℤ) •
        (quinticPeriodCoeff n : ℚ) := by
  have hrec : ((n + 1 : ℚ) ^ 4) * (quinticPeriodCoeff (n + 1) : ℚ) =
      5 * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) *
        (quinticPeriodCoeff n : ℚ) := by
    exact_mod_cast quinticPeriodCoeff_succ_mul n
  have hderiv : ((Polynomial.derivative quinticPicardFuchsPoly).eval (n : ℤ) : ℤ) =
      25 * ((5 * (n : ℤ) + 2) * (5 * n + 3) * (5 * n + 4) +
        (5 * n + 1) * (5 * n + 3) * (5 * n + 4) +
        (5 * n + 1) * (5 * n + 2) * (5 * n + 4) +
        (5 * n + 1) * (5 * n + 2) * (5 * n + 3)) := by
    rw [quinticPicardFuchsPoly_eq_expanded]
    simp [Polynomial.derivative_add, Polynomial.derivative_mul]
    ring
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h51 : (5 * (n : ℚ) + 1) ≠ 0 := by positivity
  have h52 : (5 * (n : ℚ) + 2) ≠ 0 := by positivity
  have h53 : (5 * (n : ℚ) + 3) ≠ 0 := by positivity
  have h54 : (5 * (n : ℚ) + 4) ≠ 0 := by positivity
  simp only [nsmul_eq_mul, zsmul_eq_mul, quinticLogPeriodCoeff, eval_quinticPicardFuchsPoly, hderiv]
  push_cast
  rw [show 5 * (n + 1) = 5 * n + 5 by omega]
  have hh := harmonic_shift_quintic n
  have hc0 : ((n : ℚ) + 1) ^ 4 * (4 / ((n : ℚ) + 1)) = 4 * ((n : ℚ) + 1) ^ 3 := by
    field_simp
  have hc1 : (5 * (5 * (n : ℚ) + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4)) *
      (5 / (5 * n + 1 : ℚ) + 5 / (5 * n + 2 : ℚ) +
        5 / (5 * n + 3 : ℚ) + 5 / (5 * n + 4 : ℚ)) =
      25 * ((5 * (n : ℚ) + 2) * (5 * n + 3) * (5 * n + 4) +
        (5 * n + 1) * (5 * n + 3) * (5 * n + 4) +
        (5 * n + 1) * (5 * n + 2) * (5 * n + 4) +
        (5 * n + 1) * (5 * n + 2) * (5 * n + 3)) := by
    field_simp
    ring
  linear_combination
    ((n : ℚ) + 1) ^ 4 * (quinticPeriodCoeff (n + 1) : ℚ) * hh +
      (5 * ∑ k ∈ Finset.Icc (n + 1) (5 * n), (1 / (k : ℚ)) +
        (5 / (5 * (n : ℚ) + 1) + 5 / (5 * n + 2) + 5 / (5 * n + 3) + 5 / (5 * n + 4))) * hrec -
      (quinticPeriodCoeff (n + 1) : ℚ) * hc0 +
      (quinticPeriodCoeff n : ℚ) * hc1

/-- The regularized logarithmic Dwork quintic period tail `g₁(X) = ∑_{n ≥ 1} bₙ Xⁿ ∈ ℚ⟦X⟧`. -/
def quinticLogPeriodSeries : ℚ⟦X⟧ := PowerSeries.mk quinticLogPeriodCoeff

/-- Definitional power-series construction of `quinticLogPeriodSeries`. -/
theorem quinticLogPeriodSeries_def :
    quinticLogPeriodSeries = PowerSeries.mk quinticLogPeriodCoeff := rfl

/-- The `n`-th coefficient of `quinticLogPeriodSeries` is `quinticLogPeriodCoeff n`. -/
@[simp, grind =]
theorem coeff_quinticLogPeriodSeries (n : ℕ) :
    quinticLogPeriodSeries.coeff n = quinticLogPeriodCoeff n := PowerSeries.coeff_mk _ _

/-- The regularized logarithmic period tail `g₁` has constant term `0`. -/
@[simp, grind =]
theorem constantCoeff_quinticLogPeriodSeries :
    quinticLogPeriodSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_quinticLogPeriodSeries,
    quinticLogPeriodCoeff_zero]

/-- Inhomogeneous Picard–Fuchs differential equation for the logarithmic period tail `g₁`:
`ℒ_{PF,ℚ}(g₁) = -4 θ³(ϖ_{0,ℚ}) + X · Q'_PF(θ)(ϖ_{0,ℚ})`, encoding `ℒ_PF(ϖ₀ log X + g₁) = 0`. -/
theorem quinticPicardFuchsOp_quinticLogPeriodSeries :
    quinticPicardFuchsOp ℚ quinticLogPeriodSeries =
      (-4 : ℤ) • (PowerSeries.eulerTheta ℚ ^ 3) (quinticPeriodSeries ℚ) +
        PowerSeries.X *
          (Polynomial.aeval (PowerSeries.eulerTheta ℚ)
            (Polynomial.derivative quinticPicardFuchsPoly)) (quinticPeriodSeries ℚ) := by
  ext (_ | n)
  · rw [coeff_zero_quinticPicardFuchsOp, map_add, map_zsmul,
      PowerSeries.coeff_pow_eulerTheta]
    simp
  · rw [coeff_succ_quinticPicardFuchsOp, coeff_quinticLogPeriodSeries,
      coeff_quinticLogPeriodSeries, map_add, map_zsmul, PowerSeries.coeff_pow_eulerTheta,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_aeval_eulerTheta,
      coeff_quinticPeriodSeries, coeff_quinticPeriodSeries]
    exact quinticLogPeriodCoeff_succ_rel n

/-- The normalized logarithmic period ratio `g₁(X) / ϖ_{0,ℚ}(X) ∈ ℚ⟦X⟧`, defined without field
division via `PowerSeries.invOfUnit`. -/
noncomputable def quinticMirrorRatio : ℚ⟦X⟧ :=
  quinticLogPeriodSeries * PowerSeries.invOfUnit (quinticPeriodSeries ℚ) 1

/-- Definitional formula for `quinticMirrorRatio`. -/
theorem quinticMirrorRatio_def :
    quinticMirrorRatio =
      quinticLogPeriodSeries * PowerSeries.invOfUnit (quinticPeriodSeries ℚ) 1 :=
  rfl

/-- The normalized logarithmic period ratio `g₁ / ϖ₀` has constant term `0`. -/
@[simp, grind =]
theorem constantCoeff_quinticMirrorRatio :
    quinticMirrorRatio.constantCoeff = 0 := by simp [quinticMirrorRatio]

/-- Degree-`0` coefficient `[z⁰](g₁ / ϖ₀) = 0`. -/
@[simp, grind =]
theorem coeff_zero_quinticMirrorRatio : quinticMirrorRatio.coeff 0 = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_quinticMirrorRatio]

/-- Degree-`1` coefficient `[z¹](g₁ / ϖ₀) = 770`. -/
@[simp, grind =]
theorem coeff_one_quinticMirrorRatio : quinticMirrorRatio.coeff 1 = 770 := by
  have hmul : quinticMirrorRatio * quinticPeriodSeries ℚ = quinticLogPeriodSeries := by
    rw [quinticMirrorRatio, mul_assoc,
      PowerSeries.invOfUnit_mul _ 1 (constantCoeff_quinticPeriodSeries ℚ), mul_one]
  obtain ⟨h0, h1, _⟩ := coeff_of_mul_eq hmul (constantCoeff_quinticPeriodSeries ℚ)
  rw [h0] at h1
  simp only [coeff_quinticLogPeriodSeries, quinticLogPeriodCoeff_zero,
    quinticLogPeriodCoeff_one, zero_mul, sub_zero] at h1
  exact h1

/-- Degree-`2` coefficient `[z²](g₁ / ϖ₀) = 717825`. -/
@[simp, grind =]
theorem coeff_two_quinticMirrorRatio : quinticMirrorRatio.coeff 2 = 717825 := by
  have hmul : quinticMirrorRatio * quinticPeriodSeries ℚ = quinticLogPeriodSeries := by
    rw [quinticMirrorRatio, mul_assoc,
      PowerSeries.invOfUnit_mul _ 1 (constantCoeff_quinticPeriodSeries ℚ), mul_one]
  obtain ⟨_, _, h2⟩ := coeff_of_mul_eq hmul (constantCoeff_quinticPeriodSeries ℚ)
  rw [coeff_zero_quinticMirrorRatio, coeff_one_quinticMirrorRatio] at h2
  simp only [coeff_quinticLogPeriodSeries, quinticLogPeriodCoeff_two,
    coeff_quinticPeriodSeries, quinticPeriodCoeff_one] at h2
  norm_num at h2
  exact h2

/-- The canonical mirror coordinate series `q_mir(X) = X exp(g₁(X) / ϖ_{0,ℚ}(X)) ∈ ℚ⟦X⟧`. -/
noncomputable def quinticMirrorCoord : ℚ⟦X⟧ :=
  PowerSeries.X * (PowerSeries.exp ℚ).subst quinticMirrorRatio

/-- Definitional formula `quinticMirrorCoord = X * exp(quinticMirrorRatio)`. -/
theorem quinticMirrorCoord_def :
    quinticMirrorCoord = PowerSeries.X * (PowerSeries.exp ℚ).subst quinticMirrorRatio := rfl

/-- Logarithmic Jacobian identity for the mirror coordinate:
`θ(q_mir) = (1 + θ(g₁ / ϖ_{0,ℚ})) · q_mir`. -/
theorem eulerTheta_quinticMirrorCoord :
    PowerSeries.eulerTheta ℚ quinticMirrorCoord =
      (1 + PowerSeries.eulerTheta ℚ quinticMirrorRatio) * quinticMirrorCoord :=
  PowerSeries.eulerTheta_X_mul_subst_exp constantCoeff_quinticMirrorRatio

/-- The canonical mirror coordinate `q_mir` has constant term `0`. -/
@[simp, grind =]
theorem constantCoeff_quinticMirrorCoord : quinticMirrorCoord.constantCoeff = 0 := by
  simp [quinticMirrorCoord]

/-- Degree-`0` mirror-map coefficient `[z⁰](q_mir) = 0`. -/
@[simp, grind =]
theorem coeff_zero_quinticMirrorCoord : quinticMirrorCoord.coeff 0 = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_quinticMirrorCoord]

/-- Degree-`1` mirror-map coefficient `[z¹](q_mir) = 1`. -/
@[simp, grind =]
theorem coeff_one_quinticMirrorCoord : quinticMirrorCoord.coeff 1 = 1 := by
  obtain ⟨he0, _, _⟩ :=
    coeff_subst_of_constantCoeff_zero (f := PowerSeries.exp ℚ) constantCoeff_quinticMirrorRatio
  rw [quinticMirrorCoord, PowerSeries.coeff_succ_X_mul, he0, PowerSeries.coeff_exp]
  norm_num

/-- Degree-`2` mirror-map coefficient `[z²](q_mir) = 770`. -/
@[simp, grind =]
theorem coeff_two_quinticMirrorCoord : quinticMirrorCoord.coeff 2 = 770 := by
  obtain ⟨_, he1, _⟩ :=
    coeff_subst_of_constantCoeff_zero (f := PowerSeries.exp ℚ) constantCoeff_quinticMirrorRatio
  rw [quinticMirrorCoord, PowerSeries.coeff_succ_X_mul, he1, PowerSeries.coeff_exp,
    coeff_one_quinticMirrorRatio]
  norm_num

/-- Third mirror-map coefficient `[z³](q_mir) = 717825 + 770² / 2 = 1014275`. -/
@[simp, grind =]
theorem coeff_three_quinticMirrorCoord : quinticMirrorCoord.coeff 3 = 1014275 := by
  obtain ⟨_, _, he2⟩ :=
    coeff_subst_of_constantCoeff_zero (f := PowerSeries.exp ℚ) constantCoeff_quinticMirrorRatio
  rw [quinticMirrorCoord, PowerSeries.coeff_succ_X_mul, he2, PowerSeries.coeff_exp,
    PowerSeries.coeff_exp, coeff_one_quinticMirrorRatio, coeff_two_quinticMirrorRatio]
  norm_num

end LogarithmicPeriodAndMirrorMap

end AlgebraicGeometry
