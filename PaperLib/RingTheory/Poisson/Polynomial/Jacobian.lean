module

public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation

import PaperLib.RingTheory.Poisson.Basic.Subalgebra

/-!
# Sklyanin–Polishchuk Jacobian Bracket and Klein $E_8$ Hypersurface Descent

Building on `PaperLib.RingTheory.Poisson.Polynomial.Biderivation` and
`PaperLib.RingTheory.Poisson.Basic.Subalgebra`, this module constructs the 3-variable
Sklyanin–Polishchuk Nambu–Jacobian bracket `MvPolynomial.jacobianBracket Φ` on
`MvPolynomial (Fin 3) R` for an arbitrary potential `Φ` over any commutative ring `R`, establishes
its `3 × 3` determinant and `polyBiderivation` curl-matrix representations, proves the Poisson
bracket axioms and Casimir centrality of `Φ`, constructs the quotient hypersurface Poisson bracket
`MvPolynomial.jacobianHypersurfaceBracket Φ c`, verifies the nonzero Klein $E_8$ hypersurface
coordinate brackets (`MvPolynomial.kleinE8Potential`), and supplies a `[Nontrivial R]` witness
showing that alternating skew-symmetric polynomial biderivations need not satisfy the
Schouten–Jacobi identity (`MvPolynomial.not_isPoissonBracket_polyBiderivation_witness`).

## Main declarations

- `MvPolynomial.jacobianBracket`, `MvPolynomial.jacobianBracket_apply`,
  `MvPolynomial.jacobianBracket_apply_eq_det`, `MvPolynomial.jacobianBracket_X_zero_X_one`,
  `MvPolynomial.jacobianBracket_X_one_X_two`, `MvPolynomial.jacobianBracket_X_two_X_zero`,
  `MvPolynomial.jacobianBracket_eq_polyBiderivation`.
- `MvPolynomial.isPoissonBracket_jacobianBracket`,
  `MvPolynomial.mem_poissonCenter_jacobianBracket_self`,
  `MvPolynomial.isPoissonIdeal_span_sub_C_jacobianBracket`.
- `MvPolynomial.jacobianHypersurfaceBracket`, `MvPolynomial.jacobianHypersurfaceBracket_def`,
  `MvPolynomial.jacobianHypersurfaceBracket_mk_mk`,
  `MvPolynomial.isPoissonBracket_jacobianHypersurfaceBracket`.
- `MvPolynomial.kleinE8Potential`, `MvPolynomial.kleinE8Potential_def`,
  `MvPolynomial.pderiv_zero_kleinE8Potential`, `MvPolynomial.pderiv_one_kleinE8Potential`,
  `MvPolynomial.pderiv_two_kleinE8Potential`,
  `MvPolynomial.jacobianHypersurfaceBracket_kleinE8Potential_X_zero_X_one`,
  `MvPolynomial.jacobianHypersurfaceBracket_kleinE8Potential_X_one_X_two`,
  `MvPolynomial.jacobianHypersurfaceBracket_kleinE8Potential_X_two_X_zero`,
  `MvPolynomial.jacobianHypersurfaceBracket_kleinE8Potential_coords`,
  `MvPolynomial.jacobianHypersurfaceBracket_kleinE8Potential_zero_ne_zero`.
- `MvPolynomial.not_isPoissonBracket_polyBiderivation_witness`,
  `MvPolynomial.exists_alternating_skew_polyBiderivation_not_isPoissonBracket`.
-/

public section

namespace MvPolynomial

/-! ### Sklyanin–Polishchuk Jacobian bracket and Klein $E_8$ hypersurface descent -/

section Jacobian

variable {R : Type*} [CommRing R]

/-- The 3-variable Nambu–Jacobian `R`-bilinear bracket on `MvPolynomial (Fin 3) R` associated to a
potential `Φ : MvPolynomial (Fin 3) R`, defined by the `3 × 3` Jacobian determinant
`det [∇Φ; ∇f; ∇g]`. -/
noncomputable def jacobianBracket (Φ : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R →ₗ[R] MvPolynomial (Fin 3) R →ₗ[R] MvPolynomial (Fin 3) R :=
  LinearMap.casimirScale (pderiv 0 Φ) (LinearMap.derivPairBracket (pderiv 1) (pderiv 2)) +
    LinearMap.casimirScale (pderiv 1 Φ) (LinearMap.derivPairBracket (pderiv 2) (pderiv 0)) +
    LinearMap.casimirScale (pderiv 2 Φ) (LinearMap.derivPairBracket (pderiv 0) (pderiv 1))

/-- Explicit cofactor expansion of `jacobianBracket Φ f g`. -/
theorem jacobianBracket_apply (Φ f g : MvPolynomial (Fin 3) R) :
    jacobianBracket Φ f g =
      pderiv 0 Φ * (pderiv 1 f * pderiv 2 g - pderiv 2 f * pderiv 1 g) +
        pderiv 1 Φ * (pderiv 2 f * pderiv 0 g - pderiv 0 f * pderiv 2 g) +
        pderiv 2 Φ * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g) := by
  simp only [jacobianBracket, LinearMap.add_apply, LinearMap.casimirScale_apply,
    LinearMap.derivPairBracket_apply]

/-- `3 × 3` Jacobian determinant representation of `jacobianBracket Φ f g`. -/
theorem jacobianBracket_apply_eq_det (Φ f g : MvPolynomial (Fin 3) R) :
    jacobianBracket Φ f g =
      (Matrix.of ![![pderiv 0 Φ, pderiv 1 Φ, pderiv 2 Φ],
        ![pderiv 0 f, pderiv 1 f, pderiv 2 f],
        ![pderiv 0 g, pderiv 1 g, pderiv 2 g]]).det := by
  rw [Matrix.det_fin_three, jacobianBracket_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Evaluation `{X 0, X 1}_Φ = ∂_2 Φ` of the Jacobian bracket. -/
@[simp, grind =]
theorem jacobianBracket_X_zero_X_one (Φ : MvPolynomial (Fin 3) R) :
    jacobianBracket Φ (X 0) (X 1) = pderiv 2 Φ := by
  simp only [jacobianBracket_apply, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- Evaluation `{X 1, X 2}_Φ = ∂_0 Φ` of the Jacobian bracket. -/
@[simp, grind =]
theorem jacobianBracket_X_one_X_two (Φ : MvPolynomial (Fin 3) R) :
    jacobianBracket Φ (X 1) (X 2) = pderiv 0 Φ := by
  simp only [jacobianBracket_apply, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- Evaluation `{X 2, X 0}_Φ = ∂_1 Φ` of the Jacobian bracket. -/
@[simp, grind =]
theorem jacobianBracket_X_two_X_zero (Φ : MvPolynomial (Fin 3) R) :
    jacobianBracket Φ (X 2) (X 0) = pderiv 1 Φ := by
  simp only [jacobianBracket_apply, pderiv_X_self,
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
  ring

/-- Realization of `jacobianBracket Φ` as `polyBiderivation` attached to its `3 × 3` antisymmetric
curl matrix. -/
theorem jacobianBracket_eq_polyBiderivation (Φ : MvPolynomial (Fin 3) R) :
    jacobianBracket Φ =
      polyBiderivation fun i j ↦
        Matrix.of ![![0, pderiv 2 Φ, -pderiv 1 Φ],
          ![-pderiv 2 Φ, 0, pderiv 0 Φ],
          ![pderiv 1 Φ, -pderiv 0 Φ, 0]] i j := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  rw [polyBiderivation_eq_sum, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, jacobianBracket_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Sklyanin–Polishchuk Theorem: for any commutative ring `R` and potential
`Φ : MvPolynomial (Fin 3) R`, `jacobianBracket Φ` is an algebraic Poisson bracket on
`MvPolynomial (Fin 3) R`. -/
theorem isPoissonBracket_jacobianBracket (Φ : MvPolynomial (Fin 3) R) :
    (jacobianBracket Φ).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by rw [jacobianBracket_apply]; ring, fun f g h ↦ ?_,
    fun f g h ↦ by simp only [jacobianBracket_apply, pderiv_mul]; ring⟩
  simp only [jacobianBracket_apply, map_add, map_sub, pderiv_mul,
    pderiv_comm (1 : Fin 3) 0, pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1]
  ring

/-- The potential `Φ` is a Casimir element of `jacobianBracket Φ`. -/
theorem mem_poissonCenter_jacobianBracket_self (Φ : MvPolynomial (Fin 3) R) :
    Φ ∈ (isPoissonBracket_jacobianBracket Φ).poissonCenter := by
  rw [(isPoissonBracket_jacobianBracket Φ).mem_poissonCenter_iff]
  intro g
  rw [jacobianBracket_apply]
  ring

/-- For every scalar `c : R`, the hypersurface ideal `Ideal.span {Φ - C c}` is a Poisson ideal for
`jacobianBracket Φ`. -/
theorem isPoissonIdeal_span_sub_C_jacobianBracket (Φ : MvPolynomial (Fin 3) R) (c : R) :
    (jacobianBracket Φ).IsPoissonIdeal (Ideal.span {Φ - C c}) :=
  (isPoissonBracket_jacobianBracket Φ).isPoissonIdeal_span_singleton_of_mem_poissonCenter <|
    sub_mem (mem_poissonCenter_jacobianBracket_self Φ)
      ((DFunLike.congr_fun (algebraMap_eq R (Fin 3)) c) ▸
        (isPoissonBracket_jacobianBracket Φ).poissonCenter.algebraMap_mem c)

/-- Canonical quotient Poisson bracket on the affine hypersurface coordinate algebra
`MvPolynomial (Fin 3) R ⧸ Ideal.span {Φ - C c}` induced by `jacobianBracket Φ`. -/
noncomputable def jacobianHypersurfaceBracket (Φ : MvPolynomial (Fin 3) R) (c : R) :
    (MvPolynomial (Fin 3) R ⧸ Ideal.span {Φ - C c}) →ₗ[R]
      (MvPolynomial (Fin 3) R ⧸ Ideal.span {Φ - C c}) →ₗ[R]
        (MvPolynomial (Fin 3) R ⧸ Ideal.span {Φ - C c}) :=
  (isPoissonBracket_jacobianBracket Φ).quotient (Ideal.span {Φ - C c})
    (isPoissonIdeal_span_sub_C_jacobianBracket Φ c)

/-- Definitional unfolding of `MvPolynomial.jacobianHypersurfaceBracket`. -/
theorem jacobianHypersurfaceBracket_def (Φ : MvPolynomial (Fin 3) R) (c : R) :
    jacobianHypersurfaceBracket Φ c =
      (isPoissonBracket_jacobianBracket Φ).quotient (Ideal.span {Φ - C c})
        (isPoissonIdeal_span_sub_C_jacobianBracket Φ c) := by rfl

/-- Evaluation of `jacobianHypersurfaceBracket Φ c` on cosets in
`MvPolynomial (Fin 3) R ⧸ Ideal.span {Φ - C c}`. -/
@[simp, grind =]
theorem jacobianHypersurfaceBracket_mk_mk (Φ : MvPolynomial (Fin 3) R) (c : R)
    (f g : MvPolynomial (Fin 3) R) :
    jacobianHypersurfaceBracket Φ c
        (Ideal.Quotient.mk (Ideal.span {Φ - C c}) f)
        (Ideal.Quotient.mk (Ideal.span {Φ - C c}) g) =
      Ideal.Quotient.mk (Ideal.span {Φ - C c}) (jacobianBracket Φ f g) :=
  (isPoissonBracket_jacobianBracket Φ).quotient_mk_mk _ _ f g

/-- The induced hypersurface bracket `jacobianHypersurfaceBracket Φ c` is a Poisson bracket. -/
theorem isPoissonBracket_jacobianHypersurfaceBracket (Φ : MvPolynomial (Fin 3) R) (c : R) :
    (jacobianHypersurfaceBracket Φ c).IsPoissonBracket :=
  (isPoissonBracket_jacobianBracket Φ).isPoissonBracket_quotient _ _

variable (R) in
/-- The Klein $E_8$ surface potential `x₀² + x₁³ + x₂⁵` in `MvPolynomial (Fin 3) R`. -/
noncomputable def kleinE8Potential : MvPolynomial (Fin 3) R :=
  X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 5

variable (R) in
/-- Explicit polynomial expansion of `MvPolynomial.kleinE8Potential`. -/
theorem kleinE8Potential_def :
    kleinE8Potential R = X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 5 := by rfl

variable (R) in
/-- Partial derivative `∂_0 (x₀² + x₁³ + x₂⁵) = 2 x₀` of `kleinE8Potential R`. -/
theorem pderiv_zero_kleinE8Potential :
    pderiv 0 (kleinE8Potential R) = 2 * X 0 := by
  rw [kleinE8Potential_def, map_add, map_add, pderiv_pow, pderiv_pow, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  simp

variable (R) in
/-- Partial derivative `∂_1 (x₀² + x₁³ + x₂⁵) = 3 x₁²` of `kleinE8Potential R`. -/
theorem pderiv_one_kleinE8Potential :
    pderiv 1 (kleinE8Potential R) = 3 * X 1 ^ 2 := by
  rw [kleinE8Potential_def, map_add, map_add, pderiv_pow, pderiv_pow, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  simp

variable (R) in
/-- Partial derivative `∂_2 (x₀² + x₁³ + x₂⁵) = 5 x₂⁴` of `kleinE8Potential R`. -/
theorem pderiv_two_kleinE8Potential :
    pderiv 2 (kleinE8Potential R) = 5 * X 2 ^ 4 := by
  rw [kleinE8Potential_def, map_add, map_add, pderiv_pow, pderiv_pow, pderiv_pow,
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), pderiv_X_self]
  simp

/-- Coordinate Poisson bracket `{x₀, x₁} = 5 x₂⁴` on the Klein $E_8$ hypersurface. -/
theorem jacobianHypersurfaceBracket_kleinE8Potential_X_zero_X_one (c : R) :
    jacobianHypersurfaceBracket (kleinE8Potential R) c
        (Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 0))
        (Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 1)) =
      5 * Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 2) ^ 4 := by
  rw [jacobianHypersurfaceBracket_mk_mk, jacobianBracket_X_zero_X_one,
    pderiv_two_kleinE8Potential, map_mul, map_ofNat, map_pow]

/-- Coordinate Poisson bracket `{x₁, x₂} = 2 x₀` on the Klein $E_8$ hypersurface. -/
theorem jacobianHypersurfaceBracket_kleinE8Potential_X_one_X_two (c : R) :
    jacobianHypersurfaceBracket (kleinE8Potential R) c
        (Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 1))
        (Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 2)) =
      2 * Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 0) := by
  rw [jacobianHypersurfaceBracket_mk_mk, jacobianBracket_X_one_X_two,
    pderiv_zero_kleinE8Potential, map_mul, map_ofNat]

/-- Coordinate Poisson bracket `{x₂, x₀} = 3 x₁²` on the Klein $E_8$ hypersurface. -/
theorem jacobianHypersurfaceBracket_kleinE8Potential_X_two_X_zero (c : R) :
    jacobianHypersurfaceBracket (kleinE8Potential R) c
        (Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 2))
        (Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 0)) =
      3 * Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C c}) (X 1) ^ 2 := by
  rw [jacobianHypersurfaceBracket_mk_mk, jacobianBracket_X_two_X_zero,
    pderiv_one_kleinE8Potential, map_mul, map_ofNat, map_pow]

/-- Coordinate Poisson brackets `{x₀, x₁} = 5 x₂⁴`, `{x₁, x₂} = 2 x₀`, and `{x₂, x₀} = 3 x₁²`
modulo `(x₀² + x₁³ + x₂⁵ - c)` on the Klein $E_8$ hypersurface. -/
theorem jacobianHypersurfaceBracket_kleinE8Potential_coords (c : R) :
    let I : Ideal (MvPolynomial (Fin 3) R) := Ideal.span {kleinE8Potential R - C c}
    let B := jacobianHypersurfaceBracket (kleinE8Potential R) c
    let x₀ := Ideal.Quotient.mk I (X 0)
    let x₁ := Ideal.Quotient.mk I (X 1)
    let x₂ := Ideal.Quotient.mk I (X 2)
    B x₀ x₁ = 5 * x₂ ^ 4 ∧ B x₁ x₂ = 2 * x₀ ∧ B x₂ x₀ = 3 * x₁ ^ 2 :=
  ⟨jacobianHypersurfaceBracket_kleinE8Potential_X_zero_X_one c,
    jacobianHypersurfaceBracket_kleinE8Potential_X_one_X_two c,
    jacobianHypersurfaceBracket_kleinE8Potential_X_two_X_zero c⟩

/-- Over any nontrivial commutative ring `R` (regardless of characteristic), the Klein $E_8$
singular hypersurface Poisson bracket at `c = 0` is nonzero. -/
theorem jacobianHypersurfaceBracket_kleinE8Potential_zero_ne_zero [Nontrivial R] :
    jacobianHypersurfaceBracket (kleinE8Potential R) 0 ≠ 0 := by
  intro h0
  have h12 := jacobianHypersurfaceBracket_kleinE8Potential_X_one_X_two (R := R) 0
  have h20 := jacobianHypersurfaceBracket_kleinE8Potential_X_two_X_zero (R := R) 0
  have h12' : Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C 0}) (2 * X 0) = 0 := by
    rw [map_mul, map_ofNat, ← h12, h0, LinearMap.zero_apply, LinearMap.zero_apply]
  have h20' : Ideal.Quotient.mk (Ideal.span {kleinE8Potential R - C 0}) (3 * X 1 ^ 2) = 0 := by
    rw [map_mul, map_ofNat, map_pow, ← h20, h0, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem, map_zero, sub_zero] at h12' h20'
  obtain ⟨q0, hq0⟩ := Ideal.mem_span_singleton.mp h12'
  obtain ⟨q1, hq1⟩ := Ideal.mem_span_singleton.mp h20'
  let ev0 : MvPolynomial (Fin 3) R →ₐ[R] Polynomial R := aeval ![Polynomial.X, 0, 0]
  let ev1 : MvPolynomial (Fin 3) R →ₐ[R] Polynomial R := aeval ![0, Polynomial.X, 0]
  have hr2 : (2 : R) = 0 := by
    simpa [ev0, kleinE8Potential_def, Polynomial.coeff_X_pow_mul'] using
      congrArg (fun p ↦ (ev0 p).coeff 1) hq0
  have hr3 : (3 : R) = 0 := by
    simpa [ev1, kleinE8Potential_def, Polynomial.coeff_X_pow_mul'] using
      congrArg (fun p ↦ (ev1 p).coeff 2) hq1
  have h1 : (1 : R) = 0 := by
    calc (1 : R) = (3 : R) - (2 : R) := by ring
      _ = 0 := by rw [hr3, hr2, sub_zero]
  exact one_ne_zero h1

/-- Non-Poisson alternating skew-symmetric polynomial biderivation witness over `[Nontrivial R]`:
the `3 × 3` matrix with `{X 0, X 1} = 1`, `{X 1, X 2} = X 1`, and `{X 2, X 0} = 0` is alternating
and skew-symmetric yet violates the Schouten-Jacobi identity. -/
theorem not_isPoissonBracket_polyBiderivation_witness [Nontrivial R] :
    let π : Fin 3 → Fin 3 → MvPolynomial (Fin 3) R := fun i j ↦
      Matrix.of ![![0, 1, 0], ![-1, 0, X 1], ![0, -X 1, 0]] i j
    (∀ i : Fin 3, π i i = 0) ∧
      (∀ i j : Fin 3, π i j = -π j i) ∧
      ¬ (polyBiderivation π).IsPoissonBracket := by
  intro π
  refine ⟨fun i ↦ by fin_cases i <;> rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [π],
    fun hB ↦ ?_⟩
  have hj := ((isPoissonBracket_polyBiderivation_iff π).mp hB).2.2 0 1 2
  have hval : polyBiderivation π (X 0) (π 1 2) + polyBiderivation π (X 1) (π 2 0) +
      polyBiderivation π (X 2) (π 0 1) = 1 := by
    change polyBiderivation π (X 0) (X 1) + polyBiderivation π (X 1) 0 +
      polyBiderivation π (X 2) 1 = 1
    rw [polyBiderivation_X_X, map_zero, polyBiderivation_one_right, add_zero, add_zero]
    rfl
  rw [hval] at hj
  exact one_ne_zero hj

end Jacobian

end MvPolynomial
