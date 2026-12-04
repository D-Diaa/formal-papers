module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quadratic Identities, Young's Inequality, and Perturbed Contraction Recurrences

This module develops real inner-product trinomial norm-square expansions, weighted square
completion, symmetric and weighted Young inequalities, and perturbed discrete contraction
recurrences for split operator and fixed-point energy analyses.

## Main declarations

- `InnerProductSpace.norm_add_three_sq`, `InnerProductSpace.norm_smul_add_smul_add_sq`:
  trinomial and scalar-weighted trinomial norm-square expansions in a real inner product space.
- `InnerProductSpace.weighted_norm_sq_add_inner_eq`,
  `InnerProductSpace.seven_halves_norm_sq_add_half_norm_sq_add_inner`: general weighted square
  completion `α * ‖a‖ ^ 2 + β * ‖b‖ ^ 2 + 2 * β * ⟪a, b⟫_ℝ = (α - β) * ‖a‖ ^ 2 + β * ‖a + b‖ ^ 2`
  and its `(7 / 2, 1 / 2)` specialization.
- `InnerProductSpace.inner_le_half_norm_sq_add`,
  `InnerProductSpace.neg_inner_le_half_norm_sq_add`,
  `InnerProductSpace.neg_mul_inner_le_half_norm_sq_add`,
  `InnerProductSpace.abs_inner_le_weighted_norm_sq`,
  `InnerProductSpace.neg_inner_le_weighted_norm_sq`: symmetric, nonnegatively scaled, and
  `ε`-weighted Peter–Paul / Young inequalities for real inner products.
- `InnerProductSpace.le_mul_add_of_perturbed_contraction`,
  `InnerProductSpace.add_le_mul_of_perturbed_contraction_nonpos`,
  `InnerProductSpace.le_mul_of_perturbed_contraction_nonpos`,
  `InnerProductSpace.le_pow_mul_of_perturbed_contraction_nonpos`,
  `InnerProductSpace.tendsto_zero_of_perturbed_contraction_nonpos`,
  `InnerProductSpace.le_geometric_add_of_perturbed_contraction`,
  `InnerProductSpace.le_pow_mul_add_div_of_perturbed_contraction`: single-step, homogeneous
  geometric, asymptotic convergence, inhomogeneous geometric-sum, and uniform envelope bounds for
  perturbed contraction recurrences `e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k`.
- `InnerProductSpace.perturbed_contraction_sharpness`,
  `InnerProductSpace.abs_inner_eq_weighted_norm_sq_witness`: exact affine attainment of the
  perturbed contraction bound and nonzero equality attainment in weighted Young's inequality on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Real Inner-Product Trinomial Expansions, Square Completion, and Young's Inequality -/

section QuadraticAndYoung

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trinomial squared-norm expansion in a real inner product space:
`‖a + b + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪b, c⟫_ℝ + 2 * ⟪a, c⟫_ℝ`. -/
theorem norm_add_three_sq (a b c : E) :
    ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪b, c⟫_ℝ + 2 * ⟪a, c⟫_ℝ := by
  rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]
  ring

/-- Scalar-weighted trinomial squared-norm expansion in a real inner product space for scalars
`c₁, c₂ : ℝ` and vectors `p, b, φ : E`. -/
theorem norm_smul_add_smul_add_sq (c₁ c₂ : ℝ) (p b φ : E) :
    ‖c₁ • p + c₂ • b + φ‖ ^ 2 =
      c₁ ^ 2 * ‖p‖ ^ 2 + c₂ ^ 2 * ‖b‖ ^ 2 + ‖φ‖ ^ 2 +
        2 * c₁ * c₂ * ⟪p, b⟫_ℝ + 2 * c₂ * ⟪b, φ⟫_ℝ + 2 * c₁ * ⟪p, φ⟫_ℝ := by
  rw [norm_add_three_sq]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- General weighted square-completion identity in a real inner product space:
`α * ‖a‖ ^ 2 + β * ‖b‖ ^ 2 + 2 * β * ⟪a, b⟫_ℝ = (α - β) * ‖a‖ ^ 2 + β * ‖a + b‖ ^ 2`. -/
theorem weighted_norm_sq_add_inner_eq (α β : ℝ) (a b : E) :
    α * ‖a‖ ^ 2 + β * ‖b‖ ^ 2 + 2 * β * ⟪a, b⟫_ℝ =
      (α - β) * ‖a‖ ^ 2 + β * ‖a + b‖ ^ 2 := by
  rw [norm_add_sq_real a b]
  ring

/-- Weighted square-completion specialization at weights `7 / 2` and `1 / 2`:
`(7 / 2) * ‖a‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2 + ⟪a, b⟫_ℝ = (1 / 2) * (6 * ‖a‖ ^ 2 + ‖a + b‖ ^ 2)`. -/
theorem seven_halves_norm_sq_add_half_norm_sq_add_inner (a b : E) :
    (7 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 + ⟪a, b⟫_ℝ =
      (1 / 2 : ℝ) * (6 * ‖a‖ ^ 2 + ‖a + b‖ ^ 2) := by
  have h := weighted_norm_sq_add_inner_eq (7 / 2) (1 / 2) a b
  linarith

/-- Symmetric Young inequality for a real inner product:
`⟪u, v⟫_ℝ ≤ (1 / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2`. -/
theorem inner_le_half_norm_sq_add (u v : E) :
    ⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg ‖u - v‖
  rw [norm_sub_sq_real] at hsq
  linarith

/-- Symmetric Young inequality for a negated real inner product:
`-⟪u, v⟫_ℝ ≤ (1 / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2`. -/
theorem neg_inner_le_half_norm_sq_add (u v : E) :
    -⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  simpa only [inner_neg_left, norm_neg] using inner_le_half_norm_sq_add (-u) v

/-- Nonnegatively scaled Young inequality for a negated real inner product: for `0 ≤ c`,
`-c * ⟪u, v⟫_ℝ ≤ c * ((1 / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2)`. -/
theorem neg_mul_inner_le_half_norm_sq_add {c : ℝ} (hc : 0 ≤ c) (u v : E) :
    -c * ⟪u, v⟫_ℝ ≤ c * ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (neg_inner_le_half_norm_sq_add u v) hc
  linarith

/-- Weighted Young (Peter–Paul) inequality for the absolute value of a real inner product:
for every `ε > 0`, `|⟪u, v⟫_ℝ| ≤ (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2`. -/
theorem abs_inner_le_weighted_norm_sq {ε : ℝ} (hε : 0 < ε) (u v : E) :
    |⟪u, v⟫_ℝ| ≤ (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2 := by
  have hsub : 0 ≤ ‖ε • u - v‖ ^ 2 := sq_nonneg ‖ε • u - v‖
  have hadd : 0 ≤ ‖ε • u + v‖ ^ 2 := sq_nonneg ‖ε • u + v‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow,
    real_inner_smul_left] at hsub
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow,
    real_inner_smul_left] at hadd
  have hpos : 0 < 2 * ε := by positivity
  rw [abs_le]
  constructor
  · rw [neg_le_iff_add_nonneg]
    have hdiv : 0 ≤ (ε ^ 2 * ‖u‖ ^ 2 + 2 * (ε * ⟪u, v⟫_ℝ) + ‖v‖ ^ 2) / (2 * ε) :=
      div_nonneg hadd hpos.le
    have heq :
        (ε ^ 2 * ‖u‖ ^ 2 + 2 * (ε * ⟪u, v⟫_ℝ) + ‖v‖ ^ 2) / (2 * ε) =
          ⟪u, v⟫_ℝ + ((ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2) := by
      field_simp [hε.ne']
      ring
    linarith
  · have hdiv : 0 ≤ (ε ^ 2 * ‖u‖ ^ 2 - 2 * (ε * ⟪u, v⟫_ℝ) + ‖v‖ ^ 2) / (2 * ε) :=
      div_nonneg hsub hpos.le
    have heq :
        (ε ^ 2 * ‖u‖ ^ 2 - 2 * (ε * ⟪u, v⟫_ℝ) + ‖v‖ ^ 2) / (2 * ε) =
          (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ := by
      field_simp [hε.ne']
      ring
    linarith

/-- Weighted Young (Peter–Paul) inequality for a negated real inner product:
for every `ε > 0`, `-⟪u, v⟫_ℝ ≤ (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2`. -/
theorem neg_inner_le_weighted_norm_sq {ε : ℝ} (hε : 0 < ε) (u v : E) :
    -⟪u, v⟫_ℝ ≤ (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2 :=
  (neg_le_abs ⟪u, v⟫_ℝ).trans (abs_inner_le_weighted_norm_sq hε u v)

end QuadraticAndYoung

/-! ### Perturbed Contraction Recurrences and Geometric Convergence -/

section PerturbedContraction

/-- Single-step inhomogeneous bound from a perturbed contraction inequality: if
`e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k` with nonnegative dissipation `0 ≤ P (k + 1)` and
residual bound `R (k + 1) ≤ δ`, then `e (k + 1) ≤ γ * e k + δ`. -/
theorem le_mul_add_of_perturbed_contraction {e P R : ℕ → ℝ} {γ δ : ℝ} {k : ℕ}
    (hstep : e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k)
    (hP : 0 ≤ P (k + 1)) (hR : R (k + 1) ≤ δ) :
    e (k + 1) ≤ γ * e k + δ := by
  linarith

/-- Single-step energy-plus-dissipation bound when the perturbation residual is nonpositive:
from `e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k` and `R (k + 1) ≤ 0`, one has
`e (k + 1) + P (k + 1) ≤ γ * e k`. -/
theorem add_le_mul_of_perturbed_contraction_nonpos {e P R : ℕ → ℝ} {γ : ℝ} {k : ℕ}
    (hstep : e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k)
    (hR : R (k + 1) ≤ 0) :
    e (k + 1) + P (k + 1) ≤ γ * e k := by
  linarith

/-- Single-step homogeneous contraction bound when dissipation is nonnegative and the residual is
nonpositive: from `e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k`, `0 ≤ P (k + 1)`, and
`R (k + 1) ≤ 0`, one has `e (k + 1) ≤ γ * e k`. -/
theorem le_mul_of_perturbed_contraction_nonpos {e P R : ℕ → ℝ} {γ : ℝ} {k : ℕ}
    (hstep : e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k)
    (hP : 0 ≤ P (k + 1)) (hR : R (k + 1) ≤ 0) :
    e (k + 1) ≤ γ * e k := by
  have hadd := add_le_mul_of_perturbed_contraction_nonpos hstep hR
  linarith

/-- Multi-step geometric bound for a perturbed contraction recurrence with nonpositive residual:
if `0 ≤ γ` and for every `k`, `0 ≤ P (k + 1)`, `R (k + 1) ≤ 0`, and
`e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k`, then `e k ≤ γ ^ k * e 0` for all `k : ℕ`. -/
theorem le_pow_mul_of_perturbed_contraction_nonpos {e P R : ℕ → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hP : ∀ k, 0 ≤ P (k + 1)) (hR : ∀ k, R (k + 1) ≤ 0)
    (hstep : ∀ k, e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k) :
    ∀ k, e k ≤ γ ^ k * e 0
  | 0 => by simp
  | k + 1 => by
    have hone := le_mul_of_perturbed_contraction_nonpos (hstep k) (hP k) (hR k)
    have hmul := mul_le_mul_of_nonneg_left
      (le_pow_mul_of_perturbed_contraction_nonpos hγ hP hR hstep k) hγ
    calc
      e (k + 1) ≤ γ * e k := hone
      _ ≤ γ * (γ ^ k * e 0) := hmul
      _ = γ ^ (k + 1) * e 0 := by rw [pow_succ', mul_assoc]

/-- Asymptotic convergence `e k → 0` as `k → ∞` for a nonnegative sequence satisfying a perturbed
contraction recurrence with `0 ≤ γ < 1`, nonnegative dissipation, and nonpositive residual. -/
theorem tendsto_zero_of_perturbed_contraction_nonpos {e P R : ℕ → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ_lt : γ < 1) (he : ∀ k, 0 ≤ e k)
    (hP : ∀ k, 0 ≤ P (k + 1)) (hR : ∀ k, R (k + 1) ≤ 0)
    (hstep : ∀ k, e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k) :
    Tendsto e atTop (nhds 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ γ ^ k * e 0) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ_lt).mul_const (e 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow he
    (le_pow_mul_of_perturbed_contraction_nonpos hγ hP hR hstep)

/-- Multi-step inhomogeneous geometric bound for a perturbed contraction recurrence: if `0 ≤ γ`,
`γ ≠ 1`, and for every `k`, `0 ≤ P (k + 1)`, `R (k + 1) ≤ δ`, and
`e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k`, then
`e k ≤ γ ^ k * e 0 + δ * (1 - γ ^ k) / (1 - γ)` for all `k : ℕ`. -/
theorem le_geometric_add_of_perturbed_contraction {e P R : ℕ → ℝ} {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hγ_ne : γ ≠ 1) (hP : ∀ k, 0 ≤ P (k + 1)) (hR : ∀ k, R (k + 1) ≤ δ)
    (hstep : ∀ k, e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k) :
    ∀ k, e k ≤ γ ^ k * e 0 + δ * (1 - γ ^ k) / (1 - γ)
  | 0 => by simp
  | k + 1 => by
    have hone := le_mul_add_of_perturbed_contraction (hstep k) (hP k) (hR k)
    have hmul := mul_le_mul_of_nonneg_left
      (le_geometric_add_of_perturbed_contraction hγ hγ_ne hP hR hstep k) hγ
    have hsub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ_ne.symm
    calc
      e (k + 1) ≤ γ * e k + δ := hone
      _ ≤ γ * (γ ^ k * e 0 + δ * (1 - γ ^ k) / (1 - γ)) + δ := by linarith
      _ = γ ^ (k + 1) * e 0 + δ * (1 - γ ^ (k + 1)) / (1 - γ) := by
        rw [pow_succ']
        field_simp [hsub]
        ring

/-- Uniform geometric-plus-floor bound for a perturbed contraction recurrence when `0 ≤ γ < 1`
and `0 ≤ δ`: `e k ≤ γ ^ k * e 0 + δ / (1 - γ)` for all `k : ℕ`. -/
theorem le_pow_mul_add_div_of_perturbed_contraction {e P R : ℕ → ℝ} {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hγ_lt : γ < 1) (hδ : 0 ≤ δ)
    (hP : ∀ k, 0 ≤ P (k + 1)) (hR : ∀ k, R (k + 1) ≤ δ)
    (hstep : ∀ k, e (k + 1) + P (k + 1) - R (k + 1) ≤ γ * e k) (k : ℕ) :
    e k ≤ γ ^ k * e 0 + δ / (1 - γ) := by
  have hgeom := le_geometric_add_of_perturbed_contraction hγ hγ_lt.ne hP hR hstep k
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hpow_nonneg : 0 ≤ γ ^ k := pow_nonneg hγ k
  have hnum : δ * (1 - γ ^ k) ≤ δ := by nlinarith
  have hdiv : δ * (1 - γ ^ k) / (1 - γ) ≤ δ / (1 - γ) :=
    div_le_div_of_nonneg_right hnum h1mγ.le
  linarith

end PerturbedContraction

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Exact attainment of the inhomogeneous perturbed contraction bound: for any `e₀, γ, δ : ℝ` with
`γ ≠ 1`, the affine recurrence `e 0 = e₀`, `e (k + 1) = γ * e k + δ` satisfies the perturbed
contraction equation with `P = 0` and `R = fun _ ↦ δ`, and attains
`e k = γ ^ k * e 0 + δ * (1 - γ ^ k) / (1 - γ)` for every `k : ℕ`. -/
theorem perturbed_contraction_sharpness (e₀ : ℝ) {γ : ℝ} (hγ_ne : γ ≠ 1) (δ : ℝ) :
    ∃ e : ℕ → ℝ, e 0 = e₀ ∧ (∀ k, e (k + 1) = γ * e k + δ) ∧
      (∀ k, e (k + 1) + (0 : ℝ) - δ ≤ γ * e k) ∧
      (∀ k, e k = γ ^ k * e 0 + δ * (1 - γ ^ k) / (1 - γ)) := by
  let e : ℕ → ℝ := fun k ↦ Nat.rec e₀ (fun _ prev ↦ γ * prev + δ) k
  have he0 : e 0 = e₀ := rfl
  have he_succ : ∀ k, e (k + 1) = γ * e k + δ := fun _ ↦ rfl
  have hsub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ_ne.symm
  refine ⟨e, he0, he_succ, fun k ↦ by linarith [he_succ k], ?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [he_succ k, ih, he0, pow_succ']
    field_simp [hsub]
    ring

/-- Equality attainment in weighted Young's inequality on `EuclideanSpace ℝ (Fin 2)`: for every
`ε > 0`, choosing `u = (1, 0)` and `v = ε • u` gives nonzero vectors with
`|⟪u, v⟫_ℝ| = (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2` and strict positivity. -/
theorem abs_inner_eq_weighted_norm_sq_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ v ≠ 0 ∧ v = ε • u ∧
      |⟪u, v⟫_ℝ| = (ε / 2) * ‖u‖ ^ 2 + (1 / (2 * ε)) * ‖v‖ ^ 2 ∧ 0 < |⟪u, v⟫_ℝ| := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v : EuclideanSpace ℝ (Fin 2) := ε • u
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have : ‖u‖ = 0 := by simp [h0]
    linarith
  have hv_ne : v ≠ 0 := smul_ne_zero hε.ne' hu_ne
  have hinner : ⟪u, v⟫_ℝ = ε := by
    rw [show v = ε • u from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
    ring
  have hv_norm : ‖v‖ ^ 2 = ε ^ 2 := by
    rw [show v = ε • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hε, hu_norm, mul_one]
  refine ⟨u, v, hu_ne, hv_ne, rfl, ?_, ?_⟩
  · rw [hinner, abs_of_pos hε, hu_norm, hv_norm]
    field_simp [hε.ne']
    ring
  · rw [hinner, abs_of_pos hε]
    exact hε

end Witnesses

end InnerProductSpace
