module

public import PaperLib.Analysis.DiscreteFractional.FactorialPower

/-!
# Discrete Fractional Sums and Riemann--Liouville / Caputo Differences

This module develops discrete fractional sums and differences on unit-stepped real rays:

1. **Discrete fractional sums and differences**: definitions of the delta and nabla fractional sums
   `DiscreteFractional.deltaFracSum`, `DiscreteFractional.nablaFracSum`, the Riemann--Liouville
   fractional differences `DiscreteFractional.deltaRLDiff`, `DiscreteFractional.nablaRLDiff`, and
   the Caputo fractional differences `DiscreteFractional.deltaCaputoDiff`,
   `DiscreteFractional.nablaCaputoDiff`, together with their order-`< 1` specializations, boundary
   vanishing, congruence, linearity, and integer-order evaluation laws.
2. **Fractional power rules**: the nabla and delta fractional sum power rules for normalized rising
   and falling factorial powers
   (`DiscreteFractional.nablaFracSum_risingPow_div_Gamma_of_Gamma_ne_zero`,
   `DiscreteFractional.nablaFracSum_risingPow_div_Gamma`,
   `DiscreteFractional.deltaFracSum_fallingPow_div_Gamma_of_Gamma_ne_zero`,
   `DiscreteFractional.deltaFracSum_fallingPow_div_Gamma`), proved from the Gamma-ratio
   Chu--Vandermonde identities.
3. **Dual identities**: Abdeljawad's shift bridges relating delta fractional sums and
   Riemann--Liouville differences at `x₀ + 1` to nabla fractional sums and differences at `x₀`
   (`DiscreteFractional.deltaFracSum_add_eq_nablaFracSum`,
   `DiscreteFractional.deltaRLDiff_sub_eq_nablaRLDiff`).
4. **Witnesses and sharpness checks**: positive evaluation of the half-order nabla fractional sum
   of the constant function `1`, pole-guard sharpness for the nabla power rule at `μ = -1`, and
   basepoint-matching sharpness for the delta power rule.

## Main declarations

* `DiscreteFractional.deltaFracSum`, `DiscreteFractional.nablaFracSum`,
  `DiscreteFractional.deltaRLDiff`, `DiscreteFractional.nablaRLDiff`,
  `DiscreteFractional.deltaCaputoDiff`, `DiscreteFractional.nablaCaputoDiff`,
  `DiscreteFractional.deltaFracSum_def`, `DiscreteFractional.nablaFracSum_def`,
  `DiscreteFractional.deltaRLDiff_def`, `DiscreteFractional.nablaRLDiff_def`,
  `DiscreteFractional.deltaCaputoDiff_def`, `DiscreteFractional.nablaCaputoDiff_def`:
  discrete delta and nabla fractional sums and Riemann--Liouville / Caputo differences.
* `DiscreteFractional.deltaRLDiff_eq_fwdDiff_deltaFracSum`,
  `DiscreteFractional.nablaRLDiff_eq_backwardDiff_nablaFracSum`,
  `DiscreteFractional.deltaCaputoDiff_eq_deltaFracSum_fwdDiff`,
  `DiscreteFractional.nablaCaputoDiff_eq_nablaFracSum_backwardDiff`:
  order `0 ≤ α < 1` specializations.
* `DiscreteFractional.nablaFracSum_self`, `DiscreteFractional.nablaFracSum_of_le`,
  `DiscreteFractional.deltaFracSum_of_lt`, `DiscreteFractional.nablaFracSum_congr`,
  `DiscreteFractional.deltaFracSum_congr`, `DiscreteFractional.nablaFracSum_zero`,
  `DiscreteFractional.deltaFracSum_zero`, `DiscreteFractional.nablaFracSum_add`,
  `DiscreteFractional.nablaFracSum_sub`, `DiscreteFractional.nablaFracSum_smul`,
  `DiscreteFractional.deltaFracSum_add`, `DiscreteFractional.deltaFracSum_sub`,
  `DiscreteFractional.deltaFracSum_smul`, `DiscreteFractional.nablaRLDiff_add`,
  `DiscreteFractional.nablaRLDiff_smul`, `DiscreteFractional.nablaCaputoDiff_add`,
  `DiscreteFractional.nablaCaputoDiff_smul`, `DiscreteFractional.nablaFracSum_one`,
  `DiscreteFractional.deltaFracSum_one`, `DiscreteFractional.nablaRLDiff_zero`,
  `DiscreteFractional.deltaRLDiff_zero`, `DiscreteFractional.nablaCaputoDiff_zero`,
  `DiscreteFractional.deltaCaputoDiff_zero`:
  boundary, congruence, linearity, and integer-order evaluation laws.
* `DiscreteFractional.nablaFracSum_risingPow_div_Gamma_of_Gamma_ne_zero`,
  `DiscreteFractional.nablaFracSum_risingPow_div_Gamma`,
  `DiscreteFractional.deltaFracSum_fallingPow_div_Gamma_of_Gamma_ne_zero`,
  `DiscreteFractional.deltaFracSum_fallingPow_div_Gamma`:
  fractional sum power rules for rising and falling factorial powers.
* `DiscreteFractional.deltaFracSum_add_eq_nablaFracSum`,
  `DiscreteFractional.deltaRLDiff_sub_eq_nablaRLDiff`:
  delta--nabla dual identities.
* `DiscreteFractional.nablaFracSum_const_one_witness`,
  `DiscreteFractional.not_nablaFracSum_risingPow_power_rule_at_pole`,
  `DiscreteFractional.deltaFracSum_basepoint_mismatch_ne`:
  positive evaluation and sharpness witnesses.
-/

@[expose] public section

namespace DiscreteFractional

section Definitions

/-- Discrete delta Riemann--Liouville fractional sum of order `α` starting at `x₀`. -/
noncomputable def deltaFracSum (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * raySum x₀ (x - α) (fun r ↦ Real.fallingPow (x - (r + 1)) (α - 1) * y r)

/-- Discrete nabla Riemann--Liouville fractional sum of order `α` starting at `x₀`. -/
noncomputable def nablaFracSum (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * raySum (x₀ + 1) x (fun s ↦ Real.risingPow (x - (s - 1)) (α - 1) * y s)

/-- Discrete delta Riemann--Liouville fractional difference of order `α` starting at `x₀`. -/
noncomputable def deltaRLDiff (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  let n := Nat.floor α + 1
  (fwdDiff (1 : ℝ))^[n] (deltaFracSum x₀ ((n : ℝ) - α) y) x

/-- Discrete nabla Riemann--Liouville fractional difference of order `α` starting at `x₀`. -/
noncomputable def nablaRLDiff (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  let n := Nat.floor α + 1
  (backwardDiff (1 : ℝ))^[n] (nablaFracSum x₀ ((n : ℝ) - α) y) x

/-- Discrete delta Caputo fractional difference of order `α` starting at `x₀`. -/
noncomputable def deltaCaputoDiff (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  let n := Nat.floor α + 1
  deltaFracSum x₀ ((n : ℝ) - α) ((fwdDiff (1 : ℝ))^[n] y) x

/-- Discrete nabla Caputo fractional difference of order `α` starting at `x₀`. -/
noncomputable def nablaCaputoDiff (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  let n := Nat.floor α + 1
  nablaFracSum x₀ ((n : ℝ) - α) ((backwardDiff (1 : ℝ))^[n] y) x

/-- Unfolding identity for `DiscreteFractional.deltaFracSum`. -/
theorem deltaFracSum_def (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deltaFracSum x₀ α y x =
      (Real.Gamma α)⁻¹ *
        raySum x₀ (x - α) (fun r ↦ Real.fallingPow (x - (r + 1)) (α - 1) * y r) :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaFracSum`. -/
theorem nablaFracSum_def (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaFracSum x₀ α y x =
      (Real.Gamma α)⁻¹ *
        raySum (x₀ + 1) x (fun s ↦ Real.risingPow (x - (s - 1)) (α - 1) * y s) :=
  rfl

/-- Unfolding identity for `DiscreteFractional.deltaRLDiff`. -/
theorem deltaRLDiff_def (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deltaRLDiff x₀ α y x =
      let n := Nat.floor α + 1
      (fwdDiff (1 : ℝ))^[n] (deltaFracSum x₀ ((n : ℝ) - α) y) x :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaRLDiff`. -/
theorem nablaRLDiff_def (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaRLDiff x₀ α y x =
      let n := Nat.floor α + 1
      (backwardDiff (1 : ℝ))^[n] (nablaFracSum x₀ ((n : ℝ) - α) y) x :=
  rfl

/-- Unfolding identity for `DiscreteFractional.deltaCaputoDiff`. -/
theorem deltaCaputoDiff_def (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deltaCaputoDiff x₀ α y x =
      let n := Nat.floor α + 1
      deltaFracSum x₀ ((n : ℝ) - α) ((fwdDiff (1 : ℝ))^[n] y) x :=
  rfl

/-- Unfolding identity for `DiscreteFractional.nablaCaputoDiff`. -/
theorem nablaCaputoDiff_def (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCaputoDiff x₀ α y x =
      let n := Nat.floor α + 1
      nablaFracSum x₀ ((n : ℝ) - α) ((backwardDiff (1 : ℝ))^[n] y) x :=
  rfl

end Definitions

section LowOrderAndLinearity

/-- For `0 ≤ α < 1`, the delta Riemann--Liouville fractional difference is the first forward
difference of the `(1 - α)`-order delta fractional sum. -/
theorem deltaRLDiff_eq_fwdDiff_deltaFracSum {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (y : ℝ → ℝ) (x : ℝ) :
    deltaRLDiff x₀ α y x = fwdDiff (1 : ℝ) (deltaFracSum x₀ (1 - α) y) x := by
  have hfl : Nat.floor α = 0 :=
    (Nat.floor_eq_iff h0).mpr ⟨by simpa using h0, by simpa using h1⟩
  simp [deltaRLDiff_def, hfl]

/-- For `0 ≤ α < 1`, the nabla Riemann--Liouville fractional difference is the first backward
difference of the `(1 - α)`-order nabla fractional sum. -/
theorem nablaRLDiff_eq_backwardDiff_nablaFracSum {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (y : ℝ → ℝ) (x : ℝ) :
    nablaRLDiff x₀ α y x = backwardDiff (1 : ℝ) (nablaFracSum x₀ (1 - α) y) x := by
  have hfl : Nat.floor α = 0 :=
    (Nat.floor_eq_iff h0).mpr ⟨by simpa using h0, by simpa using h1⟩
  simp [nablaRLDiff_def, hfl]

/-- For `0 ≤ α < 1`, the delta Caputo fractional difference is the `(1 - α)`-order delta
fractional sum of the first forward difference. -/
theorem deltaCaputoDiff_eq_deltaFracSum_fwdDiff {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (y : ℝ → ℝ) (x : ℝ) :
    deltaCaputoDiff x₀ α y x = deltaFracSum x₀ (1 - α) (fwdDiff (1 : ℝ) y) x := by
  have hfl : Nat.floor α = 0 :=
    (Nat.floor_eq_iff h0).mpr ⟨by simpa using h0, by simpa using h1⟩
  simp [deltaCaputoDiff_def, hfl]

/-- For `0 ≤ α < 1`, the nabla Caputo fractional difference is the `(1 - α)`-order nabla
fractional sum of the first backward difference. -/
theorem nablaCaputoDiff_eq_nablaFracSum_backwardDiff {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (y : ℝ → ℝ) (x : ℝ) :
    nablaCaputoDiff x₀ α y x = nablaFracSum x₀ (1 - α) (backwardDiff (1 : ℝ) y) x := by
  have hfl : Nat.floor α = 0 :=
    (Nat.floor_eq_iff h0).mpr ⟨by simpa using h0, by simpa using h1⟩
  simp [nablaCaputoDiff_def, hfl]

/-- The nabla fractional sum starting at `x₀` vanishes at the basepoint `x₀`. -/
@[simp]
theorem nablaFracSum_self (x₀ α : ℝ) (y : ℝ → ℝ) : nablaFracSum x₀ α y x₀ = 0 := by
  rw [nablaFracSum_def, raySum_of_lt (lt_add_one x₀), mul_zero]

/-- The nabla fractional sum starting at `x₀` vanishes for every `x ≤ x₀`. -/
theorem nablaFracSum_of_le (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaFracSum x₀ α y x = 0 := by
  rw [nablaFracSum_def, raySum_of_lt (by linarith), mul_zero]

/-- The delta fractional sum starting at `x₀` vanishes whenever `x - α < x₀`. -/
theorem deltaFracSum_of_lt (x₀ α : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x - α < x₀) :
    deltaFracSum x₀ α y x = 0 := by
  rw [deltaFracSum_def, raySum_of_lt hx, mul_zero]

/-- Congruence for `nablaFracSum`: functions agreeing on `discreteRay (x₀ + 1) ∩ (-∞, x]` have
equal nabla fractional sums at `x`. -/
theorem nablaFracSum_congr {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : ∀ s ∈ discreteRay (x₀ + 1), s ≤ x → y₁ s = y₂ s) :
    nablaFracSum x₀ α y₁ x = nablaFracSum x₀ α y₂ x := by
  rw [nablaFracSum_def, nablaFracSum_def]
  congr 1
  exact raySum_congr fun s hs hle ↦ by rw [h s hs hle]

/-- Congruence for `deltaFracSum`: functions agreeing on `discreteRay x₀ ∩ (-∞, x - α]` have
equal delta fractional sums at `x`. -/
theorem deltaFracSum_congr {x₀ α x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : ∀ r ∈ discreteRay x₀, r ≤ x - α → y₁ r = y₂ r) :
    deltaFracSum x₀ α y₁ x = deltaFracSum x₀ α y₂ x := by
  rw [deltaFracSum_def, deltaFracSum_def]
  congr 1
  exact raySum_congr fun r hr hle ↦ by rw [h r hr hle]

/-- The nabla fractional sum of the zero function vanishes everywhere. -/
@[simp]
theorem nablaFracSum_zero (x₀ α x : ℝ) : nablaFracSum x₀ α (fun _ ↦ 0) x = 0 := by
  rw [nablaFracSum_def]
  simp

/-- The delta fractional sum of the zero function vanishes everywhere. -/
@[simp]
theorem deltaFracSum_zero (x₀ α x : ℝ) : deltaFracSum x₀ α (fun _ ↦ 0) x = 0 := by
  rw [deltaFracSum_def]
  simp

/-- Additivity of `nablaFracSum`. -/
theorem nablaFracSum_add (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaFracSum x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaFracSum x₀ α y₁ x + nablaFracSum x₀ α y₂ x := by
  rw [nablaFracSum_def, nablaFracSum_def, nablaFracSum_def, ← mul_add, ← raySum_add]
  congr 1
  exact raySum_congr fun s _ _ ↦ by ring

/-- Subtractivity of `nablaFracSum`. -/
theorem nablaFracSum_sub (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaFracSum x₀ α (fun s ↦ y₁ s - y₂ s) x =
      nablaFracSum x₀ α y₁ x - nablaFracSum x₀ α y₂ x := by
  rw [nablaFracSum_def, nablaFracSum_def, nablaFracSum_def, ← mul_sub, ← raySum_sub]
  congr 1
  exact raySum_congr fun s _ _ ↦ by ring

/-- Scalar homogeneity of `nablaFracSum`. -/
theorem nablaFracSum_smul (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaFracSum x₀ α (fun s ↦ c * y s) x = c * nablaFracSum x₀ α y x := by
  rw [nablaFracSum_def, nablaFracSum_def]
  have hcongr :
      raySum (x₀ + 1) x (fun s ↦ Real.risingPow (x - (s - 1)) (α - 1) * (c * y s)) =
        raySum (x₀ + 1) x (fun s ↦ c * (Real.risingPow (x - (s - 1)) (α - 1) * y s)) :=
    raySum_congr fun s _ _ ↦ by ring
  rw [hcongr, raySum_const_mul, mul_left_comm]

/-- Additivity of `deltaFracSum`. -/
theorem deltaFracSum_add (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    deltaFracSum x₀ α (fun r ↦ y₁ r + y₂ r) x =
      deltaFracSum x₀ α y₁ x + deltaFracSum x₀ α y₂ x := by
  rw [deltaFracSum_def, deltaFracSum_def, deltaFracSum_def, ← mul_add, ← raySum_add]
  congr 1
  exact raySum_congr fun r _ _ ↦ by ring

/-- Subtractivity of `deltaFracSum`. -/
theorem deltaFracSum_sub (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    deltaFracSum x₀ α (fun r ↦ y₁ r - y₂ r) x =
      deltaFracSum x₀ α y₁ x - deltaFracSum x₀ α y₂ x := by
  rw [deltaFracSum_def, deltaFracSum_def, deltaFracSum_def, ← mul_sub, ← raySum_sub]
  congr 1
  exact raySum_congr fun r _ _ ↦ by ring

/-- Scalar homogeneity of `deltaFracSum`. -/
theorem deltaFracSum_smul (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deltaFracSum x₀ α (fun r ↦ c * y r) x = c * deltaFracSum x₀ α y x := by
  rw [deltaFracSum_def, deltaFracSum_def]
  have hcongr :
      raySum x₀ (x - α) (fun r ↦ Real.fallingPow (x - (r + 1)) (α - 1) * (c * y r)) =
        raySum x₀ (x - α) (fun r ↦ c * (Real.fallingPow (x - (r + 1)) (α - 1) * y r)) :=
    raySum_congr fun r _ _ ↦ by ring
  rw [hcongr, raySum_const_mul, mul_left_comm]

/-- Additivity of `nablaRLDiff`. -/
theorem nablaRLDiff_add (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaRLDiff x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaRLDiff x₀ α y₁ x + nablaRLDiff x₀ α y₂ x := by
  rw [nablaRLDiff_def, nablaRLDiff_def, nablaRLDiff_def]
  dsimp only
  have hfun : nablaFracSum x₀ ((Nat.floor α + 1 : ℕ) - α) (fun s ↦ y₁ s + y₂ s) =
      nablaFracSum x₀ ((Nat.floor α + 1 : ℕ) - α) y₁ +
        nablaFracSum x₀ ((Nat.floor α + 1 : ℕ) - α) y₂ := by
    ext z
    exact nablaFracSum_add x₀ _ y₁ y₂ z
  rw [hfun, backwardDiff_iter_add, Pi.add_apply]

/-- Scalar homogeneity of `nablaRLDiff`. -/
theorem nablaRLDiff_smul (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaRLDiff x₀ α (fun s ↦ c * y s) x = c * nablaRLDiff x₀ α y x := by
  rw [nablaRLDiff_def, nablaRLDiff_def]
  dsimp only
  have hfun : nablaFracSum x₀ ((Nat.floor α + 1 : ℕ) - α) (fun s ↦ c * y s) =
      c • nablaFracSum x₀ ((Nat.floor α + 1 : ℕ) - α) y := by
    ext z
    exact nablaFracSum_smul x₀ _ c y z
  rw [hfun, backwardDiff_iter_smul, Pi.smul_apply, smul_eq_mul]

/-- Additivity of `nablaCaputoDiff`. -/
theorem nablaCaputoDiff_add (x₀ α : ℝ) (y₁ y₂ : ℝ → ℝ) (x : ℝ) :
    nablaCaputoDiff x₀ α (fun s ↦ y₁ s + y₂ s) x =
      nablaCaputoDiff x₀ α y₁ x + nablaCaputoDiff x₀ α y₂ x := by
  rw [nablaCaputoDiff_def, nablaCaputoDiff_def, nablaCaputoDiff_def]
  dsimp only
  have hdiff : (backwardDiff (1 : ℝ))^[Nat.floor α + 1] (fun s ↦ y₁ s + y₂ s) =
      fun s ↦ (backwardDiff (1 : ℝ))^[Nat.floor α + 1] y₁ s +
        (backwardDiff (1 : ℝ))^[Nat.floor α + 1] y₂ s := by
    change (backwardDiff (1 : ℝ))^[Nat.floor α + 1] (y₁ + y₂) = _
    rw [backwardDiff_iter_add]
    rfl
  rw [hdiff, nablaFracSum_add]

/-- Scalar homogeneity of `nablaCaputoDiff`. -/
theorem nablaCaputoDiff_smul (x₀ α c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaCaputoDiff x₀ α (fun s ↦ c * y s) x = c * nablaCaputoDiff x₀ α y x := by
  rw [nablaCaputoDiff_def, nablaCaputoDiff_def]
  dsimp only
  have hdiff : (backwardDiff (1 : ℝ))^[Nat.floor α + 1] (fun s ↦ c * y s) =
      fun s ↦ c * (backwardDiff (1 : ℝ))^[Nat.floor α + 1] y s := by
    change (backwardDiff (1 : ℝ))^[Nat.floor α + 1] (c • y) = _
    rw [backwardDiff_iter_smul]
    rfl
  rw [hdiff, nablaFracSum_smul]

/-- Order-`1` nabla fractional sum reduces to the finite ray sum `raySum (x₀ + 1) x y`. -/
theorem nablaFracSum_one (x₀ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    nablaFracSum x₀ 1 y x = raySum (x₀ + 1) x y := by
  rw [nablaFracSum_def, Real.Gamma_one, inv_one, one_mul, sub_self]
  refine raySum_congr fun s _ hle ↦ ?_
  have hpos : 0 < x - (s - 1) := by linarith
  rw [Real.risingPow_zero _ (Real.Gamma_pos_of_pos hpos).ne', one_mul]

/-- Order-`1` delta fractional sum reduces to the finite ray sum `raySum x₀ (x - 1) y`. -/
theorem deltaFracSum_one (x₀ : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deltaFracSum x₀ 1 y x = raySum x₀ (x - 1) y := by
  rw [deltaFracSum_def, Real.Gamma_one, inv_one, one_mul, sub_self]
  refine raySum_congr fun r _ hle ↦ ?_
  have hpos : 0 < x - (r + 1) + 1 := by linarith
  rw [Real.fallingPow_zero _ (Real.Gamma_pos_of_pos hpos).ne', one_mul]

/-- Order-`0` nabla Riemann--Liouville fractional difference acts as the identity on
`discreteRay (x₀ + 1)`. -/
theorem nablaRLDiff_zero (x₀ : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaRLDiff x₀ 0 y x = y x := by
  rw [nablaRLDiff_eq_backwardDiff_nablaFracSum le_rfl zero_lt_one, sub_zero]
  have hfun : nablaFracSum x₀ 1 y = fun z ↦ raySum (x₀ + 1) z y := by
    ext z
    exact nablaFracSum_one x₀ y z
  rw [hfun]
  exact backwardDiff_raySum_eq_self hx y

/-- Order-`0` delta Riemann--Liouville fractional difference acts as the identity on
`discreteRay x₀`. -/
theorem deltaRLDiff_zero (x₀ : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ∈ discreteRay x₀) :
    deltaRLDiff x₀ 0 y x = y x := by
  rw [deltaRLDiff_eq_fwdDiff_deltaFracSum le_rfl zero_lt_one, sub_zero]
  have hfun : deltaFracSum x₀ 1 y = fun z ↦ raySum x₀ (z - 1) y := by
    ext z
    exact deltaFracSum_one x₀ y z
  rw [hfun]
  exact fwdDiff_raySum_eq_self hx y

/-- Order-`0` nabla Caputo fractional difference evaluates to `y x - y x₀` on `discreteRay x₀`. -/
theorem nablaCaputoDiff_zero (x₀ : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ∈ discreteRay x₀) :
    nablaCaputoDiff x₀ 0 y x = y x - y x₀ := by
  rw [nablaCaputoDiff_eq_nablaFracSum_backwardDiff le_rfl zero_lt_one, sub_zero, nablaFracSum_one]
  exact raySum_backwardDiff_eq_sub hx y

/-- Order-`0` delta Caputo fractional difference evaluates to `y x - y x₀` on `discreteRay x₀`. -/
theorem deltaCaputoDiff_zero (x₀ : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ∈ discreteRay x₀) :
    deltaCaputoDiff x₀ 0 y x = y x - y x₀ := by
  rw [deltaCaputoDiff_eq_deltaFracSum_fwdDiff le_rfl zero_lt_one, sub_zero, deltaFracSum_one]
  exact raySum_fwdDiff_eq_sub hx y

end LowOrderAndLinearity

section PowerRulesAndDuality

/-- **Nabla fractional sum power rule** in Gamma-nonvanishing generality: for any `α, μ : ℝ` with
`Γ(α) ≠ 0`, `Γ(μ + 1) ≠ 0`, `Γ(μ + 1 + α) ≠ 0`, and any `x ∈ discreteRay (x₀ + 1)`, applying
`nablaFracSum x₀ α` to `s ↦ (s - x₀)^{\overline{μ}} / Γ(μ + 1)` yields
`(x - x₀)^{\overline{α + μ}} / Γ(μ + 1 + α)`. -/
theorem nablaFracSum_risingPow_div_Gamma_of_Gamma_ne_zero {x₀ α μ x : ℝ}
    (hα : Real.Gamma α ≠ 0) (hμ : Real.Gamma (μ + 1) ≠ 0)
    (hαμ : Real.Gamma (μ + 1 + α) ≠ 0) (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaFracSum x₀ α (fun s ↦ Real.risingPow (s - x₀) μ / Real.Gamma (μ + 1)) x =
      Real.risingPow (x - x₀) (α + μ) / Real.Gamma (μ + 1 + α) := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [nablaFracSum_def, hn, raySum_add_natCast, Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.range (n + 1), (Real.Gamma α)⁻¹ *
          (Real.risingPow ((x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1)) (α - 1) *
            (Real.risingPow ((x₀ + 1) + (j : ℝ) - x₀) μ / Real.Gamma (μ + 1))) =
        ∑ j ∈ Finset.range (n + 1),
          (Real.risingPow ((n - j : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) *
            (Real.risingPow ((j : ℝ) + 1) ((μ + 1) - 1) / Real.Gamma (μ + 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1) =
        ((n - j : ℕ) + 1 : ℝ) := by
      rw [Nat.cast_sub hjle]
      ring
    have h2 : (x₀ + 1) + (j : ℝ) - x₀ = (j : ℝ) + 1 := by ring
    have h3 : μ = (μ + 1) - 1 := by ring
    rw [h1, h2]
    nth_rw 1 [h3]
    ring
  have hαμ' : Real.Gamma (α + (μ + 1)) ≠ 0 := by
    simpa [add_comm, add_left_comm, add_assoc] using hαμ
  rw [hsum, Real.sum_risingPow_div_Gamma_mul hα hμ hαμ' n,
    show (x₀ + 1) + (n : ℝ) - x₀ = (n : ℝ) + 1 by ring,
    show α + (μ + 1) - 1 = α + μ by ring,
    show α + (μ + 1) = μ + 1 + α by ring]

/-- **Nabla fractional sum power rule** for `0 < α` and `-1 < μ` on `discreteRay (x₀ + 1)`. -/
theorem nablaFracSum_risingPow_div_Gamma {x₀ α μ x : ℝ}
    (hα : 0 < α) (hμ : -1 < μ) (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaFracSum x₀ α (fun s ↦ Real.risingPow (s - x₀) μ / Real.Gamma (μ + 1)) x =
      Real.risingPow (x - x₀) (α + μ) / Real.Gamma (μ + 1 + α) :=
  nablaFracSum_risingPow_div_Gamma_of_Gamma_ne_zero
    (Real.Gamma_pos_of_pos hα).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne' hx

/-- **Delta fractional sum power rule** in Gamma-nonvanishing generality: for any `α, μ : ℝ` with
`Γ(α) ≠ 0`, `Γ(μ + 1) ≠ 0`, `Γ(μ + 1 + α) ≠ 0`, and any `x ∈ discreteRay (x₀ + μ + α)`, applying
`deltaFracSum (x₀ + μ) α` to `r ↦ (r - x₀)^{(μ)} / Γ(μ + 1)` yields
`(x - x₀)^{(α + μ)} / Γ(μ + 1 + α)`. -/
theorem deltaFracSum_fallingPow_div_Gamma_of_Gamma_ne_zero {x₀ α μ x : ℝ}
    (hα : Real.Gamma α ≠ 0) (hμ : Real.Gamma (μ + 1) ≠ 0)
    (hαμ : Real.Gamma (μ + 1 + α) ≠ 0) (hx : x ∈ discreteRay (x₀ + μ + α)) :
    deltaFracSum (x₀ + μ) α
        (fun r ↦ Real.fallingPow (r - x₀) μ / Real.Gamma (μ + 1)) x =
      Real.fallingPow (x - x₀) (α + μ) / Real.Gamma (μ + 1 + α) := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [deltaFracSum_def, hn, show x₀ + μ + α + (n : ℝ) - α = (x₀ + μ) + (n : ℝ) by ring,
    raySum_add_natCast, Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.range (n + 1), (Real.Gamma α)⁻¹ *
          (Real.fallingPow (x₀ + μ + α + (n : ℝ) - (x₀ + μ + (j : ℝ) + 1)) (α - 1) *
            (Real.fallingPow (x₀ + μ + (j : ℝ) - x₀) μ / Real.Gamma (μ + 1))) =
        ∑ j ∈ Finset.range (n + 1),
          (Real.fallingPow ((n - j : ℕ) + α - 1) (α - 1) / Real.Gamma α) *
            (Real.fallingPow (μ + (j : ℝ)) μ / Real.Gamma (μ + 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : x₀ + μ + α + (n : ℝ) - (x₀ + μ + (j : ℝ) + 1) =
        ((n - j : ℕ) : ℝ) + α - 1 := by
      rw [Nat.cast_sub hjle]
      ring
    have h2 : x₀ + μ + (j : ℝ) - x₀ = μ + (j : ℝ) := by ring
    rw [h1, h2]
    ring
  rw [hsum, Real.sum_fallingPow_div_Gamma_mul hα hμ hαμ n,
    show x₀ + μ + α + (n : ℝ) - x₀ = μ + α + (n : ℝ) by ring]

/-- **Delta fractional sum power rule** for `0 < α` and `-1 < μ` on
`discreteRay (x₀ + μ + α)`. -/
theorem deltaFracSum_fallingPow_div_Gamma {x₀ α μ x : ℝ}
    (hα : 0 < α) (hμ : -1 < μ) (hx : x ∈ discreteRay (x₀ + μ + α)) :
    deltaFracSum (x₀ + μ) α
        (fun r ↦ Real.fallingPow (r - x₀) μ / Real.Gamma (μ + 1)) x =
      Real.fallingPow (x - x₀) (α + μ) / Real.Gamma (μ + 1 + α) :=
  deltaFracSum_fallingPow_div_Gamma_of_Gamma_ne_zero
    (Real.Gamma_pos_of_pos hα).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne' hx

/-- **Fractional sum dual identity**: for every `x₀, α, x : ℝ` and `y : ℝ → ℝ`, the delta
fractional sum of order `α` starting at `x₀ + 1` evaluated at `x + α` equals the nabla fractional
sum starting at `x₀` evaluated at `x`. -/
theorem deltaFracSum_add_eq_nablaFracSum (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deltaFracSum (x₀ + 1) α y (x + α) = nablaFracSum x₀ α y x := by
  rw [deltaFracSum_def, nablaFracSum_def, add_sub_cancel_right]
  congr 1
  refine raySum_congr fun r _ _ ↦ ?_
  rw [Real.fallingPow_eq_risingPow,
    show (x + α) - (r + 1) - (α - 1) + 1 = x - (r - 1) by ring]

/-- **Riemann--Liouville fractional difference dual identity**: for every `x₀, α, x : ℝ` and
`y : ℝ → ℝ`, the delta Riemann--Liouville fractional difference of order `α` starting at `x₀ + 1`
evaluated at `x - α` equals the nabla Riemann--Liouville fractional difference starting at `x₀`
evaluated at `x`. -/
theorem deltaRLDiff_sub_eq_nablaRLDiff (x₀ α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    deltaRLDiff (x₀ + 1) α y (x - α) = nablaRLDiff x₀ α y x := by
  rw [deltaRLDiff_def, nablaRLDiff_def]
  dsimp only
  rw [fwdDiff_iter_eq_backwardDiff_iter_add]
  have hfun : (fun z ↦ deltaFracSum (x₀ + 1) ((Nat.floor α + 1 : ℕ) - α) y
      (z + ((Nat.floor α + 1 : ℕ) - α))) =
      nablaFracSum x₀ ((Nat.floor α + 1 : ℕ) - α) y := by
    ext z
    exact deltaFracSum_add_eq_nablaFracSum x₀ ((Nat.floor α + 1 : ℕ) - α) y z
  rw [hfun]

end PowerRulesAndDuality

section Witnesses

/-- Positive evaluation witness for `nablaFracSum`: at order `1 / 2` starting at `0`, the nabla
fractional sum of the constant function `1` evaluates to `1` at `x = 1` and `3 / 2` at `x = 2`. -/
theorem nablaFracSum_const_one_witness :
    nablaFracSum 0 (1 / 2) (fun _ ↦ 1) 1 = 1 ∧
      nablaFracSum 0 (1 / 2) (fun _ ↦ 1) 2 = 3 / 2 := by
  have h12 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h1 : nablaFracSum 0 (1 / 2) (fun _ ↦ 1) 1 = 1 := by
    rw [nablaFracSum_def, zero_add, raySum_self, mul_one,
      show (1 : ℝ) - (1 - 1) = 1 by norm_num, Real.risingPow_def, Real.Gamma_one, div_one,
      show (1 : ℝ) + (1 / 2 - 1) = 1 / 2 by norm_num, inv_mul_cancel₀ h12]
  have h2 : nablaFracSum 0 (1 / 2) (fun _ ↦ 1) 2 = 3 / 2 := by
    have hcongr : nablaFracSum 0 (1 / 2) (fun _ ↦ (1 : ℝ)) 2 =
        nablaFracSum 0 (1 / 2) (fun s ↦ Real.risingPow (s - 0) 0 / Real.Gamma (0 + 1)) 2 := by
      refine nablaFracSum_congr fun s hs _ ↦ ?_
      have hs0 : 0 < s - 0 := by
        have hle := le_of_mem_discreteRay hs
        linarith
      rw [Real.risingPow_zero _ (Real.Gamma_pos_of_pos hs0).ne', zero_add, Real.Gamma_one, div_one]
    have hmem : (2 : ℝ) ∈ discreteRay (0 + 1 : ℝ) := ⟨1, by norm_num⟩
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
    rw [hcongr, nablaFracSum_risingPow_div_Gamma (by norm_num) (by norm_num) hmem,
      sub_zero, add_zero, Real.risingPow_def,
      show (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0), hG2, div_one,
      show (0 : ℝ) + 1 + 1 / 2 = 3 / 2 by norm_num, mul_div_cancel_right₀ _ h32]
  exact ⟨h1, h2⟩

/-- Pole-guard sharpness witness for `nablaFracSum_risingPow_div_Gamma_of_Gamma_ne_zero`: at
`α = 1`, `μ = -1`, `x₀ = 0`, `x = 1`, `Γ(α) ≠ 0`, `Γ(μ + 1 + α) ≠ 0`, and `1 ∈ discreteRay 1`,
yet `Γ(μ + 1) = Γ(0) = 0`, causing the power rule to fail (`0 ≠ 1`). -/
theorem not_nablaFracSum_risingPow_power_rule_at_pole :
    Real.Gamma (1 : ℝ) ≠ 0 ∧ Real.Gamma ((-1 : ℝ) + 1 + 1) ≠ 0 ∧
      (1 : ℝ) ∈ discreteRay (0 + 1 : ℝ) ∧ Real.Gamma ((-1 : ℝ) + 1) = 0 ∧
      nablaFracSum 0 1 (fun s ↦ Real.risingPow (s - 0) (-1) / Real.Gamma ((-1 : ℝ) + 1)) 1 ≠
        Real.risingPow (1 - 0) (1 + (-1 : ℝ)) / Real.Gamma ((-1 : ℝ) + 1 + 1) := by
  refine ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩, by simp, ?_⟩
  rw [show (-1 : ℝ) + 1 = 0 by norm_num, Real.Gamma_zero]
  simp only [div_zero, nablaFracSum_zero]
  rw [sub_zero, add_neg_cancel, zero_add, Real.risingPow_zero _ (by simp), Real.Gamma_one, div_one]
  norm_num

/-- Basepoint-matching sharpness witness for `deltaFracSum_fallingPow_div_Gamma`: shifting the
lower sum basepoint from `x₀ + μ = 0` to `1` breaks the delta fractional sum power rule
(`1 ≠ 2` at `α = 1`, `μ = 0`, `x = 2`). -/
theorem deltaFracSum_basepoint_mismatch_ne :
    deltaFracSum 1 1 (fun r ↦ Real.fallingPow (r - 0) 0 / Real.Gamma (0 + 1)) 2 ≠
      Real.fallingPow (2 - 0) (1 + 0) / Real.Gamma (0 + 1 + 1) := by
  have h2 : Real.Gamma (1 + 1 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
  rw [deltaFracSum_one, show (2 : ℝ) - 1 = 1 by norm_num, raySum_self, sub_zero, zero_add,
    Real.Gamma_one, div_one, add_zero, Real.fallingPow_zero _ h2,
    Real.fallingPow_one _ ((Real.Gamma_pos_of_pos (by norm_num)).ne'),
    show (1 : ℝ) + 1 = 2 by norm_num, hG2]
  norm_num

end Witnesses

end DiscreteFractional
