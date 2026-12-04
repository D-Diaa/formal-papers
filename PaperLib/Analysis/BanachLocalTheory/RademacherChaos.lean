module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi

/-!
# Decoupled Multilinear Rademacher Chaos Hypercontractivity and Paley--Zygmund Tail Bounds

This module develops Bonami's `L^4`--`L^2` hypercontractivity and Paley--Zygmund lower tail
bounds for decoupled multilinear Rademacher chaoses of arbitrary degree `k : ℕ`.

Given finite index types `ι : Fin k → Type*` and a real coefficient tensor
`a : ((m : Fin k) → ι m) → ℝ`, the decoupled degree-`k` Rademacher chaos is
`rademacherChaos a ε = ∑ α, a α * ∏ m, (ε m (α m) : ℝ)` evaluated on independent
Rademacher sign vectors `ε : (m : Fin k) → ι m → ℤˣ`.

## Main declarations

- `TauCeti.rademacherChaos`, `TauCeti.rademacherChaos_def`: decoupled degree-`k` Rademacher chaos
  and its algebraic API (`rademacherChaos_zero`, `rademacherChaos_add`, `rademacherChaos_neg`,
  `rademacherChaos_sub`, `rademacherChaos_smul`, `rademacherChaos_zero_deg`,
  `rademacherChaos_succ`).
- `TauCeti.expect_rademacherChaos_sq`: exact `L^2` orthogonality identity
  `𝔼 ε, rademacherChaos a ε ^ 2 = ∑ α, a α ^ 2`.
- `TauCeti.expect_rademacherChaos_pow_four_le`,
  `TauCeti.expect_rademacherChaos_pow_four_le_sq_expect`: Bonami `L^4`--`L^2` hypercontractivity
  `𝔼 ε, rademacherChaos a ε ^ 4 ≤ 3 ^ k * (∑ α, a α ^ 2) ^ 2` and its moment-ratio form.
- `TauCeti.expect_indicator_abs_gt_ge_of_expect_pow_four_le`: general finite-expectation
  Paley--Zygmund lower tail bound under a fourth-moment hypercontractivity hypothesis.
- `TauCeti.expect_indicator_abs_rademacherChaos_gt_ge`,
  `TauCeti.expect_indicator_abs_rademacherChaos_gt_div_sqrt_two_ge`: Paley--Zygmund tail lower
  bounds for decoupled degree-`k` Rademacher chaoses (with threshold `θ * c₀` and `c₀ / √2`).
- `TauCeti.rademacherBilinearChaos`, `TauCeti.rademacherBilinearChaos_def`,
  `TauCeti.expect_rademacherBilinearChaos_sq`, `TauCeti.expect_rademacherBilinearChaos_pow_four_le`,
  `TauCeti.expect_indicator_abs_rademacherBilinearChaos_gt_div_sqrt_two_ge`: bilinear (`k = 2`)
  specialization with hypercontractive constant `9` and tail constant `1 / 36`.
- `TauCeti.rademacherBilinearChaos_fin_two_moments`,
  `TauCeti.rademacherChaos_fin_two_degree_two_witness`: concrete non-vacuity and moment-ratio
  witnesses on `Fin 2`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

/-! ### Section 1: Decoupled multilinear Rademacher chaos -/

section RademacherChaosDef

/-- The decoupled multilinear Rademacher chaos of degree `k` associated with a real tensor
`a : ((m : Fin k) → ι m) → ℝ` and independent sign families
`ε : (m : Fin k) → ι m → ℤˣ`, defined by `∑ α, a α * ∏ m, (ε m (α m) : ℝ)`. -/
def rademacherChaos {k : ℕ} {ι : Fin k → Type*} [∀ m, Fintype (ι m)]
    (a : ((m : Fin k) → ι m) → ℝ) (ε : (m : Fin k) → ι m → ℤˣ) : ℝ :=
  ∑ α, a α * ∏ m, ((ε m (α m) : ℤ) : ℝ)

/-- Defining formula for `rademacherChaos`. -/
theorem rademacherChaos_def {k : ℕ} {ι : Fin k → Type*} [∀ m, Fintype (ι m)]
    (a : ((m : Fin k) → ι m) → ℝ) (ε : (m : Fin k) → ι m → ℤˣ) :
    rademacherChaos a ε = ∑ α, a α * ∏ m, ((ε m (α m) : ℤ) : ℝ) :=
  rfl

/-- The decoupled Rademacher chaos of the zero tensor vanishes identically. -/
@[simp]
theorem rademacherChaos_zero {k : ℕ} {ι : Fin k → Type*} [∀ m, Fintype (ι m)]
    (ε : (m : Fin k) → ι m → ℤˣ) :
    rademacherChaos (ι := ι) (0 : ((m : Fin k) → ι m) → ℝ) ε = 0 := by
  simp [rademacherChaos_def]

/-- The decoupled Rademacher chaos is additive in its coefficient tensor. -/
@[simp]
theorem rademacherChaos_add {k : ℕ} {ι : Fin k → Type*} [∀ m, Fintype (ι m)]
    (a b : ((m : Fin k) → ι m) → ℝ) (ε : (m : Fin k) → ι m → ℤˣ) :
    rademacherChaos (a + b) ε = rademacherChaos a ε + rademacherChaos b ε := by
  simp [rademacherChaos_def, add_mul, sum_add_distrib]

/-- Negating the coefficient tensor negates the decoupled Rademacher chaos. -/
@[simp]
theorem rademacherChaos_neg {k : ℕ} {ι : Fin k → Type*} [∀ m, Fintype (ι m)]
    (a : ((m : Fin k) → ι m) → ℝ) (ε : (m : Fin k) → ι m → ℤˣ) :
    rademacherChaos (-a) ε = -rademacherChaos a ε := by
  simp [rademacherChaos_def, sum_neg_distrib]

/-- The decoupled Rademacher chaos preserves subtraction of coefficient tensors. -/
@[simp]
theorem rademacherChaos_sub {k : ℕ} {ι : Fin k → Type*} [∀ m, Fintype (ι m)]
    (a b : ((m : Fin k) → ι m) → ℝ) (ε : (m : Fin k) → ι m → ℤˣ) :
    rademacherChaos (a - b) ε = rademacherChaos a ε - rademacherChaos b ε := by
  simp [rademacherChaos_def, sub_mul, sum_sub_distrib]

/-- Scalar multiplication on the coefficient tensor scales the decoupled Rademacher chaos. -/
@[simp]
theorem rademacherChaos_smul {k : ℕ} {ι : Fin k → Type*} [∀ m, Fintype (ι m)]
    (c : ℝ) (a : ((m : Fin k) → ι m) → ℝ) (ε : (m : Fin k) → ι m → ℤˣ) :
    rademacherChaos (c • a) ε = c * rademacherChaos a ε := by
  simp [rademacherChaos_def, mul_sum, mul_assoc]

/-- A degree-`0` decoupled Rademacher chaos is constantly equal to its unique entry
`a (fun m ↦ m.elim0)`. -/
@[simp]
theorem rademacherChaos_zero_deg {ι : Fin 0 → Type*} [∀ m, Fintype (ι m)]
    (a : ((m : Fin 0) → ι m) → ℝ) (ε : (m : Fin 0) → ι m → ℤˣ) :
    rademacherChaos a ε = a (fun m ↦ m.elim0) := by
  rw [rademacherChaos_def]
  have huniq : (univ : Finset ((m : Fin 0) → ι m)) = {fun m ↦ m.elim0} := by
    ext α
    simp only [mem_univ, mem_singleton, true_iff]
    funext m
    exact m.elim0
  rw [huniq, sum_singleton]
  simp

/-- Splitting off the `0`-th coordinate of a degree-`k + 1` decoupled Rademacher chaos yields a
linear Rademacher combination of degree-`k` slice chaoses. -/
theorem rademacherChaos_succ {k : ℕ} {ι : Fin (k + 1) → Type*} [∀ m, Fintype (ι m)]
    (a : ((m : Fin (k + 1)) → ι m) → ℝ) (ε₀ : ι 0 → ℤˣ)
    (ε' : (m : Fin k) → ι m.succ → ℤˣ) :
    rademacherChaos a (Fin.cons ε₀ ε') =
      ∑ i : ι 0, ((ε₀ i : ℤ) : ℝ) *
        rademacherChaos (fun β : (m : Fin k) → ι m.succ ↦ a (Fin.cons i β)) ε' := by
  rw [rademacherChaos_def]
  let e : ι 0 × ((m : Fin k) → ι m.succ) ≃ ((m : Fin (k + 1)) → ι m) := Fin.consEquiv ι
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [rademacherChaos_def, mul_sum]
  refine sum_congr rfl fun β _ ↦ ?_
  have hprod :
      (∏ m : Fin (k + 1),
          ((Fin.cons (α := fun m ↦ ι m → ℤˣ) ε₀ ε' m (Fin.cons i β m) : ℤ) : ℝ)) =
        ((ε₀ i : ℤ) : ℝ) * ∏ m : Fin k, ((ε' m (β m) : ℤ) : ℝ) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  change a (Fin.cons i β) *
      (∏ m : Fin (k + 1),
        ((Fin.cons (α := fun m ↦ ι m → ℤˣ) ε₀ ε' m (Fin.cons i β m) : ℤ) : ℝ)) =
    ((ε₀ i : ℤ) : ℝ) * (a (Fin.cons i β) * ∏ m : Fin k, ((ε' m (β m) : ℤ) : ℝ))
  rw [hprod]
  ring

end RademacherChaosDef

/-! ### Section 2: `L^2` orthogonality and Bonami `L^4`--`L^2` hypercontractivity -/

section Hypercontractivity

private lemma expect_pi_succ {k : ℕ} {ι : Fin (k + 1) → Type*}
    [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)]
    (f : ((m : Fin (k + 1)) → ι m → ℤˣ) → ℝ) :
    (𝔼 ε : (m : Fin (k + 1)) → ι m → ℤˣ, f ε) =
      𝔼 ε' : (m : Fin k) → ι m.succ → ℤˣ,
        𝔼 ε₀ : ι 0 → ℤˣ, f (Fin.cons ε₀ ε') := by
  let e : (ι 0 → ℤˣ) × ((m : Fin k) → ι m.succ → ℤˣ) ≃
      ((m : Fin (k + 1)) → ι m → ℤˣ) := Fin.consEquiv (fun m ↦ ι m → ℤˣ)
  rw [← Fintype.expect_equiv e (fun p ↦ f (e p)) f fun _ ↦ rfl, ← univ_product_univ,
    expect_product, expect_comm]
  rfl

private lemma expect_sq_rademacher_linear {α : Type*} [DecidableEq α] [Fintype α]
    (b : α → ℝ) :
    (𝔼 ε : α → ℤˣ, (∑ i, ((ε i : ℤ) : ℝ) * b i) ^ 2) = ∑ i, b i ^ 2 := by
  have h := expect_norm_sum_units_smul_sq ℝ b
  simpa [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] using h

private lemma expect_pow_four_rademacher_linear_le {α : Type*} [DecidableEq α] [Fintype α]
    (b : α → ℝ) :
    (𝔼 ε : α → ℤˣ, (∑ i, ((ε i : ℤ) : ℝ) * b i) ^ 4) ≤
      3 * (∑ i, b i ^ 2) ^ 2 := by
  rw [expect_sum_units_smul_pow_four]
  have hnonneg : 0 ≤ ∑ i : α, b i ^ 4 := sum_nonneg fun _ _ ↦ by positivity
  linarith

private lemma expect_mul_le_sqrt_mul_sqrt {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℝ) :
    (𝔼 ω, f ω * g ω) ≤ Real.sqrt (𝔼 ω, f ω ^ 2) * Real.sqrt (𝔼 ω, g ω ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω) f g
  have hsq : (𝔼 ω, f ω * g ω) ^ 2 ≤ (𝔼 ω, f ω ^ 2) * (𝔼 ω, g ω ^ 2) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  have h1 : 0 ≤ 𝔼 ω, f ω ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  calc (𝔼 ω, f ω * g ω)
      ≤ |𝔼 ω, f ω * g ω| := le_abs_self _
    _ = Real.sqrt ((𝔼 ω, f ω * g ω) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((𝔼 ω, f ω ^ 2) * (𝔼 ω, g ω ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (𝔼 ω, f ω ^ 2) * Real.sqrt (𝔼 ω, g ω ^ 2) := Real.sqrt_mul h1 _

private lemma expect_rademacherChaos_sq_aux :
    ∀ {k : ℕ} {ι : Fin k → Type*} [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)]
      (a : ((m : Fin k) → ι m) → ℝ),
      (𝔼 ε : (m : Fin k) → ι m → ℤˣ, rademacherChaos a ε ^ 2) = ∑ α, a α ^ 2
  | 0, ι, _, _, a => by
    simp_rw [rademacherChaos_zero_deg]
    rw [expect_const univ_nonempty]
    have huniq : (univ : Finset ((m : Fin 0) → ι m)) = {fun m ↦ m.elim0} := by
      ext α
      simp only [mem_univ, mem_singleton, true_iff]
      funext m
      exact m.elim0
    rw [huniq, sum_singleton]
  | k + 1, ι, _, _, a => by
    rw [expect_pi_succ]
    simp_rw [rademacherChaos_succ]
    have hinner (ε' : (m : Fin k) → ι m.succ → ℤˣ) :
        (𝔼 ε₀ : ι 0 → ℤˣ, (∑ i : ι 0, ((ε₀ i : ℤ) : ℝ) *
            rademacherChaos (fun β ↦ a (Fin.cons i β)) ε') ^ 2) =
          ∑ i : ι 0, rademacherChaos (fun β ↦ a (Fin.cons i β)) ε' ^ 2 :=
      expect_sq_rademacher_linear _
    simp_rw [hinner, expect_sum_comm]
    have hih (i : ι 0) :
        (𝔼 ε' : (m : Fin k) → ι m.succ → ℤˣ,
            rademacherChaos (fun β ↦ a (Fin.cons i β)) ε' ^ 2) =
          ∑ β : (m : Fin k) → ι m.succ, a (Fin.cons i β) ^ 2 :=
      expect_rademacherChaos_sq_aux (fun β ↦ a (Fin.cons i β))
    simp_rw [hih]
    let e : ι 0 × ((m : Fin k) → ι m.succ) ≃ ((m : Fin (k + 1)) → ι m) := Fin.consEquiv ι
    rw [← e.sum_comp (fun α ↦ a α ^ 2), Fintype.sum_prod_type]
    rfl

/-- **`L^2` orthogonality of decoupled multilinear Rademacher chaos.** For every degree `k` and
real coefficient tensor `a : ((m : Fin k) → ι m) → ℝ`, the mean square of `rademacherChaos a`
equals the squared `ℓ²` norm `∑ α, a α ^ 2`. -/
theorem expect_rademacherChaos_sq {k : ℕ} {ι : Fin k → Type*}
    [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)] (a : ((m : Fin k) → ι m) → ℝ) :
    (𝔼 ε : (m : Fin k) → ι m → ℤˣ, rademacherChaos a ε ^ 2) = ∑ α, a α ^ 2 :=
  expect_rademacherChaos_sq_aux a

private lemma expect_rademacherChaos_pow_four_step {k : ℕ} {ι : Fin (k + 1) → Type*}
    [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)] (a : ((m : Fin (k + 1)) → ι m) → ℝ)
    (hih : ∀ i : ι 0,
      (𝔼 ε' : (m : Fin k) → ι m.succ → ℤˣ,
          rademacherChaos (fun β ↦ a (Fin.cons i β)) ε' ^ 4) ≤
        (3 : ℝ) ^ k * (∑ β : (m : Fin k) → ι m.succ, a (Fin.cons i β) ^ 2) ^ 2) :
    (𝔼 ε : (m : Fin (k + 1)) → ι m → ℤˣ, rademacherChaos a ε ^ 4) ≤
      (3 : ℝ) ^ (k + 1) * (∑ α, a α ^ 2) ^ 2 := by
  rw [expect_pi_succ]
  simp_rw [rademacherChaos_succ]
  let X : ι 0 → ((m : Fin k) → ι m.succ → ℤˣ) → ℝ :=
    fun i ε' ↦ rademacherChaos (fun β ↦ a (Fin.cons i β)) ε'
  let S : ι 0 → ℝ := fun i ↦ ∑ β : (m : Fin k) → ι m.succ, a (Fin.cons i β) ^ 2
  have hS_nonneg (i : ι 0) : 0 ≤ S i := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep1 :
      (𝔼 ε', 𝔼 ε₀ : ι 0 → ℤˣ,
          (∑ i : ι 0, ((ε₀ i : ℤ) : ℝ) * X i ε') ^ 4) ≤
        𝔼 ε', 3 * (∑ i : ι 0, X i ε' ^ 2) ^ 2 :=
    expect_le_expect fun ε' _ ↦ expect_pow_four_rademacher_linear_le (fun i ↦ X i ε')
  have hstep2 (i j : ι 0) :
      (𝔼 ε', X i ε' ^ 2 * X j ε' ^ 2) ≤ (3 : ℝ) ^ k * (S i * S j) := by
    have hcs := expect_mul_le_sqrt_mul_sqrt (fun ε' ↦ X i ε' ^ 2) (fun ε' ↦ X j ε' ^ 2)
    have hpow (r : ι 0) (ε' : (m : Fin k) → ι m.succ → ℤˣ) :
        (X r ε' ^ 2) ^ 2 = X r ε' ^ 4 := by
      ring
    simp_rw [hpow] at hcs
    have hsqrt (r : ι 0) :
        Real.sqrt (𝔼 ε', X r ε' ^ 4) ≤ Real.sqrt ((3 : ℝ) ^ k) * S r := by
      calc Real.sqrt (𝔼 ε', X r ε' ^ 4)
          ≤ Real.sqrt ((3 : ℝ) ^ k * S r ^ 2) := Real.sqrt_le_sqrt (hih r)
        _ = Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt (S r ^ 2) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt ((3 : ℝ) ^ k) * S r := by rw [Real.sqrt_sq (hS_nonneg r)]
    calc (𝔼 ε', X i ε' ^ 2 * X j ε' ^ 2)
        ≤ Real.sqrt (𝔼 ε', X i ε' ^ 4) * Real.sqrt (𝔼 ε', X j ε' ^ 4) := hcs
      _ ≤ (Real.sqrt ((3 : ℝ) ^ k) * S i) * (Real.sqrt ((3 : ℝ) ^ k) * S j) :=
          mul_le_mul (hsqrt i) (hsqrt j) (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (hS_nonneg i))
      _ = (Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt ((3 : ℝ) ^ k)) * (S i * S j) := by ring
      _ = (3 : ℝ) ^ k * (S i * S j) := by rw [Real.mul_self_sqrt (by positivity)]
  have hsum_eq : ∑ i : ι 0, S i = ∑ α : (m : Fin (k + 1)) → ι m, a α ^ 2 := by
    let e : ι 0 × ((m : Fin k) → ι m.succ) ≃ ((m : Fin (k + 1)) → ι m) := Fin.consEquiv ι
    rw [← e.sum_comp (fun α ↦ a α ^ 2), Fintype.sum_prod_type]
    rfl
  calc (𝔼 ε', 𝔼 ε₀ : ι 0 → ℤˣ,
          (∑ i : ι 0, ((ε₀ i : ℤ) : ℝ) * X i ε') ^ 4)
      ≤ 𝔼 ε', 3 * (∑ i : ι 0, X i ε' ^ 2) ^ 2 := hstep1
    _ = 3 * 𝔼 ε', ∑ i : ι 0, ∑ j : ι 0, X i ε' ^ 2 * X j ε' ^ 2 := by
        rw [← mul_expect]
        congr 1
        refine expect_congr rfl fun ε' _ ↦ ?_
        rw [sq, sum_mul_sum]
    _ = 3 * ∑ i : ι 0, ∑ j : ι 0, 𝔼 ε', X i ε' ^ 2 * X j ε' ^ 2 := by
        congr 1
        rw [expect_sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        exact expect_sum_comm _ _ (fun ε' j ↦ X i ε' ^ 2 * X j ε' ^ 2)
    _ ≤ 3 * ∑ i : ι 0, ∑ j : ι 0, (3 : ℝ) ^ k * (S i * S j) := by
        gcongr with i _ j _
        exact hstep2 i j
    _ = (3 : ℝ) ^ (k + 1) * (∑ i : ι 0, S i) ^ 2 := by
        simp_rw [← mul_sum, ← sum_mul, sq, pow_succ]
        ring
    _ = (3 : ℝ) ^ (k + 1) * (∑ α, a α ^ 2) ^ 2 := by rw [hsum_eq]

private lemma expect_rademacherChaos_pow_four_le_aux :
    ∀ {k : ℕ} {ι : Fin k → Type*} [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)]
      (a : ((m : Fin k) → ι m) → ℝ),
      (𝔼 ε : (m : Fin k) → ι m → ℤˣ, rademacherChaos a ε ^ 4) ≤
        (3 : ℝ) ^ k * (∑ α, a α ^ 2) ^ 2
  | 0, ι, _, _, a => by
    simp_rw [rademacherChaos_zero_deg]
    rw [expect_const univ_nonempty, pow_zero, one_mul]
    have huniq : (univ : Finset ((m : Fin 0) → ι m)) = {fun m ↦ m.elim0} := by
      ext α
      simp only [mem_univ, mem_singleton, true_iff]
      funext m
      exact m.elim0
    rw [huniq, sum_singleton]
    have heq : a (fun m ↦ m.elim0) ^ 4 = (a (fun m ↦ m.elim0) ^ 2) ^ 2 := by ring
    exact heq.le
  | k + 1, ι, _, _, a =>
    expect_rademacherChaos_pow_four_step a fun i ↦
      expect_rademacherChaos_pow_four_le_aux (fun β ↦ a (Fin.cons i β))

/-- **Bonami `L^4`--`L^2` hypercontractivity for decoupled multilinear Rademacher chaos.** For
every degree `k` and real coefficient tensor `a : ((m : Fin k) → ι m) → ℝ`,
`𝔼 ε, rademacherChaos a ε ^ 4 ≤ 3 ^ k * (∑ α, a α ^ 2) ^ 2`. -/
theorem expect_rademacherChaos_pow_four_le {k : ℕ} {ι : Fin k → Type*}
    [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)] (a : ((m : Fin k) → ι m) → ℝ) :
    (𝔼 ε : (m : Fin k) → ι m → ℤˣ, rademacherChaos a ε ^ 4) ≤
      (3 : ℝ) ^ k * (∑ α, a α ^ 2) ^ 2 :=
  expect_rademacherChaos_pow_four_le_aux a

/-- Moment-ratio form of Bonami's `L^4`--`L^2` hypercontractivity:
`𝔼 ε, rademacherChaos a ε ^ 4 ≤ 3 ^ k * (𝔼 ε, rademacherChaos a ε ^ 2) ^ 2`. -/
theorem expect_rademacherChaos_pow_four_le_sq_expect {k : ℕ} {ι : Fin k → Type*}
    [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)] (a : ((m : Fin k) → ι m) → ℝ) :
    (𝔼 ε : (m : Fin k) → ι m → ℤˣ, rademacherChaos a ε ^ 4) ≤
      (3 : ℝ) ^ k * (𝔼 ε : (m : Fin k) → ι m → ℤˣ, rademacherChaos a ε ^ 2) ^ 2 := by
  rw [expect_rademacherChaos_sq]
  exact expect_rademacherChaos_pow_four_le a

end Hypercontractivity

/-! ### Section 3: Paley--Zygmund lower tail bounds -/

section PaleyZygmund

/-- **Finite-expectation Paley--Zygmund lower tail bound under fourth-moment hypercontractivity.**
If `X : Ω → ℝ` on a nonempty finite type satisfies `0 < c₀`, `c₀ ^ 2 ≤ 𝔼 X ^ 2`, and
`𝔼 X ^ 4 ≤ K * (𝔼 X ^ 2) ^ 2` with `0 < K`, then for every `θ ∈ [0, 1)`,
`(1 - θ ^ 2) ^ 2 / K ≤ 𝔼 ω, if θ * c₀ < |X ω| then 1 else 0`. -/
theorem expect_indicator_abs_gt_ge_of_expect_pow_four_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) {c₀ K θ : ℝ} (hc₀ : 0 < c₀) (hK : 0 < K) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1) (hL2 : c₀ ^ 2 ≤ 𝔼 ω, X ω ^ 2)
    (hL4 : (𝔼 ω, X ω ^ 4) ≤ K * (𝔼 ω, X ω ^ 2) ^ 2) :
    (1 - θ ^ 2) ^ 2 / K ≤ 𝔼 ω, if θ * c₀ < |X ω| then (1 : ℝ) else 0 := by
  let ind : Ω → ℝ := fun ω ↦ if θ * c₀ < |X ω| then (1 : ℝ) else 0
  have hind_sq (ω : Ω) : ind ω ^ 2 = ind ω := by
    dsimp [ind]
    split_ifs <;> norm_num
  have hpoint (ω : Ω) : X ω ^ 2 ≤ (θ * c₀) ^ 2 + X ω ^ 2 * ind ω := by
    dsimp [ind]
    split_ifs with h
    · nlinarith [sq_nonneg (θ * c₀)]
    · rw [mul_zero, add_zero]
      have habs : |X ω| ≤ θ * c₀ := not_lt.1 h
      have hmul : |X ω| * |X ω| ≤ (θ * c₀) * (θ * c₀) :=
        mul_le_mul habs habs (abs_nonneg _) (mul_nonneg hθ₀ hc₀.le)
      simpa [sq, sq_abs] using hmul
  have hsplit : (𝔼 ω, X ω ^ 2) ≤ (θ * c₀) ^ 2 + 𝔼 ω, X ω ^ 2 * ind ω := by
    calc (𝔼 ω, X ω ^ 2)
        ≤ 𝔼 ω, ((θ * c₀) ^ 2 + X ω ^ 2 * ind ω) :=
          expect_le_expect fun ω _ ↦ hpoint ω
      _ = (θ * c₀) ^ 2 + 𝔼 ω, X ω ^ 2 * ind ω := by
          rw [expect_add_distrib, expect_const univ_nonempty]
  have hE2_pos : 0 < 𝔼 ω, X ω ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hc₀) hL2
  have hsub : (1 - θ ^ 2) * (𝔼 ω, X ω ^ 2) ≤ 𝔼 ω, X ω ^ 2 * ind ω := by
    have hθsq : (θ * c₀) ^ 2 ≤ θ ^ 2 * (𝔼 ω, X ω ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hL2 (sq_nonneg θ)
    linarith
  have h1mθ : 0 ≤ 1 - θ ^ 2 := by nlinarith
  have hcs := expect_mul_le_sqrt_mul_sqrt (fun ω ↦ X ω ^ 2) ind
  have hpow4 : (𝔼 ω, (X ω ^ 2) ^ 2) = 𝔼 ω, X ω ^ 4 :=
    expect_congr rfl fun ω _ ↦ by ring
  have hind2 : (𝔼 ω, ind ω ^ 2) = 𝔼 ω, ind ω :=
    expect_congr rfl fun ω _ ↦ hind_sq ω
  rw [hpow4, hind2] at hcs
  have hE4_nonneg : 0 ≤ 𝔼 ω, X ω ^ 4 := expect_nonneg fun _ _ ↦ by positivity
  have hEind_nonneg : 0 ≤ 𝔼 ω, ind ω := expect_nonneg fun ω _ ↦ by
    dsimp [ind]; split_ifs <;> norm_num
  have hsq_le :
      ((1 - θ ^ 2) * (𝔼 ω, X ω ^ 2)) ^ 2 ≤ (𝔼 ω, X ω ^ 4) * (𝔼 ω, ind ω) := by
    have hnonneg : 0 ≤ (1 - θ ^ 2) * (𝔼 ω, X ω ^ 2) := mul_nonneg h1mθ hE2_pos.le
    calc ((1 - θ ^ 2) * (𝔼 ω, X ω ^ 2)) ^ 2
        ≤ (𝔼 ω, X ω ^ 2 * ind ω) ^ 2 := pow_le_pow_left₀ hnonneg hsub 2
      _ ≤ (Real.sqrt (𝔼 ω, X ω ^ 4) * Real.sqrt (𝔼 ω, ind ω)) ^ 2 :=
          pow_le_pow_left₀ (hnonneg.trans hsub) hcs 2
      _ = Real.sqrt (𝔼 ω, X ω ^ 4) ^ 2 * Real.sqrt (𝔼 ω, ind ω) ^ 2 := mul_pow _ _ 2
      _ = (𝔼 ω, X ω ^ 4) * (𝔼 ω, ind ω) := by
          rw [Real.sq_sqrt hE4_nonneg, Real.sq_sqrt hEind_nonneg]
  have hbound :
      (1 - θ ^ 2) ^ 2 * (𝔼 ω, X ω ^ 2) ^ 2 ≤
        K * (𝔼 ω, X ω ^ 2) ^ 2 * (𝔼 ω, ind ω) := by
    calc (1 - θ ^ 2) ^ 2 * (𝔼 ω, X ω ^ 2) ^ 2
        = ((1 - θ ^ 2) * (𝔼 ω, X ω ^ 2)) ^ 2 := by ring
      _ ≤ (𝔼 ω, X ω ^ 4) * (𝔼 ω, ind ω) := hsq_le
      _ ≤ (K * (𝔼 ω, X ω ^ 2) ^ 2) * (𝔼 ω, ind ω) :=
          mul_le_mul_of_nonneg_right hL4 hEind_nonneg
  have hcancel : (1 - θ ^ 2) ^ 2 ≤ K * (𝔼 ω, ind ω) := by
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hE2_pos)
    linarith
  exact (div_le_iff₀ hK).2 (by linarith)

/-- **Paley--Zygmund lower tail bound for decoupled multilinear Rademacher chaos.** If
`0 < c₀` and `c₀ ^ 2 ≤ ∑ α, a α ^ 2`, then for every `θ ∈ [0, 1)`,
`(1 - θ ^ 2) ^ 2 / 3 ^ k ≤ 𝔼 ε, if θ * c₀ < |rademacherChaos a ε| then 1 else 0`. -/
theorem expect_indicator_abs_rademacherChaos_gt_ge {k : ℕ} {ι : Fin k → Type*}
    [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)]
    (a : ((m : Fin k) → ι m) → ℝ) {c₀ θ : ℝ}
    (hc₀ : 0 < c₀) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hL2 : c₀ ^ 2 ≤ ∑ α, a α ^ 2) :
    (1 - θ ^ 2) ^ 2 / (3 : ℝ) ^ k ≤
      𝔼 ε : (m : Fin k) → ι m → ℤˣ,
        if θ * c₀ < |rademacherChaos a ε| then (1 : ℝ) else 0 := by
  refine expect_indicator_abs_gt_ge_of_expect_pow_four_le (rademacherChaos a) hc₀
    (by positivity : (0 : ℝ) < (3 : ℝ) ^ k) hθ₀ hθ₁ ?_
    (expect_rademacherChaos_pow_four_le_sq_expect a)
  rw [expect_rademacherChaos_sq]
  exact hL2

/-- **Half-variance Paley--Zygmund lower tail bound for decoupled multilinear Rademacher chaos.**
Evaluating at `θ = (√2)⁻¹` shows that if `0 < c₀` and `c₀ ^ 2 ≤ ∑ α, a α ^ 2`, then
`1 / (4 * 3 ^ k) ≤ 𝔼 ε, if c₀ / √2 < |rademacherChaos a ε| then 1 else 0`. -/
theorem expect_indicator_abs_rademacherChaos_gt_div_sqrt_two_ge {k : ℕ} {ι : Fin k → Type*}
    [∀ m, DecidableEq (ι m)] [∀ m, Fintype (ι m)]
    (a : ((m : Fin k) → ι m) → ℝ) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hL2 : c₀ ^ 2 ≤ ∑ α, a α ^ 2) :
    1 / (4 * (3 : ℝ) ^ k) ≤
      𝔼 ε : (m : Fin k) → ι m → ℤˣ,
        if c₀ / Real.sqrt 2 < |rademacherChaos a ε| then (1 : ℝ) else 0 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hθ₀ : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.2 hsqrt2_pos.le
  have hθ₁ : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have h := expect_indicator_abs_rademacherChaos_gt_ge a hc₀ hθ₀ hθ₁ hL2
  have hconst : (1 - (Real.sqrt 2)⁻¹ ^ 2) ^ 2 / (3 : ℝ) ^ k = 1 / (4 * (3 : ℝ) ^ k) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hthr : (Real.sqrt 2)⁻¹ * c₀ = c₀ / Real.sqrt 2 := by
    rw [div_eq_inv_mul]
  rwa [hconst, hthr] at h

end PaleyZygmund

/-! ### Section 4: Bilinear specialization (`k = 2`) -/

section BilinearChaos

universe u₁ u₂

section BilinearDef

variable {ι₁ : Type u₁} {ι₂ : Type u₂} [Fintype ι₁] [Fintype ι₂]

/-- The decoupled bilinear Rademacher chaos associated with a matrix `a : ι₁ → ι₂ → ℝ`
and independent sign vectors `ε : ι₁ → ℤˣ`, `δ : ι₂ → ℤˣ`, defined by
`∑ i, ∑ j, (ε i : ℝ) * (δ j : ℝ) * a i j`. -/
def rademacherBilinearChaos (a : ι₁ → ι₂ → ℝ) (ε : ι₁ → ℤˣ)
    (δ : ι₂ → ℤˣ) : ℝ :=
  ∑ i, ∑ j, ((ε i : ℤ) : ℝ) * ((δ j : ℤ) : ℝ) * a i j

/-- Defining formula for `rademacherBilinearChaos`. -/
theorem rademacherBilinearChaos_def (a : ι₁ → ι₂ → ℝ) (ε : ι₁ → ℤˣ)
    (δ : ι₂ → ℤˣ) :
    rademacherBilinearChaos a ε δ =
      ∑ i, ∑ j, ((ε i : ℤ) : ℝ) * ((δ j : ℤ) : ℝ) * a i j :=
  rfl

/-- The bilinear Rademacher chaos of the zero matrix vanishes identically. -/
@[simp]
theorem rademacherBilinearChaos_zero (ε : ι₁ → ℤˣ) (δ : ι₂ → ℤˣ) :
    rademacherBilinearChaos (0 : ι₁ → ι₂ → ℝ) ε δ = 0 := by
  simp [rademacherBilinearChaos_def]

/-- The bilinear Rademacher chaos is additive in its coefficient matrix. -/
@[simp]
theorem rademacherBilinearChaos_add (a b : ι₁ → ι₂ → ℝ) (ε : ι₁ → ℤˣ)
    (δ : ι₂ → ℤˣ) :
    rademacherBilinearChaos (a + b) ε δ =
      rademacherBilinearChaos a ε δ + rademacherBilinearChaos b ε δ := by
  simp [rademacherBilinearChaos_def, mul_add, sum_add_distrib]

/-- Scalar multiplication on the matrix scales the bilinear Rademacher chaos. -/
@[simp]
theorem rademacherBilinearChaos_smul (c : ℝ) (a : ι₁ → ι₂ → ℝ) (ε : ι₁ → ℤˣ)
    (δ : ι₂ → ℤˣ) :
    rademacherBilinearChaos (c • a) ε δ = c * rademacherBilinearChaos a ε δ := by
  simp_rw [rademacherBilinearChaos_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

end BilinearDef

variable {ι₁ : Type u₁} {ι₂ : Type u₂}
  [DecidableEq ι₁] [Fintype ι₁] [DecidableEq ι₂] [Fintype ι₂]

private def finTwoTypes (ι₁ : Type u₁) (ι₂ : Type u₂) : Fin 2 → Type (max u₁ u₂)
  | ⟨0, _⟩ => ULift.{u₂} ι₁
  | ⟨1, _⟩ => ULift.{u₁} ι₂

private instance instFintypeFinTwoTypes (m : Fin 2) : Fintype (finTwoTypes ι₁ ι₂ m) :=
  match m with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (ULift.{u₂} ι₁))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (ULift.{u₁} ι₂))

private instance instDecidableEqFinTwoTypes (m : Fin 2) :
    DecidableEq (finTwoTypes ι₁ ι₂ m) :=
  match m with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (ULift.{u₂} ι₁))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (ULift.{u₁} ι₂))

private def finTwoProdEquiv (ι₁ : Type u₁) (ι₂ : Type u₂) :
    (ι₁ × ι₂) ≃ ((m : Fin 2) → finTwoTypes ι₁ ι₂ m) where
  toFun p m := match m with
    | ⟨0, _⟩ => ULift.up p.1
    | ⟨1, _⟩ => ULift.up p.2
  invFun f := ((f 0).down, (f 1).down)
  left_inv p := by cases p; rfl
  right_inv f := by
    funext m
    fin_cases m <;> rfl

private def finTwoSignsEquiv (ι₁ : Type u₁) (ι₂ : Type u₂) :
    ((ι₁ → ℤˣ) × (ι₂ → ℤˣ)) ≃
      ((m : Fin 2) → finTwoTypes ι₁ ι₂ m → ℤˣ) where
  toFun p m := match m with
    | ⟨0, _⟩ => fun x ↦ p.1 x.down
    | ⟨1, _⟩ => fun y ↦ p.2 y.down
  invFun f := (fun x ↦ f 0 ⟨x⟩, fun y ↦ f 1 ⟨y⟩)
  left_inv p := by cases p; rfl
  right_inv f := by
    funext m x
    fin_cases m <;> rfl

private def finTwoCoeff (a : ι₁ → ι₂ → ℝ) :
    ((m : Fin 2) → finTwoTypes ι₁ ι₂ m) → ℝ :=
  fun α ↦ a (α 0).down (α 1).down

omit [DecidableEq ι₁] [DecidableEq ι₂] in
private lemma rademacherBilinearChaos_eq_rademacherChaos (a : ι₁ → ι₂ → ℝ)
    (ε : ι₁ → ℤˣ) (δ : ι₂ → ℤˣ) :
    rademacherBilinearChaos a ε δ =
      rademacherChaos (ι := finTwoTypes ι₁ ι₂)
        (finTwoCoeff a) (finTwoSignsEquiv ι₁ ι₂ (ε, δ)) := by
  rw [rademacherBilinearChaos_def, rademacherChaos_def,
    ← (finTwoProdEquiv ι₁ ι₂).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two]
  change ((ε i : ℤ) : ℝ) * ((δ j : ℤ) : ℝ) * a i j =
    a i j * (((ε i : ℤ) : ℝ) * ((δ j : ℤ) : ℝ))
  ring

private lemma expect_bilinear_eq_expect_finTwo_chaos (a : ι₁ → ι₂ → ℝ)
    (F : ℝ → ℝ) :
    (𝔼 ε : ι₁ → ℤˣ, 𝔼 δ : ι₂ → ℤˣ, F (rademacherBilinearChaos a ε δ)) =
      𝔼 ω : (m : Fin 2) → finTwoTypes ι₁ ι₂ m → ℤˣ,
        F (rademacherChaos (ι := finTwoTypes ι₁ ι₂) (finTwoCoeff a) ω) := by
  have hprod :
      (𝔼 ε : ι₁ → ℤˣ, 𝔼 δ : ι₂ → ℤˣ, F (rademacherBilinearChaos a ε δ)) =
        𝔼 p : (ι₁ → ℤˣ) × (ι₂ → ℤˣ), F (rademacherBilinearChaos a p.1 p.2) := by
    rw [← univ_product_univ, expect_product]
  rw [hprod]
  refine Fintype.expect_equiv (finTwoSignsEquiv ι₁ ι₂) _ _ fun p ↦ ?_
  cases p with
  | mk ε δ =>
    rw [rademacherBilinearChaos_eq_rademacherChaos a ε δ]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
private lemma sum_sq_finTwoTypes (a : ι₁ → ι₂ → ℝ) :
    (∑ α : (m : Fin 2) → finTwoTypes ι₁ ι₂ m, finTwoCoeff a α ^ 2) =
      ∑ i : ι₁, ∑ j : ι₂, a i j ^ 2 := by
  rw [← (finTwoProdEquiv ι₁ ι₂).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **`L^2` orthogonality of decoupled bilinear Rademacher chaos.** -/
theorem expect_rademacherBilinearChaos_sq (a : ι₁ → ι₂ → ℝ) :
    (𝔼 ε : ι₁ → ℤˣ, 𝔼 δ : ι₂ → ℤˣ, rademacherBilinearChaos a ε δ ^ 2) =
      ∑ i, ∑ j, a i j ^ 2 := by
  rw [expect_bilinear_eq_expect_finTwo_chaos a (fun x ↦ x ^ 2), expect_rademacherChaos_sq,
    sum_sq_finTwoTypes]

/-- **Bonami `L^4`--`L^2` hypercontractivity for decoupled bilinear Rademacher chaos.**
For every matrix `a : ι₁ → ι₂ → ℝ`,
`𝔼 ε, 𝔼 δ, rademacherBilinearChaos a ε δ ^ 4 ≤ 9 * (∑ i, ∑ j, a i j ^ 2) ^ 2`. -/
theorem expect_rademacherBilinearChaos_pow_four_le (a : ι₁ → ι₂ → ℝ) :
    (𝔼 ε : ι₁ → ℤˣ, 𝔼 δ : ι₂ → ℤˣ, rademacherBilinearChaos a ε δ ^ 4) ≤
      9 * (∑ i, ∑ j, a i j ^ 2) ^ 2 := by
  rw [expect_bilinear_eq_expect_finTwo_chaos a (fun x ↦ x ^ 4)]
  have h := expect_rademacherChaos_pow_four_le (ι := finTwoTypes ι₁ ι₂) (finTwoCoeff a)
  rw [sum_sq_finTwoTypes] at h
  simpa [show (3 : ℝ) ^ 2 = 9 by norm_num] using h

/-- **Paley--Zygmund lower tail bound for decoupled bilinear Rademacher chaos.** If `0 < c₀`
and `c₀ ^ 2 ≤ ∑ i, ∑ j, a i j ^ 2`, then
`1 / 36 ≤ 𝔼 ε, 𝔼 δ, if c₀ / √2 < |rademacherBilinearChaos a ε δ| then 1 else 0`. -/
theorem expect_indicator_abs_rademacherBilinearChaos_gt_div_sqrt_two_ge
    (a : ι₁ → ι₂ → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hL2 : c₀ ^ 2 ≤ ∑ i, ∑ j, a i j ^ 2) :
    (1 : ℝ) / 36 ≤
      𝔼 ε : ι₁ → ℤˣ, 𝔼 δ : ι₂ → ℤˣ,
        if c₀ / Real.sqrt 2 < |rademacherBilinearChaos a ε δ| then (1 : ℝ) else 0 := by
  rw [expect_bilinear_eq_expect_finTwo_chaos a
    (fun x ↦ if c₀ / Real.sqrt 2 < |x| then (1 : ℝ) else 0)]
  have hL2' :
      c₀ ^ 2 ≤ ∑ α : (m : Fin 2) → finTwoTypes ι₁ ι₂ m, finTwoCoeff a α ^ 2 := by
    rw [sum_sq_finTwoTypes]
    exact hL2
  have h := expect_indicator_abs_rademacherChaos_gt_div_sqrt_two_ge
    (ι := finTwoTypes ι₁ ι₂) (finTwoCoeff a) hc₀ hL2'
  simpa [show 4 * (3 : ℝ) ^ 2 = 36 by norm_num] using h

end BilinearChaos

/-! ### Section 5: Non-vacuity and moment-ratio witnesses on `Fin 2` -/

section Witnesses

private lemma expect_fin_two_units (f : (Fin 2 → ℤˣ) → ℝ) :
    (𝔼 ε : Fin 2 → ℤˣ, f ε) =
      (f ![1, 1] + f ![1, -1] + f ![-1, 1] + f ![-1, -1]) / 4 := by
  rw [expect_fin_cons]
  have hstep (x : ℤˣ) :
      (𝔼 ε : Fin 1 → ℤˣ, f (Fin.cons x ε)) =
        (f (Fin.cons x (Fin.cons 1 Fin.elim0)) +
          f (Fin.cons x (Fin.cons (-1) Fin.elim0))) / 2 := by
    rw [expect_fin_cons]
    have huniq : (univ : Finset (Fin 0 → ℤˣ)) = {Fin.elim0} := by
      ext ε
      simp only [mem_univ, mem_singleton, true_iff]
      funext m
      exact m.elim0
    rw [huniq, Finset.expect_singleton]
  have h1 : ∀ a b : ℤˣ, Fin.cons a (Fin.cons b Fin.elim0) = ![a, b] := by
    intro a b; ext i; fin_cases i <;> rfl
  simp_rw [div_eq_mul_inv, ← expect_mul, expect_add_distrib, hstep, h1]
  ring

/-- **Concrete `Fin 2` bilinear chaos moment and ratio witness.** For the rank-one all-ones
matrix `a = 1` on `Fin 2 × Fin 2`, the bilinear chaos has exact moments `𝔼 X^2 = 4` and
`𝔼 X^4 = 64` (ratio `4 < 9`), while for the identity matrix `δ_{ij}` on `Fin 2 × Fin 2`
it has `𝔼 X^2 = 2` and `𝔼 X^4 = 8` (ratio `2`), witnessing non-vacuity and strict separation
from the constant `9`. -/
theorem rademacherBilinearChaos_fin_two_moments :
    let allOnes : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let diag : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    ((𝔼 ε : Fin 2 → ℤˣ, 𝔼 δ : Fin 2 → ℤˣ,
        rademacherBilinearChaos allOnes ε δ ^ 2) = 4 ∧
      (𝔼 ε : Fin 2 → ℤˣ, 𝔼 δ : Fin 2 → ℤˣ,
        rademacherBilinearChaos allOnes ε δ ^ 4) = 64) ∧
    ((𝔼 ε : Fin 2 → ℤˣ, 𝔼 δ : Fin 2 → ℤˣ,
        rademacherBilinearChaos diag ε δ ^ 2) = 2 ∧
      (𝔼 ε : Fin 2 → ℤˣ, 𝔼 δ : Fin 2 → ℤˣ,
        rademacherBilinearChaos diag ε δ ^ 4) = 8) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [expect_rademacherBilinearChaos_sq]
    norm_num [Fin.sum_univ_two]
  · rw [expect_fin_two_units]
    simp_rw [expect_fin_two_units, rademacherBilinearChaos_def, Fin.sum_univ_two]
    norm_num
  · rw [expect_rademacherBilinearChaos_sq]
    norm_num [Fin.sum_univ_two]
  · rw [expect_fin_two_units]
    simp_rw [expect_fin_two_units, rademacherBilinearChaos_def, Fin.sum_univ_two]
    norm_num

/-- **Non-vacuity witness for degree-`2` chaos tail bound on `Fin 2`.** For the all-ones tensor
on `Fin 2 → Fin 2`, the `L^2` norm squared equals `4` and the Paley--Zygmund lower tail
probability at threshold `2 / √2` is strictly positive (at least `1 / 36`, in fact `1 / 4`). -/
theorem rademacherChaos_fin_two_degree_two_witness :
    let a : (Fin 2 → Fin 2) → ℝ := fun _ ↦ 1
    (∑ α : Fin 2 → Fin 2, a α ^ 2) = 4 ∧
      (1 : ℝ) / 36 ≤
        𝔼 ε : Fin 2 → Fin 2 → ℤˣ,
          if (2 : ℝ) / Real.sqrt 2 < |rademacherChaos (ι := fun _ ↦ Fin 2) a ε| then
            (1 : ℝ)
          else 0 := by
  have hsum : (∑ α : Fin 2 → Fin 2, (1 : ℝ) ^ 2) = 4 := by
    norm_num [Fintype.card_pi]
  refine ⟨hsum, ?_⟩
  have hL2 : (2 : ℝ) ^ 2 ≤ ∑ α : Fin 2 → Fin 2, (1 : ℝ) ^ 2 := by
    rw [hsum]; norm_num
  have h := expect_indicator_abs_rademacherChaos_gt_div_sqrt_two_ge
    (ι := fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ (1 : ℝ)) (by norm_num : (0 : ℝ) < 2) hL2
  simpa [show 4 * (3 : ℝ) ^ 2 = 36 by norm_num] using h

end Witnesses

end TauCeti

end
