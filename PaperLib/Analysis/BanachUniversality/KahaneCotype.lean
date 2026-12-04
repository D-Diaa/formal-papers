/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary Kahane Inequality for Finite Rademacher Sums

Proves the Bonami two-point $L_4$-$L_2$ inequality for vectors in any real normed space and deduces
the vector-valued Kahane moment comparison inequalities for finite Rademacher sums.
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

/-- Sign function associated to a Boolean value (`true ↦ 1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem boolSign_true : boolSign true = 1 := rfl

@[simp]
theorem boolSign_false : boolSign false = -1 := rfl

theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

/-- Two-point Bonami $L_4$-$L_2$ inequality in any real normed space:
for $\rho = 1/\sqrt{3}$,
$$\frac{\|a + \rho b\|^4 + \|a - \rho b\|^4}{2} \le
\left(\frac{\|a + b\|^2 + \|a - b\|^2}{2}\right)^2.$$ -/
theorem two_point_bonami_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X) :
    (‖a + (Real.sqrt 3)⁻¹ • b‖ ^ 4 + ‖a - (Real.sqrt 3)⁻¹ • b‖ ^ 4) / 2 ≤
      ((‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) / 2) ^ 2 := by
  let ρ : ℝ := (Real.sqrt 3)⁻¹
  have hsqrt3_gt_one : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hρ_pos : 0 < ρ := inv_pos.mpr (lt_trans zero_lt_one hsqrt3_gt_one)
  have hρ_le_one : ρ ≤ 1 := inv_le_one_of_one_le₀ hsqrt3_gt_one.le
  have hρ_sq : ρ ^ 2 = 1 / 3 := by
    simp only [ρ, inv_pow]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  let u : ℝ := (‖a + b‖ + ‖a - b‖) / 2
  let v : ℝ := (‖a + b‖ - ‖a - b‖) / 2
  have hu_nonneg : 0 ≤ u := by positivity
  have hv_le_u : |v| ≤ u := by
    rw [abs_le]
    constructor <;> dsimp [u, v] <;> linarith [norm_nonneg (a + b), norm_nonneg (a - b)]
  have hplus_nonneg : 0 ≤ u + ρ * v := by
    have : -u ≤ v := (abs_le.mp hv_le_u).1
    nlinarith
  have hminus_nonneg : 0 ≤ u - ρ * v := by
    have : v ≤ u := (abs_le.mp hv_le_u).2
    nlinarith
  have h1 : ‖a + ρ • b‖ ≤ u + ρ * v := by
    have hid : a + ρ • b = ((1 + ρ) / 2) • (a + b) + ((1 - ρ) / 2) • (a - b) := by
      module
    rw [hid]
    calc ‖((1 + ρ) / 2) • (a + b) + ((1 - ρ) / 2) • (a - b)‖
        ≤ ‖((1 + ρ) / 2) • (a + b)‖ + ‖((1 - ρ) / 2) • (a - b)‖ := norm_add_le _ _
      _ = ((1 + ρ) / 2) * ‖a + b‖ + ((1 - ρ) / 2) * ‖a - b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ = u + ρ * v := by dsimp [u, v]; ring
  have h2 : ‖a - ρ • b‖ ≤ u - ρ * v := by
    have hid : a - ρ • b = ((1 - ρ) / 2) • (a + b) + ((1 + ρ) / 2) • (a - b) := by
      module
    rw [hid]
    calc ‖((1 - ρ) / 2) • (a + b) + ((1 + ρ) / 2) • (a - b)‖
        ≤ ‖((1 - ρ) / 2) • (a + b)‖ + ‖((1 + ρ) / 2) • (a - b)‖ := norm_add_le _ _
      _ = ((1 - ρ) / 2) * ‖a + b‖ + ((1 + ρ) / 2) * ‖a - b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ = u - ρ * v := by dsimp [u, v]; ring
  have hpow1 : ‖a + ρ • b‖ ^ 4 ≤ (u + ρ * v) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 4
  have hpow2 : ‖a - ρ • b‖ ^ 4 ≤ (u - ρ * v) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 4
  have hcalc : ((u + ρ * v) ^ 4 + (u - ρ * v) ^ 4) / 2 =
      u ^ 4 + 6 * ρ ^ 2 * u ^ 2 * v ^ 2 + ρ ^ 4 * v ^ 4 := by ring
  have hcalc_rhs : ((‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) / 2) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by
    dsimp [u, v]; ring
  rw [hcalc_rhs]
  have hρ4 : ρ ^ 4 = 1 / 9 := by
    have : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
    rw [this, hρ_sq]; norm_num
  have hineq : u ^ 4 + 6 * ρ ^ 2 * u ^ 2 * v ^ 2 + ρ ^ 4 * v ^ 4 ≤ (u ^ 2 + v ^ 2) ^ 2 := by
    rw [hρ_sq, hρ4]
    have hv4 : 0 ≤ v ^ 4 := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring]
      exact sq_nonneg _
    nlinarith
  linarith

/-- Finite $L_2$ Minkowski inequality for double sums:
$\left(\sum_j \left(\sum_i F_{i,j}^2\right)^2\right)^{1/2}
\le \sum_i \left(\sum_j F_{i,j}^4\right)^{1/2}$. -/
theorem finite_minkowski_l2_sq {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (F : ι → κ → ℝ) :
    ∑ j ∈ t, (∑ i ∈ s, F i j ^ 2) ^ 2 ≤
      (∑ i ∈ s, Real.sqrt (∑ j ∈ t, F i j ^ 4)) ^ 2 := by
  have hsq : ∀ j ∈ t, (∑ i ∈ s, F i j ^ 2) ^ 2 =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, F i₁ j ^ 2 * F i₂ j ^ 2 := by
    intro j _
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
  calc ∑ j ∈ t, (∑ i ∈ s, F i j ^ 2) ^ 2
      = ∑ j ∈ t, ∑ i₁ ∈ s, ∑ i₂ ∈ s, F i₁ j ^ 2 * F i₂ j ^ 2 :=
        Finset.sum_congr rfl hsq
    _ = ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ j ∈ t, F i₁ j ^ 2 * F i₂ j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    _ ≤ ∑ i₁ ∈ s, ∑ i₂ ∈ s,
          Real.sqrt (∑ j ∈ t, F i₁ j ^ 4) * Real.sqrt (∑ j ∈ t, F i₂ j ^ 4) := by
        refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq t (fun j ↦ F i₁ j ^ 2) (fun j ↦ F i₂ j ^ 2)
        have hpow : ∀ i, ∑ j ∈ t, (F i j ^ 2) ^ 2 = ∑ j ∈ t, F i j ^ 4 := fun i ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpow i₁, hpow i₂] at hcs
        have hnonneg : 0 ≤ ∑ j ∈ t, F i₁ j ^ 2 * F i₂ j ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ by positivity)]
        exact Real.sqrt_le_sqrt hcs
    _ = (∑ i ∈ s, Real.sqrt (∑ j ∈ t, F i j ^ 4)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.mul_sum]

/-- Finite Rademacher sum of `n` vectors in a real normed space. -/
def rademacherSum {X : Type*} [AddCommMonoid X] [Module ℝ X] {n : ℕ}
    (x : Fin n → X) (ε : Fin n → Bool) : X :=
  ∑ i : Fin n, boolSign (ε i) • x i

/-- Definitional unfolding of `rademacherSum`. -/
theorem rademacherSum_def {X : Type*} [AddCommMonoid X] [Module ℝ X] {n : ℕ}
    (x : Fin n → X) (ε : Fin n → Bool) :
    rademacherSum x ε = ∑ i : Fin n, boolSign (ε i) • x i := rfl

/-- Bonami–Kahane $L_4$-$L_2$ inequality for `n` vectors with scalar damping `ρ = 1 / √3` on the
first `k` coordinates. -/
private theorem bonami_kahane_ind {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (n : ℕ) (a : X) (x : Fin n → X),
      Real.sqrt ((2 ^ n : ℝ)⁻¹ *
        ∑ ε : Fin n → Bool, ‖a + (Real.sqrt 3)⁻¹ • rademacherSum x ε‖ ^ 4) ≤
        (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖a + rademacherSum x ε‖ ^ 2
  | 0, a, x => by
    simp only [pow_zero, inv_one, one_mul, rademacherSum, Finset.univ_eq_empty, Finset.sum_empty,
      smul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    have h4 : ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (sq_nonneg _)]
  | n + 1, a, x => by
    let ρ : ℝ := (Real.sqrt 3)⁻¹
    let tail : Fin n → X := fun i ↦ x i.succ
    let head : X := x 0
    have hsplit : ∀ (f : (Fin (n + 1) → Bool) → ℝ),
        ∑ ε : Fin (n + 1) → Bool, f ε =
          ∑ ε' : Fin n → Bool, (f (Fin.cons true ε') + f (Fin.cons false ε')) := by
      intro f
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun ε ↦ (ε 0, fun i ↦ ε i.succ)
          left_inv := fun ⟨b, ε'⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
          right_inv := fun ε ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
      rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
      exact (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n → Bool)))
        (f := fun ε' ↦ f (Fin.cons true ε')) (g := fun ε' ↦ f (Fin.cons false ε'))).symm
    have hrad_true : ∀ ε' : Fin n → Bool,
        rademacherSum x (Fin.cons true ε') = head + rademacherSum tail ε' := fun ε' ↦ by
      simp [rademacherSum, Fin.sum_univ_succ, head, tail]
    have hrad_false : ∀ ε' : Fin n → Bool,
        rademacherSum x (Fin.cons false ε') = -head + rademacherSum tail ε' := fun ε' ↦ by
      simp [rademacherSum, Fin.sum_univ_succ, head, tail, neg_smul]
    -- Apply 2-point Bonami on coordinate 0 for each fixed `ε'`, then Minkowski L2, then IH.
    have hstep1 : ∀ ε' : Fin n → Bool,
        (‖a + ρ • rademacherSum x (Fin.cons true ε')‖ ^ 4 +
          ‖a + ρ • rademacherSum x (Fin.cons false ε')‖ ^ 4) / 2 ≤
        ((‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 2 +
          ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 2) / 2) ^ 2 := fun ε' ↦ by
      rw [hrad_true ε', hrad_false ε']
      have e1 : a + ρ • (head + rademacherSum tail ε') =
          (a + ρ • rademacherSum tail ε') + ρ • head := by module
      have e2 : a + ρ • (-head + rademacherSum tail ε') =
          (a + ρ • rademacherSum tail ε') - ρ • head := by module
      have e3 : (a + ρ • rademacherSum tail ε') + head =
          (a + head) + ρ • rademacherSum tail ε' := by module
      have e4 : (a + ρ • rademacherSum tail ε') - head =
          (a - head) + ρ • rademacherSum tail ε' := by module
      rw [e1, e2, ← e3, ← e4]
      exact two_point_bonami_norm (a + ρ • rademacherSum tail ε') head
    have hsum1 : (2 ^ (n + 1) : ℝ)⁻¹ * ∑ ε : Fin (n + 1) → Bool,
          ‖a + ρ • rademacherSum x ε‖ ^ 4 ≤
        (2 ^ n : ℝ)⁻¹ * ∑ ε' : Fin n → Bool,
          ((‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 2 +
            ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 2) / 2) ^ 2 := by
      rw [hsplit]
      have h2 : (2 ^ (n + 1) : ℝ)⁻¹ = (2 ^ n : ℝ)⁻¹ * 2⁻¹ := by
        rw [pow_succ, mul_inv]
      rw [h2, mul_assoc, Finset.mul_sum]
      calc (2 ^ n : ℝ)⁻¹ * ∑ ε' : Fin n → Bool,
            2⁻¹ * (‖a + ρ • rademacherSum x (Fin.cons true ε')‖ ^ 4 +
              ‖a + ρ • rademacherSum x (Fin.cons false ε')‖ ^ 4)
          = (2 ^ n : ℝ)⁻¹ * ∑ ε' : Fin n → Bool,
            (‖a + ρ • rademacherSum x (Fin.cons true ε')‖ ^ 4 +
              ‖a + ρ • rademacherSum x (Fin.cons false ε')‖ ^ 4) / 2 := by
              congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ ε' : Fin n → Bool,
            ((‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 2 +
              ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 2) / 2) ^ 2 := by
              gcongr with ε'; exact hstep1 ε'
    let F : Bool → (Fin n → Bool) → ℝ := fun b ε' ↦
      if b then ‖(a + head) + ρ • rademacherSum tail ε'‖
      else ‖(a - head) + ρ • rademacherSum tail ε'‖
    have hmink := finite_minkowski_l2_sq (Finset.univ : Finset Bool)
      (Finset.univ : Finset (Fin n → Bool)) F
    have hmink_scaled :
        (2 ^ n : ℝ)⁻¹ * ∑ ε' : Fin n → Bool,
          ((‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 2 +
            ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 2) / 2) ^ 2 ≤
        ((Real.sqrt ((2 ^ n : ℝ)⁻¹ *
            ∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
          Real.sqrt ((2 ^ n : ℝ)⁻¹ *
            ∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4)) / 2) ^ 2 := by
      have hlhs : ∑ ε' : Fin n → Bool,
          ((‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 2 +
            ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 2) / 2) ^ 2 =
          4⁻¹ * ∑ ε' : Fin n → Bool, (∑ b : Bool, F b ε' ^ 2) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε' _ ↦ ?_
        simp only [F, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        ring
      have hrhs_in : ∑ b : Bool, Real.sqrt (∑ ε' : Fin n → Bool, F b ε' ^ 4) =
          Real.sqrt (∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
          Real.sqrt (∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4) := by
        simp [F]
      rw [hrhs_in] at hmink
      rw [hlhs]
      have hpow2 : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
      have hsq_inv : Real.sqrt (2 ^ n : ℝ)⁻¹ ^ 2 = (2 ^ n : ℝ)⁻¹ := Real.sq_sqrt hpow2
      calc (2 ^ n : ℝ)⁻¹ * (4⁻¹ * ∑ ε', (∑ b, F b ε' ^ 2) ^ 2)
          ≤ (2 ^ n : ℝ)⁻¹ * (4⁻¹ *
            (Real.sqrt (∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
             Real.sqrt (∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4)) ^ 2) := by
             gcongr
        _ = ((Real.sqrt (2 ^ n : ℝ)⁻¹ *
              Real.sqrt (∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
             Real.sqrt (2 ^ n : ℝ)⁻¹ *
              Real.sqrt (∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4)) / 2) ^ 2 := by
            have : (Real.sqrt (2 ^ n : ℝ)⁻¹ *
                Real.sqrt (∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
                Real.sqrt (2 ^ n : ℝ)⁻¹ *
                Real.sqrt (∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4)) =
                Real.sqrt (2 ^ n : ℝ)⁻¹ *
                (Real.sqrt (∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
                Real.sqrt (∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4)) := by ring
            rw [this, div_pow, mul_pow, hsq_inv]; ring
        _ = ((Real.sqrt ((2 ^ n : ℝ)⁻¹ *
                ∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
              Real.sqrt ((2 ^ n : ℝ)⁻¹ *
                ∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4)) / 2) ^ 2 := by
            rw [Real.sqrt_mul hpow2, Real.sqrt_mul hpow2]
    have hsqrt_le :
        Real.sqrt ((2 ^ (n + 1) : ℝ)⁻¹ * ∑ ε : Fin (n + 1) → Bool,
          ‖a + ρ • rademacherSum x ε‖ ^ 4) ≤
        (Real.sqrt ((2 ^ n : ℝ)⁻¹ *
            ∑ ε', ‖(a + head) + ρ • rademacherSum tail ε'‖ ^ 4) +
          Real.sqrt ((2 ^ n : ℝ)⁻¹ *
            ∑ ε', ‖(a - head) + ρ • rademacherSum tail ε'‖ ^ 4)) / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, le_trans hsum1 hmink_scaled⟩
    have ih1 := bonami_kahane_ind n (a + head) tail
    have ih2 := bonami_kahane_ind n (a - head) tail
    have hcombine :
        ((2 ^ n : ℝ)⁻¹ * ∑ ε', ‖(a + head) + rademacherSum tail ε'‖ ^ 2 +
         (2 ^ n : ℝ)⁻¹ * ∑ ε', ‖(a - head) + rademacherSum tail ε'‖ ^ 2) / 2 =
        (2 ^ (n + 1) : ℝ)⁻¹ * ∑ ε : Fin (n + 1) → Bool, ‖a + rademacherSum x ε‖ ^ 2 := by
      rw [hsplit]
      have h2 : (2 ^ (n + 1) : ℝ)⁻¹ = (2 ^ n : ℝ)⁻¹ * 2⁻¹ := by rw [pow_succ, mul_inv]
      rw [h2, mul_assoc, Finset.mul_sum]
      have hsum_eq : ∑ ε' : Fin n → Bool,
          (‖a + rademacherSum x (Fin.cons true ε')‖ ^ 2 +
           ‖a + rademacherSum x (Fin.cons false ε')‖ ^ 2) =
          ∑ ε' : Fin n → Bool, ‖(a + head) + rademacherSum tail ε'‖ ^ 2 +
          ∑ ε' : Fin n → Bool, ‖(a - head) + rademacherSum tail ε'‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ε' _ ↦ ?_
        rw [hrad_true ε', hrad_false ε']
        have e1 : a + (head + rademacherSum tail ε') = (a + head) + rademacherSum tail ε' := by
          module
        have e2 : a + (-head + rademacherSum tail ε') = (a - head) + rademacherSum tail ε' := by
          module
        rw [e1, e2]
      rw [← Finset.mul_sum, hsum_eq]
      ring
    linarith

/-- Kahane $L_4$-$L_2$ inequality for finite Rademacher sums:
$\left(2^{-n} \sum_\varepsilon \|\sum_i \varepsilon_i x_i\|^4\right)^{1/2}
\le 3 \cdot 2^{-n} \sum_\varepsilon \|\sum_i \varepsilon_i x_i\|^2$. -/
theorem kahane_l4_l2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (x : Fin n → X) :
    Real.sqrt ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 4) ≤
      3 * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 2) := by
  let ρ : ℝ := (Real.sqrt 3)⁻¹
  have h := bonami_kahane_ind n (0 : X) x
  simp only [zero_add] at h
  have hscale : ∀ ε : Fin n → Bool,
      ‖rademacherSum x ε‖ ^ 4 = 9 * ‖ρ • rademacherSum x ε‖ ^ 4 := by
    intro ε
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hρ4 : ρ ^ 4 = 1 / 9 := by
      have : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      rw [this]
      simp only [ρ, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hρ4]
    ring
  have hsum : (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 4 =
      9 * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖ρ • rademacherSum x ε‖ ^ 4) := by
    rw [Finset.sum_congr rfl fun ε _ ↦ hscale ε, ← Finset.mul_sum]
    ring
  rw [hsum, Real.sqrt_mul (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Kahane $L_2$-$L_1$ inequality for finite Rademacher sums:
$\left(2^{-n} \sum_\varepsilon \|\sum_i \varepsilon_i x_i\|^2\right)^{1/2}
\le 3 \cdot 2^{-n} \sum_\varepsilon \|\sum_i \varepsilon_i x_i\|$. -/
theorem kahane_l2_l1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (x : Fin n → X) :
    Real.sqrt ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 2) ≤
      3 * ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖) := by
  let E1 : ℝ := (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖
  let E2 : ℝ := (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 2
  let E4 : ℝ := (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ ^ 4
  change Real.sqrt E2 ≤ 3 * E1
  by_cases hE1 : E1 = 0
  · have hzero : ∀ ε : Fin n → Bool, ‖rademacherSum x ε‖ = 0 := by
      have hsum0 : ∑ ε : Fin n → Bool, ‖rademacherSum x ε‖ = 0 := by
        have h2pos : (0 : ℝ) < 2 ^ n := by positivity
        dsimp [E1] at hE1
        exact (mul_eq_zero.mp hE1).resolve_left (inv_ne_zero h2pos.ne')
      intro ε
      exact le_antisymm
        (le_trans (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ε)) hsum0.le)
        (norm_nonneg _)
    have hE2 : E2 = 0 := by simp [E2, hzero]
    rw [hE1, hE2, Real.sqrt_zero, mul_zero]
  · have hE1_nonneg : 0 ≤ E1 :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) n))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hE1_pos : 0 < E1 := lt_of_le_of_ne hE1_nonneg (Ne.symm hE1)
    have hE2_pos : 0 < E2 := by
      have hsq : E1 ^ 2 ≤ E2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
          (fun ε ↦ (1 : ℝ)) (fun ε ↦ ‖rademacherSum x ε‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat] at hcs
        dsimp [E1, E2]
        have h2pos : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
        calc ((2 ^ n : ℝ)⁻¹ * ∑ ε, ‖rademacherSum x ε‖) ^ 2
            = (2 ^ n : ℝ)⁻¹ ^ 2 * (∑ ε, ‖rademacherSum x ε‖) ^ 2 := by ring
          _ ≤ (2 ^ n : ℝ)⁻¹ ^ 2 * ((2 ^ n : ℝ) * ∑ ε, ‖rademacherSum x ε‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (2 ^ n : ℝ)⁻¹ * ∑ ε, ‖rademacherSum x ε‖ ^ 2 := by field_simp
      exact lt_of_lt_of_le (sq_pos_of_pos hE1_pos) hsq
    have hl4 : Real.sqrt E4 ≤ 3 * E2 := kahane_l4_l2 x
    have hE4_le : E4 ≤ 9 * E2 ^ 2 := by
      have := Real.sqrt_le_iff.mp hl4
      linarith [this.2]
    let t : ℝ := 3 * Real.sqrt E2
    have ht_pos : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr hE2_pos)
    have hpt : ∀ ε : Fin n → Bool,
        ‖rademacherSum x ε‖ ^ 2 ≤
          (2 / 3) * (t * ‖rademacherSum x ε‖) + (1 / 3) * (‖rademacherSum x ε‖ ^ 4 / t ^ 2) := by
      intro ε
      let s := ‖rademacherSum x ε‖
      have hs : 0 ≤ s := norm_nonneg _
      let a := (t * s) ^ ((1 : ℝ) / 3)
      let b := (s ^ 4 / t ^ 2) ^ ((1 : ℝ) / 3)
      have ha3 : a ^ 3 = t * s := by
        dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hb3 : b ^ 3 = s ^ 4 / t ^ 2 := by
        dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have ha2b : a ^ 2 * b = s ^ 2 := by
        have hpos_eq : (a ^ 2 * b) ^ 3 = (s ^ 2) ^ 3 := by
          calc (a ^ 2 * b) ^ 3 = (a ^ 3) ^ 2 * b ^ 3 := by ring
            _ = (t * s) ^ 2 * (s ^ 4 / t ^ 2) := by rw [ha3, hb3]
            _ = (s ^ 2) ^ 3 := by field_simp
        have hnonneg : 0 ≤ a ^ 2 * b := by positivity
        exact (pow_left_inj₀ hnonneg (by positivity) (by norm_num : 3 ≠ 0)).mp hpos_eq
      have hcube : 3 * (a ^ 2 * b) ≤ 2 * a ^ 3 + b ^ 3 := by
        have hfac : 2 * a ^ 3 + b ^ 3 - 3 * (a ^ 2 * b) = (a - b) ^ 2 * (2 * a + b) := by ring
        have hnonneg : 0 ≤ (a - b) ^ 2 * (2 * a + b) := by positivity
        linarith
      rw [ha2b, ha3, hb3] at hcube
      linarith
    have hsum_le : E2 ≤ (2 / 3) * (t * E1) + (1 / 3) * (E4 / t ^ 2) := by
      dsimp [E1, E2, E4]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun ε _ ↦ hpt ε
      have h2pos : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
      calc (2 ^ n : ℝ)⁻¹ * ∑ ε, ‖rademacherSum x ε‖ ^ 2
          ≤ (2 ^ n : ℝ)⁻¹ * ∑ ε, ((2 / 3) * (t * ‖rademacherSum x ε‖) +
              (1 / 3) * (‖rademacherSum x ε‖ ^ 4 / t ^ 2)) := mul_le_mul_of_nonneg_left hsum h2pos
        _ = (2 / 3) * (t * ((2 ^ n : ℝ)⁻¹ * ∑ ε, ‖rademacherSum x ε‖)) +
              (1 / 3) * (((2 ^ n : ℝ)⁻¹ * ∑ ε, ‖rademacherSum x ε‖ ^ 4) / t ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul]
            ring
    have ht2 : t ^ 2 = 9 * E2 := by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt hE2_pos.le]; ring
    have hE4_div : E4 / t ^ 2 ≤ E2 := by
      rw [ht2, div_le_iff₀ (by positivity)]
      linarith [hE4_le]
    have hE2_le_tE1 : E2 ≤ t * E1 := by linarith
    have hfinal : Real.sqrt E2 ^ 2 ≤ 3 * Real.sqrt E2 * E1 := by
      rw [Real.sq_sqrt hE2_pos.le]
      exact hE2_le_tE1
    have hsqrt_pos : 0 < Real.sqrt E2 := Real.sqrt_pos.mpr hE2_pos
    nlinarith

end JohnsonSzankowski

end NormedSpace
