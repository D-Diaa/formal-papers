/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FiniteFieldRestriction.HighDimExtension

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Null-Coordinate Four-Dimensional Paraboloid Restriction Inequality

Null-frame Fourier restriction estimate on the four-dimensional finite-field paraboloid
$P_4 = \{(\xi, \xi \cdot \xi) : \xi \in F^3\} \subset F^3 \times F$ over finite fields $F$ of odd
characteristic:

* **Explicit three-dimensional null frame**: over every finite field $F$ of characteristic
  $\neq 2$, pigeonhole on squares produces $a, b \in F$ with $a^2 + b^2 + 1 = 0$ and an explicit
  null basis $(v_0, u_3, w)$ of $F^3$ transforming $\eta \cdot \eta$ into
  $2 \alpha \beta - \gamma^2$.
* **Null-coordinate restriction inequality**: combining exact one-dimensional Plancherel in the
  null coordinate $\alpha$, the sharp two-dimensional $L^{4/3}(F^2) \to L^2(P_2, d\sigma_2)$
  paraboloid restriction estimate, discrete $(3, 3/2)$ interpolation, and a diagonal/off-diagonal
  shear bijection yields
  $$\|\widehat{g}\|_{L^2(P_4, d\sigma)}^2 \le
    \sqrt{2}\,\bigl(|F|^{1/2}\,\|g\|_{L^2}^2 + |F|^{-1/2}\,\|g\|_{L^2}\,\|g\|_{L^1}\bigr).$$

## Main declarations

* `PaperLib.FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_sq_le_null`: four-dimensional
  null-coordinate $L^2$--$L^1$ Fourier restriction inequality over odd-characteristic finite
  fields.
* `PaperLib.FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_null_support`:
  indicator-support restriction corollary bounding $\|\widehat{g}\|_{L^2(P_4, d\sigma)}$ by
  $2 M (|F|^{1/4} |G|^{1/2} + |F|^{-1/4} |G|^{3/4})$.
-/

public section

open FiniteFieldRestriction
open scoped BigOperators

namespace PaperLib.FiniteFieldRestriction

/-! ### 1. Explicit Three-Dimensional Null Frame over Odd-Characteristic Finite Fields -/

section NullFrame

private theorem exists_sq_add_sq_add_one_eq_zero_of_field
    (F : Type*) [Field F] [Finite F] :
    ∃ a b : F, a ^ 2 + b ^ 2 + 1 = 0 := by
  classical
  cases nonempty_fintype F
  let S₁ : Finset F := Finset.univ.image (fun x : F ↦ x ^ 2)
  let S₂ : Finset F := S₁.image (fun z : F ↦ -1 - z)
  have hS₁_zero : (0 : F) ∈ S₁ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hfib_zero : (Finset.univ.filter (fun x : F ↦ x ^ 2 = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun x : F ↦ x ^ 2 = 0) = ({0} : Finset F) := by
      ext x
      simp
    rw [hset, Finset.card_singleton]
  have hfib_nz : ∀ z ∈ S₁.erase 0,
      (Finset.univ.filter (fun x : F ↦ x ^ 2 = z)).card ≤ 2 := by
    intro z hz
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hsub : Finset.univ.filter (fun x : F ↦ x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} := by
      intro x hx
      have hsq : x ^ 2 = x₀ ^ 2 := (Finset.mem_filter.mp hx).2
      have hfac : (x - x₀) * (x + x₀) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum_card : Fintype.card F =
      ∑ z ∈ S₁, (Finset.univ.filter (fun x : F ↦ x ^ 2 = z)).card := by
    have hmaps : ∀ x ∈ (Finset.univ : Finset F), x ^ 2 ∈ S₁ := fun x hx ↦
      Finset.mem_image_of_mem _ hx
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    simpa [Finset.card_univ] using h
  have hq_le : Fintype.card F ≤ 1 + 2 * (S₁.erase 0).card := by
    calc
      Fintype.card F = ∑ z ∈ S₁, (Finset.univ.filter (fun x : F ↦ x ^ 2 = z)).card := hsum_card
      _ = (Finset.univ.filter (fun x : F ↦ x ^ 2 = 0)).card +
            ∑ z ∈ S₁.erase 0, (Finset.univ.filter (fun x : F ↦ x ^ 2 = z)).card :=
          (Finset.add_sum_erase _ _ hS₁_zero).symm
      _ ≤ 1 + 2 * (S₁.erase 0).card := by
          rw [hfib_zero]
          have hsum_le : ∑ z ∈ S₁.erase 0,
                (Finset.univ.filter (fun x : F ↦ x ^ 2 = z)).card ≤
              ∑ _z ∈ S₁.erase 0, 2 := Finset.sum_le_sum hfib_nz
          simp only [Finset.sum_const, smul_eq_mul, mul_comm _ 2] at hsum_le
          omega
  have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, hS₁_zero⟩
  have hS₁_erase : (S₁.erase 0).card = S₁.card - 1 := Finset.card_erase_of_mem hS₁_zero
  have hS₂_card : S₂.card = S₁.card := by
    refine Finset.card_image_of_injective _ fun z₁ z₂ h ↦ ?_
    linear_combination -h
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hunion : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle_q : (S₁ ∪ S₂).card ≤ Fintype.card F := (S₁ ∪ S₂).card_le_univ
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hz₁, hz₂⟩
  rcases Finset.mem_image.mp hz₁ with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨w, hw, hzw⟩
  rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
  refine ⟨a, b, ?_⟩
  linear_combination -hzw

private def nullVec0 {F : Type*} [Ring F] (a b : F) : Fin 3 → F := ![a, b, 1]

private def nullVec1 {F : Type*} [DivisionRing F] (a b : F) : Fin 3 → F :=
  ![-(2 : F)⁻¹ * a, -(2 : F)⁻¹ * b, (2 : F)⁻¹]

private def nullVec2 {F : Type*} [Ring F] (a b : F) : Fin 3 → F := ![b, -a, 0]

private theorem dotProd_nullVec0_self {F : Type*} [Field F] {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    dotProd (nullVec0 a b) (nullVec0 a b) = 0 := by
  rw [dotProd_def, Fin.sum_univ_three]
  change a * a + b * b + 1 * 1 = 0
  linear_combination hab

private theorem dotProd_nullVec1_self {F : Type*} [Field F] {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    dotProd (nullVec1 a b) (nullVec1 a b) = 0 := by
  rw [dotProd_def, Fin.sum_univ_three]
  change (-(2 : F)⁻¹ * a) * (-(2 : F)⁻¹ * a) + (-(2 : F)⁻¹ * b) * (-(2 : F)⁻¹ * b) +
    (2 : F)⁻¹ * (2 : F)⁻¹ = 0
  have hid : (-(2 : F)⁻¹ * a) * (-(2 : F)⁻¹ * a) + (-(2 : F)⁻¹ * b) * (-(2 : F)⁻¹ * b) +
      (2 : F)⁻¹ * (2 : F)⁻¹ = (2 : F)⁻¹ ^ 2 * (a ^ 2 + b ^ 2 + 1) := by
    ring
  rw [hid, hab, mul_zero]

private theorem dotProd_nullVec0_nullVec1 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    dotProd (nullVec0 a b) (nullVec1 a b) = 1 := by
  rw [dotProd_def, Fin.sum_univ_three]
  change a * (-(2 : F)⁻¹ * a) + b * (-(2 : F)⁻¹ * b) + 1 * (2 : F)⁻¹ = 1
  have hid : a * (-(2 : F)⁻¹ * a) + b * (-(2 : F)⁻¹ * b) + 1 * (2 : F)⁻¹ - 1 =
      -(2 : F)⁻¹ * (a ^ 2 + b ^ 2 + 1) := by
    field_simp [h2]
    ring
  rw [hab, mul_zero] at hid
  linear_combination hid

private theorem dotProd_nullVec0_nullVec2 {F : Type*} [Field F] (a b : F) :
    dotProd (nullVec0 a b) (nullVec2 a b) = 0 := by
  rw [dotProd_def, Fin.sum_univ_three]
  change a * b + b * (-a) + 1 * 0 = 0
  ring

private theorem dotProd_nullVec1_nullVec2 {F : Type*} [Field F] (a b : F) :
    dotProd (nullVec1 a b) (nullVec2 a b) = 0 := by
  rw [dotProd_def, Fin.sum_univ_three]
  change (-(2 : F)⁻¹ * a) * b + (-(2 : F)⁻¹ * b) * (-a) + (2 : F)⁻¹ * 0 = 0
  ring

private theorem dotProd_nullVec2_self {F : Type*} [Field F] {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    dotProd (nullVec2 a b) (nullVec2 a b) = -1 := by
  rw [dotProd_def, Fin.sum_univ_three]
  change b * b + (-a) * (-a) + 0 * 0 = -1
  linear_combination hab

private theorem dotProd_nullComb {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) (α₁ β₁ γ₁ α₂ β₂ γ₂ : F) :
    dotProd (α₁ • nullVec0 a b + β₁ • nullVec1 a b + γ₁ • nullVec2 a b)
        (α₂ • nullVec0 a b + β₂ • nullVec1 a b + γ₂ • nullVec2 a b) =
      α₁ * β₂ + β₁ * α₂ - γ₁ * γ₂ := by
  have h00 := dotProd_nullVec0_self hab
  have h11 := dotProd_nullVec1_self hab
  have h01 := dotProd_nullVec0_nullVec1 h2 hab
  have h10 : dotProd (nullVec1 a b) (nullVec0 a b) = 1 := by rw [dotProd_comm, h01]
  have h02 := dotProd_nullVec0_nullVec2 a b
  have h20 : dotProd (nullVec2 a b) (nullVec0 a b) = 0 := by rw [dotProd_comm, h02]
  have h12 := dotProd_nullVec1_nullVec2 a b
  have h21 : dotProd (nullVec2 a b) (nullVec1 a b) = 0 := by rw [dotProd_comm, h12]
  have h22 := dotProd_nullVec2_self hab
  simp only [dotProd_add_left, dotProd_add_right, dotProd_smul_left, dotProd_smul_right,
    h00, h11, h01, h10, h02, h20, h12, h21, h22]
  ring

private def nullFreqEquiv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) : (F × F × F) ≃ (Fin 3 → F) where
  toFun p := p.1 • nullVec0 a b + p.2.1 • nullVec1 a b + p.2.2 • nullVec2 a b
  invFun η :=
    (dotProd η (nullVec1 a b), dotProd η (nullVec0 a b), -(dotProd η (nullVec2 a b)))
  left_inv p := by
    rcases p with ⟨α, β, γ⟩
    have h00 := dotProd_nullVec0_self hab
    have h11 := dotProd_nullVec1_self hab
    have h01 := dotProd_nullVec0_nullVec1 h2 hab
    have h10 : dotProd (nullVec1 a b) (nullVec0 a b) = 1 := by rw [dotProd_comm, h01]
    have h02 := dotProd_nullVec0_nullVec2 a b
    have h20 : dotProd (nullVec2 a b) (nullVec0 a b) = 0 := by rw [dotProd_comm, h02]
    have h12 := dotProd_nullVec1_nullVec2 a b
    have h21 : dotProd (nullVec2 a b) (nullVec1 a b) = 0 := by rw [dotProd_comm, h12]
    have h22 := dotProd_nullVec2_self hab
    ext
    · simp only [dotProd_add_left, dotProd_smul_left, h01, h11, h21]
      ring
    · simp only [dotProd_add_left, dotProd_smul_left, h00, h10, h20]
      ring
    · simp only [dotProd_add_left, dotProd_smul_left, h02, h12, h22]
      ring
  right_inv η := by
    ext i
    dsimp only
    rw [dotProd_def, dotProd_def, dotProd_def,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i
    · change (η 0 * (-(2 : F)⁻¹ * a) + η 1 * (-(2 : F)⁻¹ * b) + η 2 * (2 : F)⁻¹) * a +
          (η 0 * a + η 1 * b + η 2 * 1) * (-(2 : F)⁻¹ * a) +
          (-(η 0 * b + η 1 * (-a) + η 2 * 0)) * b = η 0
      have hid : (η 0 * (-(2 : F)⁻¹ * a) + η 1 * (-(2 : F)⁻¹ * b) + η 2 * (2 : F)⁻¹) * a +
            (η 0 * a + η 1 * b + η 2 * 1) * (-(2 : F)⁻¹ * a) +
            (-(η 0 * b + η 1 * (-a) + η 2 * 0)) * b - η 0 =
          -(a ^ 2 + b ^ 2 + 1) * η 0 := by
        field_simp [h2]
        ring
      rw [hab, neg_zero, zero_mul] at hid
      linear_combination hid
    · change (η 0 * (-(2 : F)⁻¹ * a) + η 1 * (-(2 : F)⁻¹ * b) + η 2 * (2 : F)⁻¹) * b +
          (η 0 * a + η 1 * b + η 2 * 1) * (-(2 : F)⁻¹ * b) +
          (-(η 0 * b + η 1 * (-a) + η 2 * 0)) * (-a) = η 1
      have hid : (η 0 * (-(2 : F)⁻¹ * a) + η 1 * (-(2 : F)⁻¹ * b) + η 2 * (2 : F)⁻¹) * b +
            (η 0 * a + η 1 * b + η 2 * 1) * (-(2 : F)⁻¹ * b) +
            (-(η 0 * b + η 1 * (-a) + η 2 * 0)) * (-a) - η 1 =
          -(a ^ 2 + b ^ 2 + 1) * η 1 := by
        field_simp [h2]
        ring
      rw [hab, neg_zero, zero_mul] at hid
      linear_combination hid
    · change (η 0 * (-(2 : F)⁻¹ * a) + η 1 * (-(2 : F)⁻¹ * b) + η 2 * (2 : F)⁻¹) * 1 +
          (η 0 * a + η 1 * b + η 2 * 1) * (2 : F)⁻¹ +
          (-(η 0 * b + η 1 * (-a) + η 2 * 0)) * 0 = η 2
      field_simp [h2]
      ring

private def swap12Equiv (F : Type*) : (F × F × F) ≃ (F × F × F) where
  toFun q := (q.2.1, q.1, q.2.2)
  invFun q := (q.2.1, q.1, q.2.2)
  left_inv q := by
    rcases q with ⟨_, _, _⟩
    rfl
  right_inv q := by
    rcases q with ⟨_, _, _⟩
    rfl

private def nullSpaceEquiv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) : ((F × F × F) × F) ≃ ((Fin 3 → F) × F) :=
  Equiv.prodCongr ((swap12Equiv F).trans (nullFreqEquiv h2 hab)) (Equiv.refl F)

private theorem dotProd_nullFreqEquiv_self {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (hab : a ^ 2 + b ^ 2 + 1 = 0) (p : F × F × F) :
    dotProd (nullFreqEquiv h2 hab p) (nullFreqEquiv h2 hab p) =
      2 * p.1 * p.2.1 - p.2.2 ^ 2 := by
  rcases p with ⟨α, β, γ⟩
  change dotProd (α • nullVec0 a b + β • nullVec1 a b + γ • nullVec2 a b)
    (α • nullVec0 a b + β • nullVec1 a b + γ • nullVec2 a b) = 2 * α * β - γ ^ 2
  rw [dotProd_nullComb h2 hab]
  ring

private theorem dotProdExt_nullSpaceEquiv_paraboloidLift {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b : F} (hab : a ^ 2 + b ^ 2 + 1 = 0) (q : (F × F × F) × F) (p : F × F × F) :
    dotProdExt (nullSpaceEquiv h2 hab q) (paraboloidLift (nullFreqEquiv h2 hab p)) =
      p.1 * (q.1.1 + 2 * q.2 * p.2.1) + q.1.2.1 * p.2.1 - q.1.2.2 * p.2.2 -
        q.2 * p.2.2 ^ 2 := by
  rcases q with ⟨⟨a', b', c'⟩, z⟩
  rcases p with ⟨α, β, γ⟩
  rw [paraboloidLift_def, dotProdExt_mk, dotProd_nullFreqEquiv_self h2 hab (α, β, γ)]
  change dotProd (b' • nullVec0 a b + a' • nullVec1 a b + c' • nullVec2 a b)
      (α • nullVec0 a b + β • nullVec1 a b + γ • nullVec2 a b) +
      z * (2 * α * β - γ ^ 2) =
    α * (a' + 2 * z * β) + b' * β - c' * γ - z * γ ^ 2
  rw [dotProd_nullComb h2 hab]
  ring

end NullFrame

/-! ### 2. One-Dimensional Plancherel, 2D Paraboloid Step, and Shear Cauchy--Schwarz -/

section NullRestriction

private theorem ofReal_norm_sq_local (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem sum_norm_sum_mul_addChar_sq {F : Type*} [CommRing F] [Fintype F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (φ : F → ℂ) :
    ∑ α : F, ‖∑ m : F, φ m * e (-(α * m))‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ m : F, ‖φ m‖ ^ 2 := by
  classical
  have hC : ((∑ α : F, ‖∑ m : F, φ m * e (-(α * m))‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card F : ℝ) * ∑ m : F, ‖φ m‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [ofReal_norm_sq_local]
    have hexp : ∀ α : F,
        (∑ m : F, φ m * e (-(α * m))) * star (∑ m : F, φ m * e (-(α * m))) =
          ∑ m₁ : F, ∑ m₂ : F, (φ m₁ * star (φ m₂)) * e (α * (m₂ - m₁)) := fun α ↦ by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [star_mul', star_addChar_eq_neg, neg_neg]
      have harg : α * (m₂ - m₁) = -(α * m₁) + α * m₂ := by ring
      rw [harg, e.map_add_eq_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ m₁ : F,
        ∑ α : F, ∑ m₂ : F, (φ m₁ * star (φ m₂)) * e (α * (m₂ - m₁)) =
          (Fintype.card F : ℂ) * (φ m₁ * star (φ m₁)) := fun m₁ ↦ by
      rw [Finset.sum_comm]
      have h1 : ∀ m₂ : F,
          ∑ α : F, (φ m₁ * star (φ m₂)) * e (α * (m₂ - m₁)) =
            if m₂ = m₁ then (Fintype.card F : ℂ) * (φ m₁ * star (φ m₂)) else 0 := fun m₂ ↦ by
        rw [← Finset.mul_sum, AddChar.sum_mulShift (m₂ - m₁) he]
        by_cases hm : m₂ = m₁
        · subst hm
          simp [mul_comm]
        · have hsub : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm
          simp [hm, hsub]
      simp_rw [h1]
      simp
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    simp
  exact Complex.ofReal_injective hC

private def fin1ProdEquiv (F : Type*) : ((Fin 1 → F) × F) ≃ (F × F) where
  toFun x := (x.1 0, x.2)
  invFun y := (fun _ ↦ y.1, y.2)
  left_inv x := by
    rcases x with ⟨u, z⟩
    ext i
    · fin_cases i
      rfl
    · rfl
  right_inv y := by
    rcases y with ⟨_, _⟩
    rfl

private def fin1Equiv (F : Type*) : (Fin 1 → F) ≃ F where
  toFun u := u 0
  invFun γ := fun _ ↦ γ
  left_inv u := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl

private theorem sum_norm_two_dim_paraboloid_fourier_sq_le
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) (h : F × F → ℂ) :
    ∑ γ : F, ‖∑ p : F × F, h p * e (p.1 * γ + p.2 * γ ^ 2)‖ ^ 2 ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) *
        (∑ p : F × F, ‖h p‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  classical
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hconj : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by norm_num, by norm_num⟩
  have hdual := (paraboloidExt_bound_iff_ffFourier_bound (m := 1) e hconj (by positivity)).mp
    (paraboloidExt_dim_two_four_le hF he)
  let h₁ : (Fin 1 → F) × F → ℂ := fun x ↦ h (-(fin1ProdEquiv F x))
  have hres := hdual h₁
  have hres_sq := pow_le_pow_left₀ (paraboloidLpNorm_nonneg 2 (ffFourier e h₁)) hres 2
  have hlhs : paraboloidLpNorm 2 (ffFourier e h₁) ^ 2 =
      (Fintype.card F : ℝ)⁻¹ *
        ∑ γ : F, ‖∑ p : F × F, h p * e (p.1 * γ + p.2 * γ ^ 2)‖ ^ 2 := by
    rw [paraboloidLpNorm_two_sq, sum_paraboloid]
    have hexp1 : (Fintype.card F : ℝ) ^ (-((1 : ℕ) : ℝ)) = (Fintype.card F : ℝ)⁻¹ := by
      simp [Real.rpow_neg_one]
    rw [hexp1]
    congr 1
    refine Fintype.sum_equiv (fin1Equiv F) _ _ fun u ↦ ?_
    congr 1
    congr 1
    rw [ffFourier_def]
    refine Fintype.sum_equiv ((fin1ProdEquiv F).trans (Equiv.neg (F × F))) _ _ fun x ↦ ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, h₁]
    congr 1
    congr 1
    rw [paraboloidLift_def, dotProdExt_def, dotProd_def, dotProd_def,
      Fin.sum_univ_one, Fin.sum_univ_one]
    change -(x.1 0 * u 0 + x.2 * (u 0 * u 0)) = -(x.1 0) * u 0 + -(x.2) * u 0 ^ 2
    ring
  have hrhs : ((2 : ℝ) ^ (1 / 4 : ℝ) * ffLpNorm (4 / 3) h₁) ^ 2 =
      Real.sqrt 2 * (∑ p : F × F, ‖h p‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [mul_pow]
    have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnorm : ffLpNorm (4 / 3) h₁ ^ 2 =
        (∑ p : F × F, ‖h p‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [ffLpNorm_def]
      have hsum : ∑ x : (Fin 1 → F) × F, ‖h₁ x‖ ^ (4 / 3 : ℝ) =
          ∑ p : F × F, ‖h p‖ ^ (4 / 3 : ℝ) :=
        Fintype.sum_equiv ((fin1ProdEquiv F).trans (Equiv.neg (F × F))) _ _ fun _ ↦ rfl
      rw [hsum, ← Real.rpow_two,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      norm_num
    rw [h2, hnorm]
  rw [hlhs, hrhs] at hres_sq
  have hmul := mul_le_mul_of_nonneg_left hres_sq hq_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul
  linarith

private theorem rpow_four_thirds_sum_rpow_three_halves_le {ι : Type*} [Fintype ι]
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∑ i : ι, u i ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
      (∑ i : ι, u i ^ 2) ^ (1 / 2 : ℝ) * ∑ i : ι, u i := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by norm_num, by norm_num⟩
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset ι) hpq
    (f := fun i ↦ u i ^ (2 / 3 : ℝ)) (g := fun i ↦ u i ^ (2 / 3 : ℝ))
    (fun i _ ↦ Real.rpow_nonneg (hu i) _) (fun i _ ↦ Real.rpow_nonneg (hu i) _)
  have hlhs : ∑ i : ι, u i ^ (2 / 3 : ℝ) * u i ^ (2 / 3 : ℝ) =
      ∑ i : ι, u i ^ (4 / 3 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Real.rpow_add' (hu i) (by norm_num)]
      norm_num
  have ht1 : ∀ i : ι, (u i ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = u i ^ 2 := fun i ↦ by
    rw [← Real.rpow_mul (hu i), show (2 / 3 : ℝ) * 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have ht2 : ∀ i : ι, (u i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = u i := fun i ↦ by
    rw [← Real.rpow_mul (hu i), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  rw [hlhs] at hcs
  simp only [ht1, ht2, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at hcs
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) _) hcs (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hrhs : ((∑ i : ι, u i ^ 2) ^ (1 / 3 : ℝ) * (∑ i : ι, u i) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      (∑ i : ι, u i ^ 2) ^ (1 / 2 : ℝ) * ∑ i : ι, u i := by
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ hu i)]
    norm_num
  exact hpow.trans_eq hrhs

private def shearPairEquiv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {z₁ z₂ : F}
    (hz : z₂ ≠ z₁) : (F × F) ≃ (F × F) where
  toFun bm := (bm.2 - 2 * z₁ * bm.1, bm.2 - 2 * z₂ * bm.1)
  invFun aa :=
    ((aa.1 - aa.2) / (2 * (z₂ - z₁)),
      aa.1 + 2 * z₁ * ((aa.1 - aa.2) / (2 * (z₂ - z₁))))
  left_inv bm := by
    rcases bm with ⟨β, m⟩
    have hdz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz
    ext
    · dsimp only
      field_simp [h2, hdz]
      ring
    · dsimp only
      field_simp [h2, hdz]
      ring
  right_inv aa := by
    rcases aa with ⟨a₁, a₂⟩
    have hdz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz
    ext
    · dsimp only
      field_simp [h2, hdz]
      ring
    · dsimp only
      field_simp [h2, hdz]
      ring

private theorem rpow_half_add_le_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- **Four-dimensional null-coordinate paraboloid restriction inequality**: over any finite field
$F$ of characteristic $\neq 2$ with primitive additive character $e : F \to \mathbb{C}^\times$,
every function $g : F^3 \times F \to \mathbb{C}$ satisfies
$$\|\widehat{g}\|_{L^2(P_4, d\sigma)}^2 \le
  \sqrt{2}\,\Bigl(|F|^{1/2}\,\|g\|_{L^2}^2 + |F|^{-1/2}\,\|g\|_{L^2}\,\|g\|_{L^1}\Bigr).$$ -/
theorem paraboloidLpNorm_two_ffFourier_sq_le_null
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (g : (Fin 3 → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤
      Real.sqrt 2 * ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * ffLpNorm 2 g ^ 2 +
        (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) * ffLpNorm 2 g * ffLpNorm 1 g) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨a₀, b₀, hab₀⟩ := exists_sq_add_sq_add_one_eq_zero_of_field F
  let eqFreq := nullFreqEquiv h2 hab₀
  let eqSpace := nullSpaceEquiv h2 hab₀
  let gn : (F × F × F) × F → ℂ := fun y ↦ g (eqSpace y)
  have hgn_L2 : ∑ y : (F × F × F) × F, ‖gn y‖ ^ 2 = ffLpNorm 2 g ^ 2 := by
    rw [ffLpNorm_two_sq]
    exact Fintype.sum_equiv eqSpace _ _ fun _ ↦ rfl
  have hgn_L1 : ∑ y : (F × F × F) × F, ‖gn y‖ = ffLpNorm 1 g := by
    rw [ffLpNorm_one]
    exact Fintype.sum_equiv eqSpace _ _ fun _ ↦ rfl
  let Φ : F × F → F × F → ℂ := fun bm cz ↦
    ∑ b : F, gn ((bm.2 - 2 * cz.2 * bm.1, b, cz.1), cz.2) * e (-(b * bm.1))
  let A : F × F → F → ℂ := fun bg m ↦
    ∑ cz : F × F, Φ (bg.1, m) cz * e (cz.1 * bg.2 + cz.2 * bg.2 ^ 2)
  have hfour_eq : ∀ α β γ : F,
      ffFourier e g (paraboloidLift (eqFreq (α, β, γ))) =
        ∑ m : F, A (β, γ) m * e (-(α * m)) := fun α β γ ↦ by
    rw [ffFourier_def]
    let zabcEquiv : (F × F × (F × F)) ≃ ((F × F × F) × F) :=
      { toFun := fun w ↦ ((w.2.1, w.2.2.1, w.2.2.2), w.1)
        invFun := fun y ↦ (y.2, y.1.1, (y.1.2.1, y.1.2.2))
        left_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
    have h1 : ∑ x : (Fin 3 → F) × F, g x * e (-(dotProdExt x (paraboloidLift (eqFreq (α, β, γ))))) =
        ∑ z : F, ∑ a' : F, ∑ bc : F × F,
          gn ((a', bc.1, bc.2), z) *
            e (-(α * (a' + 2 * z * β) + bc.1 * β - bc.2 * γ - z * γ ^ 2)) := by
      have hsp :
          ∑ x : (Fin 3 → F) × F, g x * e (-(dotProdExt x (paraboloidLift (eqFreq (α, β, γ))))) =
            ∑ y : (F × F × F) × F,
              gn y * e (-(α * (y.1.1 + 2 * y.2 * β) + y.1.2.1 * β - y.1.2.2 * γ - y.2 * γ ^ 2)) :=
        (Fintype.sum_equiv eqSpace _ _ fun y ↦ by
          rw [dotProdExt_nullSpaceEquiv_paraboloidLift h2 hab₀ y (α, β, γ)]).symm
      rw [hsp, ← Fintype.sum_equiv zabcEquiv _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    rw [h1]
    have hreidx : ∀ a' : F, ∀ z : F,
        ∑ bc : F × F, gn ((a', bc.1, bc.2), z) *
          e (-(α * (a' + 2 * z * β) + bc.1 * β - bc.2 * γ - z * γ ^ 2)) =
        (∑ c' : F, (∑ b' : F, gn ((a', b', c'), z) * e (-(b' * β))) *
          e (c' * γ + z * γ ^ 2)) * e (-(α * (a' + 2 * z * β))) := fun a' z ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      have harg : -(α * (a' + 2 * z * β) + b' * β - c' * γ - z * γ ^ 2) =
          -(b' * β) + (c' * γ + z * γ ^ 2) + -(α * (a' + 2 * z * β)) := by ring
      rw [harg, e.map_add_eq_mul, e.map_add_eq_mul]
      ring
    have hshift_z : ∀ z : F,
        ∑ a' : F, ∑ bc : F × F, gn ((a', bc.1, bc.2), z) *
            e (-(α * (a' + 2 * z * β) + bc.1 * β - bc.2 * γ - z * γ ^ 2)) =
          ∑ m : F, (∑ c' : F, Φ (β, m) (c', z) * e (c' * γ + z * γ ^ 2)) * e (-(α * m)) :=
      fun z ↦ by
        rw [Finset.sum_congr rfl fun a' _ ↦ hreidx a' z]
        refine Fintype.sum_equiv (Equiv.addRight (2 * z * β)) _ _ fun a' ↦ ?_
        simp [Φ]
    rw [Finset.sum_congr rfl fun z _ ↦ hshift_z z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    dsimp only [A]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hlineC : q ^ (3 : ℕ) * paraboloidLpNorm 2 (ffFourier e g) ^ 2 =
      q * ∑ bm : F × F, ∑ γ : F, ‖A (bm.1, γ) bm.2‖ ^ 2 := by
    rw [paraboloidLpNorm_two_sq, sum_paraboloid]
    have hq3 : q ^ (3 : ℕ) * q ^ (-((3 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_natCast q 3, ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
    calc q ^ (3 : ℕ) *
            (q ^ (-((3 : ℕ) : ℝ)) * ∑ u : Fin 3 → F, ‖ffFourier e g (paraboloidLift u)‖ ^ 2)
        = (q ^ (3 : ℕ) * q ^ (-((3 : ℕ) : ℝ))) *
            ∑ u : Fin 3 → F, ‖ffFourier e g (paraboloidLift u)‖ ^ 2 := by ring
      _ = ∑ u : Fin 3 → F, ‖ffFourier e g (paraboloidLift u)‖ ^ 2 := by rw [hq3, one_mul]
      _ = ∑ p : F × F × F, ‖ffFourier e g (paraboloidLift (eqFreq p))‖ ^ 2 :=
            (Fintype.sum_equiv eqFreq _ _ fun _ ↦ rfl).symm
      _ = ∑ α : F, ∑ β : F, ∑ γ : F, ‖∑ m : F, A (β, γ) m * e (-(α * m))‖ ^ 2 := by
            simp_rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
              Finset.sum_congr rfl fun γ _ ↦ by rw [hfour_eq α β γ]
      _ = ∑ β : F, ∑ γ : F, ∑ α : F, ‖∑ m : F, A (β, γ) m * e (-(α * m))‖ ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ β : F, ∑ γ : F, q * ∑ m : F, ‖A (β, γ) m‖ ^ 2 :=
            Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦
              sum_norm_sum_mul_addChar_sq he (A (β, γ))
      _ = q * ∑ bm : F × F, ∑ γ : F, ‖A (bm.1, γ) bm.2‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
            congr 1
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hlineD : paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤
      Real.sqrt 2 * q⁻¹ *
        ∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
    have hsum_A : ∑ bm : F × F, ∑ γ : F, ‖A (bm.1, γ) bm.2‖ ^ 2 ≤
        Real.sqrt 2 * q *
          ∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun bm _ ↦ sum_norm_two_dim_paraboloid_fourier_sq_le hF he (Φ bm)
    have hmul := mul_le_mul_of_nonneg_left hsum_A hq_pos.le
    rw [← hlineC] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (pow_nonneg hq_pos.le 3))
    have hinv : (q ^ (3 : ℕ))⁻¹ * (q * (Real.sqrt 2 * q *
          ∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ))) =
        Real.sqrt 2 * q⁻¹ *
          ∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
      have hne : q ≠ 0 := hq_pos.ne'
      field_simp [hne]
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hq_pos.ne'), one_mul, hinv] at hmul2
  have hlineEF : ∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
      (∑ bm : F × F, ∑ cz : F × F, ‖Φ bm cz‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖) ^ 2) ^ (1 / 2 : ℝ) := by
    have hE : ∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
        ∑ bm : F × F, ((∑ cz : F × F, ‖Φ bm cz‖ ^ 2) ^ (1 / 2 : ℝ)) *
          (∑ cz : F × F, ‖Φ bm cz‖) :=
      Finset.sum_le_sum fun bm _ ↦
        rpow_four_thirds_sum_rpow_three_halves_le fun cz ↦ norm_nonneg (Φ bm cz)
    have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (F × F))
      Real.HolderConjugate.two_two
      (f := fun bm ↦ (∑ cz : F × F, ‖Φ bm cz‖ ^ 2) ^ (1 / 2 : ℝ))
      (g := fun bm ↦ ∑ cz : F × F, ‖Φ bm cz‖)
      (fun _ _ ↦ by positivity)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hsq1 : ∀ bm : F × F,
        ((∑ cz : F × F, ‖Φ bm cz‖ ^ 2) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) =
          ∑ cz : F × F, ‖Φ bm cz‖ ^ 2 := fun bm ↦ by
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      norm_num
    have hsq2 : ∀ bm : F × F,
        (∑ cz : F × F, ‖Φ bm cz‖) ^ (2 : ℝ) = (∑ cz : F × F, ‖Φ bm cz‖) ^ 2 := fun bm ↦
      Real.rpow_two _
    simp only [hsq1, hsq2] at hcs
    exact hE.trans hcs
  have hS1 : ∑ bm : F × F, ∑ cz : F × F, ‖Φ bm cz‖ ^ 2 = q * ffLpNorm 2 g ^ 2 := by
    let czabEquiv : (F × F × F × F) ≃ ((F × F × F) × F) :=
      { toFun := fun w ↦ ((w.2.2.1, w.2.2.2, w.1), w.2.1)
        invFun := fun y ↦ (y.1.2.2, y.2, y.1.1, y.1.2.1)
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
    calc ∑ bm : F × F, ∑ cz : F × F, ‖Φ bm cz‖ ^ 2
        = ∑ cz : F × F, ∑ β : F, ∑ m : F,
            ‖∑ b : F, gn ((m - 2 * cz.2 * β, b, cz.1), cz.2) * e (-(b * β))‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
      _ = ∑ cz : F × F, ∑ β : F, ∑ a' : F,
            ‖∑ b : F, gn ((a', b, cz.1), cz.2) * e (-(b * β))‖ ^ 2 :=
          Finset.sum_congr rfl fun cz _ ↦ Finset.sum_congr rfl fun β _ ↦
            Fintype.sum_equiv (Equiv.subRight (2 * cz.2 * β)) _ _ fun _ ↦ rfl
      _ = ∑ cz : F × F, ∑ a' : F, ∑ β : F,
            ‖∑ b : F, gn ((a', b, cz.1), cz.2) * e (-(b * β))‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ cz : F × F, ∑ a' : F, q * ∑ b : F, ‖gn ((a', b, cz.1), cz.2)‖ ^ 2 :=
          Finset.sum_congr rfl fun cz _ ↦ Finset.sum_congr rfl fun a' _ ↦ by
            have hp := sum_norm_sum_mul_addChar_sq he (fun b ↦ gn ((a', b, cz.1), cz.2))
            simpa [mul_comm] using hp
      _ = q * ∑ w : F × F × F × F, ‖gn (czabEquiv w)‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
          congr 1
          simp_rw [Fintype.sum_prod_type]
          rfl
      _ = q * ∑ y : (F × F × F) × F, ‖gn y‖ ^ 2 := by
          congr 1
          exact Fintype.sum_equiv czabEquiv _ _ fun _ ↦ rfl
      _ = q * ffLpNorm 2 g ^ 2 := by rw [hgn_L2]
  have hS2 : ∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖) ^ 2 ≤
      q ^ 2 * ffLpNorm 2 g ^ 2 + ffLpNorm 1 g ^ 2 := by
    have hsplit_bm : ∀ bm : F × F,
        (∑ cz : F × F, ‖Φ bm cz‖) ^ 2 =
          (∑ z₁ : F, (∑ c : F, ‖Φ bm (c, z₁)‖) ^ 2) +
            ∑ z₁ : F, ∑ z₂ ∈ Finset.univ.erase z₁,
              (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖) := fun bm ↦ by
      have hc : ∑ cz : F × F, ‖Φ bm cz‖ = ∑ z : F, ∑ c : F, ‖Φ bm (c, z)‖ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hc, sq, Finset.sum_mul]
      have hz_split : ∀ z₁ : F,
          (∑ c : F, ‖Φ bm (c, z₁)‖) * (∑ z₂ : F, ∑ c : F, ‖Φ bm (c, z₂)‖) =
            (∑ c : F, ‖Φ bm (c, z₁)‖) ^ 2 +
              ∑ z₂ ∈ Finset.univ.erase z₁,
                (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖) := fun z₁ ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₁), sq]
      simp_rw [hz_split]
      rw [Finset.sum_add_distrib]
    simp_rw [hsplit_bm]
    rw [Finset.sum_add_distrib]
    have hdiag : ∑ bm : F × F, ∑ z₁ : F, (∑ c : F, ‖Φ bm (c, z₁)‖) ^ 2 ≤
        q ^ 2 * ffLpNorm 2 g ^ 2 := by
      have hcs_c : ∀ bm : F × F, ∀ z₁ : F,
          (∑ c : F, ‖Φ bm (c, z₁)‖) ^ 2 ≤ q * ∑ c : F, ‖Φ bm (c, z₁)‖ ^ 2 := fun bm z₁ ↦ by
        have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset F)
          Real.HolderConjugate.two_two (f := fun _ ↦ (1 : ℝ)) (g := fun c ↦ ‖Φ bm (c, z₁)‖)
          (fun _ _ ↦ zero_le_one) (fun _ _ ↦ norm_nonneg _)
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        have hrhs : (((∑ _x : F, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) *
              ((∑ c : F, ‖Φ bm (c, z₁)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) ^ 2 =
            q * ∑ c : F, ‖Φ bm (c, z₁)‖ ^ 2 := by
          rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          norm_num
          simp [q]
        simpa [one_mul] using hsq.trans_eq hrhs
      calc ∑ bm : F × F, ∑ z₁ : F, (∑ c : F, ‖Φ bm (c, z₁)‖) ^ 2
          ≤ ∑ bm : F × F, ∑ z₁ : F, q * ∑ c : F, ‖Φ bm (c, z₁)‖ ^ 2 :=
            Finset.sum_le_sum fun bm _ ↦ Finset.sum_le_sum fun z₁ _ ↦ hcs_c bm z₁
        _ = q * ∑ bm : F × F, ∑ cz : F × F, ‖Φ bm cz‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun bm _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = q ^ 2 * ffLpNorm 2 g ^ 2 := by
            rw [hS1]
            ring
    have hoff : ∑ bm : F × F, ∑ z₁ : F, ∑ z₂ ∈ Finset.univ.erase z₁,
          (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖) ≤
        ffLpNorm 1 g ^ 2 := by
      have hswap : ∑ bm : F × F, ∑ z₁ : F, ∑ z₂ ∈ Finset.univ.erase z₁,
            (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖) =
          ∑ z₁ : F, ∑ z₂ ∈ Finset.univ.erase z₁, ∑ bm : F × F,
            (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      have hnorm_Φ : ∀ bm : F × F, ∀ c z : F,
          ‖Φ bm (c, z)‖ ≤ ∑ b : F, ‖gn ((bm.2 - 2 * z * bm.1, b, c), z)‖ := fun bm c z ↦ by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [norm_mul, norm_addChar_eq_one, mul_one]
      let sliceMass : F → ℝ := fun z ↦
        ∑ a' : F, ∑ c : F, ∑ b : F, ‖gn ((a', b, c), z)‖
      have hpair : ∀ z₁ : F, ∀ z₂ ∈ Finset.univ.erase z₁,
          ∑ bm : F × F, (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖) ≤
            sliceMass z₁ * sliceMass z₂ := fun z₁ z₂ hz₂ ↦ by
        have hz_ne : z₂ ≠ z₁ := (Finset.mem_erase.mp hz₂).1
        calc ∑ bm : F × F, (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖)
            ≤ ∑ bm : F × F,
                (∑ c₁ : F, ∑ b₁ : F, ‖gn ((bm.2 - 2 * z₁ * bm.1, b₁, c₁), z₁)‖) *
                  (∑ c₂ : F, ∑ b₂ : F, ‖gn ((bm.2 - 2 * z₂ * bm.1, b₂, c₂), z₂)‖) :=
              Finset.sum_le_sum fun bm _ ↦ mul_le_mul
                (Finset.sum_le_sum fun c₁ _ ↦ hnorm_Φ bm c₁ z₁)
                (Finset.sum_le_sum fun c₂ _ ↦ hnorm_Φ bm c₂ z₂)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          _ = ∑ aa : F × F,
                (∑ c₁ : F, ∑ b₁ : F, ‖gn ((aa.1, b₁, c₁), z₁)‖) *
                  (∑ c₂ : F, ∑ b₂ : F, ‖gn ((aa.2, b₂, c₂), z₂)‖) :=
              Fintype.sum_equiv (shearPairEquiv h2 hz_ne) _ _ fun _ ↦ rfl
          _ = sliceMass z₁ * sliceMass z₂ := by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
              rw [Finset.mul_sum]
      have hslice_nn : ∀ z : F, 0 ≤ sliceMass z := fun z ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hslice_sum : ∑ z : F, sliceMass z = ffLpNorm 1 g := by
        let zacbEquiv : (F × F × F × F) ≃ ((F × F × F) × F) :=
          { toFun := fun w ↦ ((w.2.1, w.2.2.2, w.2.2.1), w.1)
            invFun := fun y ↦ (y.2, y.1.1, y.1.2.2, y.1.2.1)
            left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
        calc ∑ z : F, sliceMass z
            = ∑ w : F × F × F × F, ‖gn (zacbEquiv w)‖ := by
              simp_rw [Fintype.sum_prod_type]
              rfl
          _ = ∑ y : (F × F × F) × F, ‖gn y‖ :=
              Fintype.sum_equiv zacbEquiv _ _ fun _ ↦ rfl
          _ = ffLpNorm 1 g := hgn_L1
      calc ∑ z₁ : F, ∑ z₂ ∈ Finset.univ.erase z₁,
              ∑ bm : F × F, (∑ c₁ : F, ‖Φ bm (c₁, z₁)‖) * (∑ c₂ : F, ‖Φ bm (c₂, z₂)‖)
          ≤ ∑ z₁ : F, ∑ z₂ ∈ Finset.univ.erase z₁, sliceMass z₁ * sliceMass z₂ :=
            Finset.sum_le_sum fun z₁ _ ↦ Finset.sum_le_sum fun z₂ hz₂ ↦ hpair z₁ z₂ hz₂
        _ ≤ ∑ z₁ : F, ∑ z₂ : F, sliceMass z₁ * sliceMass z₂ :=
            Finset.sum_le_sum fun z₁ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun z₂ ↦
              mul_nonneg (hslice_nn z₁) (hslice_nn z₂)
        _ = (∑ z : F, sliceMass z) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ffLpNorm 1 g ^ 2 := by rw [hslice_sum]
    exact add_le_add hdiag hoff
  have hS1_sqrt : (∑ bm : F × F, ∑ cz : F × F, ‖Φ bm cz‖ ^ 2) ^ (1 / 2 : ℝ) =
      q ^ (1 / 2 : ℝ) * ffLpNorm 2 g := by
    rw [hS1, Real.mul_rpow hq_pos.le (sq_nonneg _), ← Real.rpow_two (ffLpNorm 2 g),
      ← Real.rpow_mul (ffLpNorm_nonneg 2 g)]
    norm_num
  have hS2_sqrt : (∑ bm : F × F, (∑ cz : F × F, ‖Φ bm cz‖) ^ 2) ^ (1 / 2 : ℝ) ≤
      q * ffLpNorm 2 g + ffLpNorm 1 g := by
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS2
      (by norm_num)).trans ?_
    refine (rpow_half_add_le_local (by positivity) (sq_nonneg _)).trans_eq ?_
    have ht1 : (q ^ 2 * ffLpNorm 2 g ^ 2) ^ (1 / 2 : ℝ) = q * ffLpNorm 2 g := by
      rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_two q,
        ← Real.rpow_two (ffLpNorm 2 g), ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_mul (ffLpNorm_nonneg 2 g)]
      norm_num
    have ht2 : (ffLpNorm 1 g ^ 2) ^ (1 / 2 : ℝ) = ffLpNorm 1 g := by
      rw [← Real.rpow_two (ffLpNorm 1 g), ← Real.rpow_mul (ffLpNorm_nonneg 1 g)]
      norm_num
    rw [ht1, ht2]
  have hq_exp1 : q⁻¹ * (q ^ (1 / 2 : ℝ) * q) = q ^ (1 / 2 : ℝ) := by
    rw [mul_comm (q ^ (1 / 2 : ℝ)) q, ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  have hq_exp2 : q⁻¹ * q ^ (1 / 2 : ℝ) = q ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one q, ← Real.rpow_add hq_pos]
    norm_num
  calc paraboloidLpNorm 2 (ffFourier e g) ^ 2
      ≤ Real.sqrt 2 * q⁻¹ *
          ((q ^ (1 / 2 : ℝ) * ffLpNorm 2 g) * (q * ffLpNorm 2 g + ffLpNorm 1 g)) := by
        refine hlineD.trans (mul_le_mul_of_nonneg_left (hlineEF.trans ?_) (by positivity))
        rw [hS1_sqrt]
        exact mul_le_mul_of_nonneg_left hS2_sqrt
          (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (ffLpNorm_nonneg 2 g))
    _ = Real.sqrt 2 * ((q⁻¹ * (q ^ (1 / 2 : ℝ) * q)) * ffLpNorm 2 g ^ 2 +
          (q⁻¹ * q ^ (1 / 2 : ℝ)) * ffLpNorm 2 g * ffLpNorm 1 g) := by ring
    _ = Real.sqrt 2 * (q ^ (1 / 2 : ℝ) * ffLpNorm 2 g ^ 2 +
          q ^ (-1 / 2 : ℝ) * ffLpNorm 2 g * ffLpNorm 1 g) := by rw [hq_exp1, hq_exp2]

/-- Indicator-support corollary of `paraboloidLpNorm_two_ffFourier_sq_le_null`: whenever
$\|g(x)\| \le M\,\mathbf{1}_G(x)$ on $F^3 \times F$ (`char F ≠ 2`),
$$\|\widehat{g}\|_{L^2(P_4, d\sigma)} \le
  2 M\,\bigl(|F|^{1/4}\,|G|^{1/2} + |F|^{-1/4}\,|G|^{3/4}\bigr).$$ -/
theorem paraboloidLpNorm_two_ffFourier_le_null_support
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 3 → F) × F)} {M : ℝ} (hM : 0 ≤ M)
    {g : (Fin 3 → F) × F → ℂ} (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      2 * M * ((Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        (Fintype.card F : ℝ) ^ (-1 / 4 : ℝ) * (G.card : ℝ) ^ (3 / 4 : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hcG_nn : 0 ≤ cG := Nat.cast_nonneg _
  have hg2 : ffLpNorm 2 g ≤ M * cG ^ (1 / 2 : ℝ) :=
    ffLpNorm_le_of_support_bound (by norm_num) hM hg
  have hg1 : ffLpNorm 1 g ≤ M * cG := by
    have h1 := ffLpNorm_le_of_support_bound (r := 1) (by norm_num) hM hg
    simpa using h1
  have hsq2 : ffLpNorm 2 g ^ 2 ≤ M ^ 2 * cG := by
    calc ffLpNorm 2 g ^ 2 ≤ (M * cG ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (ffLpNorm_nonneg 2 g) hg2 2
      _ = M ^ 2 * (cG ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
      _ = M ^ 2 * cG := by
          rw [← Real.rpow_mul hcG_nn]
          norm_num
  have hprod : ffLpNorm 2 g * ffLpNorm 1 g ≤ M ^ 2 * cG ^ (3 / 2 : ℝ) := by
    calc ffLpNorm 2 g * ffLpNorm 1 g
        ≤ (M * cG ^ (1 / 2 : ℝ)) * (M * cG) :=
          mul_le_mul hg2 hg1 (ffLpNorm_nonneg 1 g) (by positivity)
      _ = M ^ 2 * (cG ^ (1 / 2 : ℝ) * cG ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          ring
      _ = M ^ 2 * cG ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add' hcG_nn (by norm_num)]
          norm_num
  have hsqrt2_le : Real.sqrt 2 ≤ 4 := by
    have hsq : Real.sqrt 2 ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hmain := paraboloidLpNorm_two_ffFourier_sq_le_null hF he g
  have hsq_rhs : paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤
      (2 * M * (q ^ (1 / 4 : ℝ) * cG ^ (1 / 2 : ℝ) +
        q ^ (-1 / 4 : ℝ) * cG ^ (3 / 4 : ℝ))) ^ 2 := by
    have h1 : q ^ (1 / 2 : ℝ) * ffLpNorm 2 g ^ 2 +
          q ^ (-1 / 2 : ℝ) * ffLpNorm 2 g * ffLpNorm 1 g ≤
        M ^ 2 * (q ^ (1 / 2 : ℝ) * cG + q ^ (-1 / 2 : ℝ) * cG ^ (3 / 2 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hsq2 (Real.rpow_nonneg hq_pos.le (1 / 2 : ℝ))
      have hb := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hq_pos.le (-1 / 2 : ℝ))
      linarith
    have h2 : (q ^ (1 / 4 : ℝ) * cG ^ (1 / 2 : ℝ)) ^ 2 = q ^ (1 / 2 : ℝ) * cG := by
      rw [mul_pow, ← Real.rpow_two (q ^ _), ← Real.rpow_two (cG ^ _),
        ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hcG_nn]
      norm_num
    have h3 : (q ^ (-1 / 4 : ℝ) * cG ^ (3 / 4 : ℝ)) ^ 2 =
        q ^ (-1 / 2 : ℝ) * cG ^ (3 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_two (q ^ _), ← Real.rpow_two (cG ^ _),
        ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hcG_nn]
      norm_num
    have hcross : 0 ≤ 2 * (q ^ (1 / 4 : ℝ) * cG ^ (1 / 2 : ℝ)) *
        (q ^ (-1 / 4 : ℝ) * cG ^ (3 / 4 : ℝ)) := by positivity
    calc paraboloidLpNorm 2 (ffFourier e g) ^ 2
        ≤ Real.sqrt 2 * (M ^ 2 * (q ^ (1 / 2 : ℝ) * cG +
            q ^ (-1 / 2 : ℝ) * cG ^ (3 / 2 : ℝ))) :=
          hmain.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2))
      _ ≤ 4 * (M ^ 2 * (q ^ (1 / 2 : ℝ) * cG + q ^ (-1 / 2 : ℝ) * cG ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsqrt2_le (by positivity)
      _ ≤ 4 * M ^ 2 * ((q ^ (1 / 4 : ℝ) * cG ^ (1 / 2 : ℝ)) ^ 2 +
            2 * (q ^ (1 / 4 : ℝ) * cG ^ (1 / 2 : ℝ)) *
              (q ^ (-1 / 4 : ℝ) * cG ^ (3 / 4 : ℝ)) +
            (q ^ (-1 / 4 : ℝ) * cG ^ (3 / 4 : ℝ)) ^ 2) := by
          rw [← h2, ← h3]
          nlinarith [sq_nonneg M]
      _ = (2 * M * (q ^ (1 / 4 : ℝ) * cG ^ (1 / 2 : ℝ) +
            q ^ (-1 / 4 : ℝ) * cG ^ (3 / 4 : ℝ))) ^ 2 := by ring
  nlinarith [paraboloidLpNorm_nonneg 2 (ffFourier e g),
    show 0 ≤ 2 * M * (q ^ (1 / 4 : ℝ) * cG ^ (1 / 2 : ℝ) +
      q ^ (-1 / 4 : ℝ) * cG ^ (3 / 4 : ℝ)) by positivity]

end NullRestriction

/-! ### 3. Concrete Two-Point Example over `ZMod 3` -/

section Examples

private theorem zmod3_ringChar_ne_two_null : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

example :
    let G : Finset ((Fin 3 → ZMod 3) × ZMod 3) := {(0, 0), (fun _ ↦ 1, 1)}
    let g : (Fin 3 → ZMod 3) × ZMod 3 → ℂ := fun x ↦ if x ∈ G then 1 else 0
    paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) g) ≤
      2 * ((3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) +
        (3 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) := by
  intro G g
  have hcard : G.card = 2 := by
    refine Finset.card_pair fun h ↦ ?_
    have h0 : (0 : ZMod 3) = 1 := congrArg Prod.snd h
    exact zero_ne_one h0
  have hg : ∀ x, ‖g x‖ ≤ if x ∈ G then (1 : ℝ) else 0 := fun x ↦ by
    dsimp only [g]
    split_ifs
    · simp
    · simp
  have hb := paraboloidLpNorm_two_ffFourier_le_null_support zmod3_ringChar_ne_two_null
    (ZMod.isPrimitive_stdAddChar 3) zero_le_one hg
  rw [hcard, ZMod.card] at hb
  linarith

end Examples

end PaperLib.FiniteFieldRestriction
