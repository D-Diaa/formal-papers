module

public import PaperLib.NumberTheory.ModularForms.RogersRamanujan.ClassInvariants

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant

/-!
# Schläfli's Modular Equation of Order 25 and Class Invariant Evaluations

Proof of Schläfli's modular equation of order $25$ on the level-$2$ Siegel function
$g_{(1/2, 1/2)}(\tau)$ via the $18$-component $\mathrm{SL}_2(\mathbb{Z})$-invariant product on
`UpperHalfPlane`, its specialization along $\tau = i\sqrt{r/25}$ to Ramanujan's class invariant
$G_r$ and the singular value $(\alpha, \beta, P, Q)$ forms, the exact evaluation
$G_5 = ((1 + \sqrt{5}) / 2)^{1/4}$, and the Landen-transformed formula for $j(i\sqrt{r})$ in terms
of $\lambda^*(4r)$.

## Main declarations

* `ModularForm.siegelFunction_half_half_schlaefli_order25`: Schläfli's modular equation of order
  $25$ for $g_{(1/2, 1/2)}(\tau)$ and $g_{(1/2, 1/2)}(5\tau)$ on `UpperHalfPlane`.
* `Real.ramanujanG_schlaefli_order25`: Schläfli's modular equation of order $25$ in class-invariant
  form $(G_r / G_{r/25})^3 + (G_{r/25} / G_r)^3 = 2 (G_r^2 G_{r/25}^2 - (G_r^2 G_{r/25}^2)^{-1})$
  for $r > 0$.
* `Real.ellipticLambdaStar_schlaefli_order25`: equivalent $(\alpha, \beta, P, Q)$ form of
  Schläfli's order-$25$ modular equation in terms of $\lambda^*(r)^2$ and $\lambda^*(r / 25)^2$.
* `Real.ramanujanG_alpha_beta_schlaefli_order25`: explicit $(\alpha, \beta, P, Q)$ form of
  Schläfli's order-$25$ modular equation with $\alpha, \beta$ defined directly from $G_r$ and
  $G_{r/25}$ for all $r > 0$.
* `Real.ramanujanG_five`: exact evaluation $G_5 = ((1 + \sqrt{5}) / 2)^{1/4}$.
* `ModularForm.j_imag_sqrt_eq_of_ellipticLambdaStar_four_mul`: Landen-transformed expression for
  $j(i\sqrt{r})$ in terms of $L = \lambda^*(4r)$ and $c = (1 / L - L)^2 / 4$.
-/

@[expose] public section

namespace ModularForm

open Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups Manifold

section SchlaefliSiegel

/-! ### Part 1: The 18-Component $\mathrm{SL}_2(\mathbb{Z})$ Orbit for Order 25 -/

/-- Primitive $12$-th root of unity $\zeta = e^{\pi i / 6}$ for level-$2$ Siegel multipliers. -/
private noncomputable def zeta12 : ℂ := cexp (π * I / 6)

private lemma zeta12_ne_zero : zeta12 ≠ 0 := Complex.exp_ne_zero _

private lemma zeta12_pow_twelve : zeta12 ^ 12 = 1 :=
  TauCeti.ModularForm.exp_pi_mul_I_div_six_pow_twelve

private lemma zeta12_pow_six : zeta12 ^ 6 = -1 := by
  rw [zeta12, ← Complex.exp_nat_mul,
    show ((6 : ℕ) : ℂ) * (π * I / 6) = π * I by push_cast; ring, exp_pi_mul_I]

private lemma zeta12_pow_three : zeta12 ^ (3 : ℤ) = I := by
  rw [zeta12, zpow_ofNat, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (π * I / 6) = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]

private lemma zeta12_zpow_neg_three : zeta12 ^ (-3 : ℤ) = -I := by
  rw [zeta12, ← Complex.exp_int_mul,
    show ((-3 : ℤ) : ℂ) * (π * I / 6) = -π / 2 * I by push_cast; ring,
    exp_neg_pi_div_two_mul_I]

private lemma zeta12_zpow_neg_two : zeta12 ^ (-2 : ℤ) = cexp (-(π * I / 3)) := by
  rw [zeta12, ← Complex.exp_int_mul]; congr 1; push_cast; ring

private lemma zeta12_zpow_eq_one {n : ℤ} (hn : n % 12 = 0) : zeta12 ^ n = 1 := by
  rw [show n = 12 * (n / 12) by omega, zpow_mul, zpow_ofNat, zeta12_pow_twelve, one_zpow]

private lemma zeta12_zpow_eq_neg_one {n : ℤ} (hn : n % 12 = 6) : zeta12 ^ n = -1 := by
  rw [show n = 12 * (n / 12) + 6 by omega, zpow_add₀ zeta12_ne_zero, zpow_mul, zpow_ofNat,
    zeta12_pow_twelve, one_zpow, one_mul, zpow_ofNat, zeta12_pow_six]

/-- Rational combination $E_s(a, b) = s ((b/a)^3 + (a/b)^3) + (ab)^2 + 16/(ab)^2 + 10$. -/
private noncomputable def schlaefliExpr (s a b : ℂ) : ℂ :=
  s * ((b / a) ^ 3 + (a / b) ^ 3) + (a * b) ^ 2 + 16 / (a * b) ^ 2 + 10

private lemma schlaefliExpr_comm (s a b : ℂ) : schlaefliExpr s a b = schlaefliExpr s b a := by
  simp only [schlaefliExpr]; ring_nf

private lemma schlaefliExpr_mul_scale {s a b εa εb σ : ℂ}
    (hprod : (εa * εb) ^ 2 = 1) (hquot : (εb / εa) ^ 3 = σ) (hσ : σ ^ 2 = 1) :
    schlaefliExpr s (εa * a) (εb * b) = schlaefliExpr (s * σ) a b := by
  have hquot_inv : (εa / εb) ^ 3 = σ := by
    have h1 : (εa / εb) ^ 3 = ((εb / εa) ^ 3)⁻¹ := by rw [← inv_pow, inv_div]
    rw [h1, hquot]; exact inv_eq_of_mul_eq_one_right (by linear_combination hσ)
  have hab : (εa * a * (εb * b)) ^ 2 = (a * b) ^ 2 := by
    calc (εa * a * (εb * b)) ^ 2 = (εa * εb) ^ 2 * (a * b) ^ 2 := by ring
      _ = (a * b) ^ 2 := by rw [hprod, one_mul]
  simp only [schlaefliExpr, mul_div_mul_comm, mul_pow, hquot, hquot_inv, hab]
  ring

/-- The triple $(g_0, g_1, g_2)$ of level-$2$ Siegel functions indexed by `Fin 3`. -/
private noncomputable def gVec (j : Fin 3) (τ : ℂ) : ℂ :=
  match j with
  | 0 => TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ
  | 1 => TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ
  | 2 => TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ

private def slotSign : Fin 3 → ℂ | 0 => -1 | 1 => -1 | 2 => 1

private noncomputable def schlaefliSlot (j : Fin 3) (z₁ z₂ : ℂ) : ℂ :=
  schlaefliExpr (slotSign j) (gVec j z₁) (gVec j z₂)

private lemma schlaefliSlot_comm (j : Fin 3) (z₁ z₂ : ℂ) :
    schlaefliSlot j z₁ z₂ = schlaefliSlot j z₂ z₁ :=
  schlaefliExpr_comm _ _ _

private lemma gVec_ne_zero (j : Fin 3) {z : ℂ} (hz : 0 < z.im) : gVec j z ≠ 0 := by
  have hp : gVec 0 z * gVec 1 z * gVec 2 z ≠ 0 := by
    change TauCeti.ModularForm.siegelFunction ![0, 1 / 2] z *
        TauCeti.ModularForm.siegelFunction ![1 / 2, 0] z *
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] z ≠ 0
    rw [TauCeti.ModularForm.siegelFunction_zero_half_mul_half_zero_mul_half_half hz]
    exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  match j with
  | 0 => exact left_ne_zero_of_mul (left_ne_zero_of_mul hp)
  | 1 => exact right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  | 2 => exact right_ne_zero_of_mul hp

private lemma differentiableOn_gVec (j : Fin 3) :
    DifferentiableOn ℂ (gVec j) upperHalfPlaneSet := by
  match j with
  | 0 | 1 | 2 => exact TauCeti.ModularForm.differentiableOn_siegelFunction _

/-! #### Monomial action of $T$ and $S$ on $(g_0, g_1, g_2)$ -/

private abbrev ActTable := Fin 3 → ℤ × Fin 3

private def actId : ActTable | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2)

private def actT : ActTable | 0 => (1, 0) | 1 => (1, 2) | 2 => (-2, 1)

private def actTInv : ActTable | 0 => (-1, 0) | 1 => (2, 2) | 2 => (-1, 1)

private def actS : ActTable | 0 => (-3, 1) | 1 => (3, 0) | 2 => (0, 2)

private def actComp (A B : ActTable) : ActTable :=
  fun j ↦ ((A j).1 + (B (A j).2).1, (B (A j).2).2)

private def actTPow : ℕ → ActTable | 0 => actId | k + 1 => actComp actT (actTPow k)

private def actTInvPow : ℕ → ActTable | 0 => actId | k + 1 => actComp actTInv (actTInvPow k)

private def GVecRel (A : ActTable) (z w : ℂ) : Prop :=
  ∀ j : Fin 3, gVec j z = zeta12 ^ (A j).1 * gVec (A j).2 w

private lemma gVecRel_refl (w : ℂ) : GVecRel actId w w := fun j ↦ by
  match j with | 0 | 1 | 2 => simp [actId]

private lemma gVecRel_congr_left {A : ActTable} {z w : ℂ} (z' : ℂ) (h : GVecRel A z w)
    (hz : z' = z) : GVecRel A z' w := hz ▸ h

private lemma gVec_add_one (j : Fin 3) (z : ℂ) :
    gVec j (z + 1) = zeta12 ^ (actT j).1 * gVec (actT j).2 z := by
  match j with
  | 0 =>
    simpa [gVec, actT, zeta12] using TauCeti.ModularForm.siegelFunction_zero_half_apply_add_one z
  | 1 =>
    simpa [gVec, actT, zeta12] using TauCeti.ModularForm.siegelFunction_half_zero_apply_add_one z
  | 2 =>
    dsimp only [gVec, actT]
    rw [zeta12_zpow_neg_two]
    exact TauCeti.ModularForm.siegelFunction_half_half_apply_add_one z

private lemma gVec_sub_one (j : Fin 3) (z : ℂ) :
    gVec j (z - 1) = zeta12 ^ (actTInv j).1 * gVec (actTInv j).2 z := by
  have hz : z = (z - 1) + 1 := by ring
  match j with
  | 0 =>
    have h := gVec_add_one 0 (z - 1); rw [← hz] at h
    dsimp only [actT, actTInv] at h ⊢
    rw [h, zpow_neg, zpow_one, inv_mul_cancel_left₀ zeta12_ne_zero]
  | 1 =>
    have h := gVec_add_one 2 (z - 1); rw [← hz] at h
    dsimp only [actT, actTInv] at h ⊢
    rw [h, ← mul_assoc, ← zpow_add₀ zeta12_ne_zero]; norm_num
  | 2 =>
    have h := gVec_add_one 1 (z - 1); rw [← hz] at h
    dsimp only [actT, actTInv] at h ⊢
    rw [h, zpow_neg, zpow_one, inv_mul_cancel_left₀ zeta12_ne_zero]

private lemma gVec_neg_one_div (j : Fin 3) {z : ℂ} (hz : 0 < z.im) :
    gVec j (-1 / z) = zeta12 ^ (actS j).1 * gVec (actS j).2 z := by
  match j with
  | 0 =>
    dsimp only [gVec, actS]; rw [zeta12_zpow_neg_three]
    exact TauCeti.ModularForm.siegelFunction_zero_half_apply_neg_one_div hz
  | 1 =>
    dsimp only [gVec, actS]; rw [zeta12_pow_three]
    exact TauCeti.ModularForm.siegelFunction_half_zero_apply_neg_one_div hz
  | 2 =>
    simpa [gVec, actS] using TauCeti.ModularForm.siegelFunction_half_half_apply_neg_one_div hz

private lemma gVecRel_add_nat {A : ActTable} {z w : ℂ} (k : ℕ) (h : GVecRel A z w) :
    GVecRel (actComp (actTPow k) A) (z + k) w := by
  induction k generalizing A z with
  | zero =>
    intro j; rw [Nat.cast_zero, add_zero]; have hj := h j
    match j with | 0 | 1 | 2 => simpa [actTPow, actId, actComp] using hj
  | succ k ih =>
    intro j; rw [Nat.cast_succ, ← add_assoc, gVec_add_one, ih h (actT j).2, ← mul_assoc,
      ← zpow_add₀ zeta12_ne_zero]; simp only [actTPow, actComp, add_assoc]

private lemma gVecRel_sub_nat {A : ActTable} {z w : ℂ} (k : ℕ) (h : GVecRel A z w) :
    GVecRel (actComp (actTInvPow k) A) (z - k) w := by
  induction k generalizing A z with
  | zero =>
    intro j; rw [Nat.cast_zero, sub_zero]; have hj := h j
    match j with | 0 | 1 | 2 => simpa [actTInvPow, actId, actComp] using hj
  | succ k ih =>
    intro j; rw [Nat.cast_succ, sub_add_eq_sub_sub, gVec_sub_one, ih h (actTInv j).2, ← mul_assoc,
      ← zpow_add₀ zeta12_ne_zero]; simp only [actTInvPow, actComp, add_assoc]

private lemma gVecRel_neg_one_div {A : ActTable} {z w : ℂ} (hz : 0 < z.im) (h : GVecRel A z w) :
    GVecRel (actComp actS A) (-1 / z) w := fun j ↦ by
  rw [gVec_neg_one_div j hz, h (actS j).2, ← mul_assoc, ← zpow_add₀ zeta12_ne_zero]; rfl

private lemma zeta12_mul_sq_of_mod {m₁ m₂ : ℤ} (h : (2 * (m₁ + m₂)) % 12 = 0) :
    (zeta12 ^ m₁ * zeta12 ^ m₂) ^ 2 = 1 := by
  rw [← zpow_add₀ zeta12_ne_zero, ← zpow_natCast _ 2, ← zpow_mul,
    show (m₁ + m₂) * ((2 : ℕ) : ℤ) = 2 * (m₁ + m₂) by push_cast; ring]
  exact zeta12_zpow_eq_one h

private lemma schlaefliSlot_of_gVecRel_same {A₁ A₂ : ActTable} {z₁ w₁ z₂ w₂ : ℂ}
    (h₁ : GVecRel A₁ z₁ w₁) (h₂ : GVecRel A₂ z₂ w₂) (j j' : Fin 3)
    (hj₁ : (A₁ j).2 = j') (hj₂ : (A₂ j).2 = j')
    (hprod : (2 * ((A₁ j).1 + (A₂ j).1)) % 12 = 0) (hquot : (3 * ((A₂ j).1 - (A₁ j).1)) % 12 = 0)
    (hsign : slotSign j = slotSign j') : schlaefliSlot j z₁ z₂ = schlaefliSlot j' w₁ w₂ := by
  have hq : (zeta12 ^ (A₂ j).1 / zeta12 ^ (A₁ j).1) ^ 3 = (1 : ℂ) := by
    rw [← zpow_sub₀ zeta12_ne_zero, ← zpow_natCast _ 3, ← zpow_mul,
      show ((A₂ j).1 - (A₁ j).1) * ((3 : ℕ) : ℤ) = 3 * ((A₂ j).1 - (A₁ j).1) by push_cast; ring]
    exact zeta12_zpow_eq_one hquot
  rw [schlaefliSlot, h₁ j, h₂ j, hj₁, hj₂,
    schlaefliExpr_mul_scale (zeta12_mul_sq_of_mod hprod) hq (by norm_num), mul_one, hsign,
    ← schlaefliSlot]

private lemma schlaefliSlot_of_gVecRel_flip {A₁ A₂ : ActTable} {z₁ w₁ z₂ w₂ : ℂ}
    (h₁ : GVecRel A₁ z₁ w₁) (h₂ : GVecRel A₂ z₂ w₂) (j j' : Fin 3)
    (hj₁ : (A₁ j).2 = j') (hj₂ : (A₂ j).2 = j')
    (hprod : (2 * ((A₁ j).1 + (A₂ j).1)) % 12 = 0) (hquot : (3 * ((A₂ j).1 - (A₁ j).1)) % 12 = 6)
    (hsign : slotSign j * (-1) = slotSign j') : schlaefliSlot j z₁ z₂ = schlaefliSlot j' w₁ w₂ := by
  have hq : (zeta12 ^ (A₂ j).1 / zeta12 ^ (A₁ j).1) ^ 3 = (-1 : ℂ) := by
    rw [← zpow_sub₀ zeta12_ne_zero, ← zpow_natCast _ 3, ← zpow_mul,
      show ((A₂ j).1 - (A₁ j).1) * ((3 : ℕ) : ℤ) = 3 * ((A₂ j).1 - (A₁ j).1) by push_cast; ring]
    exact zeta12_zpow_eq_neg_one hquot
  rw [schlaefliSlot, h₁ j, h₂ j, hj₁, hj₂,
    schlaefliExpr_mul_scale (zeta12_mul_sq_of_mod hprod) hq (by norm_num), hsign, ← schlaefliSlot]

/-! #### The 18 components and their permutations under $T$ and $S$ -/

private abbrev SchlaefliIdx := Fin 3 ⊕ (Fin 5 × Fin 3)

private noncomputable def schlaefliCompC : SchlaefliIdx → ℂ → ℂ
  | Sum.inl j, τ => schlaefliSlot j τ (5 * τ)
  | Sum.inr (k, j), τ => schlaefliSlot j (τ + (k.val : ℂ)) ((τ + (k.val : ℂ)) / 5)

private noncomputable def schlaefliComp (idx : SchlaefliIdx) (τ : ℍ) : ℂ :=
  schlaefliCompC idx (τ : ℂ)

private noncomputable def schlaefliPhi (τ : ℍ) : ℂ :=
  ∏ idx : SchlaefliIdx, schlaefliComp idx τ

private def swap12 : Fin 3 → Fin 3 | 0 => 0 | 1 => 2 | 2 => 1

private def swap01 : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 2

private def swap02 : Fin 3 → Fin 3 | 0 => 2 | 1 => 1 | 2 => 0

private def cycle120 : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0

private def cycle201 : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1

private def permTFun : SchlaefliIdx → SchlaefliIdx
  | Sum.inl j => Sum.inl (swap12 j)
  | Sum.inr (0, j) => Sum.inr (1, j) | Sum.inr (1, j) => Sum.inr (2, j)
  | Sum.inr (2, j) => Sum.inr (3, j) | Sum.inr (3, j) => Sum.inr (4, j)
  | Sum.inr (4, j) => Sum.inr (0, swap12 j)

private def permTInvFun : SchlaefliIdx → SchlaefliIdx
  | Sum.inl j => Sum.inl (swap12 j)
  | Sum.inr (1, j) => Sum.inr (0, j) | Sum.inr (2, j) => Sum.inr (1, j)
  | Sum.inr (3, j) => Sum.inr (2, j) | Sum.inr (4, j) => Sum.inr (3, j)
  | Sum.inr (0, j) => Sum.inr (4, swap12 j)

private def equivT : SchlaefliIdx ≃ SchlaefliIdx where
  toFun := permTFun
  invFun := permTInvFun
  left_inv := fun
    | Sum.inl j => by fin_cases j <;> rfl
    | Sum.inr (k, j) => by fin_cases k <;> fin_cases j <;> rfl
  right_inv := fun
    | Sum.inl j => by fin_cases j <;> rfl
    | Sum.inr (k, j) => by fin_cases k <;> fin_cases j <;> rfl

private lemma equivT_apply (idx : SchlaefliIdx) : equivT idx = permTFun idx := rfl

private def permSFun : SchlaefliIdx → SchlaefliIdx
  | Sum.inl j => Sum.inr (0, swap01 j) | Sum.inr (0, j) => Sum.inl (swap01 j)
  | Sum.inr (1, j) => Sum.inr (4, cycle120 j) | Sum.inr (2, j) => Sum.inr (2, swap01 j)
  | Sum.inr (3, j) => Sum.inr (3, swap02 j) | Sum.inr (4, j) => Sum.inr (1, cycle201 j)

private def equivS : SchlaefliIdx ≃ SchlaefliIdx where
  toFun := permSFun
  invFun := permSFun
  left_inv := fun
    | Sum.inl j => by fin_cases j <;> rfl
    | Sum.inr (k, j) => by fin_cases k <;> fin_cases j <;> rfl
  right_inv := fun
    | Sum.inl j => by fin_cases j <;> rfl
    | Sum.inr (k, j) => by fin_cases k <;> fin_cases j <;> rfl

private lemma equivS_apply (idx : SchlaefliIdx) : equivS idx = permSFun idx := rfl

private lemma schlaefliComp_T_smul (idx : SchlaefliIdx) (τ : ℍ) :
    schlaefliComp idx (ModularGroup.T • τ) = schlaefliComp (equivT idx) τ := by
  have hcoe : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := ModularGroup.coe_T_smul τ
  rcases idx with j | ⟨k, j⟩
  · rw [equivT_apply, permTFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
    have h₁ := gVecRel_congr_left ((τ : ℂ) + 1)
      (gVecRel_add_nat 1 (gVecRel_refl (τ : ℂ))) (by push_cast; ring)
    have h₂ := gVecRel_congr_left (5 * ((τ : ℂ) + 1))
      (gVecRel_add_nat 5 (gVecRel_refl (5 * (τ : ℂ)))) (by push_cast; ring)
    match j with
    | 0 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 0 0 rfl rfl rfl rfl rfl
    | 1 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 1 2 rfl rfl rfl rfl (by norm_num [slotSign])
    | 2 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 2 1 rfl rfl rfl rfl (by norm_num [slotSign])
  · match k with
    | 0 =>
      rw [equivT_apply, permTFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
      congr 1 <;> norm_num
    | 1 | 2 | 3 =>
      rw [equivT_apply, permTFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
      congr 1 <;> (norm_num; ring)
    | 4 =>
      rw [equivT_apply, permTFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
      have h₁ := gVecRel_congr_left ((τ : ℂ) + 1 + (((4 : Fin 5).val : ℕ) : ℂ))
        (gVecRel_add_nat 5 (gVecRel_refl ((τ : ℂ) + (((0 : Fin 5).val : ℕ) : ℂ))))
        (by norm_num; ring)
      have h₂ := gVecRel_congr_left (((τ : ℂ) + 1 + (((4 : Fin 5).val : ℕ) : ℂ)) / 5)
        (gVecRel_add_nat 1 (gVecRel_refl (((τ : ℂ) + (((0 : Fin 5).val : ℕ) : ℂ)) / 5)))
        (by norm_num; ring)
      match j with
      | 0 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 0 0 rfl rfl rfl rfl rfl
      | 1 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 1 2 rfl rfl rfl rfl (by norm_num [slotSign])
      | 2 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 2 1 rfl rfl rfl rfl (by norm_num [slotSign])

private lemma ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := fun h ↦ by simp [h] at hz

private lemma im_add_nat_div_five_pos (τ : ℍ) (n : ℕ) : 0 < (((τ : ℂ) + n) / 5).im := by
  have him : (((τ : ℂ) + n) / 5).im = τ.im / 5 := by simp [div_eq_mul_inv]
  rw [him]; exact div_pos τ.im_pos (by norm_num)

private lemma schlaefliComp_S_inl (j : Fin 3) (τ : ℍ) :
    schlaefliComp (Sum.inl j) (ModularGroup.S • τ) = schlaefliComp (equivS (Sum.inl j)) τ := by
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := ModularGroup.coe_S_smul τ
  rw [equivS_apply, permSFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
  have hτ0_im : 0 < ((τ : ℂ) + (((0 : Fin 5).val : ℕ) : ℂ)).im := by norm_num; exact τ.im_pos
  have h₁ := gVecRel_congr_left (-1 / (τ : ℂ))
    (gVecRel_neg_one_div hτ0_im (gVecRel_refl ((τ : ℂ) + (((0 : Fin 5).val : ℕ) : ℂ))))
    (by norm_num)
  have h₂ := gVecRel_congr_left (5 * (-1 / (τ : ℂ)))
    (gVecRel_neg_one_div (im_add_nat_div_five_pos τ (0 : Fin 5).val)
      (gVecRel_refl (((τ : ℂ) + (((0 : Fin 5).val : ℕ) : ℂ)) / 5)))
    (by norm_num; field_simp [τ.ne_zero])
  match j with
  | 0 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 0 1 rfl rfl rfl rfl rfl
  | 1 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 1 0 rfl rfl rfl rfl rfl
  | 2 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 2 2 rfl rfl rfl rfl rfl

private lemma schlaefliComp_S_inr_one (j : Fin 3) (τ : ℍ) :
    schlaefliComp (Sum.inr (1, j)) (ModularGroup.S • τ) =
      schlaefliComp (equivS (Sum.inr (1, j))) τ := by
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := ModularGroup.coe_S_smul τ
  rw [equivS_apply, permSFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
  set w₁ : ℂ := (τ : ℂ) + (((4 : Fin 5).val : ℕ) : ℂ)
  set w₂ : ℂ := ((τ : ℂ) + (((4 : Fin 5).val : ℕ) : ℂ)) / 5
  have hw₁_sub : w₁ - (4 : ℕ) = (τ : ℂ) := by dsimp only [w₁]; norm_num
  have h₁ := gVecRel_congr_left (-1 / (τ : ℂ) + (((1 : Fin 5).val : ℕ) : ℂ))
    (gVecRel_add_nat 1 (gVecRel_neg_one_div (by rw [hw₁_sub]; exact τ.im_pos)
      (gVecRel_sub_nat 4 (gVecRel_refl w₁)))) (by rw [hw₁_sub]; norm_num)
  set u₁ : ℂ := w₂ - (1 : ℕ)
  have hu₁ : 0 < u₁.im := by simpa [u₁, w₂] using im_add_nat_div_five_pos τ (4 : Fin 5).val
  set u₂ : ℂ := -1 / u₁; have hu₂ : 0 < u₂.im := TauCeti.im_neg_one_div_pos hu₁
  set u₃ : ℂ := u₂ - (5 : ℕ); have hu₃ : 0 < u₃.im := by simpa [u₃] using hu₂
  have h₂_raw := gVecRel_neg_one_div hu₃
    (gVecRel_sub_nat 5 (gVecRel_neg_one_div hu₁ (gVecRel_sub_nat 1 (gVecRel_refl w₂))))
  have heq₂ : (-1 / (τ : ℂ) + (((1 : Fin 5).val : ℕ) : ℂ)) / 5 = -1 / u₃ := by
    have hu₁_eq : u₁ = ((τ : ℂ) - 1) / 5 := by dsimp only [u₁, w₂]; norm_num; ring
    have hτ1 : (τ : ℂ) - 1 ≠ 0 := fun h ↦ by
      have := ne_zero_of_im_pos hu₁; rw [hu₁_eq, h, zero_div] at this; exact this rfl
    have hu₂_eq : u₂ = -5 / ((τ : ℂ) - 1) := by dsimp only [u₂]; rw [hu₁_eq]; field_simp [hτ1]
    have hu₃_eq : u₃ = -5 * (τ : ℂ) / ((τ : ℂ) - 1) := by
      dsimp only [u₃]; rw [hu₂_eq]; push_cast; rw [div_sub' hτ1]; ring
    rw [hu₃_eq]; norm_num; field_simp [τ.ne_zero, hτ1]; ring
  have h₂ := gVecRel_congr_left _ h₂_raw heq₂
  match j with
  | 0 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 0 1 rfl rfl rfl rfl rfl
  | 1 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 1 2 rfl rfl rfl rfl (by norm_num [slotSign])
  | 2 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 2 0 rfl rfl rfl rfl (by norm_num [slotSign])

private lemma schlaefliComp_S_inr_two (j : Fin 3) (τ : ℍ) :
    schlaefliComp (Sum.inr (2, j)) (ModularGroup.S • τ) =
      schlaefliComp (equivS (Sum.inr (2, j))) τ := by
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := ModularGroup.coe_S_smul τ
  rw [equivS_apply, permSFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
  set w₁ : ℂ := (τ : ℂ) + (((2 : Fin 5).val : ℕ) : ℂ)
  set w₂ : ℂ := ((τ : ℂ) + (((2 : Fin 5).val : ℕ) : ℂ)) / 5
  have hw₁_sub : w₁ - (2 : ℕ) = (τ : ℂ) := by dsimp only [w₁]; norm_num
  have h₁ := gVecRel_congr_left (-1 / (τ : ℂ) + (((2 : Fin 5).val : ℕ) : ℂ))
    (gVecRel_add_nat 2 (gVecRel_neg_one_div (by rw [hw₁_sub]; exact τ.im_pos)
      (gVecRel_sub_nat 2 (gVecRel_refl w₁)))) (by rw [hw₁_sub]; norm_num)
  have hw₂ : 0 < w₂.im := im_add_nat_div_five_pos τ (2 : Fin 5).val
  set u₁ : ℂ := -1 / w₂; have hu₁ : 0 < u₁.im := TauCeti.im_neg_one_div_pos hw₂
  set u₂ : ℂ := u₁ + (2 : ℕ); have hu₂ : 0 < u₂.im := by simpa [u₂] using hu₁
  set u₃ : ℂ := -1 / u₂; have hu₃ : 0 < u₃.im := TauCeti.im_neg_one_div_pos hu₂
  set u₄ : ℂ := u₃ - (2 : ℕ); have hu₄ : 0 < u₄.im := by simpa [u₄] using hu₃
  have h₂_raw := gVecRel_neg_one_div hu₄ (gVecRel_sub_nat 2
    (gVecRel_neg_one_div hu₂ (gVecRel_add_nat 2 (gVecRel_neg_one_div hw₂ (gVecRel_refl w₂)))))
  have heq₂ : (-1 / (τ : ℂ) + (((2 : Fin 5).val : ℕ) : ℂ)) / 5 = -1 / u₄ := by
    have hw₂_eq : w₂ = ((τ : ℂ) + 2) / 5 := by dsimp only [w₂]; norm_num
    have hτ2 : (τ : ℂ) + 2 ≠ 0 := fun h ↦ by
      have := ne_zero_of_im_pos hw₂; rw [hw₂_eq, h, zero_div] at this; exact this rfl
    have hu₁_eq : u₁ = -5 / ((τ : ℂ) + 2) := by dsimp only [u₁]; rw [hw₂_eq]; field_simp [hτ2]
    have hu₂_eq : u₂ = (2 * (τ : ℂ) - 1) / ((τ : ℂ) + 2) := by
      dsimp only [u₂]; rw [hu₁_eq]; push_cast; rw [div_add' _ _ _ hτ2]; ring
    have h2τ1 : 2 * (τ : ℂ) - 1 ≠ 0 := fun h ↦ by
      have := ne_zero_of_im_pos hu₂; rw [hu₂_eq, h, zero_div] at this; exact this rfl
    have hu₃_eq : u₃ = (-(τ : ℂ) - 2) / (2 * (τ : ℂ) - 1) := by
      dsimp only [u₃]; rw [hu₂_eq]; field_simp [hτ2, h2τ1]; ring
    have hu₄_eq : u₄ = -5 * (τ : ℂ) / (2 * (τ : ℂ) - 1) := by
      dsimp only [u₄]; rw [hu₃_eq]; push_cast; rw [div_sub' h2τ1]; ring
    rw [hu₄_eq]; norm_num; field_simp [τ.ne_zero, h2τ1]; ring
  have h₂ := gVecRel_congr_left _ h₂_raw heq₂
  match j with
  | 0 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 0 1 rfl rfl rfl rfl rfl
  | 1 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 1 0 rfl rfl rfl rfl rfl
  | 2 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 2 2 rfl rfl rfl rfl rfl

private lemma schlaefliComp_S_inr_three (j : Fin 3) (τ : ℍ) :
    schlaefliComp (Sum.inr (3, j)) (ModularGroup.S • τ) =
      schlaefliComp (equivS (Sum.inr (3, j))) τ := by
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := ModularGroup.coe_S_smul τ
  rw [equivS_apply, permSFun]; simp only [schlaefliComp, schlaefliCompC, hcoe]
  set w₁ : ℂ := (τ : ℂ) + (((3 : Fin 5).val : ℕ) : ℂ)
  set w₂ : ℂ := ((τ : ℂ) + (((3 : Fin 5).val : ℕ) : ℂ)) / 5
  have hw₁_sub : w₁ - (3 : ℕ) = (τ : ℂ) := by dsimp only [w₁]; norm_num
  have h₁ := gVecRel_congr_left (-1 / (τ : ℂ) + (((3 : Fin 5).val : ℕ) : ℂ))
    (gVecRel_add_nat 3 (gVecRel_neg_one_div (by rw [hw₁_sub]; exact τ.im_pos)
      (gVecRel_sub_nat 3 (gVecRel_refl w₁)))) (by rw [hw₁_sub]; norm_num)
  set u₁ : ℂ := w₂ - (1 : ℕ)
  have hu₁ : 0 < u₁.im := by simpa [u₁, w₂] using im_add_nat_div_five_pos τ (3 : Fin 5).val
  set u₂ : ℂ := -1 / u₁; have hu₂ : 0 < u₂.im := TauCeti.im_neg_one_div_pos hu₁
  set u₃ : ℂ := u₂ - (3 : ℕ); have hu₃ : 0 < u₃.im := by simpa [u₃] using hu₂
  set u₄ : ℂ := -1 / u₃; have hu₄ : 0 < u₄.im := TauCeti.im_neg_one_div_pos hu₃
  set u₅ : ℂ := u₄ - (2 : ℕ); have hu₅ : 0 < u₅.im := by simpa [u₅] using hu₄
  have h₂_raw := gVecRel_neg_one_div hu₅ (gVecRel_sub_nat 2 (gVecRel_neg_one_div hu₃
    (gVecRel_sub_nat 3 (gVecRel_neg_one_div hu₁ (gVecRel_sub_nat 1 (gVecRel_refl w₂))))))
  have heq₂ : (-1 / (τ : ℂ) + (((3 : Fin 5).val : ℕ) : ℂ)) / 5 = -1 / u₅ := by
    have hu₁_eq : u₁ = ((τ : ℂ) - 2) / 5 := by dsimp only [u₁, w₂]; norm_num; ring
    have hτ2 : (τ : ℂ) - 2 ≠ 0 := fun h ↦ by
      have := ne_zero_of_im_pos hu₁; rw [hu₁_eq, h, zero_div] at this; exact this rfl
    have hu₂_eq : u₂ = -5 / ((τ : ℂ) - 2) := by dsimp only [u₂]; rw [hu₁_eq]; field_simp [hτ2]
    have hu₃_eq : u₃ = (1 - 3 * (τ : ℂ)) / ((τ : ℂ) - 2) := by
      dsimp only [u₃]; rw [hu₂_eq]; push_cast; rw [div_sub' hτ2]; ring
    have h3τ1 : 1 - 3 * (τ : ℂ) ≠ 0 := fun h ↦ by
      have := ne_zero_of_im_pos hu₃; rw [hu₃_eq, h, zero_div] at this; exact this rfl
    have hu₄_eq : u₄ = (2 - (τ : ℂ)) / (1 - 3 * (τ : ℂ)) := by
      dsimp only [u₄]; rw [hu₃_eq]; field_simp [hτ2, h3τ1]; ring
    have hu₅_eq : u₅ = 5 * (τ : ℂ) / (1 - 3 * (τ : ℂ)) := by
      dsimp only [u₅]; rw [hu₄_eq]; push_cast; rw [div_sub' h3τ1]; ring
    rw [hu₅_eq]; norm_num; field_simp [τ.ne_zero, h3τ1]; ring
  have h₂ := gVecRel_congr_left _ h₂_raw heq₂
  match j with
  | 0 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 0 2 rfl rfl rfl rfl (by norm_num [slotSign])
  | 1 => exact schlaefliSlot_of_gVecRel_same h₁ h₂ 1 1 rfl rfl rfl rfl rfl
  | 2 => exact schlaefliSlot_of_gVecRel_flip h₁ h₂ 2 0 rfl rfl rfl rfl (by norm_num [slotSign])

private lemma schlaefliComp_S_smul (idx : SchlaefliIdx) (τ : ℍ) :
    schlaefliComp idx (ModularGroup.S • τ) = schlaefliComp (equivS idx) τ := by
  rcases idx with j | ⟨k, j⟩
  · exact schlaefliComp_S_inl j τ
  · match k with
    | 0 =>
      have h := (schlaefliComp_S_inl (swap01 j) (ModularGroup.S • τ)).symm
      rw [ModularGroup.S_smul_S_smul] at h
      match j with | 0 | 1 | 2 => exact h
    | 1 => exact schlaefliComp_S_inr_one j τ
    | 2 => exact schlaefliComp_S_inr_two j τ
    | 3 => exact schlaefliComp_S_inr_three j τ
    | 4 =>
      have h := (schlaefliComp_S_inr_one (cycle201 j) (ModularGroup.S • τ)).symm
      rw [ModularGroup.S_smul_S_smul] at h
      match j with | 0 | 1 | 2 => exact h

private lemma schlaefliPhi_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    schlaefliPhi (γ • τ) = schlaefliPhi τ :=
  TauCeti.Matrix.SpecialLinearGroup.apply_smul_eq_of_S_smul_of_T_smul
    (f := schlaefliPhi)
    (fun z ↦ by
      simp only [schlaefliPhi, schlaefliComp_S_smul]
      exact Equiv.prod_comp equivS (fun idx ↦ schlaefliComp idx z))
    (fun z ↦ by
      simp only [schlaefliPhi, schlaefliComp_T_smul]
      exact Equiv.prod_comp equivT (fun idx ↦ schlaefliComp idx z))
    γ τ

/-! #### Holomorphy and cusp vanishing at $i\infty$ -/

private lemma differentiableOn_schlaefliSlot_five (j : Fin 3) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ schlaefliSlot j τ (5 * τ)) upperHalfPlaneSet := by
  have h5 : DifferentiableOn ℂ (fun τ : ℂ ↦ 5 * τ) upperHalfPlaneSet := by fun_prop
  have hm5 : Set.MapsTo (fun τ : ℂ ↦ 5 * τ) upperHalfPlaneSet upperHalfPlaneSet := fun z hz ↦ by
    simp only [upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
    have him : (5 * z).im = 5 * z.im := by simp
    rw [him]; linarith
  have ha := differentiableOn_gVec j
  have hb := (differentiableOn_gVec j).comp h5 hm5
  have hne_a : ∀ z ∈ upperHalfPlaneSet, gVec j z ≠ 0 := fun z hz ↦ gVec_ne_zero j hz
  have hne_b : ∀ z ∈ upperHalfPlaneSet, gVec j (5 * z) ≠ 0 := fun z hz ↦ gVec_ne_zero j (hm5 hz)
  have hne_ab2 : ∀ z ∈ upperHalfPlaneSet, (gVec j z * gVec j (5 * z)) ^ 2 ≠ 0 :=
    fun z hz ↦ pow_ne_zero 2 (mul_ne_zero (hne_a z hz) (hne_b z hz))
  simp only [schlaefliSlot, schlaefliExpr]
  exact (((((hb.div ha hne_a).pow 3).add ((ha.div hb hne_b).pow 3)).const_mul _).add
    ((ha.mul hb).pow 2)).add ((differentiableOn_const (16 : ℂ)).div ((ha.mul hb).pow 2) hne_ab2)
    |>.add (differentiableOn_const (10 : ℂ))

private lemma mdifferentiable_schlaefliComp (idx : SchlaefliIdx) : MDiff (schlaefliComp idx) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := schlaefliCompC idx) ?_ fun z hz ↦ by
    simp [schlaefliComp, Function.comp_apply, ofComplex_apply_of_im_pos hz]
  rcases idx with j | ⟨k, j⟩
  · exact differentiableOn_schlaefliSlot_five j
  · have haff : DifferentiableOn ℂ (fun τ : ℂ ↦ (τ + (k.val : ℂ)) / 5) upperHalfPlaneSet := by
      fun_prop
    have hm : Set.MapsTo (fun τ : ℂ ↦ (τ + (k.val : ℂ)) / 5)
        upperHalfPlaneSet upperHalfPlaneSet := fun z hz ↦ by
      simp only [upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
      have him : ((z + (k.val : ℂ)) / 5).im = z.im / 5 := by simp [div_eq_mul_inv]
      rw [him]; exact div_pos hz (by norm_num)
    refine ((differentiableOn_schlaefliSlot_five j).comp haff hm).congr fun z _ ↦ ?_
    simp only [Function.comp_apply, schlaefliCompC]
    rw [schlaefliSlot_comm j (z + (k.val : ℂ)) ((z + (k.val : ℂ)) / 5)]
    congr 1; ring

private lemma mdifferentiable_schlaefliPhi : MDiff schlaefliPhi := by
  have h : ∀ s : Finset SchlaefliIdx, MDiff (fun τ : ℍ ↦ ∏ idx ∈ s, schlaefliComp idx τ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact mdifferentiable_const
    | cons a s has ih =>
      simp_rw [Finset.prod_cons has]
      exact (mdifferentiable_schlaefliComp a).mul ih
  exact h Finset.univ

private noncomputable def oddProd (z : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - z ^ (2 * n + 1))

private noncomputable def cuspF1 (z : ℂ) : ℂ :=
  oddProd (z ^ 5) ^ 6 / oddProd z ^ 6

private noncomputable def cuspF2 (z : ℂ) : ℂ :=
  oddProd z ^ 4 * oddProd (z ^ 5) ^ 4

private noncomputable def cuspCombo (z : ℂ) : ℂ :=
  -(z⁻¹ * cuspF1 z + z * (cuspF1 z)⁻¹) + z⁻¹ * cuspF2 z + 16 * z * (cuspF2 z)⁻¹ + 10

private lemma oddProd_zero : oddProd 0 = 1 := by simp [oddProd]

private lemma hasDerivAt_oddProd_zero : HasDerivAt oddProd (-1) 0 :=
  TauCeti.hasDerivAt_tprod_one_sub_pow_odd

private lemma hasDerivAt_oddProd_pow_five_zero :
    HasDerivAt (fun z : ℂ ↦ oddProd (z ^ 5)) 0 0 := by
  let p5 : ℂ → ℂ := fun z ↦ z ^ 5
  have hp5 : HasDerivAt p5 0 0 := by simpa [p5] using (hasDerivAt_id (0 : ℂ)).fun_pow 5
  have hp50 : p5 0 = 0 := by simp [p5]
  have hc : HasDerivAt oddProd (-1) (p5 0) := hp50.symm ▸ hasDerivAt_oddProd_zero
  have hcomp := HasDerivAt.comp (0 : ℂ) hc hp5
  rwa [mul_zero] at hcomp

private lemma hasDerivAt_cuspF1_zero : HasDerivAt cuspF1 6 0 := by
  have hnum : HasDerivAt (fun z : ℂ ↦ oddProd (z ^ 5) ^ 6) 0 0 := by
    simpa [oddProd_zero] using hasDerivAt_oddProd_pow_five_zero.fun_pow 6
  have hden : HasDerivAt (fun z : ℂ ↦ oddProd z ^ 6) (-6) 0 := by
    simpa [oddProd_zero] using hasDerivAt_oddProd_zero.fun_pow 6
  have hden0 : oddProd (0 : ℂ) ^ 6 ≠ 0 := by simp [oddProd_zero]
  have hd := hnum.fun_div hden hden0
  have hval : ((0 : ℂ) * oddProd (0 : ℂ) ^ 6 - oddProd ((0 : ℂ) ^ 5) ^ 6 * (-6)) /
      (oddProd (0 : ℂ) ^ 6) ^ 2 = 6 := by
    rw [zero_pow (by decide), oddProd_zero]; norm_num
  rwa [hval] at hd

private lemma hasDerivAt_cuspF2_zero : HasDerivAt cuspF2 (-4) 0 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ oddProd z ^ 4) (-4) 0 := by
    simpa [oddProd_zero] using hasDerivAt_oddProd_zero.fun_pow 4
  have h2 : HasDerivAt (fun z : ℂ ↦ oddProd (z ^ 5) ^ 4) 0 0 := by
    simpa [oddProd_zero] using hasDerivAt_oddProd_pow_five_zero.fun_pow 4
  have hm := h1.fun_mul h2
  have hval : (-4 : ℂ) * oddProd ((0 : ℂ) ^ 5) ^ 4 + oddProd (0 : ℂ) ^ 4 * 0 = -4 := by
    rw [zero_pow (by decide), oddProd_zero]; ring
  rwa [hval] at hm

private lemma tendsto_cuspCombo_zero : Tendsto cuspCombo (𝓝[≠] 0) (𝓝 0) := by
  have hf1_0 : cuspF1 0 = 1 := by simp [cuspF1, oddProd_zero]
  have hf2_0 : cuspF2 0 = 1 := by simp [cuspF2, oddProd_zero]
  have hsl1 : Tendsto (fun z : ℂ ↦ z⁻¹ * (cuspF1 z - 1)) (𝓝[≠] 0) (𝓝 6) := by
    simpa [hf1_0, slope_def_field, div_eq_inv_mul] using hasDerivAt_cuspF1_zero.tendsto_slope_zero
  have hsl2 : Tendsto (fun z : ℂ ↦ z⁻¹ * (cuspF2 z - 1)) (𝓝[≠] 0) (𝓝 (-4)) := by
    simpa [hf2_0, slope_def_field, div_eq_inv_mul] using hasDerivAt_cuspF2_zero.tendsto_slope_zero
  have hz : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hcont1 : Tendsto cuspF1 (𝓝[≠] 0) (𝓝 1) :=
    hf1_0 ▸ hasDerivAt_cuspF1_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcont2 : Tendsto cuspF2 (𝓝[≠] 0) (𝓝 1) :=
    hf2_0 ▸ hasDerivAt_cuspF2_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrem1 : Tendsto (fun z : ℂ ↦ z * (cuspF1 z)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hz.mul (hcont1.inv₀ one_ne_zero)
  have hrem2 : Tendsto (fun z : ℂ ↦ 16 * z * (cuspF2 z)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hz.const_mul 16).mul (hcont2.inv₀ one_ne_zero)
  have hsum := (((hsl1.add hrem1).neg.add hsl2).add hrem2).add_const (10 : ℂ)
  norm_num at hsum
  exact hsum.congr fun z ↦ by dsimp only [cuspCombo]; ring

private lemma schlaefliSlot_zero_eq_cuspCombo {τ : ℂ} (hτ : 0 < τ.im) :
    schlaefliSlot 0 τ (5 * τ) = cuspCombo (Function.Periodic.qParam 1 τ) := by
  have h5τ : 0 < (5 * τ).im := by simp [hτ]
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hq_eq : q = cexp (2 * π * I * τ) := by simp [q, Function.Periodic.qParam]
  have hq5_eq : cexp (2 * π * I * (5 * τ)) = q ^ 5 := by
    rw [hq_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hqn : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hτ
  have hq5n : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hqn (by decide)
  set P₁ : ℂ := oddProd q; set P₅ : ℂ := oddProd (q ^ 5)
  have hp1_ne : P₁ ≠ 0 := TauCeti.tprod_one_sub_pow_odd_ne_zero hqn
  have hp5_ne : P₅ ≠ 0 := TauCeti.tprod_one_sub_pow_odd_ne_zero hq5n
  have hprod1 : ∏' n : ℕ, (1 + q ^ (n + 1)) = P₁⁻¹ :=
    eq_inv_of_mul_eq_one_left (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hqn)
  have hprod5 : ∏' n : ℕ, (1 + (q ^ 5) ^ (n + 1)) = P₅⁻¹ :=
    eq_inv_of_mul_eq_one_left (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq5n)
  set e : ℂ := cexp (π * I * τ / 6); have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hexp_b : cexp (π * I * (5 * τ) / 6) = e ^ 5 := by
    dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp12 : q = e ^ 12 := by
    dsimp only [e]; rw [hq_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hg_a : gVec 0 τ = 2 * I * e * P₁⁻¹ ^ 2 := by
    change TauCeti.ModularForm.siegelFunction ![0, 1 / 2] τ = _
    rw [TauCeti.ModularForm.siegelFunction_zero_half hτ, ← hq_eq, hprod1]
  have hg_b : gVec 0 (5 * τ) = 2 * I * e ^ 5 * P₅⁻¹ ^ 2 := by
    change TauCeti.ModularForm.siegelFunction ![0, 1 / 2] (5 * τ) = _
    rw [TauCeti.ModularForm.siegelFunction_zero_half h5τ, hq5_eq, hprod5, hexp_b]
  have hab2 : (gVec 0 τ * gVec 0 (5 * τ)) ^ 2 = 16 * e ^ 12 * (P₁ ^ 4 * P₅ ^ 4)⁻¹ := by
    rw [hg_a, hg_b]
    calc (2 * I * e * P₁⁻¹ ^ 2 * (2 * I * e ^ 5 * P₅⁻¹ ^ 2)) ^ 2
        = 16 * I ^ 4 * e ^ 12 * (P₁⁻¹ ^ 4 * P₅⁻¹ ^ 4) := by ring
      _ = 16 * e ^ 12 * (P₁ ^ 4 * P₅ ^ 4)⁻¹ := by
          rw [I_pow_four, mul_one]; field_simp [hp1_ne, hp5_ne]
  have hba3 : (gVec 0 (5 * τ) / gVec 0 τ) ^ 3 = e ^ 12 * (P₅ ^ 6 / P₁ ^ 6)⁻¹ := by
    rw [hg_a, hg_b]; field_simp [he0, hp1_ne, hp5_ne, I_ne_zero]
  have hab3 : (gVec 0 τ / gVec 0 (5 * τ)) ^ 3 = (e ^ 12)⁻¹ * (P₅ ^ 6 / P₁ ^ 6) := by
    rw [hg_a, hg_b]; field_simp [he0, hp1_ne, hp5_ne, I_ne_zero]
  rw [schlaefliSlot, slotSign, schlaefliExpr, cuspCombo, cuspF1, cuspF2,
    show oddProd q = P₁ from rfl, show oddProd (q ^ 5) = P₅ from rfl, hexp12, hab2, hba3, hab3]
  field_simp [he0, hp1_ne, hp5_ne]; ring

private lemma schlaefliSlot_one_eq_cuspCombo {τ : ℂ} (hτ : 0 < τ.im) :
    schlaefliSlot 1 τ (5 * τ) = cuspCombo (Function.Periodic.qParam 2 τ) := by
  have h5τ : 0 < (5 * τ).im := by simp [hτ]
  set s : ℂ := Function.Periodic.qParam 2 τ
  have hs_eq : s = cexp (π * I * τ) := by
    dsimp only [s, Function.Periodic.qParam]; congr 1; push_cast; ring
  have hs5_eq : cexp (π * I * (5 * τ)) = s ^ 5 := by
    rw [hs_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsn : ‖s‖ < 1 := Function.Periodic.norm_qParam_lt_one two_pos hτ
  have hs5n : ‖s ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hsn (by decide)
  set P₁ : ℂ := oddProd s; set P₅ : ℂ := oddProd (s ^ 5)
  have hp1_ne : P₁ ≠ 0 := TauCeti.tprod_one_sub_pow_odd_ne_zero hsn
  have hp5_ne : P₅ ≠ 0 := TauCeti.tprod_one_sub_pow_odd_ne_zero hs5n
  set e : ℂ := cexp (-(π * I * τ / 12)); have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hexp_b : cexp (-(π * I * (5 * τ) / 12)) = e ^ 5 := by
    dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hs_e : e ^ 12 = s⁻¹ := by
    dsimp only [e]; rw [hs_eq, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hs_inv : s = (e ^ 12)⁻¹ := by rw [hs_e, inv_inv]
  have hg_a : gVec 1 τ = -e * P₁ ^ 2 := by
    change TauCeti.ModularForm.siegelFunction ![1 / 2, 0] τ = _
    rw [TauCeti.ModularForm.siegelFunction_half_zero hτ, ← hs_eq]; rfl
  have hg_b : gVec 1 (5 * τ) = -e ^ 5 * P₅ ^ 2 := by
    change TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (5 * τ) = _
    rw [TauCeti.ModularForm.siegelFunction_half_zero h5τ, hs5_eq, hexp_b]; rfl
  rw [schlaefliSlot, slotSign, schlaefliExpr, cuspCombo, cuspF1, cuspF2,
    show oddProd s = P₁ from rfl, show oddProd (s ^ 5) = P₅ from rfl, hs_inv, hg_a, hg_b]
  field_simp [he_ne, hp1_ne, hp5_ne]

private lemma schlaefliSlot_two_eq_cuspCombo {τ : ℂ} (hτ : 0 < τ.im) :
    schlaefliSlot 2 τ (5 * τ) = cuspCombo (-Function.Periodic.qParam 2 τ) := by
  have h5τ : 0 < (5 * τ).im := by simp [hτ]
  set s : ℂ := Function.Periodic.qParam 2 τ; set u : ℂ := -s
  have hs_eq : cexp (π * I * τ) = -u := by
    dsimp only [u, s, Function.Periodic.qParam]; rw [neg_neg]; congr 1; push_cast; ring
  have hs5_eq : cexp (π * I * (5 * τ)) = -(u ^ 5) := by
    have h1 : cexp (π * I * (5 * τ)) = cexp (π * I * τ) ^ 5 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1, hs_eq]; ring
  have hun : ‖u‖ < 1 := by rw [norm_neg]; exact Function.Periodic.norm_qParam_lt_one two_pos hτ
  have hu5n : ‖u ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hun (by decide)
  set P₁ : ℂ := oddProd u; set P₅ : ℂ := oddProd (u ^ 5)
  have hp1_ne : P₁ ≠ 0 := TauCeti.tprod_one_sub_pow_odd_ne_zero hun
  have hp5_ne : P₅ ≠ 0 := TauCeti.tprod_one_sub_pow_odd_ne_zero hu5n
  have hodd_eq : ∀ x : ℂ, (∏' n : ℕ, (1 + (-x) ^ (2 * n + 1))) = oddProd x := fun x ↦
    tprod_congr fun n ↦ by rw [← TauCeti.one_sub_neg_pow_odd, neg_neg]
  set e : ℂ := cexp (-(π * I * τ / 12)); have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  set w : ℂ := cexp (-(π * I / 4)); have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw4 : w ^ 4 = -1 := by
    dsimp only [w]; rw [← Complex.exp_nat_mul, ← exp_neg_pi_mul_I]; congr 1; push_cast; ring
  have hexp_b : cexp (-(π * I * (5 * τ) / 12)) = e ^ 5 := by
    dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu_e : e ^ 12 = -u⁻¹ := by
    dsimp only [e]
    have h12 : cexp (-(π * I * τ / 12)) ^ 12 = (cexp (π * I * τ))⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h12, hs_eq, inv_neg]
  have hu_inv : u = -(e ^ 12)⁻¹ := by rw [hu_e, inv_neg, inv_inv, neg_neg]
  have hg_a : gVec 2 τ = -w * e * P₁ ^ 2 := by
    change TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] τ = _
    rw [TauCeti.ModularForm.siegelFunction_half_half hτ, hs_eq, hodd_eq]
  have hg_b : gVec 2 (5 * τ) = -w * e ^ 5 * P₅ ^ 2 := by
    change TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (5 * τ) = _
    rw [TauCeti.ModularForm.siegelFunction_half_half h5τ, hs5_eq, hodd_eq, hexp_b]
  have hab2 : (gVec 2 τ * gVec 2 (5 * τ)) ^ 2 = -e ^ 12 * (P₁ ^ 4 * P₅ ^ 4) := by
    rw [hg_a, hg_b]
    calc (-w * e * P₁ ^ 2 * (-w * e ^ 5 * P₅ ^ 2)) ^ 2
        = w ^ 4 * e ^ 12 * (P₁ ^ 4 * P₅ ^ 4) := by ring
      _ = -e ^ 12 * (P₁ ^ 4 * P₅ ^ 4) := by rw [hw4]; ring
  have hba3 : (gVec 2 (5 * τ) / gVec 2 τ) ^ 3 = e ^ 12 * (P₅ ^ 6 / P₁ ^ 6) := by
    rw [hg_a, hg_b]; field_simp [he_ne, hw_ne, hp1_ne, hp5_ne]
  have hab3 : (gVec 2 τ / gVec 2 (5 * τ)) ^ 3 = (e ^ 12)⁻¹ * (P₅ ^ 6 / P₁ ^ 6)⁻¹ := by
    rw [hg_a, hg_b]; field_simp [he_ne, hw_ne, hp1_ne, hp5_ne]
  rw [schlaefliSlot, slotSign, schlaefliExpr, cuspCombo, cuspF1, cuspF2,
    show oddProd u = P₁ from rfl, show oddProd (u ^ 5) = P₅ from rfl, hu_inv, hab2, hba3, hab3]
  field_simp [he_ne, hp1_ne, hp5_ne]; ring

private lemma tendsto_schlaefliF_atImInfty (j : Fin 3) :
    Tendsto (schlaefliComp (Sum.inl j)) atImInfty (𝓝 0) := by
  match j with
  | 0 =>
    refine (tendsto_cuspCombo_zero.comp
      (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos)).congr fun τ ↦ ?_
    exact (schlaefliSlot_zero_eq_cuspCombo τ.im_pos).symm
  | 1 =>
    refine (tendsto_cuspCombo_zero.comp
      (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty two_pos)).congr fun τ ↦ ?_
    exact (schlaefliSlot_one_eq_cuspCombo τ.im_pos).symm
  | 2 =>
    have hneg : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_neg (0 : ℂ)).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with z hz using neg_ne_zero.mpr hz⟩
    refine (tendsto_cuspCombo_zero.comp (hneg.comp
      (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty two_pos))).congr fun τ ↦ ?_
    exact (schlaefliSlot_two_eq_cuspCombo τ.im_pos).symm

private lemma tendsto_schlaefliComp_atImInfty (idx : SchlaefliIdx) :
    Tendsto (schlaefliComp idx) atImInfty (𝓝 0) := by
  rcases idx with j | ⟨k, j⟩
  · exact tendsto_schlaefliF_atImInfty j
  · let divFive : ℍ → ℍ := fun τ ↦ ⟨((τ : ℂ) + (k.val : ℂ)) / 5, im_add_nat_div_five_pos τ k.val⟩
    have hdiv : Tendsto divFive atImInfty atImInfty := by
      rw [atImInfty, tendsto_comap_iff]
      have him : (UpperHalfPlane.im ∘ divFive) = fun τ : ℍ ↦ τ.im / 5 := by
        ext τ; change (divFive τ : ℂ).im = τ.im / 5; simp [divFive, div_eq_mul_inv]
      rw [him]; exact (tendsto_comap (f := UpperHalfPlane.im)).atTop_div_const (by norm_num)
    refine ((tendsto_schlaefliF_atImInfty j).comp hdiv).congr fun τ ↦ ?_
    simp only [Function.comp_apply, schlaefliComp, schlaefliCompC, divFive]
    rw [schlaefliSlot_comm j ((τ : ℂ) + (k.val : ℂ)) (((τ : ℂ) + (k.val : ℂ)) / 5)]
    congr 1; ring

private lemma tendsto_schlaefliPhi_atImInfty :
    Tendsto schlaefliPhi atImInfty (𝓝 0) := by
  have hmem : (Sum.inl 2 : SchlaefliIdx) ∈ (Finset.univ : Finset SchlaefliIdx) :=
    Finset.mem_univ _
  have herase : ∀ s : Finset SchlaefliIdx,
      Tendsto (fun τ : ℍ ↦ ∏ idx ∈ s, schlaefliComp idx τ) atImInfty
        (𝓝 (∏ _idx ∈ s, (0 : ℂ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      simp_rw [Finset.prod_cons has]
      exact (tendsto_schlaefliComp_atImInfty a).mul ih
  have h := herase Finset.univ
  rwa [Finset.prod_eq_zero hmem rfl] at h

private lemma schlaefliPhi_eq_zero : schlaefliPhi = 0 := by
  ext τ
  exact TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty
    mdifferentiable_schlaefliPhi schlaefliPhi_smul tendsto_schlaefliPhi_atImInfty τ

/-! #### Transitivity of $\{T, S\}$ on the 18 components and $F_2 \equiv 0$ -/

private lemma schlaefliComp_eq_zero_all : ∀ idx : SchlaefliIdx, schlaefliComp idx = 0 := by
  have hprod : (∏ idx ∈ (Finset.univ : Finset SchlaefliIdx), schlaefliComp idx) = 0 := by
    ext τ; simpa [schlaefliPhi] using congrFun schlaefliPhi_eq_zero τ
  obtain ⟨idx₀, _, h0⟩ := (UpperHalfPlane.prod_eq_zero_iff
    (fun idx _ ↦ mdifferentiable_schlaefliComp idx)).mp hprod
  let Z : SchlaefliIdx → Prop := fun idx ↦ schlaefliComp idx = 0
  have hT_iff : ∀ idx, Z (equivT idx) ↔ Z idx := fun idx ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext τ
      have ht := schlaefliComp_T_smul idx (ModularGroup.T⁻¹ • τ)
      rw [smul_inv_smul] at ht
      simpa [ht] using congrFun h (ModularGroup.T⁻¹ • τ)
    · ext τ
      simpa [← schlaefliComp_T_smul idx τ] using congrFun h (ModularGroup.T • τ)
  have hS_iff : ∀ idx, Z (equivS idx) ↔ Z idx := fun idx ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext τ
      have hs := schlaefliComp_S_smul idx (ModularGroup.S • τ)
      rw [ModularGroup.S_smul_S_smul] at hs
      simpa [hs] using congrFun h (ModularGroup.S • τ)
    · ext τ
      simpa [← schlaefliComp_S_smul idx τ] using congrFun h (ModularGroup.S • τ)
  have h_all_iff : ∀ idx : SchlaefliIdx, Z idx ↔ Z (Sum.inl 2) := by
    have h02 := hS_iff (Sum.inl 2)
    have h41 := (hT_iff (Sum.inr (4, 1))).symm.trans h02
    have h31 := (hT_iff (Sum.inr (3, 1))).symm.trans h41
    have h21 := (hT_iff (Sum.inr (2, 1))).symm.trans h31
    have h11 := (hT_iff (Sum.inr (1, 1))).symm.trans h21
    have h01 := (hT_iff (Sum.inr (0, 1))).symm.trans h11
    have h_inl0 := (hS_iff (Sum.inl 0)).symm.trans h01
    have h_inl1 := hT_iff (Sum.inl 2)
    have h00 := (hS_iff (Sum.inl 1)).trans h_inl1
    have h10 := (hT_iff (Sum.inr (0, 0))).trans h00
    have h20 := (hT_iff (Sum.inr (1, 0))).trans h10
    have h30 := (hT_iff (Sum.inr (2, 0))).trans h20
    have h40 := (hT_iff (Sum.inr (3, 0))).trans h30
    have h12 := (hS_iff (Sum.inr (4, 0))).trans h40
    have h22 := (hT_iff (Sum.inr (1, 2))).trans h12
    have h32 := (hT_iff (Sum.inr (2, 2))).trans h22
    have h42 := (hT_iff (Sum.inr (3, 2))).trans h32
    rintro (j | ⟨k, j⟩)
    · fin_cases j; exacts [h_inl0, h_inl1, Iff.rfl]
    · fin_cases k <;> fin_cases j
      exacts [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42]
  have h2 : Z (Sum.inl 2) := (h_all_iff idx₀).mp h0
  exact fun idx ↦ (h_all_iff idx).mpr h2

/-- Schläfli's modular equation of order $25$ for the level-$2$ Siegel function $g_{(1/2, 1/2)}$
on `UpperHalfPlane`: with $a = g_{(1/2, 1/2)}(\tau)$ and $b = g_{(1/2, 1/2)}(5\tau)$,
$(b / a)^3 + (a / b)^3 + (a b)^2 + 16 / (a b)^2 + 10 = 0$. -/
theorem siegelFunction_half_half_schlaefli_order25 (τ : UpperHalfPlane) :
    (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (5 * (τ : ℂ)) /
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (τ : ℂ)) ^ 3 +
      (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (τ : ℂ) /
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (5 * (τ : ℂ))) ^ 3 +
      (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (τ : ℂ) *
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (5 * (τ : ℂ))) ^ 2 +
      16 / (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (τ : ℂ) *
        TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (5 * (τ : ℂ))) ^ 2 + 10 = 0 := by
  have h := congrFun (schlaefliComp_eq_zero_all (Sum.inl 2)) τ
  simpa [schlaefliComp, schlaefliCompC, schlaefliSlot, slotSign, schlaefliExpr, gVec] using h

end SchlaefliSiegel

end ModularForm

/-! ### Part 2: Class Invariant and $(\alpha, \beta, P, Q)$ Forms of Order 25 -/

namespace Real

/-- Schläfli's modular equation of order $25$ for Ramanujan's class invariant $G_r$ ($r > 0$):
$(G_r / G_{r/25})^3 + (G_{r/25} / G_r)^3 = 2 (G_r^2 G_{r/25}^2 - (G_r^2 G_{r/25}^2)^{-1})$. -/
theorem ramanujanG_schlaefli_order25 {r : ℝ} (hr : 0 < r) :
    (ramanujanG r / ramanujanG (r / 25)) ^ 3 +
      (ramanujanG (r / 25) / ramanujanG r) ^ 3 =
    2 * (ramanujanG r ^ 2 * ramanujanG (r / 25) ^ 2 -
      (ramanujanG r ^ 2 * ramanujanG (r / 25) ^ 2)⁻¹) := by
  have hr25 : 0 < r / 25 := div_pos hr (by norm_num)
  let τ : UpperHalfPlane := ⟨Complex.I * Real.sqrt (r / 25), by simp [hr]⟩
  have h5τ : 5 * (τ : ℂ) = Complex.I * (Real.sqrt r : ℂ) := by
    dsimp only [τ]
    rw [Real.sqrt_div hr.le 25,
      show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    push_cast; ring
  have hF := ModularForm.siegelFunction_half_half_schlaefli_order25 τ
  change (TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (5 * (τ : ℂ)) /
      TauCeti.ModularForm.siegelFunction ![1 / 2, 1 / 2] (Complex.I * Real.sqrt (r / 25))) ^ 3 + _ +
    _ + _ + 10 = 0 at hF
  rw [h5τ, ModularForm.siegelFunction_half_half_imag_sqrt hr,
    ModularForm.siegelFunction_half_half_imag_sqrt hr25] at hF
  set G₁ : ℝ := ramanujanG r; set G₂ : ℝ := ramanujanG (r / 25)
  have hG₁ : 0 < G₁ := ramanujanG_pos hr; have hG₂ : 0 < G₂ := ramanujanG_pos hr25
  set c : ℂ := -Complex.exp (-(Real.pi * Complex.I / 4)) * Real.sqrt 2
  have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos))
  have hc4 : c ^ 4 = -4 := by
    have he4 : Complex.exp (-(Real.pi * Complex.I / 4)) ^ 4 = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg_pi_mul_I]; congr 1; push_cast; ring
    have hs4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
      exact_mod_cast (show Real.sqrt 2 ^ 4 = 4 by
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [Real.sq_sqrt zero_le_two]; norm_num)
    dsimp only [c]; rw [mul_pow, neg_pow, he4, hs4]; norm_num
  have hquot₁ : c * (G₁ : ℂ) ^ 2 / (c * (G₂ : ℂ) ^ 2) = ((G₁ : ℂ) / (G₂ : ℂ)) ^ 2 := by
    rw [mul_div_mul_left _ _ hc_ne, div_pow]
  have hquot₂ : c * (G₂ : ℂ) ^ 2 / (c * (G₁ : ℂ) ^ 2) = ((G₂ : ℂ) / (G₁ : ℂ)) ^ 2 := by
    rw [mul_div_mul_left _ _ hc_ne, div_pow]
  have hprod : (c * (G₂ : ℂ) ^ 2 * (c * (G₁ : ℂ) ^ 2)) ^ 2 = -4 * ((G₁ : ℂ) ^ 4 * (G₂ : ℂ) ^ 4) :=
    calc (c * (G₂ : ℂ) ^ 2 * (c * (G₁ : ℂ) ^ 2)) ^ 2
        = c ^ 4 * ((G₁ : ℂ) ^ 4 * (G₂ : ℂ) ^ 4) := by ring
      _ = -4 * ((G₁ : ℂ) ^ 4 * (G₂ : ℂ) ^ 4) := by rw [hc4]
  rw [hquot₁, hquot₂, hprod] at hF
  have hreal : (G₁ / G₂) ^ 6 + (G₂ / G₁) ^ 6 - 4 * (G₁ ^ 4 * G₂ ^ 4) -
      4 / (G₁ ^ 4 * G₂ ^ 4) + 10 = 0 := by
    have hF' : (((G₁ / G₂) ^ 6 + (G₂ / G₁) ^ 6 - 4 * (G₁ ^ 4 * G₂ ^ 4) -
        4 / (G₁ ^ 4 * G₂ ^ 4) + 10 : ℝ) : ℂ) = 0 := by
      have hG1c : (G₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG₁.ne'
      have hG2c : (G₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG₂.ne'
      have hdiv16 : (16 : ℂ) / (-4 * ((G₁ : ℂ) ^ 4 * (G₂ : ℂ) ^ 4)) =
          -4 / ((G₁ : ℂ) ^ 4 * (G₂ : ℂ) ^ 4) := by field_simp [hG1c, hG2c]; ring
      rw [← pow_mul, ← pow_mul, div_pow, div_pow, hdiv16] at hF
      push_cast
      linear_combination hF
    exact Complex.ofReal_injective (by simpa using hF')
  have hsq : ((G₁ / G₂) ^ 3 + (G₂ / G₁) ^ 3) ^ 2 =
      (2 * (G₁ ^ 2 * G₂ ^ 2 - (G₁ ^ 2 * G₂ ^ 2)⁻¹)) ^ 2 := by
    have h1 : G₁ ≠ 0 := hG₁.ne'; have h2 : G₂ ≠ 0 := hG₂.ne'
    field_simp [h1, h2] at hreal ⊢
    linear_combination hreal
  have hG1_le : 1 ≤ G₁ := one_le_ramanujanG hr
  have hG2_le : 1 ≤ G₂ := one_le_ramanujanG hr25
  have hprod_gt : 1 < G₁ * G₂ := lt_of_le_of_ne (one_le_mul_of_one_le_of_one_le hG1_le hG2_le)
    fun heq ↦ by
      have hr1 : r = 1 := (ramanujanG_eq_one_iff hr).mp (by nlinarith)
      have hr25_1 : r / 25 = 1 := (ramanujanG_eq_one_iff hr25).mp (by nlinarith)
      linarith
  have hv_gt : 1 < G₁ ^ 2 * G₂ ^ 2 := by rw [← mul_pow]; exact one_lt_pow₀ hprod_gt two_ne_zero
  have hrhs_pos : 0 ≤ 2 * (G₁ ^ 2 * G₂ ^ 2 - (G₁ ^ 2 * G₂ ^ 2)⁻¹) := by
    linarith [inv_lt_one_of_one_lt₀ hv_gt]
  exact (pow_left_inj₀ (by positivity) hrhs_pos (by decide)).mp hsq

private lemma ramanujanG_pq_from_alpha_beta {r α β : ℝ} (hr : 0 < r)
    (hα : α * (1 - α) = (4 * ramanujanG r ^ 24)⁻¹)
    (hβ : β * (1 - β) = (4 * ramanujanG (r / 25) ^ 24)⁻¹) :
    (16 * α * β * (1 - α) * (1 - β)) ^ ((1 : ℝ) / 12) =
        (ramanujanG r * ramanujanG (r / 25))⁻¹ ^ 2 ∧
      (β * (1 - β) / (α * (1 - α))) ^ ((1 : ℝ) / 8) =
        (ramanujanG r / ramanujanG (r / 25)) ^ 3 ∧
      (β * (1 - β) / (α * (1 - α))) ^ ((1 : ℝ) / 8) +
        ((β * (1 - β) / (α * (1 - α))) ^ ((1 : ℝ) / 8))⁻¹ =
        -2 * ((16 * α * β * (1 - α) * (1 - β)) ^ ((1 : ℝ) / 12) -
          ((16 * α * β * (1 - α) * (1 - β)) ^ ((1 : ℝ) / 12))⁻¹) := by
  have hr25 : 0 < r / 25 := div_pos hr (by norm_num)
  have hG₁ : 0 < ramanujanG r := ramanujanG_pos hr
  have hG₂ : 0 < ramanujanG (r / 25) := ramanujanG_pos hr25
  have hP : (16 * α * β * (1 - α) * (1 - β)) ^ ((1 : ℝ) / 12) =
      (ramanujanG r * ramanujanG (r / 25))⁻¹ ^ 2 := by
    have h16 : 16 * α * β * (1 - α) * (1 - β) =
        ((ramanujanG r * ramanujanG (r / 25))⁻¹ ^ 2) ^ 12 := by
      calc 16 * α * β * (1 - α) * (1 - β) = 16 * (α * (1 - α)) * (β * (1 - β)) := by ring
        _ = 16 * (4 * ramanujanG r ^ 24)⁻¹ * (4 * ramanujanG (r / 25) ^ 24)⁻¹ := by rw [hα, hβ]
        _ = ((ramanujanG r * ramanujanG (r / 25))⁻¹ ^ 2) ^ 12 := by
            field_simp [hG₁.ne', hG₂.ne']; ring
    rw [h16, ← Real.rpow_natCast _ 12, ← Real.rpow_mul (by positivity)]; norm_num
  have hQ : (β * (1 - β) / (α * (1 - α))) ^ ((1 : ℝ) / 8) =
      (ramanujanG r / ramanujanG (r / 25)) ^ 3 := by
    have h8 : β * (1 - β) / (α * (1 - α)) = ((ramanujanG r / ramanujanG (r / 25)) ^ 3) ^ 8 := by
      rw [hα, hβ]; field_simp [hG₁.ne', hG₂.ne']
    rw [h8, ← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨hP, hQ, ?_⟩
  rw [hP, hQ, ← inv_pow, inv_div, inv_pow, mul_pow, inv_inv]
  linarith [ramanujanG_schlaefli_order25 hr]

/-- Schläfli's modular equation of order $25$ in $(\alpha, \beta, P, Q)$ form via
`Real.ellipticLambdaStar` for $r > 0$. -/
theorem ellipticLambdaStar_schlaefli_order25 {r : ℝ} (hr : 0 < r) :
    let α := ellipticLambdaStar r ^ 2
    let β := ellipticLambdaStar (r / 25) ^ 2
    let P := (16 * α * β * (1 - α) * (1 - β)) ^ ((1 : ℝ) / 12)
    let Q := (β * (1 - β) / (α * (1 - α))) ^ ((1 : ℝ) / 8)
    P = (ramanujanG r * ramanujanG (r / 25))⁻¹ ^ 2 ∧
      Q = (ramanujanG r / ramanujanG (r / 25)) ^ 3 ∧
      Q + Q⁻¹ = -2 * (P - P⁻¹) := by
  intro α β P Q
  have hα : α * (1 - α) = (4 * ramanujanG r ^ 24)⁻¹ := by
    dsimp only [α]; rw [mul_inv_rev]; linear_combination four_mul_ellipticLambdaStar_sq_mul hr / 4
  have hβ : β * (1 - β) = (4 * ramanujanG (r / 25) ^ 24)⁻¹ := by
    dsimp only [β]; rw [mul_inv_rev]
    linear_combination
      four_mul_ellipticLambdaStar_sq_mul (div_pos hr (by norm_num : (0 : ℝ) < 25)) / 4
  exact ramanujanG_pq_from_alpha_beta hr hα hβ

/-- Schläfli's modular equation of order $25$ in explicit $(\alpha, \beta, P, Q)$ form with
$\alpha = (1 - \sqrt{G_r^{24} - 1} / G_r^{12}) / 2$ and
$\beta = (1 - \sqrt{G_{r/25}^{24} - 1} / G_{r/25}^{12}) / 2$ for all $r > 0$. -/
theorem ramanujanG_alpha_beta_schlaefli_order25 {r : ℝ} (hr : 0 < r) :
    let α := (1 - Real.sqrt (ramanujanG r ^ 24 - 1) / ramanujanG r ^ 12) / 2
    let β := (1 - Real.sqrt (ramanujanG (r / 25) ^ 24 - 1) / ramanujanG (r / 25) ^ 12) / 2
    let P := (16 * α * β * (1 - α) * (1 - β)) ^ ((1 : ℝ) / 12)
    let Q := (β * (1 - β) / (α * (1 - α))) ^ ((1 : ℝ) / 8)
    α * (1 - α) = (4 * ramanujanG r ^ 24)⁻¹ ∧
      β * (1 - β) = (4 * ramanujanG (r / 25) ^ 24)⁻¹ ∧
      Q + 1 / Q = -2 * (P - 1 / P) := by
  intro α β P Q
  have hquad : ∀ {s : ℝ}, 0 < s →
      let a := (1 - Real.sqrt (ramanujanG s ^ 24 - 1) / ramanujanG s ^ 12) / 2
      a * (1 - a) = (4 * ramanujanG s ^ 24)⁻¹ := fun {s} hs ↦ by
    intro a
    have hGs_pos : 0 < ramanujanG s := ramanujanG_pos hs
    have hsq := Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ (n := 24) (one_le_ramanujanG hs)))
    calc a * (1 - a)
        = (ramanujanG s ^ 24 - Real.sqrt (ramanujanG s ^ 24 - 1) ^ 2) /
            (4 * ramanujanG s ^ 24) := by dsimp only [a]; field_simp [hGs_pos.ne']; ring
      _ = (4 * ramanujanG s ^ 24)⁻¹ := by rw [hsq]; field_simp [hGs_pos.ne']; ring
  have hα : α * (1 - α) = (4 * ramanujanG r ^ 24)⁻¹ := hquad hr
  have hβ : β * (1 - β) = (4 * ramanujanG (r / 25) ^ 24)⁻¹ := hquad (div_pos hr (by norm_num))
  obtain ⟨_, _, hPQ⟩ := ramanujanG_pq_from_alpha_beta hr hα hβ
  exact ⟨hα, hβ, by rw [one_div, one_div]; exact hPQ⟩

/-! ### Part 3: Exact Evaluation of $G_5$ and Landen-$j$ Formula -/

/-- Exact evaluation $G_5 = ((1 + \sqrt{5}) / 2)^{1/4}$. -/
theorem ramanujanG_five : ramanujanG 5 = ((1 + Real.sqrt 5) / 2) ^ ((1 : ℝ) / 4) := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  have hsch := ramanujanG_schlaefli_order25 h5
  rw [show (5 : ℝ) / 25 = 1 / 5 by norm_num, ramanujanG_one_div h5] at hsch
  set G : ℝ := ramanujanG 5
  have hG_pos : 0 < G := ramanujanG_pos h5
  rw [div_self hG_pos.ne', one_pow] at hsch
  have hpoly : G ^ 8 - G ^ 4 - 1 = 0 := by
    field_simp [hG_pos.ne'] at hsch; linear_combination -hsch / 2
  have hsq : (2 * G ^ 4 - 1) ^ 2 = Real.sqrt 5 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; linear_combination 4 * hpoly
  have hG4_ge : 1 ≤ G ^ 4 := one_le_pow₀ (one_le_ramanujanG h5)
  have hlin : 2 * G ^ 4 - 1 = Real.sqrt 5 :=
    (pow_left_inj₀ (by linarith) (by positivity) (by decide)).mp hsq
  rw [← show G ^ 4 = (1 + Real.sqrt 5) / 2 by linarith, ← Real.rpow_natCast G 4,
    ← Real.rpow_mul hG_pos.le]; norm_num

end Real

namespace ModularForm

/-- Landen-transformed expression for $j(i\sqrt{r})$ ($r > 0$) in terms of
$L = \lambda^*(4r)$ and $c = (1 / L - L)^2 / 4$. -/
theorem j_imag_sqrt_eq_of_ellipticLambdaStar_four_mul {r : ℝ} (hr : 0 < r) :
    let L := Real.ellipticLambdaStar (4 * r)
    let c := (1 / L - L) ^ 2 / 4
    TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
        ((64 * (c + 4) ^ 3 / c ^ 2 : ℝ) : ℂ) ∧
      TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
        ((16 * (1 + 14 * L ^ 2 + L ^ 4) ^ 3 / (L ^ 2 * (1 - L ^ 2) ^ 4) : ℝ) : ℂ) := by
  intro L c
  have h4r : 0 < 4 * r := mul_pos four_pos hr
  have hL0 : 0 < L := Real.ellipticLambdaStar_pos h4r
  have hL1 : L < 1 := Real.ellipticLambdaStar_lt_one h4r
  have h1L_pos : 1 + L ≠ 0 := by positivity
  have h1L2 : 1 - L ^ 2 ≠ 0 := by nlinarith
  have hdup := Real.ellipticLambdaStar_div_four h4r
  rw [show 4 * r / 4 = r by ring] at hdup
  have hℓ2 : Real.ellipticLambdaStar r ^ 2 = 4 * L / (1 + L) ^ 2 := by
    rw [hdup, div_pow, mul_pow, Real.sq_sqrt hL0.le]; ring
  have hℓ4 : Real.ellipticLambdaStar r ^ 4 = 16 * L ^ 2 / (1 + L) ^ 4 := by
    calc Real.ellipticLambdaStar r ^ 4 = (Real.ellipticLambdaStar r ^ 2) ^ 2 := by ring
      _ = 16 * L ^ 2 / (1 + L) ^ 4 := by rw [hℓ2, div_pow, ← pow_mul]; ring
  have hj_L : TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt r, by simp [hr]⟩ =
      ((16 * (1 + 14 * L ^ 2 + L ^ 4) ^ 3 / (L ^ 2 * (1 - L ^ 2) ^ 4) : ℝ) : ℂ) := by
    rw [j_imag_sqrt_eq_ellipticLambdaStar hr, hℓ2, hℓ4]
    congr 1
    have hnum : 1 - 4 * L / (1 + L) ^ 2 + 16 * L ^ 2 / (1 + L) ^ 4 =
        (1 + 14 * L ^ 2 + L ^ 4) / (1 + L) ^ 4 := by field_simp [h1L_pos]; ring
    have hden : 1 - 4 * L / (1 + L) ^ 2 = (1 - L) ^ 2 / (1 + L) ^ 2 := by
      field_simp [h1L_pos]; ring
    have h1L2_eq : 1 - L ^ 2 = (1 - L) * (1 + L) := by ring
    have h1L_sub : 1 - L ≠ 0 := sub_ne_zero.mpr hL1.ne'
    rw [hnum, hden, h1L2_eq]
    field_simp [hL0.ne', h1L_pos, h1L_sub]; ring
  have hc_eq : 64 * (c + 4) ^ 3 / c ^ 2 =
      16 * (1 + 14 * L ^ 2 + L ^ 4) ^ 3 / (L ^ 2 * (1 - L ^ 2) ^ 4) := by
    have hc_val : c = (1 - L ^ 2) ^ 2 / (4 * L ^ 2) := by dsimp only [c]; field_simp [hL0.ne']
    have hc4 : c + 4 = (1 + 14 * L ^ 2 + L ^ 4) / (4 * L ^ 2) := by
      rw [hc_val]; field_simp [hL0.ne']; ring
    rw [hc4, hc_val]; field_simp [hL0.ne', h1L2]; ring
  exact ⟨by rw [hj_L, hc_eq], hj_L⟩

end ModularForm
