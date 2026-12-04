module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
public import TauCeti.NumberTheory.ModularForms.DiamondOperators

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import Mathlib.Order.Interval.Finset.Box

/-!
# Poincaré Series on $\Gamma_0(N)$ with Nebentypus $\chi$

Construction and modularity theory under standard Lean axioms for the level-$N$, weight-$k$
holomorphic Poincaré series $P_{k,\chi,m}^{(N)} \in S_k(\Gamma_0(N), \chi)$ for $N \ge 1$,
$k \ge 3$, $m \ge 1$, and $\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{C}^\times$.

## Main definitions

- `PaperLib.ModularForm.gamma0BottomRow`, `PaperLib.ModularForm.liftGamma0`,
  `PaperLib.ModularForm.gamma0BottomRowUnit`: bottom rows of $\Gamma_0(N)$, explicit `Gamma0 N`
  lifts, and canonical lower-right units in $(\mathbb{Z}/N\mathbb{Z})^\times$.
- `PaperLib.ModularForm.poincareSummandGamma0`, `PaperLib.ModularForm.poincareRawGamma0`: the
  Nebentypus Poincaré summand and normalized sum over `gamma0BottomRow N`.
- `PaperLib.ModularForm.poincareSeriesGamma0Char`: packaging into
  `TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ`.

## Main results

- `PaperLib.ModularForm.exp_two_pi_I_smul_eq_of_bottom_row`: periodicity invariance of
  $\exp(2\pi i m (\gamma \cdot z))$ depending only on the bottom row.
- `PaperLib.ModularForm.poincareRawGamma0_slash_eq`,
  `PaperLib.ModularForm.poincareRawGamma0_tendstoLocallyUniformly`,
  `PaperLib.ModularForm.isZeroAtImInfty_slash_poincareRawGamma0`: $\Gamma_0(N)$ slash
  equivariance, local uniform convergence, holomorphy, and cusp vanishing.
- `PaperLib.ModularForm.poincareSeriesGamma0Char_apply`,
  `PaperLib.ModularForm.poincareSeriesGamma0Char_eq_zero_of_parity_ne`: evaluation API and
  parity-incompatibility vanishing.

## References

- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications **53**, 2004.
- T. Miyake, *Modular Forms*, Springer Monographs in Mathematics, 1989.
-/

public section

open Complex CongruenceSubgroup Filter Function Set
open Matrix hiding one_zpow zpow_neg
open Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real Topology Manifold

namespace PaperLib.ModularForm

/-! ### 1. Bottom Rows of $\Gamma_0(N)$, Lifts, and Unit Extraction -/

/-- The set of primitive integer row vectors `(c, d)` with `N ∣ c`, i.e., bottom rows of matrices
in $\Gamma_0(N)$. -/
@[expose]
def gamma0BottomRow (N : ℕ) : Set (Fin 2 → ℤ) :=
  {v : Fin 2 → ℤ | (N : ℤ) ∣ v 0 ∧ IsCoprime (v 0) (v 1)}

theorem gamma0BottomRow_def (N : ℕ) :
    gamma0BottomRow N = {v : Fin 2 → ℤ | (N : ℤ) ∣ v 0 ∧ IsCoprime (v 0) (v 1)} := rfl

@[grind =]
theorem mem_gamma0BottomRow_iff (N : ℕ) (v : Fin 2 → ℤ) :
    v ∈ gamma0BottomRow N ↔ (N : ℤ) ∣ v 0 ∧ IsCoprime (v 0) (v 1) := Iff.rfl

theorem zero_one_mem_gamma0BottomRow (N : ℕ) : ![0, 1] ∈ gamma0BottomRow N :=
  ⟨dvd_zero _, isCoprime_zero_left.mpr isUnit_one⟩

theorem neg_mem_gamma0BottomRow {N : ℕ} {v : Fin 2 → ℤ} (hv : v ∈ gamma0BottomRow N) :
    -v ∈ gamma0BottomRow N :=
  ⟨dvd_neg.mpr hv.1, hv.2.neg_left.neg_right⟩

theorem vecMul_mem_gamma0BottomRow {N : ℕ} {v : Fin 2 → ℤ} (hv : v ∈ gamma0BottomRow N)
    (α : ↥(Gamma0 N)) : v ᵥ* (α : SL(2, ℤ)) ∈ gamma0BottomRow N := by
  refine ⟨?_, hv.2.vecMulSL (α : SL(2, ℤ))⟩
  have hα : (N : ℤ) ∣ ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
    mem_Gamma0_iff_dvd.mp α.2
  change (N : ℤ) ∣ ∑ i : Fin 2, v i * ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 0
  rw [Fin.sum_univ_two]
  exact dvd_add (hv.1.mul_right _) (hα.mul_left _)

theorem gamma0BottomRow_mem_gammaSet_one {N : ℕ} {v : Fin 2 → ℤ} (hv : v ∈ gamma0BottomRow N) :
    v ∈ EisensteinSeries.gammaSet 1 1 0 :=
  (EisensteinSeries.mem_gammaSet_one v).mpr hv.2

theorem gamma0BottomRow_ne_zero {N : ℕ} (v : gamma0BottomRow N) : v.1 ≠ 0 := by
  intro h0
  have hcop := v.2.2
  rw [h0, Pi.zero_apply, isCoprime_zero_left] at hcop
  exact absurd hcop (by decide)

/-- Right multiplication by `α ∈ Gamma0 N` as an equivalence of `gamma0BottomRow N`. -/
def gamma0BottomRowEquiv {N : ℕ} (α : ↥(Gamma0 N)) :
    gamma0BottomRow N ≃ gamma0BottomRow N where
  toFun v := ⟨v.1 ᵥ* (α : SL(2, ℤ)), vecMul_mem_gamma0BottomRow v.2 α⟩
  invFun v := ⟨v.1 ᵥ* ((α⁻¹ : ↥(Gamma0 N)) : SL(2, ℤ)), vecMul_mem_gamma0BottomRow v.2 α⁻¹⟩
  left_inv v := by
    refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only
    have hmul : ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (((α⁻¹ : ↥(Gamma0 N)) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      (Matrix.SpecialLinearGroup.coe_mul _ _).symm.trans
        (by rw [Subgroup.coe_inv, mul_inv_cancel]; rfl)
    rw [vecMul_vecMul, hmul, vecMul_one]
  right_inv v := by
    refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only
    have hmul : (((α⁻¹ : ↥(Gamma0 N)) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      (Matrix.SpecialLinearGroup.coe_mul _ _).symm.trans
        (by rw [Subgroup.coe_inv, inv_mul_cancel]; rfl)
    rw [vecMul_vecMul, hmul, vecMul_one]

/-- Negation `v ↦ -v` as an involution on `gamma0BottomRow N`. -/
def gamma0BottomRowNegEquiv (N : ℕ) : gamma0BottomRow N ≃ gamma0BottomRow N where
  toFun v := ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩
  invFun v := ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

/-- Explicit lift of a bottom row `v : gamma0BottomRow N` to a matrix in `Gamma0 N` whose bottom
row is `v.1`. -/
noncomputable def liftGamma0 {N : ℕ} (v : gamma0BottomRow N) : ↥(Gamma0 N) :=
  ⟨(v.2.2.exists_SL2_row 1).choose, by
    rw [mem_Gamma0_iff_dvd, (v.2.2.exists_SL2_row 1).choose_spec.1]
    exact v.2.1⟩

@[simp]
theorem liftGamma0_bottom_zero {N : ℕ} (v : gamma0BottomRow N) :
    ((liftGamma0 v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v.1 0 :=
  (v.2.2.exists_SL2_row 1).choose_spec.1

@[simp]
theorem liftGamma0_bottom_one {N : ℕ} (v : gamma0BottomRow N) :
    ((liftGamma0 v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v.1 1 :=
  (v.2.2.exists_SL2_row 1).choose_spec.2

/-- Two matrices in `SL(2, ℤ)` with the same bottom row translate any `z : ℍ` by an integer. -/
theorem smul_eq_smul_add_int_of_bottom_row {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (h11 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    (z : ℍ) :
    ∃ k : ℤ, ((γ₁ • z : ℍ) : ℂ) = ((γ₂ • z : ℍ) : ℂ) + (k : ℂ) := by
  let a₁ : ℤ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b₁ : ℤ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let a₂ : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b₂ : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hdet1 : a₁ * d - b₁ * c = 1 := by
    have hd := γ₁.prop
    rw [Matrix.det_fin_two] at hd
    simpa [a₁, b₁, c, d, h10, h11] using hd
  have hdet2 : a₂ * d - b₂ * c = 1 := by
    have hd := γ₂.prop
    rw [Matrix.det_fin_two] at hd
    simpa [a₂, b₂, c, d] using hd
  let k : ℤ := b₁ * a₂ - a₁ * b₂
  have hkc : k * c = a₁ - a₂ := by
    calc k * c = a₂ * (b₁ * c) - a₁ * (b₂ * c) := by dsimp only [k]; ring
      _ = a₂ * (a₁ * d - 1) - a₁ * (a₂ * d - 1) := by
          rw [show b₁ * c = a₁ * d - 1 by linarith, show b₂ * c = a₂ * d - 1 by linarith]
      _ = a₁ - a₂ := by ring
  have hkd : k * d = b₁ - b₂ := by
    calc k * d = b₁ * (a₂ * d) - b₂ * (a₁ * d) := by dsimp only [k]; ring
      _ = b₁ * (b₂ * c + 1) - b₂ * (b₁ * c + 1) := by
          rw [show a₂ * d = b₂ * c + 1 by linarith, show a₁ * d = b₁ * c + 1 by linarith]
      _ = b₁ - b₂ := by ring
  have hden : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    simpa [ModularGroup.denom_apply, c, d] using UpperHalfPlane.denom_ne_zero γ₂ z
  refine ⟨k, ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [eq_intCast, Complex.ofReal_intCast]
  have h10' : ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (c : ℂ) := by exact_mod_cast h10
  have h11' : ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) = (d : ℂ) := by exact_mod_cast h11
  change ((a₁ : ℂ) * (z : ℂ) + (b₁ : ℂ)) /
      (((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) +
        ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) =
    ((a₂ : ℂ) * (z : ℂ) + (b₂ : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) + (k : ℂ)
  rw [h10', h11', div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  have hkcC : (k : ℂ) * (c : ℂ) = (a₁ : ℂ) - (a₂ : ℂ) := by exact_mod_cast hkc
  have hkdC : (k : ℂ) * (d : ℂ) = (b₁ : ℂ) - (b₂ : ℂ) := by exact_mod_cast hkd
  linear_combination -(z : ℂ) * hkcC - hkdC

/-- Periodic invariance: $\exp(2\pi i m (\gamma \cdot z))$ depends only on the bottom row of
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem exp_two_pi_I_smul_eq_of_bottom_row {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (h11 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    (m : ℤ) (z : ℍ) :
    Complex.exp (2 * Real.pi * I * (m : ℂ) * ((γ₁ • z : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * ((γ₂ • z : ℍ) : ℂ)) := by
  obtain ⟨k, hk⟩ := smul_eq_smul_add_int_of_bottom_row h10 h11 z
  rw [hk, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * I * (m : ℂ) * (k : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) * (k : ℂ) = ((m * k : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (m * k)
  rw [h1, mul_one]

/-- The second coordinate of any `v ∈ gamma0BottomRow N` is a unit modulo `N`. -/
theorem isUnit_intCast_of_mem_gamma0BottomRow {N : ℕ} {v : Fin 2 → ℤ}
    (hv : v ∈ gamma0BottomRow N) : IsUnit ((v 1 : ℤ) : ZMod N) := by
  obtain ⟨a, b, hab⟩ := hv.2
  have hcast := congrArg (Int.cast : ℤ → ZMod N) hab
  push_cast at hcast
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hv.1, mul_zero, zero_add] at hcast
  exact IsUnit.of_mul_eq_one (b : ZMod N) (by rw [mul_comm, hcast])

/-- The canonical unit `(v 1 : ZMod N)` associated to `v : gamma0BottomRow N`. -/
noncomputable def gamma0BottomRowUnit {N : ℕ} (v : gamma0BottomRow N) : (ZMod N)ˣ :=
  (isUnit_intCast_of_mem_gamma0BottomRow v.2).unit

@[simp]
theorem coe_gamma0BottomRowUnit {N : ℕ} (v : gamma0BottomRow N) :
    ((gamma0BottomRowUnit v : (ZMod N)ˣ) : ZMod N) = (v.1 1 : ZMod N) :=
  (isUnit_intCast_of_mem_gamma0BottomRow v.2).unit_spec

theorem gamma0BottomRowUnit_eq_toHomUnits_liftGamma0 {N : ℕ} (v : gamma0BottomRow N) :
    gamma0BottomRowUnit v = (Gamma0Map N).toHomUnits (liftGamma0 v) := by
  ext
  simp [Gamma0Map_apply]

@[simp]
theorem gamma0BottomRowUnit_neg {N : ℕ} (v : gamma0BottomRow N) :
    gamma0BottomRowUnit ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩ = -gamma0BottomRowUnit v := by
  ext
  simp

@[simp]
theorem gamma0BottomRowUnit_vecMul {N : ℕ} (v : gamma0BottomRow N) (α : ↥(Gamma0 N)) :
    gamma0BottomRowUnit ⟨v.1 ᵥ* (α : SL(2, ℤ)), vecMul_mem_gamma0BottomRow v.2 α⟩ =
      gamma0BottomRowUnit v * (Gamma0Map N).toHomUnits α := by
  ext
  have hv0 : ((v.1 0 : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr v.2.1
  simp only [coe_gamma0BottomRowUnit, Units.val_mul, MonoidHom.coe_toHomUnits, Gamma0Map_apply]
  change (∑ i : Fin 2, v.1 i * ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 1 : ℤ) =
    (v.1 1 : ZMod N) * (((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod N)
  rw [Fin.sum_univ_two]
  push_cast
  rw [hv0, zero_mul, zero_add]

@[simp]
theorem gamma0BottomRowUnit_zero_one (N : ℕ) :
    gamma0BottomRowUnit ⟨![0, 1], zero_one_mem_gamma0BottomRow N⟩ = 1 := by
  ext
  simp

/-! ### 2. Poincaré Summand, Convergence, Slash Equivariance, and Holomorphy -/

private lemma norm_unitHom_apply {N : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (u : (ZMod N)ˣ) :
    ‖((χ u : ℂˣ) : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (by norm_cast; rw [← map_pow, pow_card_eq_one, map_one, Units.val_one]) Fintype.card_pos.ne'

private lemma norm_exp_two_pi_I_mul_uhp (m : ℕ) (w : ℍ) :
    ‖Complex.exp (2 * Real.pi * I * (m : ℂ) * (w : ℂ))‖ =
      Real.exp (-2 * Real.pi * (m : ℝ) * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * (Real.pi : ℂ) * I * (m : ℂ) * (w : ℂ) =
      ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (I * (w : ℂ)) := by
    push_cast; ring
  rw [h, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, mul_neg, neg_mul, sub_zero, UpperHalfPlane.coe_im]

private lemma norm_exp_two_pi_I_mul_uhp_le_one (m : ℕ) (w : ℍ) :
    ‖Complex.exp (2 * Real.pi * I * (m : ℂ) * (w : ℂ))‖ ≤ 1 := by
  rw [norm_exp_two_pi_I_mul_uhp, Real.exp_le_one_iff]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : 0 ≤ 2 * Real.pi * (m : ℝ) * w.im :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hm0) w.im_pos.le
  linarith

private lemma neg_SL_smul (γ : SL(2, ℤ)) (z : ℍ) : (-γ) • z = γ • z := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg, Complex.ofReal_neg,
    neg_mul, ← neg_add, neg_div_neg_eq]

/-- The `v`-th summand of the level-`N` weight-`k` Nebentypus Poincaré series of index `m`. -/
noncomputable def poincareSummandGamma0 {N : ℕ} (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (v : gamma0BottomRow N) (z : ℍ) : ℂ :=
  ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ) *
    ((v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)) ^ (-(k : ℤ)) *
    Complex.exp (2 * Real.pi * I * (m : ℂ) * ((liftGamma0 v • z : ℍ) : ℂ))

theorem poincareSummandGamma0_def {N : ℕ} (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (v : gamma0BottomRow N) (z : ℍ) :
    poincareSummandGamma0 k χ m v z =
      ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ) *
        ((v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)) ^ (-(k : ℤ)) *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * ((liftGamma0 v • z : ℍ) : ℂ)) := by
  unfold poincareSummandGamma0; rfl

theorem poincareSummandGamma0_eq_mul_eisSummand {N : ℕ} (k : ℕ)
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) (v : gamma0BottomRow N) (z : ℍ) :
    poincareSummandGamma0 k χ m v z =
      ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ) * EisensteinSeries.eisSummand (k : ℤ) v.1 z *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * ((liftGamma0 v • z : ℍ) : ℂ)) := by
  unfold poincareSummandGamma0 EisensteinSeries.eisSummand; rfl

@[simp]
theorem poincareSummandGamma0_zero_one {N : ℕ} (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (z : ℍ) :
    poincareSummandGamma0 k χ m ⟨![0, 1], zero_one_mem_gamma0BottomRow N⟩ z =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * (z : ℂ)) := by
  rw [poincareSummandGamma0_def, gamma0BottomRowUnit_zero_one, map_one, Units.val_one, one_mul]
  have hden : ((![0, 1] : Fin 2 → ℤ) 0 : ℂ) * (z : ℂ) + ((![0, 1] : Fin 2 → ℤ) 1 : ℂ) = 1 := by
    simp
  rw [hden, one_zpow, _root_.one_mul, Subgroup.smul_def]
  have hexp := exp_two_pi_I_smul_eq_of_bottom_row
    (γ₁ := (liftGamma0 ⟨![0, 1], zero_one_mem_gamma0BottomRow N⟩ : SL(2, ℤ))) (γ₂ := 1)
    (by simp) (by simp) (m : ℤ) z
  simpa using hexp

private lemma poincareSummandGamma0_neg_factor {N : ℕ} (k : ℕ)
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) (v : gamma0BottomRow N) (z : ℍ) :
    poincareSummandGamma0 k χ m ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩ z =
      ((χ (-1) : ℂ) * (-1 : ℂ) ^ k) * poincareSummandGamma0 k χ m v z := by
  rw [poincareSummandGamma0_def, poincareSummandGamma0_def]
  have hunit : ((χ⁻¹ (gamma0BottomRowUnit ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩) : ℂˣ) : ℂ) =
      (χ (-1) : ℂ) * ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ) := by
    rw [gamma0BottomRowUnit_neg, (neg_one_mul (gamma0BottomRowUnit v)).symm, map_mul, Units.val_mul]
    have hsq : (-1 : (ZMod N)ˣ) * (-1 : (ZMod N)ˣ) = 1 := by simp
    have hinv : χ⁻¹ (-1) = χ (-1) := by
      rw [MonoidHom.inv_apply, inv_eq_iff_mul_eq_one, ← map_mul, hsq, map_one]
    rw [hinv]
  have hlin : ((-v.1 0 : ℂ) * (z : ℂ) + (-v.1 1 : ℂ)) =
      (-1 : ℂ) * ((v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)) := by ring
  have hneg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
    rw [← inv_pow, inv_neg, inv_one]
  have hpow : ((-1 : ℂ) * ((v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ))) ^ (-(k : ℤ)) =
      (-1 : ℂ) ^ k * ((v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)) ^ (-(k : ℤ)) := by
    rw [mul_zpow, zpow_neg, zpow_natCast, hneg1]
  have hexp :
      Complex.exp (2 * Real.pi * I * (m : ℂ) *
        ((liftGamma0 ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩ • z : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * ((liftGamma0 v • z : ℍ) : ℂ)) := by
    rw [Subgroup.smul_def, Subgroup.smul_def, ← neg_SL_smul (liftGamma0 v : SL(2, ℤ)) z]
    exact exp_two_pi_I_smul_eq_of_bottom_row (by simp) (by simp) (m : ℤ) z
  simp only [Pi.neg_apply, Int.cast_neg]
  rw [hunit, hlin, hpow, hexp]
  ring

/-- Sign pairing under `v ↦ -v` when the parity condition `(χ (-1) : ℂ) = (-1 : ℂ) ^ k` holds. -/
theorem poincareSummandGamma0_neg {N : ℕ} (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k) (m : ℕ) (v : gamma0BottomRow N) (z : ℍ) :
    poincareSummandGamma0 k χ m ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩ z =
      poincareSummandGamma0 k χ m v z := by
  rw [poincareSummandGamma0_neg_factor, hpar, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- Odd pairing under `v ↦ -v` when `(χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k`. -/
theorem poincareSummandGamma0_neg_of_parity_ne {N : ℕ} (k : ℕ)
    (χ : (ZMod N)ˣ →* ℂˣ) (hne : (χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k) (m : ℕ)
    (v : gamma0BottomRow N) (z : ℍ) :
    poincareSummandGamma0 k χ m ⟨-v.1, neg_mem_gamma0BottomRow v.2⟩ z =
      -poincareSummandGamma0 k χ m v z := by
  have hsq : ((χ (-1) : ℂ)) ^ 2 = 1 := by
    norm_cast
    rw [← map_pow, neg_one_sq, map_one, Units.val_one]
  have hcases : (χ (-1) : ℂ) = 1 ∨ (χ (-1) : ℂ) = -1 := sq_eq_one_iff.mp hsq
  have hkcases : (-1 : ℂ) ^ k = 1 ∨ (-1 : ℂ) ^ k = -1 := neg_one_pow_eq_or ℂ k
  have hprod : (χ (-1) : ℂ) * (-1 : ℂ) ^ k = -1 := by
    rcases hcases with h1 | h1 <;> rcases hkcases with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; ring
    · rw [h1, h2]; ring
    · exact absurd (h1.trans h2.symm) hne
  rw [poincareSummandGamma0_neg_factor, hprod, neg_one_mul]

theorem norm_poincareSummandGamma0_le {N : ℕ} [NeZero N] (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (v : gamma0BottomRow N) (z : ℍ) :
    ‖poincareSummandGamma0 k χ m v z‖ ≤ ‖EisensteinSeries.eisSummand (k : ℤ) v.1 z‖ := by
  rw [poincareSummandGamma0_eq_mul_eisSummand, norm_mul, norm_mul, norm_unitHom_apply, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_two_pi_I_mul_uhp_le_one m _)

theorem summable_norm_poincareSummandGamma0 {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) (z : ℍ) :
    Summable fun v : gamma0BottomRow N ↦ ‖poincareSummandGamma0 k χ m v z‖ :=
  ((EisensteinSeries.summable_norm_eisSummand (k := (k : ℤ)) (by exact_mod_cast hk) z).subtype
    _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ norm_poincareSummandGamma0_le k χ m v z)

theorem summable_poincareSummandGamma0 {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) (z : ℍ) :
    Summable fun v : gamma0BottomRow N ↦ poincareSummandGamma0 k χ m v z :=
  (summable_norm_poincareSummandGamma0 hk χ m z).of_norm

theorem poincareSummandGamma0_slash_apply {N : ℕ} (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (v : gamma0BottomRow N) (α : ↥(Gamma0 N)) (z : ℍ) :
    poincareSummandGamma0 k χ m v ((α : SL(2, ℤ)) • z) =
      ((χ ((Gamma0Map N).toHomUnits α) : ℂ) *
          (UpperHalfPlane.denom (α : SL(2, ℤ)) z) ^ (k : ℤ)) *
        poincareSummandGamma0 k χ m (gamma0BottomRowEquiv α v) z := by
  rw [poincareSummandGamma0_eq_mul_eisSummand, poincareSummandGamma0_eq_mul_eisSummand]
  have heis := EisensteinSeries.eisSummand_SL2_apply (k : ℤ) v.1 (α : SL(2, ℤ)) z
  have hunit : ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ) =
      (χ ((Gamma0Map N).toHomUnits α) : ℂ) *
        ((χ⁻¹ (gamma0BottomRowUnit (gamma0BottomRowEquiv α v)) : ℂˣ) : ℂ) := by
    have hmul : gamma0BottomRowUnit (gamma0BottomRowEquiv α v) =
        gamma0BottomRowUnit v * (Gamma0Map N).toHomUnits α :=
      gamma0BottomRowUnit_vecMul v α
    have hinv : gamma0BottomRowUnit v =
        gamma0BottomRowUnit (gamma0BottomRowEquiv α v) * ((Gamma0Map N).toHomUnits α)⁻¹ := by
      rw [hmul, mul_inv_cancel_right]
    conv_lhs => rw [hinv]
    rw [map_mul, Units.val_mul, MonoidHom.inv_apply, MonoidHom.inv_apply, map_inv, inv_inv,
      Units.val_inv_eq_inv_val]
    ring
  have hexp :
      Complex.exp (2 * Real.pi * I * (m : ℂ) *
        ((liftGamma0 v • ((α : SL(2, ℤ)) • z) : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (m : ℂ) *
        ((liftGamma0 (gamma0BottomRowEquiv α v) • z : ℍ) : ℂ)) := by
    rw [Subgroup.smul_def, Subgroup.smul_def, ← mul_smul]
    have h10 : ((liftGamma0 v : SL(2, ℤ)) * (α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
        ((liftGamma0 (gamma0BottomRowEquiv α v) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
      rw [liftGamma0_bottom_zero]
      change ∑ j : Fin 2, ((liftGamma0 v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 j *
          ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) j 0 =
        Matrix.vecMul v.1 ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have h11 : ((liftGamma0 v : SL(2, ℤ)) * (α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
        ((liftGamma0 (gamma0BottomRowEquiv α v) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
      rw [liftGamma0_bottom_one]
      change ∑ j : Fin 2, ((liftGamma0 v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 j *
          ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) j 1 =
        Matrix.vecMul v.1 ((α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact exp_two_pi_I_smul_eq_of_bottom_row h10 h11 (m : ℤ) z
  rw [hunit, heis, hexp]
  change _ = _ * (((χ⁻¹ (gamma0BottomRowUnit (gamma0BottomRowEquiv α v)) : ℂˣ) : ℂ) *
    EisensteinSeries.eisSummand (k : ℤ) (v.1 ᵥ* (α : SL(2, ℤ))) z * _)
  ring

/-- The raw (unbundled) level-`N` weight-`k` Nebentypus Poincaré series on `ℍ`. -/
noncomputable def poincareRawGamma0 {N : ℕ} (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (z : ℍ) : ℂ :=
  (2 : ℂ)⁻¹ * ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z

theorem poincareRawGamma0_def {N : ℕ} (k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (z : ℍ) :
    poincareRawGamma0 k χ m z =
      (2 : ℂ)⁻¹ * ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z := by
  unfold poincareRawGamma0; rfl

/-- Nebentypus transformation law of `poincareRawGamma0` under `α ∈ Gamma0 N`. -/
theorem poincareRawGamma0_slash_eq {N k : ℕ} (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) (α : ↥(Gamma0 N)) :
    (poincareRawGamma0 k χ m) ∣[(k : ℤ)] mapGL ℝ (α : SL(2, ℤ)) =
      ((χ ((Gamma0Map N).toHomUnits α) : ℂ) • poincareRawGamma0 k χ m) := by
  ext z
  change ((poincareRawGamma0 k χ m ∣[(k : ℤ)] (α : SL(2, ℤ))) z) =
    (χ ((Gamma0Map N).toHomUnits α) : ℂ) * poincareRawGamma0 k χ m z
  rw [ModularForm.SL_slash_apply, poincareRawGamma0_def, poincareRawGamma0_def]
  simp_rw [poincareSummandGamma0_slash_apply k χ m _ α z]
  rw [tsum_mul_left,
    (gamma0BottomRowEquiv α).tsum_eq (fun v ↦ poincareSummandGamma0 k χ m v z)]
  have hden : UpperHalfPlane.denom (α : SL(2, ℤ)) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (α : SL(2, ℤ)) z
  have hpow : UpperHalfPlane.denom (α : SL(2, ℤ)) z ^ (k : ℤ) *
      UpperHalfPlane.denom (α : SL(2, ℤ)) z ^ (-(k : ℤ)) = 1 := by
    rw [← zpow_add₀ hden, add_neg_cancel, zpow_zero]
  calc (2 : ℂ)⁻¹ * (((χ ((Gamma0Map N).toHomUnits α) : ℂ) *
          UpperHalfPlane.denom (α : SL(2, ℤ)) z ^ (k : ℤ)) *
          ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z) *
        UpperHalfPlane.denom (α : SL(2, ℤ)) z ^ (-(k : ℤ))
      = (χ ((Gamma0Map N).toHomUnits α) : ℂ) *
          ((2 : ℂ)⁻¹ * ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z) *
          (UpperHalfPlane.denom (α : SL(2, ℤ)) z ^ (k : ℤ) *
            UpperHalfPlane.denom (α : SL(2, ℤ)) z ^ (-(k : ℤ))) := by ring
    _ = (χ ((Gamma0Map N).toHomUnits α) : ℂ) *
          ((2 : ℂ)⁻¹ * ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z) := by
        rw [hpow, mul_one]

/-- Specialization of `poincareRawGamma0_slash_eq` to `Γ₁(N)`-invariance. -/
theorem poincareRawGamma0_slash_eq_self_of_mem_Gamma1 {N k : ℕ} (χ : (ZMod N)ˣ →* ℂˣ)
    (m : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    (poincareRawGamma0 k χ m) ∣[(k : ℤ)] mapGL ℝ γ = poincareRawGamma0 k χ m := by
  let α : ↥(Gamma0 N) := ⟨γ, Gamma1_in_Gamma0 N hγ⟩
  have h := poincareRawGamma0_slash_eq (k := k) χ m α
  rwa [(mem_Gamma1_iff_toHomUnits_eq_one α).mp hγ, map_one, Units.val_one, one_smul] at h

private lemma poincareSummandGamma0_extension_differentiableOn {N : ℕ} (k : ℕ)
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) (v : gamma0BottomRow N) :
    DifferentiableOn ℂ (↑ₕ(poincareSummandGamma0 k χ m v)) {z : ℂ | 0 < z.im} := by
  let γ : SL(2, ℤ) := liftGamma0 v
  let a : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ)
  let b : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)
  let c : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)
  let d : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hlin : ∀ z ∈ {z : ℂ | 0 < z.im}, c * z + d ≠ 0 := fun z hz ↦ by
    have h := UpperHalfPlane.denom_ne_zero γ ⟨z, hz⟩
    rw [ModularGroup.denom_apply] at h
    simpa [c, d] using h
  have hexp : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (2 * Real.pi * I * (m : ℂ) * ((a * z + b) / (c * z + d))))
      {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.cexp (DifferentiableOn.const_mul ?_ _)
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) hlin
  refine (((EisensteinSeries.eisSummand_extension_differentiableOn (k : ℤ) v.1).const_mul
    ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ)).mul hexp).congr ?_
  intro z hz
  lift z to ℍ using hz
  simp only [Pi.mul_apply, UpperHalfPlane.comp_ofComplex, poincareSummandGamma0_eq_mul_eisSummand]
  congr 1
  congr 2
  rw [Subgroup.smul_def, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [eq_intCast, Complex.ofReal_intCast, a, b, c, d, γ]

theorem poincareRawGamma0_tendstoLocallyUniformly {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) :
    TendstoLocallyUniformly
      (fun s : Finset (gamma0BottomRow N) ↦ fun z : ℍ ↦
        ∑ v ∈ s, poincareSummandGamma0 k χ m v z)
      (fun z : ℍ ↦ ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z) Filter.atTop := by
  have hk' : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
  have p_sum : Summable fun v : gamma0BottomRow N ↦ ‖v.1‖ ^ (-(k : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow hk').subtype _
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum
    (hu := p_sum.mul_left <| EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)))
    (fun v z hz ↦ ?_)).mono HABK
  refine (norm_poincareSummandGamma0_le k χ m v z).trans ?_
  have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (k : ℝ))
    (by positivity) v.1 hB hz
  simpa only [EisensteinSeries.eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg,
    Int.cast_natCast] using hb

theorem poincareRawGamma0_mdifferentiable {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (m : ℕ) :
    MDiff (poincareRawGamma0 k χ m) := by
  have hsum_loc : TendstoLocallyUniformlyOn
      (fun s : Finset (gamma0BottomRow N) ↦
        ↑ₕ(fun z : ℍ ↦ ∑ v ∈ s, poincareSummandGamma0 k χ m v z))
      (↑ₕ(fun z : ℍ ↦ ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z))
      Filter.atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact poincareRawGamma0_tendstoLocallyUniformly hk χ m
    · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
        mapsTo_range_iff, Set.mem_univ, forall_const]
  have hdiff_sum : DifferentiableOn ℂ
      (↑ₕ(fun z : ℍ ↦ ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z))
      {z : ℂ | 0 < z.im} :=
    hsum_loc.differentiableOn
      (Eventually.of_forall fun s ↦ by
        refine (DifferentiableOn.fun_sum (u := s)
          (A := fun v ↦ poincareSummandGamma0 k χ m v ∘ UpperHalfPlane.ofComplex)
          fun v _ ↦ poincareSummandGamma0_extension_differentiableOn k χ m v).congr
          fun z _ ↦ ?_
        simp only [Function.comp_apply])
      isOpen_upperHalfPlaneSet
  intro τ
  have hdiff : DifferentiableAt ℂ (↑ₕ(poincareRawGamma0 k χ m)) τ.1 := by
    have hdiffOn : DifferentiableOn ℂ (↑ₕ(poincareRawGamma0 k χ m)) {z : ℂ | 0 < z.im} :=
      (hdiff_sum.const_mul (2 : ℂ)⁻¹).congr fun z hz ↦ by
        lift z to ℍ using hz
        simp only [UpperHalfPlane.comp_ofComplex, poincareRawGamma0_def]
    exact hdiffOn.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  convert MDifferentiableAt.comp τ hdiff.mdifferentiableAt τ.mdifferentiable_coe
  exact funext fun z ↦ (UpperHalfPlane.comp_ofComplex (poincareRawGamma0 k χ m) z).symm

/-! ### 3. Cusp Vanishing and `CuspForm` Character-Space Packaging -/

private lemma liftGamma0_mul_bottom {N : ℕ} (v : gamma0BottomRow N) (A : SL(2, ℤ)) :
    (((liftGamma0 v : SL(2, ℤ)) * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
      (v.1 ᵥ* ((A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 0 ∧
    (((liftGamma0 v : SL(2, ℤ)) * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      (v.1 ᵥ* ((A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 := by
  constructor <;>
  · change ∑ j : Fin 2, ((liftGamma0 v : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 j *
      ((A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) j _ = _
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma norm_poincareRawGamma0_slash_le {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) (A : SL(2, ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, 2 ≤ z.im →
      ‖((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) z‖ ≤
        Real.exp (-2 * Real.pi * z.im) + C * z.im⁻¹ ^ ((1 : ℝ) / 2) := by
  have hk52 : (2 : ℝ) < (5 : ℝ) / 2 := by norm_num
  let r0 : ℝ := EisensteinSeries.r ⟨⟨N, 2⟩, two_pos⟩ ^ (-((5 : ℝ) / 2))
  have hr0_nn : 0 ≤ r0 := Real.rpow_nonneg (EisensteinSeries.r_pos _).le _
  have hsumm_x : Summable fun x : Fin 2 → ℤ ↦ r0 * ‖x‖ ^ (-((5 : ℝ) / 2)) :=
    (EisensteinSeries.summable_one_div_norm_rpow hk52).mul_left r0
  refine ⟨∑' x : Fin 2 → ℤ, r0 * ‖x‖ ^ (-((5 : ℝ) / 2)),
    tsum_nonneg fun _ ↦ mul_nonneg hr0_nn (Real.rpow_nonneg (norm_nonneg _) _), fun z hz ↦ ?_⟩
  obtain ⟨n, hn⟩ := ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N)
  let Tpow : SL(2, ℤ) := ModularGroup.T ^ ((N : ℤ) * n)
  let w : ℍ := Tpow • z
  have hw_im : w.im = z.im := by
    change ((ModularGroup.T ^ ((N : ℤ) * n) • z : ℍ) : ℂ).im = z.im
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]; simp
  have hw_strip : w ∈ UpperHalfPlane.verticalStrip (N : ℝ) 2 :=
    UpperHalfPlane.verticalStrip_anti_right (N : ℝ) hz hn
  have hconj_mem : A * Tpow * A⁻¹ ∈ Gamma1 N :=
    Gamma_le_Gamma1 N ((Gamma_normal N).conj_mem Tpow
      (by simpa [Tpow] using ModularGroup_T_pow_mem_Gamma N ((N : ℤ) * n) (dvd_mul_right _ _)) A)
  have hinv_w : ((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) w =
      ((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) z := by
    have h1 : (((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) ∣[(k : ℤ)] Tpow) z =
        ((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) w := by
      rw [ModularForm.SL_slash_apply]
      have hden : UpperHalfPlane.denom Tpow z = 1 := by
        rw [ModularGroup.denom_apply]; simp [Tpow, ModularGroup.coe_T_zpow]
      rw [hden, one_zpow, mul_one]
    have h2 : (((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) ∣[(k : ℤ)] Tpow) z =
        ((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) z := by
      rw [← SlashAction.slash_mul, show A * Tpow = (A * Tpow * A⁻¹) * A by group,
        SlashAction.slash_mul, ModularForm.SL_slash (poincareRawGamma0 k χ m) (A * Tpow * A⁻¹),
        show (↑(A * Tpow * A⁻¹) : GL (Fin 2) ℝ) = mapGL ℝ (A * Tpow * A⁻¹) from rfl,
        poincareRawGamma0_slash_eq_self_of_mem_Gamma1 χ m hconj_mem]
    exact h1.symm.trans h2
  rw [← hinv_w, ModularForm.SL_slash_apply, poincareRawGamma0_def]
  let term : gamma0BottomRow N → ℂ := fun v ↦
    poincareSummandGamma0 k χ m v (A • w) * (UpperHalfPlane.denom A w) ^ (-(k : ℤ))
  have hterm_eq : ∀ v : gamma0BottomRow N, term v =
      ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ) *
        EisensteinSeries.eisSummand (k : ℤ) (v.1 ᵥ* (A : SL(2, ℤ))) w *
        Complex.exp (2 * Real.pi * I * (m : ℂ) *
          (((liftGamma0 v : SL(2, ℤ)) * A) • w : ℍ)) := fun v ↦ by
    dsimp only [term]
    rw [poincareSummandGamma0_eq_mul_eisSummand, EisensteinSeries.eisSummand_SL2_apply,
      Subgroup.smul_def, ← mul_smul]
    have hpow : UpperHalfPlane.denom A w ^ (k : ℤ) * UpperHalfPlane.denom A w ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_add₀ (UpperHalfPlane.denom_ne_zero A w), add_neg_cancel, zpow_zero]
    linear_combination (norm := ring)
      ((χ⁻¹ (gamma0BottomRowUnit v) : ℂˣ) : ℂ) *
        EisensteinSeries.eisSummand (k : ℤ) (v.1 ᵥ* (A : SL(2, ℤ))) w *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * (((liftGamma0 v : SL(2, ℤ)) * A) • w : ℍ)) *
        hpow
  have hsumm_term : Summable (fun v : gamma0BottomRow N ↦ ‖term v‖) := by
    simpa only [term, norm_mul] using
      (summable_norm_poincareSummandGamma0 hk χ m (A • w)).mul_right
        ‖UpperHalfPlane.denom A w ^ (-(k : ℤ))‖
  have hrew : (2 : ℂ)⁻¹ * (∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v (A • w)) *
      UpperHalfPlane.denom A w ^ (-(k : ℤ)) =
      (2 : ℂ)⁻¹ * ∑' v : gamma0BottomRow N, term v := by
    rw [mul_assoc, ← (summable_poincareSummandGamma0 hk χ m (A • w)).tsum_mul_right]
  rw [hrew, norm_mul, norm_inv, Complex.norm_ofNat]
  classical
  let injA : gamma0BottomRow N → (Fin 2 → ℤ) := fun v ↦ v.1 ᵥ* (A : SL(2, ℤ))
  have hinjA : Function.Injective injA := fun v₁ v₂ h ↦ by
    ext i
    have h' := congrArg (fun u : Fin 2 → ℤ ↦ u ᵥ* ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
    have hmul1 : ((A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      (Matrix.SpecialLinearGroup.coe_mul _ _).symm.trans (by rw [mul_inv_cancel]; rfl)
    dsimp only [injA] at h'
    rw [vecMul_vecMul, vecMul_vecMul, hmul1, vecMul_one, vecMul_one] at h'
    exact congrFun h' i
  have hsplit := hsumm_term.tsum_subtype_add_tsum_subtype_compl {v : gamma0BottomRow N | injA v 0 =
    0}
  let e0 : {v : gamma0BottomRow N // v ∈ {v : gamma0BottomRow N | injA v 0 = 0}} → Bool :=
    fun v ↦ decide (injA v.1 1 = 1)
  have hv1_pm : ∀ v : gamma0BottomRow N, injA v 0 = 0 → injA v 1 = 1 ∨ injA v 1 = -1 :=
    fun v hv0 ↦ by
    have hcop := v.2.2.vecMulSL A
    change IsCoprime (injA v 0) (injA v 1) at hcop
    rw [hv0, isCoprime_zero_left] at hcop
    exact Int.isUnit_iff.mp hcop
  have he0_inj : Function.Injective e0 := fun a b hab ↦ by
    have h1 : injA a.1 1 = injA b.1 1 := by
      rcases hv1_pm a.1 a.2 with ha | ha <;> rcases hv1_pm b.1 b.2 with hb | hb
      · rw [ha, hb]
      · simp [e0, ha, hb] at hab
      · simp [e0, ha, hb] at hab
      · rw [ha, hb]
    exact Subtype.ext (hinjA (by ext i; fin_cases i <;> [exact a.2.trans b.2.symm; exact h1]))
  have hle_zero : ∀ v : {v : gamma0BottomRow N // v ∈ {v : gamma0BottomRow N | injA v 0 = 0}},
      ‖term v.1‖ ≤ Real.exp (-2 * Real.pi * z.im) := fun v ↦ by
    have hv0 : injA v.1 0 = 0 := v.2
    have hv1 := hv1_pm v.1 hv0
    rw [hterm_eq v.1, norm_mul, norm_mul, norm_unitHom_apply, one_mul]
    have heis1 : ‖EisensteinSeries.eisSummand (k : ℤ) (injA v.1) w‖ = 1 := by
      dsimp only [EisensteinSeries.eisSummand]
      rw [hv0, Int.cast_zero, zero_mul, zero_add]
      rcases hv1 with h | h <;> simp [h]
    have him : (((liftGamma0 v.1 : SL(2, ℤ)) * A) • w).im = z.im := by
      rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
      obtain ⟨h10, h11⟩ := liftGamma0_mul_bottom v.1 A
      change (((liftGamma0 v.1 : SL(2, ℤ)) * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
          injA v.1 0 at h10
      change (((liftGamma0 v.1 : SL(2, ℤ)) * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
          injA v.1 1 at h11
      rw [h10, h11, hv0, Int.cast_zero, zero_mul, zero_add, hw_im]
      rcases hv1 with h | h <;> simp [h]
    rw [heis1, one_mul, norm_exp_two_pi_I_mul_uhp, him]
    apply Real.exp_le_exp.mpr
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi_z : 0 < 2 * Real.pi * z.im := mul_pos (mul_pos two_pos Real.pi_pos) z.im_pos
    nlinarith
  have hsum_zero : (∑' v : {v : gamma0BottomRow N // v ∈ {v : gamma0BottomRow N | injA v 0 = 0}},
      ‖term v.1‖) ≤ 2 * Real.exp (-2 * Real.pi * z.im) := by
    have h1 := (hsumm_term.subtype _).tsum_le_tsum hle_zero
      ((Summable.of_finite (f := fun _ : Bool ↦ Real.exp (-2 * Real.pi * z.im))).comp_injective
        he0_inj)
    have h2 := tsum_comp_le_tsum_of_inj (f := fun _ : Bool ↦ Real.exp (-2 * Real.pi * z.im))
      Summable.of_finite (fun _ ↦ Real.exp_nonneg _) he0_inj
    refine h1.trans (h2.trans_eq ?_)
    rw [tsum_fintype, Fintype.sum_bool, two_mul]
  let injAc : {v : gamma0BottomRow N // v ∈ ({v : gamma0BottomRow N | injA v 0 = 0}ᶜ)} → Fin 2 →
    ℤ :=
    fun v ↦ injA v.1
  have hinjAc : Function.Injective injAc := fun a b h ↦ Subtype.ext (hinjA h)
  have hle_nz : ∀ v : {v : gamma0BottomRow N // v ∈ ({v : gamma0BottomRow N | injA v 0 = 0}ᶜ)},
      ‖term v.1‖ ≤ (r0 * ‖injAc v‖ ^ (-((5 : ℝ) / 2))) * z.im⁻¹ ^ ((1 : ℝ) / 2) := fun v ↦ by
    have hv0 : injA v.1 0 ≠ 0 := v.2
    rw [hterm_eq v.1, norm_mul, norm_mul, norm_unitHom_apply, one_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_exp_two_pi_I_mul_uhp_le_one m _)).trans ?_
    dsimp only [EisensteinSeries.eisSummand]
    let u : ℝ := ‖((injA v.1 0 : ℤ) : ℂ) * (w : ℂ) + (injA v.1 1 : ℤ)‖
    have hge_im : z.im ≤ u := by
      have habs : (1 : ℝ) ≤ |(injA v.1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
      calc z.im = 1 * w.im := by rw [one_mul, hw_im]
        _ ≤ |(injA v.1 0 : ℝ)| * w.im := mul_le_mul_of_nonneg_right habs w.im_pos.le
        _ = |(((injA v.1 0 : ℤ) : ℂ) * (w : ℂ) + (injA v.1 1 : ℤ)).im| := by
            rw [Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
              Complex.intCast_im, zero_mul, add_zero, abs_mul, show (w : ℂ).im = w.im from rfl,
              abs_of_pos w.im_pos]
        _ ≤ u := Complex.abs_im_le_norm _
    have hu_pos : 0 < u := by linarith [z.im_pos]
    have h52 : u ^ (-((5 : ℝ) / 2)) ≤ r0 * ‖injAc v‖ ^ (-((5 : ℝ) / 2)) := by
      simpa only [u, r0, injAc] using EisensteinSeries.summand_bound_of_mem_verticalStrip
        (k := (5 : ℝ) / 2) (by norm_num) (injA v.1) two_pos hw_strip
    have h12 : u ^ (-((1 : ℝ) / 2)) ≤ z.im⁻¹ ^ ((1 : ℝ) / 2) := by
      rw [Real.inv_rpow z.im_pos.le, ← Real.rpow_neg z.im_pos.le]
      exact Real.rpow_le_rpow_of_nonpos z.im_pos hge_im (by norm_num)
    rw [norm_zpow, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (neg_le_neg (by exact_mod_cast (by omega : 3 ≤ k) : (3 : ℝ) ≤ k))).trans ?_
    rw [show (-(3 : ℝ)) = -((5 : ℝ) / 2) + -((1 : ℝ) / 2) by norm_num, Real.rpow_add hu_pos]
    exact mul_le_mul h52 h12 (Real.rpow_nonneg hu_pos.le _)
      (mul_nonneg hr0_nn (Real.rpow_nonneg (norm_nonneg _) _))
  have hsum_nz : (∑' v : {v : gamma0BottomRow N // v ∈ ({v : gamma0BottomRow N | injA v 0 = 0}ᶜ)},
      ‖term v.1‖) ≤ (∑' x : Fin 2 → ℤ, r0 * ‖x‖ ^ (-((5 : ℝ) / 2))) * z.im⁻¹ ^ ((1 : ℝ) / 2) := by
    have h1 := (hsumm_term.subtype _).tsum_le_tsum hle_nz
      ((hsumm_x.mul_right (z.im⁻¹ ^ ((1 : ℝ) / 2))).comp_injective hinjAc)
    have h2 := tsum_comp_le_tsum_of_inj (hsumm_x.mul_right (z.im⁻¹ ^ ((1 : ℝ) / 2)))
      (fun _ ↦ by positivity) hinjAc
    exact h1.trans (h2.trans_eq (tsum_mul_right))
  have hbound : ∑' v : gamma0BottomRow N, ‖term v‖ ≤
      2 * Real.exp (-2 * Real.pi * z.im) +
        (∑' x : Fin 2 → ℤ, r0 * ‖x‖ ^ (-((5 : ℝ) / 2))) * z.im⁻¹ ^ ((1 : ℝ) / 2) :=
    hsplit ▸ add_le_add hsum_zero hsum_nz
  have hstep := (norm_tsum_le_tsum_norm hsumm_term).trans hbound
  have hnn : 0 ≤ (∑' x : Fin 2 → ℤ, r0 * ‖x‖ ^ (-((5 : ℝ) / 2))) * z.im⁻¹ ^ ((1 : ℝ) / 2) :=
    mul_nonneg (tsum_nonneg fun _ ↦ mul_nonneg hr0_nn (Real.rpow_nonneg (norm_nonneg _) _))
      (by positivity)
  nlinarith

/-- Vanishing at infinity after slashing by any `A : SL(2, ℤ)` when `3 ≤ k` and `1 ≤ m`. -/
theorem isZeroAtImInfty_slash_poincareRawGamma0 {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) (A : SL(2, ℤ)) :
    UpperHalfPlane.IsZeroAtImInfty ((poincareRawGamma0 k χ m) ∣[(k : ℤ)] A) := by
  obtain ⟨C, _, hC⟩ := norm_poincareRawGamma0_slash_le hk χ hm A
  rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter]
  refine squeeze_zero_norm'
    (a := fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im) + C * z.im⁻¹ ^ ((1 : ℝ) / 2))
    (Filter.Eventually.mono (Filter.preimage_mem_comap (Filter.Ici_mem_atTop (2 : ℝ))) hC) ?_
  have h1 : Tendsto (fun z : ℍ ↦ Real.exp (-2 * Real.pi * z.im)) atImInfty (nhds 0) :=
    (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id)).comp tendsto_comap
  have h2 : Tendsto (fun z : ℍ ↦ C * z.im⁻¹ ^ ((1 : ℝ) / 2)) atImInfty (nhds 0) := by
    have hinv : Tendsto (fun y : ℝ ↦ C * y⁻¹ ^ ((1 : ℝ) / 2)) atTop
        (nhds (C * 0 ^ ((1 : ℝ) / 2))) :=
      (tendsto_inv_atTop_zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).const_mul C
    rw [Real.zero_rpow (by norm_num), mul_zero] at hinv
    exact hinv.comp tendsto_comap
  simpa using h1.add h2

theorem poincareRawGamma0_isZeroAtImInfty {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) :
    UpperHalfPlane.IsZeroAtImInfty (poincareRawGamma0 k χ m) := by
  simpa using isZeroAtImInfty_slash_poincareRawGamma0 hk χ hm 1

/-- Splitting `poincareRawGamma0` under `hpar` into the `c = 0` term `exp(2πi m z)` and the
positive-`c` sum. -/
theorem poincareRawGamma0_eq_exp_add_pos_tsum {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k) (m : ℕ) (z : ℍ) :
    poincareRawGamma0 k χ m z =
      Complex.exp (2 * Real.pi * I * (m : ℂ) * (z : ℂ)) +
        ∑' v : {v : gamma0BottomRow N // 0 < v.1 0}, poincareSummandGamma0 k χ m v.1 z := by
  let vpos : gamma0BottomRow N := ⟨![0, 1], zero_one_mem_gamma0BottomRow N⟩
  let vneg : gamma0BottomRow N := ⟨-vpos.1, neg_mem_gamma0BottomRow vpos.2⟩
  have hsum_all := summable_poincareSummandGamma0 hk χ m z
  let S0 : Set (gamma0BottomRow N) := {v | v.1 0 = 0}
  have hsplit1 := (hsum_all.tsum_subtype_add_tsum_subtype_compl S0).symm
  have hzero_term : (∑' v : {v : gamma0BottomRow N // v ∈ S0},
        poincareSummandGamma0 k χ m v.1 z) =
      2 * Complex.exp (2 * Real.pi * I * (m : ℂ) * (z : ℂ)) := by
    let e0 : Bool ≃ {v : gamma0BottomRow N // v ∈ S0} :=
      { toFun := fun b ↦ if b then ⟨vpos, rfl⟩ else ⟨vneg, by simp [S0, vneg, vpos]⟩
        invFun := fun v ↦ decide (v.1.1 1 = 1)
        left_inv := fun b ↦ by
          cases b
          · change decide (vneg.1 1 = 1) = false
            norm_num [vneg, vpos]
          · simp [vpos]
        right_inv := fun v ↦ by
          have hv0 : v.1.1 0 = 0 := v.2
          have hv1 : v.1.1 1 = 1 ∨ v.1.1 1 = -1 := by
            have hcop := v.1.2.2; rw [hv0,
              isCoprime_zero_left] at hcop; exact Int.isUnit_iff.mp hcop
          rcases hv1 with h | h
          · simp only [h, decide_true, ↓reduceIte]; ext i; fin_cases i <;> simp [vpos, hv0, h]
          · simp only [h, show (-1 : ℤ) ≠ 1 by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
            ext i; fin_cases i <;> simp [vneg, vpos, hv0, h] }
    rw [← e0.tsum_eq, tsum_fintype, Fintype.sum_bool]
    have hp : poincareSummandGamma0 k χ m vpos z =
        Complex.exp (2 * Real.pi * I * (m : ℂ) * (z : ℂ)) :=
      poincareSummandGamma0_zero_one k χ m z
    have hn : poincareSummandGamma0 k χ m vneg z =
        Complex.exp (2 * Real.pi * I * (m : ℂ) * (z : ℂ)) := by
      rw [poincareSummandGamma0_neg k χ hpar m vpos z, hp]
    simp only [e0, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
    rw [hp, hn]; ring
  have hnz_split : (∑' v : {v : gamma0BottomRow N // v ∈ S0ᶜ},
        poincareSummandGamma0 k χ m v.1 z) =
      2 * ∑' v : {v : gamma0BottomRow N // 0 < v.1 0}, poincareSummandGamma0 k χ m v.1 z := by
    have hsum_nz : Summable fun v : {v : gamma0BottomRow N // v ∈ S0ᶜ} ↦
        poincareSummandGamma0 k χ m v.1 z := hsum_all.subtype _
    let Ppos : Set {v : gamma0BottomRow N // v ∈ S0ᶜ} := {v | 0 < v.1.1 0}
    have hsp := (hsum_nz.tsum_subtype_add_tsum_subtype_compl Ppos).symm
    let epos : {v : gamma0BottomRow N // 0 < v.1 0} ≃
        {v : {v : gamma0BottomRow N // v ∈ S0ᶜ} // v ∈ Ppos} :=
      { toFun := fun v ↦ ⟨⟨v.1, ne_of_gt v.2⟩, v.2⟩
        invFun := fun v ↦ ⟨v.1.1, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eneg : {v : gamma0BottomRow N // 0 < v.1 0} ≃
        {v : {v : gamma0BottomRow N // v ∈ S0ᶜ} // v ∈ Pposᶜ} :=
      { toFun := fun v ↦ ⟨⟨⟨-v.1.1, neg_mem_gamma0BottomRow v.1.2⟩,
            by change (-v.1.1) 0 ≠ 0; simp; have := v.2; omega⟩,
          by change ¬ 0 < (-v.1.1) 0; simp; omega⟩
        invFun := fun v ↦ ⟨⟨-v.1.1.1, neg_mem_gamma0BottomRow v.1.1.2⟩, by
          have h1 : v.1.1.1 0 ≠ 0 := v.1.2
          have h2 : ¬ 0 < v.1.1.1 0 := v.2
          simp; omega⟩
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun v ↦ by ext i; simp }
    rw [hsp, ← epos.tsum_eq, ← eneg.tsum_eq]
    have hneg_eq : (∑' v : {v : gamma0BottomRow N // 0 < v.1 0},
          poincareSummandGamma0 k χ m (eneg v).1.1 z) =
        ∑' v : {v : gamma0BottomRow N // 0 < v.1 0}, poincareSummandGamma0 k χ m v.1 z :=
      tsum_congr fun v ↦ poincareSummandGamma0_neg k χ hpar m v.1 z
    rw [hneg_eq]
    change (∑' v : {v : gamma0BottomRow N // 0 < v.1 0}, poincareSummandGamma0 k χ m v.1 z) +
      (∑' v : {v : gamma0BottomRow N // 0 < v.1 0}, poincareSummandGamma0 k χ m v.1 z) = _
    ring
  rw [poincareRawGamma0_def, hsplit1, hzero_term, hnz_split]; ring

theorem poincareRawGamma0_eq_zero_of_parity_ne {N : ℕ} (k : ℕ)
    (χ : (ZMod N)ˣ →* ℂˣ) (hne : (χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k) (m : ℕ) (z : ℍ) :
    poincareRawGamma0 k χ m z = 0 := by
  rw [poincareRawGamma0_def]
  have hneg : (∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z) =
      -∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z := by
    calc ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z
        = ∑' v : gamma0BottomRow N,
            poincareSummandGamma0 k χ m (gamma0BottomRowNegEquiv N v) z :=
          ((gamma0BottomRowNegEquiv N).tsum_eq _).symm
      _ = ∑' v : gamma0BottomRow N, -poincareSummandGamma0 k χ m v z :=
          tsum_congr fun v ↦ poincareSummandGamma0_neg_of_parity_ne k χ hne m v z
      _ = -∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z := tsum_neg
  have h2 : (2 : ℂ) * ∑' v : gamma0BottomRow N, poincareSummandGamma0 k χ m v z = 0 := by
    linear_combination hneg
  rw [(mul_eq_zero.mp h2).resolve_left (by norm_num), mul_zero]

/-- The level-`N` weight-`k` Nebentypus Poincaré series $P_{k,\chi,m}^{(N)}$ bundled in
`TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ`. -/
noncomputable def poincareSeriesGamma0Char {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ := by
  let f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) :=
    { toFun := poincareRawGamma0 k χ m
      slash_action_eq' := fun _ hγ ↦ by
        obtain ⟨γ, hγ1, rfl⟩ := hγ
        exact poincareRawGamma0_slash_eq_self_of_mem_Gamma1 χ m hγ1
      holo' := poincareRawGamma0_mdifferentiable hk χ m
      zero_at_cusps' := fun hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        exact isZeroAtImInfty_slash_poincareRawGamma0 hk χ hm γ }
  exact ⟨f, (TauCeti.mem_cuspFormCharSpace_iff_nebentypus (k : ℤ) χ f).mpr fun α ↦
    poincareRawGamma0_slash_eq χ m α⟩

theorem poincareSeriesGamma0Char_coe_eq_poincareRawGamma0 {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) :
    ⇑(poincareSeriesGamma0Char hk χ hm : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) =
      poincareRawGamma0 k χ m := by
  unfold poincareSeriesGamma0Char; rfl

@[simp]
theorem poincareSeriesGamma0Char_apply {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) (z : ℍ) :
    (poincareSeriesGamma0Char hk χ hm : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) z =
      poincareRawGamma0 k χ m z := by
  unfold poincareSeriesGamma0Char; rfl

theorem poincareSeriesGamma0Char_slash_eq {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) (α : ↥(Gamma0 N)) :
    ⇑(poincareSeriesGamma0Char hk χ hm : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) ∣[(k : ℤ)]
        mapGL ℝ (α : SL(2, ℤ)) =
      ((χ ((Gamma0Map N).toHomUnits α) : ℂ) •
        ⇑(poincareSeriesGamma0Char hk χ hm : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))) := by
  rw [poincareSeriesGamma0Char_coe_eq_poincareRawGamma0]
  exact poincareRawGamma0_slash_eq χ m α

theorem poincareSeriesGamma0Char_eq_zero_of_parity_ne {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hne : (χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k) {m : ℕ} (hm : 1 ≤ m) :
    poincareSeriesGamma0Char hk χ hm = 0 := by
  ext z
  simp [poincareRawGamma0_eq_zero_of_parity_ne k χ hne m z]

/-! ### 4. Non-Degeneracy Witnesses -/

private lemma exp_two_pi_I_mul_I (m : ℕ) :
    Complex.exp (2 * Real.pi * I * (m : ℂ) * (UpperHalfPlane.I : ℂ)) =
      (Real.exp (-2 * Real.pi * (m : ℝ)) : ℂ) := by
  have hI : (UpperHalfPlane.I : ℂ) = I := rfl
  rw [hI, show 2 * (Real.pi : ℂ) * I * (m : ℂ) * I = ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) by
    push_cast; linear_combination 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I_sq, Complex.ofReal_exp]

/-- General non-vanishing criterion at $z = i$: under `hpar`, if the positive-$c$ tail sum has norm
strictly smaller than $e^{-2\pi m}$, then $P_{k,\chi,m}^{(N)} \ne 0$. -/
theorem poincareSeriesGamma0Char_ne_zero_of_tail_lt {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) (hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ k) {m : ℕ} (hm : 1 ≤ m)
    (htail : ‖∑' v : {v : gamma0BottomRow N // 0 < v.1 0},
        poincareSummandGamma0 k χ m v.1 UpperHalfPlane.I‖ <
      Real.exp (-2 * Real.pi * (m : ℝ))) :
    poincareSeriesGamma0Char hk χ hm ≠ 0 := by
  intro h0
  have hval : poincareRawGamma0 k χ m UpperHalfPlane.I = 0 := by
    have hz := DFunLike.congr_fun (congrArg (fun f : TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ ↦
      (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))) h0) UpperHalfPlane.I
    simpa [poincareSeriesGamma0Char_apply] using hz
  rw [poincareRawGamma0_eq_exp_add_pos_tsum hk χ hpar m UpperHalfPlane.I,
    exp_two_pi_I_mul_I] at hval
  have heq : (∑' v : {v : gamma0BottomRow N // 0 < v.1 0},
      poincareSummandGamma0 k χ m v.1 UpperHalfPlane.I) =
      -(Real.exp (-2 * Real.pi * (m : ℝ)) : ℂ) := eq_neg_of_add_eq_zero_right hval
  have hnorm : ‖∑' v : {v : gamma0BottomRow N // 0 < v.1 0},
      poincareSummandGamma0 k χ m v.1 UpperHalfPlane.I‖ = Real.exp (-2 * Real.pi * (m : ℝ)) := by
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  linarith

private lemma exp_pi_gt : (231 / 10 : ℝ) < Real.exp Real.pi := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have he1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp3 : (20085 : ℝ) / 1000 < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hpow := pow_lt_pow_left₀ he1 (by positivity) (by decide : 3 ≠ 0)
    linarith [show (27182818283 / 10000000000 : ℝ) ^ 3 > 20085 / 1000 by norm_num]
  have hrem : (11515 / 10000 : ℝ) < Real.exp (Real.pi - 3) := by
    have hsub : (1415 / 10000 : ℝ) ≤ Real.pi - 3 := by linarith
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.pi - 3) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    nlinarith
  rw [show Real.pi = 3 + (Real.pi - 3) by ring, Real.exp_add]; nlinarith

private lemma exp_pi_lt : Real.exp Real.pi < (234 / 10 : ℝ) := by
  have hpi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have he1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp3 : Real.exp 3 < (200856 : ℝ) / 10000 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hpow := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : 3 ≠ 0)
    linarith [show (27182818286 / 10000000000 : ℝ) ^ 3 < 200856 / 10000 by norm_num]
  have hrem : Real.exp (Real.pi - 3) < (10000 / 8584 : ℝ) := by
    have hle := Real.exp_bound_div_one_sub_of_interval (by linarith : 0 ≤ Real.pi - 3)
      (by linarith : Real.pi - 3 < 1)
    have hdiv : 1 / (1 - (Real.pi - 3)) < 1 / (8584 / 10000 : ℝ) :=
      div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
    linarith [show (1 : ℝ) / (8584 / 10000 : ℝ) = 10000 / 8584 by norm_num]
  rw [show Real.pi = 3 + (Real.pi - 3) by ring, Real.exp_add]
  exact (mul_lt_mul'' hexp3 hrem (Real.exp_pos 3).le (Real.exp_pos _).le).trans (by norm_num)

private lemma exp_neg_two_pi_gt : (25 : ℝ) / 13689 < Real.exp (-2 * Real.pi) := by
  have h2 : Real.exp Real.pi ^ 2 < (234 / 10 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ exp_pi_lt (Real.exp_pos _).le (by decide)
  rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.exp_neg,
    show (2 * Real.pi : ℝ) = ((2 : ℕ) : ℝ) * Real.pi by norm_num, Real.exp_nat_mul,
    show (25 : ℝ) / 13689 = ((234 / 10 : ℝ) ^ 2)⁻¹ by norm_num]
  exact inv_strictAnti₀ (pow_pos (Real.exp_pos _) 2) h2

private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < (10 : ℝ) / 231 := by
  rw [Real.exp_neg, show (10 : ℝ) / 231 = ((231 / 10 : ℝ))⁻¹ by norm_num]
  exact inv_strictAnti₀ (by positivity) exp_pi_gt

private lemma norm_vec_le_norm_mul_I_add (x : Fin 2 → ℤ) :
    ‖x‖ ≤ ‖(x 0 : ℂ) * I + (x 1 : ℂ)‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖(x 0 : ℂ) * I + (x 1 : ℂ)‖ ^ 2 := by
    have hnormSq : ‖(x 0 : ℂ) * I + (x 1 : ℂ)‖ ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnormSq, EisensteinSeries.norm_eq_max_natAbs]
    have h0 : ((x 0).natAbs : ℝ) ^ 2 = (x 0 : ℝ) ^ 2 := by
      rw [← Nat.cast_pow, ← Int.cast_natCast ((x 0).natAbs ^ 2), Nat.cast_pow, Int.natAbs_sq,
        Int.cast_pow]
    have h1 : ((x 1).natAbs : ℝ) ^ 2 = (x 1 : ℝ) ^ 2 := by
      rw [← Nat.cast_pow, ← Int.cast_natCast ((x 1).natAbs ^ 2), Nat.cast_pow, Int.natAbs_sq,
        Int.cast_pow]
    rcases max_choice (x 0).natAbs (x 1).natAbs with hm | hm <;> rw [hm]
    · rw [h0]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [h1]; exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg x, norm_nonneg ((x 0 : ℂ) * I + (x 1 : ℂ))]

private lemma hasSum_inv_mul_succ_shift (a : ℕ) (ha : 1 ≤ a) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / (((a + j : ℕ) : ℝ) * ((a + j + 1 : ℕ) : ℝ)))
      (1 / (a : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have htel : ∀ L : ℕ,
      (∑ j ∈ Finset.range L, (1 : ℝ) / (((a + j : ℕ) : ℝ) * ((a + j + 1 : ℕ) : ℝ))) =
        1 / (a : ℝ) - 1 / ((a + L : ℕ) : ℝ) := fun L ↦ by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((a + L : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((a + L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]; ring
  simp_rw [htel]
  have hadd : Tendsto (fun L : ℕ ↦ ((a + L : ℕ) : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil B + 1, fun n hn ↦ by
      have hBn : B ≤ (n : ℝ) :=
        (Nat.le_ceil B).trans (by exact_mod_cast (by omega : Nat.ceil B ≤ n))
      have han : (n : ℝ) ≤ ((a + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n a
      linarith⟩
  simpa [one_div] using
    ((tendsto_const_nhds (x := (1 / (a : ℝ)))).sub ((tendsto_const_nhds (x :=
      (1 : ℝ))).div_atTop hadd))

private lemma tsum_norm_rpow_ge_eq {M k : ℕ} (hM : 2 ≤ M) (hk : 4 ≤ k) :
    (∑' x : {x : Fin 2 → ℤ // (M : ℝ) ≤ ‖x‖}, ‖x.1‖ ^ (-(k : ℝ))) =
      ∑' j : ℕ, 8 * ((M + j : ℕ) : ℝ) * ((M + j : ℕ) : ℝ) ^ (-(k : ℝ)) := by
  have hk2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
  have hsumm_sub : Summable fun x : {x : Fin 2 → ℤ // (M : ℝ) ≤ ‖x‖} ↦ ‖x.1‖ ^ (-(k : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow hk2).subtype _
  let e1 : {x : Fin 2 → ℤ // (M : ℝ) ≤ ‖x‖} ≃ {p : ℤ × ℤ // M ≤ max p.1.natAbs p.2.natAbs} :=
    { toFun := fun x ↦ ⟨(x.1 0, x.1 1), by
        have h := x.2; rw [EisensteinSeries.norm_eq_max_natAbs] at h; exact_mod_cast h⟩
      invFun := fun p ↦ ⟨![p.1.1, p.1.2], by
        rw [EisensteinSeries.norm_eq_max_natAbs]; exact_mod_cast p.2⟩
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  let ebox : {p : ℤ × ℤ // M ≤ max p.1.natAbs p.2.natAbs} ≃
      Σ n : {n : ℕ // M ≤ n}, (Finset.box n : Finset (ℤ × ℤ)) :=
    { toFun := fun p ↦ ⟨⟨max p.1.1.natAbs p.1.2.natAbs, p.2⟩, ⟨p.1, Int.mem_box.mpr rfl⟩⟩
      invFun := fun q ↦ ⟨q.2.1, by have h1 := Int.mem_box.mp q.2.2; have h2 := q.1.2; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨n, _⟩, ⟨p, hp⟩⟩ ↦ by
        have hm : max p.1.natAbs p.2.natAbs = n := Int.mem_box.mp hp; subst hm; rfl }
  let eShift : ℕ ≃ {n : ℕ // M ≤ n} :=
    { toFun := fun j ↦ ⟨M + j, Nat.le_add_right M j⟩
      invFun := fun n ↦ n.1 - M
      left_inv := fun j ↦ by dsimp; omega
      right_inv := fun n ↦ Subtype.ext (by dsimp; have := n.2; omega) }
  let fSig : (Σ n : {n : ℕ // M ≤ n}, (Finset.box n.1 : Finset (ℤ × ℤ))) → ℝ :=
    fun q ↦ (q.1.1 : ℝ) ^ (-(k : ℝ))
  have hsumm_sig : Summable fSig := (e1.trans ebox).summable_iff.mp
    (hsumm_sub.congr fun x ↦ by simp [e1, ebox, fSig, EisensteinSeries.norm_eq_max_natAbs])
  calc ∑' x : {x : Fin 2 → ℤ // (M : ℝ) ≤ ‖x‖}, ‖x.1‖ ^ (-(k : ℝ))
      = ∑' q : (Σ n : {n : ℕ // M ≤ n}, (Finset.box n.1 : Finset (ℤ × ℤ))), fSig q := by
        rw [← (e1.trans ebox).tsum_eq]
        exact tsum_congr fun x ↦ by simp [e1, ebox, fSig, EisensteinSeries.norm_eq_max_natAbs]
    _ = ∑' n : {n : ℕ // M ≤ n}, ∑' _ : (Finset.box n.1 : Finset (ℤ × ℤ)), (n.1 : ℝ) ^ (-(k : ℝ)) :=
        hsumm_sig.tsum_sigma' (fun _ ↦ Summable.of_finite)
    _ = ∑' j : ℕ, 8 * ((M + j : ℕ) : ℝ) * ((M + j : ℕ) : ℝ) ^ (-(k : ℝ)) := by
        rw [← eShift.tsum_eq]
        refine tsum_congr fun j ↦ ?_
        simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
          eShift, Equiv.coe_fn_mk]
        rw [Int.card_box (by omega : M + j ≠ 0)]; push_cast; ring

private lemma tsum_norm_rpow_ge_le {M k : ℕ} (hM : 2 ≤ M) (hk : 4 ≤ k) :
    ∑' x : {x : Fin 2 → ℤ // (M : ℝ) ≤ ‖x‖}, ‖x.1‖ ^ (-(k : ℝ)) ≤
      8 * (M : ℝ) ^ (-((k - 3 : ℕ) : ℝ)) / ((M - 1 : ℕ) : ℝ) := by
  have hterm_le : ∀ j : ℕ, 8 * ((M + j : ℕ) : ℝ) * ((M + j : ℕ) : ℝ) ^ (-(k : ℝ)) ≤
      (8 * (M : ℝ) ^ (-((k - 3 : ℕ) : ℝ))) *
        ((1 : ℝ) / (((M - 1 + j : ℕ) : ℝ) * ((M - 1 + j + 1 : ℕ) : ℝ))) := fun j ↦ by
    have hMj : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M j
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hnpos : (0 : ℝ) < ((M + j : ℕ) : ℝ) := by linarith
    have hk_split : (-(k : ℝ)) = (-1 : ℝ) + (-((k - 3 : ℕ) : ℝ) + (-2 : ℝ)) := by
      rw [Nat.cast_sub (by omega : 3 ≤ k)]; ring
    have hr1 : ((M + j : ℕ) : ℝ) * ((M + j : ℕ) : ℝ) ^ (-(k : ℝ)) =
        ((M + j : ℕ) : ℝ) ^ (-((k - 3 : ℕ) : ℝ)) * ((M + j : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [hk_split, Real.rpow_add hnpos, Real.rpow_add hnpos, Real.rpow_neg_one,
        ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul]
    have hle_k3 : ((M + j : ℕ) : ℝ) ^ (-((k - 3 : ℕ) : ℝ)) ≤ (M : ℝ) ^ (-((k - 3 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hMpos hMj (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hle_2 : ((M + j : ℕ) : ℝ) ^ (-2 : ℝ) ≤
        (1 : ℝ) / (((M - 1 + j : ℕ) : ℝ) * ((M - 1 + j + 1 : ℕ) : ℝ)) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnpos.le, Real.rpow_natCast,
        one_div, inv_le_inv₀ (pow_pos hnpos 2) (by
          exact_mod_cast Nat.mul_pos (by omega : 0 < M - 1 + j) (by omega : 0 < M - 1 + j + 1)),
        show M - 1 + j + 1 = M + j by omega, sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M - 1 + j ≤ M + j)) hnpos.le
    rw [mul_assoc, hr1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hle_k3 hle_2 (by positivity) (by positivity))
      (by norm_num)
  have hhas_rhs : HasSum (fun j : ℕ ↦ (8 * (M : ℝ) ^ (-((k - 3 : ℕ) : ℝ))) *
      ((1 : ℝ) / (((M - 1 + j : ℕ) : ℝ) * ((M - 1 + j + 1 : ℕ) : ℝ))))
      (8 * (M : ℝ) ^ (-((k - 3 : ℕ) : ℝ)) / ((M - 1 : ℕ) : ℝ)) := by
    simpa only [mul_one_div] using
      (hasSum_inv_mul_succ_shift (M - 1) (by omega)).mul_left (8 * (M : ℝ) ^ (-((k - 3 : ℕ) : ℝ)))
  have hsumm_j : Summable fun j : ℕ ↦ 8 * ((M + j : ℕ) : ℝ) * ((M + j : ℕ) : ℝ) ^ (-(k : ℝ)) :=
    hhas_rhs.summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
  rw [tsum_norm_rpow_ge_eq hM hk]
  exact hasSum_le hterm_le hsumm_j.hasSum hhas_rhs

private lemma levelOne_summand_one_zero_at_I :
    poincareSummandGamma0 (N := 1) 12 1 1
      ⟨![1, 0], by simp [mem_gamma0BottomRow_iff, isCoprime_one_left]⟩
      UpperHalfPlane.I = (Real.exp (-2 * Real.pi) : ℂ) := by
  let v : gamma0BottomRow 1 := ⟨![1, 0], by simp [mem_gamma0BottomRow_iff, isCoprime_one_left]⟩
  change poincareSummandGamma0 12 1 1 v UpperHalfPlane.I = _
  rw [poincareSummandGamma0_def]
  have h1 : ((1 : (ZMod 1)ˣ →* ℂˣ)⁻¹ (gamma0BottomRowUnit v) : ℂˣ) = 1 := by
    simp [Subsingleton.elim _ (1 : (ZMod 1)ˣ)]
  have hlin : ((v.1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v.1 1 : ℂ)) ^ (-((12 : ℕ) : ℤ)) = 1 := by
    have hI : ((1 : ℤ) : ℂ) * (UpperHalfPlane.I : ℂ) + ((0 : ℤ) : ℂ) = I := by simp
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hI, _root_.zpow_neg, zpow_natCast, show (12 : ℕ) = 4 * 3 by decide, pow_mul,
      Complex.I_pow_four, one_pow, inv_one]
  have hexp : Complex.exp (2 * Real.pi * I * ((1 : ℕ) : ℂ) *
        ((liftGamma0 v • UpperHalfPlane.I : ℍ) : ℂ)) = (Real.exp (-2 * Real.pi) : ℂ) := by
    rw [Subgroup.smul_def]
    have hS := exp_two_pi_I_smul_eq_of_bottom_row
      (γ₁ := (liftGamma0 v : SL(2, ℤ))) (γ₂ := ModularGroup.S)
      (by simp [v, ModularGroup.coe_S]) (by simp [v, ModularGroup.coe_S]) 1 UpperHalfPlane.I
    have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
      ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [ModularGroup.coe_S, div_I]
    rw [Nat.cast_one, ← Int.cast_one (R := ℂ), hS, hSI]
    simpa using exp_two_pi_I_mul_I 1
  rw [h1, Units.val_one, one_mul, hlin, one_mul, hexp]

private lemma levelOne_norm_summand_one_pm_at_I {d : ℤ} (hd : d = 1 ∨ d = -1) :
    ‖poincareSummandGamma0 (N := 1) 12 1 1
        ⟨![1, d], by simp [mem_gamma0BottomRow_iff, isCoprime_one_left]⟩
        UpperHalfPlane.I‖ = (1 / 64 : ℝ) * Real.exp (-Real.pi) := by
  let v : gamma0BottomRow 1 := ⟨![1, d], by simp [mem_gamma0BottomRow_iff, isCoprime_one_left]⟩
  change ‖poincareSummandGamma0 12 1 1 v UpperHalfPlane.I‖ = _
  rw [poincareSummandGamma0_def, norm_mul, norm_mul, norm_unitHom_apply, one_mul]
  have hns : Complex.normSq ((UpperHalfPlane.I : ℂ) + (d : ℂ)) = 2 := by
    rcases hd with rfl | rfl <;> simp [Complex.normSq_apply] <;> norm_num
  have hnorm1 : ‖((v.1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v.1 1 : ℂ)) ^ (-((12 : ℕ) : ℤ))‖ =
      (1 / 64 : ℝ) := by
    have hnorm : ‖(v.1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (v.1 1 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm]; simpa [v] using hns
    rw [norm_zpow, _root_.zpow_neg, zpow_natCast, show (12 : ℕ) = 2 * 6 by decide, pow_mul, hnorm]
    norm_num
  have him : (liftGamma0 v • UpperHalfPlane.I).im = 1 / 2 := by
    rw [Subgroup.smul_def, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
    simp only [liftGamma0_bottom_zero, liftGamma0_bottom_one, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, one_mul, UpperHalfPlane.I_im, hns]
  rw [hnorm1, norm_exp_two_pi_I_mul_uhp, him, Nat.cast_one, mul_one]
  congr 1; congr 1; ring

private lemma levelOne_shell2_card :
    ((Finset.Icc (1 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
      (fun p ↦ max p.1.natAbs p.2.natAbs = 2)).card = 7 := by
  decide

private lemma tsum_fin2_pos_ge2_le :
    (∑' x : {x : Fin 2 → ℤ // 0 < x 0 ∧ 2 ≤ max (x 0).natAbs (x 1).natAbs},
      ‖x.1‖ ^ (-(12 : ℝ))) ≤ (7 : ℝ) / 4096 + (4 : ℝ) / 19683 := by
  let S := {x : Fin 2 → ℤ // 0 < x 0 ∧ 2 ≤ max (x 0).natAbs (x 1).natAbs}
  let P : Set S := {x : S | max (x.1 0).natAbs (x.1 1).natAbs = 2}
  have hsumm_r : Summable fun x : S ↦ ‖x.1‖ ^ (-(12 : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow (k := (12 : ℝ)) (by norm_num)).subtype _
  have hsplit := (hsumm_r.tsum_subtype_add_tsum_subtype_compl P).symm
  let s2 := (Finset.Icc (1 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
    (fun p ↦ max p.1.natAbs p.2.natAbs = 2)
  let inj2 : {x : S // x ∈ P} → s2 := fun x ↦
    ⟨(x.1.1 0, x.1.1 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by have := x.1.2.1; omega,
        by have h : max (x.1.1 0).natAbs (x.1.1 1).natAbs = 2 := x.2; omega⟩,
        Finset.mem_Icc.mpr ⟨by have h : max (x.1.1 0).natAbs (x.1.1 1).natAbs = 2 := x.2; omega,
        by have h : max (x.1.1 0).natAbs (x.1.1 1).natAbs = 2 := x.2; omega⟩⟩, x.2⟩⟩
  have hinj2 : Function.Injective inj2 := fun a b hab ↦ by
    have hp := congrArg (fun p : s2 ↦ p.1) hab
    ext i; fin_cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  have hbound2 : (∑' x : {x : S // x ∈ P}, ‖x.1.1‖ ^ (-(12 : ℝ))) ≤ (7 : ℝ) / 4096 := by
    have hterm2 : ∀ x : {x : S // x ∈ P}, ‖x.1.1‖ ^ (-(12 : ℝ)) = (1 : ℝ) / 4096 := fun x ↦ by
      have h : max (x.1.1 0).natAbs (x.1.1 1).natAbs = 2 := x.2
      rw [EisensteinSeries.norm_eq_max_natAbs, h]; norm_num
    simp_rw [hterm2]
    refine (tsum_comp_le_tsum_of_inj (f := fun _ : s2 ↦ (1 : ℝ) / 4096) Summable.of_finite
      (fun _ ↦ by norm_num) hinj2).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, levelOne_shell2_card,
      nsmul_eq_mul]
    norm_num
  let inj3 : {x : S // x ∈ Pᶜ} → {y : Fin 2 → ℤ // ((3 : ℕ) : ℝ) ≤ ‖y‖} := fun x ↦
    ⟨x.1.1, by
      have hge := x.1.2.2
      have hne : max (x.1.1 0).natAbs (x.1.1 1).natAbs ≠ 2 := x.2
      rw [EisensteinSeries.norm_eq_max_natAbs]
      exact_mod_cast (by omega : 3 ≤ max (x.1.1 0).natAbs (x.1.1 1).natAbs)⟩
  have hinj3 : Function.Injective inj3 := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun y : {y : Fin 2 → ℤ // ((3 : ℕ) : ℝ) ≤ ‖y‖} ↦ y.1) hab))
  have hsumm3 : Summable fun y : {y : Fin 2 → ℤ // ((3 : ℕ) : ℝ) ≤ ‖y‖} ↦ ‖y.1‖ ^ (-(12 : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow (k := (12 : ℝ)) (by norm_num)).subtype _
  have hbound3 : (∑' x : {x : S // x ∈ Pᶜ}, ‖x.1.1‖ ^ (-(12 : ℝ))) ≤ (4 : ℝ) / 19683 :=
    (tsum_comp_le_tsum_of_inj hsumm3 (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hinj3).trans
      ((tsum_norm_rpow_ge_le (M := 3) (k := 12) (by decide) (by decide)).trans (by norm_num))
  rw [hsplit]
  exact add_le_add hbound2 hbound3

private lemma levelOne_norm_tail_ge2_le :
    (∑' v : {v : gamma0BottomRow 1 // 0 < v.1 0 ∧ 2 ≤ max (v.1 0).natAbs (v.1 1).natAbs},
      ‖poincareSummandGamma0 (N := 1) 12 1 1 v.1 UpperHalfPlane.I‖) ≤
      (7 : ℝ) / 4096 + (4 : ℝ) / 19683 := by
  let S := {v : gamma0BottomRow 1 // 0 < v.1 0 ∧ 2 ≤ max (v.1 0).natAbs (v.1 1).natAbs}
  let T := {x : Fin 2 → ℤ // 0 < x 0 ∧ 2 ≤ max (x 0).natAbs (x 1).natAbs}
  let inj : S → T := fun v ↦ ⟨v.1.1, v.2⟩
  have hinj : Function.Injective inj := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : T ↦ x.1) hab))
  have hsumm_c : Summable fun v : S ↦
      ‖poincareSummandGamma0 (N := 1) 12 1 1 v.1 UpperHalfPlane.I‖ :=
    (summable_norm_poincareSummandGamma0 (N := 1) (by decide : 3 ≤ 12) 1 1
      UpperHalfPlane.I).subtype _
  have hsumm_r : Summable fun x : T ↦ ‖x.1‖ ^ (-(12 : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow (k := (12 : ℝ)) (by norm_num)).subtype _
  have hle : ∀ v : S, ‖poincareSummandGamma0 (N := 1) 12 1 1 v.1 UpperHalfPlane.I‖ ≤
      ‖(inj v).1‖ ^ (-(12 : ℝ)) := fun v ↦ by
    refine (norm_poincareSummandGamma0_le 12 1 1 v.1 UpperHalfPlane.I).trans ?_
    dsimp only [EisensteinSeries.eisSummand, inj]
    rw [norm_zpow, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    have hvpos : (0 : ℝ) < ‖v.1.1‖ := by
      rw [EisensteinSeries.norm_eq_max_natAbs]
      exact_mod_cast (by have := v.2.2; omega : 0 < max (v.1.1 0).natAbs (v.1.1 1).natAbs)
    exact Real.rpow_le_rpow_of_nonpos hvpos
      (by simpa [UpperHalfPlane.coe_I] using norm_vec_le_norm_mul_I_add v.1.1) (by norm_num)
  exact (hsumm_c.tsum_le_tsum hle (hsumm_r.comp_injective hinj)).trans
    ((tsum_comp_le_tsum_of_inj hsumm_r (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hinj).trans
      tsum_fin2_pos_ge2_le)

/- Non-degeneracy witness at level `1`, weight `12`, trivial character, `m = 1`. -/
example :
    poincareSeriesGamma0Char (N := 1) (by decide : 3 ≤ 12) 1 (by decide : 1 ≤ 1) ≠ 0 := by
  intro h0
  have hval : poincareRawGamma0 (N := 1) 12 1 1 UpperHalfPlane.I = 0 := by
    have hz := DFunLike.congr_fun (congrArg (fun f : TauCeti.cuspFormCharSpace (N := 1)
      ((12 : ℕ) : ℤ) 1 ↦ (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) ((12 : ℕ) : ℤ))) h0)
      UpperHalfPlane.I
    rw [poincareSeriesGamma0Char_apply] at hz
    simpa using hz
  have hpar : ((1 : (ZMod 1)ˣ →* ℂˣ) (-1) : ℂ) = (-1 : ℂ) ^ 12 := by simp; norm_num
  rw [poincareRawGamma0_eq_exp_add_pos_tsum (by decide : 3 ≤ 12) 1 hpar 1 UpperHalfPlane.I,
    exp_two_pi_I_mul_I] at hval
  let S1 := {v : gamma0BottomRow 1 // 0 < v.1 0}
  let v10 : S1 := ⟨⟨![1, 0], by simp [mem_gamma0BottomRow_iff, isCoprime_one_left]⟩, one_pos⟩
  let v11 : S1 := ⟨⟨![1, 1], by simp [mem_gamma0BottomRow_iff, isCoprime_one_left]⟩, one_pos⟩
  let v1m1 : S1 := ⟨⟨![1, -1], by simp [mem_gamma0BottomRow_iff, isCoprime_one_left]⟩, one_pos⟩
  have hsumm_pos : Summable fun v : S1 ↦
      poincareSummandGamma0 (N := 1) 12 1 1 v.1 UpperHalfPlane.I :=
    (summable_poincareSummandGamma0 (N := 1) (by decide : 3 ≤ 12) 1 1 UpperHalfPlane.I).subtype _
  classical
  let s3 : Finset S1 := {v10, v11, v1m1}
  have hv10_ne11 : v10 ≠ v11 := fun h ↦ by
    have h1 := congrFun (congrArg (fun x : S1 ↦ x.1.1) h) 1; simp [v10, v11] at h1
  have hv10_ne1m1 : v10 ≠ v1m1 := fun h ↦ by
    have h1 := congrFun (congrArg (fun x : S1 ↦ x.1.1) h) 1; simp [v10, v1m1] at h1
  have hv11_ne1m1 : v11 ≠ v1m1 := fun h ↦ by
    have h1 := congrFun (congrArg (fun x : S1 ↦ x.1.1) h) 1; simp [v11, v1m1] at h1
  have hs3_sum : (∑ v ∈ s3, poincareSummandGamma0 (N := 1) 12 1 1 v.1 UpperHalfPlane.I) =
      (Real.exp (-2 * Real.pi) : ℂ) +
        poincareSummandGamma0 (N := 1) 12 1 1 v11.1 UpperHalfPlane.I +
        poincareSummandGamma0 (N := 1) 12 1 1 v1m1.1 UpperHalfPlane.I := by
    rw [Finset.sum_insert (by simp [hv10_ne11, hv10_ne1m1]), Finset.sum_pair hv11_ne1m1,
      levelOne_summand_one_zero_at_I]
    ring
  have htail_eq :
      poincareSummandGamma0 (N := 1) 12 1 1 v11.1 UpperHalfPlane.I +
        poincareSummandGamma0 (N := 1) 12 1 1 v1m1.1 UpperHalfPlane.I +
        (∑' v : {v : S1 // v ∉ s3}, poincareSummandGamma0 (N := 1) 12 1 1 v.1.1 UpperHalfPlane.I) =
      -(2 * (Real.exp (-2 * Real.pi) : ℂ)) := by
    rw [← hsumm_pos.sum_add_tsum_subtype_compl s3, hs3_sum] at hval
    simp only [Nat.cast_one, mul_one] at hval
    linear_combination hval
  let e2 : {v : S1 // v ∉ s3} ≃
      {v : gamma0BottomRow 1 // 0 < v.1 0 ∧ 2 ≤ max (v.1 0).natAbs (v.1 1).natAbs} :=
    { toFun := fun v ↦ ⟨v.1.1, v.1.2, by
        by_contra hlt
        have hv0 : 0 < v.1.1.1 0 := v.1.2
        have hc1 : v.1.1.1 0 = 1 := by omega
        have hd : v.1.1.1 1 = 0 ∨ v.1.1.1 1 = 1 ∨ v.1.1.1 1 = -1 := by omega
        have hmem : v.1 ∈ s3 := by
          rcases hd with h | h | h
          · exact Finset.mem_insert_self _ _ |>
              Eq.subst (by ext i; fin_cases i <;> simp [v10, hc1, h])
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) |>
              Eq.subst (by ext i; fin_cases i <;> simp [v11, hc1, h])
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) |>
              Eq.subst (by ext i; fin_cases i <;> simp [v1m1, hc1, h])
        exact v.2 hmem⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, fun hmem ↦ by
        simp only [s3, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hge := v.2.2
        rcases hmem with h | h | h
        · rw [congrArg (fun x : S1 ↦ x.1.1) h] at hge; simp [v10] at hge
        · rw [congrArg (fun x : S1 ↦ x.1.1) h] at hge; simp [v11] at hge
        · rw [congrArg (fun x : S1 ↦ x.1.1) h] at hge; simp [v1m1] at hge⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnorm_rest : ‖∑' v : {v : S1 // v ∉ s3},
      poincareSummandGamma0 (N := 1) 12 1 1 v.1.1 UpperHalfPlane.I‖ ≤
      (7 : ℝ) / 4096 + (4 : ℝ) / 19683 := by
    rw [← e2.symm.tsum_eq]
    have hsumm_2 : Summable fun v :
        {v : gamma0BottomRow 1 // 0 < v.1 0 ∧ 2 ≤ max (v.1 0).natAbs (v.1 1).natAbs} ↦
        ‖poincareSummandGamma0 (N := 1) 12 1 1 v.1 UpperHalfPlane.I‖ :=
      (summable_norm_poincareSummandGamma0 (N := 1) (by decide : 3 ≤ 12) 1 1
        UpperHalfPlane.I).subtype _
    exact (norm_tsum_le_tsum_norm hsumm_2).trans levelOne_norm_tail_ge2_le
  have hnorm_lhs : ‖-(2 * (Real.exp (-2 * Real.pi) : ℂ))‖ ≤
      (1 / 32 : ℝ) * Real.exp (-Real.pi) + (7 / 4096 + 4 / 19683) := by
    rw [← htail_eq]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hnorm_rest)
    rw [levelOne_norm_summand_one_pm_at_I (Or.inl rfl),
      levelOne_norm_summand_one_pm_at_I (Or.inr rfl)]
    linarith
  have hnorm_2exp : ‖-(2 * (Real.exp (-2 * Real.pi) : ℂ))‖ = 2 * Real.exp (-2 * Real.pi) := by
    rw [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [hnorm_2exp] at hnorm_lhs
  linarith [exp_neg_two_pi_gt, exp_neg_pi_lt]

/- Non-degeneracy witness at level `7`, odd weight `7`, with a nontrivial odd Nebentypus
character `χ : (ZMod 7)ˣ →* ℂˣ` (`χ (-1) = (-1)^7`). -/
example :
    ∃ (χ : (ZMod 7)ˣ →* ℂˣ), χ ≠ 1 ∧ (χ (-1) : ℂ) = (-1 : ℂ) ^ 7 ∧
      poincareSeriesGamma0Char (N := 7) (by decide : 3 ≤ 7) χ (by decide : 1 ≤ 1) ≠ 0 := by
  let χ0 : (ZMod 7)ˣ →* ℤˣ :=
    { toFun := fun u ↦ if (u : ZMod 7) = 1 ∨ (u : ZMod 7) = 2 ∨ (u : ZMod 7) = 4 then 1 else -1
      map_one' := by decide
      map_mul' := by decide }
  let χ : (ZMod 7)ˣ →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ0
  have hpar : (χ (-1) : ℂ) = (-1 : ℂ) ^ 7 := by
    have h0 : χ0 (-1) = -1 := by decide
    simp only [χ, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, h0, Units.val_neg, Units.val_one, map_neg, map_one]
    norm_num
  have hne1 : χ ≠ 1 := fun h ↦ by
    have hval := congrArg (fun f : (ZMod 7)ˣ →* ℂˣ ↦ (f (-1) : ℂ)) h
    rw [hpar, MonoidHom.one_apply, Units.val_one] at hval
    norm_num at hval
  refine ⟨χ, hne1, hpar, poincareSeriesGamma0Char_ne_zero_of_tail_lt (by decide : 3 ≤ 7) χ hpar
    (by decide : 1 ≤ 1) ?_⟩
  let S1 := {v : gamma0BottomRow 7 // 0 < v.1 0}
  have hsumm_c : Summable fun v : S1 ↦ ‖poincareSummandGamma0 7 χ 1 v.1 UpperHalfPlane.I‖ :=
    (summable_norm_poincareSummandGamma0 (N := 7) (by decide : 3 ≤ 7) χ 1 UpperHalfPlane.I).subtype
      _
  let inj7 : S1 → {x : Fin 2 → ℤ // ((7 : ℕ) : ℝ) ≤ ‖x‖} := fun v ↦
    ⟨v.1.1, by
      have h7 : 7 ≤ v.1.1 0 := Int.le_of_dvd v.2 v.1.2.1
      rw [EisensteinSeries.norm_eq_max_natAbs]
      exact_mod_cast (by omega : 7 ≤ max (v.1.1 0).natAbs (v.1.1 1).natAbs)⟩
  have hinj7 : Function.Injective inj7 := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : {x : Fin 2 → ℤ // ((7 : ℕ) : ℝ) ≤ ‖x‖} ↦ x.1) hab))
  have hsumm7 : Summable fun x : {x : Fin 2 → ℤ // ((7 : ℕ) : ℝ) ≤ ‖x‖} ↦ ‖x.1‖ ^ (-(7 : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow (k := (7 : ℝ)) (by norm_num)).subtype _
  have hle_norm : ∀ v : S1, ‖poincareSummandGamma0 7 χ 1 v.1 UpperHalfPlane.I‖ ≤
      ‖(inj7 v).1‖ ^ (-(7 : ℝ)) := fun v ↦ by
    refine (norm_poincareSummandGamma0_le 7 χ 1 v.1 UpperHalfPlane.I).trans ?_
    dsimp only [EisensteinSeries.eisSummand, inj7]
    rw [norm_zpow, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    have hvpos : (0 : ℝ) < ‖v.1.1‖ := by
      have h2 := (inj7 v).2
      linarith [show (0 : ℝ) < ((7 : ℕ) : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos hvpos
      (by simpa [UpperHalfPlane.coe_I] using norm_vec_le_norm_mul_I_add v.1.1) (by norm_num)
  have hbound : ‖∑' v : S1, poincareSummandGamma0 7 χ 1 v.1 UpperHalfPlane.I‖ ≤
      (4 : ℝ) / 7203 :=
    (norm_tsum_le_tsum_norm hsumm_c).trans
      ((hsumm_c.tsum_le_tsum hle_norm (hsumm7.comp_injective hinj7)).trans
        ((tsum_comp_le_tsum_of_inj hsumm7 (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hinj7).trans
          ((tsum_norm_rpow_ge_le (M := 7) (k := 7) (by decide) (by decide)).trans (by norm_num))))
  have hexp : (4 : ℝ) / 7203 < Real.exp (-2 * Real.pi * ((1 : ℕ) : ℝ)) := by
    simp only [Nat.cast_one, mul_one]; linarith [exp_neg_two_pi_gt]
  exact hbound.trans_lt hexp

end PaperLib.ModularForm


