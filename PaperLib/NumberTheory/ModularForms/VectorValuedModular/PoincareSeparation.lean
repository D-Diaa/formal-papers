module

public import Mathlib.NumberTheory.ModularForms.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension
import TauCeti.Analysis.Complex.Fuchsian.Descent
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.NumberTheory.ModularForms.MulDiscriminant

/-!
# Petersson–Poincaré Point Separation and Function-Field Degree for Modular Curves

For any finite-index subgroup `H ≤ SL(2, ℤ)` (congruence or noncongruence), we construct
elementary Petersson–Poincaré series of weight `12 m`,
$$F_m(\tau) = \sum_{\gamma \in H} \bigl((\gamma \tau - \bar{\tau}_1)
j(\gamma, \tau)\bigr)^{-12m},$$
prove their absolute and locally uniform convergence on `ℍ`, holomorphicity, weight-`12m`
invariance under `H`, and boundedness at all cusps, and descend `F_m / Δ^m` to meromorphic
functions on the compactified modular curve `X(H)`. Comparing normalized moduli along the
unbranched `SL(2, ℤ)`-orbit of `2 i` separates every pair of distinct `H`-orbits for large `m`.

Applying `MeromorphicFunction.finrank_ratFunc_eq_degree_of_pairwise_separated_fiber` yields
`[M(X(H)) : ℂ(j)] = [SL(2, ℤ) : ±H] = deg(X(H) → X(1))`, establishing finite-dimensionality of
`M(X(H))` over `ℂ(j)` for every finite-index subgroup `H ≤ SL(2, ℤ)`.

## Main declarations

* `ModularForm.poincareSummand`, `ModularForm.poincareSeries`: the weight-`12m` Petersson–Poincaré
  series on `H ≤ SL(2, ℤ)`.
* `ModularForm.exists_meromorphicFunction_separating_orbit`: pairwise separation of distinct
  `H`-orbits inside the `SL(2, ℤ)`-orbit of `2 i`.
* `ModularForm.finrank_ratFunc_meromorphicFunction_eq_index_withCenter`:
  `[M(X(H)) : ℂ(j)] = [SL(2, ℤ) : ±H]`.
* `ModularForm.finiteDimensional_ratFunc_meromorphicFunction`: finite-dimensionality of `M(X(H))`
  over `RatFunc ℂ`.

## References

* H. Petersson, *Über eine Metrisierung der ganzen Modulformen*, Jahresber. Deutsch.
  Math.-Verein. **49** (1939), 49–75.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 2.
-/

public noncomputable section

open Complex Filter Function Matrix.SpecialLinearGroup MulAction OnePoint Set Topology
  UpperHalfPlane
open Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
open scoped Manifold MatrixGroups ModularForm Real

open ModularForm

namespace PaperLib.VectorValuedModular

/-! ### 1. Elementary Complex Bounds and the Petersson–Poincaré Summand -/

/-- The weight-`12m` Petersson–Poincaré summand attached to a basepoint `τ₁ ∈ ℍ` and matrix
`γ ∈ SL(2, ℤ)`. -/
def poincareSummand (τ₁ : ℍ) (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  (((γ • τ : ℍ) - starRingEnd ℂ (τ₁ : ℂ)) * UpperHalfPlane.denom γ τ) ^ (-(12 * (m : ℤ)))

/-- Explicit affine formula for the base factor of `poincareSummand`. -/
private lemma poincareFactor_eq (τ₁ : ℍ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) - starRingEnd ℂ (τ₁ : ℂ)) * UpperHalfPlane.denom γ τ =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) -
        starRingEnd ℂ (τ₁ : ℂ) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
  have hden : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  rw [sub_mul]
  congr 1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hden' : (↑((algebraMap ℤ ℝ) (γ 1 0)) : ℂ) * (τ : ℂ) +
      (↑((algebraMap ℤ ℝ) (γ 1 1)) : ℂ) = UpperHalfPlane.denom γ τ := by
    simp [UpperHalfPlane.denom]
  rw [hden', div_mul_cancel₀ _ hden]
  simp

/-- For `u, v ∈ ℍ`, `|u - conj v| ≥ u.im + v.im > v.im`. -/
private lemma im_lt_norm_sub_conj (u v : ℍ) :
    v.im < ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ := by
  have him : ((u : ℂ) - starRingEnd ℂ (v : ℂ)).im = u.im + v.im := by
    simp [Complex.sub_im, Complex.conj_im]
  have hle : u.im + v.im ≤ ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ := by
    rw [← him]
    exact Complex.im_le_norm _
  linarith [u.im_pos]

/-- The base factor of `poincareSummand` never vanishes on `ℍ`. -/
private lemma poincareFactor_ne_zero (τ₁ : ℍ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) - starRingEnd ℂ (τ₁ : ℂ)) * UpperHalfPlane.denom γ τ ≠ 0 := by
  refine mul_ne_zero ?_ (UpperHalfPlane.denom_ne_zero γ τ)
  intro h
  have hlt := im_lt_norm_sub_conj (γ • τ) τ₁
  rw [h, norm_zero] at hlt
  linarith [τ₁.im_pos]

/-- Algebraic identity `|u - conj v|² - 4 u.im v.im = |u - v|²` on `ℍ`. -/
private lemma norm_sub_conj_sq (u v : ℍ) :
    ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ ^ 2 =
      ‖(u : ℂ) - (v : ℂ)‖ ^ 2 + 4 * u.im * v.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.im]
  ring

/-- Normalized kernel ratio `2 √(u.im · v.im) / |u - conj v| ≤ 1`, with equality iff `u = v`. -/
private lemma normalizedKernel_le_one (u v : ℍ) :
    2 * Real.sqrt (u.im * v.im) / ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ ≤ 1 := by
  have hden : 0 < ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ :=
    lt_trans v.im_pos (im_lt_norm_sub_conj u v)
  rw [div_le_one hden]
  have hsq : (2 * Real.sqrt (u.im * v.im)) ^ 2 ≤ ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg u.im_pos.le v.im_pos.le), norm_sub_conj_sq]
    nlinarith [sq_nonneg ‖(u : ℂ) - (v : ℂ)‖]
  nlinarith [norm_nonneg ((u : ℂ) - starRingEnd ℂ (v : ℂ)),
    Real.sqrt_nonneg (u.im * v.im)]

/-- Strict inequality `2 √(u.im · v.im) / |u - conj v| < 1` whenever `u ≠ v`. -/
private lemma normalizedKernel_lt_one {u v : ℍ} (huv : u ≠ v) :
    2 * Real.sqrt (u.im * v.im) / ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ < 1 := by
  have hden : 0 < ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ :=
    lt_trans v.im_pos (im_lt_norm_sub_conj u v)
  rw [div_lt_one hden]
  have hne : (u : ℂ) - (v : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast huv)
  have hpos : 0 < ‖(u : ℂ) - (v : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq : (2 * Real.sqrt (u.im * v.im)) ^ 2 < ‖(u : ℂ) - starRingEnd ℂ (v : ℂ)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg u.im_pos.le v.im_pos.le), norm_sub_conj_sq]
    linarith
  nlinarith [norm_nonneg ((u : ℂ) - starRingEnd ℂ (v : ℂ)),
    Real.sqrt_nonneg (u.im * v.im)]

/-- Transformation of `poincareSummand` under slashing in weight `12m`: slashing by `α` multiplies
`γ` on the right by `α`. -/
private lemma poincareSummand_slash (τ₁ : ℍ) (m : ℕ) (γ α : SL(2, ℤ)) :
    (poincareSummand τ₁ m γ ∣[(12 * (m : ℤ))] α) = poincareSummand τ₁ m (γ * α) := by
  ext τ
  simp only [SL_slash_apply, poincareSummand]
  rw [← mul_zpow, mul_assoc]
  have hcoc : UpperHalfPlane.denom γ (α • τ : ℍ) * UpperHalfPlane.denom α τ =
      UpperHalfPlane.denom (γ * α) τ := by
    have hdα : UpperHalfPlane.denom α τ ≠ 0 := UpperHalfPlane.denom_ne_zero α τ
    have hα_coe : ((α • τ : ℍ) : ℂ) * UpperHalfPlane.denom α τ =
        (α 0 0 : ℂ) * (τ : ℂ) + (α 0 1 : ℂ) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      have hden' : (↑((algebraMap ℤ ℝ) (α 1 0)) : ℂ) * (τ : ℂ) +
          (↑((algebraMap ℤ ℝ) (α 1 1)) : ℂ) = UpperHalfPlane.denom α τ := by
        simp [UpperHalfPlane.denom]
      rw [hden', div_mul_cancel₀ _ hdα]
      simp
    calc UpperHalfPlane.denom γ (α • τ : ℍ) * UpperHalfPlane.denom α τ
        = ((γ 1 0 : ℂ) * ((α • τ : ℍ) : ℂ) + (γ 1 1 : ℂ)) * UpperHalfPlane.denom α τ := by
          simp [UpperHalfPlane.denom]
      _ = (γ 1 0 : ℂ) * (((α • τ : ℍ) : ℂ) * UpperHalfPlane.denom α τ) +
            (γ 1 1 : ℂ) * UpperHalfPlane.denom α τ := by ring
      _ = (γ 1 0 : ℂ) * ((α 0 0 : ℂ) * (τ : ℂ) + (α 0 1 : ℂ)) +
            (γ 1 1 : ℂ) * ((α 1 0 : ℂ) * (τ : ℂ) + (α 1 1 : ℂ)) := by
          rw [hα_coe]; simp [UpperHalfPlane.denom]
      _ = UpperHalfPlane.denom (γ * α) τ := by
          simp [UpperHalfPlane.denom, Matrix.mul_apply, Fin.sum_univ_two]
          ring
  rw [hcoc, ← mul_smul]
  simp only [map_mul]

/-! ### 2. Bottom-Row Parametrization of `SL(2, ℤ)` and Summability -/

/-- The bottom row of `γ ∈ SL(2, ℤ)` as a vector `Fin 2 → ℤ`. -/
private def bottomRow (γ : SL(2, ℤ)) : Fin 2 → ℤ := ![γ 1 0, γ 1 1]

/-- Two matrices in `SL(2, ℤ)` have the same bottom row iff one is a `T^n`-left-translate of the
other. -/
private lemma exists_T_zpow_mul_eq_of_bottomRow_eq {γ₁ γ₂ : SL(2, ℤ)}
    (h : bottomRow γ₁ = bottomRow γ₂) : ∃ n : ℤ, ModularGroup.T ^ n * γ₁ = γ₂ := by
  have hc : γ₁ 1 0 = γ₂ 1 0 := congrFun h 0
  have hd : γ₁ 1 1 = γ₂ 1 1 := congrFun h 1
  have hmul : (γ₂ * γ₁⁻¹) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hc, hd]
    ring
  have hdiag : (γ₂ * γ₁⁻¹) 1 1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hdet := Matrix.SpecialLinearGroup.det_coe γ₁
    rw [Matrix.det_fin_two] at hdet
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, ← hc, ← hd]
    linarith
  have h00 : (γ₂ * γ₁⁻¹) 0 0 = 1 := by
    have hdet := Matrix.SpecialLinearGroup.det_coe (γ₂ * γ₁⁻¹)
    rw [Matrix.det_fin_two, hmul, hdiag] at hdet
    linarith
  refine ⟨(γ₂ * γ₁⁻¹) 0 1, ?_⟩
  have heq : γ₂ * γ₁⁻¹ = ModularGroup.T ^ ((γ₂ * γ₁⁻¹) 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, hmul, hdiag]
  rw [← heq, mul_assoc, inv_mul_cancel, mul_one]

/-- Left multiplication by `T^n` preserves the bottom row. -/
private lemma bottomRow_T_zpow_mul (n : ℤ) (γ : SL(2, ℤ)) :
    bottomRow (ModularGroup.T ^ n * γ) = bottomRow γ := by
  ext i
  fin_cases i <;> simp [bottomRow]

/-- Left multiplication by `T^n` is injective in `n`. -/
private lemma T_zpow_mul_injective (γ : SL(2, ℤ)) :
    Injective fun n : ℤ ↦ ModularGroup.T ^ n * γ := by
  intro n₁ n₂ h
  have h' : ModularGroup.T ^ n₁ = ModularGroup.T ^ n₂ := mul_right_cancel h
  have h01 := congrArg (fun M : SL(2, ℤ) ↦ M 0 1) h'
  simpa [ModularGroup.coe_T_zpow] using h01

/-- Canonical representative `γ₀` for each bottom row `v ∈ range bottomRow`, normalized so that
`0 ≤ (γ₀ • I).re < 1`. -/
private noncomputable def repOfBottomRow (v : Set.range bottomRow) : SL(2, ℤ) :=
  let γ := v.2.choose
  ModularGroup.T ^ (-⌊((γ • UpperHalfPlane.I : ℍ) : ℂ).re⌋) * γ

private lemma bottomRow_repOfBottomRow (v : Set.range bottomRow) :
    bottomRow (repOfBottomRow v) = v.1 := by
  rw [repOfBottomRow, bottomRow_T_zpow_mul]
  exact v.2.choose_spec

private lemma repOfBottomRow_re_bounds (v : Set.range bottomRow) :
    0 ≤ ((repOfBottomRow v • UpperHalfPlane.I : ℍ) : ℂ).re ∧
      ((repOfBottomRow v • UpperHalfPlane.I : ℍ) : ℂ).re < 1 := by
  let γ := v.2.choose
  have hsmul : ((ModularGroup.T ^ (-⌊((γ • UpperHalfPlane.I : ℍ) : ℂ).re⌋) * γ) •
      UpperHalfPlane.I : ℍ) =
      ModularGroup.T ^ (-⌊((γ • UpperHalfPlane.I : ℍ) : ℂ).re⌋) • (γ • UpperHalfPlane.I) :=
    mul_smul _ _ _
  change 0 ≤ (((ModularGroup.T ^ (-⌊((γ • UpperHalfPlane.I : ℍ) : ℂ).re⌋) * γ) •
      UpperHalfPlane.I : ℍ) : ℂ).re ∧
    (((ModularGroup.T ^ (-⌊((γ • UpperHalfPlane.I : ℍ) : ℂ).re⌋) * γ) •
      UpperHalfPlane.I : ℍ) : ℂ).re < 1
  rw [hsmul, UpperHalfPlane.modular_T_zpow_smul]
  simp only [UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re, Int.cast_neg]
  constructor
  · linarith [Int.floor_le ((γ • UpperHalfPlane.I : ℍ) : ℂ).re]
  · linarith [Int.lt_floor_add_one ((γ • UpperHalfPlane.I : ℍ) : ℂ).re]

/-- Bijection `ℤ × range bottomRow ≃ SL(2, ℤ)` given by `(n, v) ↦ T^n * repOfBottomRow v`. -/
private noncomputable def sl2zEquivZProdBottomRow : ℤ × Set.range bottomRow ≃ SL(2, ℤ) :=
  Equiv.ofBijective (fun p ↦ ModularGroup.T ^ p.1 * repOfBottomRow p.2)
    ⟨fun ⟨n₁, v₁⟩ ⟨n₂, v₂⟩ h ↦ by
      have hv : v₁ = v₂ := Subtype.ext <| by
        have hb := congrArg bottomRow h
        simpa [bottomRow_T_zpow_mul, bottomRow_repOfBottomRow] using hb
      subst hv
      exact Prod.ext (T_zpow_mul_injective _ h) rfl,
    fun γ ↦ by
      let v : Set.range bottomRow := ⟨bottomRow γ, γ, rfl⟩
      obtain ⟨n, hn⟩ := exists_T_zpow_mul_eq_of_bottomRow_eq (bottomRow_repOfBottomRow v)
      exact ⟨(n, v), hn⟩⟩

/-- Every bottom row of `γ ∈ SL(2, ℤ)` is nonzero. -/
private lemma bottomRow_ne_zero (γ : SL(2, ℤ)) : bottomRow γ ≠ 0 := by
  intro h
  have h0 : γ 1 0 = 0 := congrFun h 0
  have h1 : γ 1 1 = 0 := congrFun h 1
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two, h0, h1] at hdet
  norm_num at hdet

/-- Distance between `γ • τ` and `γ • I` for `γ ∈ SL(2, ℤ)`. -/
private lemma norm_smul_sub_smul_I (γ : SL(2, ℤ)) (τ : ℍ) :
    ‖((γ • τ : ℍ) : ℂ) - ((γ • UpperHalfPlane.I : ℍ) : ℂ)‖ =
      ‖(τ : ℂ) - Complex.I‖ /
        (‖UpperHalfPlane.denom γ τ‖ * ‖UpperHalfPlane.denom γ UpperHalfPlane.I‖) := by
  have hd1 : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hd2 : UpperHalfPlane.denom γ UpperHalfPlane.I ≠ 0 :=
    UpperHalfPlane.denom_ne_zero γ UpperHalfPlane.I
  have hdiff : ((γ • τ : ℍ) : ℂ) - ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
      ((τ : ℂ) - Complex.I) /
        (UpperHalfPlane.denom γ τ * UpperHalfPlane.denom γ UpperHalfPlane.I) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hden1 : (↑((algebraMap ℤ ℝ) (γ 1 0)) : ℂ) * (τ : ℂ) +
        (↑((algebraMap ℤ ℝ) (γ 1 1)) : ℂ) = UpperHalfPlane.denom γ τ := by
      simp [UpperHalfPlane.denom]
    have hden2 : (↑((algebraMap ℤ ℝ) (γ 1 0)) : ℂ) * (UpperHalfPlane.I : ℂ) +
        (↑((algebraMap ℤ ℝ) (γ 1 1)) : ℂ) = UpperHalfPlane.denom γ UpperHalfPlane.I := by
      simp [UpperHalfPlane.denom]
    rw [hden1, hden2, div_sub_div _ _ hd1 hd2]
    congr 1
    have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
      have h := Matrix.SpecialLinearGroup.det_coe γ
      rw [Matrix.det_fin_two] at h
      exact_mod_cast h
    simp [UpperHalfPlane.denom, UpperHalfPlane.coe_I]
    linear_combination ((τ : ℂ) - Complex.I) * hdet
  rw [hdiff, norm_div, norm_mul]

/-- Lower bound `‖denom γ τ‖ ≥ r_K * ‖bottomRow γ‖` on a vertical strip. -/
private lemma denom_lower_bound_verticalStrip {A B : ℝ} (hB : 0 < B) {τ : ℍ}
    (hτ : τ ∈ verticalStrip A B) (γ : SL(2, ℤ)) :
    EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ * ‖bottomRow γ‖ ≤ ‖UpperHalfPlane.denom γ τ‖ := by
  have h := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (1 : ℝ)) zero_le_one
    (bottomRow γ) hB hτ
  have hden : (bottomRow γ 0 : ℂ) * (τ : ℂ) + (bottomRow γ 1 : ℂ) =
      UpperHalfPlane.denom γ τ := by
    simp [bottomRow, UpperHalfPlane.denom]
  have hne : bottomRow γ ≠ 0 := bottomRow_ne_zero γ
  have hnorm_pos : 0 < ‖bottomRow γ‖ := norm_pos_iff.mpr hne
  have hden_pos : 0 < ‖UpperHalfPlane.denom γ τ‖ :=
    norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
  have hr_pos : 0 < EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ := EisensteinSeries.r_pos _
  simp only [hden, Real.rpow_neg_one] at h
  rw [← mul_inv, inv_le_inv₀ hden_pos (mul_pos hr_pos hnorm_pos)] at h
  linarith

/-- Integer translation bound: for any `y > 0`, `L ≥ 0`, and `p ≥ 2`, the function
`n ↦ max y (|n| - L) ^ (-p)` is summable over `ℤ`. -/
private lemma summable_int_shift_bound {y L : ℝ} (hy : 0 < y) {p : ℕ} (hp : 2 ≤ p) :
    Summable fun n : ℤ ↦ (max y ((|n| : ℝ) - L))⁻¹ ^ p := by
  have htail : Summable fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹ := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < p)
  have hz : Summable fun n : ℤ ↦ ((|n| : ℝ) ^ p)⁻¹ := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine htail.congr fun n ↦ ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine htail.congr fun n ↦ ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  -- Compare with `2^p * |n|^(-p)` for `|n| ≥ 2 * (L + 1)`
  have hbig : ∀ᶠ n : ℤ in Filter.cofinite,
      ‖(max y ((|n| : ℝ) - L))⁻¹ ^ p‖ ≤ ((2 : ℝ) ^ p) * ((|n| : ℝ) ^ p)⁻¹ := by
    let M : ℤ := max 1 (⌈2 * max L 0⌉ + 1)
    have hfin : ({n : ℤ | M < |n|}ᶜ).Finite := by
      have : {n : ℤ | M < |n|}ᶜ ⊆ Set.Icc (-M) M := fun n hn ↦
        abs_le.mp (not_lt.mp hn)
      exact (Set.finite_Icc (-M) M).subset this
    filter_upwards [Filter.mem_cofinite.mpr hfin] with n hn
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
    have hML : 2 * max L 0 + 1 ≤ (M : ℝ) := by
      have h1 : (⌈2 * max L 0⌉ + 1 : ℤ) ≤ M := le_max_right _ _
      have h2 : 2 * max L 0 ≤ (⌈2 * max L 0⌉ : ℝ) := Int.le_ceil _
      have h3 : ((⌈2 * max L 0⌉ + 1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      push_cast at h3
      linarith
    have hn_gt : (M : ℝ) < (|n| : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (|n| : ℝ) := by linarith
    have hhalf : (|n| : ℝ) / 2 ≤ (|n| : ℝ) - L := by
      have : L ≤ max L 0 := le_max_left _ _
      linarith
    have hle : (|n| : ℝ) / 2 ≤ max y ((|n| : ℝ) - L) := hhalf.trans (le_max_right _ _)
    have hinv : (max y ((|n| : ℝ) - L))⁻¹ ≤ ((|n| : ℝ) / 2)⁻¹ :=
      inv_anti₀ (half_pos hn_pos) hle
    have hnn : 0 ≤ (max y ((|n| : ℝ) - L))⁻¹ ^ p :=
      pow_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hy (le_max_left _ _)).le) _
    rw [Real.norm_of_nonneg hnn]
    calc (max y ((|n| : ℝ) - L))⁻¹ ^ p
        ≤ ((|n| : ℝ) / 2)⁻¹ ^ p := by gcongr
      _ = (2 ^ p) * ((|n| : ℝ) ^ p)⁻¹ := by
          rw [inv_div, div_pow, div_eq_mul_inv, mul_comm]
  exact Summable.of_norm_bounded_eventually (hz.mul_left _) hbig

/-- Uniform `M`-test bound for `poincareSummand` on any compact subset `K ⊆ ℍ`. -/
private lemma exists_uniform_summable_bound_of_isCompact (τ₁ : ℍ) {m : ℕ} (hm : 1 ≤ m)
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ u : SL(2, ℤ) → ℝ, Summable u ∧
      ∀ (γ : SL(2, ℤ)), ∀ τ ∈ K, ‖poincareSummand τ₁ m γ τ‖ ≤ u γ := by
  obtain ⟨A, B, hB, hKAB⟩ := subset_verticalStrip_of_isCompact hK
  -- Also bound `‖(τ : ℂ) - I‖` on the compact set `K`
  have hcont : Continuous fun τ : ℍ ↦ ‖(τ : ℂ) - Complex.I‖ :=
    continuous_norm.comp (UpperHalfPlane.continuous_coe.sub continuous_const)
  obtain ⟨R, hR⟩ := (hK.image hcont).isBounded.subset_closedBall 0
  have hR_bound : ∀ τ ∈ K, ‖(τ : ℂ) - Complex.I‖ ≤ max R 0 := fun τ hτ ↦ by
    have hmem : ‖(τ : ℂ) - Complex.I‖ ∈ Metric.closedBall (0 : ℝ) R := hR ⟨τ, hτ, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_left _ _)
  let rK : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  let rI : ℝ := EisensteinSeries.r ⟨⟨0, 1⟩, zero_lt_one⟩
  have hrK : 0 < rK := EisensteinSeries.r_pos _
  have hrI : 0 < rI := EisensteinSeries.r_pos _
  let L : ℝ := 1 + max R 0 / (rK * rI) + ‖(τ₁ : ℂ)‖
  let p : ℕ := 12 * m
  have hp2 : 2 ≤ p := by omega
  have hp3 : (3 : ℤ) ≤ (p : ℤ) := by omega
  -- Build the product majorant on `ℤ × range bottomRow`
  let fZ : ℤ → ℝ := fun n ↦ (max τ₁.im ((|n| : ℝ) - L))⁻¹ ^ p
  let fB : Set.range bottomRow → ℝ := fun v ↦ (rK * ‖v.1‖)⁻¹ ^ p
  have hfZ : Summable fZ := summable_int_shift_bound τ₁.im_pos hp2
  have hfB : Summable fB := by
    have h2 : (2 : ℝ) < (p : ℤ) := by exact_mod_cast (by omega : 2 < p)
    have hsum : Summable fun x : Fin 2 → ℤ ↦ rK⁻¹ ^ p * (‖x‖ ^ (-(p : ℤ) : ℝ)) :=
      (EisensteinSeries.summable_one_div_norm_rpow h2).mul_left (rK⁻¹ ^ p)
    refine (hsum.subtype (· ∈ Set.range bottomRow)).congr fun v ↦ ?_
    simp only [Function.comp_apply, fB, mul_inv, mul_pow, Real.rpow_neg (norm_nonneg _),
      Real.rpow_intCast, zpow_natCast, inv_pow]
  have hprod : Summable fun q : ℤ × Set.range bottomRow ↦ fZ q.1 * fB q.2 :=
    Summable.mul_of_nonneg hfZ hfB
      (fun _ ↦ pow_nonneg (inv_nonneg.mpr (lt_of_lt_of_le τ₁.im_pos (le_max_left _ _)).le) _)
      (fun v ↦ pow_nonneg (inv_nonneg.mpr (mul_nonneg hrK.le (norm_nonneg _))) _)
  refine ⟨fun γ ↦ fZ (sl2zEquivZProdBottomRow.symm γ).1 * fB (sl2zEquivZProdBottomRow.symm γ).2,
    sl2zEquivZProdBottomRow.symm.summable_iff.mpr hprod, fun γ τ hτ ↦ ?_⟩
  set q := sl2zEquivZProdBottomRow.symm γ with hq
  have hγ : γ = ModularGroup.T ^ q.1 * repOfBottomRow q.2 :=
    (sl2zEquivZProdBottomRow.apply_symm_apply γ).symm
  -- Step 1: lower bound `‖denom γ τ‖`
  have hτstrip : τ ∈ verticalStrip A B := hKAB hτ
  have hden_ge : rK * ‖q.2.1‖ ≤ ‖UpperHalfPlane.denom γ τ‖ := by
    have hbr : bottomRow γ = q.2.1 := by
      rw [hγ, bottomRow_T_zpow_mul, bottomRow_repOfBottomRow]
    rw [← hbr]
    exact denom_lower_bound_verticalStrip hB hτstrip γ
  -- Step 2: lower bound `‖γ • τ - conj τ₁‖`
  have hIstrip : UpperHalfPlane.I ∈ verticalStrip 0 1 := by
    simp [verticalStrip]
  have hγ0_den_I : rI * ‖q.2.1‖ ≤ ‖UpperHalfPlane.denom (repOfBottomRow q.2) UpperHalfPlane.I‖ := by
    have hbr := bottomRow_repOfBottomRow q.2
    rw [← hbr]
    exact denom_lower_bound_verticalStrip zero_lt_one hIstrip (repOfBottomRow q.2)
  have hγ0_den_τ : rK * ‖q.2.1‖ ≤ ‖UpperHalfPlane.denom (repOfBottomRow q.2) τ‖ := by
    have hbr := bottomRow_repOfBottomRow q.2
    rw [← hbr]
    exact denom_lower_bound_verticalStrip hB hτstrip (repOfBottomRow q.2)
  have hnorm_v_ge_one : (1 : ℝ) ≤ ‖q.2.1‖ := by
    obtain ⟨γ', hγ'⟩ := q.2.2
    have hne : q.2.1 ≠ 0 := hγ' ▸ bottomRow_ne_zero γ'
    have h01 : q.2.1 0 ≠ 0 ∨ q.2.1 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i; fin_cases i <;> [exact hall.1; exact hall.2]
    rcases h01 with h0 | h1
    · have : (1 : ℝ) ≤ ‖q.2.1 0‖ := by
        rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs h0
      exact this.trans (norm_le_pi_norm q.2.1 0)
    · have : (1 : ℝ) ≤ ‖q.2.1 1‖ := by
        rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs h1
      exact this.trans (norm_le_pi_norm q.2.1 1)
  have hdist_le : ‖((repOfBottomRow q.2 • τ : ℍ) : ℂ) -
      ((repOfBottomRow q.2 • UpperHalfPlane.I : ℍ) : ℂ)‖ ≤ max R 0 / (rK * rI) := by
    rw [norm_smul_sub_smul_I]
    have hprod_ge : rK * rI ≤
        ‖UpperHalfPlane.denom (repOfBottomRow q.2) τ‖ *
          ‖UpperHalfPlane.denom (repOfBottomRow q.2) UpperHalfPlane.I‖ := by
      have h1 : rK ≤ ‖UpperHalfPlane.denom (repOfBottomRow q.2) τ‖ :=
        calc rK = rK * 1 := (mul_one _).symm
          _ ≤ rK * ‖q.2.1‖ := mul_le_mul_of_nonneg_left hnorm_v_ge_one hrK.le
          _ ≤ _ := hγ0_den_τ
      have h2 : rI ≤ ‖UpperHalfPlane.denom (repOfBottomRow q.2) UpperHalfPlane.I‖ :=
        calc rI = rI * 1 := (mul_one _).symm
          _ ≤ rI * ‖q.2.1‖ := mul_le_mul_of_nonneg_left hnorm_v_ge_one hrI.le
          _ ≤ _ := hγ0_den_I
      exact mul_le_mul h1 h2 hrI.le (norm_nonneg _)
    exact div_le_div₀ (le_max_right R 0) (hR_bound τ hτ) (mul_pos hrK hrI) hprod_ge
  have hre_bound : |(((repOfBottomRow q.2 • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)).re| ≤ L := by
    have hre1 : |((repOfBottomRow q.2 • UpperHalfPlane.I : ℍ) : ℂ).re| ≤ 1 := by
      rw [abs_le]
      have ⟨h0, h1⟩ := repOfBottomRow_re_bounds q.2
      constructor <;> linarith
    have hre2 : |((repOfBottomRow q.2 • τ : ℍ) : ℂ).re -
        ((repOfBottomRow q.2 • UpperHalfPlane.I : ℍ) : ℂ).re| ≤ max R 0 / (rK * rI) := by
      calc |((repOfBottomRow q.2 • τ : ℍ) : ℂ).re -
              ((repOfBottomRow q.2 • UpperHalfPlane.I : ℍ) : ℂ).re|
          = |(((repOfBottomRow q.2 • τ : ℍ) : ℂ) -
              ((repOfBottomRow q.2 • UpperHalfPlane.I : ℍ) : ℂ)).re| := by simp
        _ ≤ ‖((repOfBottomRow q.2 • τ : ℍ) : ℂ) -
              ((repOfBottomRow q.2 • UpperHalfPlane.I : ℍ) : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ max R 0 / (rK * rI) := hdist_le
    have hre3 : |(starRingEnd ℂ (τ₁ : ℂ)).re| ≤ ‖(τ₁ : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (τ₁ : ℂ)
    let a : ℝ := ((repOfBottomRow q.2 • UpperHalfPlane.I : ℍ) : ℂ).re
    let b : ℝ := ((repOfBottomRow q.2 • τ : ℍ) : ℂ).re
    let c : ℝ := (starRingEnd ℂ (τ₁ : ℂ)).re
    have htri : |b - c| ≤ |a| + |b - a| + |c| := by
      calc |b - c| = |(a + (b - a)) + (-c)| := by ring_nf
        _ ≤ |a + (b - a)| + |-c| := abs_add_le _ _
        _ ≤ (|a| + |b - a|) + |c| := by rw [abs_neg]; gcongr; exact abs_add_le _ _
    have htri' : |(((repOfBottomRow q.2 • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)).re| ≤
        |a| + |b - a| + |c| := by
      simpa only [Complex.sub_re, b, c] using htri
    dsimp only [L]
    linarith
  have hshift_ge : max τ₁.im ((|q.1| : ℝ) - L) ≤ ‖((γ • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖ := by
    refine max_le (im_lt_norm_sub_conj (γ • τ) τ₁).le ?_
    have hsmul : ((γ • τ : ℍ) : ℂ) = (q.1 : ℂ) + ((repOfBottomRow q.2 • τ : ℍ) : ℂ) := by
      rw [hγ, mul_smul, UpperHalfPlane.modular_T_zpow_smul]
      simp [UpperHalfPlane.coe_vadd]
    have hre : (((γ • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)).re =
        (q.1 : ℝ) + (((repOfBottomRow q.2 • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)).re := by
      rw [hsmul]; simp [add_sub_assoc]
    have h1 : (|q.1| : ℝ) - L ≤ |(((γ • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)).re| := by
      rw [hre]
      let x : ℝ := (((repOfBottomRow q.2 • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)).re
      have habs : |(q.1 : ℝ)| - |x| ≤ |(q.1 : ℝ) + x| := by
        have h := abs_sub_abs_le_abs_sub (q.1 : ℝ) (-x)
        rw [sub_neg_eq_add, abs_neg] at h
        exact h
      linarith
    exact h1.trans (Complex.abs_re_le_norm _)
  -- Step 3: combine bounds
  have hpos1 : 0 < max τ₁.im ((|q.1| : ℝ) - L) := lt_of_lt_of_le τ₁.im_pos (le_max_left _ _)
  have hpos2 : 0 < rK * ‖q.2.1‖ := mul_pos hrK (lt_of_lt_of_le zero_lt_one hnorm_v_ge_one)
  have hprod_bound : max τ₁.im ((|q.1| : ℝ) - L) * (rK * ‖q.2.1‖) ≤
      ‖(((γ • τ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)) * UpperHalfPlane.denom γ τ‖ := by
    rw [norm_mul]
    exact mul_le_mul hshift_ge hden_ge hpos2.le (norm_nonneg _)
  simp only [poincareSummand, norm_zpow, zpow_neg, ← inv_zpow, fZ, fB]
  rw [show (12 * (m : ℤ)) = ((p : ℕ) : ℤ) by simp [p], zpow_natCast, ← mul_pow, ← mul_inv, ← hq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [norm_inv] using inv_anti₀ (mul_pos hpos1 hpos2) hprod_bound) p

/-- Pointwise norm summability of `poincareSummand` over all of `SL(2, ℤ)`. -/
private lemma summable_norm_poincareSummand (τ₁ : ℍ) {m : ℕ} (hm : 1 ≤ m) (τ : ℍ) :
    Summable fun γ : SL(2, ℤ) ↦ ‖poincareSummand τ₁ m γ τ‖ := by
  obtain ⟨u, hu, hle⟩ := exists_uniform_summable_bound_of_isCompact τ₁ hm isCompact_singleton
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ hle γ τ rfl)

/-- For any `τ₁ ∈ ℍ` and `m ≥ 1`, the total sum `∑_{γ ∈ SL(2, ℤ)} ‖poincareSummand τ₁ m γ τ‖` is
bounded for `τ.im ≥ 1`. -/
private lemma exists_bound_tsum_norm_poincareSummand (τ₁ : ℍ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ τ : ℍ, 1 ≤ τ.im →
      ∑' γ : SL(2, ℤ), ‖poincareSummand τ₁ m γ τ‖ ≤ C := by
  let p : ℕ := 12 * m
  have hp2 : 2 ≤ p := by omega
  have hC1_sum : Summable fun j : ℤ ↦ (max τ₁.im ((|j| : ℝ) - 1))⁻¹ ^ p :=
    summable_int_shift_bound τ₁.im_pos hp2
  let C1 : ℝ := ∑' j : ℤ, (max τ₁.im ((|j| : ℝ) - 1))⁻¹ ^ p
  have hC1_nonneg : 0 ≤ C1 :=
    tsum_nonneg fun _ ↦
      pow_nonneg (inv_nonneg.mpr (lt_of_lt_of_le τ₁.im_pos (le_max_left _ _)).le) _
  let r0 : ℝ := EisensteinSeries.r ⟨⟨1, 1⟩, zero_lt_one⟩
  have hr0 : 0 < r0 := EisensteinSeries.r_pos _
  have h2 : (2 : ℝ) < (p : ℤ) := by exact_mod_cast (by omega : 2 < p)
  have hB_sum : Summable fun x : Fin 2 → ℤ ↦ (r0⁻¹ ^ p) * (‖x‖ ^ (-(p : ℤ) : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow h2).mul_left (r0⁻¹ ^ p)
  let C2 : ℝ := ∑' x : Fin 2 → ℤ, (r0⁻¹ ^ p) * (‖x‖ ^ (-(p : ℤ) : ℝ))
  refine ⟨C1 * C2, fun τ hτim ↦ ?_⟩
  -- Shift `τ` by `T ^ (-⌊τ.re⌋)` into `verticalStrip 1 1` without changing the full `SL(2, ℤ)` sum
  let k : ℤ := -⌊(τ : ℂ).re⌋
  let τ' : ℍ := ModularGroup.T ^ k • τ
  have hτ'_eq : τ' = (k : ℝ) +ᵥ τ := UpperHalfPlane.modular_T_zpow_smul τ k
  have hτ'_strip : τ' ∈ verticalStrip 1 1 := by
    have hre : τ'.re = (τ : ℂ).re - ⌊(τ : ℂ).re⌋ := by
      rw [hτ'_eq]
      simp [k, sub_eq_add_neg, add_comm]
    have him : τ'.im = τ.im := by
      rw [hτ'_eq]
      simp
    refine ⟨?_, by linarith⟩
    rw [hre, abs_le]
    constructor
    · linarith [Int.floor_le (τ : ℂ).re]
    · linarith [Int.lt_floor_add_one (τ : ℂ).re]
  have hshift_eq : (∑' γ : SL(2, ℤ), ‖poincareSummand τ₁ m γ τ‖) =
      ∑' γ : SL(2, ℤ), ‖poincareSummand τ₁ m γ τ'‖ := by
    let e : SL(2, ℤ) ≃ SL(2, ℤ) := Equiv.mulRight (ModularGroup.T ^ k)
    rw [← e.tsum_eq]
    congr 1; funext γ
    have h := congrFun (poincareSummand_slash τ₁ m γ (ModularGroup.T ^ k)) τ
    have hT := ModularGroup.coe_T_zpow k
    have h10 : ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rw [hT]; simp
    have h11 : ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      rw [hT]; simp
    have hdenT : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (ModularGroup.T ^ k : SL(2, ℤ)))) τ =
          1 := by
      rw [UpperHalfPlane.denom]
      change (((((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) : ℂ) *
          (τ : ℂ) +
        (((((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) : ℂ) = 1
      rw [h10, h11]
      norm_num
    rw [SL_slash_apply, hdenT, one_zpow, mul_one] at h
    exact congrArg norm h.symm
  rw [hshift_eq]
  -- Reindex over `(v, n) : range bottomRow × ℤ`
  let eProd : Set.range bottomRow × ℤ ≃ SL(2, ℤ) :=
    (Equiv.prodComm _ _).trans sl2zEquivZProdBottomRow
  have hsum_prod : Summable fun q : Set.range bottomRow × ℤ ↦
      ‖poincareSummand τ₁ m (eProd q) τ'‖ :=
    eProd.summable_iff.mpr (summable_norm_poincareSummand τ₁ hm τ')
  rw [← eProd.tsum_eq, hsum_prod.tsum_prod' hsum_prod.prod_factor]
  -- Bound the inner sum over `n : ℤ` uniformly by `C1 * (r0 * ‖v‖)⁻¹ ^ p`
  have hinner : ∀ v : Set.range bottomRow,
      (∑' n : ℤ, ‖poincareSummand τ₁ m (eProd (v, n)) τ'‖) ≤
        C1 * ((r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ))) := by
    intro v
    let x0 : ℝ := (((repOfBottomRow v • τ' : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)).re
    let s0 : ℤ := ⌊x0⌋
    let eZ : ℤ ≃ ℤ := Equiv.addRight (-s0)
    have hden_ge : r0 * ‖v.1‖ ≤ ‖UpperHalfPlane.denom (repOfBottomRow v) τ'‖ := by
      have hbr := bottomRow_repOfBottomRow v
      rw [← hbr]
      exact denom_lower_bound_verticalStrip zero_lt_one hτ'_strip (repOfBottomRow v)
    have hnorm_v_pos : 0 < ‖v.1‖ := by
      obtain ⟨γ', hγ'⟩ := v.2
      exact norm_pos_iff.mpr (hγ' ▸ bottomRow_ne_zero γ')
    have hden_inv : (‖UpperHalfPlane.denom (repOfBottomRow v) τ'‖)⁻¹ ^ p ≤
        (r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ)) := by
      have h1 : (‖UpperHalfPlane.denom (repOfBottomRow v) τ'‖)⁻¹ ≤ (r0 * ‖v.1‖)⁻¹ :=
        inv_anti₀ (mul_pos hr0 hnorm_v_pos) hden_ge
      calc (‖UpperHalfPlane.denom (repOfBottomRow v) τ'‖)⁻¹ ^ p
          ≤ (r0 * ‖v.1‖)⁻¹ ^ p := by gcongr
        _ = (r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ)) := by
            rw [mul_inv, mul_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_intCast, zpow_natCast,
              inv_pow, inv_pow]
    have hterm : ∀ j : ℤ,
        ‖poincareSummand τ₁ m (eProd (v, eZ j)) τ'‖ ≤
          (max τ₁.im ((|j| : ℝ) - 1))⁻¹ ^ p * ((r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ))) := by
      intro j
      have heProd_eq : eProd (v, eZ j) = ModularGroup.T ^ (eZ j) * repOfBottomRow v := rfl
      have hden_eq : UpperHalfPlane.denom (eProd (v, eZ j)) τ' =
          UpperHalfPlane.denom (repOfBottomRow v) τ' := by
        have hbr : bottomRow (eProd (v, eZ j)) = bottomRow (repOfBottomRow v) := by
          rw [heProd_eq, bottomRow_T_zpow_mul]
        have h0 := congrFun hbr 0
        have h1 := congrFun hbr 1
        simp only [bottomRow, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        simp [UpperHalfPlane.denom, h0, h1]
      have hshift : max τ₁.im ((|j| : ℝ) - 1) ≤
          ‖((eProd (v, eZ j) • τ' : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖ := by
        refine max_le (im_lt_norm_sub_conj _ τ₁).le ?_
        have hsmul : ((eProd (v, eZ j) • τ' : ℍ) : ℂ) =
            ((eZ j : ℤ) : ℂ) + ((repOfBottomRow v • τ' : ℍ) : ℂ) := by
          rw [heProd_eq, mul_smul, UpperHalfPlane.modular_T_zpow_smul]
          simp [UpperHalfPlane.coe_vadd]
        have hre : (((eProd (v, eZ j) • τ' : ℍ) : ℂ) -
            starRingEnd ℂ (τ₁ : ℂ)).re = (j : ℝ) + (x0 - s0) := by
          rw [hsmul]
          simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.intCast_re, eZ,
            Equiv.coe_addRight, Int.cast_add, Int.cast_neg, x0, s0]
          ring
        have hr01 : 0 ≤ x0 - (s0 : ℝ) ∧ x0 - (s0 : ℝ) < 1 :=
          ⟨sub_nonneg.mpr (Int.floor_le x0), by linarith [Int.lt_floor_add_one x0]⟩
        have habs_r : |x0 - (s0 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h1 : (|j| : ℝ) - 1 ≤ |(j : ℝ) + (x0 - (s0 : ℝ))| := by
          have := abs_sub_abs_le_abs_sub (j : ℝ) (-(x0 - (s0 : ℝ)))
          rw [sub_neg_eq_add, abs_neg] at this
          linarith
        rw [← hre] at h1
        exact h1.trans (Complex.abs_re_le_norm _)
      have hpos1 : 0 < max τ₁.im ((|j| : ℝ) - 1) := lt_of_lt_of_le τ₁.im_pos (le_max_left _ _)
      have hinv1 : (‖((eProd (v, eZ j) • τ' : ℍ) : ℂ) -
          starRingEnd ℂ (τ₁ : ℂ)‖)⁻¹ ^ p ≤ (max τ₁.im ((|j| : ℝ) - 1))⁻¹ ^ p := by
        have := inv_anti₀ hpos1 hshift
        gcongr
      simp only [poincareSummand, hden_eq]
      rw [show -(12 * (m : ℤ)) = -((p : ℕ) : ℤ) by simp [p], zpow_neg, zpow_natCast,
        norm_inv, norm_pow, norm_mul, mul_pow, mul_inv, ← inv_pow, ← inv_pow]
      exact mul_le_mul hinv1 hden_inv (by positivity) (by positivity)
    rw [← eZ.tsum_eq]
    calc (∑' j : ℤ, ‖poincareSummand τ₁ m (eProd (v, eZ j)) τ'‖)
        ≤ ∑' j : ℤ, (max τ₁.im ((|j| : ℝ) - 1))⁻¹ ^ p *
            ((r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ))) :=
          ((hsum_prod.comp_injective fun j₁ j₂ h ↦ by
            simpa using eZ.injective (congrArg Prod.snd h)).tsum_le_tsum hterm
            (hC1_sum.mul_right _))
      _ = C1 * ((r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ))) := tsum_mul_right
  have houter_sum : Summable fun v : Set.range bottomRow ↦
      ∑' n : ℤ, ‖poincareSummand τ₁ m (eProd (v, n)) τ'‖ :=
    ((hB_sum.subtype _).mul_left C1).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hinner
  calc (∑' v : Set.range bottomRow,
          ∑' n : ℤ, ‖poincareSummand τ₁ m (eProd (v, n)) τ'‖)
      ≤ ∑' v : Set.range bottomRow, C1 * ((r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ))) :=
        houter_sum.tsum_le_tsum hinner ((hB_sum.subtype _).mul_left C1)
    _ = C1 * ∑' v : Set.range bottomRow, (r0⁻¹ ^ p) * (‖v.1‖ ^ (-(p : ℤ) : ℝ)) := tsum_mul_left
    _ ≤ C1 * C2 := by
        gcongr
        exact hB_sum.tsum_subtype_le (fun x ↦ (r0⁻¹ ^ p) * (‖x‖ ^ (-(p : ℤ) : ℝ)))
          (Set.range bottomRow) (fun _ ↦ by positivity)

/-! ### 3. The Petersson–Poincaré Series on a Subgroup `H ≤ SL(2, ℤ)` -/

/-- The weight-`12m` Petersson–Poincaré series on a subgroup `H ≤ SL(2, ℤ)` centered at `τ₁ ∈ ℍ`. -/
def poincareSeries (H : Subgroup SL(2, ℤ)) (τ₁ : ℍ) (m : ℕ) (τ : ℍ) : ℂ :=
  ∑' γ : H, poincareSummand τ₁ m γ τ

/-- Weight-`12m` invariance of `poincareSeries H τ₁ m` under `H`. -/
theorem poincareSeries_slash (H : Subgroup SL(2, ℤ)) (τ₁ : ℍ) (m : ℕ) {δ : SL(2, ℤ)}
    (hδ : δ ∈ H) :
    (poincareSeries H τ₁ m ∣[(12 * (m : ℤ))] δ) = poincareSeries H τ₁ m := by
  ext τ
  simp only [SL_slash_apply, poincareSeries]
  rw [← tsum_mul_right]
  let e : H ≃ H := Equiv.mulRight ⟨δ, hδ⟩
  rw [← e.tsum_eq (fun γ : H ↦ poincareSummand τ₁ m γ τ)]
  congr 1; funext γ
  have h := congrFun (poincareSummand_slash τ₁ m γ δ) τ
  simpa [SL_slash_apply, e] using h

/-- Holomorphicity of `poincareSeries H τ₁ m` on `ℍ` for `m ≥ 1`. -/
theorem mdifferentiable_poincareSeries (H : Subgroup SL(2, ℤ)) (τ₁ : ℍ) {m : ℕ} (hm : 1 ≤ m) :
    MDiff (poincareSeries H τ₁ m) := by
  have hloc : TendstoLocallyUniformly
      (fun s : Finset H ↦ fun τ : ℍ ↦ ∑ γ ∈ s, poincareSummand τ₁ m γ τ)
      (poincareSeries H τ₁ m) Filter.atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨u, hu, hle⟩ := exists_uniform_summable_bound_of_isCompact τ₁ hm hK
    exact tendstoUniformlyOn_tsum (hu.subtype (· ∈ H)) fun γ τ hτ ↦ hle γ τ hτ
  have hlocOn : TendstoLocallyUniformlyOn
      (fun s : Finset H ↦ ↑ₕ(fun τ : ℍ ↦ ∑ γ ∈ s, poincareSummand τ₁ m γ τ))
      (↑ₕ(poincareSeries H τ₁ m)) Filter.atTop {z : ℂ | 0 < z.im} := by
    have hcont : ContinuousOn ofComplex {z : ℂ | 0 < z.im} := fun z hz ↦
      (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) hz).continuousAt.continuousWithinAt
    exact (tendstoLocallyUniformlyOn_univ.mpr hloc).comp _ (fun _ _ ↦ Set.mem_univ _) hcont
  have hterm_diff (γ : SL(2, ℤ)) :
      DifferentiableOn ℂ (↑ₕ(poincareSummand τ₁ m γ)) {z : ℂ | 0 < z.im} := by
    let lin : ℂ → ℂ := fun z ↦
      ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) - starRingEnd ℂ (τ₁ : ℂ) * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ lin z ^ (-(12 * (m : ℤ)))) {z : ℂ | 0 < z.im} := by
      refine DifferentiableOn.zpow (by fun_prop) (Or.inl fun z hz ↦ ?_)
      lift z to ℍ using hz
      dsimp only [lin]
      rw [← poincareFactor_eq]
      exact poincareFactor_ne_zero τ₁ γ z
    refine hdiff.congr fun z hz ↦ ?_
    lift z to ℍ using hz
    rw [comp_ofComplex, poincareSummand, poincareFactor_eq]
  intro τ
  suffices DifferentiableAt ℂ (↑ₕ(poincareSeries H τ₁ m)) τ.1 by
    convert MDifferentiableAt.comp τ this.mdifferentiableAt τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (poincareSeries H τ₁ m) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact hlocOn.differentiableOn
    (Eventually.of_forall fun s ↦ by
      have heq : (↑ₕ(fun τ : ℍ ↦ ∑ γ ∈ s, poincareSummand τ₁ m γ τ)) =
          fun z : ℂ ↦ ∑ γ ∈ s, (↑ₕ(poincareSummand τ₁ m γ)) z := by
        ext z
        simp only [Function.comp_apply]
      rw [heq]
      exact DifferentiableOn.fun_sum fun γ _ ↦ hterm_diff γ)
    isOpen_upperHalfPlaneSet

/-- Slashing `poincareSeries H τ₁ m` by any `α ∈ SL(2, ℤ)` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_poincareSeries_slash (H : Subgroup SL(2, ℤ)) (τ₁ : ℍ) {m : ℕ}
    (hm : 1 ≤ m) (α : SL(2, ℤ)) :
    UpperHalfPlane.IsBoundedAtImInfty (poincareSeries H τ₁ m ∣[(12 * (m : ℤ))] α) := by
  obtain ⟨C, hC⟩ := exists_bound_tsum_norm_poincareSummand τ₁ hm
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨C, 1, fun τ hτ ↦ ?_⟩
  simp only [SL_slash_apply, poincareSeries]
  rw [← tsum_mul_right]
  have hterm (γ : H) :
      poincareSummand τ₁ m γ (α • τ) * UpperHalfPlane.denom α τ ^ (-(12 * (m : ℤ))) =
      poincareSummand τ₁ m ((γ : SL(2, ℤ)) * α) τ := by
    simpa [SL_slash_apply] using congrFun (poincareSummand_slash τ₁ m γ α) τ
  simp_rw [hterm]
  have hinj : Injective fun γ : H ↦ (γ : SL(2, ℤ)) * α := fun _ _ h ↦
    Subtype.ext (mul_right_cancel h)
  have hsum_full := summable_norm_poincareSummand τ₁ hm τ
  have hsum_sub : Summable fun γ : H ↦ ‖poincareSummand τ₁ m ((γ : SL(2, ℤ)) * α) τ‖ :=
    hsum_full.comp_injective hinj
  calc ‖∑' γ : H, poincareSummand τ₁ m ((γ : SL(2, ℤ)) * α) τ‖
      ≤ ∑' γ : H, ‖poincareSummand τ₁ m ((γ : SL(2, ℤ)) * α) τ‖ := norm_tsum_le_tsum_norm hsum_sub
    _ ≤ ∑' γ : SL(2, ℤ), ‖poincareSummand τ₁ m γ τ‖ :=
        hsum_sub.tsum_le_tsum_of_inj (fun γ : H ↦ (γ : SL(2, ℤ)) * α) hinj
          (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hsum_full
    _ ≤ C := hC τ hτ

/-! ### 4. Descent of `F_m / Δ^m` to `MeromorphicFunction X(H)` -/

/-- `1 / Δ(τ)` grows at most like `exp (2 π τ.im)` as `τ.im → ∞`. -/
private lemma inv_discriminant_isBigO_exp :
    (fun z : ℍ ↦ (CuspForm.discriminant z)⁻¹) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (2 * π * z.im) := by
  have hΔ : Tendsto (fun z : ℍ ↦ CuspForm.discriminant z / Periodic.qParam 1 z) atImInfty (𝓝 1) :=
    TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty
  have hinv := hΔ.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hbig : (fun z : ℍ ↦ (CuspForm.discriminant z / Periodic.qParam 1 z)⁻¹) =O[atImInfty]
      fun _ : ℍ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hinv.norm.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2))] with z hz
    simpa using hz.le
  rw [Asymptotics.isBigO_iff] at hbig ⊢
  obtain ⟨C, hC⟩ := hbig
  refine ⟨C, ?_⟩
  filter_upwards [hC] with z hz
  have hnorm_q : ‖Periodic.qParam 1 z‖ = Real.exp (-2 * π * z.im) := by
    rw [Periodic.qParam, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hmul : ‖(CuspForm.discriminant z)⁻¹‖ =
      ‖(CuspForm.discriminant z / Periodic.qParam 1 z)⁻¹‖ * Real.exp (2 * π * z.im) := by
    rw [inv_div, norm_div, norm_inv, hnorm_q, div_eq_mul_inv, mul_comm, ← mul_assoc,
      ← Real.exp_add]
    have h0 : 2 * π * z.im + -2 * π * z.im = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hmul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp only [norm_one, mul_one] at hz
  exact mul_le_mul_of_nonneg_right hz (Real.exp_nonneg _)

/-- The quotient `poincareSeries H τ₁ m / Δ^m` descends to a meromorphic function on `X(H)`. -/
private theorem exists_meromorphicFunction_poincareDivDelta (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (τ₁ : ℍ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
      ∀ z : ℍ, f (ofQuotient (Quotient.mk _ z)) =
        ((poincareSeries H τ₁ m z / CuspForm.discriminant z ^ m : ℂ) : OnePoint ℂ) := by
  let g : ℍ → ℂ := fun z ↦ poincareSeries H τ₁ m z / CuspForm.discriminant z ^ m
  have hg_holo : MDiff g :=
    (mdifferentiable_poincareSeries H τ₁ hm).div (CuspForm.discriminant.holo'.pow m)
      fun z ↦ pow_ne_zero m (discriminant_ne_zero z)
  have hg_inv : ∀ (γ : H.map sl2zToPSL2R) (z : ℍ), g (γ • z) = g z := by
    rintro ⟨_, γ, hγ, rfl⟩ z
    have hsmul : (⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ hγ⟩ : H.map sl2zToPSL2R) • z =
        γ • z := by
      change sl2zToPSL2R γ • z = γ • z
      exact UpperHalfPlane.sl2zToPSL2R_smul γ z
    rw [hsmul]
    have hF := congrFun (poincareSeries_slash H τ₁ m hγ) z
    have hΔ := congrFun (discriminant_slash γ) z
    simp only [SL_slash_apply] at hF hΔ
    have hden : UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
    have hF' : poincareSeries H τ₁ m (γ • z) =
        poincareSeries H τ₁ m z * UpperHalfPlane.denom γ z ^ (12 * (m : ℤ)) := by
      rw [← hF, mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
    have hΔ' : CuspForm.discriminant (γ • z) =
        CuspForm.discriminant z * UpperHalfPlane.denom γ z ^ (12 : ℤ) := by
      change CuspForm.discriminant (γ • z) * UpperHalfPlane.denom γ z ^ (-12 : ℤ) =
        CuspForm.discriminant z at hΔ
      rw [← hΔ, mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
    have hpow_den : (UpperHalfPlane.denom γ z ^ (12 : ℤ)) ^ m =
        UpperHalfPlane.denom γ z ^ (12 * (m : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
    simp only [g, hF', hΔ', mul_pow, hpow_den]
    rw [mul_div_mul_right _ _ (zpow_ne_zero _ hden)]
  have hgrowth : ∀ C : (H.map sl2zToPSL2R).CuspOrbit,
      ∃ (D : (H.map sl2zToPSL2R).CuspDatum) (k : ℤ), D.cuspOrbit = C ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (D.scaling⁻¹ • z)) ∧
        (fun z : ℍ ↦ g (D.scaling⁻¹ • z)) =O[atImInfty]
          fun z ↦ Real.exp (2 * π * k * z.im / D.width) := by
    intro C
    obtain ⟨α, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, hDcusp, hDscal⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty α).exists_cuspDatum
      (σ := (sl2zToPSL2R α)⁻¹) (by rw [inv_smul_smul])
    let K : ℤ := (m : ℤ) * ⌈D.width⌉
    refine ⟨D, K, Subtype.ext (by simp [hDcusp]),
      Eventually.of_forall fun z ↦ hg_holo _, ?_⟩
    have hscal : ∀ z : ℍ, D.scaling⁻¹ • z = α • z := fun z ↦ by
      rw [hDscal, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    simp_rw [hscal]
    -- Rewrite `g (α • z)` as `(poincareSeries ∣[12m] α) z * (Δ z)⁻¹ ^ m`
    have hg_eq : ∀ z : ℍ, g (α • z) =
        (poincareSeries H τ₁ m ∣[(12 * (m : ℤ))] α) z * (CuspForm.discriminant z)⁻¹ ^ m := by
      intro z
      have hΔ := congrFun (discriminant_slash α) z
      simp only [SL_slash_apply] at hΔ ⊢
      have hden : UpperHalfPlane.denom α z ≠ 0 := UpperHalfPlane.denom_ne_zero α z
      have hΔ' : CuspForm.discriminant (α • z) =
          CuspForm.discriminant z * UpperHalfPlane.denom α z ^ (12 : ℤ) := by
        change CuspForm.discriminant (α • z) * UpperHalfPlane.denom α z ^ (-12 : ℤ) =
          CuspForm.discriminant z at hΔ
        rw [← hΔ, mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
      have hpow_den : ((UpperHalfPlane.denom α z ^ (12 : ℤ)) ^ m)⁻¹ =
          UpperHalfPlane.denom α z ^ (-(12 * (m : ℤ))) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_neg]
      simp only [g, hΔ', mul_pow, div_eq_mul_inv, mul_inv, hpow_den, inv_pow]
      ring
    simp_rw [hg_eq]
    have hbdd : (poincareSeries H τ₁ m ∣[(12 * (m : ℤ))] α) =O[atImInfty] fun _ : ℍ ↦ (1 : ℝ) := by
      obtain ⟨M, A, hMA⟩ := (UpperHalfPlane.isBoundedAtImInfty_iff).mp
        (isBoundedAtImInfty_poincareSeries_slash H τ₁ hm α)
      rw [Asymptotics.isBigO_iff]
      refine ⟨max M 0, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop A |>
        Filter.Eventually.comap (f := UpperHalfPlane.im)] with z hz
      simpa using (hMA z hz).trans (le_max_left M 0)
    have hΔm : (fun z : ℍ ↦ (CuspForm.discriminant z)⁻¹ ^ m) =O[atImInfty]
        fun z : ℍ ↦ Real.exp (2 * π * (m : ℝ) * z.im) := by
      have hpow := inv_discriminant_isBigO_exp.pow m
      refine hpow.congr' EventuallyEq.rfl (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hmul := hbdd.mul hΔm
    refine hmul.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ) |>
      Filter.Eventually.comap (f := UpperHalfPlane.im)] with z hz
    simp only [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hceil : D.width ≤ (⌈D.width⌉ : ℝ) := Int.le_ceil _
    have hle : (m : ℝ) ≤ (K : ℝ) / D.width := by
      rw [le_div_iff₀ D.width_pos]
      have : (K : ℝ) = (m : ℝ) * (⌈D.width⌉ : ℝ) := by push_cast [K]; rfl
      rw [this]
      exact mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg m)
    have h2pi : 0 ≤ 2 * π * z.im := by positivity
    calc 2 * π * (m : ℝ) * z.im = (m : ℝ) * (2 * π * z.im) := by ring
      _ ≤ ((K : ℝ) / D.width) * (2 * π * z.im) := mul_le_mul_of_nonneg_right hle h2pi
      _ = 2 * π * (K : ℝ) * z.im / D.width := by ring
  obtain ⟨F, hFmero, hFpull⟩ := Fuchsian.exists_meromorphicAt_comp_ofQuotient hg_inv
    (fun _ ↦ meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hg_holo)) hgrowth
  refine ⟨MeromorphicFunction.ofMeromorphic hFmero, fun z ↦ ?_⟩
  have hcont : ContinuousAt F (ofQuotient (Quotient.mk _ z)) := by
    have hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (ofQuotient (Quotient.mk _ z)) := by
      rw [← Subgroup.CompactifiedQuotient.mdifferentiableAt_comp_ofQuotient_iff]
      refine Subgroup.mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk
        (Eventually.of_forall fun w ↦ ?_)
      simpa [Function.comp_assoc, hFpull] using hg_holo w
    exact hhol.continuousAt
  rw [MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hFmero hcont]
  exact congrArg ((↑) : ℂ → OnePoint ℂ) (congrFun hFpull z)

/-! ### 5. Stabilizer of `2 I` and Separation of an Unbranched Fiber -/

/-- The unbranched test point `2 I ∈ ℍ`. -/
def testPointTwoI : ℍ := ⟨2 * Complex.I, by simp⟩

@[simp] lemma coe_testPointTwoI : (testPointTwoI : ℂ) = 2 * Complex.I := by simp [testPointTwoI]

@[simp] lemma im_testPointTwoI : testPointTwoI.im = 2 := by simp [testPointTwoI]

/-- The stabilizer of `2 I` in `SL(2, ℤ)` is `{±1}`. -/
theorem stabilizer_testPointTwoI (γ : SL(2, ℤ)) (h : γ • testPointTwoI = testPointTwoI) :
    γ = 1 ∨ γ = -1 := by
  have hcoe := congrArg UpperHalfPlane.coe h
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_testPointTwoI] at hcoe
  have hden : ((γ 1 0 : ℝ) : ℂ) * (2 * Complex.I) + ((γ 1 1 : ℝ) : ℂ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero γ testPointTwoI
    simpa [UpperHalfPlane.denom, coe_testPointTwoI] using this
  have heq : ((γ 0 0 : ℝ) : ℂ) * (2 * Complex.I) + ((γ 0 1 : ℝ) : ℂ) =
      (2 * Complex.I) * (((γ 1 0 : ℝ) : ℂ) * (2 * Complex.I) + ((γ 1 1 : ℝ) : ℂ)) :=
    (div_eq_iff hden).mp hcoe
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add, sub_self, Complex.re_ofNat, Complex.im_ofNat] at hre him
  have hb : γ 0 1 = -4 * γ 1 0 := by exact_mod_cast (by linarith : (γ 0 1 : ℝ) = -4 * (γ 1 0 : ℝ))
  have ha : γ 0 0 = γ 1 1 := by exact_mod_cast (by linarith : (γ 0 0 : ℝ) = (γ 1 1 : ℝ))
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two, ha, hb] at hdet
  have hc : γ 1 0 = 0 := by nlinarith
  have hb0 : γ 0 1 = 0 := by omega
  have hd : γ 1 1 = 1 ∨ γ 1 1 = -1 := by
    have : γ 1 1 * γ 1 1 = 1 := by nlinarith
    exact mul_self_eq_one_iff.mp this
  rcases hd with hd | hd
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb0, hc, hd]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb0, hc, hd]

/-- In `PSL(2, ℝ)`, the stabilizer of `2 I` in `PSL(2, ℤ)` is trivial. -/
theorem stabilizer_psl2z_testPointTwoI :
    stabilizer psl2zToPSL2R.range testPointTwoI = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro ⟨_, p, rfl⟩ hp
  induction p using QuotientGroup.induction_on with
  | H γ =>
    have hsmul : γ • testPointTwoI = testPointTwoI := by
      have := mem_stabilizer_iff.mp hp
      simpa [Subgroup.smul_def, psl2zToPSL2R_mk, UpperHalfPlane.sl2zToPSL2R_smul] using this
    rcases stabilizer_testPointTwoI γ hsmul with rfl | rfl
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by simp)

/-- Every element of `SL(2, ℤ)` fixing a point `τ ∈ ℍ` has order dividing `12`. -/
private lemma pow_twelve_eq_one_of_smul_eq (γ : SL(2, ℤ)) {τ : ℍ} (h : γ • τ = τ) :
    γ ^ 12 = 1 := by
  set a : ℤ := γ 0 0; set b : ℤ := γ 0 1; set c : ℤ := γ 1 0; set d : ℤ := γ 1 1
  have hdet : a * d - b * c = 1 := by have hd := γ.prop; rw [Matrix.det_fin_two] at hd; exact hd
  have hval : ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((c : ℂ) * (τ : ℂ) + (d : ℂ)) = (τ : ℂ) := by
    simpa [UpperHalfPlane.coe_specialLinearGroup_apply, a, b, c, d] using
      congrArg UpperHalfPlane.coe h
  have hden : (c : ℂ) * (τ : ℂ) + (d : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom, a, b, c, d] using UpperHalfPlane.denom_ne_zero γ τ
  have hquad : (c : ℂ) * (τ : ℂ) ^ 2 + ((d - a : ℤ) : ℂ) * (τ : ℂ) - (b : ℂ) = 0 := by
    have hmul := (div_eq_iff hden).mp hval; push_cast; linear_combination -hmul
  have hlin : 2 * (c : ℝ) * τ.re = (a : ℝ) - (d : ℝ) := by
    have him := congrArg Complex.im hquad
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.intCast_im,
      Complex.intCast_re, Complex.zero_im, sq, zero_mul, add_zero, sub_zero] at him
    have h0 : (2 * (c : ℝ) * τ.re + ((d - a : ℤ) : ℝ)) * τ.im = 0 := by
      change (c : ℝ) * (τ.re * τ.im + τ.im * τ.re) + ((d - a : ℤ) : ℝ) * τ.im = 0 at him
      linarith
    have h1 := (mul_eq_zero.mp h0).resolve_right τ.im_pos.ne'
    push_cast at h1; linarith
  have hre_eq : (c : ℝ) * (τ.re ^ 2 - τ.im ^ 2) + ((d - a : ℤ) : ℝ) * τ.re - (b : ℝ) = 0 := by
    have hre := congrArg Complex.re hquad
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.zero_re, sq, zero_mul, sub_zero] at hre
    change (c : ℝ) * (τ.re * τ.re - τ.im * τ.im) + ((d - a : ℤ) : ℝ) * τ.re - (b : ℝ) = 0 at hre
    linarith
  set M : Matrix (Fin 2) (Fin 2) ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ)
  have hmat_sq : M ^ 2 = (a + d) • M - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.isValue, M, Fin.zero_eta, Fin.mk_one] <;>
      norm_num <;> ring_nf <;> linarith [hdet]
  by_cases hc : c = 0
  · have had : a = d := by
      exact_mod_cast (by rw [hc] at hlin; simp at hlin; linarith : (a : ℝ) = (d : ℝ))
    have hb : b = 0 := by
      have : (b : ℝ) = 0 := by rw [hc, had] at hre_eq; push_cast at hre_eq; linarith
      exact_mod_cast this
    have hd2 : d * d = 1 := by rw [hc, had] at hdet; linarith
    have hγ2 : γ ^ 2 = 1 := by
      apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_pow]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hc, hb, had, hd2]
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, hγ2, one_pow]
  · have htr_lt : ((a + d : ℤ) : ℝ) ^ 2 < 4 := by
      have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hpos : 0 < 4 * (c : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
      have h1 : 4 * (c : ℝ) * ((c : ℝ) * (τ.re ^ 2 - τ.im ^ 2) +
          ((d : ℝ) - (a : ℝ)) * τ.re - (b : ℝ)) = 0 := by
        push_cast at hre_eq; rw [hre_eq, mul_zero]
      push_cast; nlinarith [hlin, hdetR, h1]
    have htr_int : (a + d) ^ 2 < 4 := by exact_mod_cast htr_lt
    have htr_cases : a + d = 0 ∨ a + d = 1 ∨ a + d = -1 := by
      have h1 : -2 < a + d := by nlinarith
      have h2 : a + d < 2 := by nlinarith
      omega
    have hcoe_pow (n : ℕ) : ((γ ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M ^ n :=
      Matrix.SpecialLinearGroup.coe_pow γ n
    rcases htr_cases with htr | htr | htr
    · have h4 : γ ^ 4 = 1 := by
        apply Subtype.ext; rw [hcoe_pow, Matrix.SpecialLinearGroup.coe_one,
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hmat_sq, htr, zero_smul, zero_sub]
        norm_num
      rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, h4, one_pow]
    · have hM2 : M ^ 2 = M - 1 := by simpa [htr] using hmat_sq
      have h3 : M ^ 3 = -1 := by
        calc M ^ 3 = M ^ 2 * M := by rw [pow_succ]
          _ = (M - 1) * M := by rw [hM2]
          _ = M ^ 2 - M := by rw [sub_mul, one_mul, ← sq]
          _ = (M - 1) - M := by rw [hM2]
          _ = -1 := by abel
      have h6 : γ ^ 6 = 1 := by
        apply Subtype.ext; rw [hcoe_pow, Matrix.SpecialLinearGroup.coe_one,
          show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h3]; norm_num
      rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h6, one_pow]
    · have hM2 : M ^ 2 = -M - 1 := by simpa [htr, _root_.neg_smul] using hmat_sq
      have h3 : γ ^ 3 = 1 := by
        apply Subtype.ext; rw [hcoe_pow, Matrix.SpecialLinearGroup.coe_one]
        calc M ^ 3 = M ^ 2 * M := by rw [pow_succ]
          _ = (-M - 1) * M := by rw [hM2]
          _ = -(M ^ 2) - M := by rw [sub_mul, neg_mul, one_mul, ← sq]
          _ = -(-M - 1) - M := by rw [hM2]
          _ = 1 := by abel
      rw [show (12 : ℕ) = 3 * 4 by norm_num, pow_mul, h3, one_pow]

/-- If `γ ∈ SL(2, ℤ)` fixes `τ ∈ ℍ`, then `j(γ, τ) ^ 12 = 1`. -/
private lemma denom_pow_twelve_eq_one_of_smul_eq (γ : SL(2, ℤ)) {τ : ℍ} (h : γ • τ = τ) :
    UpperHalfPlane.denom γ τ ^ 12 = 1 := by
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL (map (Int.castRingHom ℝ) γ)
  have hsm : UpperHalfPlane.num g τ / UpperHalfPlane.denom g τ = (τ : ℂ) := by
    simpa [g, UpperHalfPlane.num, UpperHalfPlane.denom,
      UpperHalfPlane.coe_specialLinearGroup_apply] using congrArg UpperHalfPlane.coe h
  have hmul_den (k : GL (Fin 2) ℝ) :
      UpperHalfPlane.denom (k * g) τ = UpperHalfPlane.denom k τ * UpperHalfPlane.denom g τ := by
    have h1 := UpperHalfPlane.denom_cocycle k g (z := (τ : ℂ)) τ.im_ne_zero
    rwa [hsm] at h1
  have hpow (n : ℕ) : UpperHalfPlane.denom (g ^ n) τ = UpperHalfPlane.denom g τ ^ n := by
    induction n with
    | zero => simp [UpperHalfPlane.denom]
    | succ n ih => rw [pow_succ, hmul_den, ih, pow_succ]
  have h12 : g ^ 12 = 1 := by
    dsimp only [g]; rw [← map_pow, ← map_pow, pow_twelve_eq_one_of_smul_eq γ h, map_one, map_one]
  simpa [g, h12, UpperHalfPlane.denom] using (hpow 12).symm

/-- Normalized asymptotic at any `τ₁ ∈ ℍ`: `(2 τ₁.im)^(12m) * poincareSeries H τ₁ m τ₁` tends to
the cardinality of `Stab_H(τ₁)` (a positive integer, hence of norm at least `1`). -/
private lemma tendsto_poincareSeries_diag (H : Subgroup SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ c : ℂ, (1 : ℝ) ≤ ‖c‖ ∧
      Tendsto (fun m : ℕ ↦ ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSeries H τ₁ m τ₁)
        Filter.atTop (𝓝 c) := by
  classical
  have hval_fix (m : ℕ) (γ : H) (hfix : (γ : SL(2, ℤ)) • τ₁ = τ₁) :
      ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ τ₁ = 1 := by
    have hI12 : Complex.I ^ (-(12 * (m : ℤ))) = 1 := by
      have : (-(12 * (m : ℤ))) = 4 * (-(3 * (m : ℤ))) := by ring
      rw [this, zpow_mul, show Complex.I ^ (4 : ℤ) = 1 by norm_num, one_zpow]
    have hden12 : UpperHalfPlane.denom (γ : SL(2, ℤ)) τ₁ ^ (-(12 * (m : ℤ))) = 1 := by
      have hd12 : UpperHalfPlane.denom (γ : SL(2, ℤ)) τ₁ ^ (12 : ℤ) = 1 := by
        simpa [zpow_natCast] using denom_pow_twelve_eq_one_of_smul_eq (γ : SL(2, ℤ)) hfix
      rw [show -(12 * (m : ℤ)) = (12 : ℤ) * (-(m : ℤ)) by ring, zpow_mul, hd12, one_zpow]
    have hsub : (τ₁ : ℂ) - starRingEnd ℂ (τ₁ : ℂ) = 2 * τ₁.im * Complex.I := by
      apply Complex.ext
      · simp [Complex.sub_re, Complex.conj_re]
      · simp [Complex.sub_im, Complex.conj_im]; ring
    have h2im_ne : (2 * τ₁.im : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [τ₁.im_pos] : 2 * τ₁.im ≠ 0)
    simp only [poincareSummand, hfix, hsub]
    rw [mul_zpow, hden12, mul_one, mul_zpow, hI12, mul_one, ← zpow_natCast, ← zpow_add₀ h2im_ne]
    simp
  have hS_fin : {γ : H | (γ : SL(2, ℤ)) • τ₁ = τ₁}.Finite := by
    have hsum := ((summable_norm_poincareSummand τ₁ le_rfl τ₁).subtype (· ∈ H)).mul_left
      ((2 * τ₁.im) ^ 12)
    have hlim := hsum.tendsto_cofinite_zero
    have hlt := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_cofinite] at hlt
    refine hlt.subset fun γ hγ ↦ ?_
    simp only [Set.mem_ofPred_eq, Function.comp_apply, not_lt]
    have hv := congrArg norm (hval_fix 1 γ hγ)
    have h2im : ‖(2 * (τ₁.im : ℂ))‖ = 2 * τ₁.im := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg τ₁.im_pos.le]
    rw [norm_mul, norm_pow, h2im, norm_one] at hv
    have hv' : (2 * τ₁.im) ^ 12 * ‖poincareSummand τ₁ 1 γ τ₁‖ = 1 := by simpa using hv
    linarith
  let S : Finset H := hS_fin.toFinset
  have hS_iff (γ : H) : γ ∈ S ↔ (γ : SL(2, ℤ)) • τ₁ = τ₁ := hS_fin.mem_toFinset
  have h1S : (1 : H) ∈ S := (hS_iff 1).mpr (one_smul _ _)
  refine ⟨(S.card : ℂ), ?_, ?_⟩
  · rw [Complex.norm_natCast]
    exact_mod_cast Finset.one_le_card.mpr ⟨1, h1S⟩
  have hsplit (m : ℕ) (hm : 1 ≤ m) :
      ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSeries H τ₁ m τ₁ =
        (S.card : ℂ) +
          ∑' γ : {γ : H // γ ∉ S},
            ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ.1 τ₁ := by
    have hsum : Summable fun γ : H ↦ ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ τ₁ :=
      ((summable_norm_poincareSummand τ₁ hm τ₁).subtype (· ∈ H)).of_norm.mul_left _
    rw [poincareSeries, ← tsum_mul_left, ← hsum.sum_add_tsum_subtype_compl S]
    congr 1
    rw [Finset.sum_congr rfl (fun γ hγ ↦ hval_fix m γ ((hS_iff γ).mp hγ)), Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have htail : Tendsto (fun m : ℕ ↦ ∑' γ : {γ : H // γ ∉ S},
      ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ.1 τ₁) Filter.atTop (𝓝 0) := by
    let bound : {γ : H // γ ∉ S} → ℝ := fun γ ↦
      (2 * τ₁.im) ^ 12 * ‖poincareSummand τ₁ 1 γ.1 τ₁‖
    have hbound_sum : Summable bound :=
      (((summable_norm_poincareSummand τ₁ le_rfl τ₁).subtype (· ∈ H)).subtype _).mul_left _
    have hnorm_2im : ‖(2 * (τ₁.im : ℂ))‖ = 2 * τ₁.im := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg τ₁.im_pos.le]
    have hnorm_eq (m : ℕ) (γ : {γ : H // γ ∉ S}) :
        ‖((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ.1 τ₁‖ =
          (2 * Real.sqrt ((γ.1.1 • τ₁).im * τ₁.im) /
            ‖((γ.1.1 • τ₁ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖) ^ (12 * m) := by
      have him_smul : (γ.1.1 • τ₁).im = τ₁.im / ‖UpperHalfPlane.denom γ.1.1 τ₁‖ ^ 2 := by
        have h := UpperHalfPlane.im_smul_eq_div_normSq
          (Matrix.SpecialLinearGroup.toGL (map (Int.castRingHom ℝ) γ.1.1)) τ₁
        rw [Complex.normSq_eq_norm_sq] at h
        simpa [UpperHalfPlane.denom] using h
      have hsq : 2 * Real.sqrt ((γ.1.1 • τ₁).im * τ₁.im) =
          2 * τ₁.im / ‖UpperHalfPlane.denom γ.1.1 τ₁‖ := by
        rw [him_smul, div_mul_eq_mul_div, ← sq, Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq τ₁.im_pos.le, Real.sqrt_sq (norm_nonneg _), mul_div_assoc]
      rw [hsq, div_div, norm_mul, norm_pow, hnorm_2im, poincareSummand, norm_zpow, zpow_neg,
        ← inv_zpow, show (12 * (m : ℤ)) = ((12 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        norm_mul, div_pow, div_eq_mul_inv, inv_pow, mul_comm ‖UpperHalfPlane.denom _ _‖]
    have hpt (γ : {γ : H // γ ∉ S}) :
        Tendsto (fun m : ℕ ↦ ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ.1 τ₁)
          Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hnorm_eq]
      have hne : γ.1.1 • τ₁ ≠ τ₁ := fun h ↦ γ.2 ((hS_iff γ.1).mpr h)
      have hlt : 2 * Real.sqrt ((γ.1.1 • τ₁).im * τ₁.im) /
          ‖((γ.1.1 • τ₁ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖ < 1 :=
        normalizedKernel_lt_one hne
      have hnn : 0 ≤ 2 * Real.sqrt ((γ.1.1 • τ₁).im * τ₁.im) /
          ‖((γ.1.1 • τ₁ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖ := by positivity
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).comp
        (Filter.tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 12 * m) tendsto_id)
    have hdom : ∀ᶠ m : ℕ in Filter.atTop, ∀ γ : {γ : H // γ ∉ S},
        ‖((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ.1 τ₁‖ ≤ bound γ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm γ
      have hb : bound γ = (2 * Real.sqrt ((γ.1.1 • τ₁).im * τ₁.im) /
          ‖((γ.1.1 • τ₁ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖) ^ 12 := by
        have h1 := hnorm_eq 1 γ
        rw [norm_mul, norm_pow, hnorm_2im, mul_one] at h1
        exact h1
      rw [hnorm_eq m γ, hb]
      exact pow_le_pow_of_le_one (by positivity) (normalizedKernel_le_one _ _) (by omega)
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  refine Tendsto.congr' (f₁ := fun m ↦ (S.card : ℂ) +
      ∑' γ : {γ : H // γ ∉ S}, ((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ.1 τ₁) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (hsplit m hm).symm
  · simpa using tendsto_const_nhds.add htail

/-- Normalized asymptotic at `τ₂` in a different `H`-orbit from `τ₁`: tends to `0` as `m → ∞`. -/
private lemma tendsto_poincareSeries_offDiag (H : Subgroup SL(2, ℤ)) {τ₁ τ₂ : ℍ}
    (hdisj : ∀ γ : H, (γ : SL(2, ℤ)) • τ₂ ≠ τ₁) :
    Tendsto (fun m : ℕ ↦ ((2 * Real.sqrt (τ₂.im * τ₁.im) : ℂ) ^ (12 * m)) *
        poincareSeries H τ₁ m τ₂) Filter.atTop (𝓝 0) := by
  let bound : H → ℝ := fun γ ↦
    (2 * Real.sqrt (τ₂.im * τ₁.im)) ^ 12 * ‖poincareSummand τ₁ 1 γ τ₂‖
  have hbound_sum : Summable bound :=
    ((summable_norm_poincareSummand τ₁ le_rfl τ₂).subtype (· ∈ H)).mul_left _
  have hnorm_2sq : ‖(2 * (Real.sqrt (τ₂.im * τ₁.im) : ℂ))‖ = 2 * Real.sqrt (τ₂.im * τ₁.im) := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm_eq (m : ℕ) (γ : H) :
      ‖((2 * Real.sqrt (τ₂.im * τ₁.im) : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ τ₂‖ =
        (2 * Real.sqrt (((γ : SL(2, ℤ)) • τ₂).im * τ₁.im) /
          ‖(((γ : SL(2, ℤ)) • τ₂ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖) ^ (12 * m) := by
    have him_smul : ((γ : SL(2, ℤ)) • τ₂).im = τ₂.im / ‖UpperHalfPlane.denom γ τ₂‖ ^ 2 := by
      have h := UpperHalfPlane.im_smul_eq_div_normSq
        (Matrix.SpecialLinearGroup.toGL (map (Int.castRingHom ℝ) (γ : SL(2, ℤ)))) τ₂
      rw [Complex.normSq_eq_norm_sq] at h
      simpa [UpperHalfPlane.denom] using h
    have hsq : 2 * Real.sqrt (((γ : SL(2, ℤ)) • τ₂).im * τ₁.im) =
        2 * Real.sqrt (τ₂.im * τ₁.im) / ‖UpperHalfPlane.denom γ τ₂‖ := by
      rw [him_smul, div_mul_eq_mul_div, Real.sqrt_div (mul_nonneg τ₂.im_pos.le τ₁.im_pos.le),
        Real.sqrt_sq (norm_nonneg _), mul_div_assoc]
    rw [hsq, div_div, norm_mul, norm_pow, hnorm_2sq, poincareSummand, norm_zpow, zpow_neg,
      ← inv_zpow, show (12 * (m : ℤ)) = ((12 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      norm_mul, div_pow, div_eq_mul_inv, inv_pow, mul_comm ‖UpperHalfPlane.denom _ _‖]
  have hpt (γ : H) :
      Tendsto (fun m : ℕ ↦ ((2 * Real.sqrt (τ₂.im * τ₁.im) : ℂ) ^ (12 * m)) *
          poincareSummand τ₁ m γ τ₂) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm_eq]
    have hlt := normalizedKernel_lt_one (hdisj γ)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).comp
      (Filter.tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 12 * m) tendsto_id)
  have hdom : ∀ᶠ m : ℕ in Filter.atTop, ∀ γ : H,
      ‖((2 * Real.sqrt (τ₂.im * τ₁.im) : ℂ) ^ (12 * m)) * poincareSummand τ₁ m γ τ₂‖ ≤
        bound γ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm γ
    have hb : bound γ = (2 * Real.sqrt (((γ : SL(2, ℤ)) • τ₂).im * τ₁.im) /
        ‖(((γ : SL(2, ℤ)) • τ₂ : ℍ) : ℂ) - starRingEnd ℂ (τ₁ : ℂ)‖) ^ 12 := by
      have h1 := hnorm_eq 1 γ
      rw [norm_mul, norm_pow, hnorm_2sq, mul_one] at h1
      exact h1
    rw [hnorm_eq m γ, hb]
    exact pow_le_pow_of_le_one (by positivity) (normalizedKernel_le_one _ _) (by omega)
  have htsum := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  rw [tsum_zero] at htsum
  refine htsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  rw [poincareSeries, ← tsum_mul_left]

/-- **Pairwise separation of interior points in the same `SL(2, ℤ)`-orbit**: any two distinct
interior points of `X(H)` in the same `SL(2, ℤ)`-orbit (including elliptic points) are separated
by a meromorphic function on `X(H)`. -/
theorem exists_meromorphicFunction_separating_interior (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {τ₁ τ₂ : ℍ} (horb : ∃ α : SL(2, ℤ), α • τ₁ = τ₂)
    (hne : (ofQuotient (Quotient.mk _ τ₁) :
        (H.map sl2zToPSL2R).CompactifiedQuotient) ≠
      ofQuotient (Quotient.mk _ τ₂)) :
    ∃ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
      f (ofQuotient (Quotient.mk _ τ₁)) ≠ f (ofQuotient (Quotient.mk _ τ₂)) := by
  obtain ⟨α, hα⟩ := horb
  have hdisj : ∀ γ : H, (γ : SL(2, ℤ)) • τ₂ ≠ τ₁ := by
    intro γ hγ
    apply hne
    refine congrArg ofQuotient (Quotient.sound (orbitRel_apply.mpr ?_))
    refine ⟨⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ γ.2⟩, ?_⟩
    simpa [Subgroup.smul_def, UpperHalfPlane.sl2zToPSL2R_smul] using hγ
  -- Compare `‖f_m(τ₁)‖` and `‖f_m(τ₂)‖` using `SL(2, ℤ)`-invariance of `‖Δ(τ)‖ · τ.im^6`
  have hΔ_inv : ‖CuspForm.discriminant τ₂‖ * τ₂.im ^ 6 =
      ‖CuspForm.discriminant τ₁‖ * τ₁.im ^ 6 := by
    have hΔ := congrFun (discriminant_slash α) τ₁
    simp only [SL_slash_apply, hα] at hΔ
    have hden : UpperHalfPlane.denom α τ₁ ≠ 0 := UpperHalfPlane.denom_ne_zero α τ₁
    have hΔ' : CuspForm.discriminant τ₂ =
        CuspForm.discriminant τ₁ * UpperHalfPlane.denom α τ₁ ^ (12 : ℤ) := by
      change CuspForm.discriminant τ₂ * UpperHalfPlane.denom α τ₁ ^ (-12 : ℤ) =
        CuspForm.discriminant τ₁ at hΔ
      rw [← hΔ, mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
    have him : τ₂.im = τ₁.im / ‖UpperHalfPlane.denom α τ₁‖ ^ 2 := by
      rw [← hα]
      have h := UpperHalfPlane.im_smul_eq_div_normSq
        (Matrix.SpecialLinearGroup.toGL (map (Int.castRingHom ℝ) α)) τ₁
      rw [Complex.normSq_eq_norm_sq] at h
      simpa [UpperHalfPlane.denom] using h
    rw [hΔ', norm_mul, norm_zpow, him, div_pow, ← pow_mul]
    have hdn : ‖UpperHalfPlane.denom α τ₁‖ ≠ 0 := norm_ne_zero_iff.mpr hden
    field_simp [hdn]
  obtain ⟨c, hc_norm, hlim1_raw⟩ := tendsto_poincareSeries_diag H τ₁
  have hlim1 := hlim1_raw.norm
  have hlim2 := (tendsto_poincareSeries_offDiag H hdisj).norm
  have hpos_lim : (1 : ℝ) / 2 < ‖c‖ := by linarith
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop,
      (1 : ℝ) / 2 < ‖((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSeries H τ₁ m τ₁‖ :=
    hlim1.eventually (lt_mem_nhds hpos_lim)
  have hev2 : ∀ᶠ m : ℕ in Filter.atTop,
      ‖((2 * Real.sqrt (τ₂.im * τ₁.im) : ℂ) ^ (12 * m)) * poincareSeries H τ₁ m τ₂‖ < (1 : ℝ) / 2 :=
    hlim2.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1 / 2))
  obtain ⟨m, hm1, h1, h2⟩ := ((Filter.eventually_ge_atTop 1).and (hev1.and hev2)).exists
  obtain ⟨f, hf⟩ := exists_meromorphicFunction_poincareDivDelta H τ₁ hm1
  refine ⟨f, fun heq ↦ ?_⟩
  rw [hf τ₁, hf τ₂, OnePoint.coe_eq_coe] at heq
  have hnorm_eq : ‖poincareSeries H τ₁ m τ₁‖ / ‖CuspForm.discriminant τ₁‖ ^ m =
      ‖poincareSeries H τ₁ m τ₂‖ / ‖CuspForm.discriminant τ₂‖ ^ m := by
    simpa [norm_div, norm_pow] using congrArg norm heq
  -- Multiply both sides by `(2 √(τ₁.im))^12m * (‖Δ(τ₁)‖ * τ₁.im^6)^m`
  have hlhs : ‖((2 * τ₁.im : ℂ) ^ (12 * m)) * poincareSeries H τ₁ m τ₁‖ =
      (2 ^ (12 * m) * τ₁.im ^ (6 * m) * (‖CuspForm.discriminant τ₁‖ * τ₁.im ^ 6) ^ m) *
        (‖poincareSeries H τ₁ m τ₁‖ / ‖CuspForm.discriminant τ₁‖ ^ m) := by
    have hΔne : ‖CuspForm.discriminant τ₁‖ ≠ 0 := norm_ne_zero_iff.mpr (discriminant_ne_zero τ₁)
    have h2n : ‖(2 * (τ₁.im : ℂ))‖ = 2 * τ₁.im := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg τ₁.im_pos.le]
    rw [norm_mul, norm_pow, h2n, mul_pow, mul_pow, ← pow_mul]
    field_simp [hΔne]
    ring
  have hrhs : ‖((2 * Real.sqrt (τ₂.im * τ₁.im) : ℂ) ^ (12 * m)) * poincareSeries H τ₁ m τ₂‖ =
      (2 ^ (12 * m) * τ₁.im ^ (6 * m) * (‖CuspForm.discriminant τ₂‖ * τ₂.im ^ 6) ^ m) *
        (‖poincareSeries H τ₁ m τ₂‖ / ‖CuspForm.discriminant τ₂‖ ^ m) := by
    have hΔne : ‖CuspForm.discriminant τ₂‖ ≠ 0 := norm_ne_zero_iff.mpr (discriminant_ne_zero τ₂)
    have h2n : ‖(2 * (Real.sqrt (τ₂.im * τ₁.im) : ℂ))‖ = 2 * Real.sqrt (τ₂.im * τ₁.im) := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_pow : Real.sqrt (τ₂.im * τ₁.im) ^ (12 * m) = (τ₂.im * τ₁.im) ^ (6 * m) := by
      rw [show 12 * m = 2 * (6 * m) by ring, pow_mul,
        Real.sq_sqrt (mul_nonneg τ₂.im_pos.le τ₁.im_pos.le)]
    rw [norm_mul, norm_pow, h2n, mul_pow, hsqrt_pow, mul_pow, mul_pow, ← pow_mul]
    field_simp [hΔne]
  rw [hlhs, hnorm_eq, ← hΔ_inv, ← hrhs] at h1
  linarith

/-- **Pairwise separation of the unbranched fiber over `j(2 i)`**: any two distinct points of
`X(H)` in the `SL(2, ℤ)`-orbit of `2 i` are separated by a meromorphic function on `X(H)`. -/
theorem exists_meromorphicFunction_separating_orbit (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {g₁ g₂ : SL(2, ℤ)}
    (hne : (ofQuotient (Quotient.mk _ (g₁ • testPointTwoI)) :
        (H.map sl2zToPSL2R).CompactifiedQuotient) ≠
      ofQuotient (Quotient.mk _ (g₂ • testPointTwoI))) :
    ∃ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
      f (ofQuotient (Quotient.mk _ (g₁ • testPointTwoI))) ≠
        f (ofQuotient (Quotient.mk _ (g₂ • testPointTwoI))) :=
  exists_meromorphicFunction_separating_interior H
    ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩ hne

/-! ### 6. Function-Field Degree and Galois Fixed Fields -/

private instance compactSpace_compactifiedQuotient_map_sl2zToPSL2R
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    CompactSpace (H.map sl2zToPSL2R).CompactifiedQuotient :=
  (H.isCofinite_map_sl2zToPSL2R).compactSpace_compactifiedQuotient

/-- The finite holomorphic map `X(H) → X(1) → ℙ¹(ℂ)` given by the modular invariant `j`. -/
def jMapToSphere (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    FiniteHolomorphicMap (H.map sl2zToPSL2R).CompactifiedQuotient (OnePoint ℂ) :=
  ModularGroup.jFiniteHolomorphicMap.comp
    (Fuchsian.compactifiedQuotientFiniteHolomorphicMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)

theorem jMapToSphere_apply (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    jMapToSphere H x = ModularGroup.jBiholomorph
      (Subgroup.compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R x) := by
  simp [jMapToSphere, ModularGroup.coe_jBiholomorph]

theorem jMapToSphere_ofQuotient (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (τ : ℍ) :
    jMapToSphere H (ofQuotient (Quotient.mk _ τ)) =
      ((TauCeti.ModularForm.j τ : ℂ) : OnePoint ℂ) := by
  simp [jMapToSphere]

theorem jMapToSphere_ofCusp (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (C : (H.map sl2zToPSL2R).CuspOrbit) :
    jMapToSphere H (ofCusp C) = (∞ : OnePoint ℂ) := by
  simp [jMapToSphere]

theorem degree_jMapToSphere (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    RiemannSurface.degree (jMapToSphere H) = H.withCenter.index := by
  have h1 : degree (jMapToSphere H) =
      degree ModularGroup.jFiniteHolomorphicMap *
        degree (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
          H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) :=
    degree_comp ModularGroup.jFiniteHolomorphicMap
      (Fuchsian.compactifiedQuotientFiniteHolomorphicMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)
  rw [h1, show degree ModularGroup.jFiniteHolomorphicMap = 1 by simp, one_mul,
    Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
    Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R]

/-- The point `j(2 i) ∈ ℙ¹(ℂ)` is not a branch value of `jMapToSphere H`. -/
theorem j_testPointTwoI_notMem_branchValues (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    ((TauCeti.ModularForm.j testPointTwoI : ℂ) : OnePoint ℂ) ∉ (jMapToSphere H).branchValues := by
  intro hmem
  obtain ⟨x, hxval, hxmult⟩ := (FiniteHolomorphicMap.mem_branchValues_iff _ _).mp hmem
  cases x with
  | ofCusp C =>
    simp [jMapToSphere] at hxval
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h z =>
      have hj : TauCeti.ModularForm.j z = TauCeti.ModularForm.j testPointTwoI := by
        simpa [jMapToSphere] using hxval
      obtain ⟨γ, hγ⟩ := ModularGroup.j_eq_j_iff.mp hj.symm
      -- The stabilizer of `z = γ • 2 i` in `PSL(2, ℤ)` is trivial
      have hstab : stabilizer psl2zToPSL2R.range z = ⊥ := by
        rw [← hγ, Subgroup.eq_bot_iff_forall]
        rintro ⟨g, hg⟩ hfix
        let γ' : psl2zToPSL2R.range := ⟨sl2zToPSL2R γ, γ, psl2zToPSL2R_mk γ⟩
        have hfix' : γ'⁻¹ * ⟨g, hg⟩ * γ' ∈ stabilizer psl2zToPSL2R.range testPointTwoI := by
          rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
          have hγ' : γ' • testPointTwoI = γ • testPointTwoI := UpperHalfPlane.sl2zToPSL2R_smul γ _
          rw [hγ']
          exact mem_stabilizer_iff.mp hfix
        rw [stabilizer_psl2z_testPointTwoI, Subgroup.mem_bot] at hfix'
        calc (⟨g, hg⟩ : psl2zToPSL2R.range) = γ' * (γ'⁻¹ * ⟨g, hg⟩ * γ') * γ'⁻¹ := by group
          _ = γ' * 1 * γ'⁻¹ := by rw [hfix']
          _ = 1 := by group
      -- Hence the local multiplicity of `jMapToSphere H` at `ofQuotient ⟦z⟧` is `1`
      have hmult_eq : localMultiplicity (jMapToSphere H) (ofQuotient (Quotient.mk _ z)) = 1 := by
        have hcomp := localMultiplicity_comp ModularGroup.jFiniteHolomorphicMap
          (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
            H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)
          (ofQuotient (Quotient.mk _ z))
        have hj_inj : Function.Injective ModularGroup.jFiniteHolomorphicMap := by
          intro a b hab
          apply ModularGroup.jBiholomorph.injective
          simpa [ModularGroup.coe_jBiholomorph] using hab
        have hj_mult : localMultiplicity ModularGroup.jFiniteHolomorphicMap
            (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
              H.map_sl2zToPSL2R_le_range_psl2zToPSL2R (ofQuotient (Quotient.mk _ z))) = 1 :=
          (localMultiplicity_eq_one_iff
            (.of_forall fun y ↦ ModularGroup.jFiniteHolomorphicMap.holomorphic y)).2
            ⟨Set.univ, Filter.univ_mem, hj_inj.injOn⟩
        have hcov_mult : localMultiplicity
            (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
              H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) (ofQuotient (Quotient.mk _ z)) = 1 := by
          rw [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
            localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex,
            ellipticRamificationIndex_eq_one_of_stabilizer_eq_bot _ z hstab]
        exact hcomp.trans (by rw [hj_mult, hcov_mult, mul_one])
      omega

/-- **Function-field degree of an arbitrary finite-index modular curve `X(H)`**:
`[M(X(H)) : ℂ(j)] = [SL(2, ℤ) : ±H]`. -/
theorem finrank_ratFunc_meromorphicFunction_eq_index_withCenter (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex]
    [Algebra (RatFunc ℂ) (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)]
    (halg : algebraMap (RatFunc ℂ)
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      ((Subgroup.compactifiedQuotientComap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R).comp
        ModularGroup.jRatFuncEquiv.toAlgHom).toRingHom) :
    Module.finrank (RatFunc ℂ)
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      H.withCenter.index := by
  let β := jMapToSphere H
  have hβ_alg : algebraMap (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      ((MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant).comp
        MeromorphicFunction.ratFuncEquiv.toAlgHom).toRingHom := by
    rw [halg]
    set φ₁ : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
      (Subgroup.compactifiedQuotientComap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R).comp
        ModularGroup.jRatFuncEquiv.toAlgHom
    set φ₂ : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
      (MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant).comp
        MeromorphicFunction.ratFuncEquiv.toAlgHom
    have hX : φ₁ RatFunc.X = φ₂ RatFunc.X := by
      apply Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      intro z
      simp [φ₁, φ₂, β, jMapToSphere, MeromorphicFunction.coordinate_apply]
    have hpoly_hom :
        φ₁.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) =
          φ₂.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) :=
      Polynomial.algHom_ext (by simpa [RatFunc.algebraMap_X] using hX)
    have hpoly (p : Polynomial ℂ) :
        φ₁ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
          φ₂ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) :=
      AlgHom.congr_fun hpoly_hom p
    apply RingHom.ext
    intro r
    change φ₁ r = φ₂ r
    rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hpoly, hpoly]
  have hsep : (β ⁻¹' {((TauCeti.ModularForm.j testPointTwoI : ℂ) : OnePoint ℂ)}).Pairwise
      fun x x' ↦ ∃ g : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
        g x ≠ g x' := by
    intro x hx x' hx' hne
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hx'
    cases x with
    | ofCusp C => simp [β, jMapToSphere] at hx
    | ofQuotient p =>
    cases x' with
    | ofCusp C => simp [β, jMapToSphere] at hx'
    | ofQuotient p' =>
    induction p using Quotient.inductionOn with | h z =>
    induction p' using Quotient.inductionOn with | h z' =>
    have hj1 : TauCeti.ModularForm.j z = TauCeti.ModularForm.j testPointTwoI := by
      simpa [β, jMapToSphere] using hx
    have hj2 : TauCeti.ModularForm.j z' = TauCeti.ModularForm.j testPointTwoI := by
      simpa [β, jMapToSphere] using hx'
    obtain ⟨g₁, hg₁⟩ := ModularGroup.j_eq_j_iff.mp hj1.symm
    obtain ⟨g₂, hg₂⟩ := ModularGroup.j_eq_j_iff.mp hj2.symm
    rw [← hg₁, ← hg₂] at hne ⊢
    exact exists_meromorphicFunction_separating_orbit H hne
  have hdeg := MeromorphicFunction.finrank_ratFunc_eq_degree_of_pairwise_separated_fiber β hβ_alg
    (j_testPointTwoI_notMem_branchValues H) hsep
  exact hdeg.trans (degree_jMapToSphere H)

/-- `M(X(H))` is finite-dimensional over `RatFunc ℂ` for every finite-index `H ≤ SL(2, ℤ)`. -/
theorem finiteDimensional_ratFunc_meromorphicFunction (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    [Algebra (RatFunc ℂ) (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)]
    (halg : algebraMap (RatFunc ℂ)
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      ((Subgroup.compactifiedQuotientComap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R).comp
        ModularGroup.jRatFuncEquiv.toAlgHom).toRingHom) :
    FiniteDimensional (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  have hfin := finrank_ratFunc_meromorphicFunction_eq_index_withCenter H halg
  have hpos : 0 < Module.finrank (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
    rw [hfin]
    exact Subgroup.index_pos
  exact Module.finite_of_finrank_pos hpos

end PaperLib.VectorValuedModular
