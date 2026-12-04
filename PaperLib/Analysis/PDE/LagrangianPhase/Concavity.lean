/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LagrangianPhase.Calculus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Yuan's Exponential Concavity and Level-Set Convexity

Under standard Lean axioms, this module establishes convexity of critical and supercritical phase
superlevel sets and Yuan's exponential concavity transform `-exp(-μ * lagrangianPhase M)` on
bounded supercritical symmetric cones:

1. **Supercritical eigenvalue-angle inequalities (`arctan_add_arctan_ge_of_supercritical_phase`,
   `sin_le_add_of_le_arctan_add`, `sum_inv_mul_le_one_of_supercritical_phase`)**:
   subadditivity of concave `arctan` on `[0, ∞)` yields the sharp inequality
   `(|λ_k| + sin δ) * ∑_{i ≠ k} λ_i⁻¹ ≤ 1 - |λ_k| * sin δ` whenever `λ_k < 0` and
   `∑_i arctan λ_i ≥ (n - 2) * (π / 2) + δ` (`0 ≤ δ ≤ π`).
2. **Yuan's quadratic-form and exponential concavity (`yuanConcavityExponent`,
   `yuan_quadratic_nonneg`, `concaveOn_neg_exp_lagrangianPhase`)**: for `2 ≤ n`, `R ≥ 0`,
   `0 < δ ≤ π / 2`, and `μ ≥ 2 * R + 2 * R ^ 2 / sin δ`, the smooth operator
   `M ↦ -Real.exp (-μ * lagrangianPhase M)` is concave on the bounded supercritical cone.
3. **Convexity of critical and supercritical superlevel sets
   (`convex_superlevel_lagrangianPhase`)**: for `2 ≤ n` and every `c ≥ (n - 2) * (π / 2)`,
   `{M | c ≤ lagrangianPhase M}` is convex (Yuan 2006, Lemma 2.1).

## Main definitions

- `PaperLib.PDE.yuanConcavityExponent`: explicit exponent `2 * R + 2 * R ^ 2 / Real.sin δ`.

## Main results

- `PaperLib.PDE.arctan_add_arctan_ge_of_supercritical_phase`: pair-angle lower bound.
- `PaperLib.PDE.sin_le_add_of_le_arctan_add`: trigonometric pair-sum bound.
- `PaperLib.PDE.sum_inv_mul_le_one_of_supercritical_phase`: sharp inverse-sum bound for a negative
  eigenvalue in the critical/supercritical cone.
- `PaperLib.PDE.yuanConcavityExponent_def`, `PaperLib.PDE.yuanConcavityExponent_pos`,
  `PaperLib.PDE.yuanConcavityExponent_nonneg`: unfolding and sign properties of
  `yuanConcavityExponent`.
- `PaperLib.PDE.critical_tangent_quadratic_nonneg`: critical tangent-space quadratic inequality.
- `PaperLib.PDE.yuan_quadratic_nonneg`: spectral quadratic-form nonnegativity for Yuan's transform.
- `PaperLib.PDE.secondDeriv_lagrangianPhase_eq_spectral`: spectral second-derivative formula.
- `PaperLib.PDE.deriv2_neg_exp_lagrangianPhase_nonpos`: second-derivative sign for `-exp(-μ F)`.
- `PaperLib.PDE.concaveOn_neg_exp_lagrangianPhase_of_convex`: concavity on bounded convex cones.
- `PaperLib.PDE.convex_superlevel_lagrangianPhase`: convexity of `{M | c ≤ lagrangianPhase M}` for
  `c ≥ (n - 2) * (π / 2)` (`2 ≤ n`).
- `PaperLib.PDE.concaveOn_neg_exp_lagrangianPhase`: concavity of `-exp(-μ * F(M))`.

## References

- Y. Yuan, *Global solutions to special Lagrangian equations*, Proc. Amer. Math. Soc. **134**
  (2006), 1355–1358, `doi:10.1090/s0002-9939-05-08081-0`.
- T. C. Collins, S. Picard, and X. Wu, *Concavity of the Lagrangian phase operator and
  applications*, Calc. Var. Partial Differential Equations **56** (2017), Paper No. 89,
  `doi:10.1007/s00526-017-1191-z`.
- L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloq. Publ. **43**, Amer.
  Math. Soc., 1995, `doi:10.1090/coll/043`.
- N. V. Krylov, *Nonlinear Elliptic and Parabolic Equations of the Second Order*, D. Reidel
  Publishing Company, 1987, `doi:10.1007/978-94-010-9557-0`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Matrix Metric Set TopologicalSpace
open TauCeti.PDE (coefficientSymmetricPart coefficientSymmetricPart_apply
  coefficientSymmetricPart_isSymm)
open scoped ContDiff ENNReal Matrix Matrix.Norms.Elementwise NNReal RealInnerProductSpace Topology

/-! ### 1. Supercritical Eigenvalue-Angle and Inverse-Sum Inequalities -/

section EigenvalueInequalities

/-- Pair-angle sum lower bound: if `2 ≤ n` and `∑ k, arctan (lam k) ≥ (n - 2) * (π / 2) + δ`, then
`arctan (lam i) + arctan (lam j) ≥ δ` for every pair `i ≠ j`. -/
theorem arctan_add_arctan_ge_of_supercritical_phase {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin n → ℝ} {δ : ℝ}
    (hphase : ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ ∑ k : Fin n, Real.arctan (lam k))
    {i j : Fin n} (hij : i ≠ j) :
    δ ≤ Real.arctan (lam i) + Real.arctan (lam j) := by
  have hcompl_le : ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
      Real.arctan (lam k) ≤ ((n : ℝ) - 2) * (Real.pi / 2) := by
    have hcard : (((Finset.univ : Finset (Fin n)).erase i).erase j).card = n - 2 := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem hi_mem, Finset.card_fin]
      omega
    calc ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, Real.arctan (lam k)
        ≤ ∑ _k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, (Real.pi / 2) :=
          Finset.sum_le_sum fun k _ ↦ (Real.arctan_lt_pi_div_two (lam k)).le
      _ = ((((Finset.univ : Finset (Fin n)).erase i).erase j).card : ℝ) * (Real.pi / 2) := by
          simp
      _ = ((n : ℝ) - 2) * (Real.pi / 2) := by
          rw [hcard, Nat.cast_sub hn]; norm_num
  have hsplit : ∑ k : Fin n, Real.arctan (lam k) =
      Real.arctan (lam i) + Real.arctan (lam j) +
        ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, Real.arctan (lam k) := by
    have h1 := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun k ↦ Real.arctan (lam k)) (Finset.mem_univ i)).symm
    have h2 := (Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase i)
      (fun k ↦ Real.arctan (lam k))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
    linarith
  linarith

/-- Trigonometric pair-sum bound: if `0 ≤ δ ≤ π / 2` and `δ ≤ arctan a + arctan b`, then
`Real.sin δ ≤ a + b`. -/
theorem sin_le_add_of_le_arctan_add {a b δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_le : δ ≤ Real.pi / 2) (hsum : δ ≤ Real.arctan a + Real.arctan b) :
    Real.sin δ ≤ a + b := by
  have hsin_add : Real.sin (Real.arctan a + Real.arctan b) =
      (a + b) / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := by
    rw [Real.sin_add, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan,
      Real.sqrt_mul (by positivity : 0 ≤ 1 + a ^ 2)]
    have h1 : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt (1 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h1, h2]
  have hden_pos : 0 < Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hden_ge1 : 1 ≤ Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := by
    rw [Real.one_le_sqrt]; nlinarith
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  by_cases hle_pi : Real.arctan a + Real.arctan b ≤ Real.pi / 2
  · have hsin_le : Real.sin δ ≤ Real.sin (Real.arctan a + Real.arctan b) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle_pi hsum
    rw [hsin_add, le_div_iff₀ hden_pos] at hsin_le
    nlinarith
  · push Not at hle_pi
    have ha_pos : 0 < a := Real.arctan_pos.mp (by linarith [Real.arctan_lt_pi_div_two b])
    have hb_pos : 0 < b := Real.arctan_pos.mp (by linarith [Real.arctan_lt_pi_div_two a])
    have hinv : Real.arctan b⁻¹ = Real.pi / 2 - Real.arctan b := Real.arctan_inv_of_pos hb_pos
    have hge_inv : b⁻¹ ≤ a := Real.arctan_le_arctan_iff.mp (by linarith)
    have hab_ge1 : 1 ≤ a * b := by
      have := mul_le_mul_of_nonneg_right hge_inv hb_pos.le
      rwa [inv_mul_cancel₀ hb_pos.ne'] at this
    have h2_le : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b), hab_ge1]
    linarith [Real.sin_le_one δ]

private lemma arctan_add_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.arctan (a + b) ≤ Real.arctan a + Real.arctan b := by
  have hanti : AntitoneOn (deriv Real.arctan) (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    rw [Real.deriv_arctan]
    have hx_pos : 0 < 1 + x ^ 2 := by positivity
    exact one_div_le_one_div_of_le hx_pos (by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy])
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) Real.arctan :=
    (hanti.mono interior_subset).concaveOn_of_deriv (convex_Ici 0)
      Real.continuous_arctan.continuousOn
      (Real.differentiable_arctan.differentiableOn.mono interior_subset)
  by_cases hsum0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum0)
    have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
    have hw1 : b / (a + b) + a / (a + b) = 1 := by
      rw [← add_div, add_comm b a, div_self hpos.ne']
    have hw2 : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hpos.ne']
    have h1 := hconc.2 h0_mem (mem_Ici.mpr hpos.le)
      (div_nonneg hb hpos.le) (div_nonneg ha hpos.le) hw1
    have h2 := hconc.2 h0_mem (mem_Ici.mpr hpos.le)
      (div_nonneg ha hpos.le) (div_nonneg hb hpos.le) hw2
    have heq_a : (b / (a + b)) • (0 : ℝ) + (a / (a + b)) • (a + b) = a := by
      simp [smul_eq_mul, div_mul_cancel₀ a hpos.ne']
    have heq_b : (a / (a + b)) • (0 : ℝ) + (b / (a + b)) • (a + b) = b := by
      simp [smul_eq_mul, div_mul_cancel₀ b hpos.ne']
    rw [heq_a, Real.arctan_zero, smul_zero, zero_add, smul_eq_mul] at h1
    rw [heq_b, Real.arctan_zero, smul_zero, zero_add, smul_eq_mul] at h2
    have hsum := add_le_add h1 h2
    have hlhs : a / (a + b) * Real.arctan (a + b) + b / (a + b) * Real.arctan (a + b) =
        Real.arctan (a + b) := by
      rw [← add_mul, ← add_div, div_self hpos.ne', one_mul]
    rwa [hlhs] at hsum

private lemma arctan_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.arctan (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.arctan (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact (arctan_add_le_of_nonneg ha0 hs0).trans
        (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Sharp inverse-sum inequality in the critical/supercritical cone**:
if `2 ≤ n`, `0 ≤ δ ≤ π`, `∑ i, arctan (lam i) ≥ (n - 2) * (π / 2) + δ`, and `lam k < 0`, then
every `lam i` (`i ≠ k`) is strictly positive and
`(|lam k| + sin δ) * ∑_{i ≠ k} (lam i)⁻¹ ≤ 1 - |lam k| * sin δ` (in particular `≤ 1`). -/
theorem sum_inv_mul_le_one_of_supercritical_phase {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin n → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ Real.pi)
    (hphase : ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ ∑ i : Fin n, Real.arctan (lam i))
    {k : Fin n} (hk : lam k < 0) :
    (∀ i : Fin n, i ≠ k → 0 < lam i) ∧
    (|lam k| + Real.sin δ) * ∑ i ∈ (Finset.univ : Finset (Fin n)).erase k, (lam i)⁻¹ ≤
      1 - |lam k| * Real.sin δ := by
  have hpos_other : ∀ i : Fin n, i ≠ k → 0 < lam i := fun i hik ↦ by
    have hpair := arctan_add_arctan_ge_of_supercritical_phase hn hphase hik
    have hneg : Real.arctan (lam k) < 0 := Real.arctan_lt_zero.mpr hk
    exact Real.arctan_pos.mp (by linarith)
  refine ⟨hpos_other, ?_⟩
  set Sinv : ℝ := ∑ i ∈ (Finset.univ : Finset (Fin n)).erase k, (lam i)⁻¹
  have hcard_erase : ((Finset.univ : Finset (Fin n)).erase k).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  obtain ⟨i₀, hi₀_mem⟩ : ((Finset.univ : Finset (Fin n)).erase k).Nonempty := by
    rw [← Finset.card_pos, hcard_erase]; omega
  have hSinv_pos : 0 < Sinv :=
    Finset.sum_pos (fun i hi ↦ inv_pos.mpr (hpos_other i (Finset.mem_erase.mp hi).1))
      ⟨i₀, hi₀_mem⟩
  set α : ℝ := Real.arctan |lam k|
  set β : ℝ := Real.arctan Sinv
  have hα_pos : 0 < α := Real.arctan_pos.mpr (abs_pos.mpr hk.ne)
  have hβ_pos : 0 < β := Real.arctan_pos.mpr hSinv_pos
  have hsum_inv_angle : β ≤ Real.pi / 2 - α - δ := by
    have hsub : β ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)).erase k, Real.arctan (lam i)⁻¹ :=
      arctan_finset_sum_le _ _ fun i hi ↦
        (inv_pos.mpr (hpos_other i (Finset.mem_erase.mp hi).1)).le
    have hcompl : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase k, Real.arctan (lam i)⁻¹ =
        ((n : ℝ) - 1) * (Real.pi / 2) -
          ∑ i ∈ (Finset.univ : Finset (Fin n)).erase k, Real.arctan (lam i) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase k,
          Real.arctan (lam i)⁻¹ = Real.pi / 2 - Real.arctan (lam i) := fun i hi ↦
        Real.arctan_inv_of_pos (hpos_other i (Finset.mem_erase.mp hi).1)
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hcard_erase,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ Real.arctan (lam i)) (Finset.mem_univ k)).symm
    have hα_eq : Real.arctan (lam k) = -α := by
      have hneg_abs : -|lam k| = lam k := by rw [abs_of_neg hk, neg_neg]
      calc Real.arctan (lam k) = Real.arctan (-|lam k|) := by rw [hneg_abs]
        _ = -α := Real.arctan_neg |lam k|
    linarith
  have hcos_nonneg : 0 ≤ Real.cos (α + β + δ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_ab_nonneg : 0 ≤ Real.cos (α + β) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcosα_pos : 0 < Real.cos α := Real.cos_arctan_pos |lam k|
  have hcosβ_pos : 0 < Real.cos β := Real.cos_arctan_pos Sinv
  have hprod_pos : 0 < Real.cos α * Real.cos β := mul_pos hcosα_pos hcosβ_pos
  have hexp : Real.cos (α + β + δ) =
      Real.cos (α + β) * Real.cos δ - Real.sin (α + β) * Real.sin δ := Real.cos_add (α + β) δ
  have hle_cos1 : Real.cos (α + β) * Real.cos δ ≤ Real.cos (α + β) :=
    mul_le_of_le_one_right hcos_ab_nonneg (Real.cos_le_one δ)
  have hsin_le_cos : Real.sin (α + β) * Real.sin δ ≤ Real.cos (α + β) := by linarith
  have htan_α : Real.sin α / Real.cos α = |lam k| := by
    rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan |lam k|
  have htan_β : Real.sin β / Real.cos β = Sinv := by
    rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan Sinv
  have hdiv_sin : Real.sin (α + β) / (Real.cos α * Real.cos β) = |lam k| + Sinv := by
    rw [Real.sin_add, ← htan_α, ← htan_β]
    field_simp [hcosα_pos.ne', hcosβ_pos.ne']
  have hdiv_cos : Real.cos (α + β) / (Real.cos α * Real.cos β) = 1 - |lam k| * Sinv := by
    rw [Real.cos_add, ← htan_α, ← htan_β]
    field_simp [hcosα_pos.ne', hcosβ_pos.ne']
  have hdiv_ineq : (Real.sin (α + β) / (Real.cos α * Real.cos β)) * Real.sin δ ≤
      Real.cos (α + β) / (Real.cos α * Real.cos β) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsin_le_cos hprod_pos.le
  rw [hdiv_sin, hdiv_cos] at hdiv_ineq
  have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδ_le
  linarith [hdiv_ineq, hsin_nn]

end EigenvalueInequalities

/-! ### 2. Yuan's Exponential Concavity Transform and Level-Set Convexity -/

section YuanConcavityAndLevelSets

/-- Explicit exponent `μ(R, δ) = 2 * R + 2 * R ^ 2 / Real.sin δ` for **Yuan's exponential concavity
transform** `-Real.exp (-μ * lagrangianPhase M)` on symmetric matrices with eigenvalues in
`[-R, R]` and supercritical phase gap `δ`. -/
@[expose] def yuanConcavityExponent (R δ : ℝ) : ℝ :=
  2 * R + 2 * R ^ 2 / Real.sin δ

/-- Definitional unfolding of `yuanConcavityExponent`. -/
theorem yuanConcavityExponent_def (R δ : ℝ) :
    yuanConcavityExponent R δ = 2 * R + 2 * R ^ 2 / Real.sin δ := rfl

/-- `yuanConcavityExponent R δ` is strictly positive whenever `0 < R` and `0 < δ ≤ π / 2`. -/
theorem yuanConcavityExponent_pos {R δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ)
    (hδ_le : δ ≤ Real.pi / 2) :
    0 < yuanConcavityExponent R δ := by
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  rw [yuanConcavityExponent_def]
  positivity

/-- `yuanConcavityExponent R δ` is nonnegative whenever `0 ≤ R` and `0 < δ ≤ π / 2`. -/
theorem yuanConcavityExponent_nonneg {R δ : ℝ} (hR : 0 ≤ R) (hδ0 : 0 < δ)
    (hδ_le : δ ≤ Real.pi / 2) :
    0 ≤ yuanConcavityExponent R δ := by
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  rw [yuanConcavityExponent_def]
  positivity

private lemma sq_sum_le_sum_inv_mul_sum_sq {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, d i) ^ 2 ≤ (∑ i ∈ s, (w i)⁻¹) * ∑ i ∈ s, w i * (d i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i)⁻¹) (fun i ↦ Real.sqrt (w i) * d i)
  have hlhs : ∑ i ∈ s, Real.sqrt (w i)⁻¹ * (Real.sqrt (w i) * d i) = ∑ i ∈ s, d i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hwi : 0 < w i := hw i hi
    rw [Real.sqrt_inv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hwi).ne', one_mul]
  have hr1 : ∑ i ∈ s, (Real.sqrt (w i)⁻¹) ^ 2 = ∑ i ∈ s, (w i)⁻¹ :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (inv_pos.mpr (hw i hi)).le
  have hr2 : ∑ i ∈ s, (Real.sqrt (w i) * d i) ^ 2 = ∑ i ∈ s, w i * (d i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  rwa [hlhs, hr1, hr2] at hcs

/-- **Quasiconcavity quadratic-form inequality on the critical/supercritical tangent space**:
if `2 ≤ n`, `∑ i, arctan (lam i) ≥ (n - 2) * (π / 2)`, and `∑ i, H i i / (1 + lam i ^ 2) = 0`,
then `0 ≤ ∑ i, ∑ j, (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2`. -/
theorem critical_tangent_quadratic_nonneg {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin n → ℝ}
    (hphase : ((n : ℝ) - 2) * (Real.pi / 2) ≤ ∑ i : Fin n, Real.arctan (lam i))
    (H : Matrix (Fin n) (Fin n) ℝ)
    (htan : ∑ i : Fin n, H i i / (1 + lam i ^ 2) = 0) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
  have hphase0 : ((n : ℝ) - 2) * (Real.pi / 2) + 0 ≤ ∑ i : Fin n, Real.arctan (lam i) := by
    linarith
  have hoff_nn : ∀ i j : Fin n, i ≠ j →
      0 ≤ (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
    intro i j hij
    have hpair := sin_le_add_of_le_arctan_add le_rfl (by positivity)
      (arctan_add_arctan_ge_of_supercritical_phase hn hphase0 hij)
    rw [Real.sin_zero] at hpair
    exact mul_nonneg (div_nonneg hpair (by positivity)) (sq_nonneg _)
  let d : Fin n → ℝ := fun i ↦ H i i / (1 + lam i ^ 2)
  have hdiag_le : ∑ i : Fin n, 2 * lam i * (d i) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ i)]
    have hdiag_eq : 2 * lam i * (d i) ^ 2 =
        (lam i + lam i) / ((1 + lam i ^ 2) * (1 + lam i ^ 2)) * (H i i) ^ 2 := by
      dsimp only [d]
      have hden : (1 + lam i ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [← hdiag_eq]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j hj ↦ hoff_nn i j (Finset.mem_erase.mp hj).1.symm)
  refine le_trans ?_ hdiag_le
  by_cases hall : ∀ i : Fin n, 0 ≤ lam i
  · exact Finset.sum_nonneg fun i _ ↦ by positivity [hall i]
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨hpos_other, hinv_bd⟩ := sum_inv_mul_le_one_of_supercritical_phase hn le_rfl
      Real.pi_pos.le hphase0 hk
    rw [Real.sin_zero, add_zero, mul_zero, sub_zero] at hinv_bd
    let s : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase k
    have hw_pos : ∀ i ∈ s, 0 < lam i := fun i hi ↦ hpos_other i (Finset.mem_erase.mp hi).1
    have hcs := sq_sum_le_sum_inv_mul_sum_sq s lam d hw_pos
    have hsum_d : ∑ i ∈ s, d i = -d k := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) d (Finset.mem_univ k)
      linarith [htan]
    have hmul_abs := mul_le_mul_of_nonneg_left hcs (abs_nonneg (lam k))
    have hprod_le : |lam k| * ((∑ i ∈ s, (lam i)⁻¹) * ∑ i ∈ s, lam i * (d i) ^ 2) ≤
        ∑ i ∈ s, lam i * (d i) ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_pos i hi).le (sq_nonneg _)) hinv_bd
    have hmain : |lam k| * (d k) ^ 2 ≤ ∑ i ∈ s, lam i * (d i) ^ 2 := by
      rw [hsum_d, neg_sq] at hmul_abs
      exact hmul_abs.trans hprod_le
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ 2 * lam i * (d i) ^ 2) (Finset.mem_univ k)).symm
    have hlk : lam k = -|lam k| := by rw [abs_of_neg hk, neg_neg]
    have hs_eq : ∑ i ∈ s, 2 * lam i * (d i) ^ 2 = 2 * ∑ i ∈ s, lam i * (d i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hs_eq, hlk]
    linarith

/-- **Yuan's supercritical quadratic-form inequality** (`2 ≤ n`):
if `0 ≤ R`, `0 < δ ≤ π / 2`, `yuanConcavityExponent R δ ≤ μ`, `|lam i| ≤ R` for all `i`, and
`∑ i, arctan (lam i) ≥ (n - 2) * (π / 2) + δ`, then for every matrix `H`,
`0 ≤ μ * (∑ i, H i i / (1 + lam i ^ 2)) ^ 2 +
  ∑ i, ∑ j, (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2`. -/
theorem yuan_quadratic_nonneg {n : ℕ} (hn : 2 ≤ n) {R δ μ : ℝ}
    (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    (hμ : yuanConcavityExponent R δ ≤ μ)
    {lam : Fin n → ℝ} (hlam_bd : ∀ i : Fin n, |lam i| ≤ R)
    (hphase : ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ ∑ i : Fin n, Real.arctan (lam i))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ μ * (∑ i : Fin n, H i i / (1 + lam i ^ 2)) ^ 2 +
      ∑ i : Fin n, ∑ j : Fin n,
        (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hμ_nn : 0 ≤ μ := (yuanConcavityExponent_nonneg hR hδ0 hδ_le).trans hμ
  have hoff_nn : ∀ i j : Fin n, i ≠ j →
      0 ≤ (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
    intro i j hij
    have hpair := sin_le_add_of_le_arctan_add hδ0.le hδ_le
      (arctan_add_arctan_ge_of_supercritical_phase hn hphase hij)
    have hnn : 0 ≤ lam i + lam j := hsin_pos.le.trans hpair
    exact mul_nonneg (div_nonneg hnn (by positivity)) (sq_nonneg _)
  let d : Fin n → ℝ := fun i ↦ H i i / (1 + lam i ^ 2)
  have hdiag_le : ∑ i : Fin n, 2 * lam i * (d i) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (H i j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ i)]
    have hdiag_eq : 2 * lam i * (d i) ^ 2 =
        (lam i + lam i) / ((1 + lam i ^ 2) * (1 + lam i ^ 2)) * (H i i) ^ 2 := by
      dsimp only [d]
      have hden : (1 + lam i ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [← hdiag_eq]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j hj ↦ hoff_nn i j (Finset.mem_erase.mp hj).1.symm)
  suffices hdiag_goal : 0 ≤ μ * (∑ i : Fin n, d i) ^ 2 + ∑ i : Fin n, 2 * lam i * (d i) ^ 2 by
    exact hdiag_goal.trans (add_le_add le_rfl hdiag_le)
  by_cases hall : ∀ i : Fin n, 0 ≤ lam i
  · exact add_nonneg (mul_nonneg hμ_nn (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ by positivity [hall i])
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨hpos_other, hinv_bd⟩ := sum_inv_mul_le_one_of_supercritical_phase hn hδ0.le
      (by linarith [Real.pi_pos]) hphase hk
    let s : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase k
    have hw_pos : ∀ i ∈ s, 0 < lam i := fun i hi ↦ hpos_other i (Finset.mem_erase.mp hi).1
    have hcs := sq_sum_le_sum_inv_mul_sum_sq s lam d hw_pos
    set σ : ℝ := ∑ i : Fin n, d i
    set S : ℝ := ∑ i ∈ s, d i
    have hdk : d k = σ - S := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) d (Finset.mem_univ k)
      linarith
    have hmul_c := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ |lam k| + Real.sin δ)
    have h1_le : (|lam k| + Real.sin δ) * ∑ i ∈ s, (lam i)⁻¹ ≤ 1 :=
      hinv_bd.trans (by nlinarith [abs_nonneg (lam k), hsin_pos.le])
    have hS_bound : (|lam k| + Real.sin δ) * S ^ 2 ≤ ∑ i ∈ s, lam i * (d i) ^ 2 := by
      refine hmul_c.trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_pos i hi).le (sq_nonneg _)) h1_le
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ 2 * lam i * (d i) ^ 2) (Finset.mem_univ k)).symm
    have hs_eq : ∑ i ∈ s, 2 * lam i * (d i) ^ 2 = 2 * ∑ i ∈ s, lam i * (d i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hlk : lam k = -|lam k| := by rw [abs_of_neg hk, neg_neg]
    have habs_le : |lam k| ≤ R := hlam_bd k
    have hμ_low : 2 * |lam k| + 2 * |lam k| ^ 2 / Real.sin δ ≤ μ := by
      refine le_trans ?_ hμ
      rw [yuanConcavityExponent_def]
      refine add_le_add (by linarith) ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) habs_le 2) (by norm_num)) hsin_pos.le
    have hsq_id : μ * σ ^ 2 + 2 * (-|lam k|) * (σ - S) ^ 2 +
        2 * ((|lam k| + Real.sin δ) * S ^ 2) =
        2 * Real.sin δ * (S + (|lam k| / Real.sin δ) * σ) ^ 2 +
          (μ - (2 * |lam k| + 2 * |lam k| ^ 2 / Real.sin δ)) * σ ^ 2 := by
      field_simp [hsin_pos.ne']
      ring
    have hquad_nn : 0 ≤ μ * σ ^ 2 + 2 * (-|lam k|) * (σ - S) ^ 2 +
        2 * ((|lam k| + Real.sin δ) * S ^ 2) := by
      rw [hsq_id]
      exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hμ_low) (sq_nonneg _))
    rw [hsplit, hs_eq, hlk, hdk]
    linarith [hS_bound, hquad_nn]

/-- Spectral second-derivative formula for `lagrangianPhase` at any real matrix `M`: writing
`U = ↑(isHermitian_coefficientSymmetricPart M).eigenvectorUnitary` and
`Hs = Uᵀ * coefficientSymmetricPart H * U`,
`deriv (deriv (fun t ↦ lagrangianPhase (M + t • H))) 0 =
  -∑ i, ∑ j, (lam i + lam j) / ((1 + lam i ^ 2) * (1 + lam j ^ 2)) * (Hs i j) ^ 2`. -/
theorem secondDeriv_lagrangianPhase_eq_spectral {n : ℕ}
    (M H : Matrix (Fin n) (Fin n) ℝ) :
    deriv (deriv (fun t : ℝ ↦ lagrangianPhase (M + t • H))) 0 =
      -∑ i : Fin n, ∑ j : Fin n,
        ((isHermitian_coefficientSymmetricPart M).eigenvalues i +
          (isHermitian_coefficientSymmetricPart M).eigenvalues j) /
          ((1 + (isHermitian_coefficientSymmetricPart M).eigenvalues i ^ 2) *
            (1 + (isHermitian_coefficientSymmetricPart M).eigenvalues j ^ 2)) *
          ((((isHermitian_coefficientSymmetricPart M).eigenvectorUnitary :
              Matrix (Fin n) (Fin n) ℝ)ᵀ *
            coefficientSymmetricPart H *
            ((isHermitian_coefficientSymmetricPart M).eigenvectorUnitary :
              Matrix (Fin n) (Fin n) ℝ)) i j) ^ 2 := by
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hM.eigenvectorUnitary
  set Hs : Matrix (Fin n) (Fin n) ℝ := Uᵀ * coefficientSymmetricPart H * U
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have hspec : coefficientSymmetricPart M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
  have hHs_conj : coefficientSymmetricPart H = U * Hs * Uᵀ := by
    calc coefficientSymmetricPart H = 1 * coefficientSymmetricPart H * 1 := by simp
      _ = (U * Uᵀ) * coefficientSymmetricPart H * (U * Uᵀ) := by rw [hUU]
      _ = U * Hs * Uᵀ := by simp [Hs, Matrix.mul_assoc]
  have hHs_symm : Hs.IsSymm := by
    dsimp only [Hs]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (coefficientSymmetricPart_isSymm H).eq, Matrix.mul_assoc]
  have hfun_eq : (fun t : ℝ ↦ lagrangianPhase (M + t • H)) =
      fun t : ℝ ↦ lagrangianPhase (U * Matrix.diagonal hM.eigenvalues * Uᵀ +
        t • (U * Hs * Uᵀ)) := funext fun t ↦ by
    have hsym_lin : coefficientSymmetricPart (M + t • H) =
        U * Matrix.diagonal hM.eigenvalues * Uᵀ + t • (U * Hs * Uᵀ) := by
      rw [← hspec, ← hHs_conj]
      ext i j
      simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc lagrangianPhase (M + t • H)
        = lagrangianPhase (coefficientSymmetricPart (M + t • H)) :=
          (lagrangianPhase_coefficientSymmetricPart _).symm
      _ = lagrangianPhase (U * Matrix.diagonal hM.eigenvalues * Uᵀ + t • (U * Hs * Uᵀ)) := by
          rw [hsym_lin]
  calc deriv (deriv (fun t : ℝ ↦ lagrangianPhase (M + t • H))) 0
      = deriv (deriv (fun t : ℝ ↦ lagrangianPhase
          (U * Matrix.diagonal hM.eigenvalues * Uᵀ + t • (U * Hs * Uᵀ)))) 0 :=
        congrArg (fun f ↦ deriv (deriv f) 0) hfun_eq
    _ = deriv (deriv (fun t : ℝ ↦ lagrangianPhase
          (Matrix.diagonal hM.eigenvalues + t • Hs))) 0 :=
        secondDeriv_lagrangianPhase_conj_orthogonal hUU
    _ = -∑ i : Fin n, ∑ j : Fin n,
          (hM.eigenvalues i + hM.eigenvalues j) /
            ((1 + hM.eigenvalues i ^ 2) * (1 + hM.eigenvalues j ^ 2)) * (Hs i j) ^ 2 :=
        secondDeriv_lagrangianPhase_diagonal hM.eigenvalues hHs_symm

/-- Second derivative along a line `t ↦ -Real.exp (-μ * lagrangianPhase (M + t • H))` at `t = 0`
is nonpositive whenever `M` lies in the supercritical eigenvalue-bounded cone (`2 ≤ n`,
`0 ≤ R`, `0 < δ ≤ π / 2`, `yuanConcavityExponent R δ ≤ μ`). -/
theorem deriv2_neg_exp_lagrangianPhase_nonpos {n : ℕ} (hn : 2 ≤ n) {R δ μ : ℝ}
    (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    (hμ : yuanConcavityExponent R δ ≤ μ)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_bd : ∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R)
    (hM_phase : ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    deriv (deriv (fun t : ℝ ↦ -Real.exp (-μ * lagrangianPhase (M + t • H)))) 0 ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ lagrangianPhase (M + t • H)
  have hφ_c2 : ContDiff ℝ 2 φ :=
    (contDiff_lagrangianPhase.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ (deriv φ t) t := fun t ↦
    (hφ_c2.differentiable (by norm_num)) t |>.hasDerivAt
  have hφ_d2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 := by
    have hd : Differentiable ℝ (deriv φ) :=
      (contDiff_succ_iff_deriv.mp hφ_c2).2.2.differentiable one_ne_zero
    exact hd 0 |>.hasDerivAt
  let ψ : ℝ → ℝ := fun t ↦ -Real.exp (-μ * φ t)
  have hψ_d1 : ∀ t : ℝ, HasDerivAt ψ (μ * Real.exp (-μ * φ t) * deriv φ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ -μ * φ s) (-μ * deriv φ t) t := (hφ_d1 t).const_mul (-μ)
    have h2 : HasDerivAt (fun s ↦ Real.exp (-μ * φ s))
        (Real.exp (-μ * φ t) * (-μ * deriv φ t)) t := h1.exp
    have h3 := h2.neg
    convert h3 using 1; ring
  have hderiv_ψ : deriv ψ = fun t ↦ μ * Real.exp (-μ * φ t) * deriv φ t :=
    funext fun t ↦ (hψ_d1 t).deriv
  have hψ_d2 : HasDerivAt (deriv ψ)
      (-μ * Real.exp (-μ * φ 0) * (μ * (deriv φ 0) ^ 2 - deriv (deriv φ) 0)) 0 := by
    rw [hderiv_ψ]
    have h_exp : HasDerivAt (fun t ↦ μ * Real.exp (-μ * φ t))
        (μ * (Real.exp (-μ * φ 0) * (-μ * deriv φ 0))) 0 :=
      (((hφ_d1 0).const_mul (-μ)).exp).const_mul μ
    have hprod := h_exp.mul hφ_d2
    convert hprod using 1; ring
  change deriv (deriv ψ) 0 ≤ 0
  rw [hψ_d2.deriv]
  have hμ_nn : 0 ≤ μ := (yuanConcavityExponent_nonneg hR hδ0 hδ_le).trans hμ
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hM.eigenvectorUnitary
  set Hs : Matrix (Fin n) (Fin n) ℝ := Uᵀ * coefficientSymmetricPart H * U
  have hd1_eq : deriv φ 0 = ∑ i : Fin n, Hs i i / (1 + hM.eigenvalues i ^ 2) := by
    have hUU : U * Uᵀ = 1 := by
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
    have hspec : coefficientSymmetricPart M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
    have hHs_conj : coefficientSymmetricPart H = U * Hs * Uᵀ := by
      calc coefficientSymmetricPart H = 1 * coefficientSymmetricPart H * 1 := by simp
        _ = (U * Uᵀ) * coefficientSymmetricPart H * (U * Uᵀ) := by rw [hUU]
        _ = U * Hs * Uᵀ := by simp [Hs, Matrix.mul_assoc]
    have hfun_eq : φ = fun t : ℝ ↦ lagrangianPhase (Matrix.diagonal hM.eigenvalues + t • Hs) :=
      funext fun t ↦ by
        have hsym_lin : coefficientSymmetricPart (M + t • H) =
            U * (Matrix.diagonal hM.eigenvalues + t • Hs) * Uᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hspec, ← hHs_conj]
          ext i j
          simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
        dsimp only [φ]
        rw [← lagrangianPhase_coefficientSymmetricPart (M + t • H), hsym_lin,
          lagrangianPhase_conj_orthogonal _ U hUU]
    rw [hfun_eq]
    exact (hasDerivAt_lagrangianPhase_diagonal hM.eigenvalues Hs).deriv
  have hd2_eq : deriv (deriv φ) 0 =
      -∑ i : Fin n, ∑ j : Fin n,
        (hM.eigenvalues i + hM.eigenvalues j) /
          ((1 + hM.eigenvalues i ^ 2) * (1 + hM.eigenvalues j ^ 2)) * (Hs i j) ^ 2 :=
    secondDeriv_lagrangianPhase_eq_spectral M H
  have hphase_eig : ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤
      ∑ i : Fin n, Real.arctan (hM.eigenvalues i) := by
    rwa [← lagrangianPhase_coefficientSymmetricPart M, lagrangianPhase_eq_sum_eigenvalues hM]
      at hM_phase
  have hyuan := yuan_quadratic_nonneg hn hR hδ0 hδ_le hμ hM_bd hphase_eig Hs
  have hbrack_nn : 0 ≤ μ * (deriv φ 0) ^ 2 - deriv (deriv φ) 0 := by
    rw [hd1_eq, hd2_eq, sub_neg_eq_add]
    exact hyuan
  have hprod_nn : 0 ≤ μ * Real.exp (-μ * φ 0) * (μ * (deriv φ 0) ^ 2 - deriv (deriv φ) 0) :=
    mul_nonneg (mul_nonneg hμ_nn (Real.exp_pos _).le) hbrack_nn
  linarith

private lemma concaveOn_of_line_deriv2_nonpos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : Set V} (hD : Convex ℝ D) {g : V → ℝ}
    (hc2 : ∀ x ∈ D, ∀ y ∈ D, ContDiff ℝ 2 (fun t : ℝ ↦ g (x + t • (y - x))))
    (hd2 : ∀ x ∈ D, ∀ v : V, deriv (deriv (fun t : ℝ ↦ g (x + t • v))) 0 ≤ 0) :
    ConcaveOn ℝ D g := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hf_c2 : ContDiff ℝ 2 f := hc2 x hx y hy
  have hf_d1 : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hf_d2 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp hf_c2).2.2.differentiable one_ne_zero
  have hf_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f := by
    refine concaveOn_of_deriv2_nonpos' (convex_Icc 0 1) hf_d1.differentiableOn
      hf_d2.differentiableOn fun t₀ ht₀ ↦ ?_
    have hshift : (fun s : ℝ ↦ f (t₀ + s)) =
        fun s : ℝ ↦ g ((x + t₀ • (y - x)) + s • (y - x)) := funext fun s ↦ by
      dsimp only [f]; congr 1; rw [add_smul, add_assoc]
    have hd1_shift : ∀ s : ℝ, deriv (fun u : ℝ ↦ f (t₀ + u)) s = deriv f (t₀ + s) := fun s ↦ by
      have hc : HasDerivAt (fun u : ℝ ↦ f (t₀ + u)) (deriv f (t₀ + s) * 1) s :=
        HasDerivAt.comp s (hf_d1 (t₀ + s)).hasDerivAt ((hasDerivAt_id s).const_add t₀)
      rw [mul_one] at hc
      exact hc.deriv
    have hd2_shift : deriv (deriv (fun u : ℝ ↦ f (t₀ + u))) 0 = deriv (deriv f) t₀ := by
      rw [funext hd1_shift]
      have hc : HasDerivAt (fun u : ℝ ↦ deriv f (t₀ + u)) (deriv (deriv f) (t₀ + 0) * 1) 0 :=
        HasDerivAt.comp (0 : ℝ) (hf_d2 (t₀ + 0)).hasDerivAt ((hasDerivAt_id (0 : ℝ)).const_add t₀)
      rw [add_zero, mul_one] at hc
      exact hc.deriv
    have hmem_t₀ : x + t₀ • (y - x) ∈ D := by
      have heq : x + t₀ • (y - x) = (1 - t₀) • x + t₀ • y := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact hD hx hy (sub_nonneg.mpr ht₀.2) ht₀.1 (by ring)
    change deriv (deriv f) t₀ ≤ 0
    rw [← hd2_shift, hshift]
    exact hd2 (x + t₀ • (y - x)) hmem_t₀ (y - x)
  have hseg := hf_conc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have h0 : f 0 = g x := by simp [f]
  have h1 : f 1 = g y := by simp [f]
  have hb_pt : f (a • (0 : ℝ) + b • (1 : ℝ)) = g (a • x + b • y) := by
    dsimp only [f]
    congr 1
    have hb_eq : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
    rw [hb_eq,
      show x + b • (y - x) = (1 - b) • x + b • y by rw [sub_smul, one_smul, smul_sub]; abel,
      show 1 - b = a by linarith]
  rwa [h0, h1, hb_pt] at hseg

/-- **Yuan's exponential concavity theorem on matrices**: on any convex subset `D` of
`Matrix (Fin n) (Fin n) ℝ` (`2 ≤ n`) on which all eigenvalues of `coefficientSymmetricPart M` lie in
`[-R, R]` (`0 ≤ R`) and `lagrangianPhase M ≥ (n - 2) * (π / 2) + δ` (`0 < δ ≤ π / 2`), the
smooth operator `M ↦ -Real.exp (-μ * lagrangianPhase M)` is concave whenever
`yuanConcavityExponent R δ ≤ μ`. -/
theorem concaveOn_neg_exp_lagrangianPhase_of_convex {n : ℕ} (hn : 2 ≤ n) {R δ μ : ℝ}
    (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    (hμ : yuanConcavityExponent R δ ≤ μ)
    {D : Set (Matrix (Fin n) (Fin n) ℝ)} (hD : Convex ℝ D)
    (hD_bd : ∀ M ∈ D, ∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R)
    (hD_phase : ∀ M ∈ D, ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M) :
    ConcaveOn ℝ D (fun M : Matrix (Fin n) (Fin n) ℝ ↦ -Real.exp (-μ * lagrangianPhase M)) := by
  refine concaveOn_of_line_deriv2_nonpos hD (fun M _ N _ ↦ ?_) (fun M hM H ↦ ?_)
  · have hφ : ContDiff ℝ 2 (fun t : ℝ ↦ lagrangianPhase (M + t • (N - M))) :=
      (contDiff_lagrangianPhase.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact ((contDiff_const.mul hφ).exp).neg
  · exact deriv2_neg_exp_lagrangianPhase_nonpos hn hR hδ0 hδ_le hμ (hD_bd M hM) (hD_phase M hM) H

private lemma abs_eigenvalues_coefficientSymmetricPart_le {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ (n : ℝ) * ‖M‖ := by
  set hS := isHermitian_coefficientSymmetricPart M
  have hentry : ∀ p q : Fin n, ‖coefficientSymmetricPart M p q‖ ≤ ‖M‖ := fun p q ↦ by
    rw [coefficientSymmetricPart_apply, Real.norm_eq_abs]
    have hpq : |M p q| ≤ ‖M‖ := by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm M
    have hqp : |M q p| ≤ ‖M‖ := by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm M
    have hsum : |M p q + M q p| ≤ 2 * ‖M‖ := by linarith [abs_add_le (M p q) (M q p)]
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have h0 := hS.abs_eigenvalues₀_le_of_entry_le hentry
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i)
  simpa [Matrix.IsHermitian.eigenvalues, Fintype.card_fin] using h0

private lemma coefficientSymmetricPart_add_smul_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    coefficientSymmetricPart (M + c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      coefficientSymmetricPart M + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul]
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, Matrix.one_apply_ne hji, smul_eq_mul]
    ring

private lemma lagrangianPhase_mono_add_smul_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    lagrangianPhase M ≤ lagrangianPhase (M + c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [← lagrangianPhase_coefficientSymmetricPart M,
    ← lagrangianPhase_coefficientSymmetricPart (M + c • 1),
    coefficientSymmetricPart_add_smul_one]
  have h1_herm : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_one.smul c
  have hpsd : ((coefficientSymmetricPart M + c • 1) - coefficientSymmetricPart M).PosSemidef := by
    rw [add_sub_cancel_left]
    exact Matrix.PosSemidef.one.smul hc
  exact lagrangianPhase_le_of_posSemidef_sub (isHermitian_coefficientSymmetricPart M)
    ((isHermitian_coefficientSymmetricPart M).add h1_herm) hpsd

/-- **Convexity of critical and supercritical phase superlevel sets**: for `2 ≤ n` and every
`c ≥ (n - 2) * (π / 2)`, the set `{M : Matrix (Fin n) (Fin n) ℝ | c ≤ lagrangianPhase M}` is
convex. -/
theorem convex_superlevel_lagrangianPhase {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : ((n : ℝ) - 2) * (Real.pi / 2) ≤ c) :
    Convex ℝ {M : Matrix (Fin n) (Fin n) ℝ | c ≤ lagrangianPhase M} := by
  have hstrict : ∀ c₀ : ℝ, ((n : ℝ) - 2) * (Real.pi / 2) < c₀ →
      Convex ℝ {M : Matrix (Fin n) (Fin n) ℝ | c₀ ≤ lagrangianPhase M} := by
    intro c₀ hc₀ M₀ hM₀ M₁ hM₁ a b ha hb hab
    set δ : ℝ := min ((c₀ - ((n : ℝ) - 2) * (Real.pi / 2)) / 2) (Real.pi / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity [Real.pi_pos])
    have hδ_le : δ ≤ Real.pi / 2 := (min_le_right _ _).trans (by linarith [Real.pi_pos])
    set m_low : ℝ := ((n : ℝ) - 2) * (Real.pi / 2) + δ
    have hm_lt_c₀ : m_low < c₀ := by
      have : δ ≤ (c₀ - ((n : ℝ) - 2) * (Real.pi / 2)) / 2 := min_le_left _ _
      dsimp only [m_low]; linarith
    let seg : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 - t) • M₀ + t • M₁
    let ψ : ℝ → ℝ → ℝ := fun K t ↦ lagrangianPhase (seg t + K • (1 : Matrix (Fin n) (Fin n) ℝ))
    have hgap : ∀ K : ℝ, 0 ≤ K → (∀ t ∈ Icc (0 : ℝ) 1, m_low ≤ ψ K t) →
        ∀ t ∈ Icc (0 : ℝ) 1, c₀ ≤ ψ K t := by
      intro K hK hK_low
      set R_K : ℝ := (n : ℝ) * (‖M₀‖ + ‖M₁‖ + K + 1) + 1
      have hR_pos : 0 < R_K := by positivity
      set μ_K : ℝ := yuanConcavityExponent R_K δ
      have hμ_pos : 0 < μ_K := yuanConcavityExponent_pos hR_pos hδ_pos hδ_le
      let D_seg : Set (Matrix (Fin n) (Fin n) ℝ) :=
        (fun t : ℝ ↦ seg t + K • (1 : Matrix (Fin n) (Fin n) ℝ)) '' Icc 0 1
      have hD_conv : Convex ℝ D_seg := by
        rintro _ ⟨t₀, ht₀, rfl⟩ _ ⟨t₁, ht₁, rfl⟩ u v hu hv huv
        refine ⟨u * t₀ + v * t₁, ⟨by nlinarith [ht₀.1, ht₁.1], by nlinarith [ht₀.2, ht₁.2]⟩, ?_⟩
        dsimp only [seg]
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have huv1 : 1 - (u * t₀ + v * t₁) = u * (1 - t₀) + v * (1 - t₁) := by linarith
        rw [huv1]
        have hK1 : K = u * K + v * K := by nlinarith
        conv_lhs => rw [hK1]
        ring
      have hD_bd : ∀ A ∈ D_seg,
          ∀ i : Fin n, |(isHermitian_coefficientSymmetricPart A).eigenvalues i| ≤ R_K := by
        rintro A ⟨t, ht, rfl⟩ i
        refine (abs_eigenvalues_coefficientSymmetricPart_le _ i).trans ?_
        have hnorm_seg : ‖seg t + K • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤
            ‖M₀‖ + ‖M₁‖ + K + 1 := by
          have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have h1_norm : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
            rw [Matrix.norm_le_iff zero_le_one]
            intro p q
            by_cases hpq : p = q
            · subst hpq; simp
            · simp [Matrix.one_apply_ne hpq]
          calc ‖(1 - t) • M₀ + t • M₁ + K • (1 : Matrix (Fin n) (Fin n) ℝ)‖
              ≤ ‖(1 - t) • M₀ + t • M₁‖ + ‖K • (1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_add_le _ _
            _ ≤ ‖(1 - t) • M₀‖ + ‖t • M₁‖ + ‖K • (1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ = (1 - t) * ‖M₀‖ + t * ‖M₁‖ + K * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
                rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht1,
                  Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hK]
            _ ≤ 1 * ‖M₀‖ + 1 * ‖M₁‖ + K * 1 + 1 := by
                have hM₀_nn : 0 ≤ ‖M₀‖ := norm_nonneg M₀
                have hM₁_nn : 0 ≤ ‖M₁‖ := norm_nonneg M₁
                nlinarith [ht.1, ht.2, h1_norm]
            _ = ‖M₀‖ + ‖M₁‖ + K + 1 := by ring
        calc (n : ℝ) * ‖seg t + K • (1 : Matrix (Fin n) (Fin n) ℝ)‖
            ≤ (n : ℝ) * (‖M₀‖ + ‖M₁‖ + K + 1) :=
              mul_le_mul_of_nonneg_left hnorm_seg (Nat.cast_nonneg n)
          _ ≤ R_K := by dsimp only [R_K]; linarith
      have hD_ph : ∀ A ∈ D_seg, m_low ≤ lagrangianPhase A := by
        rintro A ⟨t, ht, rfl⟩; exact hK_low t ht
      have hconc := concaveOn_neg_exp_lagrangianPhase_of_convex hn hR_pos.le hδ_pos hδ_le
        le_rfl hD_conv hD_bd hD_ph
      intro t ht
      have hA₀_mem : M₀ + K • 1 ∈ D_seg := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [seg]⟩
      have hA₁_mem : M₁ + K • 1 ∈ D_seg := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [seg]⟩
      have hcomb : (1 - t) • (M₀ + K • (1 : Matrix (Fin n) (Fin n) ℝ)) + t • (M₁ + K • 1) =
          seg t + K • 1 := by
        dsimp only [seg]
        rw [smul_add, smul_add, smul_smul, smul_smul]
        have hK1 : ((1 - t) * K) • (1 : Matrix (Fin n) (Fin n) ℝ) + (t * K) • 1 = K • 1 := by
          rw [← add_smul]; congr 1; ring
        calc (1 - t) • M₀ + ((1 - t) * K) • (1 : Matrix (Fin n) (Fin n) ℝ) +
              (t • M₁ + (t * K) • 1)
            = ((1 - t) • M₀ + t • M₁) + (((1 - t) * K) • 1 + (t * K) • 1) := by abel
          _ = ((1 - t) • M₀ + t • M₁) + K • 1 := by rw [hK1]
      have hineq := hconc.2 hA₀_mem hA₁_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [hcomb] at hineq
      have h0_ge : c₀ ≤ lagrangianPhase (M₀ + K • 1) :=
        le_trans hM₀ (lagrangianPhase_mono_add_smul_one M₀ hK)
      have h1_ge : c₀ ≤ lagrangianPhase (M₁ + K • 1) :=
        le_trans hM₁ (lagrangianPhase_mono_add_smul_one M₁ hK)
      have hexp0 : -Real.exp (-μ_K * c₀) ≤ -Real.exp (-μ_K * lagrangianPhase (M₀ + K • 1)) :=
        neg_le_neg (Real.exp_le_exp.mpr (by nlinarith))
      have hexp1 : -Real.exp (-μ_K * c₀) ≤ -Real.exp (-μ_K * lagrangianPhase (M₁ + K • 1)) :=
        neg_le_neg (Real.exp_le_exp.mpr (by nlinarith))
      have hrhs_ge : -Real.exp (-μ_K * c₀) ≤
          (1 - t) • (-Real.exp (-μ_K * lagrangianPhase (M₀ + K • 1))) +
            t • (-Real.exp (-μ_K * lagrangianPhase (M₁ + K • 1))) := by
        simp only [smul_eq_mul]
        nlinarith [sub_nonneg.mpr ht.2, ht.1]
      have hexp_le : Real.exp (-μ_K * ψ K t) ≤ Real.exp (-μ_K * c₀) := by
        dsimp only [ψ]; linarith [hrhs_ge.trans hineq]
      have hlin_le := Real.exp_le_exp.mp hexp_le
      nlinarith
    have hex_Kbig : ∃ K_big : ℝ, 0 ≤ K_big ∧ ∀ t ∈ Icc (0 : ℝ) 1, m_low ≤ ψ K_big t := by
      have hc₀_lt_max : c₀ < (n : ℝ) * (Real.pi / 2) :=
        lt_of_le_of_lt hM₀ (lagrangianPhase_lt_mul_pi_div_two (by omega) M₀)
      have hm_lt_max : m_low / (n : ℝ) < Real.pi / 2 := by
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [div_lt_iff₀ hn_pos, mul_comm]
        exact hm_lt_c₀.trans hc₀_lt_max
      have htend : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
        tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
      obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
        (htend.eventually (lt_mem_nhds hm_lt_max))
      set B_norm : ℝ := (n : ℝ) * (‖M₀‖ + ‖M₁‖)
      set K_big : ℝ := max 0 (B_norm + max 0 L₀)
      refine ⟨K_big, le_max_left _ _, fun t ht ↦ ?_⟩
      have hpsd_L₀ : (coefficientSymmetricPart (seg t + K_big • 1) -
          L₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
        rw [coefficientSymmetricPart_add_smul_one]
        set hSt := isHermitian_coefficientSymmetricPart (seg t)
        have hseg_norm : ‖seg t‖ ≤ ‖M₀‖ + ‖M₁‖ := by
          calc ‖(1 - t) • M₀ + t • M₁‖ ≤ ‖(1 - t) • M₀‖ + ‖t • M₁‖ := norm_add_le _ _
            _ = (1 - t) * ‖M₀‖ + t * ‖M₁‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                  Real.norm_of_nonneg ht.1]
            _ ≤ 1 * ‖M₀‖ + 1 * ‖M₁‖ := by
                nlinarith [norm_nonneg M₀, norm_nonneg M₁, ht.1, ht.2]
            _ = ‖M₀‖ + ‖M₁‖ := by ring
        have heig_nn : ∀ i : Fin n, 0 ≤ hSt.eigenvalues i + (K_big - L₀) := fun i ↦ by
          have habs := abs_eigenvalues_coefficientSymmetricPart_le (seg t) i
          have hle_B : (n : ℝ) * ‖seg t‖ ≤ B_norm :=
            mul_le_mul_of_nonneg_left hseg_norm (Nat.cast_nonneg n)
          have hlow : -B_norm ≤ hSt.eigenvalues i := by linarith [neg_abs_le (hSt.eigenvalues i)]
          have hKb : B_norm + L₀ ≤ K_big :=
            (add_le_add le_rfl (le_max_right 0 L₀)).trans (le_max_right _ _)
          linarith
        have hrew : coefficientSymmetricPart (seg t) + K_big • 1 - L₀ • 1 =
            coefficientSymmetricPart (seg t) + (K_big - L₀) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [sub_smul]; abel
        rw [hrew]
        set U : Matrix (Fin n) (Fin n) ℝ := ↑hSt.eigenvectorUnitary
        have hUU : U * Uᵀ = 1 := by
          simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
            Matrix.mem_unitaryGroup_iff.mp hSt.eigenvectorUnitary.prop
        have hspec :
            coefficientSymmetricPart (seg t) = U * Matrix.diagonal hSt.eigenvalues * Uᵀ := by
          simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial] using hSt.spectral_theorem
        have hdiag_shift : coefficientSymmetricPart (seg t) + (K_big - L₀) • 1 =
            U * Matrix.diagonal (fun i ↦ hSt.eigenvalues i + (K_big - L₀)) * Uᵀ := by
          have hd_const : Matrix.diagonal (fun _ : Fin n ↦ K_big - L₀) =
              (K_big - L₀) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            ext p q; by_cases hpq : p = q
            · subst hpq; simp
            · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
          have h1U : (K_big - L₀) • (1 : Matrix (Fin n) (Fin n) ℝ) =
              U * Matrix.diagonal (fun _ : Fin n ↦ K_big - L₀) * Uᵀ := by
            rw [hd_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
          calc coefficientSymmetricPart (seg t) + (K_big - L₀) • 1
              = U * Matrix.diagonal hSt.eigenvalues * Uᵀ +
                  U * Matrix.diagonal (fun _ : Fin n ↦ K_big - L₀) * Uᵀ :=
                congrArg₂ (· + ·) hspec h1U
            _ = U * (Matrix.diagonal hSt.eigenvalues +
                  Matrix.diagonal (fun _ : Fin n ↦ K_big - L₀)) * Uᵀ := by
                rw [← Matrix.add_mul, ← Matrix.mul_add]
            _ = U * Matrix.diagonal (fun i ↦ hSt.eigenvalues i + (K_big - L₀)) * Uᵀ := by
                rw [Matrix.diagonal_add]
        rw [hdiag_shift]
        have hdiag_psd : (Matrix.diagonal (fun i ↦ hSt.eigenvalues i + (K_big - L₀))).PosSemidef :=
          Matrix.PosSemidef.diagonal heig_nn
        simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          hdiag_psd.mul_mul_conjTranspose_same U
      have hL₀_herm : (L₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm]; exact Matrix.isSymm_one.smul L₀
      have hmono := lagrangianPhase_le_of_posSemidef_sub hL₀_herm
        (isHermitian_coefficientSymmetricPart (seg t + K_big • 1)) hpsd_L₀
      rw [lagrangianPhase_coefficientSymmetricPart, lagrangianPhase_smul_one] at hmono
      have hgt : m_low / (n : ℝ) < Real.arctan L₀ := hL₀ L₀ le_rfl
      have hn_pos : (0 : ℝ) < n := by positivity
      have hm_le : m_low ≤ (n : ℝ) * Real.arctan L₀ := by
        have := (div_lt_iff₀ hn_pos).mp hgt
        linarith
      exact hm_le.trans hmono
    obtain ⟨K_big, hKbig_nn, hKbig_low⟩ := hex_Kbig
    have hψ_lip : ∀ K₁ K₂ t : ℝ, |ψ K₁ t - ψ K₂ t| ≤ (n : ℝ) * |K₁ - K₂| := by
      intro K₁ K₂ t
      set δK : ℝ := |K₁ - K₂|
      have hle1 : ψ K₁ t ≤ ψ (K₂ + δK) t := by
        have hdiff : (seg t + (K₂ + δK) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            (seg t + K₁ • 1) + (K₂ + δK - K₁) • 1 := by
          rw [sub_smul, add_smul]; abel
        dsimp only [ψ]
        rw [hdiff]
        exact lagrangianPhase_mono_add_smul_one _
          (by dsimp only [δK]; linarith [le_abs_self (K₁ - K₂)])
      have hle2 : ψ K₂ t ≤ ψ (K₁ + δK) t := by
        have hdiff : (seg t + (K₁ + δK) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            (seg t + K₂ • 1) + (K₁ + δK - K₂) • 1 := by
          rw [sub_smul, add_smul]; abel
        dsimp only [ψ]
        rw [hdiff]
        exact lagrangianPhase_mono_add_smul_one _
          (by dsimp only [δK]; linarith [neg_abs_le (K₁ - K₂)])
      have hshift_ub : ∀ A : Matrix (Fin n) (Fin n) ℝ,
          lagrangianPhase (A + δK • 1) - lagrangianPhase A ≤ (n : ℝ) * δK := fun A ↦ by
        set hSA := isHermitian_coefficientSymmetricPart A
        set U : Matrix (Fin n) (Fin n) ℝ := ↑hSA.eigenvectorUnitary
        have hUU : U * Uᵀ = 1 := by
          simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
            Matrix.mem_unitaryGroup_iff.mp hSA.eigenvectorUnitary.prop
        have hspec : coefficientSymmetricPart A = U * Matrix.diagonal hSA.eigenvalues * Uᵀ := by
          simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial] using hSA.spectral_theorem
        have hspec_shift : coefficientSymmetricPart (A + δK • 1) =
            U * Matrix.diagonal (fun i ↦ hSA.eigenvalues i + δK) * Uᵀ := by
          rw [coefficientSymmetricPart_add_smul_one]
          have hd_const : Matrix.diagonal (fun _ : Fin n ↦ δK) =
              δK • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            ext p q; by_cases hpq : p = q
            · subst hpq; simp
            · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
          have h1U : δK • (1 : Matrix (Fin n) (Fin n) ℝ) =
              U * Matrix.diagonal (fun _ : Fin n ↦ δK) * Uᵀ := by
            rw [hd_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
          calc coefficientSymmetricPart A + δK • 1
              = U * Matrix.diagonal hSA.eigenvalues * Uᵀ +
                  U * Matrix.diagonal (fun _ : Fin n ↦ δK) * Uᵀ :=
                congrArg₂ (· + ·) hspec h1U
            _ = U * (Matrix.diagonal hSA.eigenvalues +
                  Matrix.diagonal (fun _ : Fin n ↦ δK)) * Uᵀ := by
                rw [← Matrix.add_mul, ← Matrix.mul_add]
            _ = U * Matrix.diagonal (fun i ↦ hSA.eigenvalues i + δK) * Uᵀ := by
                rw [Matrix.diagonal_add]
        have hpA : lagrangianPhase A = ∑ i : Fin n, Real.arctan (hSA.eigenvalues i) := by
          rw [← lagrangianPhase_coefficientSymmetricPart A, lagrangianPhase_eq_sum_eigenvalues hSA]
        have hpAsh : lagrangianPhase (A + δK • 1) =
            ∑ i : Fin n, Real.arctan (hSA.eigenvalues i + δK) := by
          rw [← lagrangianPhase_coefficientSymmetricPart (A + δK • 1), hspec_shift,
            lagrangianPhase_conj_orthogonal _ U hUU, lagrangianPhase_diagonal]
        rw [hpAsh, hpA, ← Finset.sum_sub_distrib]
        calc ∑ i : Fin n, (Real.arctan (hSA.eigenvalues i + δK) - Real.arctan (hSA.eigenvalues i))
            ≤ ∑ _i : Fin n, δK := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hlip1 := Convex.norm_image_sub_le_of_norm_deriv_le
                (f := Real.arctan) (s := univ) (x := hSA.eigenvalues i)
                (y := hSA.eigenvalues i + δK) (C := 1)
                (fun x _ ↦ Real.differentiable_arctan x)
                (fun x _ ↦ by
                  rw [Real.deriv_arctan, Real.norm_of_nonneg (by positivity)]
                  exact div_le_one_of_le₀ (by nlinarith) (by positivity))
                convex_univ (mem_univ (hSA.eigenvalues i)) (mem_univ (hSA.eigenvalues i + δK))
              rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, one_mul,
                abs_of_nonneg (abs_nonneg _)] at hlip1
              exact (le_abs_self _).trans hlip1
          _ = (n : ℝ) * δK := by simp
      have hub1 : ψ K₁ t - ψ K₂ t ≤ (n : ℝ) * δK := by
        have h := hshift_ub (seg t + K₂ • 1)
        dsimp only [ψ] at hle1 ⊢
        rw [add_assoc, ← add_smul] at h
        linarith
      have hub2 : ψ K₂ t - ψ K₁ t ≤ (n : ℝ) * δK := by
        have h := hshift_ub (seg t + K₁ • 1)
        dsimp only [ψ] at hle2 ⊢
        rw [add_assoc, ← add_smul] at h
        linarith
      exact abs_le.mpr ⟨by linarith, hub1⟩
    let S_good : Set ℝ := {K : ℝ | ∀ t ∈ Icc (0 : ℝ) 1, m_low ≤ ψ K t}
    have hclosed : IsClosed (S_good ∩ Icc 0 K_big) := by
      have hS_eq : S_good = ⋂ t ∈ Icc (0 : ℝ) 1, {K : ℝ | m_low ≤ ψ K t} := by
        ext K; simp [S_good]
      rw [hS_eq]
      refine IsClosed.inter (isClosed_biInter fun t _ ↦ ?_) isClosed_Icc
      exact isClosed_le continuous_const
        (continuous_lagrangianPhase.comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    have hopen_rel : ∀ K₀ ∈ S_good ∩ Icc 0 K_big,
        ∃ r > 0, Metric.ball K₀ r ∩ Icc 0 K_big ⊆ S_good ∩ Icc 0 K_big := by
      rintro K₀ ⟨hK₀_S, hK₀_I⟩
      have hK₀_c₀ : ∀ t ∈ Icc (0 : ℝ) 1, c₀ ≤ ψ K₀ t := hgap K₀ hK₀_I.1 hK₀_S
      refine ⟨(c₀ - m_low) / ((n : ℝ) + 1), by positivity,
        fun K ⟨hK_ball, hK_I⟩ ↦ ⟨fun t ht ↦ ?_, hK_I⟩⟩
      rw [Metric.mem_ball, Real.dist_eq] at hK_ball
      have hlip := (abs_le.mp (hψ_lip K₀ K t)).2
      have hdist_le : |K₀ - K| ≤ (c₀ - m_low) / ((n : ℝ) + 1) := by
        rw [abs_sub_comm]; exact hK_ball.le
      have hmul : (n : ℝ) * |K₀ - K| ≤ (n : ℝ) * ((c₀ - m_low) / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hdist_le (Nat.cast_nonneg n)
      have hstrict_gap : (n : ℝ) * ((c₀ - m_low) / ((n : ℝ) + 1)) < c₀ - m_low := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith [hm_lt_c₀]
      linarith [hK₀_c₀ t ht, hlip, hmul, hstrict_gap]
    have hne : (S_good ∩ Icc 0 K_big).Nonempty := ⟨K_big, hKbig_low, right_mem_Icc.mpr hKbig_nn⟩
    have hbdd : BddBelow (S_good ∩ Icc 0 K_big) := ⟨0, fun _ hK ↦ hK.2.1⟩
    set K_star : ℝ := sInf (S_good ∩ Icc 0 K_big)
    have hK_star_mem : K_star ∈ S_good ∩ Icc 0 K_big := hclosed.csInf_mem hne hbdd
    have hK_star_zero : K_star = 0 := by
      by_contra hne0
      have hpos : 0 < K_star := lt_of_le_of_ne hK_star_mem.2.1 (Ne.symm hne0)
      obtain ⟨r, hr, hsub⟩ := hopen_rel K_star hK_star_mem
      set δr : ℝ := min (r / 2) K_star
      have hδr_pos : 0 < δr := lt_min (half_pos hr) hpos
      have hmem_sub : K_star - δr ∈ S_good ∩ Icc 0 K_big := by
        refine hsub ⟨?_, ⟨by dsimp only [δr]; linarith [min_le_right (r / 2) K_star],
          by linarith [hK_star_mem.2.2]⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, show K_star - δr - K_star = -δr by ring, abs_neg,
          abs_of_pos hδr_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      linarith [csInf_le hbdd hmem_sub]
    have h0_good : (0 : ℝ) ∈ S_good := hK_star_zero ▸ hK_star_mem.1
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hres := hgap 0 le_rfl h0_good b hb_mem
    dsimp only [ψ, seg] at hres
    rw [zero_smul, add_zero, show 1 - b = a by linarith] at hres
    exact hres
  intro M₀ hM₀ M₁ hM₁ a b ha hb hab
  change c ≤ lagrangianPhase (a • M₀ + b • M₁)
  by_contra hlt
  push Not at hlt
  have hn_pos : 0 < n := by omega
  have hlim : Tendsto (fun k : ℕ ↦ lagrangianPhase ((a • M₀ + b • M₁) + ((k : ℝ) + 1)⁻¹ • 1))
      atTop (𝓝 (lagrangianPhase (a • M₀ + b • M₁))) := by
    have ht0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmat : Tendsto
        (fun k : ℕ ↦ (a • M₀ + b • M₁) + ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
        atTop (𝓝 ((a • M₀ + b • M₁) + (0 : ℝ) • 1)) :=
      tendsto_const_nhds.add (ht0.smul_const _)
    rw [zero_smul, add_zero] at hmat
    exact continuous_lagrangianPhase.continuousAt.tendsto.comp hmat
  have hge_all : ∀ k : ℕ,
      c ≤ lagrangianPhase ((a • M₀ + b • M₁) + ((k : ℝ) + 1)⁻¹ • 1) := fun k ↦ by
    set ε : ℝ := ((k : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have h0_lt : c < lagrangianPhase (M₀ + ε • 1) :=
      lt_of_le_of_lt hM₀ (lagrangianPhase_lt_add_smul_one hn_pos M₀ hε)
    have h1_lt : c < lagrangianPhase (M₁ + ε • 1) :=
      lt_of_le_of_lt hM₁ (lagrangianPhase_lt_add_smul_one hn_pos M₁ hε)
    set c_ε : ℝ := min (lagrangianPhase (M₀ + ε • 1)) (lagrangianPhase (M₁ + ε • 1))
    have hc_lt_cε : c < c_ε := lt_min h0_lt h1_lt
    have hcomb : a • (M₀ + ε • 1) + b • (M₁ + ε • 1) = (a • M₀ + b • M₁) + ε • 1 := by
      rw [smul_add, smul_add]
      have h1 : a • (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) + b • (ε • 1) = ε • 1 := by
        rw [← add_smul, hab, one_smul]
      calc a • M₀ + a • (ε • 1) + (b • M₁ + b • (ε • 1))
          = (a • M₀ + b • M₁) + (a • (ε • 1) + b • (ε • 1)) := by abel
        _ = (a • M₀ + b • M₁) + ε • 1 := by rw [h1]
    have hmem0 : M₀ + ε • 1 ∈ {M | c_ε ≤ lagrangianPhase M} :=
      min_le_left (lagrangianPhase (M₀ + ε • 1)) (lagrangianPhase (M₁ + ε • 1))
    have hmem1 : M₁ + ε • 1 ∈ {M | c_ε ≤ lagrangianPhase M} :=
      min_le_right (lagrangianPhase (M₀ + ε • 1)) (lagrangianPhase (M₁ + ε • 1))
    have hmem := hstrict c_ε (hc.trans_lt hc_lt_cε) hmem0 hmem1 ha hb hab
    change c_ε ≤ lagrangianPhase (a • (M₀ + ε • 1) + b • (M₁ + ε • 1)) at hmem
    rw [hcomb] at hmem
    exact hc_lt_cε.le.trans hmem
  exact hlt.not_ge (ge_of_tendsto hlim (Eventually.of_forall hge_all))

/-- **Yuan's exponential concavity on the supercritical bounded symmetric cone**:
for `2 ≤ n`, `0 ≤ R`, `0 < δ ≤ π / 2`, and `yuanConcavityExponent R δ ≤ μ`, the set
`{M : Matrix (Fin n) (Fin n) ℝ |
  (∀ i, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R) ∧
  (n - 2) * (π / 2) + δ ≤ lagrangianPhase M}`
is convex and `M ↦ -Real.exp (-μ * lagrangianPhase M)` is concave on it. -/
theorem concaveOn_neg_exp_lagrangianPhase {n : ℕ} (hn : 2 ≤ n) {R δ μ : ℝ}
    (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    (hμ : yuanConcavityExponent R δ ≤ μ) :
    ConcaveOn ℝ
      {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R) ∧
        ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M}
      (fun M ↦ -Real.exp (-μ * lagrangianPhase M)) := by
  have hconv : Convex ℝ
      {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i : Fin n, |(isHermitian_coefficientSymmetricPart M).eigenvalues i| ≤ R) ∧
        ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ lagrangianPhase M} := by
    rw [Set.ofPred_and]
    refine Convex.inter ?_
      (convex_superlevel_lagrangianPhase hn (c := ((n : ℝ) - 2) * (Real.pi / 2) + δ)
        (by linarith))
    intro M₀ hM₀ M₁ hM₁ a b ha hb hab i
    set hS := isHermitian_coefficientSymmetricPart (a • M₀ + b • M₁)
    set hS₀ := isHermitian_coefficientSymmetricPart M₀
    set hS₁ := isHermitian_coefficientSymmetricPart M₁
    have hlin : coefficientSymmetricPart (a • M₀ + b • M₁) =
        a • coefficientSymmetricPart M₀ + b • coefficientSymmetricPart M₁ := by
      ext p q; simp only [coefficientSymmetricPart_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    let v := hS.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
    have hRayleigh : hS.eigenvalues i =
        ⟪v, (coefficientSymmetricPart (a • M₀ + b • M₁)).toEuclideanLin v⟫_ℝ := by
      rw [hS.toEuclideanLin_eigenvectorBasis i, RCLike.ofReal_real_eq_id, id_eq,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hquad_bd : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
        (∀ j : Fin n, |hB.eigenvalues j| ≤ R) →
        |⟪v, B.toEuclideanLin v⟫_ℝ| ≤ R := fun B hB hBeig ↦ by
      have hv_exp : v = ∑ j : Fin n, ⟪hB.eigenvectorBasis j, v⟫_ℝ • hB.eigenvectorBasis j :=
        (hB.eigenvectorBasis.sum_repr' v).symm
      have hparseval : ∑ j : Fin n, ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2 = 1 := by
        have hp := hB.eigenvectorBasis.sum_sq_norm_inner_right v
        rwa [hv_norm, one_pow] at hp
      conv_lhs => rw [hv_exp, hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      calc |∑ j : Fin n, hB.eigenvalues j * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2|
          ≤ ∑ j : Fin n, |hB.eigenvalues j * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |hB.eigenvalues j| * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖)]
        _ ≤ ∑ j : Fin n, R * ‖⟪hB.eigenvectorBasis j, v⟫_ℝ‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hBeig j) (sq_nonneg _)
        _ = R := by rw [← Finset.mul_sum, hparseval, mul_one]
    rw [hRayleigh, hlin, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc |a * ⟪v, (coefficientSymmetricPart M₀).toEuclideanLin v⟫_ℝ +
            b * ⟪v, (coefficientSymmetricPart M₁).toEuclideanLin v⟫_ℝ|
        ≤ |a * ⟪v, (coefficientSymmetricPart M₀).toEuclideanLin v⟫_ℝ| +
            |b * ⟪v, (coefficientSymmetricPart M₁).toEuclideanLin v⟫_ℝ| := abs_add_le _ _
      _ = a * |⟪v, (coefficientSymmetricPart M₀).toEuclideanLin v⟫_ℝ| +
            b * |⟪v, (coefficientSymmetricPart M₁).toEuclideanLin v⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := add_le_add
          (mul_le_mul_of_nonneg_left (hquad_bd _ hS₀ hM₀) ha)
          (mul_le_mul_of_nonneg_left (hquad_bd _ hS₁ hM₁) hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  exact concaveOn_neg_exp_lagrangianPhase_of_convex hn hR hδ0 hδ_le hμ hconv
    (fun _ hM ↦ hM.1) (fun _ hM ↦ hM.2)

/-- Non-vacuity witness for `yuanConcavityExponent` and `concaveOn_neg_exp_lagrangianPhase` in
`Fin 2` (`R = 1`, `δ = π / 4`, diagonal identity matrices), together with strict non-convexity
of the subcritical superlevel set `{M | 0 ≤ lagrangianPhase M}` in `Fin 3` (`diag(10, -3, 1)`
vs `diag(10, 1, -3)`). -/
private theorem lagrangianPhase_concavity_witness :
    0 < yuanConcavityExponent 1 (Real.pi / 4) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M = 1 → (Real.pi / 4 : ℝ) ≤ lagrangianPhase M) ∧
    ¬ Convex ℝ {M : Matrix (Fin 3) (Fin 3) ℝ | (0 : ℝ) ≤ lagrangianPhase M} := by
  refine ⟨yuanConcavityExponent_pos one_pos (by positivity [Real.pi_pos])
      (by linarith [Real.pi_pos]),
    fun M hM ↦ ?_, fun hconv ↦ ?_⟩
  · subst hM
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) from
      Matrix.diagonal_one.symm, lagrangianPhase_diagonal]
    norm_num [Fin.sum_univ_two, Real.arctan_one]
    linarith [Real.pi_pos]
  · set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, -3, 1]
    set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 1, -3]
    have h10_3 : Real.arctan 3 ≤ Real.arctan 10 := Real.arctan_mono (by norm_num)
    have hA : A ∈ {M : Matrix (Fin 3) (Fin 3) ℝ | (0 : ℝ) ≤ lagrangianPhase M} := by
      simp only [Set.mem_ofPred_eq, A, lagrangianPhase_diagonal, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.arctan_neg,
        Real.arctan_one]
      linarith [Real.pi_pos]
    have hB : B ∈ {M : Matrix (Fin 3) (Fin 3) ℝ | (0 : ℝ) ≤ lagrangianPhase M} := by
      simp only [Set.mem_ofPred_eq, B, lagrangianPhase_diagonal, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.arctan_neg,
        Real.arctan_one]
      linarith [Real.pi_pos]
    have hmid_mem := hconv hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Matrix.diagonal ![10, -1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    change (0 : ℝ) ≤ lagrangianPhase ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) at hmid_mem
    rw [hmid_eq, lagrangianPhase_diagonal] at hmid_mem
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.arctan_neg, Real.arctan_one] at hmid_mem
    linarith [Real.arctan_lt_pi_div_two 10]

end YuanConcavityAndLevelSets

end PaperLib.PDE
