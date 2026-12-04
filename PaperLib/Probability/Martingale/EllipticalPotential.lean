module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Probability.Martingale.VonBahrEsseen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.VanRyzin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Elliptical Potential Lemma, Sherman–Morrison Quadratic Recursion, and Lai–Wei Martingale Bounds

Deterministic rank-one determinant and leverage bounds, telescoping elliptical potential
inequalities, the Sherman–Morrison quadratic-form recursion of Lai and Wei (1982), self-normalized
martingale quadratic-form bounds, strong consistency of ordinary least squares (OLS) for
predictable regressors, and nontrivial sharpness witnesses.

`\label{sec:elliptical-potential}`, `\label{lem:elliptical-rank-one-potential}`,
`\label{lem:elliptical-telescoping}`, `\label{lem:elliptical-sherman-morrison-quad}`,
`\label{thm:elliptical-self-normalized}`, `\label{thm:elliptical-lai-wei-ols}`, and
`\label{prop:elliptical-witnesses}`.

## Main declarations

* `Matrix.posSemidef_sum_vecMulVec`, `Matrix.isHermitian_sum_vecMulVec`,
  `Matrix.PosDef.add_vecMulVec_ofLp`, `Matrix.PosDef.det_add_vecMulVec_ofLp`,
  `Matrix.PosDef.inner_inv_add_vecMulVec_ofLp`, `Matrix.PosDef.inner_inv_add_vecMulVec_ofLp_self`,
  `Matrix.PosDef.inner_inv_add_vecMulVec_ofLp_le_log_det_div`,
  `Matrix.elliptical_potential_sum_le_log_det_div`, `Matrix.sherman_morrison_quad_sum_eq`:
  deterministic rank-one determinant, leverage, elliptical potential, and Sherman–Morrison bounds.
* `ProbabilityTheory.self_normalized_martingale_log_det`,
  `ProbabilityTheory.lai_wei_self_normalized_log_norm`,
  `ProbabilityTheory.lai_wei_self_normalized_log_maxEigenvalue`,
  `ProbabilityTheory.lai_wei_ols_ae_tendsto`,
  `ProbabilityTheory.lai_wei_ols_ae_tendsto_of_maxEigenvalue`:
  self-normalized martingale quadratic-form bounds and Lai–Wei OLS strong consistency.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  NNReal ProbabilityTheory RealInnerProductSpace

/-! ### 1. Deterministic Elliptical Potential and Sherman–Morrison Quadratic Recursion -/

namespace Matrix

section BasicPosDef

private lemma posSemidef_vecMulVec_self_real {ι : Type*} (u : ι → ℝ) :
    (vecMulVec u u).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star u

/-- A finite sum of real rank-one outer products `vecMulVec (u i) (u i)` is positive
semidefinite. -/
theorem posSemidef_sum_vecMulVec {ι : Type*} [Finite ι] {κ : Type*} (s : Finset κ)
    (u : κ → ι → ℝ) :
    (∑ i ∈ s, vecMulVec (u i) (u i)).PosSemidef :=
  Finset.sum_induction (fun i ↦ vecMulVec (u i) (u i)) PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero (fun i _ ↦ posSemidef_vecMulVec_self_real (u i))

/-- A finite sum of real rank-one outer products `vecMulVec (u i) (u i)` is Hermitian. -/
theorem isHermitian_sum_vecMulVec {ι : Type*} [Finite ι] {κ : Type*} (s : Finset κ)
    (u : κ → ι → ℝ) :
    (∑ i ∈ s, vecMulVec (u i) (u i)).IsHermitian :=
  (posSemidef_sum_vecMulVec s u).isHermitian

variable {ι : Type*} [Finite ι]

/-- Adding a real rank-one update `vecMulVec x.ofLp x.ofLp` preserves positive definiteness. -/
theorem PosDef.add_vecMulVec_ofLp {V : Matrix ι ι ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ ι) :
    (V + vecMulVec x.ofLp x.ofLp).PosDef := by
  simpa only [star_trivial] using hV.add_vecMulVec_self_star x.ofLp

private lemma posDef_add_sum_vecMulVec {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    (V₀ + ∑ k ∈ Finset.Icc 1 n, vecMulVec (x k).ofLp (x k).ofLp).PosDef :=
  hV₀.add_posSemidef (posSemidef_sum_vecMulVec _ fun k ↦ (x k).ofLp)

end BasicPosDef

section RankOneAndPotential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dot (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM M x y

omit [DecidableEq ι] in
private lemma mulVec_vecMulVec_real (u v w : ι → ℝ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_vecMulVec_toEuclideanLin (x u v : EuclideanSpace ℝ ι) :
    ⟪u, (vecMulVec x.ofLp x.ofLp).toEuclideanLin v⟫_ℝ = ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, mulVec_vecMulVec_real, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct_comm u.ofLp x.ofLp, dotProduct_comm v.ofLp x.ofLp, mul_comm]

private lemma vecMulVec_toEuclideanLin_apply (x v : EuclideanSpace ℝ ι) :
    (vecMulVec x.ofLp x.ofLp).toEuclideanLin v = ⟪x, v⟫_ℝ • x := by
  apply WithLp.ofLp_injective 2
  change vecMulVec x.ofLp x.ofLp *ᵥ v.ofLp = (⟪x, v⟫_ℝ • x).ofLp
  rw [mulVec_vecMulVec_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm v.ofLp x.ofLp]; rfl

/-- `‖(CFC.sqrt S)⁻¹.toEuclideanLin u‖ ^ 2` equals `⟪u, S⁻¹.toEuclideanLin u⟫_ℝ` for `S.PosDef`. -/
theorem PosDef.norm_toEuclideanLin_inv_sqrt_sq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S)⁻¹.toEuclideanLin u‖ ^ 2 = ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ := by
  have hsqrt_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hsymm : ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := (isHermitian_iff_isSymm.mp hsqrt_herm.inv).eq
  have hmul : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    simpa only [sub_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one] using
      (hS.inv_sub_eq_conjugate 0).symm
  have hquad := ((CFC.sqrt S)⁻¹).inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℝ) u
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hsymm, hmul] at hquad
  rw [← real_inner_self_eq_norm_sq, hquad]

/-- Bound `‖S⁻¹.toEuclideanLin u‖ ^ 2 ≤ (minEig S)⁻¹ * ‖(CFC.sqrt S)⁻¹.toEuclideanLin u‖ ^ 2`. -/
theorem PosDef.norm_toEuclideanLin_inv_sq_le [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u : EuclideanSpace ℝ ι) :
    ‖S⁻¹.toEuclideanLin u‖ ^ 2 ≤ (minEig S)⁻¹ * ‖(CFC.sqrt S)⁻¹.toEuclideanLin u‖ ^ 2 := by
  have h1 := norm_toEuclideanLin_sq_le_l2_opNorm_mul_weightedNorm_sq hS.inv.posSemidef u
  rwa [weightedNorm_sq_of_posSemidef hS.inv.posSemidef, l2_opNorm_inv_eq_inv_minEig hS,
    ← hS.norm_toEuclideanLin_inv_sqrt_sq] at h1

/-- **Rank-one matrix determinant lemma** on `EuclideanSpace ℝ ι`. -/
theorem PosDef.det_add_vecMulVec_ofLp {V : Matrix ι ι ℝ} (hV : V.PosDef) (x : EuclideanSpace ℝ ι) :
    (V + vecMulVec x.ofLp x.ofLp).det = V.det * (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ) := by
  rw [det_add_vecMulVec hV.isUnit x.ofLp x.ofLp, inner_toEuclideanLin_eq_dot]

/-- **Sherman–Morrison bilinear pairing identity** for `V' = V + vecMulVec x.ofLp x.ofLp`. -/
theorem PosDef.inner_inv_add_vecMulVec_ofLp {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x u w : EuclideanSpace ℝ ι) :
    ⟪u, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin w⟫_ℝ =
      ⟪u, V⁻¹.toEuclideanLin w⟫_ℝ -
        (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ)⁻¹ *
          ⟪x, V⁻¹.toEuclideanLin u⟫_ℝ * ⟪x, V⁻¹.toEuclideanLin w⟫_ℝ := by
  have hinv : (V + vecMulVec x.ofLp x.ofLp)⁻¹ = V⁻¹ -
      (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ)⁻¹ • vecMulVec (V⁻¹ *ᵥ x.ofLp) (x.ofLp ᵥ* V⁻¹) := by
    simpa only [star_trivial, inner_toEuclideanLin_eq_dot] using
      hV.inv_add_vecMulVec_self_star x.ofLp
  have hrow : x.ofLp ᵥ* V⁻¹ = V⁻¹ *ᵥ x.ofLp := by
    rw [← mulVec_transpose, (isHermitian_iff_isSymm.mp hV.inv.isHermitian).eq]
  have hvec : (V⁻¹.toEuclideanLin x).ofLp = V⁻¹ *ᵥ x.ofLp := rfl
  rw [hinv, map_sub, LinearMap.sub_apply, inner_sub_right, map_smul, LinearMap.smul_apply,
    inner_smul_right, hrow, ← hvec, inner_vecMulVec_toEuclideanLin,
    ← inner_toEuclideanLin_comm hV.inv.isHermitian x u,
    ← inner_toEuclideanLin_comm hV.inv.isHermitian x w]
  ring

/-- Right-vector Sherman–Morrison pairing identity for `V + vecMulVec x.ofLp x.ofLp`. -/
theorem PosDef.inner_inv_add_vecMulVec_ofLp_right {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x u : EuclideanSpace ℝ ι) :
    ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin u⟫_ℝ =
      ⟪x, V⁻¹.toEuclideanLin u⟫_ℝ / (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ) := by
  have ha : 0 ≤ ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [← weightedNorm_sq_of_posSemidef hV.inv.posSemidef]; exact sq_nonneg _
  rw [hV.inner_inv_add_vecMulVec_ofLp x x u]
  field_simp [show 1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ ≠ 0 by linarith]; ring

/-- Diagonal leverage identity for `V + vecMulVec x.ofLp x.ofLp`. -/
theorem PosDef.inner_inv_add_vecMulVec_ofLp_self {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ =
      ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ / (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ) :=
  hV.inner_inv_add_vecMulVec_ofLp_right x x

/-- Every updated leverage score lies in `[0, 1)`. -/
theorem PosDef.inner_inv_add_vecMulVec_ofLp_mem_Ico {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ ∈ Set.Ico (0 : ℝ) 1 := by
  have ha : 0 ≤ ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [← weightedNorm_sq_of_posSemidef hV.inv.posSemidef]; exact sq_nonneg _
  rw [hV.inner_inv_add_vecMulVec_ofLp_self]
  exact ⟨div_nonneg ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- **Single-step elliptical potential bound** against `Real.log (V'.det / V.det)`. -/
theorem PosDef.inner_inv_add_vecMulVec_ofLp_le_log_det_div {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ ≤
      Real.log ((V + vecMulVec x.ofLp x.ofLp).det / V.det) := by
  have ha : 0 ≤ ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [← weightedNorm_sq_of_posSemidef hV.inv.posSemidef]; exact sq_nonneg _
  have hu : 0 < 1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ := by linarith
  rw [hV.inner_inv_add_vecMulVec_ofLp_self, hV.det_add_vecMulVec_ofLp,
    mul_div_cancel_left₀ _ hV.det_pos.ne']
  have heq : ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ / (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ) =
      1 - (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ)⁻¹ := by field_simp [hu.ne']; ring
  linarith [Real.one_sub_inv_le_log_of_pos hu]

/-- **Clamped single-step elliptical potential bound** with factor `2`. -/
theorem PosDef.min_one_inner_inv_le_two_mul_log_det_div {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ ι) :
    min 1 ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ ≤
      2 * Real.log ((V + vecMulVec x.ofLp x.ofLp).det / V.det) := by
  have ha : 0 ≤ ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [← weightedNorm_sq_of_posSemidef hV.inv.posSemidef]; exact sq_nonneg _
  have hu : 0 < 1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ := by linarith
  rw [hV.det_add_vecMulVec_ofLp, mul_div_cancel_left₀ _ hV.det_pos.ne']
  by_cases ha1 : ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ ≤ 1
  · rw [min_eq_right ha1]
    have hid : (1 - (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ)⁻¹) *
        (1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ) = ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ := by
      field_simp [hu.ne']; ring
    nlinarith [Real.one_sub_inv_le_log_of_pos hu]
  · push Not at ha1; rw [min_eq_left ha1.le]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos two_pos; norm_num at h; exact h
    linarith [Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 1 + ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ)]

/-- **Log-determinant upper bound via `maxEigenvalue`** on `[Nonempty ι]`. -/
theorem PosDef.log_det_le_card_mul_log_maxEigenvalue [Nonempty ι] {V : Matrix ι ι ℝ}
    (hV : V.PosDef) :
    Real.log V.det ≤ (Fintype.card ι : ℝ) * Real.log hV.isHermitian.maxEigenvalue := by
  have hprod : V.det ≤ hV.isHermitian.maxEigenvalue ^ Fintype.card ι := by
    rw [hV.isHermitian.det_eq_prod_eigenvalues]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ (hV.eigenvalues_pos i).le)
      (fun i _ ↦ hV.isHermitian.eigenvalues_le_maxEigenvalue i)).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ])
  exact (Real.log_le_log hV.det_pos hprod).trans_eq (Real.log_pow _ _)

/-- **Log-determinant upper bound via operator norm** on `[Nonempty ι]`. -/
theorem PosDef.log_det_le_card_mul_log_norm [Nonempty ι] {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    Real.log V.det ≤ (Fintype.card ι : ℝ) * Real.log ‖V‖ := by
  simpa only [hV.posSemidef.l2_opNorm_eq_maxEigenvalue] using
    hV.log_det_le_card_mul_log_maxEigenvalue

private lemma log_det_div_succ {V₀ Vm Vm1 : Matrix ι ι ℝ}
    (hV₀ : V₀.PosDef) (hVm : Vm.PosDef) (hVm1 : Vm1.PosDef) :
    Real.log (Vm1.det / V₀.det) = Real.log (Vm.det / V₀.det) + Real.log (Vm1.det / Vm.det) := by
  rw [← Real.log_mul (div_ne_zero hVm.det_pos.ne' hV₀.det_pos.ne')
    (div_ne_zero hVm1.det_pos.ne' hVm.det_pos.ne')]
  congr 1; field_simp [hVm.det_pos.ne', hV₀.det_pos.ne']

/-- **Telescoping Elliptical Potential Lemma** (Lai & Wei 1982 Lemma 2). -/
theorem elliptical_potential_sum_le_log_det_div {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    let V : ℕ → Matrix ι ι ℝ :=
      fun m ↦ V₀ + ∑ k ∈ Finset.Icc 1 m, vecMulVec (x k).ofLp (x k).ofLp
    ∑ k ∈ Finset.Icc 1 n, ⟪x k, (V k)⁻¹.toEuclideanLin (x k)⟫_ℝ ≤
      Real.log ((V n).det / V₀.det) := by
  intro V; induction n with
  | zero => simp [V]
  | succ m ih =>
    have hVm : (V m).PosDef := posDef_add_sum_vecMulVec hV₀ x m
    have hVsucc : V (m + 1) = V m + vecMulVec (x (m + 1)).ofLp (x (m + 1)).ofLp := by
      simp only [V, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_assoc]
    have hstep := hVm.inner_inv_add_vecMulVec_ofLp_le_log_det_div (x (m + 1))
    rw [← hVsucc] at hstep
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      log_det_div_succ hV₀ hVm (posDef_add_sum_vecMulVec hV₀ x (m + 1))]; linarith

/-- **Clamped Telescoping Elliptical Potential Lemma** with factor `2`. -/
theorem elliptical_potential_sum_min_one_le_two_mul_log_det_div {V₀ : Matrix ι ι ℝ}
    (hV₀ : V₀.PosDef) (x : ℕ → EuclideanSpace ℝ ι) (n : ℕ) :
    let V : ℕ → Matrix ι ι ℝ :=
      fun m ↦ V₀ + ∑ k ∈ Finset.Icc 1 m, vecMulVec (x k).ofLp (x k).ofLp
    ∑ k ∈ Finset.Icc 1 n, min 1 ⟪x k, (V (k - 1))⁻¹.toEuclideanLin (x k)⟫_ℝ ≤
      2 * Real.log ((V n).det / V₀.det) := by
  intro V; induction n with
  | zero => simp [V]
  | succ m ih =>
    have hVm : (V m).PosDef := posDef_add_sum_vecMulVec hV₀ x m
    have hVsucc : V (m + 1) = V m + vecMulVec (x (m + 1)).ofLp (x (m + 1)).ofLp := by
      simp only [V, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_assoc]
    have hstep := hVm.min_one_inner_inv_le_two_mul_log_det_div (x (m + 1))
    rw [← hVsucc] at hstep
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
      log_det_div_succ hV₀ hVm (posDef_add_sum_vecMulVec hV₀ x (m + 1))]; linarith

end RankOneAndPotential

/-! ### 2. Sherman–Morrison Quadratic-Form Recursion (Lai & Wei 1982 Eq. 2.4) -/

section ShermanMorrisonQuadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Sherman–Morrison rank-one quadratic-form identity** (Lai & Wei 1982 Eq. 2.4). -/
theorem PosDef.sherman_morrison_quad_add_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x u : EuclideanSpace ℝ ι) (e : ℝ) :
    let S' : Matrix ι ι ℝ := S + vecMulVec x.ofLp x.ofLp
    let u' : EuclideanSpace ℝ ι := u + e • x
    let v : ℝ := ⟪x, S'⁻¹.toEuclideanLin x⟫_ℝ
    ⟪u', S'⁻¹.toEuclideanLin u'⟫_ℝ + (1 - v)⁻¹ * (⟪x, S'⁻¹.toEuclideanLin u⟫_ℝ) ^ 2 =
      ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ + 2 * e * ⟪x, S'⁻¹.toEuclideanLin u⟫_ℝ + v * e ^ 2 := by
  intro S' u' v
  have hS' : S'.PosDef := hS.add_vecMulVec_ofLp x
  have ha : 0 ≤ ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ := by
    rw [← weightedNorm_sq_of_posSemidef hS.inv.posSemidef]; exact sq_nonneg _
  have h1a : 1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ ≠ 0 := by linarith
  have hexp : ⟪u', S'⁻¹.toEuclideanLin u'⟫_ℝ = ⟪u, S'⁻¹.toEuclideanLin u⟫_ℝ +
      2 * e * ⟪x, S'⁻¹.toEuclideanLin u⟫_ℝ + e ^ 2 * ⟪x, S'⁻¹.toEuclideanLin x⟫_ℝ := by
    have hsym : ⟪S'⁻¹.toEuclideanLin u, x⟫_ℝ = ⟪x, S'⁻¹.toEuclideanLin u⟫_ℝ := real_inner_comm _ _
    simp only [u', map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [inner_toEuclideanLin_comm hS'.inv.isHermitian u x, hsym]; ring
  rw [hexp, hS.inner_inv_add_vecMulVec_ofLp x u u, hS.inner_inv_add_vecMulVec_ofLp_right x u]
  change ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ - (1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ)⁻¹ *
      ⟪x, S⁻¹.toEuclideanLin u⟫_ℝ * ⟪x, S⁻¹.toEuclideanLin u⟫_ℝ +
      2 * e * (⟪x, S⁻¹.toEuclideanLin u⟫_ℝ / (1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ)) + e ^ 2 * v +
      (1 - v)⁻¹ * (⟪x, S⁻¹.toEuclideanLin u⟫_ℝ / (1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ)) ^ 2 =
    ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ +
      2 * e * (⟪x, S⁻¹.toEuclideanLin u⟫_ℝ / (1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ)) + v * e ^ 2
  rw [show v = ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ / (1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ) from
    hS.inner_inv_add_vecMulVec_ofLp_self x,
    show 1 - ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ / (1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ) =
      (1 + ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ)⁻¹ by field_simp [h1a]; ring, inv_inv]
  field_simp [h1a]; ring

/-- **One-step Sherman–Morrison quadratic-form inequality** dropping the nonnegative penalty. -/
theorem PosDef.sherman_morrison_quad_add_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x u : EuclideanSpace ℝ ι) (e : ℝ) :
    let S' : Matrix ι ι ℝ := S + vecMulVec x.ofLp x.ofLp
    let u' : EuclideanSpace ℝ ι := u + e • x
    let v : ℝ := ⟪x, S'⁻¹.toEuclideanLin x⟫_ℝ
    ⟪u', S'⁻¹.toEuclideanLin u'⟫_ℝ ≤
      ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ + 2 * e * ⟪x, S'⁻¹.toEuclideanLin u⟫_ℝ + v * e ^ 2 := by
  intro S' u' v
  have hv_mem := hS.inner_inv_add_vecMulVec_ofLp_mem_Ico x
  have hpen : 0 ≤ (1 - v)⁻¹ * (⟪x, S'⁻¹.toEuclideanLin u⟫_ℝ) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (by linarith [hv_mem.2])) (sq_nonneg _)
  linarith [hS.sherman_morrison_quad_add_eq x u e]

/-- **Telescoping Sherman–Morrison quadratic-form decomposition** from `V₀.PosDef`. -/
theorem sherman_morrison_quad_sum_eq {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    (x : ℕ → EuclideanSpace ℝ ι) (e : ℕ → ℝ) (n : ℕ) :
    let V : ℕ → Matrix ι ι ℝ :=
      fun m ↦ V₀ + ∑ i ∈ Finset.Icc 1 m, vecMulVec (x i).ofLp (x i).ofLp
    let U : ℕ → EuclideanSpace ℝ ι := fun m ↦ ∑ i ∈ Finset.Icc 1 m, e i • x i
    ⟪U n, (V n)⁻¹.toEuclideanLin (U n)⟫_ℝ +
        ∑ k ∈ Finset.range n,
          (1 - ⟪x (k + 1), (V (k + 1))⁻¹.toEuclideanLin (x (k + 1))⟫_ℝ)⁻¹ *
            (⟪x (k + 1), (V (k + 1))⁻¹.toEuclideanLin (U k)⟫_ℝ) ^ 2 =
      ∑ k ∈ Finset.range n,
        (2 * e (k + 1) * ⟪x (k + 1), (V (k + 1))⁻¹.toEuclideanLin (U k)⟫_ℝ +
          ⟪x (k + 1), (V (k + 1))⁻¹.toEuclideanLin (x (k + 1))⟫_ℝ * e (k + 1) ^ 2) := by
  intro V U; induction n with
  | zero => simp [U]
  | succ m ih =>
    have hVm : (V m).PosDef := posDef_add_sum_vecMulVec hV₀ x m
    have hVsucc : V (m + 1) = V m + vecMulVec (x (m + 1)).ofLp (x (m + 1)).ofLp := by
      simp only [V, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_assoc]
    have hUsucc : U (m + 1) = U m + e (m + 1) • x (m + 1) := by
      simp only [U, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hstep := hVm.sherman_morrison_quad_add_eq (x (m + 1)) (U m) (e (m + 1))
    rw [← hVsucc, ← hUsucc] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith

end ShermanMorrisonQuadratic

end Matrix

/-! ### 3. Self-Normalized Martingale Bounds and Lai–Wei Strong Consistency -/

namespace ProbabilityTheory

section MartingaleHelpers

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f (k - 1) = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
      Finset.sum_range_succ, ih]

private lemma sum_le_const_add_mul_of_tendsto_div {z a : ℕ → ℝ} {L δ : ℝ}
    (ha0 : 1 ≤ a 0) (ha_mono : Monotone a) (hδ : 0 < δ)
    (hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, z k / a (k + 1)) atTop (𝓝 L)) :
    ∃ B ≥ 0, ∀ n : ℕ, |∑ k ∈ Finset.range n, z k| ≤ B + δ * a n := by
  have ha_pos : ∀ k, 0 < a k := fun k ↦ zero_lt_one.trans_le (ha0.trans (ha_mono (Nat.zero_le k)))
  by_cases hbdd : BddAbove (Set.range a)
  · obtain ⟨A, hA⟩ := hbdd
    have hA_le : ∀ n, a n ≤ A := fun n ↦ hA ⟨n, rfl⟩
    let W : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, z k / a (k + 1)
    obtain ⟨M₁, hM₁⟩ := hlim.bddAbove_range; obtain ⟨M₂, hM₂⟩ := hlim.neg.bddAbove_range
    let K : ℝ := max (|M₁| + 1) (|M₂| + 1)
    have hW : ∀ k, |W k| ≤ K := fun k ↦ abs_le.mpr
      ⟨by linarith [hM₂ ⟨k, rfl⟩, le_abs_self M₂, le_max_right (|M₁| + 1) (|M₂| + 1)],
       by linarith [hM₁ ⟨k, rfl⟩, le_abs_self M₁, le_max_left (|M₁| + 1) (|M₂| + 1)]⟩
    have hid : ∀ n, ∑ k ∈ Finset.range n, z k =
        a n * W n - ∑ k ∈ Finset.range n, (a (k + 1) - a k) * W k := fun n ↦ by
      induction n with
      | zero => simp [W]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hm : z m = a (m + 1) * (W (m + 1) - W m) := by
          simp only [W, Finset.sum_range_succ, add_sub_cancel_left]
          exact (mul_div_cancel₀ _ (ha_pos (m + 1)).ne').symm
        linarith
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hW 0)
    refine ⟨2 * K * A, by nlinarith [ha_pos 0, hA_le 0], fun n ↦ ?_⟩
    have h1 : |a n * W n| ≤ K * A := by
      rw [abs_mul, abs_of_pos (ha_pos n)]
      exact (mul_le_mul (hA_le n) (hW n) (abs_nonneg _) ((ha_pos 0).le.trans (hA_le 0))).trans_eq
        (mul_comm A K)
    have h2 : |∑ k ∈ Finset.range n, (a (k + 1) - a k) * W k| ≤ K * A := by
      calc |∑ k ∈ Finset.range n, (a (k + 1) - a k) * W k|
          ≤ ∑ k ∈ Finset.range n, |(a (k + 1) - a k) * W k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, (a (k + 1) - a k) * K := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ha_mono (Nat.le_succ k)))]
            exact mul_le_mul_of_nonneg_left (hW k) (sub_nonneg.mpr (ha_mono (Nat.le_succ k)))
        _ = (a n - a 0) * K := by rw [← Finset.sum_mul, Finset.sum_range_sub a]
        _ ≤ K * A := by nlinarith [hA_le n, ha_pos 0]
    rw [hid n]
    linarith [abs_sub (a n * W n) (∑ k ∈ Finset.range n, (a (k + 1) - a k) * W k),
      mul_nonneg hδ.le (ha_pos n).le]
  · have hlim' : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, z (k - 1) / a k) atTop (𝓝 L) :=
      hlim.congr fun n ↦ by
        rw [← sum_Icc_one_eq_sum_range (fun k ↦ z k / a (k + 1)) n]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (Real.tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div (x := fun k ↦ z (k - 1))
        (b := a) (ha_pos 1) (ha_mono.monotoneOn _)
        (tendsto_atTop_atTop_of_monotone' ha_mono hbdd) hlim') δ hδ
    refine ⟨∑ k ∈ Finset.range N, |z k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hn) fun _ _ _ ↦ abs_nonneg _).trans
        (le_add_of_nonneg_right (mul_nonneg hδ.le (ha_pos n).le)))
    · push Not at hn
      have hdist := hN n hn.le
      rw [Real.dist_eq, sub_zero, sum_Icc_one_eq_sum_range, abs_mul, abs_inv,
        abs_of_pos (ha_pos n)] at hdist
      have hmul := mul_le_mul_of_nonneg_right hdist.le (ha_pos n).le
      rw [mul_comm (a n)⁻¹, mul_assoc, inv_mul_cancel₀ (ha_pos n).ne', mul_one] at hmul
      linarith [Finset.sum_nonneg (s := Finset.range N) (f := fun k ↦ |z k|)
        fun _ _ ↦ abs_nonneg _]

private lemma div_add_rpow_le_inv_sub_mul {p a v : ℝ} (hp1 : 1 < p) (ha : 1 ≤ a) (hv : 0 ≤ v) :
    v / (a + v) ^ p ≤ (p - 1)⁻¹ * (a ^ (1 - p) - (a + v) ^ (1 - p)) := by
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · simp
  · have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hapos : 0 < a := zero_lt_one.trans_le ha
    have hderiv : ∀ t ∈ Set.Icc a (a + v),
        HasDerivAt (fun s : ℝ ↦ (p - 1)⁻¹ * s ^ (1 - p)) (-t ^ (-p)) t := fun t ht ↦ by
      convert (Real.hasDerivAt_rpow_const (Or.inl (hapos.trans_le ht.1).ne')).const_mul
        (p - 1)⁻¹ using 1
      rw [show (1 - p) - 1 = -p by ring]; field_simp [hp_sub.ne']; ring
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (p - 1)⁻¹ * s ^ (1 - p))
      (fun t ↦ -t ^ (-p)) (by linarith : a < a + v)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hslope : (p - 1)⁻¹ * a ^ (1 - p) - (p - 1)⁻¹ * (a + v) ^ (1 - p) = v * c ^ (-p) := by
      rw [eq_div_iff (show (a + v) - a ≠ 0 by linarith), show (a + v) - a = v by ring] at hmv
      linarith
    rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 < a + v).le, mul_sub, hslope]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hapos.trans_le hc.1.le) hc.2.le (by linarith)) hvpos.le

private lemma abs_rpow_le_one_add_rpow {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (x : ℝ) :
    |x| ^ p ≤ 1 + |x| ^ q := by
  by_cases hx : |x| ≤ 1
  · exact ((Real.rpow_le_rpow (abs_nonneg x) hx hp).trans_eq (Real.one_rpow p)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) q))
  · push Not at hx
    exact (Real.rpow_le_rpow_of_exponent_le hx.le hpq).trans (le_add_of_nonneg_left zero_le_one)

private lemma abs_add_rpow_le_two_rpow {p : ℝ} (hp1 : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hconv := (convexOn_rpow hp1).2 (mem_Ici.mpr (abs_nonneg a)) (mem_Ici.mpr (abs_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  rw [show (1 / 2 : ℝ) * |a| + 1 / 2 * |b| = (|a| + |b|) / 2 by ring,
    Real.div_rpow (add_nonneg (abs_nonneg a) (abs_nonneg b)) zero_le_two] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h2p.le
  rw [mul_div_cancel₀ _ h2p.ne', show (2 : ℝ) ^ p * (1 / 2 * |a| ^ p + 1 / 2 * |b| ^ p) =
      (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)).trans hmul

private lemma ae_sum_mul_le_of_adapted_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {d u a t : ℕ → Ω → ℝ} {p T₀ δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hT₀ : 0 ≤ T₀) (hδ : 0 < δ)
    (hd_md : IsMartingaleDifference d ℱ P) (hd_int : ∀ k, Integrable (fun ω ↦ |d k ω| ^ p) P)
    (hd_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ k, P[fun ω' ↦ |d k ω'| ^ p | ℱ k] ω ≤ C)
    (ha0 : ∀ ω, 1 ≤ a 0 ω) (ha_mono : ∀ ω, Monotone (fun n ↦ a n ω))
    (ha_meas : ∀ k, StronglyMeasurable[ℱ k] (a (k + 1)))
    (hu_meas : ∀ k, StronglyMeasurable[ℱ k] (u k)) (hu_le : ∀ k ω, |u k ω| ≤ a (k + 1) ω)
    (ht_meas : ∀ k, StronglyMeasurable[ℱ k] (t k)) (ht_nn : ∀ k ω, 0 ≤ t k ω)
    (ht_bound : ∀ k ω, |u k ω / a (k + 1) ω| ^ p ≤ t k ω)
    (ht_sum : ∀ n ω, ∑ k ∈ Finset.range n, t k ω ≤ T₀) :
    ∀ᵐ ω ∂P, ∃ B ≥ 0, ∀ n : ℕ, |∑ k ∈ Finset.range n, d k ω * u k ω| ≤ B + δ * a n ω := by
  have hM_bound : ∀ M : ℕ, ∀ᵐ ω ∂P,
      (∀ k : ℕ, P[fun ω' ↦ |d k ω'| ^ p | ℱ k] ω ≤ (M : ℝ)) →
      ∃ B ≥ 0, ∀ n : ℕ, |∑ k ∈ Finset.range n, d k ω * u k ω| ≤ B + δ * a n ω := fun M ↦ by
    let A : ℕ → Set Ω := fun k ↦
      ⋂ j ∈ Finset.range (k + 1), {ω | P[fun ω' ↦ |d j ω'| ^ p | ℱ j] ω ≤ (M : ℝ)}
    have hA_meas : ∀ k, MeasurableSet[ℱ k] (A k) := fun k ↦
      MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun j hj ↦
        ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _
          (measurableSet_le stronglyMeasurable_condExp.measurable measurable_const)
    let w : ℕ → Ω → ℝ := fun k ω ↦ (A k).indicator (1 : Ω → ℝ) ω * (u k ω / a (k + 1) ω)
    have hw_meas : StronglyAdapted ℱ w := fun k ↦
      (stronglyMeasurable_const.indicator (hA_meas k)).mul
        (((hu_meas k).measurable.div (ha_meas k).measurable).stronglyMeasurable)
    have hw_bdd : ∀ k ω, |w k ω| ≤ 1 := fun k ω ↦ by
      have hap : 0 < a (k + 1) ω := zero_lt_one.trans_le ((ha0 ω).trans (ha_mono ω (Nat.zero_le _)))
      have hdiv : |u k ω / a (k + 1) ω| ≤ 1 := by
        rw [abs_div, abs_of_pos hap, div_le_one hap]; exact hu_le k ω
      have hind : |(A k).indicator (1 : Ω → ℝ) ω| ≤ 1 := by by_cases hω : ω ∈ A k <;> simp [hω]
      rw [abs_mul]; exact (mul_le_mul hind hdiv (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hwd_md : IsMartingaleDifference (fun k ω ↦ w k ω * d k ω) ℱ P := by
      simpa only [smul_eq_mul] using hd_md.smul_adapted_of_bdd hw_meas fun k ↦ ⟨1, hw_bdd k⟩
    have hwd_int : ∀ k, Integrable (fun ω ↦ |w k ω * d k ω| ^ p) P := fun k ↦
      (hd_int k).mono' (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
        (((hw_meas k).mono (ℱ.le k)).measurable.mul
          ((hd_md.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).measurable)).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), abs_mul,
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) p)
            ((Real.rpow_le_rpow (abs_nonneg _) (hw_bdd k ω) (by linarith)).trans_eq
              (Real.one_rpow p)))
    have ht_le : ∀ k ω, t k ω ≤ T₀ := fun k ω ↦
      (Finset.single_le_sum (fun j _ ↦ ht_nn j ω) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (ht_sum (k + 1) ω)
    have ht_int : ∀ k, Integrable (t k) P := fun k ↦
      Integrable.of_bound ((ht_meas k).mono (ℱ.le k)).aestronglyMeasurable T₀
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (ht_nn k ω)]; exact ht_le k ω)
    have hterm_bdd : ∀ n, ∑ k ∈ Finset.range n, ∫ ω, |w k ω * d k ω| ^ p ∂P ≤ (M : ℝ) * T₀ :=
      fun n ↦ by
      have hterm : ∀ k, ∫ ω, |w k ω * d k ω| ^ p ∂P ≤ (M : ℝ) * ∫ ω, t k ω ∂P := fun k ↦ by
        let g : Ω → ℝ := fun ω ↦ (A k).indicator (1 : Ω → ℝ) ω * t k ω
        have hg_sm : StronglyMeasurable[ℱ k] g :=
          (stronglyMeasurable_const.indicator (hA_meas k)).mul (ht_meas k)
        have hg_dom : Integrable (fun ω ↦ g ω * |d k ω| ^ p) P :=
          (hd_int k).bdd_mul (hg_sm.mono (ℱ.le k)).aestronglyMeasurable (.of_forall fun ω ↦ by
            by_cases hω : ω ∈ A k
            · simp only [g, Set.indicator_of_mem hω, Pi.one_apply, one_mul,
                Real.norm_of_nonneg (ht_nn k ω)]; exact ht_le k ω
            · simp [g, hω, hT₀])
        refine (integral_mono (hwd_int k) hg_dom fun ω ↦ ?_).trans ?_
        · by_cases hω : ω ∈ A k
          · rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
            simpa only [w, g, hω, Set.indicator_of_mem, Pi.one_apply, one_mul] using
              mul_le_mul_of_nonneg_right (ht_bound k ω) (Real.rpow_nonneg (abs_nonneg _) p)
          · simp [w, g, hω, Real.zero_rpow (by linarith : p ≠ 0)]
        · rw [← integral_condExp (ℱ.le k), ← integral_const_mul]
          refine integral_mono_ae integrable_condExp ((ht_int k).const_mul (M : ℝ)) ?_
          filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm hg_dom (hd_int k)]
            with ω hp
          change P[(fun ω' ↦ g ω') * (fun ω' ↦ |d k ω'| ^ p) | ℱ k] ω ≤ _
          rw [hp, Pi.mul_apply]
          by_cases hω : ω ∈ A k
          · have hMk : P[fun ω' ↦ |d k ω'| ^ p | ℱ k] ω ≤ (M : ℝ) :=
              Set.mem_iInter.mp (Set.mem_iInter.mp hω k) (Finset.mem_range.mpr (Nat.lt_succ_self k))
            simp only [g, Set.indicator_of_mem hω, Pi.one_apply, one_mul]
            rw [mul_comm (M : ℝ)]; exact mul_le_mul_of_nonneg_left hMk (ht_nn k ω)
          · simp [g, hω, mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (ht_nn k ω)]
      have hsum_int : ∀ m, Integrable (fun ω ↦ ∑ k ∈ Finset.range m, t k ω) P ∧
          ∫ ω, ∑ k ∈ Finset.range m, t k ω ∂P = ∑ k ∈ Finset.range m, ∫ ω, t k ω ∂P := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih =>
          refine ⟨(ih.1.add (ht_int k)).congr (.of_forall fun ω ↦ by
            simp [Finset.sum_range_succ]), ?_⟩
          simp only [Finset.sum_range_succ]; rw [integral_add ih.1 (ht_int k), ih.2]
      calc ∑ k ∈ Finset.range n, ∫ ω, |w k ω * d k ω| ^ p ∂P
          ≤ ∑ k ∈ Finset.range n, (M : ℝ) * ∫ ω, t k ω ∂P := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (M : ℝ) * ∫ ω, ∑ k ∈ Finset.range n, t k ω ∂P := by
            rw [← Finset.mul_sum, (hsum_int n).2]
        _ ≤ (M : ℝ) * T₀ := mul_le_mul_of_nonneg_left ((integral_mono_of_nonneg (.of_forall fun ω ↦
              Finset.sum_nonneg fun k _ ↦ ht_nn k ω)
            (integrable_const T₀) (.of_forall fun ω ↦ ht_sum n ω)).trans_eq (by simp))
            (Nat.cast_nonneg M)
    have hmart : Martingale (martingaleSum (fun k ω ↦ w k ω * d k ω)) ℱ P :=
      hwd_md.martingale_martingaleSum
    have hsum_p : ∀ m, Integrable (fun ω ↦ |martingaleSum (fun k ω ↦ w k ω * d k ω) m ω| ^ p) P :=
      fun m ↦ by
      induction m with
      | zero =>
        exact (integrable_zero Ω ℝ P).congr (.of_forall fun ω ↦ by
          simp [Real.zero_rpow (by linarith : p ≠ 0)])
      | succ k ih =>
        refine ((ih.add (hwd_int k)).const_mul ((2 : ℝ) ^ (p - 1))).mono'
          (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
            ((hmart.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).measurable
              ).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), martingaleSum_succ]
        exact abs_add_rpow_le_two_rpow (by linarith) _ _
    let B₀ : ℝ≥0 := ⟨(2 : ℝ) ^ (2 - p) * ((M : ℝ) * T₀) + 1, by positivity⟩
    have hL1_bdd : ∀ n : ℕ, eLpNorm (martingaleSum (fun k ω ↦ w k ω * d k ω) n) 1 P ≤ B₀ :=
      fun n ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm (hmart.integrable n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hmart.integrable n), ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvb := hwd_md.integral_abs_martingaleSum_rpow_le hp1 hp2 (fun k _ ↦ hwd_int k) (T := n)
      calc ∫ ω, ‖martingaleSum (fun k ω ↦ w k ω * d k ω) n ω‖ ∂P
          ≤ ∫ ω, (1 + |martingaleSum (fun k ω ↦ w k ω * d k ω) n ω| ^ p) ∂P :=
            integral_mono (hmart.integrable n).norm ((integrable_const (1 : ℝ)).add (hsum_p n))
              fun ω ↦ by
                rw [Real.norm_eq_abs]
                exact (Real.rpow_one _).symm.le.trans
                  (abs_rpow_le_one_add_rpow zero_le_one (by linarith) _)
        _ = 1 + ∫ ω, |martingaleSum (fun k ω ↦ w k ω * d k ω) n ω| ^ p ∂P := by
            rw [integral_add (integrable_const (1 : ℝ)) (hsum_p n)]; simp
        _ ≤ B₀ := by
            change 1 + _ ≤ (2 : ℝ) ^ (2 - p) * ((M : ℝ) * T₀) + 1
            nlinarith [hvb, hterm_bdd n, Real.rpow_nonneg zero_le_two (2 - p)]
    filter_upwards [hmart.ae_tendsto_limitProcess_of_eLpNorm_bdd le_rfl hL1_bdd] with ω hlim hmom
    have hA_all : ∀ k, ω ∈ A k := fun k ↦
      Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun _ ↦ hmom j
    exact sum_le_const_add_mul_of_tendsto_div (ha0 ω) (ha_mono ω) hδ (hlim.congr fun n ↦ by
      simp only [martingaleSum_def]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [w, hA_all, Set.indicator_of_mem, Pi.one_apply, one_mul]; ring)
  filter_upwards [hd_mom, ae_all_iff.mpr hM_bound] with ω ⟨C, _, hC⟩ hM_all
  obtain ⟨M, hM⟩ := exists_nat_ge C
  exact hM_all M fun k ↦ (hC k).trans hM

private lemma stronglyMeasurable_det {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, StronglyMeasurable[m] (fun ω ↦ M ω i j)) :
    StronglyMeasurable[m] (fun ω ↦ (M ω).det) := by
  have heq : (fun ω ↦ (M ω).det) =
      ∑ σ : Equiv.Perm ι, fun ω ↦ Equiv.Perm.sign σ • ∏ i : ι, M ω (σ i) i := by
    ext ω; simp [Matrix.det_apply]
  rw [heq]
  refine Finset.stronglyMeasurable_sum Finset.univ fun σ _ ↦ StronglyMeasurable.const_smul ?_ _
  have hprod : (fun ω ↦ ∏ i : ι, M ω (σ i) i) = ∏ i : ι, fun ω ↦ M ω (σ i) i := by ext ω; simp
  rw [hprod]; exact Finset.stronglyMeasurable_prod Finset.univ fun i _ ↦ hM (σ i) i

private lemma stronglyMeasurable_inv_entry {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, StronglyMeasurable[m] (fun ω ↦ M ω i j)) (i j : ι) :
    StronglyMeasurable[m] (fun ω ↦ (M ω)⁻¹ i j) := by
  have hadj : Measurable[m] (fun ω ↦ (M ω).adjugate i j) := by
    simp only [Matrix.adjugate_apply]; refine (stronglyMeasurable_det fun a b ↦ ?_).measurable
    by_cases ha : a = j
    · subst ha; by_cases hb : b = i <;> simp [Matrix.updateRow_apply, hb, stronglyMeasurable_const]
    · simp only [Matrix.updateRow_apply, ha, ↓reduceIte]; exact hM a b
  have hinv_eq : (fun ω ↦ (M ω)⁻¹ i j) = fun ω ↦ ((M ω).det)⁻¹ * (M ω).adjugate i j := by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]; exact (((stronglyMeasurable_det hM).measurable.inv).mul hadj).stronglyMeasurable

private lemma stronglyMeasurable_euclidean_coord {Ω ι : Type*} {m : MeasurableSpace Ω}
    {v : Ω → EuclideanSpace ℝ ι} (hv : StronglyMeasurable[m] v) (a : ι) :
    StronglyMeasurable[m] (fun ω ↦ (v ω).ofLp a) :=
  (EuclideanSpace.proj a).continuous.comp_stronglyMeasurable hv

private lemma stronglyMeasurable_inner_inv {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, StronglyMeasurable[m] (fun ω ↦ M ω i j))
    {u w : Ω → EuclideanSpace ℝ ι}
    (hu : StronglyMeasurable[m] u) (hw : StronglyMeasurable[m] w) :
    StronglyMeasurable[m] (fun ω ↦ ⟪u ω, (M ω)⁻¹.toEuclideanLin (w ω)⟫_ℝ) := by
  have heq : (fun ω ↦ ⟪u ω, (M ω)⁻¹.toEuclideanLin (w ω)⟫_ℝ) =
      ∑ a : ι, fun ω ↦ (u ω).ofLp a * ∑ b : ι, (M ω)⁻¹ a b * (w ω).ofLp b := by
    ext ω; rw [Matrix.inner_toEuclideanLin_eq_dot]; simp [dotProduct, Matrix.mulVec]
  rw [heq]
  refine Finset.stronglyMeasurable_sum Finset.univ fun a _ ↦
    (stronglyMeasurable_euclidean_coord hu a).mul ?_
  have hinner : (fun ω ↦ ∑ b : ι, (M ω)⁻¹ a b * (w ω).ofLp b) =
      ∑ b : ι, fun ω ↦ (M ω)⁻¹ a b * (w ω).ofLp b := by ext ω; simp
  rw [hinner]
  exact Finset.stronglyMeasurable_sum Finset.univ fun b _ ↦
    (stronglyMeasurable_inv_entry hM a b).mul (stronglyMeasurable_euclidean_coord hw b)

end MartingaleHelpers

section MainTheorems

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι]

/-- **Regularized self-normalized martingale quadratic-form bound** (Lai & Wei 1982 Lemma 1). -/
theorem self_normalized_martingale_log_det {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {ε : ℕ → Ω → ℝ} {η : ℝ} (hη : 0 < η)
    {V₀ : Matrix ι ι ℝ} (hV₀ : V₀.PosDef)
    (hx_pred : ∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (x i))
    (hε_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (ε i))
    (hε_int : ∀ i ≥ 1, Integrable (fun ω ↦ |ε i ω| ^ (2 + η)) P)
    (hε_mart : ∀ i ≥ 1, P[ε i | ℱ (i - 1)] =ᵐ[P] 0)
    (hε_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ i ≥ 1,
      P[fun ω' ↦ |ε i ω'| ^ (2 + η) | ℱ (i - 1)] ω ≤ C) :
    let V : ℕ → Ω → Matrix ι ι ℝ :=
      fun n ω ↦ V₀ + ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp
    let U : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ ∑ i ∈ Finset.Icc 1 n, ε i ω • x i ω
    ∀ᵐ ω ∂P, ∃ B ≥ 0, ∃ C > 0, ∀ n : ℕ,
      ‖(CFC.sqrt (V n ω))⁻¹.toEuclideanLin (U n ω)‖ ^ 2 ≤
        B + C * Real.log ((V n ω).det / V₀.det) := by
  intro V U
  have hε_sq_int : ∀ i ≥ 1, Integrable (fun ω ↦ (ε i ω) ^ 2) P := fun i hi ↦
    ((integrable_const (1 : ℝ)).add (hε_int i hi)).mono'
      (((hε_meas i hi).mono (ℱ.le i)).pow 2).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        have h1 := abs_rpow_le_one_add_rpow zero_le_two (by linarith : (2 : ℝ) ≤ 2 + η) (ε i ω)
        rwa [Real.rpow_two, sq_abs] at h1)
  have hε1_int : ∀ i ≥ 1, Integrable (ε i) P := fun i hi ↦
    ((integrable_const (1 : ℝ)).add (hε_sq_int i hi)).mono'
      ((hε_meas i hi).mono (ℱ.le i)).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]
        have h1 := abs_rpow_le_one_add_rpow zero_le_one one_le_two (ε i ω)
        rwa [Real.rpow_one, Real.rpow_two, sq_abs] at h1)
  have hce_sq_le : ∀ i, ∀ᵐ ω ∂P, i ≥ 1 →
      P[fun ω' ↦ (ε i ω') ^ 2 | ℱ (i - 1)] ω ≤
        1 + P[fun ω' ↦ |ε i ω'| ^ (2 + η) | ℱ (i - 1)] ω := fun i ↦ by
    by_cases hi : 1 ≤ i
    · have hce_le := condExp_mono (m := ℱ (i - 1)) (hε_sq_int i hi)
        ((integrable_const (1 : ℝ)).add (hε_int i hi)) (.of_forall fun ω ↦ by
          have h1 := abs_rpow_le_one_add_rpow zero_le_two (by linarith : (2 : ℝ) ≤ 2 + η) (ε i ω)
          rwa [Real.rpow_two, sq_abs] at h1)
      filter_upwards [hce_le, condExp_add (integrable_const (1 : ℝ)) (hε_int i hi) (ℱ (i - 1))]
        with ω hle hadd _
      change P[fun ω' ↦ (ε i ω') ^ 2 | ℱ (i - 1)] ω ≤
        P[(fun _ ↦ (1 : ℝ)) + (fun ω' ↦ |ε i ω'| ^ (2 + η)) | ℱ (i - 1)] ω at hle
      rw [hadd, Pi.add_apply, condExp_const (ℱ.le (i - 1)) (1 : ℝ)] at hle; exact hle
    · exact .of_forall fun _ h ↦ absurd h hi
  have hV_entry_meas : ∀ k a b, StronglyMeasurable[ℱ k] (fun ω ↦ V (k + 1) ω a b) :=
    fun k a b ↦ by
    have heq : (fun ω ↦ V (k + 1) ω a b) = (fun _ ↦ V₀ a b) +
        ∑ i ∈ Finset.Icc 1 (k + 1), fun ω ↦ (x i ω).ofLp a * (x i ω).ofLp b := by
      ext ω; simp only [V, Pi.add_apply, Matrix.add_apply, Finset.sum_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply]
    rw [heq]; refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_)
    have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    have hxi : StronglyMeasurable[ℱ k] (x i) := (hx_pred i hi1).mono (ℱ.mono (by omega))
    exact (stronglyMeasurable_euclidean_coord hxi a).mul (stronglyMeasurable_euclidean_coord hxi b)
  have hU_meas : ∀ k, StronglyMeasurable[ℱ k] (U k) := fun k ↦ by
    have heq : U k = ∑ i ∈ Finset.Icc 1 k, fun ω ↦ ε i ω • x i ω := by ext ω; simp [U]
    rw [heq]; refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    exact ((hε_meas i hi1).mono (ℱ.mono hik)).smul ((hx_pred i hi1).mono (ℱ.mono (by omega)))
  let c : ℕ → Ω → ℝ := fun k ω ↦ ⟪x (k + 1) ω, (V (k + 1) ω)⁻¹.toEuclideanLin (U k ω)⟫_ℝ
  let v : ℕ → Ω → ℝ := fun n ω ↦ ⟪x n ω, (V n ω)⁻¹.toEuclideanLin (x n ω)⟫_ℝ
  have hc_meas : ∀ k, StronglyMeasurable[ℱ k] (c k) := fun k ↦
    stronglyMeasurable_inner_inv (hV_entry_meas k)
      (by simpa only [Nat.add_sub_cancel] using hx_pred (k + 1) (by omega)) (hU_meas k)
  have hv_meas : ∀ k, StronglyMeasurable[ℱ k] (v (k + 1)) := fun k ↦
    stronglyMeasurable_inner_inv (hV_entry_meas k)
      (by simpa only [Nat.add_sub_cancel] using hx_pred (k + 1) (by omega))
      (by simpa only [Nat.add_sub_cancel] using hx_pred (k + 1) (by omega))
  have hv_mem : ∀ k ω, v (k + 1) ω ∈ Set.Ico (0 : ℝ) 1 := fun k ω ↦ by
    have hVk : (V k ω).PosDef :=
      hV₀.add_posSemidef (Matrix.posSemidef_sum_vecMulVec _ fun i ↦ (x i ω).ofLp)
    have hVsucc : V (k + 1) ω = V k ω + Matrix.vecMulVec (x (k + 1) ω).ofLp (x (k + 1) ω).ofLp := by
      simp only [V, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), add_assoc]
    change ⟪x (k + 1) ω, (V (k + 1) ω)⁻¹.toEuclideanLin (x (k + 1) ω)⟫_ℝ ∈ Set.Ico (0 : ℝ) 1
    rw [hVsucc]; exact hVk.inner_inv_add_vecMulVec_ofLp_mem_Ico (x (k + 1) ω)
  let s : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (1 - v (k + 1) ω)⁻¹ * (c k ω) ^ 2
  have hs_mono : ∀ ω, Monotone (fun n ↦ s n ω) := fun ω m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦
      mul_nonneg (inv_nonneg.mpr (by linarith [(hv_mem k ω).2])) (sq_nonneg _)
  have hs_nn : ∀ n ω, 0 ≤ s n ω := fun n ω ↦ by
    simpa only [s, Finset.range_zero, Finset.sum_empty] using hs_mono ω (Nat.zero_le n)
  have hs_succ_meas : ∀ k, StronglyMeasurable[ℱ k] (s (k + 1)) := fun k ↦ by
    have heq : s (k + 1) = ∑ j ∈ Finset.range (k + 1),
        fun ω ↦ (1 - v (j + 1) ω)⁻¹ * (c j ω) ^ 2 := by ext ω; simp [s]
    rw [heq]; refine Finset.stronglyMeasurable_sum (Finset.range (k + 1)) fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact ((stronglyMeasurable_const.sub ((hv_meas j).mono (ℱ.mono hj_le))).measurable.inv
      |>.stronglyMeasurable).mul (((hc_meas j).mono (ℱ.mono hj_le)).pow 2)
  have hlin : ∀ᵐ ω ∂P, ∃ B ≥ 0, ∀ n : ℕ,
      2 * (∑ k ∈ Finset.range n, ε (k + 1) ω * c k ω) - s n ω ≤ B := by
    have hd_md : IsMartingaleDifference (fun k ω ↦ ε (k + 1) ω) ℱ P :=
      isMartingaleDifference_iff.mpr ⟨fun k ↦ hε_meas (k + 1) (by omega),
        fun k ↦ hε1_int (k + 1) (by omega),
        fun k ↦ by simpa only [Nat.add_sub_cancel] using hε_mart (k + 1) (by omega)⟩
    have hd_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ k, P[fun ω' ↦ |ε (k + 1) ω'| ^ (2 : ℝ) | ℱ k] ω ≤ C := by
      filter_upwards [hε_mom, ae_all_iff.mpr hce_sq_le] with ω ⟨C, _, hC⟩ hall
      refine ⟨1 + C, by linarith, fun k ↦ ?_⟩
      simpa only [Real.rpow_two, sq_abs, Nat.add_sub_cancel] using
        (hall (k + 1) (by omega)).trans (by linarith [hC (k + 1) (by omega)])
    have hsm_t : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ (1 + s k ω)⁻¹ - (1 + s (k + 1) ω)⁻¹) :=
      fun k ↦
      have hsk : StronglyMeasurable[ℱ k] (s k) := match k with
        | 0 => by simp [s, stronglyMeasurable_const]
        | j + 1 => (hs_succ_meas j).mono (ℱ.mono (by omega))
      (((stronglyMeasurable_const (b := (1 : ℝ))).add hsk).measurable.inv.sub
        ((stronglyMeasurable_const (b := (1 : ℝ))).add (hs_succ_meas k)).measurable.inv
          ).stronglyMeasurable
    have hlin0 := ae_sum_mul_le_of_adapted_rpow (a := fun n ω ↦ 1 + s n ω)
      one_lt_two le_rfl zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) hd_md
      (fun k ↦ by simpa only [Real.rpow_two, sq_abs] using hε_sq_int (k + 1) (by omega))
      hd_mom (fun ω ↦ by simp [hs_nn 0 ω]) (fun ω _ _ h ↦ by dsimp; linarith [hs_mono ω h])
      (fun k ↦ (stronglyMeasurable_const (b := (1 : ℝ))).add (hs_succ_meas k)) hc_meas
      (fun k ω ↦ by
        have hterm : (1 - v (k + 1) ω)⁻¹ * (c k ω) ^ 2 ≤ s (k + 1) ω :=
          Finset.single_le_sum (f := fun j ↦ (1 - v (j + 1) ω)⁻¹ * (c j ω) ^ 2)
            (fun j _ ↦ mul_nonneg (inv_nonneg.mpr (by linarith [(hv_mem j ω).2])) (sq_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self k))
        have hone : 1 ≤ (1 - v (k + 1) ω)⁻¹ :=
          (one_le_inv₀ (by linarith [(hv_mem k ω).2])).mpr (by linarith [(hv_mem k ω).1])
        have hc2 : (c k ω) ^ 2 ≤ s (k + 1) ω := by nlinarith [sq_nonneg (c k ω)]
        nlinarith [sq_abs (c k ω), abs_nonneg (c k ω), hs_nn (k + 1) ω])
      hsm_t (fun k ω ↦ sub_nonneg.mpr (inv_anti₀ (by linarith [hs_nn k ω])
        (by linarith [hs_mono ω (Nat.le_succ k)])))
      (fun k ω ↦ by
        have hsk_pos : 0 < 1 + s k ω := by linarith [hs_nn k ω]
        have hsk1_pos : 0 < 1 + s (k + 1) ω := by linarith [hs_nn (k + 1) ω]
        have hs_diff : s (k + 1) ω - s k ω = (1 - v (k + 1) ω)⁻¹ * (c k ω) ^ 2 := by
          simp [s, Finset.sum_range_succ]
        have hsub_eq : (1 + s k ω)⁻¹ - (1 + s (k + 1) ω)⁻¹ =
            (s (k + 1) ω - s k ω) / ((1 + s k ω) * (1 + s (k + 1) ω)) := by
          field_simp [hsk_pos.ne', hsk1_pos.ne']; ring
        have h1v : 1 ≤ (1 - v (k + 1) ω)⁻¹ :=
          (one_le_inv₀ (by linarith [(hv_mem k ω).2])).mpr (by linarith [(hv_mem k ω).1])
        have hcs : (c k ω) ^ 2 ≤ s (k + 1) ω - s k ω := by
          rw [hs_diff]; exact le_mul_of_one_le_left (sq_nonneg _) h1v
        have hsq_le : (1 + s k ω) * (1 + s (k + 1) ω) ≤ (1 + s (k + 1) ω) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right
            (by linarith [hs_mono ω (Nat.le_succ k)]) hsk1_pos.le
        rw [Real.rpow_two, sq_abs, div_pow, hsub_eq,
          div_le_div_iff₀ (sq_pos_of_pos hsk1_pos) (mul_pos hsk_pos hsk1_pos)]
        exact (mul_le_mul_of_nonneg_right hcs (mul_pos hsk_pos hsk1_pos).le).trans
          (mul_le_mul_of_nonneg_left hsq_le (sub_nonneg.mpr (hs_mono ω (Nat.le_succ k)))))
      (fun n ω ↦ by
        rw [Finset.sum_range_sub' (fun k ↦ (1 + s k ω)⁻¹) n]
        have h0 : (1 + s 0 ω)⁻¹ = 1 := by simp [s]
        linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ 1 + s n ω by linarith [hs_nn n ω])])
    filter_upwards [hlin0] with ω ⟨B, hB_nn, hBn⟩
    exact ⟨2 * B + 1, by linarith, fun n ↦ by linarith [(abs_le.mp (hBn n)).2]⟩
  have hquad : ∀ᵐ ω ∂P, ∃ B ≥ 0, ∃ C > 0, ∀ n : ℕ,
      ∑ k ∈ Finset.range n, v (k + 1) ω * (ε (k + 1) ω) ^ 2 ≤
        B + C * ∑ k ∈ Finset.range n, v (k + 1) ω := by
    let p : ℝ := 1 + min (η / 2) (1 / 2)
    have hp1 : 1 < p := by
      have : 0 < min (η / 2) (1 / 2) := lt_min (half_pos hη) (by norm_num); linarith
    have hp2 : p ≤ 2 := by have : min (η / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _; linarith
    have h2p_le : 2 * p ≤ 2 + η := by
      have : min (η / 2) (1 / 2) ≤ η / 2 := min_le_left _ _; linarith
    let μ_var : ℕ → Ω → ℝ := fun k ω ↦ P[fun ω' ↦ (ε (k + 1) ω') ^ 2 | ℱ k] ω
    let d : ℕ → Ω → ℝ := fun k ω ↦ (ε (k + 1) ω) ^ 2 - μ_var k ω
    have hd_md : IsMartingaleDifference d ℱ P := by
      refine isMartingaleDifference_iff.mpr ⟨fun k ↦ ((hε_meas (k + 1) (by omega)).pow 2).sub
          (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
        fun k ↦ (hε_sq_int (k + 1) (by omega)).sub integrable_condExp, fun k ↦ ?_⟩
      change P[(fun ω ↦ (ε (k + 1) ω) ^ 2) - μ_var k | ℱ k] =ᵐ[P] 0
      have hce_idem : P[μ_var k | ℱ k] = μ_var k :=
        condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
      filter_upwards [condExp_sub (hε_sq_int (k + 1) (by omega)) integrable_condExp (ℱ k)]
        with ω hs
      rw [Pi.zero_apply, hs, Pi.sub_apply, hce_idem]; change μ_var k ω - μ_var k ω = 0; ring
    have hμ_int : ∀ k, Integrable (fun ω ↦ |μ_var k ω| ^ p) P := fun k ↦ by
      have hsq_p : Integrable (fun ω ↦ |(ε (k + 1) ω) ^ 2| ^ p) P :=
        ((integrable_const (1 : ℝ)).add (hε_int (k + 1) (by omega))).mono'
          ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
            (((hε_meas (k + 1) (by omega)).mono (ℱ.le (k + 1))).pow 2).measurable
              ).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), abs_pow,
              ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
            exact abs_rpow_le_one_add_rpow (by positivity) h2p_le (ε (k + 1) ω))
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_pos.mpr (by linarith) |>.ne'
      have hsq_aesm : AEStronglyMeasurable (fun ω ↦ (ε (k + 1) ω) ^ 2) P :=
        ((hε_meas (k + 1) (by omega)).mono (ℱ.le (k + 1))).aestronglyMeasurable.pow 2
      have hsq_mem : MemLp (fun ω ↦ (ε (k + 1) ω) ^ 2) (ENNReal.ofReal p) P :=
        (integrable_norm_rpow_iff hsq_aesm hp_ne0 ENNReal.ofReal_ne_top).mp
          (by
            simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), Real.norm_eq_abs]
              using hsq_p)
      have hμ_mem : MemLp (μ_var k) (ENNReal.ofReal p) P :=
        MeasureTheory.MemLp.condExp (m := ℱ k) (by simpa only [ENNReal.one_le_ofReal] using hp1.le)
          hsq_mem
      simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), Real.norm_eq_abs] using
        hμ_mem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    have hd_int : ∀ k, Integrable (fun ω ↦ |d k ω| ^ p) P := fun k ↦
      ((((integrable_const (1 : ℝ)).add (hε_int (k + 1) (by omega))).add (hμ_int k)).const_mul
        ((2 : ℝ) ^ (p - 1))).mono'
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
          ((hd_md.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).measurable).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          have hep : |(ε (k + 1) ω) ^ 2| ^ p ≤ 1 + |ε (k + 1) ω| ^ (2 + η) := by
            rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
            exact abs_rpow_le_one_add_rpow (by positivity) h2p_le (ε (k + 1) ω)
          have hdp := abs_add_rpow_le_two_rpow hp1.le ((ε (k + 1) ω) ^ 2) (-μ_var k ω)
          rw [← sub_eq_add_neg, abs_neg] at hdp
          exact hdp.trans (mul_le_mul_of_nonneg_left (add_le_add hep le_rfl) (by positivity)))
    have hce_d_le : ∀ k, ∀ᵐ ω ∂P, P[fun ω' ↦ |d k ω'| ^ p | ℱ k] ω ≤
        (2 : ℝ) ^ (p - 1) * (1 + P[fun ω' ↦ |ε (k + 1) ω'| ^ (2 + η) | ℱ k] ω +
          (1 + P[fun ω' ↦ |ε (k + 1) ω'| ^ (2 + η) | ℱ k] ω) ^ p) := fun k ↦ by
      have hnn : 0 ≤ᵐ[P] P[fun ω' ↦ (ε (k + 1) ω') ^ 2 | ℱ k] :=
        condExp_nonneg (ae_of_all P fun ω' ↦ sq_nonneg (ε (k + 1) ω'))
      let g_dom : Ω → ℝ := ((fun _ ↦ (1 : ℝ)) + fun ω ↦ |ε (k + 1) ω| ^ (2 + η)) +
        fun ω ↦ |μ_var k ω| ^ p
      have hg_int : Integrable g_dom P :=
        ((integrable_const (1 : ℝ)).add (hε_int (k + 1) (by omega))).add (hμ_int k)
      have hce_le := condExp_mono (m := ℱ k) (hd_int k) (hg_int.smul ((2 : ℝ) ^ (p - 1)))
        (.of_forall fun ω ↦ by
          change |d k ω| ^ p ≤ (2 : ℝ) ^ (p - 1) * ((1 + |ε (k + 1) ω| ^ (2 + η)) + |μ_var k ω| ^ p)
          have hep : |(ε (k + 1) ω) ^ 2| ^ p ≤ 1 + |ε (k + 1) ω| ^ (2 + η) := by
            rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
            exact abs_rpow_le_one_add_rpow (by positivity) h2p_le (ε (k + 1) ω)
          have hdp := abs_add_rpow_le_two_rpow hp1.le ((ε (k + 1) ω) ^ 2) (-μ_var k ω)
          rw [← sub_eq_add_neg, abs_neg] at hdp
          exact hdp.trans (mul_le_mul_of_nonneg_left (add_le_add hep le_rfl) (by positivity)))
      have hs := condExp_smul (μ := P) ((2 : ℝ) ^ (p - 1)) g_dom (ℱ k)
      have ha1 := condExp_add ((integrable_const (1 : ℝ)).add (hε_int (k + 1) (by omega)))
        (hμ_int k) (ℱ k)
      have ha2 := condExp_add (integrable_const (1 : ℝ)) (hε_int (k + 1) (by omega)) (ℱ k)
      have hμ_idem : P[fun ω ↦ |μ_var k ω| ^ p | ℱ k] = fun ω ↦ |μ_var k ω| ^ p :=
        condExp_of_stronglyMeasurable (ℱ.le k)
          ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
            stronglyMeasurable_condExp.measurable).stronglyMeasurable (hμ_int k)
      filter_upwards [hce_le, hs, ha1, ha2, hce_sq_le (k + 1), hnn]
        with ω hle hsm ha1' ha2' hsq h0
      rw [hsm, Pi.smul_apply, smul_eq_mul, ha1', Pi.add_apply, ha2', Pi.add_apply,
        condExp_const (ℱ.le k) (1 : ℝ), hμ_idem] at hle
      have hμ_le := hsq (by omega); simp only [Nat.add_sub_cancel] at hμ_le
      have hμp : |μ_var k ω| ^ p ≤ (1 + P[fun ω' ↦ |ε (k + 1) ω'| ^ (2 + η) | ℱ k] ω) ^ p := by
        rw [abs_of_nonneg h0]; exact Real.rpow_le_rpow h0 hμ_le (by linarith)
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hd_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ k, P[fun ω' ↦ |d k ω'| ^ p | ℱ k] ω ≤ C := by
      have hnn_all : ∀ k, 0 ≤ᵐ[P] P[fun ω' ↦ |ε (k + 1) ω'| ^ (2 + η) | ℱ k] := fun k ↦
        condExp_nonneg (f := fun ω' ↦ |ε (k + 1) ω'| ^ (2 + η))
          (ae_of_all P fun ω' ↦ Real.rpow_nonneg (abs_nonneg (ε (k + 1) ω')) (2 + η))
      filter_upwards [hε_mom, ae_all_iff.mpr hce_d_le, ae_all_iff.mpr hnn_all]
        with ω ⟨C, hC_nn, hC⟩ hall hr_all
      refine ⟨(2 : ℝ) ^ (p - 1) * (1 + C + (1 + C) ^ p), by positivity, fun k ↦ ?_⟩
      have hCk := hC (k + 1) (by omega); simp only [Nat.add_sub_cancel] at hCk
      have hrk : 0 ≤ P[fun ω' ↦ |ε (k + 1) ω'| ^ (2 + η) | ℱ k] ω := hr_all k
      exact (hall k).trans (mul_le_mul_of_nonneg_left
        (add_le_add (by linarith) (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)))
        (by positivity))
    let r : ℕ → Ω → ℝ := fun n ω ↦ 1 + ∑ k ∈ Finset.range n, v (k + 1) ω
    have hr_mono : ∀ ω, Monotone (fun n ↦ r n ω) := fun ω m n hmn ↦
      add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        fun k _ _ ↦ (hv_mem k ω).1) 1
    have hr_one : ∀ n ω, 1 ≤ r n ω := fun n ω ↦ by
      simpa only [r, Finset.range_zero, Finset.sum_empty, add_zero] using hr_mono ω (Nat.zero_le n)
    have hr_succ_meas : ∀ k, StronglyMeasurable[ℱ k] (r (k + 1)) := fun k ↦ by
      have heq : r (k + 1) = (fun _ ↦ (1 : ℝ)) +
          ∑ j ∈ Finset.range (k + 1), fun ω ↦ v (j + 1) ω := by ext ω; simp [r]
      rw [heq]
      exact stronglyMeasurable_const.add (Finset.stronglyMeasurable_sum (Finset.range (k + 1))
        fun j hj ↦ (hv_meas j).mono (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    have hr_meas : ∀ k, StronglyMeasurable[ℱ k] (r k) := fun k ↦ match k with
      | 0 => by simp [r, stronglyMeasurable_const]
      | j + 1 => (hr_succ_meas j).mono (ℱ.mono (by omega))
    have hr_rpow_meas : ∀ n k, n ≤ k + 1 →
        StronglyMeasurable[ℱ k] (fun ω ↦ r n ω ^ (1 - p)) := fun n k hnk ↦ by
      have hrn_meas : StronglyMeasurable[ℱ k] (r n) := match n with
        | 0 => by simp [r, stronglyMeasurable_const]
        | j + 1 => (hr_succ_meas j).mono (ℱ.mono (by omega))
      have heq : (fun ω ↦ r n ω ^ (1 - p)) = fun ω ↦ (r n ω ^ (p - 1))⁻¹ := by
        ext ω; rw [show 1 - p = -(p - 1) by ring,
          Real.rpow_neg (zero_le_one.trans (hr_one n ω))]
      rw [heq]
      exact (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
        hrn_meas.measurable).inv).stronglyMeasurable
    have hquad0 := ae_sum_mul_le_of_adapted_rpow (a := r)
      (t := fun k ω ↦ (p - 1)⁻¹ * (r k ω ^ (1 - p) - r (k + 1) ω ^ (1 - p)))
      hp1 hp2 (show (0 : ℝ) ≤ (p - 1)⁻¹ by positivity) zero_lt_one hd_md hd_int hd_mom
      (fun ω ↦ by simp [hr_one 0 ω]) hr_mono hr_succ_meas hv_meas
      (fun k ω ↦ by rw [abs_of_nonneg (hv_mem k ω).1]; linarith [hr_one (k + 1) ω, (hv_mem k ω).2])
      (fun k ↦ (stronglyMeasurable_const (b := (p - 1)⁻¹)).mul
        ((hr_rpow_meas k k (Nat.le_succ k)).sub (hr_rpow_meas (k + 1) k le_rfl)))
      (fun k ω ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
        (zero_lt_one.trans_le (hr_one k ω)) (hr_mono ω (Nat.le_succ k)) (by linarith))))
      (fun k ω ↦ by
        have hr_succ : r (k + 1) ω = r k ω + v (k + 1) ω := by
          simp [r, Finset.sum_range_succ, add_assoc]
        have hrp_pos : 0 < r (k + 1) ω ^ p :=
          Real.rpow_pos_of_pos (by linarith [hr_one (k + 1) ω]) p
        have hvp : v (k + 1) ω ^ p ≤ v (k + 1) ω := by
          rcases eq_or_lt_of_le (hv_mem k ω).1 with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith)]
          · simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hpos (hv_mem k ω).2.le hp1.le
        rw [abs_of_nonneg (div_nonneg (hv_mem k ω).1 (by linarith [hr_one (k + 1) ω])),
          Real.div_rpow (hv_mem k ω).1 (by linarith [hr_one (k + 1) ω])]
        exact (div_le_div_of_nonneg_right hvp hrp_pos.le).trans
          (by rw [hr_succ]; exact div_add_rpow_le_inv_sub_mul hp1 (hr_one k ω) (hv_mem k ω).1))
      (fun n ω ↦ by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ r k ω ^ (1 - p)) n]
        have hr0 : r 0 ω ^ (1 - p) = 1 := by simp [r]
        have hrn : 0 ≤ r n ω ^ (1 - p) := Real.rpow_nonneg (zero_le_one.trans (hr_one n ω)) _
        rw [hr0]; exact mul_le_of_le_one_right (by positivity) (by linarith))
    filter_upwards [hquad0, hε_mom, ae_all_iff.mpr hce_sq_le]
      with ω ⟨B, hB_nn, hB⟩ ⟨C, hC_nn, hC⟩ hsq_all
    refine ⟨B + 1, by linarith, C + 2, by linarith, fun n ↦ ?_⟩
    have hsplit : ∑ k ∈ Finset.range n, v (k + 1) ω * (ε (k + 1) ω) ^ 2 =
        (∑ k ∈ Finset.range n, d k ω * v (k + 1) ω) +
          ∑ k ∈ Finset.range n, v (k + 1) ω * μ_var k ω := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [d]; ring
    have h2 : ∑ k ∈ Finset.range n, v (k + 1) ω * μ_var k ω ≤
        (1 + C) * ∑ k ∈ Finset.range n, v (k + 1) ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hCk := hC (k + 1) (by omega); have hsqk := hsq_all (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hCk hsqk
      rw [mul_comm (1 + C)]; exact mul_le_mul_of_nonneg_left (by linarith) (hv_mem k ω).1
    have h1 := (abs_le.mp (hB n)).2
    dsimp only [r] at h1; linarith
  filter_upwards [hlin, hquad] with ω ⟨B₁, _, hB₁⟩ ⟨B₂, _, C₂, hC₂_pos, hB₂⟩
  have hsum_eq : ∀ n, ∑ k ∈ Finset.range n, v (k + 1) ω =
      ∑ k ∈ Finset.Icc 1 n, ⟪x k ω, (V k ω)⁻¹.toEuclideanLin (x k ω)⟫_ℝ := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
  refine ⟨B₁ + B₂, by linarith, C₂, hC₂_pos, fun n ↦ ?_⟩
  have hVn_pos : (V n ω).PosDef :=
    hV₀.add_posSemidef (Matrix.posSemidef_sum_vecMulVec _ fun i ↦ (x i ω).ofLp)
  rw [hVn_pos.norm_toEuclideanLin_inv_sqrt_sq]
  have hsm := Matrix.sherman_morrison_quad_sum_eq hV₀ (fun i ↦ x i ω) (fun i ↦ ε i ω) n
  have hpot := Matrix.elliptical_potential_sum_le_log_det_div hV₀ (fun i ↦ x i ω) n
  have hsm_re : ∑ k ∈ Finset.range n,
      (2 * ε (k + 1) ω * c k ω + v (k + 1) ω * (ε (k + 1) ω) ^ 2) =
      (2 * ∑ k ∈ Finset.range n, ε (k + 1) ω * c k ω) +
        ∑ k ∈ Finset.range n, v (k + 1) ω * (ε (k + 1) ω) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 := hB₁ n; have h2 := hB₂ n; have hse := hsum_eq n
  dsimp only [V, U, c, v] at hsm h1 h2 hsm_re hpot hse ⊢
  nlinarith

/-- **Lai–Wei (1982) Lemma 1 (unregularized sample covariance, operator-norm form)**. -/
theorem lai_wei_self_normalized_log_norm {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {ε : ℕ → Ω → ℝ} {η : ℝ} (hη : 0 < η)
    (hx_pred : ∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (x i))
    (hε_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (ε i))
    (hε_int : ∀ i ≥ 1, Integrable (fun ω ↦ |ε i ω| ^ (2 + η)) P)
    (hε_mart : ∀ i ≥ 1, P[ε i | ℱ (i - 1)] =ᵐ[P] 0)
    (hε_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ i ≥ 1,
      P[fun ω' ↦ |ε i ω'| ^ (2 + η) | ℱ (i - 1)] ω ≤ C)
    (hS_min : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))
      atTop atTop) :
    ∀ᵐ ω ∂P, ∃ C > 0, ∀ᶠ n in atTop,
      ‖(CFC.sqrt (∑ i ∈ Finset.Icc 1 n,
          Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))⁻¹.toEuclideanLin
        (∑ i ∈ Finset.Icc 1 n, ε i ω • x i ω)‖ ^ 2 ≤
        C * Real.log ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp‖ := by
  have hreg := self_normalized_martingale_log_det hη (Matrix.PosDef.one (n := ι) (R := ℝ))
    hx_pred hε_meas hε_int hε_mart hε_mom
  filter_upwards [hreg, hS_min] with ω ⟨B, hB_nn, C₀, hC₀_pos, hreg_ω⟩ hmin_ω
  by_cases hι : Nonempty ι
  · let : Nonempty ι := hι
    refine ⟨2 * B + 4 * C₀ * (Fintype.card ι : ℝ) + 1, by positivity, ?_⟩
    filter_upwards [hmin_ω (eventually_ge_atTop (Real.exp 2))] with n hn_exp
    set S : Matrix ι ι ℝ := ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp
    set U : EuclideanSpace ℝ ι := ∑ i ∈ Finset.Icc 1 n, ε i ω • x i ω
    have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hn_min_ge : Real.exp 2 ≤ Matrix.minEig S := hn_exp
    have hS_herm : S.IsHermitian := Matrix.isHermitian_sum_vecMulVec _ fun i ↦ (x i ω).ofLp
    have hS_psd : S.PosSemidef := Matrix.posSemidef_sum_vecMulVec _ fun i ↦ (x i ω).ofLp
    have h1_le_S : (1 : Matrix ι ι ℝ) ≤ S := by
      simpa only [one_smul] using
        (Matrix.le_minEig_iff_smul_one_le (c := 1) hS_herm).mp (by linarith)
    have hS_pos : S.PosDef := by
      have h := (Matrix.PosDef.one (n := ι) (R := ℝ)).add_posSemidef (Matrix.le_iff.mp h1_le_S)
      rwa [add_sub_cancel] at h
    have hV_pos : ((1 : Matrix ι ι ℝ) + S).PosDef :=
      (Matrix.PosDef.one (n := ι) (R := ℝ)).add_posSemidef hS_psd
    have hinv_le : S⁻¹ ≤ (2 : ℝ) • ((1 : Matrix ι ι ℝ) + S)⁻¹ := by
      have hV_le_2S : (1 : Matrix ι ι ℝ) + S ≤ (2 : ℝ) • S := by
        rw [two_smul, Matrix.le_iff, show (S + S) - ((1 : Matrix ι ι ℝ) + S) = S - 1 by abel]
        exact Matrix.le_iff.mp h1_le_S
      have h := hV_pos.inv_le_inv hV_le_2S
      have h2inv : ((2 : ℝ) • S)⁻¹ = (2 : ℝ)⁻¹ • S⁻¹ := by
        simpa [Units.smul_def] using Matrix.inv_smul' (A := S) (Units.mk0 (2 : ℝ) two_ne_zero)
          ((Matrix.isUnit_iff_isUnit_det S).mp hS_pos.isUnit)
      rw [h2inv] at h
      have hsm := (Matrix.le_iff.mp h).smul (by norm_num : (0 : ℝ) ≤ 2)
      rw [smul_sub, smul_smul] at hsm; norm_num at hsm; exact Matrix.le_iff.mpr hsm
    have hquad_le : ⟪U, S⁻¹.toEuclideanLin U⟫_ℝ ≤
        2 * ⟪U, ((1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin U⟫_ℝ := by
      have h0 : 0 ≤ ⟪U, ((2 : ℝ) • ((1 : Matrix ι ι ℝ) + S)⁻¹ - S⁻¹).toEuclideanLin U⟫_ℝ := by
        rw [Matrix.inner_toEuclideanLin_eq_dot]
        simpa only [star_trivial] using (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg U.ofLp
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        inner_sub_right, inner_smul_right] at h0; linarith
    have hnorm_S_ge : Real.exp 2 ≤ ‖S‖ := by
      obtain ⟨i₀⟩ := hι
      let e₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have hlo := Matrix.minEig_mul_norm_sq_le_inner hS_herm e₀
      have hup := hS_herm.re_inner_le_maxEigenvalue_mul_norm_sq e₀
      rw [he₀, one_pow, mul_one] at hlo
      rw [RCLike.re_to_real, he₀, one_pow, mul_one, ← hS_psd.l2_opNorm_eq_maxEigenvalue] at hup
      exact hn_min_ge.trans (hlo.trans hup)
    have hlog_ge2 : (2 : ℝ) ≤ Real.log ‖S‖ := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hnorm_S_ge
    have hone_norm : ‖(1 : Matrix ι ι ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal_pos (fun _ ↦ zero_le_one)]; simp
    have hnorm_V : ‖(1 : Matrix ι ι ℝ) + S‖ ≤ ‖S‖ ^ 2 := by
      nlinarith [norm_add_le (1 : Matrix ι ι ℝ) S, he2.trans hnorm_S_ge]
    have hV_norm_pos : 0 < ‖(1 : Matrix ι ι ℝ) + S‖ := by
      have h1_le_V : (1 : Matrix ι ι ℝ) ≤ 1 + S := by rw [Matrix.le_iff]; simpa using hS_psd
      linarith [Matrix.l2_opNorm_le_of_le Matrix.PosSemidef.one h1_le_V]
    have hlog_det : Real.log (((1 : Matrix ι ι ℝ) + S).det / (1 : Matrix ι ι ℝ).det) ≤
        2 * (Fintype.card ι : ℝ) * Real.log ‖S‖ := by
      rw [Matrix.det_one, div_one]
      calc Real.log ((1 : Matrix ι ι ℝ) + S).det
          ≤ (Fintype.card ι : ℝ) * Real.log ‖(1 : Matrix ι ι ℝ) + S‖ :=
            hV_pos.log_det_le_card_mul_log_norm
        _ ≤ (Fintype.card ι : ℝ) * Real.log (‖S‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hV_norm_pos hnorm_V) (Nat.cast_nonneg _)
        _ = 2 * (Fintype.card ι : ℝ) * Real.log ‖S‖ := by rw [Real.log_pow]; ring
    have hreg_n := hreg_ω n
    rw [hV_pos.norm_toEuclideanLin_inv_sqrt_sq] at hreg_n
    rw [hS_pos.norm_toEuclideanLin_inv_sqrt_sq]
    have hd_pos : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hι
    nlinarith
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨1, zero_lt_one, .of_forall fun n ↦ ?_⟩
    have hzero : (∑ i ∈ Finset.Icc 1 n, ε i ω • x i ω) = 0 := Subsingleton.elim _ _
    have hnorm0 : ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp‖ = 0 := by
      rw [Subsingleton.elim (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp) 0,
        norm_zero]
    rw [hzero, map_zero, norm_zero, hnorm0, Real.log_zero, mul_zero]; norm_num

/-- **Lai–Wei (1982) Lemma 1 (`maxEigenvalue` form)** on `[Nonempty ι]`. -/
theorem lai_wei_self_normalized_log_maxEigenvalue [Nonempty ι] {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {ε : ℕ → Ω → ℝ} {η : ℝ} (hη : 0 < η)
    (hx_pred : ∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (x i))
    (hε_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (ε i))
    (hε_int : ∀ i ≥ 1, Integrable (fun ω ↦ |ε i ω| ^ (2 + η)) P)
    (hε_mart : ∀ i ≥ 1, P[ε i | ℱ (i - 1)] =ᵐ[P] 0)
    (hε_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ i ≥ 1,
      P[fun ω' ↦ |ε i ω'| ^ (2 + η) | ℱ (i - 1)] ω ≤ C)
    (hS_min : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))
      atTop atTop) :
    ∀ᵐ ω ∂P, ∃ C > 0, ∀ᶠ n in atTop,
      ‖(CFC.sqrt (∑ i ∈ Finset.Icc 1 n,
          Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))⁻¹.toEuclideanLin
        (∑ i ∈ Finset.Icc 1 n, ε i ω • x i ω)‖ ^ 2 ≤
        C * Real.log (Matrix.isHermitian_sum_vecMulVec (Finset.Icc 1 n)
          (fun i ↦ (x i ω).ofLp)).maxEigenvalue := by
  filter_upwards [lai_wei_self_normalized_log_norm hη hx_pred hε_meas hε_int hε_mart
    hε_mom hS_min] with ω ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, hC.mono fun n hn ↦ ?_⟩
  have hpsd := Matrix.posSemidef_sum_vecMulVec (Finset.Icc 1 n) fun i ↦ (x i ω).ofLp
  rwa [hpsd.l2_opNorm_eq_maxEigenvalue] at hn

/-- **Lai–Wei (1982) Theorem 1 (Strong consistency of OLS in stochastic linear regression)**. -/
theorem lai_wei_ols_ae_tendsto {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {ε y : ℕ → Ω → ℝ} {η : ℝ} (hη : 0 < η)
    (θ_star : EuclideanSpace ℝ ι)
    (hy : ∀ i ≥ 1, ∀ ω, y i ω = ⟪x i ω, θ_star⟫_ℝ + ε i ω)
    (hx_pred : ∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (x i))
    (hε_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (ε i))
    (hε_int : ∀ i ≥ 1, Integrable (fun ω ↦ |ε i ω| ^ (2 + η)) P)
    (hε_mart : ∀ i ≥ 1, P[ε i | ℱ (i - 1)] =ᵐ[P] 0)
    (hε_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ i ≥ 1,
      P[fun ω' ↦ |ε i ω'| ^ (2 + η) | ℱ (i - 1)] ω ≤ C)
    (hS_min : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))
      atTop atTop)
    (hS_rate : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      Real.log ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp‖ /
        Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp)⁻¹.toEuclideanLin
        (∑ i ∈ Finset.Icc 1 n, y i ω • x i ω)) atTop (𝓝 θ_star) := by
  have hsn := lai_wei_self_normalized_log_norm hη hx_pred hε_meas hε_int hε_mart hε_mom hS_min
  filter_upwards [hsn, hS_min, hS_rate] with ω ⟨C, hC_pos, hC⟩ hmin_ω hrate_ω
  by_cases hι : Nonempty ι
  · let : Nonempty ι := hι
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero_lim : Tendsto (fun n ↦ Real.sqrt (C *
        (Real.log ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp‖ /
          Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))))
        atTop (𝓝 0) := by
      have hmul := hrate_ω.const_mul C; rw [mul_zero] at hmul
      simpa only [Real.sqrt_zero] using hmul.sqrt
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hzero_lim
    filter_upwards [hC, hmin_ω (eventually_gt_atTop (1 : ℝ))] with n hn_sn hn_min
    set S : Matrix ι ι ℝ := ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp
    set U : EuclideanSpace ℝ ι := ∑ i ∈ Finset.Icc 1 n, ε i ω • x i ω
    have hn_min_gt : (1 : ℝ) < Matrix.minEig S := hn_min
    have hS_herm : S.IsHermitian := Matrix.isHermitian_sum_vecMulVec _ fun i ↦ (x i ω).ofLp
    have h1_le_S : (1 : Matrix ι ι ℝ) ≤ S := by
      simpa only [one_smul] using
        (Matrix.le_minEig_iff_smul_one_le (c := 1) hS_herm).mp hn_min_gt.le
    have hS_pos : S.PosDef := by
      have h := (Matrix.PosDef.one (n := ι) (R := ℝ)).add_posSemidef (Matrix.le_iff.mp h1_le_S)
      rwa [add_sub_cancel] at h
    have hsum_y : ∑ i ∈ Finset.Icc 1 n, y i ω • x i ω = S.toEuclideanLin θ_star + U := by
      have h1 : ∑ i ∈ Finset.Icc 1 n, y i ω • x i ω =
          (∑ i ∈ Finset.Icc 1 n, ⟪x i ω, θ_star⟫_ℝ • x i ω) + U := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hy i (Finset.mem_Icc.mp hi).1 ω, add_smul]
      have h2 : S.toEuclideanLin θ_star = ∑ i ∈ Finset.Icc 1 n, ⟪x i ω, θ_star⟫_ℝ • x i ω := by
        simp only [S, map_sum, LinearMap.sum_apply, Matrix.vecMulVec_toEuclideanLin_apply]
      rw [h1, h2]
    have hdiff : S⁻¹.toEuclideanLin (∑ i ∈ Finset.Icc 1 n, y i ω • x i ω) - θ_star =
        S⁻¹.toEuclideanLin U := by
      rw [hsum_y, map_add]
      have hinv_S : S⁻¹.toEuclideanLin (S.toEuclideanLin θ_star) = θ_star := by
        apply WithLp.ofLp_injective 2; change S⁻¹ *ᵥ (S *ᵥ θ_star.ofLp) = θ_star.ofLp
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_pos.isUnit),
          Matrix.one_mulVec]
      rw [hinv_S, add_sub_cancel_left]
    rw [hdiff]
    exact Real.le_sqrt_of_sq_le <| calc ‖S⁻¹.toEuclideanLin U‖ ^ 2
        ≤ (Matrix.minEig S)⁻¹ * ‖(CFC.sqrt S)⁻¹.toEuclideanLin U‖ ^ 2 :=
          hS_pos.norm_toEuclideanLin_inv_sq_le U
      _ ≤ (Matrix.minEig S)⁻¹ * (C * Real.log ‖S‖) :=
          mul_le_mul_of_nonneg_left hn_sn (inv_nonneg.mpr (zero_lt_one.trans hn_min_gt).le)
      _ = C * (Real.log ‖S‖ / Matrix.minEig S) := by ring
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have heq : (fun n ↦ (∑ i ∈ Finset.Icc 1 n,
          Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp)⁻¹.toEuclideanLin
        (∑ i ∈ Finset.Icc 1 n, y i ω • x i ω)) = fun _ ↦ θ_star :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [heq]; exact tendsto_const_nhds

/-- **Lai–Wei (1982) Theorem 1 (`maxEigenvalue` form)** on `[Nonempty ι]`. -/
theorem lai_wei_ols_ae_tendsto_of_maxEigenvalue [Nonempty ι] {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {ε y : ℕ → Ω → ℝ} {η : ℝ} (hη : 0 < η)
    (θ_star : EuclideanSpace ℝ ι)
    (hy : ∀ i ≥ 1, ∀ ω, y i ω = ⟪x i ω, θ_star⟫_ℝ + ε i ω)
    (hx_pred : ∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (x i))
    (hε_meas : ∀ i ≥ 1, StronglyMeasurable[ℱ i] (ε i))
    (hε_int : ∀ i ≥ 1, Integrable (fun ω ↦ |ε i ω| ^ (2 + η)) P)
    (hε_mart : ∀ i ≥ 1, P[ε i | ℱ (i - 1)] =ᵐ[P] 0)
    (hε_mom : ∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ i ≥ 1,
      P[fun ω' ↦ |ε i ω'| ^ (2 + η) | ℱ (i - 1)] ω ≤ C)
    (hS_min : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))
      atTop atTop)
    (hS_rate : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      Real.log (Matrix.isHermitian_sum_vecMulVec (Finset.Icc 1 n)
        (fun i ↦ (x i ω).ofLp)).maxEigenvalue /
        Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i ω).ofLp (x i ω).ofLp)⁻¹.toEuclideanLin
        (∑ i ∈ Finset.Icc 1 n, y i ω • x i ω)) atTop (𝓝 θ_star) := by
  refine lai_wei_ols_ae_tendsto hη θ_star hy hx_pred hε_meas hε_int hε_mart hε_mom hS_min ?_
  filter_upwards [hS_rate] with ω hω; refine hω.congr fun n ↦ ?_
  rw [(Matrix.posSemidef_sum_vecMulVec (Finset.Icc 1 n)
    fun i ↦ (x i ω).ofLp).l2_opNorm_eq_maxEigenvalue]

end MainTheorems

end ProbabilityTheory

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Matrix

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_elliptical_potential_fin_two_witness :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (x u : EuclideanSpace ℝ (Fin 2)),
      Nontrivial (Fin 2) ∧ V.PosDef ∧
      (V + vecMulVec x.ofLp x.ofLp).det = 2 ∧
      ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ = 1 / 2 ∧
      ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ ≤
        Real.log ((V + vecMulVec x.ofLp x.ofLp).det / V.det) ∧
      ⟪u + (1 : ℝ) • x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin (u + (1 : ℝ) • x)⟫_ℝ +
        (1 - ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ)⁻¹ *
          (⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin u⟫_ℝ) ^ 2 =
        ⟪u, V⁻¹.toEuclideanLin u⟫_ℝ +
          2 * 1 * ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin u⟫_ℝ +
          ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ * 1 ^ 2 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hV : V.PosDef := Matrix.PosDef.one
  have hxV : ⟪x, V⁻¹.toEuclideanLin x⟫_ℝ = 1 := by simp [V, x]
  have hdet : (V + vecMulVec x.ofLp x.ofLp).det = 2 := by
    rw [hV.det_add_vecMulVec_ofLp x, hxV]; simp [V]; norm_num
  have hlev : ⟪x, (V + vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x⟫_ℝ = 1 / 2 := by
    rw [hV.inner_inv_add_vecMulVec_ofLp_self x, hxV]; norm_num
  exact ⟨V, x, x, inferInstance, hV, hdet, hlev,
    hV.inner_inv_add_vecMulVec_ofLp_le_log_det_div x, hV.sherman_morrison_quad_add_eq x x 1⟩

end Matrix

namespace ProbabilityTheory

private noncomputable def epFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def epFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_epFairCoinMeasure :
    IsProbabilityMeasure epFairCoinMeasure where
  measure_univ := by
    simp only [epFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_epFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂epFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [epFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def epRademacherEps : ℕ → Bool → ℝ
  | 0, _ => 0 | 1, true => 1 | 1, false => -1 | _ + 2, _ => 0

private lemma epRademacherEps_meas (i : ℕ) (hi : i ≥ 1) :
    StronglyMeasurable[epFairCoinFiltration i] (epRademacherEps i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable

private lemma epRademacherEps_condExp_zero (i : ℕ) (hi : i ≥ 1) :
    epFairCoinMeasure[epRademacherEps i | epFairCoinFiltration (i - 1)]
      =ᵐ[epFairCoinMeasure] 0 := by
  let : IsProbabilityMeasure epFairCoinMeasure := isProbabilityMeasure_epFairCoinMeasure
  rcases eq_or_lt_of_le hi with rfl | hi2
  · change epFairCoinMeasure[epRademacherEps 1 | ⊥] =ᵐ[epFairCoinMeasure] 0
    rw [condExp_bot]
    exact ae_of_all _ fun _ ↦ by
      rw [integral_epFairCoinMeasure]; simp only [epRademacherEps, Pi.zero_apply]; norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    rw [show epRademacherEps (k + 2) = 0 by ext; rfl, condExp_zero]

private lemma epVecMulVec_e0 :
    Matrix.vecMulVec (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMulVec_apply]

/-- **Non-vacuity witness for Lai–Wei OLS strong consistency** over `Bool`. -/
theorem exists_nontrivial_lai_wei_ols_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (x : ℕ → Bool → EuclideanSpace ℝ (Fin 1)) (ε y : ℕ → Bool → ℝ)
      (θ_star : EuclideanSpace ℝ (Fin 1)),
      Nontrivial Bool ∧ IsProbabilityMeasure P ∧ θ_star ≠ 0 ∧
      (∀ i ≥ 1, ∀ b, y i b = ⟪x i b, θ_star⟫_ℝ + ε i b) ∧
      (∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (x i)) ∧
      (∀ i ≥ 1, StronglyMeasurable[ℱ i] (ε i)) ∧
      (∀ i ≥ 1, Integrable (fun b ↦ |ε i b| ^ (3 : ℝ)) P) ∧
      (∀ i ≥ 1, P[ε i | ℱ (i - 1)] =ᵐ[P] 0) ∧
      (∀ᵐ b ∂P, ∃ C ≥ 0, ∀ i ≥ 1, P[fun b' ↦ |ε i b'| ^ (3 : ℝ) | ℱ (i - 1)] b ≤ C) ∧
      (∀ᵐ b ∂P, Tendsto (fun n ↦
        Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp))
        atTop atTop) ∧
      (∀ᵐ b ∂P, Tendsto (fun n ↦
        Real.log ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp‖ /
          Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp))
        atTop (𝓝 0)) ∧
      (∀ᵐ b ∂P, Tendsto (fun n ↦
        (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp)⁻¹.toEuclideanLin
          (∑ i ∈ Finset.Icc 1 n, y i b • x i b)) atTop (𝓝 θ_star)) := by
  let : IsProbabilityMeasure epFairCoinMeasure := isProbabilityMeasure_epFairCoinMeasure
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let θ_star : EuclideanSpace ℝ (Fin 1) := (3 : ℝ) • e₀
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e₀
  let y : ℕ → Bool → ℝ := fun i b ↦ ⟪x i b, θ_star⟫_ℝ + epRademacherEps i b
  have hθ_ne : θ_star ≠ 0 := fun h0 ↦ by
    have h1 : ⟪θ_star, e₀⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    simp [θ_star, e₀, inner_smul_left] at h1
  have hS_eq : ∀ (n : ℕ) (b : Bool),
      (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp) =
        (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun n _ ↦ by
    change ∑ _i ∈ Finset.Icc 1 n, Matrix.vecMulVec e₀.ofLp e₀.ofLp = _
    rw [epVecMulVec_e0, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hmin_eq : ∀ (n : ℕ) (b : Bool),
      Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp) = n :=
    fun n b ↦ by rw [hS_eq n b, Matrix.minEig_smul_of_nonneg (Nat.cast_nonneg n),
      Matrix.minEig_one, mul_one]
  have hnorm_eq : ∀ (n : ℕ) (b : Bool),
      ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp‖ = n := fun n b ↦ by
    rw [hS_eq n b, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal_pos (fun _ ↦ zero_le_one)]; simp
  have hS_min : ∀ᵐ b ∂epFairCoinMeasure, Tendsto (fun n ↦
      Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp))
      atTop atTop :=
    ae_of_all _ fun b ↦ by simp_rw [hmin_eq _ b]; exact tendsto_natCast_atTop_atTop
  have hS_rate : ∀ᵐ b ∂epFairCoinMeasure, Tendsto (fun n ↦
      Real.log ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp‖ /
        Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp))
      atTop (𝓝 0) :=
    ae_of_all _ fun b ↦ by
      simp_rw [hnorm_eq _ b, hmin_eq _ b]
      simpa only [Function.comp_def, Real.rpow_one, pow_one, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hmom : ∀ᵐ b ∂epFairCoinMeasure, ∃ C ≥ 0, ∀ i ≥ 1,
      epFairCoinMeasure[fun b' ↦ |epRademacherEps i b'| ^ (3 : ℝ) |
        epFairCoinFiltration (i - 1)] b ≤ C := by
    have hce_le : ∀ i, ∀ᵐ b ∂epFairCoinMeasure,
        epFairCoinMeasure[fun b' ↦ |epRademacherEps i b'| ^ (3 : ℝ) |
          epFairCoinFiltration (i - 1)] b ≤ 1 := fun i ↦ by
      filter_upwards [condExp_mono (m := epFairCoinFiltration (i - 1))
        (Integrable.of_finite (f := fun b' ↦ |epRademacherEps i b'| ^ (3 : ℝ)))
        (integrable_const (1 : ℝ)) (.of_forall fun b' ↦ by
          rcases i with _ | _ | k <;> cases b' <;> norm_num [epRademacherEps])] with b hb
      simpa only [condExp_const (epFairCoinFiltration.le (i - 1)) (1 : ℝ)] using hb
    filter_upwards [ae_all_iff.mpr hce_le] with b hb; exact ⟨1, zero_le_one, fun i _ ↦ hb i⟩
  have hmom' : ∀ᵐ b ∂epFairCoinMeasure, ∃ C ≥ 0, ∀ i ≥ 1,
      epFairCoinMeasure[fun b' ↦ |epRademacherEps i b'| ^ (2 + (1 : ℝ)) |
        epFairCoinFiltration (i - 1)] b ≤ C := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hmom
  have hols := lai_wei_ols_ae_tendsto (η := 1) zero_lt_one θ_star (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ stronglyMeasurable_const) epRademacherEps_meas
    (fun _ _ ↦ Integrable.of_finite) epRademacherEps_condExp_zero hmom' hS_min hS_rate
  exact ⟨epFairCoinMeasure, epFairCoinFiltration, x, epRademacherEps, y, θ_star,
    inferInstance, isProbabilityMeasure_epFairCoinMeasure, hθ_ne,
    fun _ _ _ ↦ rfl, (fun _ _ ↦ stronglyMeasurable_const), epRademacherEps_meas,
    (fun _ _ ↦ Integrable.of_finite), epRademacherEps_condExp_zero, hmom, hS_min, hS_rate, hols⟩

/-- **Sharpness counterexample for `minEig S_n → ∞`**. -/
theorem exists_bounded_minEig_ols_inconsistent_counterexample :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (x : ℕ → Bool → EuclideanSpace ℝ (Fin 1)) (ε y : ℕ → Bool → ℝ)
      (θ_star : EuclideanSpace ℝ (Fin 1)),
      Nontrivial Bool ∧ IsProbabilityMeasure P ∧
      (∀ i ≥ 1, ∀ b, y i b = ⟪x i b, θ_star⟫_ℝ + ε i b) ∧
      (∀ i ≥ 1, StronglyMeasurable[ℱ (i - 1)] (x i)) ∧
      (∀ i ≥ 1, StronglyMeasurable[ℱ i] (ε i)) ∧
      (∀ i ≥ 1, Integrable (fun b ↦ |ε i b| ^ (3 : ℝ)) P) ∧
      (∀ i ≥ 1, P[ε i | ℱ (i - 1)] =ᵐ[P] 0) ∧
      (∀ b, Tendsto (fun n ↦
        Real.log ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp‖ /
          Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp))
        atTop (𝓝 0)) ∧
      (∀ b, ¬ Tendsto (fun n ↦
        (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp)⁻¹.toEuclideanLin
          (∑ i ∈ Finset.Icc 1 n, y i b • x i b)) atTop (𝓝 θ_star)) := by
  let : IsProbabilityMeasure epFairCoinMeasure := isProbabilityMeasure_epFairCoinMeasure
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let θ_star : EuclideanSpace ℝ (Fin 1) := (3 : ℝ) • e₀
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun i _ ↦ if i = 1 then e₀ else 0
  let y : ℕ → Bool → ℝ := fun i b ↦ ⟪x i b, θ_star⟫_ℝ + epRademacherEps i b
  have hS_one : ∀ n ≥ 1, ∀ b : Bool,
      (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun n hn b ↦ by
    have hsum : ∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp =
        Matrix.vecMulVec (x 1 b).ofLp (x 1 b).ofLp :=
      Finset.sum_eq_single 1 (fun i _ hi1 ↦ by simp [x, hi1])
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) hnot)
    rw [hsum]; simpa only [x, ↓reduceIte, e₀] using epVecMulVec_e0
  have hrate : ∀ b : Bool, Tendsto (fun n ↦
      Real.log ‖∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp‖ /
        Matrix.minEig (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp))
      atTop (𝓝 0) := fun b ↦ by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal_pos (fun _ ↦ zero_le_one)]; simp
    dsimp only; rw [hS_one n hn b, hnorm1, Matrix.minEig_one, Real.log_one, zero_div]
  have hconst_ols : ∀ n ≥ 1, ∀ b : Bool,
      (∑ i ∈ Finset.Icc 1 n, Matrix.vecMulVec (x i b).ofLp (x i b).ofLp)⁻¹.toEuclideanLin
        (∑ i ∈ Finset.Icc 1 n, y i b • x i b) = (3 + epRademacherEps 1 b) • e₀ := fun n hn b ↦ by
    rw [hS_one n hn b, inv_one,
      Finset.sum_eq_single 1 (fun i _ hi1 ↦ by simp [x, hi1])
        (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) hnot)]
    have hy1 : y 1 b = 3 + epRademacherEps 1 b := by
      simp [y, x, θ_star, e₀, inner_smul_right]
    rw [hy1]; simp [x, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  refine ⟨epFairCoinMeasure, epFairCoinFiltration, x, epRademacherEps, y, θ_star,
    inferInstance, isProbabilityMeasure_epFairCoinMeasure, fun _ _ _ ↦ rfl,
    (fun _ _ ↦ stronglyMeasurable_const), epRademacherEps_meas, (fun _ _ ↦ Integrable.of_finite),
    epRademacherEps_condExp_zero, hrate, fun b hlim ↦ ?_⟩
  have hlim' : Tendsto (fun _ : ℕ ↦ (3 + epRademacherEps 1 b) • e₀) atTop (𝓝 θ_star) :=
    hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ hconst_ols n hn b⟩)
  have heq : (3 + epRademacherEps 1 b) • e₀ = θ_star := tendsto_const_nhds_iff.mp hlim'
  have hcoord : ⟪(3 + epRademacherEps 1 b) • e₀, e₀⟫_ℝ = ⟪θ_star, e₀⟫_ℝ := by rw [heq]
  simp only [θ_star, e₀, inner_smul_left, RCLike.conj_to_real,
    EuclideanSpace.inner_single_right] at hcoord
  cases b <;> norm_num [epRademacherEps] at hcoord

end ProbabilityTheory

end
