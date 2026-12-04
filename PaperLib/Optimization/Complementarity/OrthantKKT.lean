module

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Orthant-Constrained Fritz John / KKT Optimality and Self-Dual NCP Recovery

First-order necessary optimality conditions (Fritz John and KKT multipliers) for smooth
optimization on orthant-constrained sets `{x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ g x j)}` via
an exact exterior quadratic penalty proof, together with Cottle's self-dual complementarity
inequalities and unconditional recovery of `Complementarity.IsNCPSolution` at local minima of
`x ↦ x ⬝ᵥ g x` when the Jacobian is a P-matrix (no constraint qualification required).

## Main declarations

- **Feasible set & multipliers**: `orthantConstrainedSet`, `IsOrthantFritzJohnMultiplier`,
  `IsOrthantKKTMultiplier`, `SatisfiesOrthantMFCQ`, `toFritzJohn`, `toKKT_of_pos`,
  `isOrthantFritzJohnMultiplier_one_iff`, `lam_pos_of_mfcq`.
- **Penalty & derivatives**: `halfNegSq`, `hasDerivAt_halfNegSq`, `gradientVec`,
  `dotProduct_gradientVec`, `jacobianOfFDeriv`, `jacobianOfFDeriv_mulVec`, `dotProductCLM`.
- **Necessary optimality**: `exists_isOrthantFritzJohnMultiplier_of_isLocalMinOn` (`_contDiffAt`),
  `exists_isOrthantKKTMultiplier_of_isLocalMinOn_of_mfcq` (`_contDiffAt_of_mfcq`).
- **Self-dual recovery**: `hasFDerivAt_dotProduct_self`, `gradientVec_fderiv_dotProduct_self`,
  `selfDual_{left_mul,right_mul,componentwise,dotProduct}_nonpos` (Fritz John & KKT),
  `isNCPSolution_of_fritzJohn_of_isPMatrix`, `isNCPSolution_of_fritzJohn_of_posDef`,
  `isNCPSolution_of_kkt_of_isPMatrix`,
  `isNCPSolution_of_isLocalMinOn_dotProduct_of_isPMatrix` (`_contDiffAt_of_isPMatrix`),
  `isNCPSolution_of_isLocalMinOn_dotProduct_of_posDef` (`_contDiffAt_of_posDef`).
- **`Fin 2` witnesses**: `exists_mem_and_not_mem_orthantConstrainedSet_fin_two`,
  `exists_isOrthantKKTMultiplier_and_fritzJohn_fin_two`,
  `exists_not_isOrthantFritzJohnMultiplier_and_kkt_fin_two`,
  `exists_satisfiesOrthantMFCQ_active_fin_two`,
  `exists_fritzJohn_zero_not_mfcq_not_kkt_fin_two`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Complementarity

/-! ### Constrained feasible sets, Fritz John / KKT multipliers, and MFCQ -/

section FeasibleSet

variable {ι κ : Type*}

/-- The orthant-constrained feasible set `{x | (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ g x j)}`. -/
def orthantConstrainedSet (g : (ι → ℝ) → (κ → ℝ)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ g x j)}

/-- Definitional expansion of `Complementarity.orthantConstrainedSet`. -/
theorem orthantConstrainedSet_def (g : (ι → ℝ) → (κ → ℝ)) :
    orthantConstrainedSet g = {x | (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ g x j)} := rfl

@[simp, grind =]
theorem mem_orthantConstrainedSet {g : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ} :
    x ∈ orthantConstrainedSet g ↔ (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ g x j) := Iff.rfl

end FeasibleSet

section MFCQDef

variable {ι κ : Type*} [Fintype ι]

/-- Mangasarian–Fromovitz constraint qualification (MFCQ) for orthant-constrained inequality
systems: existence of a direction `d` strictly positive on all active primal and constraint
coordinates. -/
def SatisfiesOrthantMFCQ (jacG : Matrix κ ι ℝ) (x : ι → ℝ) (gx : κ → ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, x i = 0 → 0 < d i) ∧ (∀ j, gx j = 0 → 0 < (jacG *ᵥ d) j)

/-- Definitional expansion of `Complementarity.SatisfiesOrthantMFCQ`. -/
theorem satisfiesOrthantMFCQ_def (jacG : Matrix κ ι ℝ) (x : ι → ℝ) (gx : κ → ℝ) :
    SatisfiesOrthantMFCQ jacG x gx ↔
      ∃ d : ι → ℝ, (∀ i, x i = 0 → 0 < d i) ∧ (∀ j, gx j = 0 → 0 < (jacG *ᵥ d) j) := Iff.rfl

@[simp, grind =]
theorem satisfiesOrthantMFCQ_iff {jacG : Matrix κ ι ℝ} {x : ι → ℝ} {gx : κ → ℝ} :
    SatisfiesOrthantMFCQ jacG x gx ↔
      ∃ d : ι → ℝ, (∀ i, x i = 0 → 0 < d i) ∧ (∀ j, gx j = 0 → 0 < (jacG *ᵥ d) j) := Iff.rfl

end MFCQDef

section Multipliers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Fritz John first-order multiplier predicate at `x` for minimizing an objective with gradient
`gradF` subject to `x ≥ 0` and `g x ≥ 0` (value `gx`, Jacobian `jacG`). -/
def IsOrthantFritzJohnMultiplier (gradF : ι → ℝ) (jacG : Matrix κ ι ℝ) (x : ι → ℝ)
    (gx : κ → ℝ) (lam : ℝ) (u : κ → ℝ) : Prop :=
  0 ≤ lam ∧ (∀ j, 0 ≤ u j) ∧ (lam ≠ 0 ∨ u ≠ 0) ∧
    (∀ i, 0 ≤ (lam • gradF - jacGᵀ *ᵥ u) i) ∧
    x ⬝ᵥ (lam • gradF - jacGᵀ *ᵥ u) = 0 ∧ u ⬝ᵥ gx = 0

/-- Definitional expansion of `Complementarity.IsOrthantFritzJohnMultiplier`. -/
theorem isOrthantFritzJohnMultiplier_def (gradF : ι → ℝ) (jacG : Matrix κ ι ℝ) (x : ι → ℝ)
    (gx : κ → ℝ) (lam : ℝ) (u : κ → ℝ) :
    IsOrthantFritzJohnMultiplier gradF jacG x gx lam u ↔
      0 ≤ lam ∧ (∀ j, 0 ≤ u j) ∧ (lam ≠ 0 ∨ u ≠ 0) ∧
        (∀ i, 0 ≤ (lam • gradF - jacGᵀ *ᵥ u) i) ∧
        x ⬝ᵥ (lam • gradF - jacGᵀ *ᵥ u) = 0 ∧ u ⬝ᵥ gx = 0 := Iff.rfl

@[simp, grind =]
theorem isOrthantFritzJohnMultiplier_iff {gradF : ι → ℝ} {jacG : Matrix κ ι ℝ} {x : ι → ℝ}
    {gx : κ → ℝ} {lam : ℝ} {u : κ → ℝ} :
    IsOrthantFritzJohnMultiplier gradF jacG x gx lam u ↔
      0 ≤ lam ∧ (∀ j, 0 ≤ u j) ∧ (lam ≠ 0 ∨ u ≠ 0) ∧
        (∀ i, 0 ≤ (lam • gradF - jacGᵀ *ᵥ u) i) ∧
        x ⬝ᵥ (lam • gradF - jacGᵀ *ᵥ u) = 0 ∧ u ⬝ᵥ gx = 0 := Iff.rfl

/-- Karush–Kuhn–Tucker (KKT) first-order multiplier predicate (`lam = 1`) at `x`. -/
def IsOrthantKKTMultiplier (gradF : ι → ℝ) (jacG : Matrix κ ι ℝ) (x : ι → ℝ)
    (gx : κ → ℝ) (u : κ → ℝ) : Prop :=
  (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ (gradF - jacGᵀ *ᵥ u) i) ∧
    x ⬝ᵥ (gradF - jacGᵀ *ᵥ u) = 0 ∧ u ⬝ᵥ gx = 0

/-- Definitional expansion of `Complementarity.IsOrthantKKTMultiplier`. -/
theorem isOrthantKKTMultiplier_def (gradF : ι → ℝ) (jacG : Matrix κ ι ℝ) (x : ι → ℝ)
    (gx : κ → ℝ) (u : κ → ℝ) :
    IsOrthantKKTMultiplier gradF jacG x gx u ↔
      (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ (gradF - jacGᵀ *ᵥ u) i) ∧
        x ⬝ᵥ (gradF - jacGᵀ *ᵥ u) = 0 ∧ u ⬝ᵥ gx = 0 := Iff.rfl

@[simp, grind =]
theorem isOrthantKKTMultiplier_iff {gradF : ι → ℝ} {jacG : Matrix κ ι ℝ} {x : ι → ℝ}
    {gx : κ → ℝ} {u : κ → ℝ} :
    IsOrthantKKTMultiplier gradF jacG x gx u ↔
      (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ (gradF - jacGᵀ *ᵥ u) i) ∧
        x ⬝ᵥ (gradF - jacGᵀ *ᵥ u) = 0 ∧ u ⬝ᵥ gx = 0 := Iff.rfl

variable {gradF : ι → ℝ} {jacG : Matrix κ ι ℝ} {x : ι → ℝ} {gx : κ → ℝ} {lam : ℝ} {u : κ → ℝ}

/-- Coordinatewise primal complementarity under a Fritz John multiplier. -/
theorem IsOrthantFritzJohnMultiplier.mul_stationarity_eq_zero
    (hFJ : IsOrthantFritzJohnMultiplier gradF jacG x gx lam u) (hx : ∀ i, 0 ≤ x i) (i : ι) :
    x i * (lam • gradF - jacGᵀ *ᵥ u) i = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hx k) (hFJ.2.2.2.1 k)) |>.mp
    hFJ.2.2.2.2.1 i (Finset.mem_univ i)

/-- Coordinatewise dual complementarity under a Fritz John multiplier. -/
theorem IsOrthantFritzJohnMultiplier.u_mul_gx_eq_zero
    (hFJ : IsOrthantFritzJohnMultiplier gradF jacG x gx lam u) (hgx : ∀ j, 0 ≤ gx j) (j : κ) :
    u j * gx j = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hFJ.2.1 k) (hgx k)) |>.mp
    hFJ.2.2.2.2.2 j (Finset.mem_univ j)

/-- Every KKT multiplier induces a Fritz John multiplier with `lam = 1`. -/
theorem IsOrthantKKTMultiplier.toFritzJohn (hKKT : IsOrthantKKTMultiplier gradF jacG x gx u) :
    IsOrthantFritzJohnMultiplier gradF jacG x gx 1 u :=
  ⟨zero_le_one, hKKT.1, Or.inl one_ne_zero, by simpa using hKKT.2.1, by simpa using hKKT.2.2.1,
    hKKT.2.2.2⟩

/-- Specialization of `IsOrthantFritzJohnMultiplier` at `lam = 1` equals
`IsOrthantKKTMultiplier`. -/
theorem isOrthantFritzJohnMultiplier_one_iff :
    IsOrthantFritzJohnMultiplier gradF jacG x gx 1 u ↔ IsOrthantKKTMultiplier gradF jacG x gx u :=
  ⟨fun ⟨_, hu, _, hs, hxs, hug⟩ ↦ ⟨hu, by simpa using hs, by simpa using hxs, hug⟩,
    IsOrthantKKTMultiplier.toFritzJohn⟩

/-- Rescaling a Fritz John multiplier with `0 < lam` by `lam⁻¹` yields a KKT multiplier. -/
theorem IsOrthantFritzJohnMultiplier.toKKT_of_pos
    (hFJ : IsOrthantFritzJohnMultiplier gradF jacG x gx lam u) (hlam : 0 < lam) :
    IsOrthantKKTMultiplier gradF jacG x gx (lam⁻¹ • u) := by
  rcases hFJ with ⟨_, hu, _, hstat, hxstat, hugx⟩
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hvec : gradF - jacGᵀ *ᵥ (lam⁻¹ • u) = lam⁻¹ • (lam • gradF - jacGᵀ *ᵥ u) := by
    ext i; simp only [mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hlam.ne']
  refine ⟨fun j ↦ mul_nonneg hinv.le (hu j), fun i ↦ ?_, ?_, ?_⟩
  · rw [hvec]; exact mul_nonneg hinv.le (hstat i)
  · rw [hvec, dotProduct_smul, hxstat, smul_zero]
  · rw [smul_dotProduct, hugx, smul_zero]

/-- Under orthant feasibility and MFCQ, every Fritz John objective multiplier is strictly positive
(`0 < lam`). -/
theorem IsOrthantFritzJohnMultiplier.lam_pos_of_mfcq
    (hFJ : IsOrthantFritzJohnMultiplier gradF jacG x gx lam u)
    (hx : ∀ i, 0 ≤ x i) (hgx : ∀ j, 0 ≤ gx j)
    (hmfcq : SatisfiesOrthantMFCQ jacG x gx) : 0 < lam := by
  refine lt_of_le_of_ne hFJ.1 fun hlam0 ↦ ?_
  have hlam : lam = 0 := hlam0.symm
  obtain ⟨d, hd_x, hd_g⟩ := hmfcq
  let v : ι → ℝ := lam • gradF - jacGᵀ *ᵥ u
  have hv_dot : v ⬝ᵥ d + u ⬝ᵥ (jacG *ᵥ d) = 0 := by
    rw [show v = -(jacGᵀ *ᵥ u) by simp [v, hlam], neg_dotProduct, mulVec_transpose,
      dotProduct_mulVec, neg_add_cancel]
  have hv_nn : 0 ≤ v ⬝ᵥ d := Finset.sum_nonneg fun i _ ↦ by
    rcases eq_or_lt_of_le (hx i) with hx0 | hxpos
    · exact mul_nonneg (hFJ.2.2.2.1 i) (hd_x i hx0.symm).le
    · have hvi : v i = 0 :=
        (mul_eq_zero.mp (hFJ.mul_stationarity_eq_zero hx i)).resolve_left hxpos.ne'
      simp [hvi]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hFJ.2.2.1.resolve_left (by simp [hlam]))
  have huj₀ : 0 < u j₀ := lt_of_le_of_ne (hFJ.2.1 j₀) (Ne.symm hj₀)
  have hgxj₀ : gx j₀ = 0 := (mul_eq_zero.mp (hFJ.u_mul_gx_eq_zero hgx j₀)).resolve_left huj₀.ne'
  have hu_pos : 0 < u ⬝ᵥ (jacG *ᵥ d) :=
    Finset.sum_pos' (fun j _ ↦ by
      rcases eq_or_lt_of_le (hgx j) with hg0 | hgpos
      · exact mul_nonneg (hFJ.2.1 j) (hd_g j hg0.symm).le
      · simp [(mul_eq_zero.mp (hFJ.u_mul_gx_eq_zero hgx j)).resolve_right hgpos.ne'])
      ⟨j₀, Finset.mem_univ j₀, mul_pos huj₀ (hd_g j₀ hgxj₀)⟩
  linarith

end Multipliers

/-! ### Smooth quadratic penalty and Fréchet gradient / Jacobian representations -/

section PenaltyAndDerivatives

/-- The smooth exterior quadratic penalty `t ↦ (1 / 2) * (max (-t) 0)^2` penalizing `t < 0`. -/
noncomputable def halfNegSq (t : ℝ) : ℝ := (1 / 2) * (max (-t) 0) ^ 2

/-- Definitional expansion of `Complementarity.halfNegSq`. -/
theorem halfNegSq_def (t : ℝ) : halfNegSq t = (1 / 2) * (max (-t) 0) ^ 2 := rfl

/-- `halfNegSq t` is always nonnegative. -/
theorem halfNegSq_nonneg (t : ℝ) : 0 ≤ halfNegSq t := by rw [halfNegSq_def]; positivity

@[simp, grind =]
theorem halfNegSq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : halfNegSq t = 0 := by
  rw [halfNegSq_def, max_eq_right (neg_nonpos.mpr ht)]; norm_num

/-- `halfNegSq t = 0` holds if and only if `0 ≤ t`. -/
theorem halfNegSq_eq_zero_iff {t : ℝ} : halfNegSq t = 0 ↔ 0 ≤ t := by
  refine ⟨fun h ↦ ?_, halfNegSq_of_nonneg⟩
  rw [halfNegSq_def] at h
  have hmax : max (-t) 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  linarith [hmax ▸ le_max_left (-t) 0]

/-- Continuity of `Complementarity.halfNegSq`. -/
theorem continuous_halfNegSq : Continuous halfNegSq :=
  continuous_const.mul ((continuous_neg.max continuous_const).pow 2)

/-- Continuous derivative of `halfNegSq`: `HasDerivAt halfNegSq (-max (-t) 0) t` everywhere. -/
theorem hasDerivAt_halfNegSq (t : ℝ) : HasDerivAt halfNegSq (-max (-t) 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : halfNegSq =ᶠ[𝓝 t] fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      rw [halfNegSq_def, max_eq_left (neg_nonneg.mpr hy.le)]; ring
    rw [max_eq_left (neg_nonneg.mpr ht.le), neg_neg]
    exact (by simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) :
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) t t).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO, halfNegSq_of_nonneg le_rfl,
      show -max (-(0 : ℝ)) 0 = 0 by simp, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)]
      with y hy
    simp only [sub_zero, smul_zero, Real.norm_eq_abs, halfNegSq_def]
    have hy_lt : |y| < 2 * c := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hmax_le : max (-y) 0 ≤ |y| := max_le (neg_le_abs y) (abs_nonneg y)
    have hmax_nn : 0 ≤ max (-y) 0 := le_max_right _ _
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (max (-y) 0) ^ 2)]
    calc (1 / 2 : ℝ) * (max (-y) 0) ^ 2 ≤ (1 / 2 : ℝ) * |y| ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) * |y|) * |y| := by ring
      _ ≤ c * |y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
  · have hev : halfNegSq =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy; exact halfNegSq_of_nonneg hy.le
    rw [max_eq_right (neg_nonpos.mpr ht.le), neg_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

variable {ι κ : Type*}

/-- The coordinate gradient vector `i ↦ L (Pi.single i 1)` representing `L : (ι → ℝ) →L[ℝ] ℝ`. -/
def gradientVec [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) : ι → ℝ := fun i ↦ L (Pi.single i 1)

/-- Definitional expansion of `Complementarity.gradientVec`. -/
theorem gradientVec_def [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) :
    gradientVec L = fun i ↦ L (Pi.single i 1) := rfl

@[simp, grind =]
theorem gradientVec_apply [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) (i : ι) :
    gradientVec L i = L (Pi.single i 1) := rfl

/-- Dot-product representation of a continuous linear functional via `gradientVec`. -/
theorem dotProduct_gradientVec [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) : gradientVec L ⬝ᵥ v = L v := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]; simp only [dotProduct, gradientVec_apply, map_smul, smul_eq_mul, mul_comm]

/-- Continuity of `gradientVec : ((ι → ℝ) →L[ℝ] ℝ) → (ι → ℝ)`. -/
theorem continuous_gradientVec [DecidableEq ι] : Continuous (gradientVec (ι := ι)) :=
  continuous_pi fun i ↦ continuous_eval_const (F := (ι → ℝ) →L[ℝ] ℝ) (Pi.single i 1 : ι → ℝ)

/-- The Jacobian matrix `Matrix.of fun j i ↦ L (Pi.single i 1) j` representing
`L : (ι → ℝ) →L[ℝ] (κ → ℝ)`. -/
def jacobianOfFDeriv [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) : Matrix κ ι ℝ :=
  Matrix.of fun j i ↦ L (Pi.single i 1) j

/-- Definitional expansion of `Complementarity.jacobianOfFDeriv`. -/
theorem jacobianOfFDeriv_def [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) :
    jacobianOfFDeriv L = Matrix.of fun j i ↦ L (Pi.single i 1) j := rfl

@[simp, grind =]
theorem jacobianOfFDeriv_apply [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (j : κ) (i : ι) :
    jacobianOfFDeriv L j i = L (Pi.single i 1) j := rfl

/-- Matrix-vector action of `jacobianOfFDeriv L` equals `L`. -/
theorem jacobianOfFDeriv_mulVec [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (v : ι → ℝ) : jacobianOfFDeriv L *ᵥ v = L v := by
  ext j
  simpa [mulVec, dotProduct, jacobianOfFDeriv_apply, gradientVec_apply] using
    dotProduct_gradientVec ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp L) v

/-- Continuity of `jacobianOfFDeriv : ((ι → ℝ) →L[ℝ] (κ → ℝ)) → Matrix κ ι ℝ`. -/
theorem continuous_jacobianOfFDeriv [DecidableEq ι] :
    Continuous (jacobianOfFDeriv (ι := ι) (κ := κ)) :=
  continuous_pi fun j ↦ continuous_pi fun i ↦
    (continuous_apply j).comp
      (continuous_eval_const (F := (ι → ℝ) →L[ℝ] (κ → ℝ)) (Pi.single i (1 : ℝ)))

/-- The continuous linear functional `v ↦ w ⬝ᵥ v` associated with a vector `w : ι → ℝ`. -/
def dotProductCLM [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

/-- Definitional expansion of `Complementarity.dotProductCLM`. -/
theorem dotProductCLM_def [Fintype ι] (w : ι → ℝ) :
    dotProductCLM w =
      ∑ i : ι, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := rfl

@[simp, grind =]
theorem dotProductCLM_apply [Fintype ι] (w v : ι → ℝ) : dotProductCLM w v = w ⬝ᵥ v := by
  simp [dotProductCLM_def, dotProduct]

@[simp, grind =]
theorem gradientVec_dotProductCLM [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    gradientVec (dotProductCLM w) = w := by
  ext i; simp [gradientVec_apply, dotProductCLM_apply, dotProduct, Pi.single_apply]

/-- `dotProductCLM` is inverse to `gradientVec` on finite-dimensional coordinate spaces. -/
@[simp]
theorem dotProductCLM_gradientVec [Fintype ι] [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) :
    dotProductCLM (gradientVec L) = L := by
  ext v; rw [dotProductCLM_apply]; exact dotProduct_gradientVec L v

/-- Continuity of `dotProductCLM : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)`. -/
theorem continuous_dotProductCLM [Fintype ι] : Continuous (dotProductCLM (ι := ι)) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const

end PenaltyAndDerivatives

/-! ### Exact quadratic penalty proof of Fritz John and KKT optimality -/

section FritzJohnPenalty

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private noncomputable def penaltyObj (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → (κ → ℝ))
    (xStar : ι → ℝ) (k : ℕ) (x : ι → ℝ) : ℝ :=
  f x + (1 / 2 : ℝ) * ∑ i : ι, (x i - xStar i) ^ 2 +
    (k + 1 : ℝ) * (∑ i : ι, halfNegSq (x i) + ∑ j : κ, halfNegSq (g x j))

private lemma penaltyObj_continuousOn {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (κ → ℝ)}
    {xStar : ι → ℝ} {B : Set (ι → ℝ)} (hf : ContinuousOn f B) (hg : ContinuousOn g B) (k : ℕ) :
    ContinuousOn (penaltyObj f g xStar k) B :=
  (hf.add (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
    (((continuous_apply i).continuousOn.sub continuousOn_const).pow 2)))).add
    (continuousOn_const.mul ((continuousOn_finsetSum _ fun i _ ↦
      continuous_halfNegSq.comp_continuousOn (continuous_apply i).continuousOn).add
      (continuousOn_finsetSum _ fun j _ ↦
        continuous_halfNegSq.comp_continuousOn ((continuous_apply j).comp_continuousOn hg))))

private lemma penaltyObj_stationarity [DecidableEq ι] {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (κ → ℝ)}
    {xStar x : ι → ℝ} {Lf : (ι → ℝ) →L[ℝ] ℝ} {Lg : (ι → ℝ) →L[ℝ] (κ → ℝ)} {k : ℕ}
    (hf : HasFDerivAt f Lf x) (hg : HasFDerivAt g Lg x)
    (hmin : IsLocalMin (penaltyObj f g xStar k) x) (i : ι) :
    gradientVec Lf i + (x i - xStar i) - (k + 1 : ℝ) * max (-x i) 0 -
      ((jacobianOfFDeriv Lg)ᵀ *ᵥ fun j ↦ (k + 1 : ℝ) * max (-g x j) 0) i = 0 := by
  let pI (l : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) l
  let pK (j : κ) : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j
  have hprox : HasFDerivAt (fun y : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ l : ι, (y l - xStar l) ^ 2)
      ((1 / 2 : ℝ) • ∑ l : ι, (2 * (x l - xStar l)) • pI l) x := by
    have hsum : HasFDerivAt (fun y : ι → ℝ ↦ ∑ l : ι, (y l - xStar l) ^ 2)
        (∑ l : ι, (2 * (x l - xStar l)) • pI l) x :=
      HasFDerivAt.fun_sum fun l _ ↦ by
        have hl : HasFDerivAt (fun y : ι → ℝ ↦ y l - xStar l) (pI l) x :=
          (pI l).hasFDerivAt.sub_const (xStar l)
        simpa [pow_one, nsmul_eq_mul] using hl.pow 2
    simpa [smul_eq_mul] using hsum.const_mul (1 / 2 : ℝ)
  have hpenX : HasFDerivAt (fun y : ι → ℝ ↦ ∑ l : ι, halfNegSq (y l))
      (∑ l : ι, (-max (-x l) 0) • pI l) x := HasFDerivAt.fun_sum fun l _ ↦
    HasDerivAt.comp_hasFDerivAt (h₂ := halfNegSq) x (hasDerivAt_halfNegSq (x l)) (pI l).hasFDerivAt
  have hpenG : HasFDerivAt (fun y : ι → ℝ ↦ ∑ j : κ, halfNegSq (g y j))
      (∑ j : κ, (-max (-g x j) 0) • ((pK j).comp Lg)) x := HasFDerivAt.fun_sum fun j _ ↦
    HasDerivAt.comp_hasFDerivAt (h₂ := halfNegSq) x (hasDerivAt_halfNegSq (g x j))
      ((pK j).hasFDerivAt.comp x hg)
  have hzero := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i (1 : ℝ)))
    (hmin.hasFDerivAt_eq_zero ((hf.add hprox).add ((hpenX.add hpenG).const_mul (k + 1 : ℝ))))
  simp only [pI, pK, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, zero_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzero
  have hdot : (∑ j : κ, (-max (-g x j) 0) * Lg (Pi.single i 1) j) * (k + 1 : ℝ) =
      -((jacobianOfFDeriv Lg)ᵀ *ᵥ fun j ↦ (k + 1 : ℝ) * max (-g x j) 0) i := by
    simp only [mulVec, dotProduct, transpose_apply, jacobianOfFDeriv_apply, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [gradientVec_apply]; linear_combination hzero - hdot

private lemma exists_penalty_seq_tendsto {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (κ → ℝ)}
    {xStar : ι → ℝ} {s : Set (ι → ℝ)} (hx : xStar ∈ orthantConstrainedSet g)
    (hmin : IsLocalMinOn f (orthantConstrainedSet g) xStar) (hs : s ∈ 𝓝 xStar)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ∃ (r : ℝ) (_ : 0 < r) (φ : ℕ → ℕ) (_ : StrictMono φ) (xseq : ℕ → (ι → ℝ)),
      Metric.closedBall xStar r ⊆ s ∧ (∀ k, xseq k ∈ Metric.closedBall xStar r) ∧
      (∀ k, IsMinOn (penaltyObj f g xStar k) (Metric.closedBall xStar r) (xseq k)) ∧
      Tendsto (xseq ∘ φ) atTop (𝓝 xStar) := by
  obtain ⟨ε₁, hε₁, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin)
  obtain ⟨ε₂, hε₂, hsball⟩ := Metric.mem_nhds_iff.mp hs
  let r : ℝ := min ε₁ ε₂ / 2
  have hr : 0 < r := half_pos (lt_min hε₁ hε₂)
  let B : Set (ι → ℝ) := Metric.closedBall xStar r
  have hB_ball : B ⊆ Metric.ball xStar (min ε₁ ε₂) :=
    Metric.closedBall_subset_ball (half_lt_self (lt_min hε₁ hε₂))
  have hBs : B ⊆ s := hB_ball.trans ((Metric.ball_subset_ball (min_le_right ε₁ ε₂)).trans hsball)
  have hB_comp : IsCompact B := isCompact_closedBall xStar r
  have hB_ne : B.Nonempty := ⟨xStar, Metric.mem_closedBall_self hr.le⟩
  have hfB : ContinuousOn f B := hf.mono hBs
  have hgB : ContinuousOn g B := hg.mono hBs
  choose xseq hxseqB hxseqMin using fun k : ℕ ↦
    hB_comp.exists_isMinOn hB_ne (penaltyObj_continuousOn hfB hgB k)
  obtain ⟨xBar, hxBarB, φ, hφ, hlim⟩ := hB_comp.tendsto_subseq hxseqB
  have hle_star : ∀ k, penaltyObj f g xStar k (xseq k) ≤ f xStar := fun k ↦ by
    have hv : penaltyObj f g xStar k xStar = f xStar := by
      simp [penaltyObj, halfNegSq_of_nonneg (hx.1 _), halfNegSq_of_nonneg (hx.2 _)]
    exact hv ▸ hxseqMin k (Metric.mem_closedBall_self hr.le)
  let pen (x : ι → ℝ) : ℝ := ∑ i : ι, halfNegSq (x i) + ∑ j : κ, halfNegSq (g x j)
  have hpen_nn : ∀ x, 0 ≤ pen x := fun _ ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ halfNegSq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ halfNegSq_nonneg _)
  obtain ⟨xLo, -, hxLoMin⟩ := hB_comp.exists_isMinOn hB_ne hfB
  have hpen_le : ∀ k, pen (xseq (φ k)) ≤ (f xStar - f xLo) / (φ k + 1 : ℝ) := fun k ↦ by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (φ k + 1 : ℝ)), mul_comm]
    have hprox_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : ι, (xseq (φ k) i - xStar i) ^ 2 := by positivity
    have hlo : f xLo ≤ f (xseq (φ k)) := hxLoMin (hxseqB (φ k))
    have hle := hle_star (φ k); simp only [penaltyObj] at hle; dsimp only [pen]; linarith
  have hpen_zero : Tendsto (pen ∘ xseq ∘ φ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds))
      (fun _ ↦ hpen_nn _) hpen_le
  have hwithin : Tendsto (xseq ∘ φ) atTop (𝓝[B] xBar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun k ↦ hxseqB (φ k))
  have hpen_cont : ContinuousOn pen B :=
    (continuousOn_finsetSum _ fun i _ ↦
      continuous_halfNegSq.comp_continuousOn (continuous_apply i).continuousOn).add
    (continuousOn_finsetSum _ fun j _ ↦
      continuous_halfNegSq.comp_continuousOn ((continuous_apply j).comp_continuousOn hgB))
  have hpen_bar : pen xBar = 0 :=
    tendsto_nhds_unique ((hpen_cont xBar hxBarB).tendsto.comp hwithin) hpen_zero
  have hxBar_feas : xBar ∈ orthantConstrainedSet g := by
    have h1 : 0 ≤ ∑ i : ι, halfNegSq (xBar i) := Finset.sum_nonneg fun _ _ ↦ halfNegSq_nonneg _
    have h2 : 0 ≤ ∑ j : κ, halfNegSq (g xBar j) := Finset.sum_nonneg fun _ _ ↦ halfNegSq_nonneg _
    exact ⟨fun i ↦ halfNegSq_eq_zero_iff.mp (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ halfNegSq_nonneg _) |>.mp (by linarith [hpen_bar]) i (Finset.mem_univ i)),
      fun j ↦ halfNegSq_eq_zero_iff.mp (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ halfNegSq_nonneg _) |>.mp (by linarith [hpen_bar]) j (Finset.mem_univ j))⟩
  have hf_bar : f xStar ≤ f xBar :=
    hloc (lt_of_lt_of_le (Metric.mem_ball.mp (hB_ball hxBarB)) (min_le_left ε₁ ε₂)) hxBar_feas
  have hprox_lim : Tendsto
      (fun k ↦ f (xseq (φ k)) + (1 / 2 : ℝ) * ∑ i : ι, (xseq (φ k) i - xStar i) ^ 2)
      atTop (𝓝 (f xBar + (1 / 2 : ℝ) * ∑ i : ι, (xBar i - xStar i) ^ 2)) :=
    ((hfB xBar hxBarB).tendsto.comp hwithin).add (tendsto_const_nhds.mul (tendsto_finsetSum _
      fun i _ ↦ (((continuous_apply i).tendsto xBar).comp hlim |>.sub tendsto_const_nhds).pow 2))
  have hprox_le : f xBar + (1 / 2 : ℝ) * ∑ i : ι, (xBar i - xStar i) ^ 2 ≤ f xStar :=
    le_of_tendsto hprox_lim (Eventually.of_forall fun k ↦ by
      have hle := hle_star (φ k); simp only [penaltyObj] at hle
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (φ k + 1 : ℝ)) (hpen_nn (xseq (φ k)))])
  have hsq_sum : ∑ i : ι, (xBar i - xStar i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hxBar_eq : xBar = xStar := by
    ext i
    linarith [sq_eq_zero_iff.mp (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp
      hsq_sum i (Finset.mem_univ i))]
  subst hxBar_eq; exact ⟨r, hr, φ, hφ, xseq, hBs, hxseqB, hxseqMin, hlim⟩

private lemma dot_eq_zero_of_scale_max {α : Type*} [Fintype α]
    {a w : α → ℝ} {yseq : ℕ → α → ℝ} {scale : ℕ → ℝ} {wseq : ℕ → α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hy : Tendsto yseq atTop (𝓝 a)) (hw : Tendsto wseq atTop (𝓝 w))
    (hdef : ∀ n i, wseq n i = scale n * max (-yseq n i) 0) : a ⬝ᵥ w = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_lt_of_le (ha i) with h0 | hpos
  · simp [← h0]
  · have hev : (fun n ↦ wseq n i) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [((continuous_apply i).tendsto a).comp hy (Ioi_mem_nhds hpos)] with n hn
      have hp : 0 < yseq n i := hn
      rw [hdef n i, max_eq_right (neg_nonpos.mpr hp.le), mul_zero]
    have hwi : w i = 0 :=
      tendsto_nhds_unique (((continuous_apply i).tendsto w).comp hw)
        (tendsto_const_nhds.congr' hev.symm)
    simp [hwi]

section MainTheorems

variable [DecidableEq ι] {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (κ → ℝ)} {xStar : ι → ℝ}

/-- **Fritz John necessary optimality theorem** on orthant-constrained feasible sets: if `xStar` is
a local minimizer of `f` on `orthantConstrainedSet g`, and `f`, `g` are continuously Fréchet
differentiable on a neighborhood `s ∈ 𝓝 xStar`, then there exists a nontrivial nonnegative
multiplier pair `(lam, u)` satisfying `IsOrthantFritzJohnMultiplier`. -/
theorem exists_isOrthantFritzJohnMultiplier_of_isLocalMinOn
    {s : Set (ι → ℝ)} {f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)} {g' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (κ → ℝ))}
    (hx : xStar ∈ orthantConstrainedSet g)
    (hmin : IsLocalMinOn f (orthantConstrainedSet g) xStar) (hs : s ∈ 𝓝 xStar)
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hf' : ContinuousOn f' s)
    (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x) (hg' : ContinuousOn g' s) :
    ∃ (lam : ℝ) (u : κ → ℝ),
      IsOrthantFritzJohnMultiplier (gradientVec (f' xStar))
        (jacobianOfFDeriv (g' xStar)) xStar (g xStar) lam u := by
  have hf_cont : ContinuousOn f s := fun x hx' ↦ (hf x hx').continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g s := fun x hx' ↦ (hg x hx').continuousAt.continuousWithinAt
  obtain ⟨r, hr, φ, _, xseq, hBs, hxseqB, hxseqMin, hlim⟩ :=
    exists_penalty_seq_tendsto hx hmin hs hf_cont hg_cont
  let xk (k : ℕ) : ι → ℝ := xseq (φ k)
  let vk (k : ℕ) (i : ι) : ℝ := (φ k + 1 : ℝ) * max (-xk k i) 0
  let uk (k : ℕ) (j : κ) : ℝ := (φ k + 1 : ℝ) * max (-g (xk k) j) 0
  let Mk (k : ℕ) : ℝ := 1 + ∑ i : ι, vk k i + ∑ j : κ, uk k j
  have hvk_nn : ∀ k i, 0 ≤ vk k i := fun _ _ ↦ mul_nonneg (by positivity) (le_max_right _ _)
  have huk_nn : ∀ k j, 0 ≤ uk k j := fun _ _ ↦ mul_nonneg (by positivity) (le_max_right _ _)
  have hMk_ge : ∀ k, 1 ≤ Mk k := fun k ↦ by
    have h1 : 0 ≤ ∑ i : ι, vk k i := Finset.sum_nonneg fun i _ ↦ hvk_nn k i
    have h2 : 0 ≤ ∑ j : κ, uk k j := Finset.sum_nonneg fun j _ ↦ huk_nn k j
    dsimp only [Mk]; linarith
  have hMk_pos : ∀ k, 0 < Mk k := fun k ↦ lt_of_lt_of_le zero_lt_one (hMk_ge k)
  let lamk (k : ℕ) : ℝ := (Mk k)⁻¹
  let vtk (k : ℕ) : ι → ℝ := lamk k • vk k
  let utk (k : ℕ) : κ → ℝ := lamk k • uk k
  let K : Set (ℝ × (ι → ℝ) × (κ → ℝ)) := Set.Icc 0 1 ×ˢ
    (Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.univ.pi (fun _ : κ ↦ Set.Icc (0 : ℝ) 1))
  have hmemK : ∀ k, (lamk k, vtk k, utk k) ∈ K := fun k ↦ by
    refine ⟨⟨inv_nonneg.mpr (hMk_pos k).le, inv_le_one_of_one_le₀ (hMk_ge k)⟩,
      ⟨fun i _ ↦ ⟨mul_nonneg (inv_nonneg.mpr (hMk_pos k).le) (hvk_nn k i), ?_⟩,
       fun j _ ↦ ⟨mul_nonneg (inv_nonneg.mpr (hMk_pos k).le) (huk_nn k j), ?_⟩⟩⟩
    · change (Mk k)⁻¹ * vk k i ≤ 1; rw [inv_mul_le_one₀ (hMk_pos k)]; dsimp only [Mk]
      have h2 : 0 ≤ ∑ j : κ, uk k j := Finset.sum_nonneg fun j _ ↦ huk_nn k j
      linarith [Finset.single_le_sum (fun l _ ↦ hvk_nn k l) (Finset.mem_univ i)]
    · change (Mk k)⁻¹ * uk k j ≤ 1; rw [inv_mul_le_one₀ (hMk_pos k)]; dsimp only [Mk]
      have h1 : 0 ≤ ∑ i : ι, vk k i := Finset.sum_nonneg fun i _ ↦ hvk_nn k i
      linarith [Finset.single_le_sum (fun l _ ↦ huk_nn k l) (Finset.mem_univ j)]
  have hK_comp : IsCompact K := isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  obtain ⟨⟨lamStar, vStar, uStar⟩, hmemStar, ψ, hψ, hsub⟩ := hK_comp.tendsto_subseq hmemK
  have hlam_lim : Tendsto (lamk ∘ ψ) atTop (𝓝 lamStar) := (continuous_fst.tendsto _).comp hsub
  have hv_lim : Tendsto (vtk ∘ ψ) atTop (𝓝 vStar) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hsub
  have hu_lim : Tendsto (utk ∘ ψ) atTop (𝓝 uStar) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hsub
  have hx_lim : Tendsto (xk ∘ ψ) atTop (𝓝 xStar) := hlim.comp hψ.tendsto_atTop
  have hsum_one : lamStar + ∑ i : ι, vStar i + ∑ j : κ, uStar j = 1 := by
    have hsum_lim := (hlam_lim.add (tendsto_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).tendsto vStar).comp hv_lim)).add
      (tendsto_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).tendsto uStar).comp hu_lim)
    have hconst : ∀ n, lamk (ψ n) + ∑ i : ι, vtk (ψ n) i + ∑ j : κ, utk (ψ n) j = 1 := fun n ↦ by
      have : lamk (ψ n) + ∑ i : ι, vtk (ψ n) i + ∑ j : κ, utk (ψ n) j = lamk (ψ n) * Mk (ψ n) := by
        simp only [vtk, utk, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Mk]; ring
      exact this.trans (inv_mul_cancel₀ (hMk_pos (ψ n)).ne')
    exact tendsto_nhds_unique hsum_lim (by simp [hconst])
  have hf'_lim := (hf'.continuousAt hs).tendsto.comp hx_lim
  have hg'_lim := (hg'.continuousAt hs).tendsto.comp hx_lim
  have hg_lim := (hg_cont.continuousAt hs).tendsto.comp hx_lim
  have hev_ball : ∀ᶠ n in atTop, xk (ψ n) ∈ Metric.ball xStar r :=
    hx_lim (Metric.ball_mem_nhds xStar hr)
  have hstat_eq : lamStar • gradientVec (f' xStar) - (jacobianOfFDeriv (g' xStar))ᵀ *ᵥ uStar =
      vStar := by
    ext i
    have hlhs : Tendsto
        (fun n ↦ lamk (ψ n) * (gradientVec (f' (xk (ψ n))) i + (xk (ψ n) i - xStar i)) -
          ((jacobianOfFDeriv (g' (xk (ψ n))))ᵀ *ᵥ utk (ψ n)) i)
        atTop (𝓝 (lamStar * (gradientVec (f' xStar) i + (xStar i - xStar i)) -
          ((jacobianOfFDeriv (g' xStar))ᵀ *ᵥ uStar) i)) := by
      have hgrad := (((continuous_apply i).comp continuous_gradientVec).tendsto _).comp hf'_lim
      have hdiff := (((continuous_apply i).tendsto xStar).comp hx_lim).sub
        (tendsto_const_nhds (x := xStar i))
      have hjac : Tendsto (fun n ↦ ((jacobianOfFDeriv (g' (xk (ψ n))))ᵀ *ᵥ utk (ψ n)) i)
          atTop (𝓝 (((jacobianOfFDeriv (g' xStar))ᵀ *ᵥ uStar) i)) := by
        simp only [mulVec, dotProduct, transpose_apply]
        exact tendsto_finsetSum _ fun j _ ↦ Tendsto.mul
          (((continuous_apply i).comp ((continuous_apply j).comp
            continuous_jacobianOfFDeriv) |>.tendsto _).comp hg'_lim)
          (((continuous_apply j).tendsto uStar).comp hu_lim)
      exact (hlam_lim.mul (hgrad.add hdiff)).sub hjac
    have hev_eq : (fun n ↦ lamk (ψ n) *
        (gradientVec (f' (xk (ψ n))) i + (xk (ψ n) i - xStar i)) -
        ((jacobianOfFDeriv (g' (xk (ψ n))))ᵀ *ᵥ utk (ψ n)) i) =ᶠ[atTop]
        fun n ↦ vtk (ψ n) i := by
      filter_upwards [hev_ball] with n hn
      have hmems : xk (ψ n) ∈ s := hBs (hxseqB (φ (ψ n)))
      have hloc_min : IsLocalMin (penaltyObj f g xStar (φ (ψ n))) (xk (ψ n)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hn] with y hy
        exact hxseqMin (φ (ψ n)) (Metric.ball_subset_closedBall hy)
      have hst := penaltyObj_stationarity (hf _ hmems) (hg _ hmems) hloc_min i
      have hsc : ((jacobianOfFDeriv (g' (xk (ψ n))))ᵀ *ᵥ utk (ψ n)) i =
          lamk (ψ n) * ((jacobianOfFDeriv (g' (xk (ψ n))))ᵀ *ᵥ uk (ψ n)) i := by
        simp [utk, mulVec_smul]
      rw [hsc]; change lamk (ψ n) * (gradientVec (f' (xk (ψ n))) i + (xk (ψ n) i - xStar i)) -
        lamk (ψ n) * ((jacobianOfFDeriv (g' (xk (ψ n))))ᵀ *ᵥ uk (ψ n)) i = lamk (ψ n) * vk (ψ n) i
      dsimp only [vk, uk] at hst ⊢; linear_combination lamk (ψ n) * hst
    simpa [sub_self, add_zero] using tendsto_nhds_unique hlhs
      ((((continuous_apply i).tendsto vStar).comp hv_lim).congr' hev_eq.symm)
  refine ⟨lamStar, uStar, hmemStar.1.1, fun j ↦ (hmemStar.2.2 j trivial).1, ?_, ?_, ?_, ?_⟩
  · by_contra hz; push Not at hz; rcases hz with ⟨rfl, rfl⟩
    have hv0 : vStar = 0 := by simpa using hstat_eq.symm
    simp [hv0] at hsum_one
  · rw [hstat_eq]; exact fun i ↦ (hmemStar.2.1 i trivial).1
  · rw [hstat_eq]
    exact dot_eq_zero_of_scale_max (scale := fun n ↦ lamk (ψ n) * (φ (ψ n) + 1 : ℝ))
      hx.1 hx_lim hv_lim fun n i ↦ by dsimp [vtk, vk]; ring
  · rw [dotProduct_comm]
    exact dot_eq_zero_of_scale_max (scale := fun n ↦ lamk (ψ n) * (φ (ψ n) + 1 : ℝ))
      hx.2 hg_lim hu_lim fun n j ↦ by dsimp [utk, uk]; ring

/-- `C¹` (`ContDiffAt ℝ 1`) specialization of the Fritz John necessary optimality theorem. -/
theorem exists_isOrthantFritzJohnMultiplier_of_isLocalMinOn_contDiffAt
    (hx : xStar ∈ orthantConstrainedSet g) (hmin : IsLocalMinOn f (orthantConstrainedSet g) xStar)
    (hf : ContDiffAt ℝ 1 f xStar) (hg : ContDiffAt ℝ 1 g xStar) :
    ∃ (lam : ℝ) (u : κ → ℝ), IsOrthantFritzJohnMultiplier (gradientVec (fderiv ℝ f xStar))
      (jacobianOfFDeriv (fderiv ℝ g xStar)) xStar (g xStar) lam u :=
  exists_isOrthantFritzJohnMultiplier_of_isLocalMinOn hx hmin
    (Filter.inter_mem (hf.eventually (by simp)) (hg.eventually (by simp)))
    (fun _ hxs ↦ hxs.1.differentiableAt_one.hasFDerivAt)
    (fun _ hxs ↦ (ContDiffAt.continuousAt_fderiv (n := 1) hxs.1 one_ne_zero).continuousWithinAt)
    (fun _ hxs ↦ hxs.2.differentiableAt_one.hasFDerivAt)
    (fun _ hxs ↦ (ContDiffAt.continuousAt_fderiv (n := 1) hxs.2 one_ne_zero).continuousWithinAt)

/-- **KKT necessary optimality theorem** on orthant-constrained feasible sets under MFCQ. -/
theorem exists_isOrthantKKTMultiplier_of_isLocalMinOn_of_mfcq
    {s : Set (ι → ℝ)} {f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)} {g' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (κ → ℝ))}
    (hx : xStar ∈ orthantConstrainedSet g)
    (hmin : IsLocalMinOn f (orthantConstrainedSet g) xStar) (hs : s ∈ 𝓝 xStar)
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hf' : ContinuousOn f' s)
    (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x) (hg' : ContinuousOn g' s)
    (hmfcq : SatisfiesOrthantMFCQ (jacobianOfFDeriv (g' xStar)) xStar (g xStar)) :
    ∃ u : κ → ℝ, IsOrthantKKTMultiplier (gradientVec (f' xStar))
      (jacobianOfFDeriv (g' xStar)) xStar (g xStar) u := by
  obtain ⟨lam, u, hFJ⟩ :=
    exists_isOrthantFritzJohnMultiplier_of_isLocalMinOn hx hmin hs hf hf' hg hg'
  exact ⟨lam⁻¹ • u, hFJ.toKKT_of_pos (hFJ.lam_pos_of_mfcq hx.1 hx.2 hmfcq)⟩

/-- `C¹` (`ContDiffAt ℝ 1`) specialization of the KKT necessary optimality theorem under MFCQ. -/
theorem exists_isOrthantKKTMultiplier_of_isLocalMinOn_contDiffAt_of_mfcq
    (hx : xStar ∈ orthantConstrainedSet g) (hmin : IsLocalMinOn f (orthantConstrainedSet g) xStar)
    (hf : ContDiffAt ℝ 1 f xStar) (hg : ContDiffAt ℝ 1 g xStar)
    (hmfcq : SatisfiesOrthantMFCQ (jacobianOfFDeriv (fderiv ℝ g xStar)) xStar (g xStar)) :
    ∃ u : κ → ℝ, IsOrthantKKTMultiplier (gradientVec (fderiv ℝ f xStar))
      (jacobianOfFDeriv (fderiv ℝ g xStar)) xStar (g xStar) u := by
  obtain ⟨lam, u, hFJ⟩ :=
    exists_isOrthantFritzJohnMultiplier_of_isLocalMinOn_contDiffAt hx hmin hf hg
  exact ⟨lam⁻¹ • u, hFJ.toKKT_of_pos (hFJ.lam_pos_of_mfcq hx.1 hx.2 hmfcq)⟩

end MainTheorems

end FritzJohnPenalty

/-! ### Self-dual complementarity inequalities and unconditional NCP recovery -/

section SelfDualRecovery

variable {ι : Type*} [Fintype ι]

/-- Fréchet derivative of `y ↦ y ⬝ᵥ g y` at `x`: gradient vector is
`g x + (jacobianOfFDeriv L)ᵀ *ᵥ x`. -/
theorem hasFDerivAt_dotProduct_self [DecidableEq ι]
    {g : (ι → ℝ) → (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {x : ι → ℝ} (hg : HasFDerivAt g L x) :
    HasFDerivAt (fun y ↦ y ⬝ᵥ g y) (dotProductCLM (g x + (jacobianOfFDeriv L)ᵀ *ᵥ x)) x := by
  let pI (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hsum : HasFDerivAt (fun y ↦ ∑ i : ι, y i * g y i)
      (∑ i : ι, (g x i • pI i + x i • ((pI i).comp L))) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((pI i).hasFDerivAt.mul ((pI i).hasFDerivAt.comp x hg)).congr_fderiv (add_comm _ _)
  have heq : (∑ i : ι, (g x i • pI i + x i • ((pI i).comp L))) =
      dotProductCLM (g x + (jacobianOfFDeriv L)ᵀ *ᵥ x) := by
    ext v
    have hL : ∀ i, L v i = (jacobianOfFDeriv L *ᵥ v) i := fun i ↦
      (congrFun (jacobianOfFDeriv_mulVec L v) i).symm
    simp only [pI, sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, dotProductCLM_apply, dotProduct,
      Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1; simp only [hL]
    change x ⬝ᵥ (jacobianOfFDeriv L *ᵥ v) = ((jacobianOfFDeriv L)ᵀ *ᵥ x) ⬝ᵥ v
    rw [mulVec_transpose, dotProduct_mulVec]
  simpa [dotProduct, heq] using hsum

/-- Gradient vector of `fderiv ℝ (fun y ↦ y ⬝ᵥ g y) x` equals
`g x + (jacobianOfFDeriv L)ᵀ *ᵥ x`. -/
theorem gradientVec_fderiv_dotProduct_self [DecidableEq ι]
    {g : (ι → ℝ) → (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {x : ι → ℝ} (hg : HasFDerivAt g L x) :
    gradientVec (fderiv ℝ (fun y ↦ y ⬝ᵥ g y) x) = g x + (jacobianOfFDeriv L)ᵀ *ᵥ x := by
  rw [(hasFDerivAt_dotProduct_self hg).fderiv, gradientVec_dotProductCLM]

private lemma selfDual_stationarity_expand (J : Matrix ι ι ℝ) (x gx u : ι → ℝ) (lam : ℝ) (i : ι) :
    (lam • (gx + Jᵀ *ᵥ x) - Jᵀ *ᵥ u) i = lam * gx i + (Jᵀ *ᵥ (lam • x - u)) i := by
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec_sub, mulVec_smul]; ring

section CottleInequalities

variable {J : Matrix ι ι ℝ} {x gx u : ι → ℝ} {lam : ℝ}

/-- Cottle self-dual inequality (first half, Fritz John):
`lam * x i * (Jᵀ *ᵥ (lam • x - u)) i ≤ 0`. -/
theorem IsOrthantFritzJohnMultiplier.selfDual_left_mul_nonpos
    (hFJ : IsOrthantFritzJohnMultiplier (gx + Jᵀ *ᵥ x) J x gx lam u)
    (hx : ∀ i, 0 ≤ x i) (hgx : ∀ i, 0 ≤ gx i) (i : ι) :
    lam * x i * (Jᵀ *ᵥ (lam • x - u)) i ≤ 0 := by
  have hcomp := hFJ.mul_stationarity_eq_zero hx i
  rw [selfDual_stationarity_expand] at hcomp
  have hnn : 0 ≤ lam ^ 2 * (x i * gx i) := mul_nonneg (sq_nonneg lam) (mul_nonneg (hx i) (hgx i))
  linarith [congrArg (fun t ↦ lam * t) hcomp]

/-- Cottle self-dual inequality (second half, Fritz John):
`-u i * (Jᵀ *ᵥ (lam • x - u)) i ≤ 0`. -/
theorem IsOrthantFritzJohnMultiplier.selfDual_right_mul_nonpos
    (hFJ : IsOrthantFritzJohnMultiplier (gx + Jᵀ *ᵥ x) J x gx lam u)
    (hgx : ∀ i, 0 ≤ gx i) (i : ι) : -u i * (Jᵀ *ᵥ (lam • x - u)) i ≤ 0 := by
  have hstat := hFJ.2.2.2.1 i; rw [selfDual_stationarity_expand] at hstat
  have hmul : 0 ≤ u i * (lam * gx i + (Jᵀ *ᵥ (lam • x - u)) i) := mul_nonneg (hFJ.2.1 i) hstat
  rw [mul_add, mul_left_comm (u i) lam (gx i), hFJ.u_mul_gx_eq_zero hgx i, mul_zero,
    zero_add] at hmul
  linarith

/-- Cottle self-dual componentwise inequality (Fritz John):
`(lam • x - u) i * (Jᵀ *ᵥ (lam • x - u)) i ≤ 0`. -/
theorem IsOrthantFritzJohnMultiplier.selfDual_componentwise_nonpos
    (hFJ : IsOrthantFritzJohnMultiplier (gx + Jᵀ *ᵥ x) J x gx lam u)
    (hx : ∀ i, 0 ≤ x i) (hgx : ∀ i, 0 ≤ gx i) (i : ι) :
    (lam • x - u) i * (Jᵀ *ᵥ (lam • x - u)) i ≤ 0 := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hFJ.selfDual_left_mul_nonpos hx hgx i, hFJ.selfDual_right_mul_nonpos hgx i]

/-- Cottle self-dual dot-product inequality (Fritz John):
`(lam • x - u) ⬝ᵥ (Jᵀ *ᵥ (lam • x - u)) ≤ 0`. -/
theorem IsOrthantFritzJohnMultiplier.selfDual_dotProduct_nonpos
    (hFJ : IsOrthantFritzJohnMultiplier (gx + Jᵀ *ᵥ x) J x gx lam u)
    (hx : ∀ i, 0 ≤ x i) (hgx : ∀ i, 0 ≤ gx i) :
    (lam • x - u) ⬝ᵥ (Jᵀ *ᵥ (lam • x - u)) ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ hFJ.selfDual_componentwise_nonpos hx hgx i

/-- Cottle self-dual inequality (first half, KKT specialization `lam = 1`). -/
theorem IsOrthantKKTMultiplier.selfDual_left_mul_nonpos
    (hKKT : IsOrthantKKTMultiplier (gx + Jᵀ *ᵥ x) J x gx u)
    (hx : ∀ i, 0 ≤ x i) (hgx : ∀ i, 0 ≤ gx i) (i : ι) : x i * (Jᵀ *ᵥ (x - u)) i ≤ 0 := by
  simpa using hKKT.toFritzJohn.selfDual_left_mul_nonpos hx hgx i

/-- Cottle self-dual inequality (second half, KKT specialization `lam = 1`). -/
theorem IsOrthantKKTMultiplier.selfDual_right_mul_nonpos
    (hKKT : IsOrthantKKTMultiplier (gx + Jᵀ *ᵥ x) J x gx u)
    (hgx : ∀ i, 0 ≤ gx i) (i : ι) : -u i * (Jᵀ *ᵥ (x - u)) i ≤ 0 := by
  simpa using hKKT.toFritzJohn.selfDual_right_mul_nonpos hgx i

/-- Cottle self-dual componentwise inequality (KKT specialization `lam = 1`). -/
theorem IsOrthantKKTMultiplier.selfDual_componentwise_nonpos
    (hKKT : IsOrthantKKTMultiplier (gx + Jᵀ *ᵥ x) J x gx u)
    (hx : ∀ i, 0 ≤ x i) (hgx : ∀ i, 0 ≤ gx i) (i : ι) : (x - u) i * (Jᵀ *ᵥ (x - u)) i ≤ 0 := by
  simpa using hKKT.toFritzJohn.selfDual_componentwise_nonpos hx hgx i

/-- Cottle self-dual dot-product inequality (KKT specialization `lam = 1`). -/
theorem IsOrthantKKTMultiplier.selfDual_dotProduct_nonpos
    (hKKT : IsOrthantKKTMultiplier (gx + Jᵀ *ᵥ x) J x gx u)
    (hx : ∀ i, 0 ≤ x i) (hgx : ∀ i, 0 ≤ gx i) : (x - u) ⬝ᵥ (Jᵀ *ᵥ (x - u)) ≤ 0 := by
  simpa using hKKT.toFritzJohn.selfDual_dotProduct_nonpos hx hgx

end CottleInequalities

variable {g : (ι → ℝ) → (ι → ℝ)}

/-- **Unconditional NCP recovery from Fritz John stationarity under a P-matrix Jacobian**
(no constraint qualification required): Fiedler–Pták on `Jᵀ` forces `u = lam • x`, `0 < lam`,
and `x ⬝ᵥ g x = 0`, hence `IsNCPSolution g x`. -/
theorem isNCPSolution_of_fritzJohn_of_isPMatrix [DecidableEq ι]
    {J : Matrix ι ι ℝ} {x u : ι → ℝ} {lam : ℝ}
    (hx : x ∈ orthantConstrainedSet g) (hJ : J.IsPMatrix)
    (hFJ : IsOrthantFritzJohnMultiplier (g x + Jᵀ *ᵥ x) J x (g x) lam u) :
    IsNCPSolution g x := by
  have hzero : lam • x - u = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := hJ.transpose.exists_mul_mulVec_pos hne
    linarith [hFJ.selfDual_componentwise_nonpos hx.1 hx.2 i]
  have hu_eq : u = lam • x := (sub_eq_zero.mp hzero).symm
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hFJ.2.2.1.elim (· h0) (· (by simp [hu_eq, h0]))
  have hdot : lam * (x ⬝ᵥ g x) = 0 := by
    simpa [hu_eq, smul_dotProduct, smul_eq_mul] using hFJ.2.2.2.2.2
  rw [isNCPSolution_iff_dotProduct_eq_zero]
  exact ⟨hx.1, hx.2, (mul_eq_zero.mp hdot).resolve_left hlam_ne⟩

/-- Unconditional NCP recovery from Fritz John stationarity under a positive-definite Jacobian. -/
theorem isNCPSolution_of_fritzJohn_of_posDef {J : Matrix ι ι ℝ} {x u : ι → ℝ} {lam : ℝ}
    (hx : x ∈ orthantConstrainedSet g) (hJ : J.PosDef)
    (hFJ : IsOrthantFritzJohnMultiplier (g x + Jᵀ *ᵥ x) J x (g x) lam u) :
    IsNCPSolution g x := by
  classical exact isNCPSolution_of_fritzJohn_of_isPMatrix hx (Matrix.isPMatrix_of_posDef hJ) hFJ

/-- Unconditional NCP recovery from KKT stationarity under a P-matrix Jacobian. -/
theorem isNCPSolution_of_kkt_of_isPMatrix [DecidableEq ι] {J : Matrix ι ι ℝ} {x u : ι → ℝ}
    (hx : x ∈ orthantConstrainedSet g) (hJ : J.IsPMatrix)
    (hKKT : IsOrthantKKTMultiplier (g x + Jᵀ *ᵥ x) J x (g x) u) : IsNCPSolution g x :=
  isNCPSolution_of_fritzJohn_of_isPMatrix hx hJ hKKT.toFritzJohn

section LocalMinRecovery

variable [DecidableEq ι] {xStar : ι → ℝ}

/-- **Unconditional NCP recovery at local minima of `y ↦ y ⬝ᵥ g y` (`HasFDerivAt` form)**. -/
theorem isNCPSolution_of_isLocalMinOn_dotProduct_of_isPMatrix
    {s : Set (ι → ℝ)} {g' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ))}
    (hx : xStar ∈ orthantConstrainedSet g)
    (hmin : IsLocalMinOn (fun y ↦ y ⬝ᵥ g y) (orthantConstrainedSet g) xStar) (hs : s ∈ 𝓝 xStar)
    (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x) (hg' : ContinuousOn g' s)
    (hJ : (jacobianOfFDeriv (g' xStar)).IsPMatrix) : IsNCPSolution g xStar := by
  let f' (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ := dotProductCLM (g x + (jacobianOfFDeriv (g' x))ᵀ *ᵥ x)
  have hg_cont : ContinuousOn g s := fun x hxs ↦ (hg x hxs).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' s :=
    continuous_dotProductCLM.comp_continuousOn (hg_cont.add (continuousOn_pi.mpr fun i ↦
      continuousOn_finsetSum _ fun j _ ↦
        (((continuous_apply i).comp ((continuous_apply j).comp
          continuous_jacobianOfFDeriv)).comp_continuousOn hg').mul
          (continuous_apply j).continuousOn))
  obtain ⟨lam, u, hFJ⟩ := exists_isOrthantFritzJohnMultiplier_of_isLocalMinOn
    (f' := f') hx hmin hs (fun x hxs ↦ hasFDerivAt_dotProduct_self (hg x hxs)) hf'_cont hg hg'
  rw [show gradientVec (f' xStar) = g xStar + (jacobianOfFDeriv (g' xStar))ᵀ *ᵥ xStar by
    simp [f']] at hFJ
  exact isNCPSolution_of_fritzJohn_of_isPMatrix hx hJ hFJ

/-- `ContDiffAt ℝ 1` specialization of unconditional NCP recovery under a P-matrix Jacobian. -/
theorem isNCPSolution_of_isLocalMinOn_dotProduct_contDiffAt_of_isPMatrix
    (hx : xStar ∈ orthantConstrainedSet g)
    (hmin : IsLocalMinOn (fun y ↦ y ⬝ᵥ g y) (orthantConstrainedSet g) xStar)
    (hg : ContDiffAt ℝ 1 g xStar) (hJ : (jacobianOfFDeriv (fderiv ℝ g xStar)).IsPMatrix) :
    IsNCPSolution g xStar :=
  isNCPSolution_of_isLocalMinOn_dotProduct_of_isPMatrix hx hmin (hg.eventually (by simp))
    (fun _ hxs ↦ hxs.differentiableAt_one.hasFDerivAt)
    (fun _ hxs ↦ (ContDiffAt.continuousAt_fderiv (n := 1) hxs one_ne_zero).continuousWithinAt) hJ

/-- Unconditional NCP recovery at local minima of `y ↦ y ⬝ᵥ g y` under a positive-definite
Jacobian (`HasFDerivAt` form). -/
theorem isNCPSolution_of_isLocalMinOn_dotProduct_of_posDef
    {s : Set (ι → ℝ)} {g' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ))}
    (hx : xStar ∈ orthantConstrainedSet g)
    (hmin : IsLocalMinOn (fun y ↦ y ⬝ᵥ g y) (orthantConstrainedSet g) xStar) (hs : s ∈ 𝓝 xStar)
    (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x) (hg' : ContinuousOn g' s)
    (hJ : (jacobianOfFDeriv (g' xStar)).PosDef) : IsNCPSolution g xStar :=
  isNCPSolution_of_isLocalMinOn_dotProduct_of_isPMatrix hx hmin hs hg hg'
    (Matrix.isPMatrix_of_posDef hJ)

/-- `ContDiffAt ℝ 1` specialization of unconditional NCP recovery under a positive-definite
Jacobian. -/
theorem isNCPSolution_of_isLocalMinOn_dotProduct_contDiffAt_of_posDef
    (hx : xStar ∈ orthantConstrainedSet g)
    (hmin : IsLocalMinOn (fun y ↦ y ⬝ᵥ g y) (orthantConstrainedSet g) xStar)
    (hg : ContDiffAt ℝ 1 g xStar) (hJ : (jacobianOfFDeriv (fderiv ℝ g xStar)).PosDef) :
    IsNCPSolution g xStar :=
  isNCPSolution_of_isLocalMinOn_dotProduct_contDiffAt_of_isPMatrix hx hmin hg
    (Matrix.isPMatrix_of_posDef hJ)

end LocalMinRecovery

end SelfDualRecovery

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 2` positive and negative membership witness for `orthantConstrainedSet`. -/
theorem exists_mem_and_not_mem_orthantConstrainedSet_fin_two :
    ∃ (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x₁ x₂ : Fin 2 → ℝ),
      x₁ ∈ orthantConstrainedSet g ∧ x₂ ∉ orthantConstrainedSet g :=
  ⟨fun x ↦ ![x 0 - 1, x 1], ![1, 0], ![0, 0],
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by fin_cases j <;> norm_num⟩,
    fun h ↦ by have h0 := h.2 0; norm_num at h0⟩

/-- Concrete `Fin 2` positive witness for `IsOrthantKKTMultiplier` and
`IsOrthantFritzJohnMultiplier` (`lam = 1`) featuring both active and inactive coordinates. -/
theorem exists_isOrthantKKTMultiplier_and_fritzJohn_fin_two :
    ∃ (gradF x gx u : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ),
      IsOrthantKKTMultiplier gradF J x gx u ∧ IsOrthantFritzJohnMultiplier gradF J x gx 1 u := by
  let gradF : Fin 2 → ℝ := ![1, 3]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1]]
  let x : Fin 2 → ℝ := ![1, 0]; let gx : Fin 2 → ℝ := ![0, 2]; let u : Fin 2 → ℝ := ![1, 0]
  have hJu : Jᵀ *ᵥ u = ![1, 0] := by
    ext i; fin_cases i <;> simp [J, u, mulVec, dotProduct, Fin.sum_univ_two]
  have hkkt : IsOrthantKKTMultiplier gradF J x gx u := by
    rw [isOrthantKKTMultiplier_iff, hJu]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [u], fun i ↦ by fin_cases i <;> norm_num [gradF],
      by simp [dotProduct, Fin.sum_univ_two, x, gradF],
      by simp [dotProduct, Fin.sum_univ_two, u, gx]⟩
  exact ⟨gradF, x, gx, u, J, hkkt, hkkt.toFritzJohn⟩

/-- Concrete `Fin 2` negative witness where neither a Fritz John multiplier nor a KKT multiplier
exists (interior feasible point with strictly negative gradient). -/
theorem exists_not_isOrthantFritzJohnMultiplier_and_kkt_fin_two :
    ∃ (gradF x gx : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ lam u, ¬ IsOrthantFritzJohnMultiplier gradF J x gx lam u) ∧
      (∀ u, ¬ IsOrthantKKTMultiplier gradF J x gx u) := by
  let gradF : Fin 2 → ℝ := ![-1, -1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1]]
  let x : Fin 2 → ℝ := ![1, 1]; let gx : Fin 2 → ℝ := ![1, 1]
  have hnoFJ : ∀ lam u, ¬ IsOrthantFritzJohnMultiplier gradF J x gx lam u := fun lam u hFJ ↦ by
    have hu0 : u = 0 := by
      ext j
      have hug := hFJ.u_mul_gx_eq_zero (fun k ↦ by fin_cases k <;> norm_num [gx]) j
      fin_cases j <;> norm_num [gx] at hug <;> exact hug
    have hlam_pos : 0 < lam :=
      lt_of_le_of_ne hFJ.1 (Ne.symm (hFJ.2.2.1.resolve_right (by simp [hu0])))
    have hst := hFJ.2.2.2.1 0
    simp only [hu0, mulVec_zero, sub_zero, Pi.smul_apply, smul_eq_mul, gradF,
      Matrix.cons_val_zero] at hst
    linarith
  exact ⟨gradF, x, gx, J, hnoFJ, fun u hkkt ↦ hnoFJ 1 u hkkt.toFritzJohn⟩

/-- Concrete `Fin 2` positive witness for `SatisfiesOrthantMFCQ` with simultaneously active primal
variable `x 0 = 0` and active inequality constraint `gx 0 = 0`. -/
theorem exists_satisfiesOrthantMFCQ_active_fin_two :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (x gx : Fin 2 → ℝ),
      x 0 = 0 ∧ gx 0 = 0 ∧ SatisfiesOrthantMFCQ J x gx := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1]]
  refine ⟨J, ![0, 1], ![0, 1], rfl, rfl, ![1, 0], ?_, ?_⟩
  · intro i hi; fin_cases i <;> [norm_num; norm_num at hi]
  · intro j hj; fin_cases j <;> [simp [J, mulVec, dotProduct, Fin.sum_univ_two]; norm_num at hj]

/-- Concrete `Fin 2` degenerate non-MFCQ witness: at `x = ![0, 1]`, `gx = ![0, 1]`,
`J = Matrix.of ![![-1, 0], ![0, 0]]`, and `gradF = ![0, -1]`, MFCQ fails, Fritz John holds with
`lam = 0` and `u = ![1, 0]`, yet NO KKT multiplier exists. -/
theorem exists_fritzJohn_zero_not_mfcq_not_kkt_fin_two :
    ∃ (gradF x gx u : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ SatisfiesOrthantMFCQ J x gx ∧ IsOrthantFritzJohnMultiplier gradF J x gx 0 u ∧
      (∀ v, ¬ IsOrthantKKTMultiplier gradF J x gx v) := by
  let gradF : Fin 2 → ℝ := ![0, -1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 0]]
  let x : Fin 2 → ℝ := ![0, 1]; let gx : Fin 2 → ℝ := ![0, 1]; let u : Fin 2 → ℝ := ![1, 0]
  have hnotMFCQ : ¬ SatisfiesOrthantMFCQ J x gx := fun ⟨d, hdx, hdg⟩ ↦ by
    have hd0 : 0 < d 0 := hdx 0 rfl
    have hJd0 : 0 < (J *ᵥ d) 0 := hdg 0 rfl
    simp [J, mulVec, dotProduct, Fin.sum_univ_two] at hJd0; linarith
  have hJu : Jᵀ *ᵥ u = ![-1, 0] := by
    ext i; fin_cases i <;> simp [J, u, mulVec, dotProduct, Fin.sum_univ_two]
  have hFJ : IsOrthantFritzJohnMultiplier gradF J x gx 0 u := by
    rw [isOrthantFritzJohnMultiplier_iff, zero_smul, zero_sub, hJu]
    refine ⟨le_rfl, fun j ↦ by fin_cases j <;> norm_num [u],
      Or.inr (fun h0 ↦ by have := congrFun h0 0; norm_num [u] at this),
      fun i ↦ by fin_cases i <;> norm_num,
      by simp [dotProduct, Fin.sum_univ_two, x], by simp [dotProduct, Fin.sum_univ_two, u, gx]⟩
  have hnoKKT : ∀ v, ¬ IsOrthantKKTMultiplier gradF J x gx v := fun v hv ↦ by
    have hst := hv.2.1 1; simp [J, gradF, mulVec, dotProduct, Fin.sum_univ_two] at hst
    norm_num at hst
  exact ⟨gradF, x, gx, u, J, hnotMFCQ, hFJ, hnoKKT⟩

end Witnesses

end Complementarity

