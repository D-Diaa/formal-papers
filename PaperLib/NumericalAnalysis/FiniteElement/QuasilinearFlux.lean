module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Strong Monotonicity, Zarantonello Contraction, and Scalar Quasilinear Fluxes

Domain-agnostic theory for strongly monotone Lipschitz operators on real Hilbert spaces, scalar
quasilinear radial fluxes and Bregman energy potentials on $H^1_0(\Omega)$, and algebraic adaptive
finite element estimator quasi-monotonicity:

1. **Abstract Hilbert-space Zarantonello contraction and nonlinear Céa**:
   `FiniteElement.IsStronglyMonotoneLipschitzOp`, `FiniteElement.zarantonelloFactor`,
   `FiniteElement.zarantonelloMap`, `FiniteElement.existsUnique_subspace_weak_solution`,
   `FiniteElement.zarantonelloSolution`, and `FiniteElement.norm_zarantonelloSolution_top_sub_le`.
2. **Scalar quasilinear radial flux, Bregman potential, and $H^1_0(\Omega)$ quasi-orthogonality**:
   `FiniteElement.IsScalarQuasilinearCoeff`, `FiniteElement.radialQuasilinearFlux`,
   `FiniteElement.radialQuasilinearPotential`, `FiniteElement.H10DirichletSpace`,
   `FiniteElement.quasilinearWeakOp`, `FiniteElement.quasilinearEnergy`, energy minimization,
   monotone-subspace square-sum quasi-orthogonality, and logarithmic benchmark witnesses.
3. **Abstract estimator quasi-monotonicity**:
   `FiniteElement.estimator_quasi_monotone_drel`, `FiniteElement.estimator_quasi_monotone_rel`, and
   `FiniteElement.estimator_quasi_monotone_min`.

## Main declarations

* `FiniteElement.IsStronglyMonotoneLipschitzOp`, `FiniteElement.isStronglyMonotoneLipschitzOp_def`,
  `FiniteElement.isStronglyMonotoneLipschitzOp_iff`,
  `FiniteElement.isStronglyMonotoneLipschitzOp_of_coercive_bilin`,
  `FiniteElement.zarantonelloFactor`, `FiniteElement.zarantonelloFactor_nonneg`,
  `FiniteElement.zarantonelloFactor_lt_one`, `FiniteElement.zarantonelloFactor_pos`,
  `FiniteElement.zarantonelloMap`, `FiniteElement.inner_zarantonelloMap`,
  `FiniteElement.norm_zarantonelloMap_sub_le`, `FiniteElement.contractingWith_zarantonelloMap`,
  `FiniteElement.existsUnique_subspace_weak_solution`, `FiniteElement.zarantonelloSolution`,
  `FiniteElement.zarantonelloSolution_spec`, `FiniteElement.zarantonelloMap_zarantonelloSolution`,
  `FiniteElement.norm_zarantonelloSolution_sub_zarantonelloMap_le`,
  `FiniteElement.norm_zarantonelloSolution_top_sub_le`.
* `FiniteElement.IsScalarQuasilinearCoeff`, `FiniteElement.isScalarQuasilinearCoeff_def`,
  `FiniteElement.isScalarQuasilinearCoeff_iff`,
  `FiniteElement.IsScalarQuasilinearCoeff.le_div_three`,
  `FiniteElement.IsScalarQuasilinearCoeff.lt`,
  `FiniteElement.IsScalarQuasilinearCoeff.bounds_of_nonneg`, `FiniteElement.radialQuasilinearFlux`,
  `FiniteElement.radialQuasilinearPotential`,
  `FiniteElement.IsScalarQuasilinearCoeff.mul_norm_sq_le_inner_radialQuasilinearFlux_sub`,
  `FiniteElement.IsScalarQuasilinearCoeff.norm_radialQuasilinearFlux_sub_le`,
  `FiniteElement.IsScalarQuasilinearCoeff.radialQuasilinearPotential_nonneg`,
  `FiniteElement.IsScalarQuasilinearCoeff.radialQuasilinearPotential_le`,
  `FiniteElement.IsScalarQuasilinearCoeff.bregman_radialQuasilinearPotential_lower`,
  `FiniteElement.IsScalarQuasilinearCoeff.bregman_radialQuasilinearPotential_upper`.
* `FiniteElement.H10DirichletSpace`, `FiniteElement.H10DirichletSpace.toW1p0Equiv`,
  `FiniteElement.H10DirichletSpace.inner_eq_setIntegral`,
  `FiniteElement.H10DirichletSpace.norm_eq_norm_gradient`, `FiniteElement.quasilinearWeakOp`,
  `FiniteElement.IsScalarQuasilinearCoeff.isStronglyMonotoneLipschitzOp_quasilinearWeakOp`,
  `FiniteElement.quasilinearEnergy`,
  `FiniteElement.IsScalarQuasilinearCoeff.quasilinearEnergy_sub_lower`,
  `FiniteElement.IsScalarQuasilinearCoeff.quasilinearEnergy_sub_upper`,
  `FiniteElement.IsScalarQuasilinearCoeff.summable_norm_sq_zarantonelloSolution_sub`,
  `FiniteElement.IsScalarQuasilinearCoeff.tsum_norm_sq_zarantonelloSolution_sub_le`,
  `FiniteElement.IsScalarQuasilinearCoeff.sum_range_norm_sq_zarantonelloSolution_sub_le`.
* `FiniteElement.benchmarkLogNonlinearity`, `FiniteElement.contDiffOn_benchmarkLogNonlinearity`,
  `FiniteElement.exists_isScalarQuasilinearCoeff_benchmarkLogNonlinearity`,
  `FiniteElement.isScalarQuasilinearCoeff_const_one`,
  `FiniteElement.not_isScalarQuasilinearCoeff_const_neg_one`.
* `FiniteElement.estimator_quasi_monotone_drel`, `FiniteElement.estimator_quasi_monotone_rel`,
  `FiniteElement.estimator_quasi_monotone_min`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal RealInnerProductSpace Topology

namespace FiniteElement

/-! ### 1. Abstract Hilbert-Space Zarantonello Contraction and Nonlinear Céa -/

section ZarantonelloBasic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A nonlinear operator `𝒜 : V → StrongDual ℝ V` is `α`-strongly monotone and `L`-Lipschitz
continuous with `0 < α ≤ L` if `α * ‖u - v‖ ^ 2 ≤ (𝒜 u - 𝒜 v) (u - v)` and
`|(𝒜 u - 𝒜 v) w| ≤ L * ‖u - v‖ * ‖w‖` for all `u, v, w : V`. -/
class IsStronglyMonotoneLipschitzOp (𝒜 : V → StrongDual ℝ V) (α L : ℝ) : Prop where
  /-- Positivity of the strong monotonicity modulus `α`. -/
  alpha_pos : 0 < α
  /-- Dominance of the Lipschitz modulus `L` over `α`. -/
  alpha_le_L : α ≤ L
  /-- Strong monotonicity: `α * ‖u - v‖ ^ 2 ≤ (𝒜 u - 𝒜 v) (u - v)`. -/
  strongly_monotone : ∀ u v : V, α * ‖u - v‖ ^ 2 ≤ (𝒜 u - 𝒜 v) (u - v)
  /-- Lipschitz continuity in the dual norm: `|(𝒜 u - 𝒜 v) w| ≤ L * ‖u - v‖ * ‖w‖`. -/
  lipschitz : ∀ u v w : V, |(𝒜 u - 𝒜 v) w| ≤ L * ‖u - v‖ * ‖w‖

theorem isStronglyMonotoneLipschitzOp_def (𝒜 : V → StrongDual ℝ V) (α L : ℝ) :
    IsStronglyMonotoneLipschitzOp 𝒜 α L ↔
      0 < α ∧ α ≤ L ∧
        (∀ u v : V, α * ‖u - v‖ ^ 2 ≤ (𝒜 u - 𝒜 v) (u - v)) ∧
        (∀ u v w : V, |(𝒜 u - 𝒜 v) w| ≤ L * ‖u - v‖ * ‖w‖) :=
  ⟨fun h ↦ ⟨h.alpha_pos, h.alpha_le_L, h.strongly_monotone, h.lipschitz⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[simp, grind =]
theorem isStronglyMonotoneLipschitzOp_iff {𝒜 : V → StrongDual ℝ V} {α L : ℝ} :
    IsStronglyMonotoneLipschitzOp 𝒜 α L ↔
      0 < α ∧ α ≤ L ∧
        (∀ u v : V, α * ‖u - v‖ ^ 2 ≤ (𝒜 u - 𝒜 v) (u - v)) ∧
        (∀ u v w : V, |(𝒜 u - 𝒜 v) w| ≤ L * ‖u - v‖ * ‖w‖) :=
  isStronglyMonotoneLipschitzOp_def 𝒜 α L

/-- A coercive bounded bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` induces an
`IsStronglyMonotoneLipschitzOp` operator `u ↦ B u`. -/
theorem isStronglyMonotoneLipschitzOp_of_coercive_bilin (B : V →L[ℝ] V →L[ℝ] ℝ)
    {α L : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hbdd : ∀ u w : V, |B u w| ≤ L * ‖u‖ * ‖w‖) (hαL : α ≤ L) :
    IsStronglyMonotoneLipschitzOp (fun u : V ↦ B u) α L where
  alpha_pos := hα
  alpha_le_L := hαL
  strongly_monotone u v := by simpa only [sub_apply, ← map_sub] using hcoer (u - v)
  lipschitz u v w := by simpa only [sub_apply, ← map_sub] using hbdd (u - v) w

/-- Symmetric Zarantonello contraction factor `(1 - δ * (2 * α - δ * L ^ 2))^(1/2)`. -/
def zarantonelloFactor (α L δ : ℝ) : ℝ := Real.sqrt (1 - δ * (2 * α - δ * L ^ 2))

theorem zarantonelloFactor_def (α L δ : ℝ) :
    zarantonelloFactor α L δ = Real.sqrt (1 - δ * (2 * α - δ * L ^ 2)) := rfl

private lemma zarantonelloRadicand_eq {α L δ : ℝ} :
    1 - δ * (2 * α - δ * L ^ 2) = (1 - δ * α) ^ 2 + δ ^ 2 * (L ^ 2 - α ^ 2) := by ring

private lemma zarantonelloRadicand_nonneg {α L : ℝ} (hα : 0 < α) (hαL : α ≤ L) (δ : ℝ) :
    0 ≤ 1 - δ * (2 * α - δ * L ^ 2) := by
  rw [zarantonelloRadicand_eq]
  have hsq : α ^ 2 ≤ L ^ 2 := by nlinarith
  nlinarith [sq_nonneg (1 - δ * α), sq_nonneg δ]

/-- Nonnegativity of `zarantonelloFactor α L δ` for any `α, L, δ : ℝ`. -/
theorem zarantonelloFactor_nonneg (α L δ : ℝ) :
    0 ≤ zarantonelloFactor α L δ := Real.sqrt_nonneg _

/-- Strict contraction bound `zarantonelloFactor α L δ < 1` for `0 < δ < 2 * α / L ^ 2`. -/
theorem zarantonelloFactor_lt_one {α L δ : ℝ} (hα : 0 < α) (hαL : α ≤ L)
    (hδ0 : 0 < δ) (hδ_top : δ < 2 * α / L ^ 2) : zarantonelloFactor α L δ < 1 := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos (hα.trans_le hαL)
  have hpos : 0 < 2 * α - δ * L ^ 2 := by linarith [(lt_div_iff₀ hL2).mp hδ_top]
  rw [zarantonelloFactor_def, Real.sqrt_lt' one_pos]; nlinarith

/-- Positivity `0 < zarantonelloFactor α L δ` when `α < L` or `δ * α ≠ 1` (given `0 < α ≤ L`). -/
theorem zarantonelloFactor_pos {α L δ : ℝ} (hα : 0 < α) (hαL : α ≤ L)
    (h : α < L ∨ δ * α ≠ 1) : 0 < zarantonelloFactor α L δ := by
  rw [zarantonelloFactor_def, Real.sqrt_pos, zarantonelloRadicand_eq]
  rcases h with hlt | hne
  · by_cases hδ : δ = 0
    · simp [hδ]
    · have hdiff : 0 < L ^ 2 - α ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - δ * α), mul_pos (sq_pos_of_ne_zero hδ) hdiff]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm), sq_nonneg δ,
      show 0 ≤ L ^ 2 - α ^ 2 by nlinarith]

/-- The Hilbert-space Zarantonello iteration map `Φ_W(δ; ·) : W → W` characterized by
`⟪zarantonelloMap W 𝒜 F δ u, w⟫ = ⟪u, w⟫ + δ * (F w.1 - 𝒜 u.1 w.1)` for all `w : W`. -/
def zarantonelloMap (W : Submodule ℝ V) [CompleteSpace W] (𝒜 : V → StrongDual ℝ V)
    (F : StrongDual ℝ V) (δ : ℝ) (u : W) : W :=
  (InnerProductSpace.toDual ℝ W).symm
    (InnerProductSpace.toDual ℝ W u + δ • (F.comp W.subtypeL - (𝒜 u.1).comp W.subtypeL))

theorem zarantonelloMap_def (W : Submodule ℝ V) [CompleteSpace W] (𝒜 : V → StrongDual ℝ V)
    (F : StrongDual ℝ V) (δ : ℝ) (u : W) :
    zarantonelloMap W 𝒜 F δ u =
      (InnerProductSpace.toDual ℝ W).symm
        (InnerProductSpace.toDual ℝ W u + δ • (F.comp W.subtypeL - (𝒜 u.1).comp W.subtypeL)) := rfl

theorem inner_zarantonelloMap (W : Submodule ℝ V) [CompleteSpace W] (𝒜 : V → StrongDual ℝ V)
    (F : StrongDual ℝ V) (δ : ℝ) (u w : W) :
    ⟪zarantonelloMap W 𝒜 F δ u, w⟫ = ⟪u, w⟫ + δ * (F w.1 - 𝒜 u.1 w.1) := by
  rw [zarantonelloMap_def, InnerProductSpace.toDual_symm_apply]; simp [smul_eq_mul]

/-- Quantitative contraction estimate for `FiniteElement.zarantonelloMap`: for `δ ≥ 0`,
`‖Φ_W(δ; u₁) - Φ_W(δ; u₂)‖ ≤ zarantonelloFactor α L δ * ‖u₁ - u₂‖`. -/
theorem norm_zarantonelloMap_sub_le (W : Submodule ℝ V) [CompleteSpace W]
    {𝒜 : V → StrongDual ℝ V} {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) {δ : ℝ} (hδ : 0 ≤ δ) (u₁ u₂ : W) :
    ‖zarantonelloMap W 𝒜 F δ u₁ - zarantonelloMap W 𝒜 F δ u₂‖ ≤
      zarantonelloFactor α L δ * ‖u₁ - u₂‖ := by
  set z : W := zarantonelloMap W 𝒜 F δ u₁ - zarantonelloMap W 𝒜 F δ u₂
  set e : W := u₁ - u₂
  let r : StrongDual ℝ W := (𝒜 u₁.1 - 𝒜 u₂.1).comp W.subtypeL
  let rVec : W := (InnerProductSpace.toDual ℝ W).symm r
  have hz_eq : z = e - δ • rVec := by
    apply ext_inner_right ℝ; intro w
    have hr : ⟪rVec, w⟫ = 𝒜 u₁.1 w.1 - 𝒜 u₂.1 w.1 := by
      rw [InnerProductSpace.toDual_symm_apply]; simp [r]
    rw [inner_sub_left, inner_zarantonelloMap, inner_zarantonelloMap, inner_sub_left,
      inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hr]; ring
  have he_norm : ‖e‖ = ‖u₁.1 - u₂.1‖ := rfl
  have hmono : α * ‖e‖ ^ 2 ≤ ⟪rVec, e⟫ := by
    have hr_e : ⟪rVec, e⟫ = (𝒜 u₁.1 - 𝒜 u₂.1) (u₁.1 - u₂.1) := by
      rw [InnerProductSpace.toDual_symm_apply]; rfl
    rw [hr_e, he_norm]; exact h𝒜.strongly_monotone u₁.1 u₂.1
  have hr_norm : ‖rVec‖ ≤ L * ‖e‖ := by
    rw [show ‖rVec‖ = ‖r‖ from (InnerProductSpace.toDual ℝ W).symm.norm_map r]
    refine ContinuousLinearMap.opNorm_le_bound r
      (mul_nonneg (h𝒜.alpha_pos.le.trans h𝒜.alpha_le_L) (norm_nonneg e)) fun w ↦ ?_
    have hw_norm : ‖w.1‖ = ‖w‖ := rfl
    simpa only [r, Real.norm_eq_abs, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      he_norm, hw_norm] using h𝒜.lipschitz u₁.1 u₂.1 w.1
  have hz_sq : ‖z‖ ^ 2 ≤ (1 - δ * (2 * α - δ * L ^ 2)) * ‖e‖ ^ 2 := by
    rw [hz_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hδ]
    have h2 : 2 * δ * (α * ‖e‖ ^ 2) ≤ 2 * ⟪e, δ • rVec⟫ := by
      rw [inner_smul_right, real_inner_comm]; nlinarith
    have hr2 : ‖rVec‖ ^ 2 ≤ (L * ‖e‖) ^ 2 := by nlinarith [norm_nonneg rVec]
    have h3 : (δ * ‖rVec‖) ^ 2 ≤ δ ^ 2 * L ^ 2 * ‖e‖ ^ 2 := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hr2 (sq_nonneg δ)).trans_eq (by ring)
    nlinarith
  have hrhs_sq : (zarantonelloFactor α L δ * ‖e‖) ^ 2 =
      (1 - δ * (2 * α - δ * L ^ 2)) * ‖e‖ ^ 2 := by
    rw [mul_pow, zarantonelloFactor_def,
      Real.sq_sqrt (zarantonelloRadicand_nonneg h𝒜.alpha_pos h𝒜.alpha_le_L δ)]
  rw [← sq_le_sq₀ (norm_nonneg z) (mul_nonneg (zarantonelloFactor_nonneg α L δ) (norm_nonneg e)),
    hrhs_sq]
  exact hz_sq

/-- `zarantonelloMap W 𝒜 F δ` is a `ContractingWith` map whenever `0 < δ < 2 * α / L ^ 2`. -/
theorem contractingWith_zarantonelloMap (W : Submodule ℝ V) [CompleteSpace W]
    {𝒜 : V → StrongDual ℝ V} {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) {δ : ℝ} (hδ0 : 0 < δ) (hδ_top : δ < 2 * α / L ^ 2) :
    ContractingWith ⟨zarantonelloFactor α L δ, zarantonelloFactor_nonneg α L δ⟩
      (zarantonelloMap W 𝒜 F δ) := by
  refine ⟨zarantonelloFactor_lt_one h𝒜.alpha_pos h𝒜.alpha_le_L hδ0 hδ_top,
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  change dist (zarantonelloMap W 𝒜 F δ u₁) (zarantonelloMap W 𝒜 F δ u₂) ≤
    zarantonelloFactor α L δ * dist u₁ u₂
  simpa only [dist_eq_norm] using norm_zarantonelloMap_sub_le W h𝒜 F hδ0.le u₁ u₂

private lemma isFixedPt_zarantonelloMap_iff (W : Submodule ℝ V) [CompleteSpace W]
    (𝒜 : V → StrongDual ℝ V) (F : StrongDual ℝ V) {δ : ℝ} (hδ : δ ≠ 0) (u : W) :
    Function.IsFixedPt (zarantonelloMap W 𝒜 F δ) u ↔ ∀ w : W, 𝒜 u.1 w.1 = F w.1 := by
  constructor
  · intro hfix w
    have h1 := congrArg (fun z : W ↦ ⟪z, w⟫) hfix.eq; rw [inner_zarantonelloMap] at h1
    rcases mul_eq_zero.mp (show δ * (F w.1 - 𝒜 u.1 w.1) = 0 by linarith) with h0 | hd
    · exact (hδ h0).elim
    · linarith
  · intro hw; apply ext_inner_right ℝ; intro w
    rw [inner_zarantonelloMap, hw w, sub_self, mul_zero, add_zero]

/-- **Existence and uniqueness of discrete/ambient nonlinear weak solutions** via Zarantonello's
contraction theorem on any complete linear subspace `W` of `V`. -/
theorem existsUnique_subspace_weak_solution (W : Submodule ℝ V) [CompleteSpace W]
    {𝒜 : V → StrongDual ℝ V} {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) : ∃! u_W : W, ∀ w : W, 𝒜 u_W.1 w.1 = F w.1 := by
  have hL : 0 < L := h𝒜.alpha_pos.trans_le h𝒜.alpha_le_L
  let δ₀ : ℝ := α / L ^ 2
  have hδ₀_pos : 0 < δ₀ := div_pos h𝒜.alpha_pos (sq_pos_of_pos hL)
  have hδ₀_lt : δ₀ < 2 * α / L ^ 2 :=
    div_lt_div_of_pos_right (by linarith [h𝒜.alpha_pos]) (sq_pos_of_pos hL)
  have hcontr := contractingWith_zarantonelloMap W h𝒜 F hδ₀_pos hδ₀_lt
  exact ⟨hcontr.fixedPoint (zarantonelloMap W 𝒜 F δ₀),
    (isFixedPt_zarantonelloMap_iff W 𝒜 F hδ₀_pos.ne' _).mp hcontr.fixedPoint_isFixedPt,
    fun u hu ↦ hcontr.fixedPoint_unique
      ((isFixedPt_zarantonelloMap_iff W 𝒜 F hδ₀_pos.ne' u).mpr hu)⟩

/-- The unique weak solution `u_W ∈ W` of `∀ w : W, 𝒜 u_W.1 w.1 = F w.1` for a strongly
monotone Lipschitz operator `𝒜 : V → StrongDual ℝ V`. -/
def zarantonelloSolution (W : Submodule ℝ V) [CompleteSpace W]
    (𝒜 : V → StrongDual ℝ V) {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) : W := (existsUnique_subspace_weak_solution W h𝒜 F).choose

/-- Defining variational identity `∀ w : W, 𝒜 (zarantonelloSolution W 𝒜 h𝒜 F).1 w.1 = F w.1`. -/
theorem zarantonelloSolution_spec (W : Submodule ℝ V) [CompleteSpace W]
    (𝒜 : V → StrongDual ℝ V) {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) : ∀ w : W, 𝒜 (zarantonelloSolution W 𝒜 h𝒜 F).1 w.1 = F w.1 :=
  (existsUnique_subspace_weak_solution W h𝒜 F).choose_spec.1

/-- Uniqueness characterization of `FiniteElement.zarantonelloSolution`. -/
theorem eq_zarantonelloSolution (W : Submodule ℝ V) [CompleteSpace W]
    {𝒜 : V → StrongDual ℝ V} {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    {F : StrongDual ℝ V} {u : W} (hu : ∀ w : W, 𝒜 u.1 w.1 = F w.1) :
    u = zarantonelloSolution W 𝒜 h𝒜 F :=
  (existsUnique_subspace_weak_solution W h𝒜 F).choose_spec.2 u hu

@[simp]
theorem zarantonelloMap_zarantonelloSolution (W : Submodule ℝ V) [CompleteSpace W]
    (𝒜 : V → StrongDual ℝ V) {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) (δ : ℝ) :
    zarantonelloMap W 𝒜 F δ (zarantonelloSolution W 𝒜 h𝒜 F) =
      zarantonelloSolution W 𝒜 h𝒜 F := by
  apply ext_inner_right ℝ; intro w
  rw [inner_zarantonelloMap, zarantonelloSolution_spec W 𝒜 h𝒜 F w, sub_self, mul_zero, add_zero]

/-- One-step contraction error estimate toward `zarantonelloSolution W 𝒜 h𝒜 F`. -/
theorem norm_zarantonelloSolution_sub_zarantonelloMap_le (W : Submodule ℝ V) [CompleteSpace W]
    {𝒜 : V → StrongDual ℝ V} {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) {δ : ℝ} (hδ : 0 ≤ δ) (u : W) :
    ‖zarantonelloSolution W 𝒜 h𝒜 F - zarantonelloMap W 𝒜 F δ u‖ ≤
      zarantonelloFactor α L δ * ‖zarantonelloSolution W 𝒜 h𝒜 F - u‖ := by
  conv_lhs => rw [← zarantonelloMap_zarantonelloSolution W 𝒜 h𝒜 F δ]
  exact norm_zarantonelloMap_sub_le W h𝒜 F hδ (zarantonelloSolution W 𝒜 h𝒜 F) u

end ZarantonelloBasic

section ZarantonelloTop

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The top submodule `(⊤ : Submodule ℝ V)` of a complete real inner product space is complete. -/
instance instCompleteSpaceTopSubmodule : CompleteSpace (⊤ : Submodule ℝ V) :=
  (isClosed_univ : IsClosed ((⊤ : Submodule ℝ V) : Set V)).completeSpace_coe

/-- **Nonlinear Céa quasi-optimality**: the exact solution `u^⋆ = zarantonelloSolution ⊤ 𝒜 h𝒜 F`
and the Galerkin solution `u_W^⋆ = zarantonelloSolution W 𝒜 h𝒜 F` satisfy
`‖u^⋆ - u_W^⋆‖ ≤ (L / α) * ‖u^⋆ - w‖` for every `w : W`. -/
theorem norm_zarantonelloSolution_top_sub_le (W : Submodule ℝ V) [CompleteSpace W]
    {𝒜 : V → StrongDual ℝ V} {α L : ℝ} (h𝒜 : IsStronglyMonotoneLipschitzOp 𝒜 α L)
    (F : StrongDual ℝ V) (w : W) :
    ‖(zarantonelloSolution ⊤ 𝒜 h𝒜 F).1 - (zarantonelloSolution W 𝒜 h𝒜 F).1‖ ≤
      (L / α) * ‖(zarantonelloSolution ⊤ 𝒜 h𝒜 F).1 - w.1‖ := by
  let uTop : (⊤ : Submodule ℝ V) := zarantonelloSolution ⊤ 𝒜 h𝒜 F
  let uW : W := zarantonelloSolution W 𝒜 h𝒜 F
  change ‖uTop.1 - uW.1‖ ≤ (L / α) * ‖uTop.1 - w.1‖
  rcases eq_or_lt_of_le (norm_nonneg (uTop.1 - uW.1)) with he | he
  · rw [← he]
    exact mul_nonneg (div_nonneg (h𝒜.alpha_pos.le.trans h𝒜.alpha_le_L) h𝒜.alpha_pos.le)
      (norm_nonneg _)
  · have hTop_spec : ∀ v : V, 𝒜 uTop.1 v = F v := fun v ↦
      zarantonelloSolution_spec ⊤ 𝒜 h𝒜 F ⟨v, trivial⟩
    have horth : (𝒜 uTop.1 - 𝒜 uW.1) (uW.1 - w.1) = 0 := by
      have hsub_mem : ((uW - w : W) : V) = uW.1 - w.1 := rfl
      rw [sub_apply, hTop_spec (uW.1 - w.1), ← hsub_mem,
        zarantonelloSolution_spec W 𝒜 h𝒜 F (uW - w), sub_self]
    have heq : (𝒜 uTop.1 - 𝒜 uW.1) (uTop.1 - uW.1) = (𝒜 uTop.1 - 𝒜 uW.1) (uTop.1 - w.1) := by
      have hsub : uTop.1 - uW.1 = (uTop.1 - w.1) - (uW.1 - w.1) := by abel
      conv_lhs => rw [hsub]
      rw [map_sub, horth, sub_zero]
    have hchain : α * ‖uTop.1 - uW.1‖ * ‖uTop.1 - uW.1‖ ≤ L * ‖uTop.1 - w.1‖ * ‖uTop.1 - uW.1‖ := by
      calc α * ‖uTop.1 - uW.1‖ * ‖uTop.1 - uW.1‖ = α * ‖uTop.1 - uW.1‖ ^ 2 := by ring
        _ ≤ (𝒜 uTop.1 - 𝒜 uW.1) (uTop.1 - uW.1) := h𝒜.strongly_monotone uTop.1 uW.1
        _ = (𝒜 uTop.1 - 𝒜 uW.1) (uTop.1 - w.1) := heq
        _ ≤ |(𝒜 uTop.1 - 𝒜 uW.1) (uTop.1 - w.1)| := le_abs_self _
        _ ≤ L * ‖uTop.1 - w.1‖ * ‖uTop.1 - uW.1‖ := by
            linarith [h𝒜.lipschitz uTop.1 uW.1 (uTop.1 - w.1)]
    have hcancel := le_of_mul_le_mul_right hchain he
    rw [div_mul_eq_mul_div, le_div_iff₀ h𝒜.alpha_pos]; linarith

end ZarantonelloTop

/-! ### 2. Scalar Quasilinear Radial Flux and Bregman Potential -/

section ScalarQuasilinear

/-- A scalar nonlinearity `a : ℝ → ℝ` satisfies the `(α, L)` radial quasilinear flux bounds if
`0 < α`, `0 < L`, `a` is continuous on `[0, ∞)`, and
`α * (t - s) ≤ a (t ^ 2) * t - a (s ^ 2) * s ≤ (L / 3) * (t - s)` for all `0 ≤ s ≤ t`. -/
class IsScalarQuasilinearCoeff (a : ℝ → ℝ) (α L : ℝ) : Prop where
  /-- Positivity of `α`. -/
  alpha_pos : 0 < α
  /-- Positivity of `L`. -/
  L_pos : 0 < L
  /-- Continuity of `a` on `[0, ∞)`. -/
  continuousOn_Ici : ContinuousOn a (Set.Ici 0)
  /-- Two-sided radial monotonicity/Lipschitz growth on `t ↦ a (t ^ 2) * t` for `0 ≤ s ≤ t`. -/
  growth_bounds : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    α * (t - s) ≤ a (t ^ 2) * t - a (s ^ 2) * s ∧
      a (t ^ 2) * t - a (s ^ 2) * s ≤ (L / 3) * (t - s)

theorem isScalarQuasilinearCoeff_def (a : ℝ → ℝ) (α L : ℝ) :
    IsScalarQuasilinearCoeff a α L ↔
      0 < α ∧ 0 < L ∧ ContinuousOn a (Set.Ici 0) ∧
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
          α * (t - s) ≤ a (t ^ 2) * t - a (s ^ 2) * s ∧
            a (t ^ 2) * t - a (s ^ 2) * s ≤ (L / 3) * (t - s) :=
  ⟨fun h ↦ ⟨h.alpha_pos, h.L_pos, h.continuousOn_Ici, h.growth_bounds⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[simp, grind =]
theorem isScalarQuasilinearCoeff_iff {a : ℝ → ℝ} {α L : ℝ} :
    IsScalarQuasilinearCoeff a α L ↔
      0 < α ∧ 0 < L ∧ ContinuousOn a (Set.Ici 0) ∧
        ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
          α * (t - s) ≤ a (t ^ 2) * t - a (s ^ 2) * s ∧
            a (t ^ 2) * t - a (s ^ 2) * s ≤ (L / 3) * (t - s) :=
  isScalarQuasilinearCoeff_def a α L

/-- Under `IsScalarQuasilinearCoeff a α L`, one has `α ≤ L / 3`. -/
theorem IsScalarQuasilinearCoeff.le_div_three {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) : α ≤ L / 3 := by
  have h := ha.growth_bounds (s := 0) (t := 1) le_rfl zero_le_one; linarith [h.1.trans h.2]

/-- Under `IsScalarQuasilinearCoeff a α L`, one has `α < L`. -/
theorem IsScalarQuasilinearCoeff.lt {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) : α < L := by linarith [ha.le_div_three, ha.L_pos]

/-- Pointwise bounds `α ≤ a r ∧ a r ≤ L / 3` for all `r ≥ 0` under `IsScalarQuasilinearCoeff`. -/
theorem IsScalarQuasilinearCoeff.bounds_of_nonneg {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) {r : ℝ} (hr : 0 ≤ r) :
    α ≤ a r ∧ a r ≤ L / 3 := by
  have hpos : ∀ {u : ℝ}, 0 < u → α ≤ a u ∧ a u ≤ L / 3 := fun {u} hu ↦ by
    have hgt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hb := ha.growth_bounds (s := 0) (t := Real.sqrt u) le_rfl hgt.le
    rw [zero_pow two_ne_zero, mul_zero, sub_zero, sub_zero, Real.sq_sqrt hu.le] at hb
    exact ⟨le_of_mul_le_mul_right hb.1 hgt, le_of_mul_le_mul_right hb.2 hgt⟩
  rcases hr.eq_or_lt with rfl | hgt
  · have hcont : ContinuousWithinAt a (Set.Ioi (0 : ℝ)) 0 :=
      (ha.continuousOn_Ici 0 (by simp)).mono Set.Ioi_subset_Ici_self
    have hmem : ∀ᶠ u in 𝓝[>] (0 : ℝ), α ≤ a u ∧ a u ≤ L / 3 :=
      eventually_nhdsWithin_of_forall fun _ hu ↦ hpos hu
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
    exact ⟨ge_of_tendsto hcont (hmem.mono fun _ h ↦ h.1),
      le_of_tendsto hcont (hmem.mono fun _ h ↦ h.2)⟩
  · exact hpos hgt

/-- The radial quasilinear flux `ξ ↦ a (‖ξ‖ ^ 2) • ξ` on a normed space `E`. -/
def radialQuasilinearFlux (a : ℝ → ℝ) {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (ξ : E) : E := a (‖ξ‖ ^ 2) • ξ

theorem radialQuasilinearFlux_def (a : ℝ → ℝ) {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (ξ : E) : radialQuasilinearFlux a ξ = a (‖ξ‖ ^ 2) • ξ := rfl

@[simp]
theorem radialQuasilinearFlux_zero (a : ℝ → ℝ) {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] :
    radialQuasilinearFlux a (0 : E) = 0 := by simp [radialQuasilinearFlux_def]

theorem norm_radialQuasilinearFlux (a : ℝ → ℝ) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : E) : ‖radialQuasilinearFlux a ξ‖ = |a (‖ξ‖ ^ 2)| * ‖ξ‖ := by
  rw [radialQuasilinearFlux_def, norm_smul, Real.norm_eq_abs]

/-- The radial quasilinear energy potential `Φ_a(ξ) = (1 / 2) * ∫ τ in 0..(‖ξ‖ ^ 2), a τ`. -/
def radialQuasilinearPotential (a : ℝ → ℝ) {E : Type*} [SeminormedAddCommGroup E] (ξ : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(‖ξ‖ ^ 2), a τ

theorem radialQuasilinearPotential_def (a : ℝ → ℝ) {E : Type*} [SeminormedAddCommGroup E]
    (ξ : E) : radialQuasilinearPotential a ξ = (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..(‖ξ‖ ^ 2), a τ := rfl

@[simp]
theorem radialQuasilinearPotential_zero (a : ℝ → ℝ) {E : Type*} [SeminormedAddCommGroup E] :
    radialQuasilinearPotential a (0 : E) = 0 := by simp [radialQuasilinearPotential_def]

section PotentialBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Nonnegativity `0 ≤ radialQuasilinearPotential a ξ` for all `ξ : E`. -/
theorem IsScalarQuasilinearCoeff.radialQuasilinearPotential_nonneg {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (ξ : E) : 0 ≤ radialQuasilinearPotential a ξ := by
  rw [radialQuasilinearPotential_def]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (sq_nonneg ‖ξ‖) fun τ hτ ↦
    ha.alpha_pos.le.trans (ha.bounds_of_nonneg hτ.1).1)

/-- Quadratic upper bound `radialQuasilinearPotential a ξ ≤ (L / 6) * ‖ξ‖ ^ 2`. -/
theorem IsScalarQuasilinearCoeff.radialQuasilinearPotential_le {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (ξ : E) :
    radialQuasilinearPotential a ξ ≤ (L / 6) * ‖ξ‖ ^ 2 := by
  rw [radialQuasilinearPotential_def]
  have hcont : ContinuousOn a (Set.uIcc 0 (‖ξ‖ ^ 2)) := by
    rw [Set.uIcc_of_le (sq_nonneg _)]; exact ha.continuousOn_Ici.mono Set.Icc_subset_Ici_self
  have hmono : ∫ τ in (0 : ℝ)..(‖ξ‖ ^ 2), a τ ≤ ∫ _ in (0 : ℝ)..(‖ξ‖ ^ 2), L / 3 :=
    intervalIntegral.integral_mono_on (sq_nonneg ‖ξ‖) hcont.intervalIntegrable
      intervalIntegrable_const fun τ hτ ↦ (ha.bounds_of_nonneg hτ.1).2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono; linarith

end PotentialBounds

section RadialPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mul_norm_sq_le_inner_radialQuasilinearFlux_sub_ordered {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) {ξ ζ : E} (hle : ‖ζ‖ ≤ ‖ξ‖) :
    α * ‖ξ - ζ‖ ^ 2 ≤ ⟪radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ, ξ - ζ⟫ := by
  set t : ℝ := ‖ξ‖; set s : ℝ := ‖ζ‖
  have hs0 : 0 ≤ s := norm_nonneg ζ
  have ha_t := ha.bounds_of_nonneg (sq_nonneg t)
  have ha_s := ha.bounds_of_nonneg (sq_nonneg s)
  have hinner_id : ⟪radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ, ξ - ζ⟫ =
      a (s ^ 2) * ‖ξ - ζ‖ ^ 2 + (a (t ^ 2) - a (s ^ 2)) * ⟪ξ, ξ - ζ⟫ := by
    rw [radialQuasilinearFlux_def, radialQuasilinearFlux_def]
    have hvec : a (t ^ 2) • ξ - a (s ^ 2) • ζ =
        a (s ^ 2) • (ξ - ζ) + (a (t ^ 2) - a (s ^ 2)) • ξ := by rw [smul_sub, sub_smul]; abel
    rw [hvec, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
  have hxi_inner : 0 ≤ ⟪ξ, ξ - ζ⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith [(le_abs_self _).trans (abs_real_inner_le_norm ξ ζ)]
  rcases le_or_gt (a (s ^ 2)) (a (t ^ 2)) with hadiff | hadiff
  · rw [hinner_id]
    nlinarith [mul_le_mul_of_nonneg_right ha_s.1 (sq_nonneg ‖ξ - ζ‖),
      mul_nonneg (sub_nonneg.mpr hadiff) hxi_inner]
  · have hgrowth := (ha.growth_bounds hs0 hle).1
    have hts_pos : 0 < t - s := sub_pos.mpr <| hle.lt_of_ne fun heq ↦ by
      rw [heq] at hadiff; exact lt_irrefl _ hadiff
    have hstep1 : ((a (s ^ 2) - a (t ^ 2)) / 2) * (t ^ 2 - s ^ 2) ≤
        ((a (t ^ 2) + a (s ^ 2)) / 2 - α) * (t - s) ^ 2 := by
      have hmul : α * (t - s) ^ 2 ≤ (a (t ^ 2) * t - a (s ^ 2) * s) * (t - s) := by
        calc α * (t - s) ^ 2 = (α * (t - s)) * (t - s) := by ring
          _ ≤ (a (t ^ 2) * t - a (s ^ 2) * s) * (t - s) :=
              mul_le_mul_of_nonneg_right hgrowth hts_pos.le
      nlinarith
    have hnorm_ge : (t - s) ^ 2 ≤ ‖ξ - ζ‖ ^ 2 := by
      nlinarith [norm_sub_norm_le ξ ζ, sq_nonneg (‖ξ - ζ‖ - (t - s))]
    have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_left hnorm_ge (by linarith [ha_t.1, ha_s.1]))
    have hpar : 2 * ⟪ξ, ζ⟫ = t ^ 2 + s ^ 2 - ‖ξ - ζ‖ ^ 2 := by linarith [norm_sub_sq_real ξ ζ]
    have hinner_alt : ⟪radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ, ξ - ζ⟫ =
        ((a (t ^ 2) + a (s ^ 2)) / 2) * ‖ξ - ζ‖ ^ 2 -
          ((a (s ^ 2) - a (t ^ 2)) / 2) * (t ^ 2 - s ^ 2) := by
      rw [hinner_id, inner_sub_right, real_inner_self_eq_norm_sq]
      change a (s ^ 2) * ‖ξ - ζ‖ ^ 2 + (a (t ^ 2) - a (s ^ 2)) * (t ^ 2 - ⟪ξ, ζ⟫) = _
      have hid : a (s ^ 2) * ‖ξ - ζ‖ ^ 2 + (a (t ^ 2) - a (s ^ 2)) * (t ^ 2 - ⟪ξ, ζ⟫) =
          a (s ^ 2) * ‖ξ - ζ‖ ^ 2 + (a (t ^ 2) - a (s ^ 2)) * t ^ 2 -
            ((a (t ^ 2) - a (s ^ 2)) / 2) * (2 * ⟪ξ, ζ⟫) := by ring
      rw [hid, hpar]; ring
    rw [hinner_alt]; linarith

/-- **Pointwise strong monotonicity of the radial quasilinear flux**:
`α * ‖ξ - ζ‖ ^ 2 ≤ ⟪radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ, ξ - ζ⟫`. -/
theorem IsScalarQuasilinearCoeff.mul_norm_sq_le_inner_radialQuasilinearFlux_sub {a : ℝ → ℝ}
    {α L : ℝ} (ha : IsScalarQuasilinearCoeff a α L) (ξ ζ : E) :
    α * ‖ξ - ζ‖ ^ 2 ≤ ⟪radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ, ξ - ζ⟫ := by
  rcases le_total ‖ζ‖ ‖ξ‖ with hle | hle
  · exact mul_norm_sq_le_inner_radialQuasilinearFlux_sub_ordered ha hle
  · have hsym := mul_norm_sq_le_inner_radialQuasilinearFlux_sub_ordered ha hle
    rw [norm_sub_rev] at hsym
    have heq : ⟪radialQuasilinearFlux a ζ - radialQuasilinearFlux a ξ, ζ - ξ⟫ =
        ⟪radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ, ξ - ζ⟫ := by
      rw [← neg_sub (radialQuasilinearFlux a ξ), ← neg_sub ξ ζ, inner_neg_neg]
    linarith

private lemma norm_radialQuasilinearFlux_sub_le_ordered {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) {ξ ζ : E} (hle : ‖ζ‖ ≤ ‖ξ‖) :
    ‖radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ‖ ≤ L * ‖ξ - ζ‖ := by
  set t : ℝ := ‖ξ‖; set s : ℝ := ‖ζ‖
  have hs0 : 0 ≤ s := norm_nonneg ζ
  have ha_t := ha.bounds_of_nonneg (sq_nonneg t)
  have ha_t_abs : |a (t ^ 2)| ≤ L / 3 :=
    abs_le.mpr ⟨by linarith [ha.alpha_pos, ha_t.1, ha.L_pos], ha_t.2⟩
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have hζ : ζ = 0 := norm_eq_zero.mp hs_zero.symm
    rw [hζ, radialQuasilinearFlux_zero, sub_zero, sub_zero, norm_radialQuasilinearFlux]
    exact (mul_le_mul_of_nonneg_right ha_t_abs (norm_nonneg ξ)).trans
      (by nlinarith [ha.L_pos, norm_nonneg ξ])
  · have hdiff : radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ =
        a (t ^ 2) • (ξ - ζ) +
          ((a (t ^ 2) * t - a (s ^ 2) * s) - a (t ^ 2) * (t - s)) • (s⁻¹ • ζ) := by
      rw [radialQuasilinearFlux_def, radialQuasilinearFlux_def, smul_sub, smul_smul]
      have hcoef : ((a (t ^ 2) * t - a (s ^ 2) * s) - a (t ^ 2) * (t - s)) * s⁻¹ =
          a (t ^ 2) - a (s ^ 2) := by
        have hsne : s ≠ 0 := hs_pos.ne'; field_simp [hsne]; ring
      rw [hcoef, sub_smul]; abel
    have hunit : ‖s⁻¹ • ζ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0), inv_mul_cancel₀ hs_pos.ne']
    have hgrowth := ha.growth_bounds hs0 hle
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hle
    have habs_gap : |(a (t ^ 2) * t - a (s ^ 2) * s) - a (t ^ 2) * (t - s)| ≤
        (L / 3) * (t - s) := abs_le.mpr
      ⟨by nlinarith [mul_le_mul_of_nonneg_right ha_t.2 hts0, mul_nonneg ha.alpha_pos.le hts0,
          hgrowth.1],
        by nlinarith [mul_nonneg (ha.alpha_pos.le.trans ha_t.1) hts0, hgrowth.2]⟩
    have htri : ‖radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ‖ ≤
        |a (t ^ 2)| * ‖ξ - ζ‖ +
          |(a (t ^ 2) * t - a (s ^ 2) * s) - a (t ^ 2) * (t - s)| * ‖s⁻¹ • ζ‖ := by
      rw [hdiff]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hunit, mul_one] at htri
    have h1 : |a (t ^ 2)| * ‖ξ - ζ‖ ≤ (L / 3) * ‖ξ - ζ‖ :=
      mul_le_mul_of_nonneg_right ha_t_abs (norm_nonneg _)
    have h2 : |(a (t ^ 2) * t - a (s ^ 2) * s) - a (t ^ 2) * (t - s)| ≤ (L / 3) * ‖ξ - ζ‖ :=
      habs_gap.trans (mul_le_mul_of_nonneg_left (norm_sub_norm_le ξ ζ) (by linarith [ha.L_pos]))
    exact htri.trans ((add_le_add h1 h2).trans (by nlinarith [ha.L_pos, norm_nonneg (ξ - ζ)]))

/-- **Pointwise global Lipschitz continuity of the radial quasilinear flux**:
`‖radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ‖ ≤ L * ‖ξ - ζ‖` for all `ξ, ζ : E`. -/
theorem IsScalarQuasilinearCoeff.norm_radialQuasilinearFlux_sub_le {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (ξ ζ : E) :
    ‖radialQuasilinearFlux a ξ - radialQuasilinearFlux a ζ‖ ≤ L * ‖ξ - ζ‖ := by
  rcases le_total ‖ζ‖ ‖ξ‖ with hle | hle
  · exact norm_radialQuasilinearFlux_sub_le_ordered ha hle
  · rw [norm_sub_rev (radialQuasilinearFlux a ξ), norm_sub_rev ξ ζ]
    exact norm_radialQuasilinearFlux_sub_le_ordered ha hle

private lemma continuous_radialQuasilinearFlux {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) : Continuous (fun ξ : E ↦ radialQuasilinearFlux a ξ) := by
  refine LipschitzWith.continuous (K := ⟨L, ha.L_pos.le⟩)
    (LipschitzWith.of_dist_le_mul fun ξ ζ ↦ ?_)
  change dist (radialQuasilinearFlux a ξ) (radialQuasilinearFlux a ζ) ≤ L * dist ξ ζ
  simpa only [dist_eq_norm] using ha.norm_radialQuasilinearFlux_sub_le ξ ζ

private lemma hasDerivWithinAt_integral_Ici {a : ℝ → ℝ} (hcont : ContinuousOn a (Set.Ici 0))
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, a x) (a r) (Set.Ici 0) r := by
  have hint : IntervalIntegrable a volume 0 r :=
    (hcont.mono (by rw [Set.uIcc_of_le hr]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rcases hr.eq_or_lt with rfl | hpos
  · exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
      ((hcont 0 (by simp)).mono Set.Ioi_subset_Ici_self)
  · have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 r :=
      Filter.mem_of_superset (Ioi_mem_nhds hpos) Set.Ioi_subset_Ici_self
    have hmeas : StronglyMeasurableAtFilter a (𝓝 r) := by
      rw [← nhdsWithin_eq_nhds.mpr hnhds]
      exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici r
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hcont r hr).continuousAt hnhds)).hasDerivWithinAt

private lemma hasDerivAt_radialQuasilinearPotential_path {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (ξ ζ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ radialQuasilinearPotential a (ξ + s • (ζ - ξ)))
      ⟪radialQuasilinearFlux a (ξ + t • (ζ - ξ)), ζ - ξ⟫ t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ ξ + s • (ζ - ξ)) (ζ - ξ) t := by
    simpa using ((hasDerivAt_id t).smul_const (ζ - ξ)).const_add ξ
  have hnrmSq : HasDerivAt (fun s : ℝ ↦ ‖ξ + s • (ζ - ξ)‖ ^ 2)
      (2 * ⟪ξ + t • (ζ - ξ), ζ - ξ⟫) t := by simpa [real_inner_comm] using hγ.norm_sq
  have hIci : HasDerivWithinAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, a x)
      (a (‖ξ + t • (ζ - ξ)‖ ^ 2)) (Set.Ici 0) (‖ξ + t • (ζ - ξ)‖ ^ 2) :=
    hasDerivWithinAt_integral_Ici ha.continuousOn_Ici (sq_nonneg _)
  have hcomp : HasDerivAt (fun s : ℝ ↦ ∫ x in (0 : ℝ)..(‖ξ + s • (ζ - ξ)‖ ^ 2), a x)
      (a (‖ξ + t • (ζ - ξ)‖ ^ 2) * (2 * ⟪ξ + t • (ζ - ξ), ζ - ξ⟫)) t :=
    hIci.comp_hasDerivAt t hnrmSq (Filter.Eventually.of_forall fun s ↦ sq_nonneg ‖ξ + s • (ζ - ξ)‖)
  convert (hcomp.const_mul (1 / 2 : ℝ)) using 1
  · ext s; rfl
  · rw [radialQuasilinearFlux_def, inner_smul_left, starRingEnd_apply, star_trivial]; ring

private lemma radialQuasilinearPotential_sub_eq_integral {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (ξ ζ : E) :
    radialQuasilinearPotential a ζ - radialQuasilinearPotential a ξ -
        ⟪radialQuasilinearFlux a ξ, ζ - ξ⟫ =
      ∫ t in (0 : ℝ)..1,
        ⟪radialQuasilinearFlux a (ξ + t • (ζ - ξ)) - radialQuasilinearFlux a ξ, ζ - ξ⟫ := by
  set f : ℝ → ℝ := fun t ↦ radialQuasilinearPotential a (ξ + t • (ζ - ξ))
  set f' : ℝ → ℝ := fun t ↦ ⟪radialQuasilinearFlux a (ξ + t • (ζ - ξ)), ζ - ξ⟫
  have hf'_cont : Continuous f' :=
    ((continuous_radialQuasilinearFlux ha).comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc : f 1 - f 0 = ∫ t in (0 : ℝ)..1, f' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_radialQuasilinearPotential_path ha ξ ζ t)
      (hf'_cont.intervalIntegrable 0 1)).symm
  have hconst : (∫ _ in (0 : ℝ)..1, ⟪radialQuasilinearFlux a ξ, ζ - ξ⟫) =
      ⟪radialQuasilinearFlux a ξ, ζ - ξ⟫ := by simp
  rw [← show f 1 = radialQuasilinearPotential a ζ by simp [f],
    ← show f 0 = radialQuasilinearPotential a ξ by simp [f], hftc]
  nth_rw 1 [← hconst]
  rw [← intervalIntegral.integral_sub (hf'_cont.intervalIntegrable 0 1) intervalIntegrable_const]
  simp [f', inner_sub_left]

/-- **Lower Bregman potential bound**:
`(α / 2) * ‖ζ - ξ‖ ^ 2 ≤ Φ_a(ζ) - Φ_a(ξ) - ⟪radialQuasilinearFlux a ξ, ζ - ξ⟫`. -/
theorem IsScalarQuasilinearCoeff.bregman_radialQuasilinearPotential_lower {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (ξ ζ : E) :
    (α / 2) * ‖ζ - ξ‖ ^ 2 ≤
      radialQuasilinearPotential a ζ - radialQuasilinearPotential a ξ -
        ⟪radialQuasilinearFlux a ξ, ζ - ξ⟫ := by
  rw [radialQuasilinearPotential_sub_eq_integral ha ξ ζ]
  have hf'_cont : Continuous (fun t : ℝ ↦
      ⟪radialQuasilinearFlux a (ξ + t • (ζ - ξ)) - radialQuasilinearFlux a ξ, ζ - ξ⟫) :=
    (((continuous_radialQuasilinearFlux ha).comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).inner
      continuous_const
  have hmono : ∫ t in (0 : ℝ)..1, t * (α * ‖ζ - ξ‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        ⟪radialQuasilinearFlux a (ξ + t • (ζ - ξ)) - radialQuasilinearFlux a ξ, ζ - ξ⟫ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
      (hf'_cont.intervalIntegrable 0 1) fun t ht ↦ ?_
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · have hsmul : t • (ζ - ξ) = (ξ + t • (ζ - ξ)) - ξ := by abel
      have hmon := ha.mul_norm_sq_le_inner_radialQuasilinearFlux_sub (ξ + t • (ζ - ξ)) ξ
      rw [← hsmul, norm_smul, Real.norm_of_nonneg ht.1, inner_smul_right] at hmon
      exact le_of_mul_le_mul_left (by nlinarith) ht_pos
  have hval : ∫ t in (0 : ℝ)..1, t * (α * ‖ζ - ξ‖ ^ 2) = (α / 2) * ‖ζ - ξ‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  linarith

/-- **Upper Bregman potential bound**:
`Φ_a(ζ) - Φ_a(ξ) - ⟪radialQuasilinearFlux a ξ, ζ - ξ⟫ ≤ (L / 2) * ‖ζ - ξ‖ ^ 2`. -/
theorem IsScalarQuasilinearCoeff.bregman_radialQuasilinearPotential_upper {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (ξ ζ : E) :
    radialQuasilinearPotential a ζ - radialQuasilinearPotential a ξ -
        ⟪radialQuasilinearFlux a ξ, ζ - ξ⟫ ≤ (L / 2) * ‖ζ - ξ‖ ^ 2 := by
  rw [radialQuasilinearPotential_sub_eq_integral ha ξ ζ]
  have hf'_cont : Continuous (fun t : ℝ ↦
      ⟪radialQuasilinearFlux a (ξ + t • (ζ - ξ)) - radialQuasilinearFlux a ξ, ζ - ξ⟫) :=
    (((continuous_radialQuasilinearFlux ha).comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).inner
      continuous_const
  have hmono : ∫ t in (0 : ℝ)..1,
        ⟪radialQuasilinearFlux a (ξ + t • (ζ - ξ)) - radialQuasilinearFlux a ξ, ζ - ξ⟫ ≤
      ∫ t in (0 : ℝ)..1, t * (L * ‖ζ - ξ‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hf'_cont.intervalIntegrable 0 1)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ ?_
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    have hsmul : t • (ζ - ξ) = (ξ + t • (ζ - ξ)) - ξ := by abel
    have hlip := ha.norm_radialQuasilinearFlux_sub_le (ξ + t • (ζ - ξ)) ξ
    rw [← hsmul, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    calc ‖radialQuasilinearFlux a (ξ + t • (ζ - ξ)) - radialQuasilinearFlux a ξ‖ * ‖ζ - ξ‖
        ≤ (L * (t * ‖ζ - ξ‖)) * ‖ζ - ξ‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = t * (L * ‖ζ - ξ‖ ^ 2) := by ring
  have hval : ∫ t in (0 : ℝ)..1, t * (L * ‖ζ - ξ‖ ^ 2) = (L / 2) * ‖ζ - ξ‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  linarith

end RadialPointwise

end ScalarQuasilinear

/-! ### 3. Dirichlet Energy Space `H¹₀(Ω)` and Quasilinear Weak Formulation -/

section H10Quasilinear

open TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- The Hilbert space `H¹₀(Ω)` equipped with the Dirichlet gradient inner product
`⟪u, v⟫ = ∫ x in Ω, ⟪∇u(x), ∇v(x)⟫ dx` and norm `‖u‖ = ‖∇u‖_{L²(Ω)}`.
For `1 ≤ d` and bounded `Ω`, `H10DirichletSpace Omega` carries canonical `NormedAddCommGroup`,
`InnerProductSpace ℝ`, and `CompleteSpace` instances and is continuously linearly equivalent to
`TauCeti.W1p0 volume Omega 2` via Poincaré's inequality. -/
structure H10DirichletSpace {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d))) : Type where
  /-- Underlying zero-boundary Sobolev function in `W^{1,2}_0(Ω)`. -/
  toW1p0 : W1p0 volume Omega 2

namespace H10DirichletSpace

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

@[ext]
theorem ext {u v : H10DirichletSpace Omega} (h : u.toW1p0 = v.toW1p0) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact h

/-- Underlying bijection between `H10DirichletSpace Omega` and `W1p0 volume Omega 2`. -/
def toW1p0EquivType : H10DirichletSpace Omega ≃ W1p0 volume Omega 2 where
  toFun := toW1p0; invFun := mk; left_inv := fun ⟨_⟩ ↦ rfl; right_inv := fun _ ↦ rfl

/-- Additive group structure on `H10DirichletSpace Omega` transported from `W1p0 volume Omega 2`. -/
instance : AddCommGroup (H10DirichletSpace Omega) := toW1p0EquivType.addCommGroup

/-- Additive equivalence between `H10DirichletSpace Omega` and `W1p0 volume Omega 2`. -/
def toW1p0AddEquiv : H10DirichletSpace Omega ≃+ W1p0 volume Omega 2 :=
  { toW1p0EquivType with map_add' := fun _ _ ↦ rfl }

/-- Real scalar-module structure on `H10DirichletSpace Omega` transported from `W1p0`. -/
instance : Module ℝ (H10DirichletSpace Omega) := toW1p0AddEquiv.module ℝ

@[simp] theorem toW1p0_zero : (0 : H10DirichletSpace Omega).toW1p0 = 0 := rfl

@[simp] theorem toW1p0_add (u v : H10DirichletSpace Omega) :
    (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := rfl

@[simp] theorem toW1p0_neg (u : H10DirichletSpace Omega) : (-u).toW1p0 = -u.toW1p0 := rfl

@[simp] theorem toW1p0_sub (u v : H10DirichletSpace Omega) :
    (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := rfl

@[simp] theorem toW1p0_smul (c : ℝ) (u : H10DirichletSpace Omega) :
    (c • u).toW1p0 = c • u.toW1p0 := rfl

/-- The underlying weak gradient `L²(Ω; ℝ^d)` field of an element of `H10DirichletSpace Omega`. -/
def grad (u : H10DirichletSpace Omega) :
    Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
  W1p.gradient (u.toW1p0 : W1p volume Omega 2)

@[simp] theorem grad_zero : grad (0 : H10DirichletSpace Omega) = 0 := by
  change W1p.gradient ((0 : W1p0 volume Omega 2) : W1p volume Omega 2) = 0
  rw [ZeroMemClass.coe_zero, ← W1p.gradientL_apply, map_zero]

@[simp] theorem grad_add (u v : H10DirichletSpace Omega) : grad (u + v) = grad u + grad v := by
  change W1p.gradient ((u.toW1p0 + v.toW1p0 : W1p0 volume Omega 2) : W1p volume Omega 2) = _
  simp [grad]

@[simp] theorem grad_neg (u : H10DirichletSpace Omega) : grad (-u) = -grad u := by
  change W1p.gradient ((-u.toW1p0 : W1p0 volume Omega 2) : W1p volume Omega 2) = _; simp [grad]

@[simp] theorem grad_sub (u v : H10DirichletSpace Omega) : grad (u - v) = grad u - grad v := by
  change W1p.gradient ((u.toW1p0 - v.toW1p0 : W1p0 volume Omega 2) : W1p volume Omega 2) = _
  simp [grad]

@[simp] theorem grad_smul (c : ℝ) (u : H10DirichletSpace Omega) : grad (c • u) = c • grad u := by
  change W1p.gradient ((c • u.toW1p0 : W1p0 volume Omega 2) : W1p volume Omega 2) =
    c • W1p.gradient (u.toW1p0 : W1p volume Omega 2)
  have hcoe : ((c • u.toW1p0 : W1p0 volume Omega 2) : W1p volume Omega 2) =
      c • (u.toW1p0 : W1p volume Omega 2) := rfl
  rw [hcoe, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]

/-- The linear map sending `u : H10DirichletSpace Omega` to its weak gradient in `L²(Ω; ℝ^d)`. -/
def gradLinearMap :
    H10DirichletSpace Omega →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun := grad; map_add' := grad_add; map_smul' := grad_smul

/-- Poincaré inequality on bounded open subsets `Ω ⊆ ℝ^d` (`1 ≤ d`): there exists `C ≥ 0` such
that `‖u‖_{L²(Ω)} ≤ C * ‖∇u‖_{L²(Ω)}` for all `u ∈ W^{1,2}_0(Ω)`. -/
lemma poincare_value_le_of_isBounded (hd : 1 ≤ d)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p0 volume Omega 2,
      ‖W1p.value (u : W1p volume Omega 2)‖ ≤ C * ‖W1p.gradient (u : W1p volume Omega 2)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  obtain ⟨R, hRpos, hball⟩ := hOmega.subset_ball_lt 0 0
  exact ⟨2 * R, by positivity, fun u ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.2⟩

/-- Injectivity of the weak gradient on `H10DirichletSpace Omega` for bounded `Ω ⊆ ℝ^d`
(`1 ≤ d`). -/
lemma grad_injective (hd : 1 ≤ d)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    Function.Injective (grad : H10DirichletSpace Omega → _) := by
  obtain ⟨C, -, hC⟩ := poincare_value_le_of_isBounded hd hOmega
  intro u v huv
  apply ext; apply Subtype.ext; apply W1p.ext
  · have hdiff : W1p.gradient ((u - v).toW1p0 : W1p volume Omega 2) = 0 := by
      change grad (u - v) = 0; rw [grad_sub, huv, sub_self]
    have hval := hC (u - v).toW1p0; rw [hdiff, norm_zero, mul_zero] at hval
    have hval0 : W1p.value ((u - v).toW1p0 : W1p volume Omega 2) = 0 := norm_le_zero_iff.mp hval
    simpa [← W1p.valueL_apply, map_sub, sub_eq_zero] using hval0
  · exact huv

section HilbertInstances

variable [Fact (1 ≤ d)] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))]

/-- `NormedAddCommGroup` structure on `H10DirichletSpace Omega` with norm `‖∇u‖_{L²(Ω)}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (H10DirichletSpace Omega) :=
  NormedAddCommGroup.induced (H10DirichletSpace Omega) _
    (gradLinearMap (Omega := Omega)).toAddMonoidHom (grad_injective Fact.out Fact.out)

/-- `InnerProductSpace ℝ` structure on `H10DirichletSpace Omega` with inner product
`∫_Ω ⟪∇u, ∇v⟫`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (H10DirichletSpace Omega) where
  inner u v := ⟪grad u, grad v⟫
  norm_smul_le c u := by change ‖grad (c • u)‖ ≤ ‖c‖ * ‖grad u‖; rw [grad_smul, norm_smul]
  norm_sq_eq_re_inner u := by
    change ‖grad u‖ ^ 2 = RCLike.re ⟪grad u, grad u⟫; exact norm_sq_eq_re_inner (grad u)
  conj_inner_symm u v := by
    change starRingEnd ℝ ⟪grad v, grad u⟫ = ⟪grad u, grad v⟫
    exact inner_conj_symm (grad u) (grad v)
  add_left u v w := by
    change ⟪grad (u + v), grad w⟫ = ⟪grad u, grad w⟫ + ⟪grad v, grad w⟫
    rw [grad_add, inner_add_left]
  smul_left u v r := by
    change ⟪grad (r • u), grad v⟫ = starRingEnd ℝ r * ⟪grad u, grad v⟫
    rw [grad_smul, inner_smul_left]

@[simp]
theorem norm_eq_norm_gradient (u : H10DirichletSpace Omega) :
    ‖u‖ = ‖W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ := rfl

@[simp]
theorem inner_eq_setIntegral (u v : H10DirichletSpace Omega) :
    ⟪u, v⟫ = ∫ x in Omega,
      ⟪W1p.gradient (u.toW1p0 : W1p volume Omega 2) x,
        W1p.gradient (v.toW1p0 : W1p volume Omega 2) x⟫ ∂volume := by
  change ⟪grad u, grad v⟫ = _; rw [L2.inner_def]; rfl

/-- Canonical continuous linear equivalence `H10DirichletSpace Omega ≃L[ℝ] W1p0 volume Omega 2`
provided by Poincaré's inequality on bounded open subsets of `ℝ^d` (`1 ≤ d`). -/
def toW1p0Equiv : H10DirichletSpace Omega ≃L[ℝ] W1p0 volume Omega 2 := by
  classical
  let C := (poincare_value_le_of_isBounded (Omega := Omega) Fact.out Fact.out).choose
  have hC := (poincare_value_le_of_isBounded (Omega := Omega) Fact.out Fact.out).choose_spec
  let e : H10DirichletSpace Omega ≃ₗ[ℝ] W1p0 volume Omega 2 :=
    { toFun := fun u ↦ u.toW1p0, invFun := fun v ↦ ⟨v⟩,
      left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.toContinuousLinearEquivOfBounds e (1 + C) 1 (fun u ↦ ?_) (fun v ↦ ?_)
  · have hnorm_le := W1p.norm_le_norm_value_add_norm_gradient (u.toW1p0 : W1p volume Omega 2)
    have hP : ‖W1p.value (u.toW1p0 : W1p volume Omega 2)‖ ≤
        C * ‖W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ := hC.2 u.toW1p0
    change ‖u.toW1p0‖ ≤ (1 + C) * ‖u‖
    rw [← Submodule.norm_coe u.toW1p0, norm_eq_norm_gradient]; linarith
  · change ‖(⟨v⟩ : H10DirichletSpace Omega)‖ ≤ 1 * ‖v‖
    rw [one_mul, norm_eq_norm_gradient, ← Submodule.norm_coe v]
    exact W1p.norm_gradient_le _

@[simp]
theorem toW1p0Equiv_apply (u : H10DirichletSpace Omega) :
    (toW1p0Equiv (Omega := Omega)) u = u.toW1p0 := rfl

@[simp]
theorem toW1p0Equiv_symm_apply (v : W1p0 volume Omega 2) :
    (toW1p0Equiv (Omega := Omega)).symm v = ⟨v⟩ := rfl

/-- Completeness of `H10DirichletSpace Omega` on any bounded open set `Ω ⊆ ℝ^d` (`1 ≤ d`). -/
instance instCompleteSpace : CompleteSpace (H10DirichletSpace Omega) :=
  (completeSpace_congr (e := (toW1p0Equiv (Omega := Omega)).toEquiv)
    (toW1p0Equiv (Omega := Omega)).isUniformEmbedding).mpr inferInstance

end HilbertInstances

end H10DirichletSpace

section QuasilinearOperator

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private lemma memLp_radialQuasilinearFlux_grad {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (u : H10DirichletSpace Omega) :
    MemLp (fun x ↦ radialQuasilinearFlux a (W1p.gradient (u.toW1p0 : W1p volume Omega 2) x))
      2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hgu := Lp.memLp (W1p.gradient (u.toW1p0 : W1p volume Omega 2))
  refine hgu.of_le_mul (c := L)
    ((continuous_radialQuasilinearFlux ha).comp_aestronglyMeasurable hgu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa using ha.norm_radialQuasilinearFlux_sub_le
    (W1p.gradient (u.toW1p0 : W1p volume Omega 2) x) 0

private lemma integrable_radialQuasilinearFlux_inner {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (u v : H10DirichletSpace Omega) :
    Integrable (fun x ↦
      ⟪radialQuasilinearFlux a (W1p.gradient (u.toW1p0 : W1p volume Omega 2) x),
        W1p.gradient (v.toW1p0 : W1p volume Omega 2) x⟫)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hflux_mem := memLp_radialQuasilinearFlux_grad ha u
  refine (L2.integrable_inner (hflux_mem.toLp _)
    (W1p.gradient (v.toW1p0 : W1p volume Omega 2))).congr ?_
  filter_upwards [hflux_mem.coeFn_toLp] with x hx; simp [hx]

private lemma grad_sub_ae (u v : H10DirichletSpace Omega) :
    (W1p.gradient ((u - v).toW1p0 : W1p volume Omega 2) : _ → _) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.gradient (u.toW1p0 : W1p volume Omega 2) x -
        W1p.gradient (v.toW1p0 : W1p volume Omega 2) x := by
  rw [show W1p.gradient ((u - v).toW1p0 : W1p volume Omega 2) =
      W1p.gradient (u.toW1p0 : W1p volume Omega 2) -
        W1p.gradient (v.toW1p0 : W1p volume Omega 2) from H10DirichletSpace.grad_sub u v]
  exact Lp.coeFn_sub _ _

private lemma continuous_radialQuasilinearPotential {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ radialQuasilinearPotential a ξ) := by
  have h2 : ContinuousOn (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, a τ) (Set.Ici 0) :=
    fun _ hr ↦ (hasDerivWithinAt_integral_Ici ha.continuousOn_Ici hr).continuousWithinAt
  exact continuous_const.mul (h2.comp_continuous (continuous_norm.pow 2) fun ξ ↦ sq_nonneg ‖ξ‖)

private lemma integrable_radialQuasilinearPotential_grad {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (v : H10DirichletSpace Omega) :
    Integrable (fun x ↦
      radialQuasilinearPotential a (W1p.gradient (v.toW1p0 : W1p volume Omega 2) x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hgv := Lp.memLp (W1p.gradient (v.toW1p0 : W1p volume Omega 2))
  refine (hgv.norm.integrable_sq.const_mul (L / 6)).mono'
    ((continuous_radialQuasilinearPotential ha).comp_aestronglyMeasurable hgv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ha.radialQuasilinearPotential_nonneg _)]
  exact ha.radialQuasilinearPotential_le _

private lemma norm_fluxLp_le {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (u : H10DirichletSpace Omega) :
    ‖(memLp_radialQuasilinearFlux_grad ha u).toLp _‖ ≤
      L * ‖W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ := by
  have hflux_mem := memLp_radialQuasilinearFlux_grad ha u
  have hL_norm : ‖L • W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ =
      L * ‖W1p.gradient (u.toW1p0 : W1p volume Omega 2)‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.L_pos.le]
  rw [← hL_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hflux_mem.coeFn_toLp,
    Lp.coeFn_smul L (W1p.gradient (u.toW1p0 : W1p volume Omega 2))] with x hx hsm
  rw [hx, hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.L_pos.le]
  simpa using ha.norm_radialQuasilinearFlux_sub_le
    (W1p.gradient (u.toW1p0 : W1p volume Omega 2) x) 0

/-- Underlying linear functional of `quasilinearWeakOp`. -/
def quasilinearWeakOpLinearMap (a : ℝ → ℝ) {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (u : H10DirichletSpace Omega) :
    H10DirichletSpace Omega →ₗ[ℝ] ℝ where
  toFun v := ∫ x in Omega,
    ⟪radialQuasilinearFlux a (W1p.gradient (u.toW1p0 : W1p volume Omega 2) x),
      W1p.gradient (v.toW1p0 : W1p volume Omega 2) x⟫ ∂volume
  map_add' v w := by
    rw [← integral_add (integrable_radialQuasilinearFlux_inner ha u v)
      (integrable_radialQuasilinearFlux_inner ha u w)]
    refine integral_congr_ae ?_
    have hadd : (W1p.gradient ((v + w).toW1p0 : W1p volume Omega 2) : _ → _) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ W1p.gradient (v.toW1p0 : W1p volume Omega 2) x +
          W1p.gradient (w.toW1p0 : W1p volume Omega 2) x := by
      rw [show W1p.gradient ((v + w).toW1p0 : W1p volume Omega 2) =
          W1p.gradient (v.toW1p0 : W1p volume Omega 2) +
            W1p.gradient (w.toW1p0 : W1p volume Omega 2) from H10DirichletSpace.grad_add v w]
      exact Lp.coeFn_add _ _
    filter_upwards [hadd] with x hx; rw [hx, inner_add_right]
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hsmul : (W1p.gradient ((c • v).toW1p0 : W1p volume Omega 2) : _ → _) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ c • W1p.gradient (v.toW1p0 : W1p volume Omega 2) x := by
      rw [show W1p.gradient ((c • v).toW1p0 : W1p volume Omega 2) =
          c • W1p.gradient (v.toW1p0 : W1p volume Omega 2) from H10DirichletSpace.grad_smul c v]
      exact Lp.coeFn_smul c _
    filter_upwards [hsmul] with x hx; rw [hx, inner_smul_right]

variable [Fact (1 ≤ d)] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))]

/-- The quasilinear weak operator
`(quasilinearWeakOp a ha u) v = ∫ x in Ω, ⟪a(‖∇u(x)‖²) ∇u(x), ∇v(x)⟫ dx`
in `StrongDual ℝ (H10DirichletSpace Omega)`. -/
def quasilinearWeakOp (a : ℝ → ℝ) {α L : ℝ} (ha : IsScalarQuasilinearCoeff a α L)
    (u : H10DirichletSpace Omega) : StrongDual ℝ (H10DirichletSpace Omega) :=
  (quasilinearWeakOpLinearMap a ha u).mkContinuous (L * ‖u‖) fun v ↦ by
    have hflux_mem := memLp_radialQuasilinearFlux_grad ha u
    have hlp_eq : quasilinearWeakOpLinearMap a ha u v =
        ⟪hflux_mem.toLp _, W1p.gradient (v.toW1p0 : W1p volume Omega 2)⟫ := by
      change ∫ x in Omega,
          ⟪radialQuasilinearFlux a (W1p.gradient (u.toW1p0 : W1p volume Omega 2) x),
            W1p.gradient (v.toW1p0 : W1p volume Omega 2) x⟫ ∂volume = _
      rw [L2.inner_def]
      exact integral_congr_ae (hflux_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [Real.norm_eq_abs, hlp_eq]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fluxLp_le ha u) (norm_nonneg _))

@[simp, grind =]
theorem quasilinearWeakOp_apply (a : ℝ → ℝ) {α L : ℝ} (ha : IsScalarQuasilinearCoeff a α L)
    (u v : H10DirichletSpace Omega) :
    quasilinearWeakOp a ha u v =
      ∫ x in Omega,
        ⟪radialQuasilinearFlux a (W1p.gradient (u.toW1p0 : W1p volume Omega 2) x),
          W1p.gradient (v.toW1p0 : W1p volume Omega 2) x⟫ ∂volume := rfl

private lemma quasilinearWeakOp_lipschitz {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (u v w : H10DirichletSpace Omega) :
    |(quasilinearWeakOp a ha u - quasilinearWeakOp a ha v) w| ≤ L * ‖u - v‖ * ‖w‖ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let gu := W1p.gradient (u.toW1p0 : W1p volume Omega 2)
  let gv := W1p.gradient (v.toW1p0 : W1p volume Omega 2)
  let gw := W1p.gradient (w.toW1p0 : W1p volume Omega 2)
  let guv := W1p.gradient ((u - v).toW1p0 : W1p volume Omega 2)
  have hdiff_mem : MemLp (fun x ↦ radialQuasilinearFlux a (gu x) - radialQuasilinearFlux a (gv x))
      2 μ := (memLp_radialQuasilinearFlux_grad ha u).sub (memLp_radialQuasilinearFlux_grad ha v)
  have heq : (quasilinearWeakOp a ha u - quasilinearWeakOp a ha v) w =
      ⟪hdiff_mem.toLp _, gw⟫ := by
    rw [sub_apply, quasilinearWeakOp_apply, quasilinearWeakOp_apply,
      ← integral_sub (integrable_radialQuasilinearFlux_inner ha u w)
        (integrable_radialQuasilinearFlux_inner ha v w), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdiff_mem.coeFn_toLp] with x hx
    rw [hx, inner_sub_left]
  rw [heq]
  have hnorm_diff : ‖hdiff_mem.toLp _‖ ≤ L * ‖u - v‖ := by
    have hL_norm : ‖L • guv‖ = L * ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha.L_pos.le]; rfl
    rw [← hL_norm]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hdiff_mem.coeFn_toLp, grad_sub_ae u v, Lp.coeFn_smul L guv] with x hx hsub hsm
    rw [hx, hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.L_pos.le, hsub]
    exact ha.norm_radialQuasilinearFlux_sub_le (gu x) (gv x)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg gw))

/-- **Strong monotonicity and Lipschitz continuity of `quasilinearWeakOp`** on
`H10DirichletSpace Omega`. -/
theorem IsScalarQuasilinearCoeff.isStronglyMonotoneLipschitzOp_quasilinearWeakOp {a : ℝ → ℝ}
    {α L : ℝ} (ha : IsScalarQuasilinearCoeff a α L) :
    IsStronglyMonotoneLipschitzOp (quasilinearWeakOp (Omega := Omega) a ha) α L where
  alpha_pos := ha.alpha_pos
  alpha_le_L := ha.lt.le
  strongly_monotone u v := by
    rw [sub_apply, quasilinearWeakOp_apply, quasilinearWeakOp_apply,
      ← integral_sub (integrable_radialQuasilinearFlux_inner ha u (u - v))
        (integrable_radialQuasilinearFlux_inner ha v (u - v)),
      H10DirichletSpace.norm_eq_norm_gradient,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
    refine integral_mono_ae
      ((Lp.memLp (W1p.gradient ((u - v).toW1p0 : W1p volume Omega 2))).norm.integrable_sq.const_mul
        α)
      ((integrable_radialQuasilinearFlux_inner ha u (u - v)).sub
        (integrable_radialQuasilinearFlux_inner ha v (u - v))) ?_
    filter_upwards [grad_sub_ae u v] with x hx
    rw [hx, ← inner_sub_left]; exact ha.mul_norm_sq_le_inner_radialQuasilinearFlux_sub _ _
  lipschitz u v w := quasilinearWeakOp_lipschitz ha u v w

/-- The quasilinear energy functional `E(v) = ∫ x in Ω, Φ_a(∇v(x)) dx - F v` on
`H10DirichletSpace Omega`. -/
def quasilinearEnergy (a : ℝ → ℝ) (F : StrongDual ℝ (H10DirichletSpace Omega))
    (v : H10DirichletSpace Omega) : ℝ :=
  (∫ x in Omega, radialQuasilinearPotential a (W1p.gradient (v.toW1p0 : W1p volume Omega 2) x)
    ∂volume) - F v

theorem quasilinearEnergy_def (a : ℝ → ℝ) (F : StrongDual ℝ (H10DirichletSpace Omega))
    (v : H10DirichletSpace Omega) :
    quasilinearEnergy a F v =
      (∫ x in Omega, radialQuasilinearPotential a (W1p.gradient (v.toW1p0 : W1p volume Omega 2) x)
        ∂volume) - F v := rfl

private lemma quasilinearEnergy_sub_eq_bregman_integral {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (W : Submodule ℝ (H10DirichletSpace Omega))
    [CompleteSpace W] (F : StrongDual ℝ (H10DirichletSpace Omega)) (w : W) :
    let uW := zarantonelloSolution W (quasilinearWeakOp a ha)
      ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F
    quasilinearEnergy a F w.1 - quasilinearEnergy a F uW.1 =
      ∫ x in Omega,
        (radialQuasilinearPotential a (W1p.gradient (w.1.toW1p0 : W1p volume Omega 2) x) -
          radialQuasilinearPotential a (W1p.gradient (uW.1.toW1p0 : W1p volume Omega 2) x) -
          ⟪radialQuasilinearFlux a (W1p.gradient (uW.1.toW1p0 : W1p volume Omega 2) x),
            W1p.gradient ((w.1 - uW.1).toW1p0 : W1p volume Omega 2) x⟫) ∂volume := by
  intro uW
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let Φw : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    radialQuasilinearPotential a (W1p.gradient (w.1.toW1p0 : W1p volume Omega 2) x)
  let Φu : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    radialQuasilinearPotential a (W1p.gradient (uW.1.toW1p0 : W1p volume Omega 2) x)
  let pair : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ⟪radialQuasilinearFlux a (W1p.gradient (uW.1.toW1p0 : W1p volume Omega 2) x),
      W1p.gradient ((w.1 - uW.1).toW1p0 : W1p volume Omega 2) x⟫
  have hΦw : Integrable Φw μ := integrable_radialQuasilinearPotential_grad ha w.1
  have hΦu : Integrable Φu μ := integrable_radialQuasilinearPotential_grad ha uW.1
  have hpair : Integrable pair μ := integrable_radialQuasilinearFlux_inner ha uW.1 (w.1 - uW.1)
  have hF_diff : F w.1 - F uW.1 = ∫ x, pair x ∂μ := by
    rw [← map_sub]
    have hspec := zarantonelloSolution_spec W (quasilinearWeakOp a ha)
      ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F (w - uW)
    exact hspec.symm
  have hΦwu : Integrable (fun x ↦ Φw x - Φu x) μ := hΦw.sub hΦu
  have hgoal : quasilinearEnergy a F w.1 - quasilinearEnergy a F uW.1 =
      (∫ x, Φw x ∂μ) - (∫ x, Φu x ∂μ) - (F w.1 - F uW.1) := by
    rw [quasilinearEnergy_def, quasilinearEnergy_def]; ring
  rw [hgoal, hF_diff, ← integral_sub hΦw hΦu, ← integral_sub hΦwu hpair]

/-- **Lower energy minimization bound**: for any complete subspace `W` and any `w : W`,
`(α / 2) * ‖u_W - w‖ ^ 2 ≤ E(w) - E(u_W)`. -/
theorem IsScalarQuasilinearCoeff.quasilinearEnergy_sub_lower {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (W : Submodule ℝ (H10DirichletSpace Omega))
    [CompleteSpace W] (F : StrongDual ℝ (H10DirichletSpace Omega)) (w : W) :
    (α / 2) * ‖(zarantonelloSolution W (quasilinearWeakOp a ha)
        ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 - w.1‖ ^ 2 ≤
      quasilinearEnergy a F w.1 -
        quasilinearEnergy a F (zarantonelloSolution W (quasilinearWeakOp a ha)
          ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 := by
  let uW := zarantonelloSolution W (quasilinearWeakOp a ha)
    ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F
  change (α / 2) * ‖uW.1 - w.1‖ ^ 2 ≤ quasilinearEnergy a F w.1 - quasilinearEnergy a F uW.1
  rw [quasilinearEnergy_sub_eq_bregman_integral ha W F w, norm_sub_rev uW.1 w.1,
    H10DirichletSpace.norm_eq_norm_gradient,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
  refine integral_mono_ae
    ((Lp.memLp
      (W1p.gradient ((w.1 - uW.1).toW1p0 : W1p volume Omega 2))).norm.integrable_sq.const_mul
        (α / 2))
    (((integrable_radialQuasilinearPotential_grad ha w.1).sub
      (integrable_radialQuasilinearPotential_grad ha uW.1)).sub
      (integrable_radialQuasilinearFlux_inner ha uW.1 (w.1 - uW.1))) ?_
  filter_upwards [grad_sub_ae w.1 uW.1] with x hx
  rw [hx]; exact ha.bregman_radialQuasilinearPotential_lower _ _

/-- **Upper energy minimization bound**: for any complete subspace `W` and any `w : W`,
`E(w) - E(u_W) ≤ (L / 2) * ‖u_W - w‖ ^ 2`. -/
theorem IsScalarQuasilinearCoeff.quasilinearEnergy_sub_upper {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L) (W : Submodule ℝ (H10DirichletSpace Omega))
    [CompleteSpace W] (F : StrongDual ℝ (H10DirichletSpace Omega)) (w : W) :
    quasilinearEnergy a F w.1 -
        quasilinearEnergy a F (zarantonelloSolution W (quasilinearWeakOp a ha)
          ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 ≤
      (L / 2) * ‖(zarantonelloSolution W (quasilinearWeakOp a ha)
        ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 - w.1‖ ^ 2 := by
  let uW := zarantonelloSolution W (quasilinearWeakOp a ha)
    ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F
  change quasilinearEnergy a F w.1 - quasilinearEnergy a F uW.1 ≤ (L / 2) * ‖uW.1 - w.1‖ ^ 2
  rw [quasilinearEnergy_sub_eq_bregman_integral ha W F w, norm_sub_rev uW.1 w.1,
    H10DirichletSpace.norm_eq_norm_gradient,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
  refine integral_mono_ae
    (((integrable_radialQuasilinearPotential_grad ha w.1).sub
      (integrable_radialQuasilinearPotential_grad ha uW.1)).sub
      (integrable_radialQuasilinearFlux_inner ha uW.1 (w.1 - uW.1)))
    ((Lp.memLp
      (W1p.gradient ((w.1 - uW.1).toW1p0 : W1p volume Omega 2))).norm.integrable_sq.const_mul
        (L / 2))
    ?_
  filter_upwards [grad_sub_ae w.1 uW.1] with x hx
  rw [hx]; exact ha.bregman_radialQuasilinearPotential_upper _ _

/-- **Finite-horizon monotone-subspace quasi-orthogonality** for scalar quasilinear problems:
`∑ k ∈ Finset.range n, ‖u_{ℓ + k + 1} - u_{ℓ + k}‖ ^ 2 ≤ (L / α) * ‖u_top - u_ℓ‖ ^ 2`. -/
theorem IsScalarQuasilinearCoeff.sum_range_norm_sq_zarantonelloSolution_sub_le {a : ℝ → ℝ}
    {α L : ℝ} (ha : IsScalarQuasilinearCoeff a α L)
    (X : ℕ → Submodule ℝ (H10DirichletSpace Omega)) [∀ k, CompleteSpace (X k)]
    (hmono : Monotone X) (F : StrongDual ℝ (H10DirichletSpace Omega)) (ℓ n : ℕ) :
    ∑ k ∈ Finset.range n,
        ‖(zarantonelloSolution (X (ℓ + k + 1)) (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 -
          (zarantonelloSolution (X (ℓ + k)) (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1‖ ^ 2 ≤
      (L / α) *
        ‖(zarantonelloSolution ⊤ (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 -
          (zarantonelloSolution (X ℓ) (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1‖ ^ 2 := by
  let u : ∀ k, X k := fun k ↦ zarantonelloSolution (X k) (quasilinearWeakOp a ha)
    ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F
  let uTop : (⊤ : Submodule ℝ (H10DirichletSpace Omega)) :=
    zarantonelloSolution ⊤ (quasilinearWeakOp a ha)
      ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F
  have hsum_le : ∑ k ∈ Finset.range n, (α / 2) * ‖(u (ℓ + k + 1)).1 - (u (ℓ + k)).1‖ ^ 2 ≤
      ∑ k ∈ Finset.range n,
        (quasilinearEnergy a F (u (ℓ + k)).1 - quasilinearEnergy a F (u (ℓ + k + 1)).1) :=
    Finset.sum_le_sum fun k _ ↦
      ha.quasilinearEnergy_sub_lower (X (ℓ + k + 1)) F
        ⟨(u (ℓ + k)).1, hmono (Nat.le_succ (ℓ + k)) (u (ℓ + k)).2⟩
  have htele : ∑ k ∈ Finset.range n,
        (quasilinearEnergy a F (u (ℓ + k)).1 - quasilinearEnergy a F (u (ℓ + k + 1)).1) =
      quasilinearEnergy a F (u ℓ).1 - quasilinearEnergy a F (u (ℓ + n)).1 := by
    have h := Finset.sum_range_sub' (fun k ↦ quasilinearEnergy a F (u (ℓ + k)).1) n
    rw [Nat.add_zero] at h
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
    rw [Nat.add_assoc]
  have htop_low : 0 ≤ quasilinearEnergy a F (u (ℓ + n)).1 - quasilinearEnergy a F uTop.1 :=
    (mul_nonneg (half_pos ha.alpha_pos).le (sq_nonneg _)).trans
      (ha.quasilinearEnergy_sub_lower ⊤ F ⟨(u (ℓ + n)).1, trivial⟩)
  have hcomb : (α / 2) * ∑ k ∈ Finset.range n, ‖(u (ℓ + k + 1)).1 - (u (ℓ + k)).1‖ ^ 2 ≤
      (L / 2) * ‖uTop.1 - (u ℓ).1‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range n, (α / 2) * ‖(u (ℓ + k + 1)).1 - (u (ℓ + k)).1‖ ^ 2
        ≤ quasilinearEnergy a F (u ℓ).1 - quasilinearEnergy a F (u (ℓ + n)).1 := by
          rw [← htele]; exact hsum_le
      _ ≤ quasilinearEnergy a F (u ℓ).1 - quasilinearEnergy a F uTop.1 := by linarith
      _ ≤ (L / 2) * ‖uTop.1 - (u ℓ).1‖ ^ 2 :=
          ha.quasilinearEnergy_sub_upper ⊤ F ⟨(u ℓ).1, trivial⟩
  change ∑ k ∈ Finset.range n, ‖(u (ℓ + k + 1)).1 - (u (ℓ + k)).1‖ ^ 2 ≤
    (L / α) * ‖uTop.1 - (u ℓ).1‖ ^ 2
  refine ((le_div_iff₀' (half_pos ha.alpha_pos)).mpr hcomb).trans_eq ?_
  have hαne : α ≠ 0 := ha.alpha_pos.ne'; field_simp [hαne]

/-- **Summability of squared Galerkin increments** along any monotone sequence of complete
subspaces of `H10DirichletSpace Omega`. -/
theorem IsScalarQuasilinearCoeff.summable_norm_sq_zarantonelloSolution_sub {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L)
    (X : ℕ → Submodule ℝ (H10DirichletSpace Omega)) [∀ k, CompleteSpace (X k)]
    (hmono : Monotone X) (F : StrongDual ℝ (H10DirichletSpace Omega)) (ℓ : ℕ) :
    Summable fun k : ℕ ↦
      ‖(zarantonelloSolution (X (ℓ + k + 1)) (quasilinearWeakOp a ha)
          ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 -
        (zarantonelloSolution (X (ℓ + k)) (quasilinearWeakOp a ha)
          ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1‖ ^ 2 :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ ha.sum_range_norm_sq_zarantonelloSolution_sub_le X hmono F ℓ n)

/-- **Infinite-horizon monotone-subspace quasi-orthogonality** (`tsum` form):
`∑' k : ℕ, ‖u_{ℓ + k + 1} - u_{ℓ + k}‖ ^ 2 ≤ (L / α) * ‖u_top - u_ℓ‖ ^ 2`. -/
theorem IsScalarQuasilinearCoeff.tsum_norm_sq_zarantonelloSolution_sub_le {a : ℝ → ℝ} {α L : ℝ}
    (ha : IsScalarQuasilinearCoeff a α L)
    (X : ℕ → Submodule ℝ (H10DirichletSpace Omega)) [∀ k, CompleteSpace (X k)]
    (hmono : Monotone X) (F : StrongDual ℝ (H10DirichletSpace Omega)) (ℓ : ℕ) :
    ∑' k : ℕ,
        ‖(zarantonelloSolution (X (ℓ + k + 1)) (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 -
          (zarantonelloSolution (X (ℓ + k)) (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1‖ ^ 2 ≤
      (L / α) *
        ‖(zarantonelloSolution ⊤ (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1 -
          (zarantonelloSolution (X ℓ) (quasilinearWeakOp a ha)
            ha.isStronglyMonotoneLipschitzOp_quasilinearWeakOp F).1‖ ^ 2 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ ha.sum_range_norm_sq_zarantonelloSolution_sub_le X hmono F ℓ n)

end QuasilinearOperator

end H10Quasilinear

/-! ### 4. Concrete Benchmark Witnesses -/

section BenchmarkWitnesses

/-- The canonical logarithmic scalar nonlinearity `a(r) = 1 + log (1 + max r 0) / (1 + max r 0)`. -/
def benchmarkLogNonlinearity (r : ℝ) : ℝ := 1 + Real.log (1 + max r 0) / (1 + max r 0)

theorem benchmarkLogNonlinearity_def (r : ℝ) :
    benchmarkLogNonlinearity r = 1 + Real.log (1 + max r 0) / (1 + max r 0) := rfl

@[simp, grind =]
theorem benchmarkLogNonlinearity_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    benchmarkLogNonlinearity r = 1 + Real.log (1 + r) / (1 + r) := by
  simp [benchmarkLogNonlinearity_def, max_eq_left hr]

/-- Smoothness witness: `benchmarkLogNonlinearity` is `C¹` on `[0, ∞)`. -/
theorem contDiffOn_benchmarkLogNonlinearity :
    ContDiffOn ℝ 1 benchmarkLogNonlinearity (Set.Ici 0) := by
  have haux : ContDiffOn ℝ 1 (fun r : ℝ ↦ 1 + Real.log (1 + r) / (1 + r)) (Set.Ici 0) := by
    have hlin : ContDiffOn ℝ 1 (fun r : ℝ ↦ 1 + r) (Set.Ici 0) :=
      contDiffOn_const.add contDiffOn_id
    have hpos : ∀ r ∈ Set.Ici (0 : ℝ), 1 + r ≠ 0 := fun r hr ↦ by linarith [Set.mem_Ici.mp hr]
    exact contDiffOn_const.add ((hlin.log hpos).div hlin hpos)
  exact haux.congr fun r hr ↦ benchmarkLogNonlinearity_of_nonneg hr

private lemma log_le_sqrt_sub_one_mul_two {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 2 * (Real.sqrt y - 1) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy0)
  rw [Real.log_sqrt hy0.le] at h1; linarith

/-- Concrete positive witness: `benchmarkLogNonlinearity` satisfies `IsScalarQuasilinearCoeff`
with explicit constants `α = 1 / 2` and `L = 9`. -/
theorem exists_isScalarQuasilinearCoeff_benchmarkLogNonlinearity :
    ∃ α L : ℝ, IsScalarQuasilinearCoeff benchmarkLogNonlinearity α L := by
  refine ⟨1 / 2, 9, by norm_num, by norm_num, contDiffOn_benchmarkLogNonlinearity.continuousOn, ?_⟩
  let φ : ℝ → ℝ := fun t ↦ (1 + Real.log (1 + t ^ 2) / (1 + t ^ 2)) * t
  let φ' : ℝ → ℝ := fun t ↦
    1 + ((1 - t ^ 2) * Real.log (1 + t ^ 2) + 2 * t ^ 2) / (1 + t ^ 2) ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hne : 1 + t ^ 2 ≠ 0 := by positivity
    have hmul := (((h1.log hne).div h1 hne).const_add 1).mul (hasDerivAt_id t)
    refine hmul.congr_deriv ?_
    simp only [Pi.div_apply, id_eq]
    change _ = 1 + ((1 - t ^ 2) * Real.log (1 + t ^ 2) + 2 * t ^ 2) / (1 + t ^ 2) ^ 2
    field_simp [hne]; ring
  have hφ'_bounds : ∀ t : ℝ, 1 / 2 ≤ φ' t ∧ φ' t ≤ 3 := fun t ↦ by
    set r : ℝ := t ^ 2
    have hr0 : 0 ≤ r := sq_nonneg t
    have h1r : 1 ≤ 1 + r := by linarith
    have h1r_pos : 0 < 1 + r := by positivity
    have hlog_nn : 0 ≤ Real.log (1 + r) := Real.log_nonneg h1r
    have hlog_le : Real.log (1 + r) ≤ r := by linarith [Real.log_le_sub_one_of_pos h1r_pos]
    have hnum_low : -(1 / 2 : ℝ) * (1 + r) ^ 2 ≤ (1 - r) * Real.log (1 + r) + 2 * r := by
      by_cases hr1 : r ≤ 1
      · nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) hlog_nn, sq_nonneg (1 + r)]
      · push Not at hr1
        have hsqrt4 : 4 * Real.sqrt (1 + r) ≤ (1 + r) + 4 := by
          have hsq : (4 * Real.sqrt (1 + r)) ^ 2 ≤ ((1 + r) + 4) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h1r_pos.le]; nlinarith [sq_nonneg (r - 3)]
          nlinarith [Real.sqrt_nonneg (1 + r)]
        have hlog4 : Real.log (1 + r) ≤ (1 + r) / 2 := by
          linarith [log_le_sqrt_sub_one_mul_two h1r]
        have hmul_neg : -(r - 1) * ((1 + r) / 2) ≤ -(r - 1) * Real.log (1 + r) := by nlinarith
        have heq : (1 - r) * Real.log (1 + r) = -(r - 1) * Real.log (1 + r) := by ring
        rw [heq]; nlinarith [sq_nonneg r]
    have hnum_high : (1 - r) * Real.log (1 + r) + 2 * r ≤ 2 * (1 + r) ^ 2 := by
      nlinarith [mul_nonneg hr0 hlog_nn, sq_nonneg r]
    have hden_pos : 0 < (1 + r) ^ 2 := sq_pos_of_pos h1r_pos
    refine ⟨?_, ?_⟩
    · change 1 / 2 ≤ 1 + ((1 - r) * Real.log (1 + r) + 2 * r) / (1 + r) ^ 2
      linarith [(le_div_iff₀ hden_pos).mpr hnum_low]
    · change 1 + ((1 - r) * Real.log (1 + r) + 2 * r) / (1 + r) ^ 2 ≤ 3
      linarith [(div_le_iff₀ hden_pos).mpr hnum_high]
  intro s t _ hst
  have hdiff_φ : Differentiable ℝ φ := fun x ↦ (hderiv x).differentiableAt
  rw [benchmarkLogNonlinearity_of_nonneg (sq_nonneg s),
    benchmarkLogNonlinearity_of_nonneg (sq_nonneg t)]
  refine ⟨mul_sub_le_image_sub_of_le_deriv hdiff_φ
      (fun x ↦ by rw [(hderiv x).deriv]; exact (hφ'_bounds x).1) hst, ?_⟩
  simpa [show (9 : ℝ) / 3 = 3 by norm_num] using image_sub_le_mul_sub_of_deriv_le hdiff_φ
    (fun x ↦ by rw [(hderiv x).deriv]; exact (hφ'_bounds x).2) hst

/-- Positive constant-coefficient witness: `a(r) = 1` satisfies `IsScalarQuasilinearCoeff` with
`α = 1` and `L = 3`. -/
theorem isScalarQuasilinearCoeff_const_one :
    IsScalarQuasilinearCoeff (fun _ : ℝ ↦ (1 : ℝ)) 1 3 where
  alpha_pos := zero_lt_one; L_pos := by norm_num
  continuousOn_Ici := continuousOn_const
  growth_bounds _ _ _ _ := by constructor <;> linarith

/-- Negative witness: `a(r) = -1` fails `IsScalarQuasilinearCoeff` for every `α, L : ℝ`. -/
theorem not_isScalarQuasilinearCoeff_const_neg_one (α L : ℝ) :
    ¬ IsScalarQuasilinearCoeff (fun _ : ℝ ↦ (-1 : ℝ)) α L := by
  intro h; linarith [(h.bounds_of_nonneg le_rfl).1, h.alpha_pos]

end BenchmarkWitnesses

/-! ### 5. Abstract Estimator Quasi-Monotonicity -/

section EstimatorQuasiMonotonicity

variable {ι V : Type*} [NormedAddCommGroup V]

private lemma estimator_fine_le_coarse_add_stab [DecidableEq ι]
    {T_H T_h : Finset ι} {η_H η_h : Finset ι → V → ℝ} {u_H u_h : V}
    {C_stab q_red : ℝ} (hq_le : q_red ≤ 1)
    (hηH_nn : ∀ U : Finset ι, 0 ≤ η_H U u_H) (hηh_nn : ∀ U : Finset ι, 0 ≤ η_h U u_H)
    (hsplit_H : η_H T_H u_H ^ 2 = η_H (T_h ∩ T_H) u_H ^ 2 + η_H (T_H \ T_h) u_H ^ 2)
    (hsplit_h : η_h T_h u_H ^ 2 = η_h (T_h ∩ T_H) u_H ^ 2 + η_h (T_h \ T_H) u_H ^ 2)
    (hstab_global : η_h T_h u_h - η_h T_h u_H ≤ C_stab * ‖u_h - u_H‖)
    (hstab_inter : η_h (T_h ∩ T_H) u_H ≤ η_H (T_h ∩ T_H) u_H)
    (hred : η_h (T_h \ T_H) u_H ≤ q_red * η_H (T_H \ T_h) u_H) :
    η_h T_h u_h ≤ η_H T_H u_H + C_stab * ‖u_h - u_H‖ := by
  have h1 : η_h (T_h ∩ T_H) u_H ^ 2 ≤ η_H (T_h ∩ T_H) u_H ^ 2 := by
    nlinarith [hηh_nn (T_h ∩ T_H), hηH_nn (T_h ∩ T_H)]
  have h2 : η_h (T_h \ T_H) u_H ≤ η_H (T_H \ T_h) u_H :=
    hred.trans ((mul_le_mul_of_nonneg_right hq_le (hηH_nn (T_H \ T_h))).trans_eq (one_mul _))
  have h3 : η_h (T_h \ T_H) u_H ^ 2 ≤ η_H (T_H \ T_h) u_H ^ 2 := by
    nlinarith [hηh_nn (T_h \ T_H), hηH_nn (T_H \ T_h)]
  have hsq : η_h T_h u_H ^ 2 ≤ η_H T_H u_H ^ 2 := by rw [hsplit_h, hsplit_H]; linarith
  linarith [(sq_le_sq₀ (hηh_nn T_h) (hηH_nn T_H)).mp hsq]

/-- **Quasi-monotonicity via discrete reliability `(A3⁺)`**: stability `(A1)`, reduction `(A2)`
with `q_red ≤ 1`, and discrete reliability `‖u_h - u_H‖ ≤ C_drel * η_H T_H u_H` imply
`η_h T_h u_h ≤ (1 + C_stab * C_drel) * η_H T_H u_H`. -/
theorem estimator_quasi_monotone_drel [DecidableEq ι]
    {T_H T_h : Finset ι} {η_H η_h : Finset ι → V → ℝ} {u_H u_h : V}
    {C_stab q_red C_drel : ℝ} (hC_stab : 0 ≤ C_stab) (hq_le : q_red ≤ 1)
    (hηH_nn : ∀ U : Finset ι, 0 ≤ η_H U u_H) (hηh_nn : ∀ U : Finset ι, 0 ≤ η_h U u_H)
    (hsplit_H : η_H T_H u_H ^ 2 = η_H (T_h ∩ T_H) u_H ^ 2 + η_H (T_H \ T_h) u_H ^ 2)
    (hsplit_h : η_h T_h u_H ^ 2 = η_h (T_h ∩ T_H) u_H ^ 2 + η_h (T_h \ T_H) u_H ^ 2)
    (hstab_global : η_h T_h u_h - η_h T_h u_H ≤ C_stab * ‖u_h - u_H‖)
    (hstab_inter : η_h (T_h ∩ T_H) u_H ≤ η_H (T_h ∩ T_H) u_H)
    (hred : η_h (T_h \ T_H) u_H ≤ q_red * η_H (T_H \ T_h) u_H)
    (hdrel : ‖u_h - u_H‖ ≤ C_drel * η_H T_H u_H) :
    η_h T_h u_h ≤ (1 + C_stab * C_drel) * η_H T_H u_H := by
  have hbase := estimator_fine_le_coarse_add_stab hq_le hηH_nn hηh_nn
    hsplit_H hsplit_h hstab_global hstab_inter hred
  linarith [mul_le_mul_of_nonneg_left hdrel hC_stab]

/-- **Quasi-monotonicity via reliability `(A3)` and Céa quasi-optimality**: stability `(A1)`,
reduction `(A2)` with `q_red ≤ 1`, reliability `‖u_star - u_H‖ ≤ C_rel * η_H T_H u_H`, and
quasi-optimality `‖u_star - u_h‖ ≤ C_Cea * ‖u_star - u_H‖` imply
`η_h T_h u_h ≤ (1 + C_stab * (1 + C_Cea) * C_rel) * η_H T_H u_H`. -/
theorem estimator_quasi_monotone_rel [DecidableEq ι]
    {T_H T_h : Finset ι} {η_H η_h : Finset ι → V → ℝ} {u_star u_H u_h : V}
    {C_stab q_red C_rel C_Cea : ℝ} (hC_stab : 0 ≤ C_stab) (hC_Cea : 0 ≤ C_Cea) (hq_le : q_red ≤ 1)
    (hηH_nn : ∀ U : Finset ι, 0 ≤ η_H U u_H) (hηh_nn : ∀ U : Finset ι, 0 ≤ η_h U u_H)
    (hsplit_H : η_H T_H u_H ^ 2 = η_H (T_h ∩ T_H) u_H ^ 2 + η_H (T_H \ T_h) u_H ^ 2)
    (hsplit_h : η_h T_h u_H ^ 2 = η_h (T_h ∩ T_H) u_H ^ 2 + η_h (T_h \ T_H) u_H ^ 2)
    (hstab_global : η_h T_h u_h - η_h T_h u_H ≤ C_stab * ‖u_h - u_H‖)
    (hstab_inter : η_h (T_h ∩ T_H) u_H ≤ η_H (T_h ∩ T_H) u_H)
    (hred : η_h (T_h \ T_H) u_H ≤ q_red * η_H (T_H \ T_h) u_H)
    (hrel : ‖u_star - u_H‖ ≤ C_rel * η_H T_H u_H)
    (hCea : ‖u_star - u_h‖ ≤ C_Cea * ‖u_star - u_H‖) :
    η_h T_h u_h ≤ (1 + C_stab * (1 + C_Cea) * C_rel) * η_H T_H u_H := by
  have hbase := estimator_fine_le_coarse_add_stab hq_le hηH_nn hηh_nn
    hsplit_H hsplit_h hstab_global hstab_inter hred
  have htri : ‖u_h - u_H‖ ≤ ‖u_star - u_h‖ + ‖u_star - u_H‖ := by
    have heq : u_h - u_H = (u_star - u_H) - (u_star - u_h) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hdiff : ‖u_h - u_H‖ ≤ (1 + C_Cea) * (C_rel * η_H T_H u_H) :=
    (show ‖u_h - u_H‖ ≤ (1 + C_Cea) * ‖u_star - u_H‖ by linarith).trans
      (mul_le_mul_of_nonneg_left hrel (by linarith))
  linarith [mul_le_mul_of_nonneg_left hdiff hC_stab]

/-- **Combined estimator quasi-monotonicity**: when both discrete reliability `(A3⁺)` and
reliability `(A3)` with Céa quasi-optimality hold alongside `(A1)` and `(A2)`, the fine estimator
is bounded by `min (1 + C_stab * (1 + C_Cea) * C_rel) (1 + C_stab * C_drel) * η_H T_H u_H`. -/
theorem estimator_quasi_monotone_min [DecidableEq ι]
    {T_H T_h : Finset ι} {η_H η_h : Finset ι → V → ℝ} {u_star u_H u_h : V}
    {C_stab q_red C_rel C_Cea C_drel : ℝ}
    (hC_stab : 0 ≤ C_stab) (hC_Cea : 0 ≤ C_Cea) (hq_le : q_red ≤ 1)
    (hηH_nn : ∀ U : Finset ι, 0 ≤ η_H U u_H) (hηh_nn : ∀ U : Finset ι, 0 ≤ η_h U u_H)
    (hsplit_H : η_H T_H u_H ^ 2 = η_H (T_h ∩ T_H) u_H ^ 2 + η_H (T_H \ T_h) u_H ^ 2)
    (hsplit_h : η_h T_h u_H ^ 2 = η_h (T_h ∩ T_H) u_H ^ 2 + η_h (T_h \ T_H) u_H ^ 2)
    (hstab_global : η_h T_h u_h - η_h T_h u_H ≤ C_stab * ‖u_h - u_H‖)
    (hstab_inter : η_h (T_h ∩ T_H) u_H ≤ η_H (T_h ∩ T_H) u_H)
    (hred : η_h (T_h \ T_H) u_H ≤ q_red * η_H (T_H \ T_h) u_H)
    (hrel : ‖u_star - u_H‖ ≤ C_rel * η_H T_H u_H)
    (hCea : ‖u_star - u_h‖ ≤ C_Cea * ‖u_star - u_H‖)
    (hdrel : ‖u_h - u_H‖ ≤ C_drel * η_H T_H u_H) :
    η_h T_h u_h ≤
      min (1 + C_stab * (1 + C_Cea) * C_rel) (1 + C_stab * C_drel) * η_H T_H u_H := by
  rw [min_mul_of_nonneg _ _ (hηH_nn T_H), le_min_iff]
  exact ⟨estimator_quasi_monotone_rel hC_stab hC_Cea hq_le hηH_nn hηh_nn
      hsplit_H hsplit_h hstab_global hstab_inter hred hrel hCea,
    estimator_quasi_monotone_drel hC_stab hq_le hηH_nn hηh_nn
      hsplit_H hsplit_h hstab_global hstab_inter hred hdrel⟩

end EstimatorQuasiMonotonicity

end FiniteElement
