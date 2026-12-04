/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Bimodule
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Quantum Sobolev Spaces on Trace-Class Operators

Two-sided weighted quantum Sobolev spaces on `PaperLib.OperatorIdeal.TraceClassEnd H` associated
with a semibounded self-adjoint Hamiltonian `T : H →ₗ.[ℂ] H` (`T ≥ -h₀ I`) on a complete complex
Hilbert space `H`. Writing `H_shift = T + (h₀ + 1) I ≥ I`, the bounded inverse fractional powers
`H_shift ^ (-δ)` (`δ ≥ 0`) form a commuting semigroup of positive self-adjoint contractions with
trivial kernel and dense range. Sandwiching trace-class operators by `H_shift ^ (-δ₁)` and
`H_shift ^ (-δ₂)` defines an injective contraction `quantumSobolevInv`, whose range is the
quantum Sobolev domain `quantumSobolevDomain`, equipped with the weighting equivalence
`quantumSobolevEquiv`, weighting map `quantumSobolevOp`, Sobolev norm `quantumSobolevNorm`,
two-sided sandwich `quantumSobolevSandwich`, and energy-constrained states
`energyConstrainedStates`. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.OperatorIdeal.shiftedHamiltonian`,
  `PaperLib.OperatorIdeal.isSelfAdjoint_shiftedHamiltonian`,
  `PaperLib.OperatorIdeal.hasLowerBound_one_shiftedHamiltonian`,
  `PaperLib.OperatorIdeal.isNonnegative_shiftedHamiltonian`.
- `PaperLib.OperatorIdeal.shiftedInvRpowSymbol`,
  `PaperLib.OperatorIdeal.shiftedInvRpowSymbol_def`,
  `PaperLib.OperatorIdeal.shiftedHamiltonianInvRpow`,
  `PaperLib.OperatorIdeal.shiftedHamiltonianInvRpow_nonneg`,
  `PaperLib.OperatorIdeal.norm_shiftedHamiltonianInvRpow_le_one`,
  `PaperLib.OperatorIdeal.shiftedHamiltonianInvRpow_add`,
  `PaperLib.OperatorIdeal.shiftedHamiltonianInvRpow_injective`,
  `PaperLib.OperatorIdeal.shiftedHamiltonianInvRpow_denseRange`,
  `PaperLib.OperatorIdeal.shiftedHamiltonianInvRpow_apply_eigenbasis`.
- `PaperLib.OperatorIdeal.quantumSobolevInv`,
  `PaperLib.OperatorIdeal.quantumSobolevInv_comp`,
  `PaperLib.OperatorIdeal.quantumSobolevInv_injective`,
  `PaperLib.OperatorIdeal.quantumSobolevDomain`,
  `PaperLib.OperatorIdeal.quantumSobolevDomain_mono`.
- `PaperLib.OperatorIdeal.quantumSobolevEquiv`,
  `PaperLib.OperatorIdeal.quantumSobolevOp`,
  `PaperLib.OperatorIdeal.quantumSobolevNorm`,
  `PaperLib.OperatorIdeal.norm_le_quantumSobolevNorm`,
  `PaperLib.OperatorIdeal.isClosed_graph_quantumSobolevOp`.
- `PaperLib.OperatorIdeal.quantumSobolevSandwich`,
  `PaperLib.OperatorIdeal.quantumSobolevSandwich_eq_sandwichCLM`,
  `PaperLib.OperatorIdeal.norm_quantumSobolevSandwich_le`.
- `PaperLib.OperatorIdeal.energyConstrainedStates`,
  `PaperLib.OperatorIdeal.energyConstrainedStates_subset_domain`,
  `PaperLib.OperatorIdeal.energyConstrainedStates_mono`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.OperatorIdeal

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Shifted semibounded Hamiltonian -/

/-- The shifted Hamiltonian `T + (h₀ + 1) I` associated with `T ≥ -h₀ I`. -/
def shiftedHamiltonian (T : H →ₗ.[ℂ] H) (h₀ : ℝ) : H →ₗ.[ℂ] H :=
  T.addBounded (((h₀ + 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H))

omit [CompleteSpace H] in
/-- Unfolding identity for `shiftedHamiltonian`. -/
theorem shiftedHamiltonian_def (T : H →ₗ.[ℂ] H) (h₀ : ℝ) :
    shiftedHamiltonian T h₀ = T.addBounded (((h₀ + 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by rfl

omit [CompleteSpace H] in
/-- The domain of `shiftedHamiltonian T h₀` coincides with `T.domain`. -/
@[simp]
theorem shiftedHamiltonian_domain (T : H →ₗ.[ℂ] H) (h₀ : ℝ) :
    (shiftedHamiltonian T h₀).domain = T.domain := by
  rw [shiftedHamiltonian_def, LinearPMap.addBounded_domain]

omit [CompleteSpace H] in
/-- Pointwise action of `shiftedHamiltonian T h₀` on its domain. -/
@[simp]
theorem shiftedHamiltonian_apply (T : H →ₗ.[ℂ] H) (h₀ : ℝ)
    (x : (shiftedHamiltonian T h₀).domain) :
    shiftedHamiltonian T h₀ x =
      T ⟨(x : H), (shiftedHamiltonian_domain T h₀) ▸ x.2⟩ + ((h₀ + 1 : ℝ) : ℂ) • (x : H) := by
  exact LinearPMap.addBounded_apply T (((h₀ + 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ⟨(x : H), x.2⟩

/-- Shifting a self-adjoint operator by a real multiple of `1` preserves self-adjointness. -/
theorem isSelfAdjoint_shiftedHamiltonian {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (h₀ : ℝ) :
    IsSelfAdjoint (shiftedHamiltonian T h₀) := by
  rw [shiftedHamiltonian_def]
  refine LinearPMap.isSelfAdjoint_addBounded hT ?_
  change star (((h₀ + 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) = ((h₀ + 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  simp

omit [CompleteSpace H] in
/-- If `T.HasLowerBound (-h₀)`, then `(shiftedHamiltonian T h₀).HasLowerBound 1`. -/
theorem hasLowerBound_one_shiftedHamiltonian {T : H →ₗ.[ℂ] H} {h₀ : ℝ}
    (h_lb : T.HasLowerBound (-h₀)) : (shiftedHamiltonian T h₀).HasLowerBound 1 := by
  rw [LinearPMap.hasLowerBound_def] at h_lb ⊢
  intro x
  have hx := h_lb ⟨(x : H), (shiftedHamiltonian_domain T h₀) ▸ x.2⟩
  rw [shiftedHamiltonian_apply, inner_add_right, inner_smul_right,
    RCLike.re_to_complex, Complex.add_re, Complex.mul_re]
  rw [RCLike.re_to_complex] at hx
  have hinner : ⟪(x : H), (x : H)⟫_ℂ = ((‖(x : H)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hinner]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  linarith

omit [CompleteSpace H] in
/-- If `T.HasLowerBound (-h₀)`, then `shiftedHamiltonian T h₀` is nonnegative. -/
theorem isNonnegative_shiftedHamiltonian {T : H →ₗ.[ℂ] H} {h₀ : ℝ}
    (h_lb : T.HasLowerBound (-h₀)) : (shiftedHamiltonian T h₀).IsNonnegative :=
  (hasLowerBound_one_shiftedHamiltonian h_lb).isNonnegative zero_le_one

/-! ### Bounded Borel symbol for inverse fractional powers -/

private lemma continuous_shiftedInvRpow (h₀ δ : ℝ) :
    Continuous (fun r : ℝ ↦ (((max (r + h₀ + 1) 1) ^ (-δ) : ℝ) : ℂ)) := by
  have hbase : Continuous (fun r : ℝ ↦ max (r + h₀ + 1) 1) :=
    ((continuous_id.add continuous_const).add continuous_const).max continuous_const
  exact Complex.continuous_ofReal.comp
    (hbase.rpow_const fun r ↦ Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))

private lemma norm_shiftedInvRpow_le_one (h₀ δ : ℝ) (hδ : 0 ≤ δ) (r : ℝ) :
    ‖(((max (r + h₀ + 1) 1) ^ (-δ) : ℝ) : ℂ)‖ ≤ 1 := by
  have hge : (1 : ℝ) ≤ max (r + h₀ + 1) 1 := le_max_right _ _
  have hpos : (0 : ℝ) < max (r + h₀ + 1) 1 := lt_of_lt_of_le zero_lt_one hge
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hge (neg_nonpos.mpr hδ)

/-- Bounded Borel symbol `r ↦ (max (r + h₀ + 1) 1) ^ (-δ)` for `δ ≥ 0`. -/
def shiftedInvRpowSymbol (h₀ δ : ℝ) (hδ : 0 ≤ δ) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ (((max (r + h₀ + 1) 1) ^ (-δ) : ℝ) : ℂ))
    (continuous_shiftedInvRpow h₀ δ).measurable
    ⟨1, zero_le_one, norm_shiftedInvRpow_le_one h₀ δ hδ⟩

/-- Unfolding identity for `shiftedInvRpowSymbol`. -/
theorem shiftedInvRpowSymbol_def (h₀ δ : ℝ) (hδ : 0 ≤ δ) :
    shiftedInvRpowSymbol h₀ δ hδ =
      TauCeti.BoundedBorelFunction.ofFunction
        (fun r : ℝ ↦ (((max (r + h₀ + 1) 1) ^ (-δ) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp
          ((((continuous_id.add continuous_const).add continuous_const).max
            continuous_const).rpow_const fun _ ↦
              Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))).measurable
        ⟨1, zero_le_one, fun _ ↦
          ((Complex.norm_real _).trans
            (Real.norm_of_nonneg (Real.rpow_nonneg
              (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le _))).trans_le
            (Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _)
              (neg_nonpos.mpr hδ))⟩ := by rfl

/-- Pointwise evaluation of `shiftedInvRpowSymbol`. -/
@[simp]
theorem shiftedInvRpowSymbol_apply (h₀ δ : ℝ) (hδ : 0 ≤ δ) (r : ℝ) :
    shiftedInvRpowSymbol h₀ δ hδ r = (((max (r + h₀ + 1) 1) ^ (-δ) : ℝ) : ℂ) := by
  exact TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- At `δ = 0`, `shiftedInvRpowSymbol` equals `1`. -/
@[simp]
theorem shiftedInvRpowSymbol_zero (h₀ : ℝ) : shiftedInvRpowSymbol h₀ 0 le_rfl = 1 := by
  ext r; simp

/-- Additive exponent law for `shiftedInvRpowSymbol`. -/
theorem shiftedInvRpowSymbol_add (h₀ : ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    shiftedInvRpowSymbol h₀ (δ₁ + δ₂) (add_nonneg hδ₁ hδ₂) =
      shiftedInvRpowSymbol h₀ δ₁ hδ₁ * shiftedInvRpowSymbol h₀ δ₂ hδ₂ := by
  ext r
  have hpos : (0 : ℝ) < max (r + h₀ + 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  simp [Real.rpow_add hpos, Complex.ofReal_mul, mul_comm]

/-- `shiftedInvRpowSymbol` is real-valued, hence self-adjoint. -/
@[simp]
theorem star_shiftedInvRpowSymbol (h₀ δ : ℝ) (hδ : 0 ≤ δ) :
    star (shiftedInvRpowSymbol h₀ δ hδ) = shiftedInvRpowSymbol h₀ δ hδ := by
  ext r; simp

/-! ### Bounded inverse fractional powers of the shifted Hamiltonian -/

/-- Bounded inverse fractional power `(T + (h₀ + 1) I) ^ (-δ)` (`δ ≥ 0`) defined via the real
spectral projection-valued measure of `T`. -/
def shiftedHamiltonianInvRpow (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (_h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) : H →L[ℂ] H :=
  (T.realSpectralPVM hT).integral (shiftedInvRpowSymbol h₀ δ hδ)

/-- Unfolding identity for `shiftedHamiltonianInvRpow`. -/
theorem shiftedHamiltonianInvRpow_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) :
    shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ =
      (T.realSpectralPVM hT).integral (shiftedInvRpowSymbol h₀ δ hδ) := by rfl

/-- Every inverse fractional power `shiftedHamiltonianInvRpow` is self-adjoint. -/
theorem isSelfAdjoint_shiftedHamiltonianInvRpow (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) :
    IsSelfAdjoint (shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ) := by
  rw [shiftedHamiltonianInvRpow_def]
  change star ((T.realSpectralPVM hT).integral (shiftedInvRpowSymbol h₀ δ hδ)) = _
  rw [← map_star, star_shiftedInvRpowSymbol]

/-- At `δ = 0`, `shiftedHamiltonianInvRpow` is `1`. -/
@[simp]
theorem shiftedHamiltonianInvRpow_zero (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) :
    shiftedHamiltonianInvRpow T hT h₀ h_lb 0 le_rfl = 1 := by
  rw [shiftedHamiltonianInvRpow_def, shiftedInvRpowSymbol_zero, map_one]

/-- Semigroup law for `shiftedHamiltonianInvRpow`. -/
theorem shiftedHamiltonianInvRpow_add (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    shiftedHamiltonianInvRpow T hT h₀ h_lb (δ₁ + δ₂) (add_nonneg hδ₁ hδ₂) =
      shiftedHamiltonianInvRpow T hT h₀ h_lb δ₁ hδ₁ ∘L
        shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂ := by
  rw [shiftedHamiltonianInvRpow_def, shiftedHamiltonianInvRpow_def, shiftedHamiltonianInvRpow_def,
    shiftedInvRpowSymbol_add, map_mul]
  rfl

/-- Every inverse fractional power `shiftedHamiltonianInvRpow` is a positive bounded operator. -/
theorem shiftedHamiltonianInvRpow_nonneg (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ := by
  have hhalf : 0 ≤ δ / 2 := div_nonneg hδ zero_le_two
  have hsym : shiftedInvRpowSymbol h₀ δ hδ =
      star (shiftedInvRpowSymbol h₀ (δ / 2) hhalf) * shiftedInvRpowSymbol h₀ (δ / 2) hhalf := by
    ext r
    have hpos : (0 : ℝ) < max (r + h₀ + 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    simp only [shiftedInvRpowSymbol_apply, TauCeti.BoundedBorelFunction.mul_apply,
      TauCeti.BoundedBorelFunction.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, show -(δ / 2) + -(δ / 2) = -δ by ring]
  rw [shiftedHamiltonianInvRpow_def, hsym, map_mul, map_star]
  exact star_mul_self_nonneg _

/-- Operator-norm contractivity `‖(T + (h₀ + 1) I) ^ (-δ)‖ ≤ 1`. -/
theorem norm_shiftedHamiltonianInvRpow_le_one (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ‖ ≤ 1 := by
  rw [shiftedHamiltonianInvRpow_def]
  exact (T.realSpectralPVM hT).norm_integral_le zero_le_one fun r ↦ by
    rw [shiftedInvRpowSymbol_apply]; exact norm_shiftedInvRpow_le_one h₀ δ hδ r

/-- Inverse fractional powers for different exponents commute. -/
theorem shiftedHamiltonianInvRpow_commute (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    Commute (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₁ hδ₁)
      (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂) := by
  rw [Commute, SemiconjBy, shiftedHamiltonianInvRpow_def, shiftedHamiltonianInvRpow_def,
    ← map_mul, ← map_mul, mul_comm]

/-- Every inverse fractional power `shiftedHamiltonianInvRpow` is injective. -/
theorem shiftedHamiltonianInvRpow_injective (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) :
    Function.Injective (shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [shiftedHamiltonianInvRpow_def, TauCeti.ProjValMeasure.integral_apply_eq_zero_iff] at hx
  have hne : ∀ r : ℝ, shiftedInvRpowSymbol h₀ δ hδ r ≠ 0 := fun r ↦ by
    rw [shiftedInvRpowSymbol_apply]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _))
  have huniv : ((T.realSpectralPVM hT).diag x) Set.univ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hx
    have hset : {r : ℝ | ¬ shiftedInvRpowSymbol h₀ δ hδ r = 0} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hne
    change ((T.realSpectralPVM hT).diag x) {r : ℝ | ¬ shiftedInvRpowSymbol h₀ δ hδ r = 0} = 0 at hx
    rwa [hset] at hx
  rw [(T.realSpectralPVM hT).diag_univ x] at huniv
  exact eNorm_eq_zero.mp (by simpa [pow_eq_zero_iff (by norm_num : 2 ≠ 0)] using huniv)

/-- Every inverse fractional power `shiftedHamiltonianInvRpow` has dense range in `H`. -/
theorem shiftedHamiltonianInvRpow_denseRange (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) :
    DenseRange (shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ) := by
  set A := shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ
  have hsa : IsSelfAdjoint A := isSelfAdjoint_shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ
  have hinj : Function.Injective A := shiftedHamiltonianInvRpow_injective T hT h₀ h_lb δ hδ
  have hbot : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_zero : A v = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have hmem := (Submodule.mem_orthogonal _ v).mp hv (A (A v)) ⟨A v, rfl⟩
      have hadj : ContinuousLinearMap.adjoint A = A := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
      rwa [← ContinuousLinearMap.adjoint_inner_right, hadj] at hmem
    exact hinj (by simpa using hv_zero)
  have htop : (LinearMap.range A.toLinearMap).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hbot
  intro y
  have hy : y ∈ ((LinearMap.range A.toLinearMap).topologicalClosure : Set H) := by
    rw [htop]; trivial
  simpa [Submodule.topologicalClosure_coe, LinearMap.coe_range] using hy

/-- Eigenbasis action of `shiftedHamiltonianInvRpow` on an orthonormal eigenbasis `(e i)`. -/
theorem shiftedHamiltonianInvRpow_apply_eigenbasis {ι : Type*} {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (h₀ : ℝ) (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ)
    (e : HilbertBasis ι ℂ H) {E : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ T.domain, T ⟨e i, h⟩ = (E i : ℂ) • e i) (i : ι) :
    shiftedHamiltonianInvRpow T hT h₀ h_lb δ hδ (e i) =
      (((E i + h₀ + 1) ^ (-δ) : ℝ) : ℂ) • e i := by
  rw [shiftedHamiltonianInvRpow_def, LinearPMap.integral_realSpectralPVM_eigenbasis hT e he,
    shiftedInvRpowSymbol_apply]
  obtain ⟨hmem, heq⟩ := he i
  have hlb_i := (LinearPMap.hasLowerBound_def T (-h₀)).mp h_lb ⟨e i, hmem⟩
  have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
  have hinner : ⟪e i, e i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  rw [heq, inner_smul_right, RCLike.re_to_complex, Complex.mul_re, hinner, hnorm] at hlb_i
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    mul_one, mul_zero, sub_zero, one_pow] at hlb_i
  rw [max_eq_left (by linarith : (1 : ℝ) ≤ E i + h₀ + 1)]

/-! ### Two-sided inverse quantum Sobolev superoperator -/

/-- Contractive two-sided inverse quantum Sobolev superoperator
`ρ ↦ (T + (h₀ + 1) I) ^ (-δ₁) ρ (T + (h₀ + 1) I) ^ (-δ₂)` on
`PaperLib.OperatorIdeal.TraceClassEnd H`. -/
def quantumSobolevInv (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  sandwichCLM
    (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₁ hδ₁)
    (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂)

/-- Unfolding identity for `quantumSobolevInv`. -/
theorem quantumSobolevInv_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ =
      sandwichCLM
        (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₁ hδ₁)
        (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂) := by rfl

/-- Underlying bounded operator of `quantumSobolevInv`. -/
@[simp]
theorem toContinuousLinearMap_quantumSobolevInv (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (ρ : TraceClassEnd H) :
    (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ ρ).toContinuousLinearMap =
      shiftedHamiltonianInvRpow T hT h₀ h_lb δ₁ hδ₁ ∘L
        ρ.toContinuousLinearMap ∘L shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂ := by
  rw [quantumSobolevInv_def]; exact toContinuousLinearMap_sandwichCLM ..

/-- Superoperator-norm contractivity `‖quantumSobolevInv ...‖ ≤ 1`. -/
theorem norm_quantumSobolevInv_le_one (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    ‖quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂‖ ≤ 1 := by
  rw [quantumSobolevInv_def]
  calc ‖sandwichCLM (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₁ hδ₁)
          (shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂)‖
      ≤ ‖shiftedHamiltonianInvRpow T hT h₀ h_lb δ₁ hδ₁‖ *
          ‖shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂‖ := norm_sandwichCLM_le _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_shiftedHamiltonianInvRpow_le_one T hT h₀ h_lb δ₁ hδ₁)
        (norm_shiftedHamiltonianInvRpow_le_one T hT h₀ h_lb δ₂ hδ₂) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- At `(0, 0)`, `quantumSobolevInv` is the identity superoperator. -/
@[simp]
theorem quantumSobolevInv_zero_zero (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) :
    quantumSobolevInv T hT h₀ h_lb 0 0 le_rfl le_rfl =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  rw [quantumSobolevInv_def, shiftedHamiltonianInvRpow_zero, sandwichCLM_one_one]

/-- Two-parameter semigroup composition law for `quantumSobolevInv`. -/
theorem quantumSobolevInv_comp (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₁' : 0 ≤ δ₁') (hδ₂' : 0 ≤ δ₂') :
    (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).comp
        (quantumSobolevInv T hT h₀ h_lb δ₁' δ₂' hδ₁' hδ₂') =
      quantumSobolevInv T hT h₀ h_lb (δ₁ + δ₁') (δ₂ + δ₂')
        (add_nonneg hδ₁ hδ₁') (add_nonneg hδ₂ hδ₂') := by
  rw [quantumSobolevInv_def, quantumSobolevInv_def, quantumSobolevInv_def,
    sandwichCLM_comp, ← shiftedHamiltonianInvRpow_add T hT h₀ h_lb hδ₁ hδ₁']
  have hright : shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂' hδ₂' ∘L
        shiftedHamiltonianInvRpow T hT h₀ h_lb δ₂ hδ₂ =
      shiftedHamiltonianInvRpow T hT h₀ h_lb (δ₂ + δ₂') (add_nonneg hδ₂ hδ₂') := by
    rw [shiftedHamiltonianInvRpow_add T hT h₀ h_lb hδ₂ hδ₂']
    exact (shiftedHamiltonianInvRpow_commute T hT h₀ h_lb hδ₂' hδ₂).eq
  rw [hright]

/-- The inverse quantum Sobolev superoperator `quantumSobolevInv` is injective. -/
theorem quantumSobolevInv_injective (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    Function.Injective (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) := by
  rw [injective_iff_map_eq_zero]
  intro ρ hρ
  have hclm : (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ ρ).toContinuousLinearMap = 0 := by
    rw [hρ]; rfl
  rw [toContinuousLinearMap_quantumSobolevInv] at hclm
  have hdense := shiftedHamiltonianInvRpow_denseRange T hT h₀ h_lb δ₂ hδ₂
  have hinj := shiftedHamiltonianInvRpow_injective T hT h₀ h_lb δ₁ hδ₁
  have hfun : (ρ.toContinuousLinearMap : H → H) = (0 : H →L[ℂ] H) :=
    hdense.equalizer ρ.toContinuousLinearMap.continuous continuous_const (funext fun v ↦
      hinj (by simpa using DFunLike.congr_fun hclm v))
  exact TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun v ↦ congrFun hfun v)

/-! ### Quantum Sobolev domain, weighting operator, and norm -/

/-- The quantum Sobolev domain `W^{δ₁, δ₂}(T)` as the range of `quantumSobolevInv`. -/
def quantumSobolevDomain (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    Submodule ℂ (TraceClassEnd H) :=
  LinearMap.range (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).toLinearMap

/-- Unfolding identity for `quantumSobolevDomain`. -/
theorem quantumSobolevDomain_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ =
      LinearMap.range (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).toLinearMap := by rfl

/-- Membership characterization for `quantumSobolevDomain`. -/
theorem mem_quantumSobolevDomain_iff (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {ρ : TraceClassEnd H} :
    ρ ∈ quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ ↔
      ∃ a : TraceClassEnd H, quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ a = ρ := by
  rw [quantumSobolevDomain_def]; exact LinearMap.mem_range

/-- Every element in the image of `quantumSobolevInv` belongs to `quantumSobolevDomain`. -/
theorem quantumSobolevInv_mem_quantumSobolevDomain (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T)
    (h₀ : ℝ) (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (a : TraceClassEnd H) :
    quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ a ∈
      quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ :=
  (mem_quantumSobolevDomain_iff T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).mpr ⟨a, rfl⟩

/-- At `(0, 0)`, the quantum Sobolev domain is `⊤`. -/
@[simp]
theorem quantumSobolevDomain_zero_zero (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) :
    quantumSobolevDomain T hT h₀ h_lb 0 0 le_rfl le_rfl = ⊤ := by
  ext ρ
  simp only [mem_quantumSobolevDomain_iff, quantumSobolevInv_zero_zero,
    ContinuousLinearMap.id_apply, Submodule.mem_top, iff_true]
  exact ⟨ρ, rfl⟩

/-- Antitonicity of `quantumSobolevDomain` in `(δ₁, δ₂)`. -/
theorem quantumSobolevDomain_mono (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₁' : 0 ≤ δ₁') (hδ₂' : 0 ≤ δ₂')
    (h₁ : δ₁ ≤ δ₁') (h₂ : δ₂ ≤ δ₂') :
    quantumSobolevDomain T hT h₀ h_lb δ₁' δ₂' hδ₁' hδ₂' ≤
      quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ := by
  intro ρ hρ
  rcases (mem_quantumSobolevDomain_iff T hT h₀ h_lb δ₁' δ₂' hδ₁' hδ₂').mp hρ with ⟨a, rfl⟩
  rw [mem_quantumSobolevDomain_iff]
  have hd₁ : 0 ≤ δ₁' - δ₁ := sub_nonneg.mpr h₁
  have hd₂ : 0 ≤ δ₂' - δ₂ := sub_nonneg.mpr h₂
  refine ⟨quantumSobolevInv T hT h₀ h_lb (δ₁' - δ₁) (δ₂' - δ₂) hd₁ hd₂ a, ?_⟩
  have hcomp := DFunLike.congr_fun (quantumSobolevInv_comp T hT h₀ h_lb hδ₁ hδ₂ hd₁ hd₂) a
  rw [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp]; simp only [add_sub_cancel]

/-- The `ℂ`-linear equivalence `W^{δ₁, δ₂}(T) ≃ₗ[ℂ] TraceClassEnd H` inverting
`quantumSobolevInv`. -/
def quantumSobolevEquiv (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ ≃ₗ[ℂ] TraceClassEnd H :=
  (LinearEquiv.ofEq _ _ (quantumSobolevDomain_def T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂)).trans
    (LinearEquiv.ofInjective (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).toLinearMap
      (quantumSobolevInv_injective T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂)).symm

/-- Unfolding identity for `quantumSobolevEquiv`. -/
theorem quantumSobolevEquiv_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    quantumSobolevEquiv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ =
      (LinearEquiv.ofEq _ _ (quantumSobolevDomain_def T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂)).trans
        (LinearEquiv.ofInjective (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).toLinearMap
          (quantumSobolevInv_injective T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂)).symm := by rfl

/-- The quantum Sobolev weighting operator `W^{δ₁, δ₂}(T) →ₗ[ℂ] TraceClassEnd H`. -/
def quantumSobolevOp (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ →ₗ[ℂ] TraceClassEnd H :=
  (quantumSobolevEquiv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).toLinearMap

/-- Unfolding identity for `quantumSobolevOp`. -/
theorem quantumSobolevOp_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ =
      (quantumSobolevEquiv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).toLinearMap := by rfl

/-- Left-inverse identity `quantumSobolevInv (quantumSobolevOp x) = x`. -/
@[simp]
theorem quantumSobolevInv_quantumSobolevOp (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂
        (quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x) = (x : TraceClassEnd H) := by
  rw [quantumSobolevOp_def, quantumSobolevEquiv_def]
  set e := LinearEquiv.ofInjective (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).toLinearMap
    (quantumSobolevInv_injective T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂)
  exact congrArg Subtype.val (e.apply_symm_apply
    (LinearEquiv.ofEq _ _ (quantumSobolevDomain_def T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) x))

/-- Right-inverse identity `quantumSobolevOp ⟨quantumSobolevInv a, ha⟩ = a`. -/
@[simp]
theorem quantumSobolevOp_quantumSobolevInv (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (a : TraceClassEnd H)
    (ha : quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ a ∈
      quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂
        ⟨quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ a, ha⟩ = a :=
  quantumSobolevInv_injective T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂
    (quantumSobolevInv_quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ _)

/-- The quantum Sobolev norm `‖x‖_{δ₁, δ₂} := ‖quantumSobolevOp x‖` on `quantumSobolevDomain`. -/
def quantumSobolevNorm (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) : ℝ :=
  ‖quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x‖

/-- Unfolding identity for `quantumSobolevNorm`. -/
theorem quantumSobolevNorm_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x =
      ‖quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x‖ := by rfl

/-- The quantum Sobolev norm dominates the trace norm. -/
theorem norm_le_quantumSobolevNorm (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    ‖(x : TraceClassEnd H)‖ ≤ quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x := by
  calc ‖(x : TraceClassEnd H)‖
      = ‖quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂
          (quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x)‖ := by
        rw [quantumSobolevInv_quantumSobolevOp]
    _ ≤ ‖quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂‖ *
          ‖quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x‖ := by
        gcongr; exact norm_quantumSobolevInv_le_one T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂
    _ = quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x := by rw [one_mul, quantumSobolevNorm_def]

/-- Nonnegativity of `quantumSobolevNorm`. -/
theorem quantumSobolevNorm_nonneg (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    0 ≤ quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x := norm_nonneg _

/-- Definiteness of `quantumSobolevNorm`. -/
theorem quantumSobolevNorm_eq_zero_iff (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x = 0 ↔ x = 0 := by
  rw [quantumSobolevNorm_def, norm_eq_zero, quantumSobolevOp_def]
  exact map_eq_zero_iff (quantumSobolevEquiv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂)
    (quantumSobolevEquiv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).injective

/-- Triangle inequality for `quantumSobolevNorm`. -/
theorem quantumSobolevNorm_add_le (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (x y : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ (x + y) ≤
      quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x + quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ y := by
  rw [quantumSobolevNorm_def, quantumSobolevNorm_def, quantumSobolevNorm_def, map_add]
  exact norm_add_le _ _

/-- Absolute homogeneity of `quantumSobolevNorm`. -/
theorem quantumSobolevNorm_smul (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (c : ℂ) (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ (c • x) =
      ‖c‖ * quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x := by
  rw [quantumSobolevNorm_def, quantumSobolevNorm_def, map_smul, norm_smul]

/-- Closed-graph property of `quantumSobolevOp`. -/
theorem isClosed_graph_quantumSobolevOp {α : Type*} {l : Filter α} [l.NeBot]
    (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ) (h_lb : T.HasLowerBound (-h₀))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {u : α → quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂}
    {x a : TraceClassEnd H}
    (hx : Tendsto (fun n ↦ (u n : TraceClassEnd H)) l (𝓝 x))
    (ha : Tendsto (fun n ↦ quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ (u n)) l (𝓝 a)) :
    ∃ hmem : x ∈ quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂,
      quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ ⟨x, hmem⟩ = a := by
  have hlim : Tendsto (fun n ↦ (u n : TraceClassEnd H)) l
      (𝓝 (quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ a)) := by
    have hcomp := ((quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).continuous.tendsto a).comp ha
    simpa [Function.comp_def, quantumSobolevInv_quantumSobolevOp] using hcomp
  have heq : x = quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ a := tendsto_nhds_unique hx hlim
  refine ⟨(mem_quantumSobolevDomain_iff T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂).mpr ⟨a, heq.symm⟩, ?_⟩
  subst heq
  exact quantumSobolevOp_quantumSobolevInv T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ a _

/-! ### Bounded-operator sandwich on quantum Sobolev domains -/

/-- Two-sided bounded-operator sandwich `B₁ (W^{δ₁, δ₂} x) B₂†` expressed via left multiplication
and the trace-class adjoint involution. -/
def quantumSobolevSandwich (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (B₁ B₂ : H →L[ℂ] H) (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    TraceClassEnd H :=
  mulLeftCLM B₁ (traceClassAdjointLIE
    (mulLeftCLM B₂ (traceClassAdjointLIE
      (quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x))))

/-- Unfolding identity for `quantumSobolevSandwich`. -/
theorem quantumSobolevSandwich_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (B₁ B₂ : H →L[ℂ] H) (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevSandwich T hT h₀ h_lb hδ₁ hδ₂ B₁ B₂ x =
      mulLeftCLM B₁ (traceClassAdjointLIE
        (mulLeftCLM B₂ (traceClassAdjointLIE
          (quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x)))) := by rfl

/-- Identification of `quantumSobolevSandwich` with
`PaperLib.OperatorIdeal.sandwichCLM B₁ (adjoint B₂)`. -/
theorem quantumSobolevSandwich_eq_sandwichCLM (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (B₁ B₂ : H →L[ℂ] H) (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    quantumSobolevSandwich T hT h₀ h_lb hδ₁ hδ₂ B₁ B₂ x =
      sandwichCLM B₁ (ContinuousLinearMap.adjoint B₂)
        (quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  rw [quantumSobolevSandwich_def, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_traceClassAdjointLIE, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_traceClassAdjointLIE, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, toContinuousLinearMap_sandwichCLM]

/-- Trace-norm bound `‖B₁ (W x) B₂†‖₁ ≤ ‖B₁‖ ‖B₂‖ ‖x‖_{δ₁, δ₂}`. -/
theorem norm_quantumSobolevSandwich_le (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (B₁ B₂ : H →L[ℂ] H) (x : quantumSobolevDomain T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂) :
    ‖quantumSobolevSandwich T hT h₀ h_lb hδ₁ hδ₂ B₁ B₂ x‖ ≤
      ‖B₁‖ * ‖B₂‖ * quantumSobolevNorm T hT h₀ h_lb hδ₁ hδ₂ x := by
  rw [quantumSobolevSandwich_eq_sandwichCLM, quantumSobolevNorm_def]
  calc ‖sandwichCLM B₁ (ContinuousLinearMap.adjoint B₂)
          (quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x)‖
      ≤ ‖sandwichCLM B₁ (ContinuousLinearMap.adjoint B₂)‖ *
          ‖quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖B₁‖ * ‖ContinuousLinearMap.adjoint B₂‖) *
          ‖quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x‖ := by
        gcongr; exact norm_sandwichCLM_le B₁ (ContinuousLinearMap.adjoint B₂)
    _ = ‖B₁‖ * ‖B₂‖ * ‖quantumSobolevOp T hT h₀ h_lb δ₁ δ₂ hδ₁ hδ₂ x‖ := by
        rw [LinearIsometryEquiv.norm_map]

/-! ### Energy-constrained density states -/

/-- Energy-constrained density states at Sobolev order `δ ≥ 0` and energy threshold `E : ℝ`. -/
def energyConstrainedStates (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) (E : ℝ) :
    Set (TraceClassEnd H) :=
  {ρ | IsDensityState ρ ∧
    ∃ h : ρ ∈ quantumSobolevDomain T hT h₀ h_lb δ δ hδ hδ,
      (TauCeti.traceClassTraceCLM ℂ H
        (quantumSobolevOp T hT h₀ h_lb δ δ hδ hδ ⟨ρ, h⟩)).re ≤ E}

/-- Unfolding identity for `energyConstrainedStates`. -/
theorem energyConstrainedStates_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) (E : ℝ) :
    energyConstrainedStates T hT h₀ h_lb δ hδ E =
      {ρ | IsDensityState ρ ∧
        ∃ h : ρ ∈ quantumSobolevDomain T hT h₀ h_lb δ δ hδ hδ,
          (TauCeti.traceClassTraceCLM ℂ H
            (quantumSobolevOp T hT h₀ h_lb δ δ hδ hδ ⟨ρ, h⟩)).re ≤ E} := by rfl

/-- Membership characterization for `energyConstrainedStates`. -/
theorem mem_energyConstrainedStates_iff (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) (E : ℝ)
    {ρ : TraceClassEnd H} :
    ρ ∈ energyConstrainedStates T hT h₀ h_lb δ hδ E ↔
      IsDensityState ρ ∧
        ∃ h : ρ ∈ quantumSobolevDomain T hT h₀ h_lb δ δ hδ hδ,
          (TauCeti.traceClassTraceCLM ℂ H
            (quantumSobolevOp T hT h₀ h_lb δ δ hδ hδ ⟨ρ, h⟩)).re ≤ E := by
  rw [energyConstrainedStates_def]; exact Iff.rfl

/-- Every energy-constrained state lies in the symmetric quantum Sobolev domain `W^{δ, δ}(T)`. -/
theorem energyConstrainedStates_subset_domain (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) (E : ℝ) :
    energyConstrainedStates T hT h₀ h_lb δ hδ E ⊆
      (quantumSobolevDomain T hT h₀ h_lb δ δ hδ hδ : Set (TraceClassEnd H)) :=
  fun _ hρ ↦ ((mem_energyConstrainedStates_iff T hT h₀ h_lb δ hδ E).mp hρ).2.1

/-- Monotonicity of `energyConstrainedStates` in the energy bound `E`. -/
theorem energyConstrainedStates_mono (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (h₀ : ℝ)
    (h_lb : T.HasLowerBound (-h₀)) (δ : ℝ) (hδ : 0 ≤ δ) {E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) :
    energyConstrainedStates T hT h₀ h_lb δ hδ E₁ ⊆
      energyConstrainedStates T hT h₀ h_lb δ hδ E₂ := by
  intro ρ hρ
  rcases (mem_energyConstrainedStates_iff T hT h₀ h_lb δ hδ E₁).mp hρ with ⟨hstate, hmem, hle⟩
  exact (mem_energyConstrainedStates_iff T hT h₀ h_lb δ hδ E₂).mpr ⟨hstate, hmem, le_trans hle hE⟩

/-! ### Non-degenerate two-dimensional witness -/

/-- Non-degenerate witness on `EuclideanSpace ℂ (Fin 2)`: for `T = |e₁⟩⟨e₁|` (eigenvalues `0` and
`1`), `T + I` has lower bound `1`, and `ρ = |e₁⟩⟨e₁|` lies in `quantumSobolevDomain` of order `1`
with Sobolev norm `4 > 1 = ‖ρ‖`, belonging to `energyConstrainedStates` at threshold `4` and not
at threshold `3`. -/
private theorem exists_quantumSobolev_euclidFinTwo_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (hT : IsSelfAdjoint T) (h_lb : T.HasLowerBound (-0))
      (ρ : TraceClassEnd (EuclideanSpace ℂ (Fin 2)))
      (hρ : ρ ∈ quantumSobolevDomain T hT 0 h_lb 1 1 zero_le_one zero_le_one),
      (shiftedHamiltonian T 0).HasLowerBound 1 ∧
      quantumSobolevNorm T hT 0 h_lb zero_le_one zero_le_one ⟨ρ, hρ⟩ = 4 ∧
      ρ ∈ energyConstrainedStates T hT 0 h_lb 1 zero_le_one 4 ∧
      ρ ∉ energyConstrainedStates T hT 0 h_lb 1 zero_le_one 3 := by
  let e : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ (e 1) (e 1)
  let T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤
  have hP_sa : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; change ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
    simp only [P, rankOne_apply, inner_smul_left, inner_smul_right]
    rw [inner_conj_symm x (e 1), mul_comm]
  have hT : IsSelfAdjoint T := LinearPMap.isSelfAdjoint_toPMap_top hP_sa
  have h_lb : T.HasLowerBound (-0) := by
    rw [neg_zero, LinearPMap.hasLowerBound_def]; intro x; simp only [zero_mul]
    have hact : T x = ⟪e 1, (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ • e 1 :=
      rankOne_apply (e 1) (e 1) (x : EuclideanSpace ℂ (Fin 2))
    rw [hact, inner_smul_right, RCLike.re_to_complex,
      ← inner_conj_symm (x : EuclideanSpace ℂ (Fin 2)) (e 1), Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have he : ∀ i : Fin 2, ∃ h : e i ∈ T.domain, T ⟨e i, h⟩ = (((i : ℕ) : ℝ) : ℂ) • e i := by
    intro i; refine ⟨trivial, ?_⟩
    rw [show T ⟨e i, trivial⟩ = ⟪e 1, e i⟫_ℂ • e 1 from rankOne_apply (e 1) (e 1) (e i)]
    fin_cases i
    · simp [e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
    · simp [e.orthonormal.1 1]
  let ρ : TraceClassEnd (EuclideanSpace ℂ (Fin 2)) := traceClassRankOne (e 1) (e 1)
  have hA1 : shiftedHamiltonianInvRpow T hT 0 h_lb 1 zero_le_one (e 1) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • e 1 := by
    have h1 := shiftedHamiltonianInvRpow_apply_eigenbasis hT 0 h_lb 1 zero_le_one e he 1
    rwa [show ((((1 : Fin 2) : ℕ) : ℝ) + 0 + 1) ^ (-(1 : ℝ)) = (2 : ℝ)⁻¹ by norm_num] at h1
  have hinv_eq : quantumSobolevInv T hT 0 h_lb 1 1 zero_le_one zero_le_one ((4 : ℂ) • ρ) = ρ := by
    apply TauCeti.OperatorGauge.Carrier.ext
    rw [toContinuousLinearMap_quantumSobolevInv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hA_adj : ContinuousLinearMap.adjoint
        (shiftedHamiltonianInvRpow T hT 0 h_lb 1 zero_le_one) =
        shiftedHamiltonianInvRpow T hT 0 h_lb 1 zero_le_one := by
      rw [← ContinuousLinearMap.star_eq_adjoint,
        (isSelfAdjoint_shiftedHamiltonianInvRpow T hT 0 h_lb 1 zero_le_one).star_eq]
    have hsmul : ((4 : ℂ) • ρ).toContinuousLinearMap = (4 : ℂ) • P := by
      simp [ρ, P, toContinuousLinearMap_traceClassRankOne]
    rw [hsmul, toContinuousLinearMap_traceClassRankOne]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, map_smul,
      P, rankOne_apply]
    rw [hA1, ← ContinuousLinearMap.adjoint_inner_left, hA_adj, hA1, inner_smul_left,
      smul_smul, smul_smul]
    congr 1; rw [Complex.conj_ofReal]; push_cast; ring
  have hρ : ρ ∈ quantumSobolevDomain T hT 0 h_lb 1 1 zero_le_one zero_le_one :=
    (mem_quantumSobolevDomain_iff T hT 0 h_lb 1 1 zero_le_one zero_le_one).mpr
      ⟨(4 : ℂ) • ρ, hinv_eq⟩
  have hop : quantumSobolevOp T hT 0 h_lb 1 1 zero_le_one zero_le_one ⟨ρ, hρ⟩ = (4 : ℂ) • ρ := by
    have hsub : (⟨ρ, hρ⟩ : quantumSobolevDomain T hT 0 h_lb 1 1 zero_le_one zero_le_one) =
        ⟨quantumSobolevInv T hT 0 h_lb 1 1 zero_le_one zero_le_one ((4 : ℂ) • ρ),
          quantumSobolevInv_mem_quantumSobolevDomain T hT 0 h_lb 1 1 zero_le_one zero_le_one
            ((4 : ℂ) • ρ)⟩ := Subtype.ext hinv_eq.symm
    rw [hsub, quantumSobolevOp_quantumSobolevInv]
  have hnorm_e1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have hsnorm : quantumSobolevNorm T hT 0 h_lb zero_le_one zero_le_one ⟨ρ, hρ⟩ = 4 := by
    rw [quantumSobolevNorm_def, hop, norm_smul, norm_traceClassRankOne, hnorm_e1]
    norm_num
  have htr : TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin 2))
      (quantumSobolevOp T hT 0 h_lb 1 1 zero_le_one zero_le_one ⟨ρ, hρ⟩) = 4 := by
    rw [hop, map_smul, traceClassTraceCLM_traceClassRankOne,
      inner_self_eq_norm_sq_to_K, hnorm_e1]
    simp
  refine ⟨T, hT, h_lb, ρ, hρ, hasLowerBound_one_shiftedHamiltonian h_lb, hsnorm,
    (mem_energyConstrainedStates_iff T hT 0 h_lb 1 zero_le_one 4).mpr
      ⟨isDensityState_traceClassRankOne hnorm_e1, hρ, by rw [htr]; norm_num⟩, ?_⟩
  intro hmem
  rcases (mem_energyConstrainedStates_iff T hT 0 h_lb 1 zero_le_one 3).mp hmem with ⟨_, hρ', hle⟩
  rw [show (⟨ρ, hρ'⟩ : quantumSobolevDomain T hT 0 h_lb 1 1 zero_le_one zero_le_one) = ⟨ρ, hρ⟩
    from rfl, htr] at hle
  norm_num at hle

end PaperLib.OperatorIdeal
