module

public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Strict Uniform Stochastic Domination and $(\tau, B)$-Orthonormal Matrices

Foundations (under standard Lean axioms) for asymptotic high-dimensional random matrix subspace
and kernel arguments:

1. **Non-strict uniform stochastic domination (`ProbabilityTheory.IsAsymptoticallyDominatedGE`)**:
   the `≤`-threshold variant of uniform stochastic domination over `N`-indexed measure spaces,
   its monotonicity, subset, reindexing, and almost-everywhere congruence calculus, equivalence with
   `IsAsymptoticallyDominated` for eventually positive scale families `ζ > 0`, scale-invariance
   under positive constant multiples `C * ζ`, and a sharpness counterexample at `ζ = 0`.
2. **`(τ, B)`-orthonormality (`Matrix.IsTauBOrthonormal`)**: approximate column-orthonormality and
   operator-norm boundedness for real `d × n` matrices, complete unfolding and projection API,
   parameter nonnegativity and monotonicity, diagonal and off-diagonal Gram matrix bounds,
   diagonal-plus-off-diagonal Frobenius operator-norm estimates, polynomial Gram-power deviation
   bounds `‖(Xᵀ * X) ^ k - 1‖`, and explicit identity and non-orthogonal `2 × 2` witnesses.

## Main declarations

* `ProbabilityTheory.IsAsymptoticallyDominatedGE`,
  `ProbabilityTheory.isAsymptoticallyDominatedGE_iff`,
  `ProbabilityTheory.IsAsymptoticallyDominatedGE.to_isAsymptoticallyDominated`,
  `ProbabilityTheory.IsAsymptoticallyDominated.to_isAsymptoticallyDominatedGE_of_pos`,
  `ProbabilityTheory.isAsymptoticallyDominatedGE_iff_isAsymptoticallyDominated_of_pos`.
* `ProbabilityTheory.IsAsymptoticallyDominated.const_mul_scale`,
  `ProbabilityTheory.IsAsymptoticallyDominatedGE.const_mul_scale`,
  `ProbabilityTheory.isAsymptoticallyDominated_const_mul_scale_iff`,
  `ProbabilityTheory.isAsymptoticallyDominatedGE_const_mul_scale_iff`,
  `ProbabilityTheory.not_isAsymptoticallyDominatedGE_zero_zero`.
* `Matrix.norm_toLp_col_eq_sqrt_sum_sq`, `Matrix.l2_opNorm_le_frobenius_real`,
  `Matrix.l2_opNorm_le_diag_add_offDiag_frobenius`, `Matrix.l2_opNorm_le_of_diag_offDiag_le`,
  `Matrix.l2_opNorm_le_iSup_diag_add_sqrt_offDiag`.
* `Matrix.IsTauBOrthonormal`, `Matrix.isTauBOrthonormal_iff`,
  `Matrix.IsTauBOrthonormal.nonneg_B`, `Matrix.IsTauBOrthonormal.nonneg_tau`,
  `Matrix.IsTauBOrthonormal.mono`, `Matrix.IsTauBOrthonormal.diag_gram_sub_one_le`,
  `Matrix.IsTauBOrthonormal.offDiag_gram_le`, `Matrix.IsTauBOrthonormal.gram_sub_one_opNorm_le`,
  `Matrix.IsTauBOrthonormal.gram_pow_sub_one_opNorm_le`,
  `Matrix.isTauBOrthonormal_one`, `Matrix.exists_isTauBOrthonormal_nontrivial`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

/-! ### Non-strict uniform stochastic domination and constant scaling invariance -/

namespace ProbabilityTheory

section StochDomGE

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {ι : ℕ → Type*}

/-- Non-strict (`≤`-threshold) uniform stochastic domination over index sets `U N` and
`N`-indexed measure spaces `(Ω N, P N)`. -/
def IsAsymptoticallyDominatedGE {E : Type*} [SeminormedAddCommGroup E] (P : ∀ N, Measure (Ω N))
    (U : ∀ N, Set (ι N)) (ξ : ∀ N, ι N → Ω N → E) (ζ : ∀ N, ι N → Ω N → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u ∈ U N,
    (P N).real {ω | (N : ℝ) ^ ε * ζ N u ω ≤ ‖ξ N u ω‖} ≤ (N : ℝ) ^ (-D)

/-- Definitional unfolding of `ProbabilityTheory.IsAsymptoticallyDominatedGE`. -/
@[simp]
theorem isAsymptoticallyDominatedGE_iff {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N)) (ξ : ∀ N, ι N → Ω N → E)
    (ζ : ∀ N, ι N → Ω N → ℝ) :
    IsAsymptoticallyDominatedGE P U ξ ζ ↔
      ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u ∈ U N,
        (P N).real {ω | (N : ℝ) ^ ε * ζ N u ω ≤ ‖ξ N u ω‖} ≤ (N : ℝ) ^ (-D) := Iff.rfl

variable {P : ∀ N, Measure (Ω N)} {U : ∀ N, Set (ι N)}

/-- Pointwise monotonicity of `ProbabilityTheory.IsAsymptoticallyDominatedGE`. -/
theorem IsAsymptoticallyDominatedGE.mono {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [∀ N, IsFiniteMeasure (P N)]
    {ξ : ∀ N, ι N → Ω N → E₁} {ξ' : ∀ N, ι N → Ω N → E₂} {ζ ζ' : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominatedGE P U ξ' ζ')
    (hξ : ∀ N, ∀ u ∈ U N, ∀ ω, ‖ξ N u ω‖ ≤ ‖ξ' N u ω‖)
    (hζ : ∀ N, ∀ u ∈ U N, ∀ ω, ζ' N u ω ≤ ζ N u ω) :
    IsAsymptoticallyDominatedGE P U ξ ζ := fun ε hε D hD ↦
  let ⟨N₀, hN₀⟩ := h ε hε D hD
  ⟨N₀, fun N hN u hu ↦ (measureReal_mono fun ω hω ↦
    le_trans (mul_le_mul_of_nonneg_left (hζ N u hu ω) (by positivity))
      (le_trans hω (hξ N u hu ω))).trans (hN₀ N hN u hu)⟩

/-- Restriction to smaller index sets preserves
`ProbabilityTheory.IsAsymptoticallyDominatedGE`. -/
theorem IsAsymptoticallyDominatedGE.of_subset {E : Type*} [SeminormedAddCommGroup E]
    {U' : ∀ N, Set (ι N)} {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominatedGE P U ξ ζ) (hsub : ∀ N, U' N ⊆ U N) :
    IsAsymptoticallyDominatedGE P U' ξ ζ := fun ε hε D hD ↦
  let ⟨N₀, hN₀⟩ := h ε hε D hD
  ⟨N₀, fun N hN u hu ↦ hN₀ N hN u (hsub N hu)⟩

/-- Reindexing along `f : ∀ N, ι' N → ι N` preserves
`ProbabilityTheory.IsAsymptoticallyDominatedGE`. -/
theorem IsAsymptoticallyDominatedGE.comp_index {ι' : ℕ → Type*} {E : Type*}
    [SeminormedAddCommGroup E] {U' : ∀ N, Set (ι' N)}
    {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominatedGE P U ξ ζ) (f : ∀ N, ι' N → ι N)
    (hf : ∀ N, ∀ u ∈ U' N, f N u ∈ U N) :
    IsAsymptoticallyDominatedGE P U' (fun N u ↦ ξ N (f N u)) (fun N u ↦ ζ N (f N u)) :=
  fun ε hε D hD ↦ let ⟨N₀, hN₀⟩ := h ε hε D hD
  ⟨N₀, fun N hN u hu ↦ hN₀ N hN (f N u) (hf N u hu)⟩

/-- Almost-everywhere congruence preserves `ProbabilityTheory.IsAsymptoticallyDominatedGE`. -/
theorem IsAsymptoticallyDominatedGE.congr_ae {E : Type*} [SeminormedAddCommGroup E]
    {ξ₁ ξ₂ : ∀ N, ι N → Ω N → E} {ζ₁ ζ₂ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominatedGE P U ξ₁ ζ₁)
    (hξ : ∀ N, ∀ u ∈ U N, ξ₁ N u =ᵐ[P N] ξ₂ N u)
    (hζ : ∀ N, ∀ u ∈ U N, ζ₁ N u =ᵐ[P N] ζ₂ N u) :
    IsAsymptoticallyDominatedGE P U ξ₂ ζ₂ := fun ε hε D hD ↦ by
  obtain ⟨N₀, hN₀⟩ := h ε hε D hD
  refine ⟨N₀, fun N hN u hu ↦ ?_⟩
  rw [measureReal_congr (show ({ω | (N : ℝ) ^ ε * ζ₂ N u ω ≤ ‖ξ₂ N u ω‖} : Set (Ω N)) =ᵐ[P N]
      {ω | (N : ℝ) ^ ε * ζ₁ N u ω ≤ ‖ξ₁ N u ω‖} by
    filter_upwards [hξ N u hu, hζ N u hu] with ω h1 h2
    simp only [h1, h2])]
  exact hN₀ N hN u hu

/-- Reflexivity of `IsAsymptoticallyDominatedGE` for eventually strictly positive families
`ζ > 0`. -/
theorem IsAsymptoticallyDominatedGE.refl_of_pos (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N))
    {ζ : ∀ N, ι N → Ω N → ℝ} (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 < ζ N u ω) :
    IsAsymptoticallyDominatedGE P U ζ ζ := fun ε hε _ _ ↦ by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hζ
  refine ⟨max 2 N₁, fun N hN u hu ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_left 2 N₁).trans hN
  have h1lt : (1 : ℝ) < (N : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
  rw [show {ω | (N : ℝ) ^ ε * ζ N u ω ≤ ‖ζ N u ω‖} = ∅ by
    ext ω
    have hpos := hN₁ N ((le_max_right 2 N₁).trans hN) u hu ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le,
      Real.norm_of_nonneg hpos.le]
    nlinarith, measureReal_empty]
  positivity

/-- Non-strict uniform stochastic domination implies strict uniform stochastic domination
(`IsAsymptoticallyDominated`). -/
theorem IsAsymptoticallyDominatedGE.to_isAsymptoticallyDominated {E : Type*}
    [SeminormedAddCommGroup E] [∀ N, IsFiniteMeasure (P N)]
    {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominatedGE P U ξ ζ) :
    IsAsymptoticallyDominated P U ξ ζ := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D hD
  obtain ⟨N₀, hN₀⟩ := h ε hε D hD
  exact ⟨N₀, fun N hN u hu ↦ (measureReal_mono fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω).trans (hN₀ N hN u hu)⟩

/-- Strict uniform stochastic domination implies non-strict uniform stochastic domination
whenever the scale family `ζ` is eventually strictly positive. -/
theorem IsAsymptoticallyDominated.to_isAsymptoticallyDominatedGE_of_pos {E : Type*}
    [SeminormedAddCommGroup E] [∀ N, IsFiniteMeasure (P N)]
    {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ ζ)
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 < ζ N u ω) :
    IsAsymptoticallyDominatedGE P U ξ ζ := fun ε hε D hD ↦ by
  rw [isAsymptoticallyDominated_iff] at h
  obtain ⟨N₁, hN₁⟩ := h (ε / 2) (half_pos hε) D hD
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hζ
  refine ⟨max 2 (max N₁ N₂), fun N hN u hu ↦ ?_⟩
  have hN2_le : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_left 2 _).trans hN
  have hN₁_le : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_right 2 _)).trans hN
  have hN₂_le : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_right 2 _)).trans hN
  have hpow_lt : (N : ℝ) ^ (ε / 2) < (N : ℝ) ^ ε :=
    Real.rpow_lt_rpow_of_exponent_lt (by linarith) (half_lt_self hε)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₁ N hN₁_le u hu)
  have hpos := hN₂ N hN₂_le u hu ω
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hpow_lt hpos) hω

/-- Equivalence between non-strict and strict uniform stochastic domination when `ζ` is
eventually strictly positive. -/
theorem isAsymptoticallyDominatedGE_iff_isAsymptoticallyDominated_of_pos {E : Type*}
    [SeminormedAddCommGroup E] (P : ∀ N, Measure (Ω N)) [∀ N, IsFiniteMeasure (P N)]
    (U : ∀ N, Set (ι N)) (ξ : ∀ N, ι N → Ω N → E) {ζ : ∀ N, ι N → Ω N → ℝ}
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 < ζ N u ω) :
    IsAsymptoticallyDominatedGE P U ξ ζ ↔ IsAsymptoticallyDominated P U ξ ζ :=
  ⟨fun h ↦ h.to_isAsymptoticallyDominated, fun h ↦ h.to_isAsymptoticallyDominatedGE_of_pos hζ⟩

private lemma const_le_rpow_oms {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ≤ (N : ℝ) ^ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c ^ (1 / ε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hpow := Real.rpow_le_rpow (by positivity)
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)).le hε.le
  rwa [← Real.rpow_mul hc, show 1 / ε * ε = 1 by field_simp, Real.rpow_one] at hpow

private lemma const_lt_rpow_oms {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c < (N : ℝ) ^ ε := by
  obtain ⟨N₀, hN₀⟩ := const_le_rpow_oms (by positivity : 0 ≤ c + 1) hε
  exact ⟨N₀, fun N hN ↦ lt_of_lt_of_le (by linarith) (hN₀ N hN)⟩

/-- Positive constant scaling invariance of the scale family `ζ` in
`IsAsymptoticallyDominated`: for `0 < C` and eventually nonnegative `ζ`, `ξ ≺ ζ` implies
`ξ ≺ C * ζ`. -/
theorem IsAsymptoticallyDominated.const_mul_scale {E : Type*} [SeminormedAddCommGroup E]
    [∀ N, IsFiniteMeasure (P N)] {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ ζ) {C : ℝ} (hC : 0 < C)
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U ξ (fun N u ω ↦ C * ζ N u ω) := by
  rw [isAsymptoticallyDominated_iff] at h ⊢
  intro ε hε D hD
  obtain ⟨N₁, hN₁⟩ := h (ε / 2) (half_pos hε) D hD
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hζ
  obtain ⟨N₃, hN₃⟩ := const_le_rpow_oms (inv_pos.mpr hC).le (half_pos hε)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN u hu ↦ ?_⟩
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left 1 _).trans hN)
  have hN₁_le : N₁ ≤ N := ((le_max_left N₁ _).trans (le_max_right 1 _)).trans hN
  have hN₂_le : N₂ ≤ N :=
    ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans (le_max_right 1 _))).trans hN
  have hN₃_le : N₃ ≤ N :=
    ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans (le_max_right 1 _))).trans hN
  have h1le : 1 ≤ (N : ℝ) ^ (ε / 2) * C := by
    calc (1 : ℝ) = C⁻¹ * C := (inv_mul_cancel₀ hC.ne').symm
      _ ≤ (N : ℝ) ^ (ε / 2) * C := mul_le_mul_of_nonneg_right (hN₃ N hN₃_le) hC.le
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₁ N hN₁_le u hu)
  have hnn := hN₂ N hN₂_le u hu ω
  simp only [mem_ofPred_eq] at hω ⊢
  have hle : (N : ℝ) ^ (ε / 2) * ζ N u ω ≤ (N : ℝ) ^ ε * (C * ζ N u ω) := by
    calc (N : ℝ) ^ (ε / 2) * ζ N u ω
        = 1 * ((N : ℝ) ^ (ε / 2) * ζ N u ω) := (one_mul _).symm
      _ ≤ ((N : ℝ) ^ (ε / 2) * C) * ((N : ℝ) ^ (ε / 2) * ζ N u ω) :=
          mul_le_mul_of_nonneg_right h1le (mul_nonneg (by positivity) hnn)
      _ = ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) * (C * ζ N u ω) := by ring
      _ = (N : ℝ) ^ ε * (C * ζ N u ω) := by rw [← Real.rpow_add hN1, add_halves]
  exact lt_of_le_of_lt hle hω

/-- Positive constant scaling invariance of the scale family `ζ` in
`IsAsymptoticallyDominatedGE`: for `0 < C` and eventually nonnegative `ζ`, `ξ ≺_GE ζ` implies
`ξ ≺_GE C * ζ`. -/
theorem IsAsymptoticallyDominatedGE.const_mul_scale {E : Type*} [SeminormedAddCommGroup E]
    [∀ N, IsFiniteMeasure (P N)] {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominatedGE P U ξ ζ) {C : ℝ} (hC : 0 < C)
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominatedGE P U ξ (fun N u ω ↦ C * ζ N u ω) := fun ε hε D hD ↦ by
  obtain ⟨N₁, hN₁⟩ := h (ε / 2) (half_pos hε) D hD
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hζ
  obtain ⟨N₃, hN₃⟩ := const_le_rpow_oms (inv_pos.mpr hC).le (half_pos hε)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN u hu ↦ ?_⟩
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left 1 _).trans hN)
  have hN₁_le : N₁ ≤ N := ((le_max_left N₁ _).trans (le_max_right 1 _)).trans hN
  have hN₂_le : N₂ ≤ N :=
    ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans (le_max_right 1 _))).trans hN
  have hN₃_le : N₃ ≤ N :=
    ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans (le_max_right 1 _))).trans hN
  have h1le : 1 ≤ (N : ℝ) ^ (ε / 2) * C := by
    calc (1 : ℝ) = C⁻¹ * C := (inv_mul_cancel₀ hC.ne').symm
      _ ≤ (N : ℝ) ^ (ε / 2) * C := mul_le_mul_of_nonneg_right (hN₃ N hN₃_le) hC.le
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hN₁ N hN₁_le u hu)
  have hnn := hN₂ N hN₂_le u hu ω
  simp only [mem_ofPred_eq] at hω ⊢
  have hle : (N : ℝ) ^ (ε / 2) * ζ N u ω ≤ (N : ℝ) ^ ε * (C * ζ N u ω) := by
    calc (N : ℝ) ^ (ε / 2) * ζ N u ω
        = 1 * ((N : ℝ) ^ (ε / 2) * ζ N u ω) := (one_mul _).symm
      _ ≤ ((N : ℝ) ^ (ε / 2) * C) * ((N : ℝ) ^ (ε / 2) * ζ N u ω) :=
          mul_le_mul_of_nonneg_right h1le (mul_nonneg (by positivity) hnn)
      _ = ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) * (C * ζ N u ω) := by ring
      _ = (N : ℝ) ^ ε * (C * ζ N u ω) := by rw [← Real.rpow_add hN1, add_halves]
  exact le_trans hle hω

/-- Full equivalence of positive constant scale multiples in `IsAsymptoticallyDominated`. -/
theorem isAsymptoticallyDominated_const_mul_scale_iff {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsFiniteMeasure (P N)] (U : ∀ N, Set (ι N))
    (ξ : ∀ N, ι N → Ω N → E) {ζ : ∀ N, ι N → Ω N → ℝ} {C : ℝ} (hC : 0 < C)
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U ξ (fun N u ω ↦ C * ζ N u ω) ↔
      IsAsymptoticallyDominated P U ξ ζ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul_scale hC hζ⟩
  have hCζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ C * ζ N u ω :=
    hζ.mono fun _ hN u hu ω ↦ mul_nonneg hC.le (hN u hu ω)
  simpa only [inv_mul_cancel_left₀ hC.ne'] using h.const_mul_scale (inv_pos.mpr hC) hCζ

/-- Full equivalence of positive constant scale multiples in `IsAsymptoticallyDominatedGE`. -/
theorem isAsymptoticallyDominatedGE_const_mul_scale_iff {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsFiniteMeasure (P N)] (U : ∀ N, Set (ι N))
    (ξ : ∀ N, ι N → Ω N → E) {ζ : ∀ N, ι N → Ω N → ℝ} {C : ℝ} (hC : 0 < C)
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominatedGE P U ξ (fun N u ω ↦ C * ζ N u ω) ↔
      IsAsymptoticallyDominatedGE P U ξ ζ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul_scale hC hζ⟩
  have hCζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ C * ζ N u ω :=
    hζ.mono fun _ hN u hu ω ↦ mul_nonneg hC.le (hN u hu ω)
  simpa only [inv_mul_cancel_left₀ hC.ne'] using h.const_mul_scale (inv_pos.mpr hC) hCζ

/-- For eventually nonnegative `ζ` and any scalar `C : ℝ`, `(C * ζ) ≺ ζ`. -/
theorem isAsymptoticallyDominated_const_mul_left (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N))
    (C : ℝ) {ζ : ∀ N, ι N → Ω N → ℝ}
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U (fun N u ω ↦ C * ζ N u ω) ζ := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε _ _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hζ
  obtain ⟨N₂, hN₂⟩ := const_le_rpow_oms (abs_nonneg C) hε
  refine ⟨max N₁ N₂, fun N hN u hu ↦ ?_⟩
  have hCle := hN₂ N ((le_max_right N₁ N₂).trans hN)
  rw [show {ω | (N : ℝ) ^ ε * ζ N u ω < ‖C * ζ N u ω‖} = ∅ by
    ext ω
    have hnn := hN₁ N ((le_max_left N₁ N₂).trans hN) u hu ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hCle hnn, measureReal_empty]
  positivity

/-- For eventually nonnegative `ζ` and `0 < C`, `ζ ≺ C * ζ`. -/
theorem isAsymptoticallyDominated_const_mul_right (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N))
    {C : ℝ} (hC : 0 < C) {ζ : ∀ N, ι N → Ω N → ℝ}
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U ζ (fun N u ω ↦ C * ζ N u ω) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε _ _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hζ
  obtain ⟨N₂, hN₂⟩ := const_le_rpow_oms (inv_pos.mpr hC).le hε
  refine ⟨max N₁ N₂, fun N hN u hu ↦ ?_⟩
  have h1le : 1 ≤ (N : ℝ) ^ ε * C := by
    calc (1 : ℝ) = C⁻¹ * C := (inv_mul_cancel₀ hC.ne').symm
      _ ≤ (N : ℝ) ^ ε * C :=
          mul_le_mul_of_nonneg_right (hN₂ N ((le_max_right N₁ N₂).trans hN)) hC.le
  rw [show {ω | (N : ℝ) ^ ε * (C * ζ N u ω) < ‖ζ N u ω‖} = ∅ by
    ext ω
    have hnn := hN₁ N ((le_max_left N₁ N₂).trans hN) u hu ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, Real.norm_of_nonneg hnn]
    calc ζ N u ω = 1 * ζ N u ω := (one_mul _).symm
      _ ≤ ((N : ℝ) ^ ε * C) * ζ N u ω := mul_le_mul_of_nonneg_right h1le hnn
      _ = (N : ℝ) ^ ε * (C * ζ N u ω) := mul_assoc _ _ _, measureReal_empty]
  positivity

/-- For eventually strictly positive `ζ > 0` and any `C : ℝ`, `(C * ζ) ≺_GE ζ`. -/
theorem isAsymptoticallyDominatedGE_const_mul_left_of_pos (P : ∀ N, Measure (Ω N))
    (U : ∀ N, Set (ι N)) (C : ℝ) {ζ : ∀ N, ι N → Ω N → ℝ}
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 < ζ N u ω) :
    IsAsymptoticallyDominatedGE P U (fun N u ω ↦ C * ζ N u ω) ζ := fun ε hε _ _ ↦ by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hζ
  obtain ⟨N₂, hN₂⟩ := const_lt_rpow_oms (abs_nonneg C) hε
  refine ⟨max N₁ N₂, fun N hN u hu ↦ ?_⟩
  have hClt := hN₂ N ((le_max_right N₁ N₂).trans hN)
  rw [show {ω | (N : ℝ) ^ ε * ζ N u ω ≤ ‖C * ζ N u ω‖} = ∅ by
    ext ω
    have hpos := hN₁ N ((le_max_left N₁ N₂).trans hN) u hu ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hpos.le]
    exact mul_lt_mul_of_pos_right hClt hpos, measureReal_empty]
  positivity

/-- For eventually strictly positive `ζ > 0` and `0 < C`, `ζ ≺_GE C * ζ`. -/
theorem isAsymptoticallyDominatedGE_const_mul_right_of_pos (P : ∀ N, Measure (Ω N))
    (U : ∀ N, Set (ι N)) {C : ℝ} (hC : 0 < C) {ζ : ∀ N, ι N → Ω N → ℝ}
    (hζ : ∀ᶠ N in atTop, ∀ u ∈ U N, ∀ ω, 0 < ζ N u ω) :
    IsAsymptoticallyDominatedGE P U ζ (fun N u ω ↦ C * ζ N u ω) := fun ε hε _ _ ↦ by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hζ
  obtain ⟨N₂, hN₂⟩ := const_lt_rpow_oms (inv_pos.mpr hC).le hε
  refine ⟨max N₁ N₂, fun N hN u hu ↦ ?_⟩
  have h1lt : 1 < (N : ℝ) ^ ε * C := by
    calc (1 : ℝ) = C⁻¹ * C := (inv_mul_cancel₀ hC.ne').symm
      _ < (N : ℝ) ^ ε * C :=
          mul_lt_mul_of_pos_right (hN₂ N ((le_max_right N₁ N₂).trans hN)) hC
  rw [show {ω | (N : ℝ) ^ ε * (C * ζ N u ω) ≤ ‖ζ N u ω‖} = ∅ by
    ext ω
    have hpos := hN₁ N ((le_max_left N₁ N₂).trans hN) u hu ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le,
      Real.norm_of_nonneg hpos.le]
    calc ζ N u ω = 1 * ζ N u ω := (one_mul _).symm
      _ < ((N : ℝ) ^ ε * C) * ζ N u ω := mul_lt_mul_of_pos_right h1lt hpos
      _ = (N : ℝ) ^ ε * (C * ζ N u ω) := mul_assoc _ _ _, measureReal_empty]
  positivity

/-- Sharpness witness showing strict positivity `0 < ζ` cannot be relaxed to `0 ≤ ζ` in
`IsAsymptoticallyDominated.to_isAsymptoticallyDominatedGE_of_pos`: on `rademacherMeasure`,
`0 ≺ 0` holds, whereas `0 ≺_GE 0` fails. -/
theorem not_isAsymptoticallyDominatedGE_zero_zero :
    ¬ IsAsymptoticallyDominatedGE (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
        (fun _ ↦ (univ : Set Unit)) (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨N₀, hN₀⟩ := h 1 zero_lt_one 1 zero_lt_one
  let N : ℕ := max 2 N₀
  have hbound := hN₀ N (le_max_right 2 N₀) () (mem_univ ())
  rw [show {x : ℝ | (N : ℝ) ^ (1 : ℝ) * 0 ≤ ‖(0 : ℝ)‖} = univ by ext; simp,
    probReal_univ, Real.rpow_neg_one] at hbound
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_max_left 2 N₀
  linarith [inv_anti₀ zero_lt_two hN2]

end StochDomGE

end ProbabilityTheory

/-! ### Diagonal/off-diagonal operator-norm bounds and `(τ, B)`-orthonormal matrices -/

namespace Matrix

section OpNormBounds

/-- Bridge between the Euclidean `L²` norm of `WithLp.toLp 2 (X.col α)` and
`Real.sqrt (∑ i : Fin d, X i α ^ 2)`. -/
theorem norm_toLp_col_eq_sqrt_sum_sq {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (α : Fin n) :
    ‖WithLp.toLp 2 (fun i : Fin d ↦ X i α)‖ = Real.sqrt (∑ i : Fin d, X i α ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Euclidean `ℓ₂` operator norm of any real rectangular matrix is bounded by its
Frobenius norm. -/
theorem l2_opNorm_le_frobenius_real {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ≤ Real.sqrt (∑ i : ι, ∑ j : κ, A i j ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (∑ i : ι, ∑ j : κ, A i j ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖((Matrix.toEuclideanLin A) x).ofLp i‖ ^ 2
        ≤ ∑ i : ι, (∑ j : κ, A i j ^ 2) * ∑ j : κ, ‖x.ofLp j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hval : ((Matrix.toEuclideanLin A) x).ofLp i = ∑ j : κ, A i j * x.ofLp j := rfl
          rw [hval, Real.norm_eq_abs, sq_abs]
          simpa [Real.norm_eq_abs, sq_abs] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
      _ = (∑ i : ι, ∑ j : κ, A i j ^ 2) * ∑ j : κ, ‖x.ofLp j‖ ^ 2 := by rw [Finset.sum_mul]
  have hf_nn : 0 ≤ ∑ i : ι, ∑ j : κ, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle_sq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤
      (Real.sqrt (∑ i : ι, ∑ j : κ, A i j ^ 2) * ‖x‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hf_nn]
  exact le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Decomposition of the Euclidean operator norm of a real square matrix into its diagonal
operator norm plus the Frobenius norm of its off-diagonal part. -/
theorem l2_opNorm_le_diag_add_offDiag_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ‖A‖ ≤ ‖Matrix.diagonal A.diag‖ +
      Real.sqrt (∑ i : ι, ∑ j ∈ Finset.univ.erase i, A i j ^ 2) := by
  have hsplit : A = Matrix.diagonal A.diag + (A - Matrix.diagonal A.diag) := by abel
  conv_lhs => rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (l2_opNorm_le_frobenius_real (A - Matrix.diagonal A.diag)).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : (A - Matrix.diagonal A.diag) i i ^ 2 = 0 := by simp
  rw [hdiag, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [Matrix.diagonal_apply_ne _ hne]

/-- Entrywise diagonal-plus-off-diagonal bound for the Euclidean operator norm of an `n × n`
real matrix: `‖A‖ ≤ d_max + √(n * (n - 1)) * o_max`. -/
theorem l2_opNorm_le_of_diag_offDiag_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {d_max o_max : ℝ} (hd : 0 ≤ d_max) (ho : 0 ≤ o_max)
    (hdiag : ∀ i : Fin n, |A i i| ≤ d_max) (hoff : ∀ i j : Fin n, i ≠ j → |A i j| ≤ o_max) :
    ‖A‖ ≤ d_max + Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * o_max := by
  refine (l2_opNorm_le_diag_add_offDiag_frobenius A).trans (add_le_add ?_ ?_)
  · rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hd).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hdiag i
  · have hsum_le : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, A i j ^ 2 ≤
        (n : ℝ) * ((n : ℝ) - 1) * o_max ^ 2 := by
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, A i j ^ 2
          ≤ ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, o_max ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hoff i j hne) 2
        _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * o_max ^ 2 := by
            simp [Finset.card_erase_of_mem, mul_assoc]
        _ = (n : ℝ) * ((n : ℝ) - 1) * o_max ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · rw [Nat.cast_sub hn, Nat.cast_one]
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h1)
    calc Real.sqrt (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, A i j ^ 2)
        ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) * o_max ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * Real.sqrt (o_max ^ 2) :=
          Real.sqrt_mul hnn _
      _ = Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * o_max := by rw [Real.sqrt_sq ho]

/-- Supremum diagonal-plus-off-diagonal bound for the Euclidean operator norm of an `n × n`
real matrix: `‖A‖ ≤ (⨆ i, |A i i|) + √(n * (n - 1)) * ⨆_{i ≠ j} |A i j|`. -/
theorem l2_opNorm_le_iSup_diag_add_sqrt_offDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ (⨆ i : Fin n, |A i i|) +
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) *
        (⨆ p : {p : Fin n × Fin n // p.1 ≠ p.2}, |A p.1.1 p.1.2|) :=
  l2_opNorm_le_of_diag_offDiag_le A
    (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    (fun i ↦ le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |A j j|)) i)
    (fun i j hij ↦ le_ciSup
      (Finite.bddAbove_range (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦ |A p.1.1 p.1.2|))
      ⟨(i, j), hij⟩)

end OpNormBounds

section TauBOrthonormal

/-- A real `d × n` matrix `X` is `(τ, B)`-orthonormal if every column has Euclidean norm within
`τ` of `1`, distinct columns have inner product at most `τ` in absolute value, the sum of
squared column-norm deviations is at most `B ^ 2`, and the Euclidean operator norm of `X` is at
most `B`. -/
def IsTauBOrthonormal {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (τ B : ℝ) : Prop :=
  (∀ α : Fin n, |Real.sqrt (∑ i : Fin d, X i α ^ 2) - 1| ≤ τ) ∧
    (∀ α β : Fin n, α ≠ β → |∑ i : Fin d, X i α * X i β| ≤ τ) ∧
    (∑ α : Fin n, (Real.sqrt (∑ i : Fin d, X i α ^ 2) - 1) ^ 2 ≤ B ^ 2) ∧
    ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ B

/-- Definitional unfolding of `Matrix.IsTauBOrthonormal`. -/
@[simp]
theorem isTauBOrthonormal_iff {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (τ B : ℝ) :
    X.IsTauBOrthonormal τ B ↔
      (∀ α : Fin n, |Real.sqrt (∑ i : Fin d, X i α ^ 2) - 1| ≤ τ) ∧
      (∀ α β : Fin n, α ≠ β → |∑ i : Fin d, X i α * X i β| ≤ τ) ∧
      (∑ α : Fin n, (Real.sqrt (∑ i : Fin d, X i α ^ 2) - 1) ^ 2 ≤ B ^ 2) ∧
      ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ B := Iff.rfl

/-- Column-norm deviation bound extracted from `Matrix.IsTauBOrthonormal`. -/
theorem IsTauBOrthonormal.colNorm_sub_one_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (α : Fin n) :
    |Real.sqrt (∑ i : Fin d, X i α ^ 2) - 1| ≤ τ := h.1 α

/-- Off-diagonal column inner-product bound extracted from `Matrix.IsTauBOrthonormal`. -/
theorem IsTauBOrthonormal.offDiag_inner_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) {α β : Fin n} (hne : α ≠ β) :
    |∑ i : Fin d, X i α * X i β| ≤ τ := h.2.1 α β hne

/-- Sum of squared column-norm deviations extracted from `Matrix.IsTauBOrthonormal`. -/
theorem IsTauBOrthonormal.sum_sq_colNorm_sub_one_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) :
    ∑ α : Fin n, (Real.sqrt (∑ i : Fin d, X i α ^ 2) - 1) ^ 2 ≤ B ^ 2 := h.2.2.1

/-- Euclidean operator-norm bound on `X.toEuclideanLin.toContinuousLinearMap` extracted from
`Matrix.IsTauBOrthonormal`. -/
theorem IsTauBOrthonormal.opNorm_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) :
    ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ B := h.2.2.2

/-- Scoped `Matrix.Norms.L2Operator` operator-norm bound `‖X‖ ≤ B` extracted from
`Matrix.IsTauBOrthonormal`. -/
theorem IsTauBOrthonormal.l2_opNorm_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) : ‖X‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  exact h.opNorm_le

/-- The operator-norm parameter `B` in `Matrix.IsTauBOrthonormal` is unconditionally
nonnegative. -/
theorem IsTauBOrthonormal.nonneg_B {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) : 0 ≤ B :=
  (norm_nonneg _).trans h.opNorm_le

/-- The tolerance parameter `τ` in `Matrix.IsTauBOrthonormal` is nonnegative whenever
`0 < n`. -/
theorem IsTauBOrthonormal.nonneg_tau {d n : ℕ} (hn : 0 < n) {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) : 0 ≤ τ :=
  (abs_nonneg _).trans (h.colNorm_sub_one_le ⟨0, hn⟩)

/-- Monotonicity of `Matrix.IsTauBOrthonormal` in `τ ≤ τ'` and `B ≤ B'`. -/
theorem IsTauBOrthonormal.mono {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ τ' B B' : ℝ} (h : X.IsTauBOrthonormal τ B) (hτ : τ ≤ τ') (hB : B ≤ B') :
    X.IsTauBOrthonormal τ' B' :=
  ⟨fun α ↦ (h.colNorm_sub_one_le α).trans hτ,
   fun _ _ hne ↦ (h.offDiag_inner_le hne).trans hτ,
   h.sum_sq_colNorm_sub_one_le.trans (pow_le_pow_left₀ h.nonneg_B hB 2),
   h.opNorm_le.trans hB⟩

/-- Upper bound `√(∑ i, X i α ^ 2) ≤ 1 + τ` on each column norm. -/
theorem IsTauBOrthonormal.colNorm_le_one_add {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (α : Fin n) :
    Real.sqrt (∑ i : Fin d, X i α ^ 2) ≤ 1 + τ := by
  linarith [(abs_le.mp (h.colNorm_sub_one_le α)).2]

/-- Lower bound `1 - τ ≤ √(∑ i, X i α ^ 2)` on each column norm. -/
theorem IsTauBOrthonormal.one_sub_le_colNorm {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (α : Fin n) :
    1 - τ ≤ Real.sqrt (∑ i : Fin d, X i α ^ 2) := by
  linarith [(abs_le.mp (h.colNorm_sub_one_le α)).1]

/-- Diagonal deviation bound for the Gram matrix: `|(Xᵀ * X) α α - 1| ≤ τ ^ 2 + 2 * τ`. -/
theorem IsTauBOrthonormal.diag_gram_sub_one_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (α : Fin n) :
    |(Xᵀ * X) α α - 1| ≤ τ ^ 2 + 2 * τ := by
  set r : ℝ := Real.sqrt (∑ i : Fin d, X i α ^ 2)
  have hsum_nn : 0 ≤ ∑ i : Fin d, X i α ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr_sq : (Xᵀ * X) α α = r ^ 2 := by
    rw [Real.sq_sqrt hsum_nn, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply, sq]
  have hid : r ^ 2 - 1 = (r - 1) ^ 2 + 2 * (r - 1) := by ring
  rw [hr_sq, hid]
  have hdev := h.colNorm_sub_one_le α
  calc |(r - 1) ^ 2 + 2 * (r - 1)|
      ≤ |(r - 1) ^ 2| + |2 * (r - 1)| := abs_add_le _ _
    _ = |r - 1| ^ 2 + 2 * |r - 1| := by rw [abs_pow, abs_mul, abs_two]
    _ ≤ τ ^ 2 + 2 * τ := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hdev 2)
        (mul_le_mul_of_nonneg_left hdev zero_le_two)

/-- Off-diagonal entry bound for the Gram matrix: `|(Xᵀ * X) α β| ≤ τ` for `α ≠ β`. -/
theorem IsTauBOrthonormal.offDiag_gram_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) {α β : Fin n} (hne : α ≠ β) :
    |(Xᵀ * X) α β| ≤ τ := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h.offDiag_inner_le hne

/-- Operator-norm bound on the Gram matrix: `‖Xᵀ * X‖ ≤ B ^ 2`. -/
theorem IsTauBOrthonormal.gram_opNorm_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) : ‖Xᵀ * X‖ ≤ B ^ 2 := by
  have hct : Xᵀ = Xᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial X).symm
  rw [hct, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h.l2_opNorm_le 2

/-- Diagonal operator-norm error of the Gram matrix:
`‖Matrix.diagonal (Xᵀ * X - 1).diag‖ ≤ τ ^ 2 + 2 * τ`. -/
theorem IsTauBOrthonormal.diag_gram_sub_one_opNorm_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (hτ : 0 ≤ τ) :
    ‖Matrix.diagonal (Xᵀ * X - 1).diag‖ ≤ τ ^ 2 + 2 * τ := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α ↦ ?_
  simpa [Real.norm_eq_abs] using h.diag_gram_sub_one_le α

/-- Squared off-diagonal Frobenius error of the Gram matrix:
`∑ α, ∑ β ≠ α, ((Xᵀ * X - 1) α β) ^ 2 ≤ n * (n - 1) * τ ^ 2`. -/
theorem IsTauBOrthonormal.offDiag_gram_frobenius_sq_le {d n : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) :
    ∑ α : Fin n, ∑ β ∈ Finset.univ.erase α,
        ((Xᵀ * X - (1 : Matrix (Fin n) (Fin n) ℝ)) α β) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) - 1) * τ ^ 2 := by
  calc ∑ α : Fin n, ∑ β ∈ Finset.univ.erase α,
          ((Xᵀ * X - (1 : Matrix (Fin n) (Fin n) ℝ)) α β) ^ 2
      ≤ ∑ α : Fin n, ∑ _β ∈ Finset.univ.erase α, τ ^ 2 := by
        refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β hβ ↦ ?_
        have hne : α ≠ β := (Finset.mem_erase.mp hβ).1.symm
        have hsub : (Xᵀ * X - (1 : Matrix (Fin n) (Fin n) ℝ)) α β = (Xᵀ * X) α β := by
          simp [hne]
        rw [hsub, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h.offDiag_gram_le hne) 2
    _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * τ ^ 2 := by simp [Finset.card_erase_of_mem, mul_assoc]
    _ = (n : ℝ) * ((n : ℝ) - 1) * τ ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [Nat.cast_sub hn, Nat.cast_one]

/-- Euclidean operator-norm deviation of the Gram matrix from the identity:
`‖Xᵀ * X - 1‖ ≤ τ ^ 2 + 2 * τ + √(n * (n - 1)) * τ` when `0 ≤ τ`. -/
theorem IsTauBOrthonormal.gram_sub_one_opNorm_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (hτ : 0 ≤ τ) :
    ‖Xᵀ * X - 1‖ ≤ τ ^ 2 + 2 * τ + Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * τ :=
  l2_opNorm_le_of_diag_offDiag_le (Xᵀ * X - 1) (by positivity) hτ
    (fun α ↦ by simpa using h.diag_gram_sub_one_le α)
    (fun α β hne ↦ by
      have hsub : (Xᵀ * X - (1 : Matrix (Fin n) (Fin n) ℝ)) α β = (Xᵀ * X) α β := by
        simp [hne]
      rw [hsub]
      exact h.offDiag_gram_le hne)

/-- Positivity-indexed variant of `Matrix.IsTauBOrthonormal.gram_sub_one_opNorm_le` for
`0 < n`. -/
theorem IsTauBOrthonormal.gram_sub_one_opNorm_le_of_pos {d n : ℕ} (hn : 0 < n)
    {X : Matrix (Fin d) (Fin n) ℝ} {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) :
    ‖Xᵀ * X - 1‖ ≤ τ ^ 2 + 2 * τ + Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * τ :=
  h.gram_sub_one_opNorm_le (h.nonneg_tau hn)

private lemma matrix_pow_sub_one_eq_sub_one_mul_sum {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) : G ^ k - 1 = (G - 1) * ∑ j ∈ Finset.range k, G ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, sub_mul, one_mul, pow_succ']
      abel

/-- Operator-norm bound on `(Xᵀ * X) ^ k - 1` in terms of `‖Xᵀ * X - 1‖` and `B`. -/
theorem IsTauBOrthonormal.gram_pow_sub_one_opNorm_le_gram_sub_one {d n : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (k : ℕ) :
    ‖(Xᵀ * X) ^ k - 1‖ ≤ ‖Xᵀ * X - 1‖ * ∑ j ∈ Finset.range k, B ^ (2 * j) := by
  rw [matrix_pow_sub_one_eq_sub_one_mul_sum]
  refine (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _))
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpow : ∀ m : ℕ, ‖(Xᵀ * X) ^ m‖ ≤ B ^ (2 * m) := fun m ↦ by
    induction m with
    | zero => simpa using Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)
    | succ m ihm =>
        rw [pow_succ, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
        exact (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul ihm h.gram_opNorm_le (norm_nonneg _) (pow_nonneg h.nonneg_B _))
  exact hpow j

/-- Operator-norm bound on `(Xᵀ * X) ^ k - 1` for a `(τ, B)`-orthonormal matrix with
`0 ≤ τ`. -/
theorem IsTauBOrthonormal.gram_pow_sub_one_opNorm_le {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (hτ : 0 ≤ τ) (k : ℕ) :
    ‖(Xᵀ * X) ^ k - 1‖ ≤
      (τ ^ 2 + 2 * τ + Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * τ) *
        ∑ j ∈ Finset.range k, B ^ (2 * j) :=
  (h.gram_pow_sub_one_opNorm_le_gram_sub_one k).trans
    (mul_le_mul_of_nonneg_right (h.gram_sub_one_opNorm_le hτ)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg h.nonneg_B _))

/-- Positivity-indexed variant of `Matrix.IsTauBOrthonormal.gram_pow_sub_one_opNorm_le` for
`0 < n`. -/
theorem IsTauBOrthonormal.gram_pow_sub_one_opNorm_le_of_pos {d n : ℕ} (hn : 0 < n)
    {X : Matrix (Fin d) (Fin n) ℝ} {τ B : ℝ} (h : X.IsTauBOrthonormal τ B) (k : ℕ) :
    ‖(Xᵀ * X) ^ k - 1‖ ≤
      (τ ^ 2 + 2 * τ + Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * τ) *
        ∑ j ∈ Finset.range k, B ^ (2 * j) :=
  h.gram_pow_sub_one_opNorm_le (h.nonneg_tau hn) k

/-- The `d × d` identity matrix is `(0, 1)`-orthonormal. -/
theorem isTauBOrthonormal_one (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).IsTauBOrthonormal 0 1 := by
  refine ⟨fun α ↦ ?_, fun α β hne ↦ ?_, ?_, ?_⟩
  · have hsum : ∑ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i α) ^ 2 = 1 := by
      simp [Matrix.one_apply]
    simp [hsum]
  · have hsum : ∑ i : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i α *
        (1 : Matrix (Fin d) (Fin d) ℝ) i β = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = α
      · subst hi
        simp [Matrix.one_apply_ne hne]
      · simp [Matrix.one_apply_ne hi]
    simp [hsum]
  · have hcol : ∀ α : Fin d,
        (Real.sqrt (∑ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i α) ^ 2) - 1) ^ 2 = 0 :=
      fun α ↦ by
        have hsum : ∑ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i α) ^ 2 = 1 := by
          simp [Matrix.one_apply]
        simp [hsum]
    simp [hcol]
  · change ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1
    exact Matrix.l2_opNorm_one_le

/-- Concrete non-diagonal, non-orthogonal `2 × 2` witness satisfying `Matrix.IsTauBOrthonormal`
with strictly positive parameters `0 < τ` and `0 < B`, `X ≠ 1`, and `Xᵀ * X ≠ 1`. -/
theorem exists_isTauBOrthonormal_nontrivial :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (τ B : ℝ),
      0 < τ ∧ 0 < B ∧ X ≠ 1 ∧ Xᵀ * X ≠ 1 ∧ X.IsTauBOrthonormal τ B := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 0; 1, 1 / 2]
  refine ⟨X, 1 / 2, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro h1
    have h00 := congrFun (congrFun h1 0) 0
    simp [X] at h00
    norm_num at h00
  · intro h1
    have h01 := congrFun (congrFun h1 0) 1
    simp [X, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have hc0 : Real.sqrt (∑ i : Fin 2, X i 0 ^ 2) = 5 / 4 := by
      rw [Fin.sum_univ_two]
      simp only [X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [show ((3 / 4 : ℝ) ^ 2 + 1 ^ 2) = (5 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hc1 : Real.sqrt (∑ i : Fin 2, X i 1 ^ 2) = 1 / 2 := by
      rw [Fin.sum_univ_two]
      simp only [X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [show ((0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    refine ⟨fun α ↦ ?_, fun α β hne ↦ ?_, ?_, ?_⟩
    · fin_cases α
      · dsimp; rw [hc0]; norm_num
      · dsimp; rw [hc1]; norm_num
    · fin_cases α <;> fin_cases β
      · exact absurd rfl hne
      · simp [X, Fin.sum_univ_two]
      · simp [X, Fin.sum_univ_two]
      · exact absurd rfl hne
    · rw [Fin.sum_univ_two, hc0, hc1]
      norm_num
    · change ‖X‖ ≤ 2
      refine (l2_opNorm_le_frobenius_real X).trans ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)

end TauBOrthonormal

end Matrix
