module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Discrete-Time Wave Operators, Scattering Operator, and Reducing Subspaces

This module develops discrete-time Møller scattering theory for pairs of unitary operators
`U U₀ : unitary (H →L[𝕜] H)` on a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`).

We define the discrete wave comparison operators $W(n) = U^{-n} U_0^n$ (`discreteWaveComparison`),
forward ($n \to +\infty$) and backward ($n \to -\infty$) wave convergence predicates and
`Filter.limUnder`-totalized limits (`HasDiscreteWaveLimitPlus`, `HasDiscreteWaveLimitMinus`,
`discreteWaveLimitPlus`, `discreteWaveLimitMinus`), closed invariant domains and density /
Hilbert-basis extension theorems (`hasDiscreteWaveLimitPlus_of_dense`,
`hasDiscreteWaveLimitPlus_of_hilbertBasis`), bundled linear isometries (`discreteWaveIsometryPlus`,
`discreteWaveIsometryMinus`), range and cokernel invariance under $U^m$
(`map_zpow_range_discreteWaveIsometryPlus`, `map_zpow_coker_discreteWaveIsometryPlus`,
`isReducing_zpow_range_discreteWaveIsometryPlus`), the discrete scattering operator
$S = \Omega_+^* \Omega_-$ (`discreteScatteringOp`) with free-evolution commutation, isometry iff
$\mathrm{ran}(\Omega_-) \le \mathrm{ran}(\Omega_+)$, and unitarity iff
$\mathrm{ran}(\Omega_+) = \mathrm{ran}(\Omega_-)$, and the chain rule. All theorems are proved
under standard Lean axioms.

## Main declarations

- `ContinuousLinearMap.discreteWaveComparison`, `ContinuousLinearMap.HasDiscreteWaveLimitPlus`,
  `ContinuousLinearMap.HasDiscreteWaveLimitMinus`, `ContinuousLinearMap.discreteWaveLimitPlus`,
  `ContinuousLinearMap.discreteWaveLimitMinus`
- `ContinuousLinearMap.discreteWaveDomainPlus`, `ContinuousLinearMap.discreteWaveDomainMinus`,
  `ContinuousLinearMap.hasDiscreteWaveLimitPlus_of_dense`,
  `ContinuousLinearMap.hasDiscreteWaveLimitPlus_of_hilbertBasis`
- `ContinuousLinearMap.discreteWaveIsometryPlus`, `ContinuousLinearMap.discreteWaveIsometryMinus`,
  `ContinuousLinearMap.isReducing_zpow_range_discreteWaveIsometryPlus`,
  `ContinuousLinearMap.isReducing_zpow_range_discreteWaveIsometryMinus`
- `ContinuousLinearMap.discreteScatteringOp`, `ContinuousLinearMap.discreteScatteringOp_comm_zpow`,
  `ContinuousLinearMap.isometry_discreteScatteringOp_iff`,
  `ContinuousLinearMap.discreteScatteringOp_mem_unitary_iff`
- `ContinuousLinearMap.HasDiscreteWaveLimitPlus.trans`,
  `ContinuousLinearMap.HasDiscreteWaveLimitMinus.trans`,
  `ContinuousLinearMap.discreteWaveIsometryPlus_comp_eq`,
  `ContinuousLinearMap.discreteWaveIsometryMinus_comp_eq`
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-! ### Private helpers for unitary powers and index shifts -/

private lemma coe_zpow_zero (U : unitary (H →L[𝕜] H)) : (↑(U ^ (0 : ℤ)) : H →L[𝕜] H) = 1 := by
  rw [zpow_zero, OneMemClass.coe_one]

private lemma coe_zpow_add_apply (U : unitary (H →L[𝕜] H)) (m n : ℤ) (x : H) :
    (↑(U ^ m) : H →L[𝕜] H) ((↑(U ^ n) : H →L[𝕜] H) x) = (↑(U ^ (m + n)) : H →L[𝕜] H) x := by
  rw [← comp_apply, ← mul_def, ← Submonoid.coe_mul, ← zpow_add]

private lemma coe_zpow_neg_eq_adjoint (U : unitary (H →L[𝕜] H)) (m : ℤ) :
    (↑(U ^ (-m)) : H →L[𝕜] H) = (↑(U ^ m) : H →L[𝕜] H).adjoint := by
  rw [zpow_neg, ← Unitary.star_eq_inv, Unitary.coe_star, star_eq_adjoint]

private lemma coe_inv_zpow (U : unitary (H →L[𝕜] H)) (n : ℤ) :
    (↑(U⁻¹ ^ n) : H →L[𝕜] H) = (↑(U ^ (-n)) : H →L[𝕜] H) := by rw [inv_zpow, zpow_neg]

omit [CompleteSpace H] in
private lemma clm_one_apply (x : H) : (1 : H →L[𝕜] H) x = x := by rw [one_def, id_apply]

private lemma tendsto_toNat_add_int (m : ℤ) :
    Tendsto (fun n : ℕ ↦ ((n : ℤ) + m).toNat) atTop atTop := by
  rw [tendsto_atTop_atTop]; refine fun b ↦ ⟨b + m.natAbs, fun n hn ↦ ?_⟩
  rw [← Int.ofNat_le, Int.toNat_of_nonneg (by omega)]; omega

private lemma eventually_coe_toNat_add_int (m : ℤ) :
    ∀ᶠ n : ℕ in atTop, (((((n : ℤ) + m).toNat : ℕ) : ℤ)) = (n : ℤ) + m :=
  eventually_atTop.mpr ⟨m.natAbs, fun _ hn ↦ Int.toNat_of_nonneg (by omega)⟩

/-! ### Discrete wave comparison operators -/

/-- The discrete wave comparison operator $W(n) = U^{-n} U_0^n$ for unitary operators `U, U₀`. -/
noncomputable def discreteWaveComparison (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ) : H →L[𝕜] H :=
  (↑(U ^ (-n)) : H →L[𝕜] H).comp (↑(U₀ ^ n) : H →L[𝕜] H)

/-- Definitional unfolding of `discreteWaveComparison`. -/
theorem discreteWaveComparison_def (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ) :
    discreteWaveComparison U U₀ n = (↑(U ^ (-n)) : H →L[𝕜] H).comp (↑(U₀ ^ n) : H →L[𝕜] H) := by rfl

/-- Pointwise evaluation of `discreteWaveComparison`: $W(n) x = U^{-n}(U_0^n x)$. -/
@[simp, grind =] theorem discreteWaveComparison_apply (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ)
    (x : H) :
    discreteWaveComparison U U₀ n x = (↑(U ^ (-n)) : H →L[𝕜] H) ((↑(U₀ ^ n) : H →L[𝕜] H) x) := by
  rfl

/-- At integer time $n = 0$, `discreteWaveComparison` is the identity. -/
@[simp] theorem discreteWaveComparison_zero (U U₀ : unitary (H →L[𝕜] H)) :
    discreteWaveComparison U U₀ 0 = 1 := by
  rw [discreteWaveComparison_def, neg_zero, coe_zpow_zero, coe_zpow_zero, ← mul_def, one_mul]

/-- Comparing a unitary operator with itself gives the identity at every integer time. -/
@[simp] theorem discreteWaveComparison_self (U : unitary (H →L[𝕜] H)) (n : ℤ) :
    discreteWaveComparison U U n = 1 := by
  rw [discreteWaveComparison_def, ← mul_def, ← Submonoid.coe_mul, ← zpow_add, neg_add_cancel,
    coe_zpow_zero]

/-- Inverting both unitary operators negates the time argument of `discreteWaveComparison`. -/
@[simp] theorem discreteWaveComparison_inv (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ) :
    discreteWaveComparison U⁻¹ U₀⁻¹ n = discreteWaveComparison U U₀ (-n) := by
  rw [discreteWaveComparison_def, discreteWaveComparison_def, coe_inv_zpow, coe_inv_zpow, neg_neg]

/-- Every discrete wave comparison operator lies in `unitary (H →L[𝕜] H)`. -/
theorem discreteWaveComparison_mem_unitary (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ) :
    discreteWaveComparison U U₀ n ∈ unitary (H →L[𝕜] H) := by
  rw [discreteWaveComparison_def, ← mul_def, ← Submonoid.coe_mul]; exact SetLike.coe_mem _

/-- Discrete wave comparison operators preserve norms. -/
theorem norm_discreteWaveComparison (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ) (x : H) :
    ‖discreteWaveComparison U U₀ n x‖ = ‖x‖ := by
  rw [discreteWaveComparison_apply, Unitary.norm_map, Unitary.norm_map]

/-- Discrete wave comparison operators preserve inner products. -/
theorem inner_discreteWaveComparison (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ) (x y : H) :
    ⟪discreteWaveComparison U U₀ n x, discreteWaveComparison U U₀ n y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [discreteWaveComparison_apply, discreteWaveComparison_apply, Unitary.inner_map_map,
    Unitary.inner_map_map]

/-- Time-shift identity $W(n)(U_0^m x) = U^m(W(n + m) x)$. -/
theorem discreteWaveComparison_zpow_apply (U U₀ : unitary (H →L[𝕜] H)) (n m : ℤ) (x : H) :
    discreteWaveComparison U U₀ n ((↑(U₀ ^ m) : H →L[𝕜] H) x) =
      (↑(U ^ m) : H →L[𝕜] H) (discreteWaveComparison U U₀ (n + m) x) := by
  rw [discreteWaveComparison_apply, coe_zpow_add_apply, discreteWaveComparison_apply,
    coe_zpow_add_apply, show m + -(n + m) = -n by ring]

/-- Isometric orbit-distance identity $\lVert U^n y - U_0^n x \rVert = \lVert y - W(n) x \rVert$. -/
theorem norm_zpow_sub_eq_norm_sub_discreteWaveComparison (U U₀ : unitary (H →L[𝕜] H)) (n : ℤ)
    (x y : H) : ‖(↑(U ^ n) : H →L[𝕜] H) y - (↑(U₀ ^ n) : H →L[𝕜] H) x‖ =
      ‖y - discreteWaveComparison U U₀ n x‖ := by
  rw [← Unitary.norm_map (U ^ (-n)), map_sub, coe_zpow_add_apply, neg_add_cancel, coe_zpow_zero,
    clm_one_apply, discreteWaveComparison_apply]

/-! ### Forward and backward discrete wave limits -/

/-- Forward discrete wave convergence predicate: $W(n) x$ converges in norm as $n \to \infty$. -/
def HasDiscreteWaveLimitPlus (U U₀ : unitary (H →L[𝕜] H)) (x : H) : Prop :=
  ∃ y : H, Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x) atTop (𝓝 y)

/-- Backward discrete wave convergence predicate: $W(-n) x$ converges in norm as $n \to \infty$. -/
def HasDiscreteWaveLimitMinus (U U₀ : unitary (H →L[𝕜] H)) (x : H) : Prop :=
  ∃ y : H, Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x) atTop (𝓝 y)

/-- Definitional equality for `HasDiscreteWaveLimitPlus`. -/
theorem hasDiscreteWaveLimitPlus_def (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    HasDiscreteWaveLimitPlus U U₀ x =
      ∃ y : H, Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x) atTop (𝓝 y) := by rfl

/-- Definitional equality for `HasDiscreteWaveLimitMinus`. -/
theorem hasDiscreteWaveLimitMinus_def (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    HasDiscreteWaveLimitMinus U U₀ x =
      ∃ y : H, Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x) atTop (𝓝 y) := by rfl

/-- Unfolding characterization of `HasDiscreteWaveLimitPlus`. -/
theorem hasDiscreteWaveLimitPlus_iff (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    HasDiscreteWaveLimitPlus U U₀ x ↔
      ∃ y : H, Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x) atTop (𝓝 y) := by rfl

/-- Unfolding characterization of `HasDiscreteWaveLimitMinus`. -/
theorem hasDiscreteWaveLimitMinus_iff (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    HasDiscreteWaveLimitMinus U U₀ x ↔
      ∃ y : H, Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x) atTop (𝓝 y) := by rfl

/-- Backward discrete wave convergence for `(U, U₀)` equals forward convergence for
`(U⁻¹, U₀⁻¹)`. -/
theorem hasDiscreteWaveLimitMinus_iff_inv (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    HasDiscreteWaveLimitMinus U U₀ x ↔ HasDiscreteWaveLimitPlus U⁻¹ U₀⁻¹ x := by
  simp only [hasDiscreteWaveLimitMinus_iff, hasDiscreteWaveLimitPlus_iff,
    discreteWaveComparison_inv]

/-- Forward discrete Møller wave limit $\Omega_+(U, U_0) x$, totalized via `Filter.limUnder`. -/
noncomputable def discreteWaveLimitPlus (U U₀ : unitary (H →L[𝕜] H)) (x : H) : H :=
  limUnder atTop (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x)

/-- Backward discrete Møller wave limit $\Omega_-(U, U_0) x$, totalized via `Filter.limUnder`. -/
noncomputable def discreteWaveLimitMinus (U U₀ : unitary (H →L[𝕜] H)) (x : H) : H :=
  limUnder atTop (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x)

/-- Definitional unfolding of `discreteWaveLimitPlus`. -/
theorem discreteWaveLimitPlus_def (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    discreteWaveLimitPlus U U₀ x =
      limUnder atTop (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x) := by rfl

/-- Definitional unfolding of `discreteWaveLimitMinus`. -/
theorem discreteWaveLimitMinus_def (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    discreteWaveLimitMinus U U₀ x =
      limUnder atTop (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x) := by rfl

/-- Backward discrete wave limit of `(U, U₀)` equals forward wave limit of `(U⁻¹, U₀⁻¹)`. -/
theorem discreteWaveLimitMinus_eq_inv (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    discreteWaveLimitMinus U U₀ x = discreteWaveLimitPlus U⁻¹ U₀⁻¹ x := by
  simp only [discreteWaveLimitMinus_def, discreteWaveLimitPlus_def, discreteWaveComparison_inv]

section WaveLimitOps

variable {U U₀ : unitary (H →L[𝕜] H)}

/-- Convergence of $W(n) x$ to `discreteWaveLimitPlus U U₀ x` when the limit exists. -/
theorem HasDiscreteWaveLimitPlus.tendsto {x : H} (hx : HasDiscreteWaveLimitPlus U U₀ x) :
    Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x) atTop
      (𝓝 (discreteWaveLimitPlus U U₀ x)) := by
  rw [discreteWaveLimitPlus_def]
  exact tendsto_nhds_limUnder ((hasDiscreteWaveLimitPlus_iff U U₀ x).mp hx)

/-- Uniqueness of `discreteWaveLimitPlus` from filter convergence. -/
theorem HasDiscreteWaveLimitPlus.eq {x y : H}
    (hy : Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x) atTop (𝓝 y)) :
    discreteWaveLimitPlus U U₀ x = y := by rw [discreteWaveLimitPlus_def]; exact hy.limUnder_eq

/-- Characterization of `discreteWaveLimitPlus` via convergence when the limit exists. -/
theorem HasDiscreteWaveLimitPlus.eq_iff {x y : H} (hx : HasDiscreteWaveLimitPlus U U₀ x) :
    discreteWaveLimitPlus U U₀ x = y ↔
      Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) x) atTop (𝓝 y) := by
  rw [discreteWaveLimitPlus_def]
  exact Filter.limUnder_eq_iff ((hasDiscreteWaveLimitPlus_iff U U₀ x).mp hx)

/-- Convergence of $W(-n) x$ to `discreteWaveLimitMinus U U₀ x` when the limit exists. -/
theorem HasDiscreteWaveLimitMinus.tendsto {x : H} (hx : HasDiscreteWaveLimitMinus U U₀ x) :
    Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x) atTop
      (𝓝 (discreteWaveLimitMinus U U₀ x)) := by
  rw [discreteWaveLimitMinus_def]
  exact tendsto_nhds_limUnder ((hasDiscreteWaveLimitMinus_iff U U₀ x).mp hx)

/-- Uniqueness of `discreteWaveLimitMinus` from filter convergence. -/
theorem HasDiscreteWaveLimitMinus.eq {x y : H}
    (hy : Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x) atTop (𝓝 y)) :
    discreteWaveLimitMinus U U₀ x = y := by rw [discreteWaveLimitMinus_def]; exact hy.limUnder_eq

/-- Characterization of `discreteWaveLimitMinus` via convergence when the limit exists. -/
theorem HasDiscreteWaveLimitMinus.eq_iff {x y : H} (hx : HasDiscreteWaveLimitMinus U U₀ x) :
    discreteWaveLimitMinus U U₀ x = y ↔
      Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (-(n : ℤ)) x) atTop (𝓝 y) := by
  rw [discreteWaveLimitMinus_def]
  exact Filter.limUnder_eq_iff ((hasDiscreteWaveLimitMinus_iff U U₀ x).mp hx)

/-- Forward discrete wave convergence is closed under addition. -/
theorem HasDiscreteWaveLimitPlus.add {x y : H} (hx : HasDiscreteWaveLimitPlus U U₀ x)
    (hy : HasDiscreteWaveLimitPlus U U₀ y) : HasDiscreteWaveLimitPlus U U₀ (x + y) :=
  ⟨discreteWaveLimitPlus U U₀ x + discreteWaveLimitPlus U U₀ y, by
    simpa only [map_add] using hx.tendsto.add hy.tendsto⟩

/-- Additivity of `discreteWaveLimitPlus` on its convergence domain. -/
theorem HasDiscreteWaveLimitPlus.discreteWaveLimitPlus_add {x y : H}
    (hx : HasDiscreteWaveLimitPlus U U₀ x) (hy : HasDiscreteWaveLimitPlus U U₀ y) :
    discreteWaveLimitPlus U U₀ (x + y) =
      discreteWaveLimitPlus U U₀ x + discreteWaveLimitPlus U U₀ y :=
  HasDiscreteWaveLimitPlus.eq (by simpa only [map_add] using hx.tendsto.add hy.tendsto)

/-- Backward discrete wave convergence is closed under addition. -/
theorem HasDiscreteWaveLimitMinus.add {x y : H} (hx : HasDiscreteWaveLimitMinus U U₀ x)
    (hy : HasDiscreteWaveLimitMinus U U₀ y) : HasDiscreteWaveLimitMinus U U₀ (x + y) :=
  (hasDiscreteWaveLimitMinus_iff_inv U U₀ _).mpr
    (((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).add
      ((hasDiscreteWaveLimitMinus_iff_inv U U₀ y).mp hy))

/-- Additivity of `discreteWaveLimitMinus` on its convergence domain. -/
theorem HasDiscreteWaveLimitMinus.discreteWaveLimitMinus_add {x y : H}
    (hx : HasDiscreteWaveLimitMinus U U₀ x) (hy : HasDiscreteWaveLimitMinus U U₀ y) :
    discreteWaveLimitMinus U U₀ (x + y) =
      discreteWaveLimitMinus U U₀ x + discreteWaveLimitMinus U U₀ y := by
  simp only [discreteWaveLimitMinus_eq_inv]
  exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).discreteWaveLimitPlus_add
    ((hasDiscreteWaveLimitMinus_iff_inv U U₀ y).mp hy)

/-- Forward discrete wave convergence is closed under negation. -/
theorem HasDiscreteWaveLimitPlus.neg {x : H} (hx : HasDiscreteWaveLimitPlus U U₀ x) :
    HasDiscreteWaveLimitPlus U U₀ (-x) :=
  ⟨-discreteWaveLimitPlus U U₀ x, by simpa only [map_neg] using hx.tendsto.neg⟩

/-- Compatibility of `discreteWaveLimitPlus` with negation. -/
theorem HasDiscreteWaveLimitPlus.discreteWaveLimitPlus_neg {x : H}
    (hx : HasDiscreteWaveLimitPlus U U₀ x) :
    discreteWaveLimitPlus U U₀ (-x) = -discreteWaveLimitPlus U U₀ x :=
  HasDiscreteWaveLimitPlus.eq (by simpa only [map_neg] using hx.tendsto.neg)

/-- Backward discrete wave convergence is closed under negation. -/
theorem HasDiscreteWaveLimitMinus.neg {x : H} (hx : HasDiscreteWaveLimitMinus U U₀ x) :
    HasDiscreteWaveLimitMinus U U₀ (-x) :=
  (hasDiscreteWaveLimitMinus_iff_inv U U₀ _).mpr
    ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).neg

/-- Compatibility of `discreteWaveLimitMinus` with negation. -/
theorem HasDiscreteWaveLimitMinus.discreteWaveLimitMinus_neg {x : H}
    (hx : HasDiscreteWaveLimitMinus U U₀ x) :
    discreteWaveLimitMinus U U₀ (-x) = -discreteWaveLimitMinus U U₀ x := by
  simp only [discreteWaveLimitMinus_eq_inv]
  exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).discreteWaveLimitPlus_neg

/-- Forward discrete wave convergence is closed under subtraction. -/
theorem HasDiscreteWaveLimitPlus.sub {x y : H} (hx : HasDiscreteWaveLimitPlus U U₀ x)
    (hy : HasDiscreteWaveLimitPlus U U₀ y) : HasDiscreteWaveLimitPlus U U₀ (x - y) :=
  ⟨discreteWaveLimitPlus U U₀ x - discreteWaveLimitPlus U U₀ y, by
    simpa only [map_sub] using hx.tendsto.sub hy.tendsto⟩

/-- Compatibility of `discreteWaveLimitPlus` with subtraction. -/
theorem HasDiscreteWaveLimitPlus.discreteWaveLimitPlus_sub {x y : H}
    (hx : HasDiscreteWaveLimitPlus U U₀ x) (hy : HasDiscreteWaveLimitPlus U U₀ y) :
    discreteWaveLimitPlus U U₀ (x - y) =
      discreteWaveLimitPlus U U₀ x - discreteWaveLimitPlus U U₀ y :=
  HasDiscreteWaveLimitPlus.eq (by simpa only [map_sub] using hx.tendsto.sub hy.tendsto)

/-- Backward discrete wave convergence is closed under subtraction. -/
theorem HasDiscreteWaveLimitMinus.sub {x y : H} (hx : HasDiscreteWaveLimitMinus U U₀ x)
    (hy : HasDiscreteWaveLimitMinus U U₀ y) : HasDiscreteWaveLimitMinus U U₀ (x - y) :=
  (hasDiscreteWaveLimitMinus_iff_inv U U₀ _).mpr
    (((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).sub
      ((hasDiscreteWaveLimitMinus_iff_inv U U₀ y).mp hy))

/-- Compatibility of `discreteWaveLimitMinus` with subtraction. -/
theorem HasDiscreteWaveLimitMinus.discreteWaveLimitMinus_sub {x y : H}
    (hx : HasDiscreteWaveLimitMinus U U₀ x) (hy : HasDiscreteWaveLimitMinus U U₀ y) :
    discreteWaveLimitMinus U U₀ (x - y) =
      discreteWaveLimitMinus U U₀ x - discreteWaveLimitMinus U U₀ y := by
  simp only [discreteWaveLimitMinus_eq_inv]
  exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).discreteWaveLimitPlus_sub
    ((hasDiscreteWaveLimitMinus_iff_inv U U₀ y).mp hy)

/-- Forward discrete wave convergence is closed under scalar multiplication. -/
theorem HasDiscreteWaveLimitPlus.smul {x : H} (hx : HasDiscreteWaveLimitPlus U U₀ x) (c : 𝕜) :
    HasDiscreteWaveLimitPlus U U₀ (c • x) :=
  ⟨c • discreteWaveLimitPlus U U₀ x, by simpa only [map_smul] using hx.tendsto.const_smul c⟩

/-- Homogeneity of `discreteWaveLimitPlus` on its convergence domain. -/
theorem HasDiscreteWaveLimitPlus.discreteWaveLimitPlus_smul {x : H}
    (hx : HasDiscreteWaveLimitPlus U U₀ x) (c : 𝕜) :
    discreteWaveLimitPlus U U₀ (c • x) = c • discreteWaveLimitPlus U U₀ x :=
  HasDiscreteWaveLimitPlus.eq (by simpa only [map_smul] using hx.tendsto.const_smul c)

/-- Backward discrete wave convergence is closed under scalar multiplication. -/
theorem HasDiscreteWaveLimitMinus.smul {x : H} (hx : HasDiscreteWaveLimitMinus U U₀ x) (c : 𝕜) :
    HasDiscreteWaveLimitMinus U U₀ (c • x) :=
  (hasDiscreteWaveLimitMinus_iff_inv U U₀ _).mpr
    (((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).smul c)

/-- Homogeneity of `discreteWaveLimitMinus` on its convergence domain. -/
theorem HasDiscreteWaveLimitMinus.discreteWaveLimitMinus_smul {x : H}
    (hx : HasDiscreteWaveLimitMinus U U₀ x) (c : 𝕜) :
    discreteWaveLimitMinus U U₀ (c • x) = c • discreteWaveLimitMinus U U₀ x := by
  simp only [discreteWaveLimitMinus_eq_inv]
  exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).discreteWaveLimitPlus_smul c

/-- Inner-product preservation by `discreteWaveLimitPlus`. -/
theorem HasDiscreteWaveLimitPlus.inner {x y : H} (hx : HasDiscreteWaveLimitPlus U U₀ x)
    (hy : HasDiscreteWaveLimitPlus U U₀ y) :
    ⟪discreteWaveLimitPlus U U₀ x, discreteWaveLimitPlus U U₀ y⟫_𝕜 = ⟪x, y⟫_𝕜 :=
  tendsto_nhds_unique (hx.tendsto.inner hy.tendsto)
    (by simpa only [inner_discreteWaveComparison] using tendsto_const_nhds)

/-- Norm preservation by `discreteWaveLimitPlus`. -/
theorem HasDiscreteWaveLimitPlus.norm {x : H} (hx : HasDiscreteWaveLimitPlus U U₀ x) :
    ‖discreteWaveLimitPlus U U₀ x‖ = ‖x‖ :=
  tendsto_nhds_unique hx.tendsto.norm
    (by simpa only [norm_discreteWaveComparison] using tendsto_const_nhds)

/-- Inner-product preservation by `discreteWaveLimitMinus`. -/
theorem HasDiscreteWaveLimitMinus.inner {x y : H} (hx : HasDiscreteWaveLimitMinus U U₀ x)
    (hy : HasDiscreteWaveLimitMinus U U₀ y) :
    ⟪discreteWaveLimitMinus U U₀ x, discreteWaveLimitMinus U U₀ y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  simp only [discreteWaveLimitMinus_eq_inv]
  exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).inner
    ((hasDiscreteWaveLimitMinus_iff_inv U U₀ y).mp hy)

/-- Norm preservation by `discreteWaveLimitMinus`. -/
theorem HasDiscreteWaveLimitMinus.norm {x : H} (hx : HasDiscreteWaveLimitMinus U U₀ x) :
    ‖discreteWaveLimitMinus U U₀ x‖ = ‖x‖ := by
  rw [discreteWaveLimitMinus_eq_inv]; exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).norm

/-- Forward asymptotic orbit tracking: $\lVert U^n \Omega_+ x - U_0^n x \rVert \to 0$. -/
theorem HasDiscreteWaveLimitPlus.tendsto_norm_zpow_sub {x : H}
    (hx : HasDiscreteWaveLimitPlus U U₀ x) :
    Tendsto (fun n : ℕ ↦ ‖(↑(U ^ (n : ℤ)) : H →L[𝕜] H) (discreteWaveLimitPlus U U₀ x) -
      (↑(U₀ ^ (n : ℤ)) : H →L[𝕜] H) x‖) atTop (𝓝 0) :=
  (tendsto_iff_norm_sub_tendsto_zero.mp hx.tendsto).congr fun n ↦ by
    rw [norm_zpow_sub_eq_norm_sub_discreteWaveComparison, norm_sub_rev]

/-- Backward asymptotic orbit tracking: $\lVert U^{-n} \Omega_- x - U_0^{-n} x \rVert \to 0$. -/
theorem HasDiscreteWaveLimitMinus.tendsto_norm_zpow_sub {x : H}
    (hx : HasDiscreteWaveLimitMinus U U₀ x) :
    Tendsto (fun n : ℕ ↦ ‖(↑(U ^ (-(n : ℤ))) : H →L[𝕜] H) (discreteWaveLimitMinus U U₀ x) -
      (↑(U₀ ^ (-(n : ℤ))) : H →L[𝕜] H) x‖) atTop (𝓝 0) := by
  simpa only [discreteWaveLimitMinus_eq_inv, coe_inv_zpow, neg_neg] using
    ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).tendsto_norm_zpow_sub

private lemma tendsto_discreteWaveComparison_zpow {x : H} (hx : HasDiscreteWaveLimitPlus U U₀ x)
    (m : ℤ) : Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ (n : ℤ) ((↑(U₀ ^ m) : H →L[𝕜] H) x))
      atTop (𝓝 ((↑(U ^ m) : H →L[𝕜] H) (discreteWaveLimitPlus U U₀ x))) := by
  have hshift : Tendsto (fun n : ℕ ↦ discreteWaveComparison U U₀ ((n : ℤ) + m) x)
      atTop (𝓝 (discreteWaveLimitPlus U U₀ x)) := by
    refine (hx.tendsto.comp (tendsto_toNat_add_int m)).congr' ?_
    filter_upwards [eventually_coe_toNat_add_int m] with n hn
    change discreteWaveComparison U U₀ ((((n : ℤ) + m).toNat : ℕ) : ℤ) x = _
    rw [hn]
  exact (((↑(U ^ m) : H →L[𝕜] H).continuous.tendsto _).comp hshift).congr
    fun n ↦ (discreteWaveComparison_zpow_apply U U₀ (n : ℤ) m x).symm

/-- Forward discrete wave convergence domain is invariant under every $U_0^m$. -/
theorem HasDiscreteWaveLimitPlus.map_zpow {x : H} (hx : HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    HasDiscreteWaveLimitPlus U U₀ ((↑(U₀ ^ m) : H →L[𝕜] H) x) :=
  ⟨_, tendsto_discreteWaveComparison_zpow hx m⟩

/-- **Forward intertwining theorem**: $\Omega_+(U, U_0)(U_0^m x) = U^m(\Omega_+(U, U_0) x)$. -/
theorem HasDiscreteWaveLimitPlus.discreteWaveLimitPlus_zpow {x : H}
    (hx : HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    discreteWaveLimitPlus U U₀ ((↑(U₀ ^ m) : H →L[𝕜] H) x) =
      (↑(U ^ m) : H →L[𝕜] H) (discreteWaveLimitPlus U U₀ x) :=
  HasDiscreteWaveLimitPlus.eq (tendsto_discreteWaveComparison_zpow hx m)

/-- Backward discrete wave convergence domain is invariant under every $U_0^m$. -/
theorem HasDiscreteWaveLimitMinus.map_zpow {x : H} (hx : HasDiscreteWaveLimitMinus U U₀ x)
    (m : ℤ) : HasDiscreteWaveLimitMinus U U₀ ((↑(U₀ ^ m) : H →L[𝕜] H) x) := by
  have hU₀ : (↑(U₀ ^ m) : H →L[𝕜] H) = (↑(U₀⁻¹ ^ (-m)) : H →L[𝕜] H) := by rw [coe_inv_zpow, neg_neg]
  rw [hasDiscreteWaveLimitMinus_iff_inv, hU₀]
  exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).map_zpow (-m)

/-- **Backward intertwining theorem**: $\Omega_-(U, U_0)(U_0^m x) = U^m(\Omega_-(U, U_0) x)$. -/
theorem HasDiscreteWaveLimitMinus.discreteWaveLimitMinus_zpow {x : H}
    (hx : HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    discreteWaveLimitMinus U U₀ ((↑(U₀ ^ m) : H →L[𝕜] H) x) =
      (↑(U ^ m) : H →L[𝕜] H) (discreteWaveLimitMinus U U₀ x) := by
  have hU : (↑(U ^ m) : H →L[𝕜] H) = (↑(U⁻¹ ^ (-m)) : H →L[𝕜] H) := by rw [coe_inv_zpow, neg_neg]
  have hU₀ : (↑(U₀ ^ m) : H →L[𝕜] H) = (↑(U₀⁻¹ ^ (-m)) : H →L[𝕜] H) := by
    rw [coe_inv_zpow, neg_neg]
  rw [discreteWaveLimitMinus_eq_inv, discreteWaveLimitMinus_eq_inv U U₀ x, hU, hU₀]
  exact ((hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mp hx).discreteWaveLimitPlus_zpow (-m)

end WaveLimitOps

/-- Forward discrete wave convergence iff asymptotic forward orbit tracking by some `y : H`. -/
theorem hasDiscreteWaveLimitPlus_iff_exists_tendsto_norm_zpow_sub (U U₀ : unitary (H →L[𝕜] H))
    (x : H) : HasDiscreteWaveLimitPlus U U₀ x ↔
      ∃ y : H, Tendsto (fun n : ℕ ↦ ‖(↑(U ^ (n : ℤ)) : H →L[𝕜] H) y -
        (↑(U₀ ^ (n : ℤ)) : H →L[𝕜] H) x‖) atTop (𝓝 0) := by
  rw [hasDiscreteWaveLimitPlus_iff]; refine exists_congr fun y ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_congr fun n ↦ by rw [norm_zpow_sub_eq_norm_sub_discreteWaveComparison, norm_sub_rev]

/-- Backward discrete wave convergence iff asymptotic backward orbit tracking by some `y : H`. -/
theorem hasDiscreteWaveLimitMinus_iff_exists_tendsto_norm_zpow_sub (U U₀ : unitary (H →L[𝕜] H))
    (x : H) : HasDiscreteWaveLimitMinus U U₀ x ↔
      ∃ y : H, Tendsto (fun n : ℕ ↦ ‖(↑(U ^ (-(n : ℤ))) : H →L[𝕜] H) y -
        (↑(U₀ ^ (-(n : ℤ))) : H →L[𝕜] H) x‖) atTop (𝓝 0) := by
  simpa only [hasDiscreteWaveLimitMinus_iff_inv, coe_inv_zpow, neg_neg] using
    hasDiscreteWaveLimitPlus_iff_exists_tendsto_norm_zpow_sub U⁻¹ U₀⁻¹ x

/-- Every vector has a forward discrete wave limit when comparing `U` with itself. -/
@[simp] theorem hasDiscreteWaveLimitPlus_self (U : unitary (H →L[𝕜] H)) (x : H) :
    HasDiscreteWaveLimitPlus U U x := ⟨x, by simp [discreteWaveComparison_self]⟩

/-- The forward discrete wave limit of `U` with itself is the identity. -/
@[simp] theorem discreteWaveLimitPlus_self (U : unitary (H →L[𝕜] H)) (x : H) :
    discreteWaveLimitPlus U U x = x := HasDiscreteWaveLimitPlus.eq (by simp)

/-- Every vector has a backward discrete wave limit when comparing `U` with itself. -/
@[simp] theorem hasDiscreteWaveLimitMinus_self (U : unitary (H →L[𝕜] H)) (x : H) :
    HasDiscreteWaveLimitMinus U U x :=
  (hasDiscreteWaveLimitMinus_iff_inv U U x).mpr (hasDiscreteWaveLimitPlus_self U⁻¹ x)

/-- The backward discrete wave limit of `U` with itself is the identity. -/
@[simp] theorem discreteWaveLimitMinus_self (U : unitary (H →L[𝕜] H)) (x : H) :
    discreteWaveLimitMinus U U x = x := by
  rw [discreteWaveLimitMinus_eq_inv, discreteWaveLimitPlus_self]

/-- The zero vector always has a forward discrete wave limit. -/
@[simp] theorem hasDiscreteWaveLimitPlus_zero (U U₀ : unitary (H →L[𝕜] H)) :
    HasDiscreteWaveLimitPlus U U₀ 0 := ⟨0, by simp⟩

/-- The forward discrete wave limit of `0` is `0`. -/
@[simp] theorem discreteWaveLimitPlus_zero (U U₀ : unitary (H →L[𝕜] H)) :
    discreteWaveLimitPlus U U₀ 0 = 0 := HasDiscreteWaveLimitPlus.eq (by simp)

/-- The zero vector always has a backward discrete wave limit. -/
@[simp] theorem hasDiscreteWaveLimitMinus_zero (U U₀ : unitary (H →L[𝕜] H)) :
    HasDiscreteWaveLimitMinus U U₀ 0 :=
  (hasDiscreteWaveLimitMinus_iff_inv U U₀ 0).mpr (hasDiscreteWaveLimitPlus_zero U⁻¹ U₀⁻¹)

/-- The backward discrete wave limit of `0` is `0`. -/
@[simp] theorem discreteWaveLimitMinus_zero (U U₀ : unitary (H →L[𝕜] H)) :
    discreteWaveLimitMinus U U₀ 0 = 0 := by
  rw [discreteWaveLimitMinus_eq_inv, discreteWaveLimitPlus_zero]

/-! ### Wave convergence submodules, closedness, and Hilbert-basis density extension -/

/-- The forward discrete wave convergence domain as a submodule of `H`. -/
def discreteWaveDomainPlus (U U₀ : unitary (H →L[𝕜] H)) : Submodule 𝕜 H where
  carrier := {x | HasDiscreteWaveLimitPlus U U₀ x}
  zero_mem' := hasDiscreteWaveLimitPlus_zero U U₀
  add_mem' hx hy := hx.add hy
  smul_mem' c _ hx := hx.smul c

/-- Membership characterization of `discreteWaveDomainPlus`. -/
@[simp, grind =] theorem mem_discreteWaveDomainPlus_iff (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    x ∈ discreteWaveDomainPlus U U₀ ↔ HasDiscreteWaveLimitPlus U U₀ x := by rfl

/-- Underlying carrier set of `discreteWaveDomainPlus`. -/
@[simp] theorem coe_discreteWaveDomainPlus (U U₀ : unitary (H →L[𝕜] H)) :
    (discreteWaveDomainPlus U U₀ : Set H) = {x | HasDiscreteWaveLimitPlus U U₀ x} := by rfl

/-- The backward discrete wave convergence domain as a submodule of `H`. -/
def discreteWaveDomainMinus (U U₀ : unitary (H →L[𝕜] H)) : Submodule 𝕜 H where
  carrier := {x | HasDiscreteWaveLimitMinus U U₀ x}
  zero_mem' := hasDiscreteWaveLimitMinus_zero U U₀
  add_mem' hx hy := hx.add hy
  smul_mem' c _ hx := hx.smul c

/-- Membership characterization of `discreteWaveDomainMinus`. -/
@[simp, grind =] theorem mem_discreteWaveDomainMinus_iff (U U₀ : unitary (H →L[𝕜] H)) (x : H) :
    x ∈ discreteWaveDomainMinus U U₀ ↔ HasDiscreteWaveLimitMinus U U₀ x := by rfl

/-- Underlying carrier set of `discreteWaveDomainMinus`. -/
@[simp] theorem coe_discreteWaveDomainMinus (U U₀ : unitary (H →L[𝕜] H)) :
    (discreteWaveDomainMinus U U₀ : Set H) = {x | HasDiscreteWaveLimitMinus U U₀ x} := by rfl

/-- The forward discrete wave convergence domain is closed in `H`. -/
theorem isClosed_discreteWaveDomainPlus (U U₀ : unitary (H →L[𝕜] H)) :
    IsClosed (discreteWaveDomainPlus U U₀ : Set H) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  rw [SetLike.mem_coe, mem_discreteWaveDomainPlus_iff]
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by positivity)
  rw [SetLike.mem_coe, mem_discreteWaveDomainPlus_iff] at hz_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz_mem.tendsto.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hdecomp : discreteWaveComparison U U₀ (m : ℤ) x - discreteWaveComparison U U₀ (n : ℤ) x =
      discreteWaveComparison U U₀ (m : ℤ) (x - z) +
        (discreteWaveComparison U U₀ (m : ℤ) z - discreteWaveComparison U U₀ (n : ℤ) z) +
        discreteWaveComparison U U₀ (n : ℤ) (z - x) := by simp only [map_sub]; abel
  rw [dist_eq_norm, hdecomp]
  have hxz : ‖x - z‖ < ε / 3 := by rwa [← dist_eq_norm]
  have hzx : ‖z - x‖ < ε / 3 := by rwa [norm_sub_rev]
  have hmn : ‖discreteWaveComparison U U₀ (m : ℤ) z - discreteWaveComparison U U₀ (n : ℤ) z‖ <
      ε / 3 := by simpa only [dist_eq_norm] using hN m hm n hn
  calc ‖discreteWaveComparison U U₀ (m : ℤ) (x - z) +
          (discreteWaveComparison U U₀ (m : ℤ) z - discreteWaveComparison U U₀ (n : ℤ) z) +
          discreteWaveComparison U U₀ (n : ℤ) (z - x)‖
      ≤ ‖discreteWaveComparison U U₀ (m : ℤ) (x - z)‖ +
          ‖discreteWaveComparison U U₀ (m : ℤ) z - discreteWaveComparison U U₀ (n : ℤ) z‖ +
          ‖discreteWaveComparison U U₀ (n : ℤ) (z - x)‖ := norm_add₃_le
    _ = ‖x - z‖ + ‖discreteWaveComparison U U₀ (m : ℤ) z - discreteWaveComparison U U₀ (n : ℤ) z‖ +
          ‖z - x‖ := by rw [norm_discreteWaveComparison, norm_discreteWaveComparison]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- The backward discrete wave convergence domain is closed in `H`. -/
theorem isClosed_discreteWaveDomainMinus (U U₀ : unitary (H →L[𝕜] H)) :
    IsClosed (discreteWaveDomainMinus U U₀ : Set H) := by
  have heq : (discreteWaveDomainMinus U U₀ : Set H) =
      (discreteWaveDomainPlus U⁻¹ U₀⁻¹ : Set H) := by
    ext x; simp only [coe_discreteWaveDomainMinus, coe_discreteWaveDomainPlus, Set.mem_ofPred_eq,
      hasDiscreteWaveLimitMinus_iff_inv]
  exact heq ▸ isClosed_discreteWaveDomainPlus U⁻¹ U₀⁻¹

/-- Density extension for forward discrete wave limits. -/
theorem hasDiscreteWaveLimitPlus_of_dense {U U₀ : unitary (H →L[𝕜] H)} {S : Set H} (hS : Dense S)
    (hlim : ∀ x ∈ S, HasDiscreteWaveLimitPlus U U₀ x) (x : H) :
    HasDiscreteWaveLimitPlus U U₀ x :=
  (mem_discreteWaveDomainPlus_iff U U₀ x).mp <|
    closure_minimal (fun z hz ↦ (mem_discreteWaveDomainPlus_iff U U₀ z).mpr (hlim z hz))
      (isClosed_discreteWaveDomainPlus U U₀) (hS x)

/-- Density extension for backward discrete wave limits. -/
theorem hasDiscreteWaveLimitMinus_of_dense {U U₀ : unitary (H →L[𝕜] H)} {S : Set H} (hS : Dense S)
    (hlim : ∀ x ∈ S, HasDiscreteWaveLimitMinus U U₀ x) (x : H) :
    HasDiscreteWaveLimitMinus U U₀ x :=
  (hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mpr <| hasDiscreteWaveLimitPlus_of_dense hS
    (fun z hz ↦ (hasDiscreteWaveLimitMinus_iff_inv U U₀ z).mp (hlim z hz)) x

/-- Hilbert-basis density criterion for forward discrete wave limits. -/
theorem hasDiscreteWaveLimitPlus_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    {U U₀ : unitary (H →L[𝕜] H)} (hb : ∀ i, HasDiscreteWaveLimitPlus U U₀ (b i)) (x : H) :
    HasDiscreteWaveLimitPlus U U₀ x := by
  have hcl := (Submodule.span 𝕜 (Set.range b)).topologicalClosure_minimal
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)) (isClosed_discreteWaveDomainPlus U U₀)
  rw [b.dense_span, top_le_iff] at hcl
  exact (mem_discreteWaveDomainPlus_iff U U₀ x).mp (hcl ▸ Submodule.mem_top)

/-- Hilbert-basis density criterion for backward discrete wave limits. -/
theorem hasDiscreteWaveLimitMinus_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    {U U₀ : unitary (H →L[𝕜] H)} (hb : ∀ i, HasDiscreteWaveLimitMinus U U₀ (b i)) (x : H) :
    HasDiscreteWaveLimitMinus U U₀ x :=
  (hasDiscreteWaveLimitMinus_iff_inv U U₀ x).mpr <| hasDiscreteWaveLimitPlus_of_hilbertBasis b
    (fun i ↦ (hasDiscreteWaveLimitMinus_iff_inv U U₀ (b i)).mp (hb i)) x

/-! ### Bundled wave linear isometries, range/cokernel reduction, and scattering operator -/

/-- Bundled forward discrete Møller wave isometry $H \to_{\mathrm{li}} H$. -/
noncomputable def discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) : H →ₗᵢ[𝕜] H where
  toLinearMap :=
    { toFun := discreteWaveLimitPlus U U₀
      map_add' x y := (hPlus x).discreteWaveLimitPlus_add (hPlus y)
      map_smul' c x := (hPlus x).discreteWaveLimitPlus_smul c }
  norm_map' x := (hPlus x).norm

/-- Pointwise evaluation of `discreteWaveIsometryPlus`. -/
@[simp, grind =] theorem discreteWaveIsometryPlus_apply (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (x : H) :
    discreteWaveIsometryPlus U U₀ hPlus x = discreteWaveLimitPlus U U₀ x := by rfl

/-- Bundled backward discrete Møller wave isometry $H \to_{\mathrm{li}} H$. -/
noncomputable def discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) : H →ₗᵢ[𝕜] H where
  toLinearMap :=
    { toFun := discreteWaveLimitMinus U U₀
      map_add' x y := (hMinus x).discreteWaveLimitMinus_add (hMinus y)
      map_smul' c x := (hMinus x).discreteWaveLimitMinus_smul c }
  norm_map' x := (hMinus x).norm

/-- Pointwise evaluation of `discreteWaveIsometryMinus`. -/
@[simp, grind =] theorem discreteWaveIsometryMinus_apply (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (x : H) :
    discreteWaveIsometryMinus U U₀ hMinus x = discreteWaveLimitMinus U U₀ x := by rfl

/-- Isometric left-inverse identity $\Omega_+^* \Omega_+ = 1$. -/
theorem adjoint_comp_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) :
    (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint ∘L
        (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap = 1 :=
  (norm_map_iff_adjoint_comp_self _).mp (discreteWaveIsometryPlus U U₀ hPlus).norm_map

/-- Isometric left-inverse identity $\Omega_-^* \Omega_- = 1$. -/
theorem adjoint_comp_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) :
    (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap.adjoint ∘L
        (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap = 1 :=
  (norm_map_iff_adjoint_comp_self _).mp (discreteWaveIsometryMinus U U₀ hMinus).norm_map

/-- Intertwining equation $\Omega_+ U_0^m = U^m \Omega_+$ for all $m \in \mathbb{Z}$. -/
theorem discreteWaveIsometryPlus_comp_zpow (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap ∘L (↑(U₀ ^ m) : H →L[𝕜] H) =
      (↑(U ^ m) : H →L[𝕜] H) ∘L (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap := by
  ext x; exact (hPlus x).discreteWaveLimitPlus_zpow m

/-- Adjoint intertwining equation $\Omega_+^* U^m = U_0^m \Omega_+^*$ for all $m \in \mathbb{Z}$. -/
theorem adjoint_discreteWaveIsometryPlus_comp_zpow (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint ∘L
        (↑(U ^ m) : H →L[𝕜] H) =
      (↑(U₀ ^ m) : H →L[𝕜] H) ∘L
        (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint := by
  have h := congr_arg adjoint (discreteWaveIsometryPlus_comp_zpow U U₀ hPlus (-m))
  simpa only [adjoint_comp, ← coe_zpow_neg_eq_adjoint, neg_neg] using h.symm

/-- Intertwining equation $\Omega_- U_0^m = U^m \Omega_-$ for all $m \in \mathbb{Z}$. -/
theorem discreteWaveIsometryMinus_comp_zpow (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap ∘L (↑(U₀ ^ m) : H →L[𝕜] H) =
      (↑(U ^ m) : H →L[𝕜] H) ∘L (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap := by
  ext x; exact (hMinus x).discreteWaveLimitMinus_zpow m

/-- Adjoint intertwining equation $\Omega_-^* U^m = U_0^m \Omega_-^*$ for all $m \in \mathbb{Z}$. -/
theorem adjoint_discreteWaveIsometryMinus_comp_zpow (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap.adjoint ∘L
        (↑(U ^ m) : H →L[𝕜] H) =
      (↑(U₀ ^ m) : H →L[𝕜] H) ∘L
        (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap.adjoint := by
  have h := congr_arg adjoint (discreteWaveIsometryMinus_comp_zpow U U₀ hMinus (-m))
  simpa only [adjoint_comp, ← coe_zpow_neg_eq_adjoint, neg_neg] using h.symm

/-- The range of `discreteWaveIsometryPlus` is closed in `H`. -/
theorem isClosed_range_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) :
    IsClosed ((LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap : Submodule 𝕜 H) :
      Set H) :=
  (discreteWaveIsometryPlus U U₀ hPlus).isometry.isClosedEmbedding.isClosed_range

/-- The range of `discreteWaveIsometryMinus` is closed in `H`. -/
theorem isClosed_range_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) :
    IsClosed
      ((LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap : Submodule 𝕜 H) :
        Set H) :=
  (discreteWaveIsometryMinus U U₀ hMinus).isometry.isClosedEmbedding.isClosed_range

private lemma mem_range_linearIsometry_zpow_iff {U U₀ : unitary (H →L[𝕜] H)} (L : H →ₗᵢ[𝕜] H)
    (hinter : ∀ k : ℤ, L.toContinuousLinearMap ∘L (↑(U₀ ^ k) : H →L[𝕜] H) =
      (↑(U ^ k) : H →L[𝕜] H) ∘L L.toContinuousLinearMap) (m : ℤ) (y : H) :
    (↑(U ^ m) : H →L[𝕜] H) y ∈ LinearMap.range L.toLinearMap ↔
      y ∈ LinearMap.range L.toLinearMap := by
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap]; constructor
  · rintro ⟨x, hx⟩; refine ⟨(↑(U₀ ^ (-m)) : H →L[𝕜] H) x, ?_⟩
    have h1 := DFunLike.congr_fun (hinter (-m)) x
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1
    rw [h1, hx, coe_zpow_add_apply, neg_add_cancel, coe_zpow_zero, clm_one_apply]
  · rintro ⟨x, rfl⟩; refine ⟨(↑(U₀ ^ m) : H →L[𝕜] H) x, ?_⟩
    simpa only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] using
      DFunLike.congr_fun (hinter m) x

private lemma mem_coker_linearIsometry_zpow_iff {U U₀ : unitary (H →L[𝕜] H)} (L : H →ₗᵢ[𝕜] H)
    (hinter : ∀ k : ℤ, L.toContinuousLinearMap ∘L (↑(U₀ ^ k) : H →L[𝕜] H) =
      (↑(U ^ k) : H →L[𝕜] H) ∘L L.toContinuousLinearMap) (m : ℤ) (y : H) :
    (↑(U ^ m) : H →L[𝕜] H) y ∈ (LinearMap.range L.toLinearMap)ᗮ ↔
      y ∈ (LinearMap.range L.toLinearMap)ᗮ := by
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
  refine ⟨fun hy z ⟨x, hx⟩ ↦ ?_, fun hy z ⟨x, hx⟩ ↦ ?_⟩ <;> subst hx
  · have h1 := DFunLike.congr_fun (hinter m) x
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1
    rw [← Unitary.inner_map_map (U ^ m), ← h1]
    exact hy _ ⟨(↑(U₀ ^ m) : H →L[𝕜] H) x, rfl⟩
  · have h1 := DFunLike.congr_fun (hinter (-m)) x
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1
    rw [← Unitary.inner_map_map (U ^ (-m)), coe_zpow_add_apply, neg_add_cancel, coe_zpow_zero,
      clm_one_apply, ← h1]
    exact hy _ ⟨(↑(U₀ ^ (-m)) : H →L[𝕜] H) x, rfl⟩

private lemma submodule_map_zpow_eq_of_mem_iff (U : unitary (H →L[𝕜] H)) (S : Submodule 𝕜 H)
    (m : ℤ) (hmem : ∀ k : ℤ, ∀ y : H, (↑(U ^ k) : H →L[𝕜] H) y ∈ S ↔ y ∈ S) :
    Submodule.map ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H) S = S := by
  ext y; rw [Submodule.mem_map]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hmem m x).mpr hx, fun hy ↦
    ⟨(↑(U ^ (-m)) : H →L[𝕜] H) y, (hmem (-m) y).mpr hy, ?_⟩⟩
  simp only [coe_coe, coe_zpow_add_apply, add_neg_cancel, coe_zpow_zero, clm_one_apply]

private lemma submodule_comap_zpow_eq_of_mem_iff (U : unitary (H →L[𝕜] H)) (S : Submodule 𝕜 H)
    (m : ℤ) (hmem : ∀ k : ℤ, ∀ y : H, (↑(U ^ k) : H →L[𝕜] H) y ∈ S ↔ y ∈ S) :
    Submodule.comap ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H) S = S := by ext y; exact hmem m y

/-- Range set invariance: $U^m(\mathrm{ran}\,\Omega_+) = \mathrm{ran}\,\Omega_+$. -/
theorem map_zpow_range_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    (↑(U ^ m) : H →L[𝕜] H) '' Set.range (discreteWaveIsometryPlus U U₀ hPlus) =
      Set.range (discreteWaveIsometryPlus U U₀ hPlus) := by
  simpa only [Submodule.map_coe, coe_coe, LinearMap.coe_range, LinearIsometry.coe_toLinearMap] using
    congrArg (SetLike.coe : Submodule 𝕜 H → Set H) <| submodule_map_zpow_eq_of_mem_iff U _ m
      fun k ↦ mem_range_linearIsometry_zpow_iff _ (discreteWaveIsometryPlus_comp_zpow U U₀ hPlus) k

/-- Range submodule map invariance for `discreteWaveIsometryPlus`. -/
theorem submodule_map_zpow_range_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    Submodule.map ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap) =
      LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap :=
  submodule_map_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_range_linearIsometry_zpow_iff _ (discreteWaveIsometryPlus_comp_zpow U U₀ hPlus) k

/-- Range submodule comap invariance for `discreteWaveIsometryPlus`. -/
theorem submodule_comap_zpow_range_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    Submodule.comap ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap) =
      LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap :=
  submodule_comap_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_range_linearIsometry_zpow_iff _ (discreteWaveIsometryPlus_comp_zpow U U₀ hPlus) k

/-- Cokernel set invariance:
$U^m((\mathrm{ran}\,\Omega_+)^\perp) = (\mathrm{ran}\,\Omega_+)^\perp$. -/
theorem map_zpow_coker_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    (↑(U ^ m) : H →L[𝕜] H) ''
        ((LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap)ᗮ : Set H) =
      ((LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap)ᗮ : Set H) := by
  simpa only [Submodule.map_coe, coe_coe] using congrArg (SetLike.coe : Submodule 𝕜 H → Set H) <|
    submodule_map_zpow_eq_of_mem_iff U _ m fun k ↦
      mem_coker_linearIsometry_zpow_iff _ (discreteWaveIsometryPlus_comp_zpow U U₀ hPlus) k

/-- Cokernel submodule map invariance for `discreteWaveIsometryPlus`. -/
theorem submodule_map_zpow_coker_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    Submodule.map ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap)ᗮ =
      (LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap)ᗮ :=
  submodule_map_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_coker_linearIsometry_zpow_iff _ (discreteWaveIsometryPlus_comp_zpow U U₀ hPlus) k

/-- Cokernel submodule comap invariance for `discreteWaveIsometryPlus`. -/
theorem submodule_comap_zpow_coker_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    Submodule.comap ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap)ᗮ =
      (LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap)ᗮ :=
  submodule_comap_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_coker_linearIsometry_zpow_iff _ (discreteWaveIsometryPlus_comp_zpow U U₀ hPlus) k

/-- The range of `discreteWaveIsometryPlus` reduces every power $U^m$. -/
theorem isReducing_zpow_range_discreteWaveIsometryPlus (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x) (m : ℤ) :
    (LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap).IsReducing
      ((↑(U ^ m) : H →L[𝕜] H) : Module.End 𝕜 H) :=
  (Submodule.isReducing_iff _ _).mpr
    ⟨(Module.End.mem_invtSubmodule_iff_map_le _).mpr
        (submodule_map_zpow_range_discreteWaveIsometryPlus U U₀ hPlus m).le,
      (Module.End.mem_invtSubmodule_iff_map_le _).mpr
        (submodule_map_zpow_coker_discreteWaveIsometryPlus U U₀ hPlus m).le⟩

/-- Range set invariance: $U^m(\mathrm{ran}\,\Omega_-) = \mathrm{ran}\,\Omega_-$. -/
theorem map_zpow_range_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    (↑(U ^ m) : H →L[𝕜] H) '' Set.range (discreteWaveIsometryMinus U U₀ hMinus) =
      Set.range (discreteWaveIsometryMinus U U₀ hMinus) := by
  simpa only [Submodule.map_coe, coe_coe, LinearMap.coe_range, LinearIsometry.coe_toLinearMap] using
    congrArg (SetLike.coe : Submodule 𝕜 H → Set H) <| submodule_map_zpow_eq_of_mem_iff U _ m fun k ↦
      mem_range_linearIsometry_zpow_iff _ (discreteWaveIsometryMinus_comp_zpow U U₀ hMinus) k

/-- Range submodule map invariance for `discreteWaveIsometryMinus`. -/
theorem submodule_map_zpow_range_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    Submodule.map ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap) =
      LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap :=
  submodule_map_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_range_linearIsometry_zpow_iff _ (discreteWaveIsometryMinus_comp_zpow U U₀ hMinus) k

/-- Range submodule comap invariance for `discreteWaveIsometryMinus`. -/
theorem submodule_comap_zpow_range_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    Submodule.comap ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap) =
      LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap :=
  submodule_comap_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_range_linearIsometry_zpow_iff _ (discreteWaveIsometryMinus_comp_zpow U U₀ hMinus) k

/-- Cokernel set invariance:
$U^m((\mathrm{ran}\,\Omega_-)^\perp) = (\mathrm{ran}\,\Omega_-)^\perp$. -/
theorem map_zpow_coker_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    (↑(U ^ m) : H →L[𝕜] H) ''
        ((LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap)ᗮ : Set H) =
      ((LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap)ᗮ : Set H) := by
  simpa only [Submodule.map_coe, coe_coe] using congrArg (SetLike.coe : Submodule 𝕜 H → Set H) <|
    submodule_map_zpow_eq_of_mem_iff U _ m fun k ↦
      mem_coker_linearIsometry_zpow_iff _ (discreteWaveIsometryMinus_comp_zpow U U₀ hMinus) k

/-- Cokernel submodule map invariance for `discreteWaveIsometryMinus`. -/
theorem submodule_map_zpow_coker_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    Submodule.map ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap)ᗮ =
      (LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap)ᗮ :=
  submodule_map_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_coker_linearIsometry_zpow_iff _ (discreteWaveIsometryMinus_comp_zpow U U₀ hMinus) k

/-- Cokernel submodule comap invariance for `discreteWaveIsometryMinus`. -/
theorem submodule_comap_zpow_coker_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    Submodule.comap ((↑(U ^ m) : H →L[𝕜] H) : H →ₗ[𝕜] H)
        (LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap)ᗮ =
      (LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap)ᗮ :=
  submodule_comap_zpow_eq_of_mem_iff U _ m fun k ↦
    mem_coker_linearIsometry_zpow_iff _ (discreteWaveIsometryMinus_comp_zpow U U₀ hMinus) k

/-- The range of `discreteWaveIsometryMinus` reduces every power $U^m$. -/
theorem isReducing_zpow_range_discreteWaveIsometryMinus (U U₀ : unitary (H →L[𝕜] H))
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    (LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap).IsReducing
      ((↑(U ^ m) : H →L[𝕜] H) : Module.End 𝕜 H) :=
  (Submodule.isReducing_iff _ _).mpr
    ⟨(Module.End.mem_invtSubmodule_iff_map_le _).mpr
        (submodule_map_zpow_range_discreteWaveIsometryMinus U U₀ hMinus m).le,
      (Module.End.mem_invtSubmodule_iff_map_le _).mpr
        (submodule_map_zpow_coker_discreteWaveIsometryMinus U U₀ hMinus m).le⟩

/-! ### The discrete scattering operator -/

/-- The discrete scattering operator $S = \Omega_+^* \Omega_- : H \to_L H$. -/
noncomputable def discreteScatteringOp (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) : H →L[𝕜] H :=
  (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint ∘L
    (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap

/-- Definitional unfolding of `discreteScatteringOp`. -/
theorem discreteScatteringOp_def (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) :
    discreteScatteringOp U U₀ hPlus hMinus =
      (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint ∘L
        (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `discreteScatteringOp`. -/
@[simp, grind =] theorem discreteScatteringOp_apply (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (x : H) :
    discreteScatteringOp U U₀ hPlus hMinus x =
      (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint
        (discreteWaveLimitMinus U U₀ x) := by rfl

/-- Inner-product formula $\langle S x, y \rangle = \langle \Omega_- x, \Omega_+ y \rangle$. -/
theorem inner_discreteScatteringOp (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (x y : H) :
    ⟪discreteScatteringOp U U₀ hPlus hMinus x, y⟫_𝕜 =
      ⟪discreteWaveLimitMinus U U₀ x, discreteWaveLimitPlus U U₀ y⟫_𝕜 := by
  rw [discreteScatteringOp_apply, adjoint_inner_left]
  simp only [LinearIsometry.coe_toContinuousLinearMap, discreteWaveIsometryPlus_apply]

/-- Contraction bound $\lVert S \rVert \le 1$ for `discreteScatteringOp`. -/
theorem norm_discreteScatteringOp_le (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) :
    ‖discreteScatteringOp U U₀ hPlus hMinus‖ ≤ 1 := by
  rw [discreteScatteringOp_def]
  calc ‖(discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint ∘L
          (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap‖
      ≤ ‖(discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap.adjoint‖ *
          ‖(discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap‖ := opNorm_comp_le _ _
    _ = ‖(discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap‖ *
          ‖(discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * 1 := mul_le_mul (discreteWaveIsometryPlus U U₀ hPlus).norm_toContinuousLinearMap_le
        (discreteWaveIsometryMinus U U₀ hMinus).norm_toContinuousLinearMap_le
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Free-evolution commutation**: $S U_0^m = U_0^m S$ for all $m \in \mathbb{Z}$. -/
theorem discreteScatteringOp_comm_zpow (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) (m : ℤ) :
    discreteScatteringOp U U₀ hPlus hMinus ∘L (↑(U₀ ^ m) : H →L[𝕜] H) =
      (↑(U₀ ^ m) : H →L[𝕜] H) ∘L discreteScatteringOp U U₀ hPlus hMinus := by
  rw [discreteScatteringOp_def, comp_assoc, discreteWaveIsometryMinus_comp_zpow, ← comp_assoc,
    adjoint_discreteWaveIsometryPlus_comp_zpow, comp_assoc]

private lemma isometry_adjoint_comp_iff_range_le (L₁ L₂ : H →ₗᵢ[𝕜] H) :
    Isometry (L₁.toContinuousLinearMap.adjoint ∘L L₂.toContinuousLinearMap) ↔
      LinearMap.range L₂.toLinearMap ≤ LinearMap.range L₁.toLinearMap := by
  constructor
  · rintro hiso _ ⟨x, rfl⟩
    let s : H := (L₁.toContinuousLinearMap.adjoint ∘L L₂.toContinuousLinearMap) x
    refine ⟨s, ?_⟩
    have hns : ‖s‖ = ‖x‖ := (AddMonoidHomClass.isometry_iff_norm _).mp hiso x
    have hip : ⟪L₁ s, L₂ x⟫_𝕜 = (‖x‖ ^ 2 : 𝕜) := by
      rw [← L₁.coe_toContinuousLinearMap, ← adjoint_inner_right]
      change ⟪s, s⟫_𝕜 = _; rw [inner_self_eq_norm_sq_to_K, hns]
    have hdiff : ‖L₁ s - L₂ x‖ ^ 2 = 0 := by
      have hre : RCLike.re ((‖x‖ : 𝕜) ^ 2) = ‖x‖ ^ 2 := by
        rw [show ((‖x‖ : 𝕜) ^ 2) = ((‖x‖ ^ 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.ofReal_re]
      rw [@norm_sub_sq 𝕜 _ _ _ _ (L₁ s) (L₂ x), L₁.norm_map, hns, L₂.norm_map, hip, hre]; ring
    change L₁ s = L₂ x; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · intro hle; rw [AddMonoidHomClass.isometry_iff_norm]; intro x
    obtain ⟨z, hz⟩ := hle ⟨x, rfl⟩; simp only [LinearIsometry.coe_toLinearMap] at hz
    have hadj : L₁.toContinuousLinearMap.adjoint (L₁ z) = z :=
      ext_inner_right 𝕜 fun y ↦ by
        rw [adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
        exact L₁.inner_map_map z y
    change ‖L₁.toContinuousLinearMap.adjoint (L₂ x)‖ = ‖x‖
    rw [← hz, hadj, ← L₁.norm_map z, hz]; exact L₂.norm_map x

/-- **Isometry criterion**: $S$ is an isometry iff
$\mathrm{ran}(\Omega_-) \le \mathrm{ran}(\Omega_+)$. -/
theorem isometry_discreteScatteringOp_iff (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) :
    Isometry (discreteScatteringOp U U₀ hPlus hMinus) ↔
      LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap ≤
        LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap :=
  isometry_adjoint_comp_iff_range_le _ _

/-- **Unitarity criterion**: $S$ is unitary iff
$\mathrm{ran}(\Omega_+) = \mathrm{ran}(\Omega_-)$. -/
theorem discreteScatteringOp_mem_unitary_iff (U U₀ : unitary (H →L[𝕜] H))
    (hPlus : ∀ x, HasDiscreteWaveLimitPlus U U₀ x)
    (hMinus : ∀ x, HasDiscreteWaveLimitMinus U U₀ x) :
    discreteScatteringOp U U₀ hPlus hMinus ∈ unitary (H →L[𝕜] H) ↔
      LinearMap.range (discreteWaveIsometryPlus U U₀ hPlus).toLinearMap =
        LinearMap.range (discreteWaveIsometryMinus U U₀ hMinus).toLinearMap := by
  let S := discreteScatteringOp U U₀ hPlus hMinus
  have h1 : S.adjoint ∘L S = 1 ↔ Isometry S := S.isometry_iff_adjoint_comp_self.symm
  have h2 : S ∘L S.adjoint = 1 ↔ Isometry S.adjoint := by
    simpa only [adjoint_adjoint] using S.adjoint.isometry_iff_adjoint_comp_self.symm
  rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def]
  change S.adjoint ∘L S = 1 ∧ S ∘L S.adjoint = 1 ↔ _
  have hSad : S.adjoint = (discreteWaveIsometryMinus U U₀ hMinus).toContinuousLinearMap.adjoint ∘L
      (discreteWaveIsometryPlus U U₀ hPlus).toContinuousLinearMap := by
    simp only [S, discreteScatteringOp_def, adjoint_comp, adjoint_adjoint]
  rw [h1, h2, isometry_discreteScatteringOp_iff, hSad, isometry_adjoint_comp_iff_range_le,
    le_antisymm_iff, and_comm]

/-! ### Chain rule for discrete wave operators -/

private lemma tendsto_discreteWaveComparison_trans {U₂ U₁ U₀ : unitary (H →L[𝕜] H)} {x : H}
    (hx₁ : HasDiscreteWaveLimitPlus U₁ U₀ x)
    (hx₂ : HasDiscreteWaveLimitPlus U₂ U₁ (discreteWaveLimitPlus U₁ U₀ x)) :
    Tendsto (fun n : ℕ ↦ discreteWaveComparison U₂ U₀ (n : ℤ) x) atTop
      (𝓝 (discreteWaveLimitPlus U₂ U₁ (discreteWaveLimitPlus U₁ U₀ x))) := by
  have hdiff_norm : Tendsto (fun n : ℕ ↦ ‖discreteWaveComparison U₂ U₀ (n : ℤ) x -
      discreteWaveComparison U₂ U₁ (n : ℤ) (discreteWaveLimitPlus U₁ U₀ x)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hx₁.tendsto).congr fun n ↦ by
      rw [← Unitary.norm_map (U₁ ^ (n : ℤ)), ← Unitary.norm_map (U₂ ^ (-(n : ℤ))), map_sub,
        map_sub, discreteWaveComparison_apply, coe_zpow_add_apply, add_neg_cancel, coe_zpow_zero,
        clm_one_apply, discreteWaveComparison_apply, discreteWaveComparison_apply]
  have hdiff : Tendsto (fun n : ℕ ↦ discreteWaveComparison U₂ U₀ (n : ℤ) x -
      discreteWaveComparison U₂ U₁ (n : ℤ) (discreteWaveLimitPlus U₁ U₀ x)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hdiff_norm)
  simpa only [zero_add, sub_add_cancel] using hdiff.add hx₂.tendsto

/-- **Chain rule (forward convergence)** for discrete wave limits. -/
theorem HasDiscreteWaveLimitPlus.trans {U₂ U₁ U₀ : unitary (H →L[𝕜] H)} {x : H}
    (hx₁ : HasDiscreteWaveLimitPlus U₁ U₀ x)
    (hx₂ : HasDiscreteWaveLimitPlus U₂ U₁ (discreteWaveLimitPlus U₁ U₀ x)) :
    HasDiscreteWaveLimitPlus U₂ U₀ x := ⟨_, tendsto_discreteWaveComparison_trans hx₁ hx₂⟩

/-- **Chain rule (forward limit)**:
$\Omega_+(U_2, U_0) x = \Omega_+(U_2, U_1)(\Omega_+(U_1, U_0) x)$. -/
theorem HasDiscreteWaveLimitPlus.discreteWaveLimitPlus_trans {U₂ U₁ U₀ : unitary (H →L[𝕜] H)}
    {x : H} (hx₁ : HasDiscreteWaveLimitPlus U₁ U₀ x)
    (hx₂ : HasDiscreteWaveLimitPlus U₂ U₁ (discreteWaveLimitPlus U₁ U₀ x)) :
    discreteWaveLimitPlus U₂ U₀ x = discreteWaveLimitPlus U₂ U₁ (discreteWaveLimitPlus U₁ U₀ x) :=
  HasDiscreteWaveLimitPlus.eq (tendsto_discreteWaveComparison_trans hx₁ hx₂)

/-- **Chain rule (backward convergence)** for discrete wave limits. -/
theorem HasDiscreteWaveLimitMinus.trans {U₂ U₁ U₀ : unitary (H →L[𝕜] H)} {x : H}
    (hx₁ : HasDiscreteWaveLimitMinus U₁ U₀ x)
    (hx₂ : HasDiscreteWaveLimitMinus U₂ U₁ (discreteWaveLimitMinus U₁ U₀ x)) :
    HasDiscreteWaveLimitMinus U₂ U₀ x := by
  rw [hasDiscreteWaveLimitMinus_iff_inv]
  have hx₂' : HasDiscreteWaveLimitPlus U₂⁻¹ U₁⁻¹ (discreteWaveLimitPlus U₁⁻¹ U₀⁻¹ x) := by
    rw [← discreteWaveLimitMinus_eq_inv]; exact (hasDiscreteWaveLimitMinus_iff_inv U₂ U₁ _).mp hx₂
  exact ((hasDiscreteWaveLimitMinus_iff_inv U₁ U₀ x).mp hx₁).trans hx₂'

/-- **Chain rule (backward limit)**:
$\Omega_-(U_2, U_0) x = \Omega_-(U_2, U_1)(\Omega_-(U_1, U_0) x)$. -/
theorem HasDiscreteWaveLimitMinus.discreteWaveLimitMinus_trans {U₂ U₁ U₀ : unitary (H →L[𝕜] H)}
    {x : H} (hx₁ : HasDiscreteWaveLimitMinus U₁ U₀ x)
    (hx₂ : HasDiscreteWaveLimitMinus U₂ U₁ (discreteWaveLimitMinus U₁ U₀ x)) :
    discreteWaveLimitMinus U₂ U₀ x =
      discreteWaveLimitMinus U₂ U₁ (discreteWaveLimitMinus U₁ U₀ x) := by
  simp only [discreteWaveLimitMinus_eq_inv]
  have hx₂' : HasDiscreteWaveLimitPlus U₂⁻¹ U₁⁻¹ (discreteWaveLimitPlus U₁⁻¹ U₀⁻¹ x) := by
    rw [← discreteWaveLimitMinus_eq_inv]; exact (hasDiscreteWaveLimitMinus_iff_inv U₂ U₁ _).mp hx₂
  exact ((hasDiscreteWaveLimitMinus_iff_inv U₁ U₀ x).mp hx₁).discreteWaveLimitPlus_trans hx₂'

/-- Composition law $\Omega_+(U_2, U_1) \circ \Omega_+(U_1, U_0) = \Omega_+(U_2, U_0)$. -/
theorem discreteWaveIsometryPlus_comp_eq {U₂ U₁ U₀ : unitary (H →L[𝕜] H)}
    (h₂₁ : ∀ x, HasDiscreteWaveLimitPlus U₂ U₁ x) (h₁₀ : ∀ x, HasDiscreteWaveLimitPlus U₁ U₀ x) :
    (discreteWaveIsometryPlus U₂ U₁ h₂₁).comp (discreteWaveIsometryPlus U₁ U₀ h₁₀) =
      discreteWaveIsometryPlus U₂ U₀ (fun x ↦ (h₁₀ x).trans (h₂₁ _)) := by
  ext x; exact ((h₁₀ x).discreteWaveLimitPlus_trans (h₂₁ _)).symm

/-- Composition law $\Omega_-(U_2, U_1) \circ \Omega_-(U_1, U_0) = \Omega_-(U_2, U_0)$. -/
theorem discreteWaveIsometryMinus_comp_eq {U₂ U₁ U₀ : unitary (H →L[𝕜] H)}
    (h₂₁ : ∀ x, HasDiscreteWaveLimitMinus U₂ U₁ x) (h₁₀ : ∀ x, HasDiscreteWaveLimitMinus U₁ U₀ x) :
    (discreteWaveIsometryMinus U₂ U₁ h₂₁).comp (discreteWaveIsometryMinus U₁ U₀ h₁₀) =
      discreteWaveIsometryMinus U₂ U₀ (fun x ↦ (h₁₀ x).trans (h₂₁ _)) := by
  ext x; exact ((h₁₀ x).discreteWaveLimitMinus_trans (h₂₁ _)).symm

end ContinuousLinearMap

end
