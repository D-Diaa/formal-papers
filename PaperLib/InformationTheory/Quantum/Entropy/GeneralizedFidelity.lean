module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Sub-Normalized Quantum States, Generalized Fidelity, and Purified Distance

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) under
standard Lean axioms, this module develops sub-normalized quantum states
(`Matrix.IsSubnormalizedState`), trace non-increasing and completely positive trace non-increasing
maps (`Matrix.IsTraceNonIncreasingMap`, `Matrix.IsCPTNIMap`), Uhlmann root fidelity
(`Matrix.uhlmannRootFidelity`) with Watrous's block-positive-semidefinite characterization, joint
concavity, quantum-channel monotonicity, and Kronecker multiplicativity, generalized fidelity
(`Matrix.generalizedFidelity`) with its purified sink-register embedding (`Matrix.purifiedBlock`),
data processing under CPTNI maps, and Kronecker super-multiplicativity, and the purified distance
(`Matrix.purifiedDist`) metric laws including the triangle inequality.

## Main declarations

- `Matrix.IsSubnormalizedState`, `Matrix.IsDensityMatrix.isSubnormalizedState`,
  `Matrix.IsSubnormalizedState.isDensityMatrix_iff`, `Matrix.convex_setOf_isSubnormalizedState`,
  `Matrix.setOf_isSubnormalizedState_eq_convexHull`,
  `Matrix.IsSubnormalizedState.conj_of_conjTranspose_mul_self`,
  `Matrix.isSubnormalizedState_conj_iff_of_conjTranspose_mul_self`,
  `Matrix.IsSubnormalizedState.kronecker`.
- `Matrix.IsTraceNonIncreasingMap`, `Matrix.IsTracePreservingMap.isTraceNonIncreasingMap`,
  `Matrix.IsCPTNIMap`, `Matrix.IsQuantumChannel.isCPTNIMap`, `Matrix.IsCPTNIMap.id`,
  `Matrix.IsCPTNIMap.comp`, `Matrix.IsCPTNIMap.isSubnormalizedState`,
  `Matrix.isCPTNIMap_krausChannel`, `Matrix.isCPTNIMap_unitaryChannel_of_proj`.
- `Matrix.traceNorm_eq_re_trace_sqrt_conjTranspose_mul_self`,
  `Matrix.traceNorm_eq_re_trace_sqrt_mul_conjTranspose`, `Matrix.uhlmannRootFidelity`,
  `Matrix.PosSemidef.uhlmannRootFidelity_eq_re_trace_sqrt`,
  `Matrix.PosSemidef.uhlmannRootFidelity_self`, `Matrix.IsDensityMatrix.uhlmannRootFidelity_self`,
  `Matrix.IsDensityMatrix.uhlmannRootFidelity_le_one`,
  `Matrix.IsDensityMatrix.uhlmannRootFidelity_eq_one_iff`,
  `Matrix.uhlmannRootFidelity_conj_of_conjTranspose_mul_self`,
  `Matrix.PosSemidef.exists_fromBlocks_posSemidef_re_trace_eq_uhlmannRootFidelity`,
  `Matrix.PosSemidef.re_trace_le_uhlmannRootFidelity_of_fromBlocks_posSemidef`,
  `Matrix.uhlmannRootFidelity_concave`, `Matrix.IsQuantumChannel.uhlmannRootFidelity_le`,
  `Matrix.uhlmannRootFidelity_kronecker`.
- `Matrix.generalizedFidelity`, `Matrix.purifiedBlock`,
  `Matrix.IsSubnormalizedState.isDensityMatrix_purifiedBlock`, `Matrix.purifiedBlock_inj`,
  `Matrix.IsSubnormalizedState.uhlmannRootFidelity_purifiedBlock`,
  `Matrix.IsSubnormalizedState.generalizedFidelity_self`,
  `Matrix.IsSubnormalizedState.generalizedFidelity_le_one`,
  `Matrix.IsSubnormalizedState.generalizedFidelity_eq_one_iff`,
  `Matrix.generalizedFidelity_conj_of_conjTranspose_mul_self`,
  `Matrix.generalizedFidelity_conj_unitary`,
  `Matrix.IsSubnormalizedState.generalizedFidelity_concave`,
  `Matrix.IsCPTNIMap.generalizedFidelity_le`,
  `Matrix.uhlmannRootFidelity_le_generalizedFidelity_proj_conj`,
  `Matrix.IsSubnormalizedState.generalizedFidelity_mul_le_kronecker`.
- `Matrix.purifiedDist`, `Matrix.IsSubnormalizedState.purifiedDist_self`,
  `Matrix.IsSubnormalizedState.purifiedDist_sq`,
  `Matrix.IsSubnormalizedState.purifiedDist_eq_zero_iff`,
  `Matrix.IsSubnormalizedState.purifiedDist_triangle`,
  `Matrix.exists_strict_subnormalized_generalizedFidelity_fin_two`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### Section 1: Sub-Normalized Quantum States -/

section SubnormalizedStates

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]

private lemma PosSemidef.trace_eq_ofReal_re {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    A.trace = ((RCLike.re A.trace : ℝ) : 𝕜) := by
  have him := (RCLike.nonneg_iff.mp hA.trace_nonneg).2
  exact RCLike.ext (by simp) (by simp [him])

/-- A matrix `τ` is a *sub-normalized quantum state* if it is positive semidefinite and satisfies
`RCLike.re τ.trace ≤ 1`. -/
def IsSubnormalizedState (τ : Matrix m m 𝕜) : Prop :=
  τ.PosSemidef ∧ RCLike.re τ.trace ≤ 1

/-- Definitional expansion of `Matrix.IsSubnormalizedState`. -/
theorem isSubnormalizedState_def (τ : Matrix m m 𝕜) :
    τ.IsSubnormalizedState = (τ.PosSemidef ∧ RCLike.re τ.trace ≤ 1) := by rw [IsSubnormalizedState]

@[simp, grind =]
theorem isSubnormalizedState_iff {τ : Matrix m m 𝕜} :
    τ.IsSubnormalizedState ↔ τ.PosSemidef ∧ RCLike.re τ.trace ≤ 1 := Iff.rfl

/-- Every sub-normalized state is positive semidefinite. -/
theorem IsSubnormalizedState.posSemidef {τ : Matrix m m 𝕜} (hτ : τ.IsSubnormalizedState) :
    τ.PosSemidef := hτ.1

/-- Every sub-normalized state is Hermitian. -/
theorem IsSubnormalizedState.isHermitian {τ : Matrix m m 𝕜} (hτ : τ.IsSubnormalizedState) :
    τ.IsHermitian := hτ.1.isHermitian

/-- A sub-normalized state has real trace at most `1`. -/
theorem IsSubnormalizedState.re_trace_le_one {τ : Matrix m m 𝕜} (hτ : τ.IsSubnormalizedState) :
    RCLike.re τ.trace ≤ 1 := hτ.2

/-- A sub-normalized state has nonnegative real trace. -/
theorem IsSubnormalizedState.re_trace_nonneg {τ : Matrix m m 𝕜} (hτ : τ.IsSubnormalizedState) :
    0 ≤ RCLike.re τ.trace := (RCLike.nonneg_iff.mp hτ.posSemidef.trace_nonneg).1

/-- The trace deficit `1 - RCLike.re τ.trace` of a sub-normalized state is nonnegative. -/
theorem IsSubnormalizedState.one_sub_re_trace_nonneg {τ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) : 0 ≤ 1 - RCLike.re τ.trace := sub_nonneg.mpr hτ.re_trace_le_one

/-- The zero matrix is a sub-normalized state. -/
theorem isSubnormalizedState_zero : (0 : Matrix m m 𝕜).IsSubnormalizedState :=
  ⟨PosSemidef.zero, by simp⟩

/-- Every density matrix is a sub-normalized state. -/
theorem IsDensityMatrix.isSubnormalizedState {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.IsSubnormalizedState := ⟨hρ.posSemidef, hρ.re_trace.le⟩

/-- A sub-normalized state is a density matrix if and only if its real trace equals `1`. -/
theorem IsSubnormalizedState.isDensityMatrix_iff {τ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) : τ.IsDensityMatrix ↔ RCLike.re τ.trace = 1 := by
  refine ⟨fun h ↦ h.re_trace, fun hre ↦ ?_⟩
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hτ.posSemidef, by rw [hτ.posSemidef.trace_eq_ofReal_re, hre, RCLike.ofReal_one]⟩

/-- The set of `m × m` sub-normalized quantum states over `𝕜` is convex over `ℝ`. -/
theorem convex_setOf_isSubnormalizedState : Convex ℝ {τ : Matrix m m 𝕜 | τ.IsSubnormalizedState} :=
  fun τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab ↦ ⟨(hτ₁.posSemidef.smul ha).add (hτ₂.posSemidef.smul hb), by
    rw [trace_add, trace_smul, trace_smul, map_add, RCLike.real_smul_eq_coe_mul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
    nlinarith [hτ₁.re_trace_le_one, hτ₂.re_trace_le_one]⟩

/-- The set of sub-normalized quantum states equals the convex hull of `0` together with the set
of density matrices. -/
theorem setOf_isSubnormalizedState_eq_convexHull :
    {τ : Matrix m m 𝕜 | τ.IsSubnormalizedState} =
      convexHull ℝ (insert (0 : Matrix m m 𝕜) {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix}) := by
  apply Set.Subset.antisymm
  · intro τ hτ
    rcases hτ.re_trace_nonneg.eq_or_lt with ht0 | ht_pos
    · rw [hτ.posSemidef.re_trace_eq_zero_iff.mp ht0.symm]
      exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
    · let t : ℝ := RCLike.re τ.trace
      let ρ : Matrix m m 𝕜 := t⁻¹ • τ
      have hρ : ρ.IsDensityMatrix := by
        rw [Matrix.isDensityMatrix_iff]
        refine ⟨hτ.posSemidef.smul (inv_nonneg.mpr ht_pos.le), ?_⟩
        rw [trace_smul, hτ.posSemidef.trace_eq_ofReal_re, RCLike.real_smul_eq_coe_mul,
          ← RCLike.ofReal_mul, inv_mul_cancel₀ ht_pos.ne', RCLike.ofReal_one]
      have hcombo : (1 - t) • (0 : Matrix m m 𝕜) + t • ρ = τ := by
        rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      rw [← hcombo]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert 0 _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 hρ))
        hτ.one_sub_re_trace_nonneg ht_pos.le (sub_add_cancel 1 t)
  · refine convexHull_min ?_ convex_setOf_isSubnormalizedState
    rintro τ (rfl | hρ)
    · exact isSubnormalizedState_zero
    · exact hρ.isSubnormalizedState

/-- Conjugating a sub-normalized state by an isometry `W` (`Wᴴ * W = 1`) yields a sub-normalized
state. -/
theorem IsSubnormalizedState.conj_of_conjTranspose_mul_self [DecidableEq m] [Fintype n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) {τ : Matrix m m 𝕜} (hτ : τ.IsSubnormalizedState) :
    (W * τ * Wᴴ).IsSubnormalizedState :=
  ⟨hτ.posSemidef.mul_mul_conjTranspose_same W, by
    rw [trace_conj_of_conjTranspose_mul_self hW]; exact hτ.re_trace_le_one⟩

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves and reflects sub-normalized state
membership. -/
theorem isSubnormalizedState_conj_iff_of_conjTranspose_mul_self [DecidableEq m] [Fintype n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) {τ : Matrix m m 𝕜} :
    (W * τ * Wᴴ).IsSubnormalizedState ↔ τ.IsSubnormalizedState := by
  rw [isSubnormalizedState_iff, isSubnormalizedState_iff,
    posSemidef_conj_iff_of_conjTranspose_mul_self hW, trace_conj_of_conjTranspose_mul_self hW]

/-- The Kronecker product of two sub-normalized states is a sub-normalized state. -/
theorem IsSubnormalizedState.kronecker [Fintype n] {τ₁ : Matrix m m 𝕜} {τ₂ : Matrix n n 𝕜}
    (h₁ : τ₁.IsSubnormalizedState) (h₂ : τ₂.IsSubnormalizedState) :
    (τ₁ ⊗ₖ τ₂).IsSubnormalizedState := by
  refine ⟨h₁.posSemidef.kronecker h₂.posSemidef, ?_⟩
  rw [trace_kronecker, h₁.posSemidef.trace_eq_ofReal_re, h₂.posSemidef.trace_eq_ofReal_re,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact (mul_le_of_le_one_right h₁.re_trace_nonneg h₂.re_trace_le_one).trans
    h₁.re_trace_le_one

end SubnormalizedStates

/-! ### Section 2: Trace Non-Increasing and CPTNI Maps -/

section CPTNIMaps

variable {𝕜 m n p : Type*} [Fintype m] [Fintype n]

/-- A `𝕜`-linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` is *trace non-increasing* if
`RCLike.re (Φ A).trace ≤ RCLike.re A.trace` for every positive semidefinite matrix `A`. -/
def IsTraceNonIncreasingMap [RCLike 𝕜] (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : Prop :=
  ∀ ⦃A : Matrix m m 𝕜⦄, A.PosSemidef → RCLike.re (Φ A).trace ≤ RCLike.re A.trace

/-- Definitional expansion of `Matrix.IsTraceNonIncreasingMap`. -/
theorem isTraceNonIncreasingMap_def [RCLike 𝕜] (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    IsTraceNonIncreasingMap Φ =
      ∀ ⦃A : Matrix m m 𝕜⦄, A.PosSemidef → RCLike.re (Φ A).trace ≤ RCLike.re A.trace := by
  rw [IsTraceNonIncreasingMap]

@[simp, grind =]
theorem isTraceNonIncreasingMap_iff [RCLike 𝕜] {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    IsTraceNonIncreasingMap Φ ↔
      ∀ ⦃A : Matrix m m 𝕜⦄, A.PosSemidef → RCLike.re (Φ A).trace ≤ RCLike.re A.trace := Iff.rfl

/-- Every trace-preserving linear map is trace non-increasing. -/
theorem IsTracePreservingMap.isTraceNonIncreasingMap [RCLike 𝕜]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsTracePreservingMap Φ) :
    IsTraceNonIncreasingMap Φ :=
  fun A _ ↦ by rw [hΦ A]

/-- A `ℂ`-linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` is *completely positive and trace
non-increasing* (CPTNI) if it is completely positive and trace non-increasing. -/
def IsCPTNIMap (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  IsCompletelyPositiveMap Φ ∧ IsTraceNonIncreasingMap Φ

/-- Definitional expansion of `Matrix.IsCPTNIMap`. -/
theorem isCPTNIMap_def (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCPTNIMap Φ = (IsCompletelyPositiveMap Φ ∧ IsTraceNonIncreasingMap Φ) := by rw [IsCPTNIMap]

@[simp, grind =]
theorem isCPTNIMap_iff {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsCPTNIMap Φ ↔ IsCompletelyPositiveMap Φ ∧ IsTraceNonIncreasingMap Φ := Iff.rfl

/-- A CPTNI map is completely positive. -/
theorem IsCPTNIMap.isCompletelyPositiveMap {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTNIMap Φ) : IsCompletelyPositiveMap Φ := hΦ.1

/-- A CPTNI map is trace non-increasing. -/
theorem IsCPTNIMap.isTraceNonIncreasingMap {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTNIMap Φ) : IsTraceNonIncreasingMap Φ := hΦ.2

/-- A CPTNI map is positive. -/
theorem IsCPTNIMap.isPositiveMap {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTNIMap Φ) : IsPositiveMap Φ := hΦ.1.isPositiveMap

/-- A CPTNI map is star-preserving (`Φ Aᴴ = (Φ A)ᴴ`). -/
theorem IsCPTNIMap.isStarPreservingMap {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTNIMap Φ) : IsStarPreservingMap Φ := hΦ.isPositiveMap.isStarPreservingMap

/-- Every quantum channel (CPTP map) is a CPTNI map. -/
theorem IsQuantumChannel.isCPTNIMap {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsQuantumChannel Φ) : IsCPTNIMap Φ :=
  ⟨hΦ.isCompletelyPositiveMap, hΦ.isTracePreservingMap.isTraceNonIncreasingMap⟩

/-- The identity linear map on `Matrix m m ℂ` is a CPTNI map. -/
theorem IsCPTNIMap.id : IsCPTNIMap (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) :=
  IsQuantumChannel.id.isCPTNIMap

/-- The composition of two CPTNI maps is a CPTNI map. -/
theorem IsCPTNIMap.comp [Fintype p] {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ}
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΨ : IsCPTNIMap Ψ) (hΦ : IsCPTNIMap Φ) :
    IsCPTNIMap (Ψ.comp Φ) :=
  ⟨fun k _ hX ↦ by rw [idTensorMap_comp, LinearMap.comp_apply]; exact hΨ.1 k (hΦ.1 k hX),
   fun _ hA ↦ (hΨ.2 (hΦ.isPositiveMap hA)).trans (hΦ.2 hA)⟩

/-- Every CPTNI map sends sub-normalized quantum states to sub-normalized quantum states. -/
theorem IsCPTNIMap.isSubnormalizedState {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCPTNIMap Φ) {τ : Matrix m m ℂ} (hτ : τ.IsSubnormalizedState) :
    (Φ τ).IsSubnormalizedState :=
  ⟨hΦ.isPositiveMap hτ.posSemidef, (hΦ.isTraceNonIncreasingMap hτ.posSemidef).trans
    hτ.re_trace_le_one⟩

omit [Fintype n] in
private lemma idTensorMap_krausChannel_eq {ι : Type*} [Fintype ι] [RCLike 𝕜] {k : Type*}
    [Fintype k] [DecidableEq k] (K : ι → Matrix n m 𝕜) (X : Matrix (k × m) (k × m) 𝕜) :
    idTensorMap k (krausChannel K) X =
      ∑ r, ((1 : Matrix k k 𝕜) ⊗ₖ K r) * X * ((1 : Matrix k k 𝕜) ⊗ₖ K r)ᴴ := by
  have hterm (r : ι) (a b : k) (i j : n) :
      (((1 : Matrix k k 𝕜) ⊗ₖ K r) * X * ((1 : Matrix k k 𝕜) ⊗ₖ K r)ᴴ) (a, i) (b, j) =
        (K r * X.submatrix (a, ·) (b, ·) * (K r)ᴴ) i j := by
    have hleft (d : k) (q : m) :
        (((1 : Matrix k k 𝕜) ⊗ₖ K r) * X) (a, i) (d, q) = ∑ s : m, K r i s * X (a, s) (d, q) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · simp
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hleft, conjTranspose_apply,
      kronecker_apply, Matrix.one_apply, submatrix_apply]
    rw [Finset.sum_eq_single b]
    · simp [Finset.sum_mul, mul_assoc]
    · intro d _ hdb; simp [hdb.symm]
    · simp
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [idTensorMap_apply, krausChannel_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ (hterm r a b i j).symm

/-- A Kraus operator-sum map `X ↦ ∑ r, K r * X * (K r)ᴴ` with trace-subunitality
`0 ≤ 1 - ∑ r, (K r)ᴴ * K r` is a CPTNI map. -/
theorem isCPTNIMap_krausChannel {ι : Type*} [Fintype ι] [DecidableEq m] {K : ι → Matrix n m ℂ}
    (hK : ((1 : Matrix m m ℂ) - ∑ r, (K r)ᴴ * K r).PosSemidef) :
    IsCPTNIMap (krausChannel K) := by
  refine ⟨fun k X hX ↦ ?_, fun A hA ↦ ?_⟩
  · rw [idTensorMap_krausChannel_eq]
    exact posSemidef_sum _ fun r _ ↦
      hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r)
  · open scoped Matrix.Norms.Frobenius in
    have hnn : 0 ≤ RCLike.re (((1 : Matrix m m ℂ) - ∑ r, (K r)ᴴ * K r) * A).trace := by
      have h := hK.re_frobenius_inner_nonneg hA
      rwa [frobenius_inner_eq_trace_conjTranspose_mul, hK.isHermitian.eq] at h
    have hdiff : RCLike.re (((1 : Matrix m m ℂ) - ∑ r, (K r)ᴴ * K r) * A).trace =
        RCLike.re A.trace - RCLike.re (krausChannel K A).trace := by
      have hcyc (r : ι) : (K r * A * (K r)ᴴ).trace = ((K r)ᴴ * K r * A).trace := by
        rw [trace_mul_cycle]
      rw [sub_mul, one_mul, Finset.sum_mul, trace_sub, trace_sum, krausChannel_apply, trace_sum]
      simp_rw [hcyc]
      rw [map_sub]
    linarith

/-- Sandwiching `X ↦ P * X * Pᴴ` by an orthogonal projection `P` (`Pᴴ = P` and `P * P = P`) is a
CPTNI map. -/
theorem isCPTNIMap_unitaryChannel_of_proj {P : Matrix m m ℂ} (hP_herm : P.IsHermitian)
    (hP_idem : P * P = P) : IsCPTNIMap (unitaryChannel P) := by
  classical
  have heq : unitaryChannel P = krausChannel (fun _ : Unit ↦ P) := by
    ext1 X; simp [unitaryChannel_apply, krausChannel_apply]
  have hproj : ((1 : Matrix m m ℂ) - ∑ _ : Unit, Pᴴ * P).PosSemidef := by
    have hsq : (1 - P)ᴴ * (1 - P) = (1 : Matrix m m ℂ) - ∑ _ : Unit, Pᴴ * P := by
      rw [Fintype.sum_unique, conjTranspose_sub, conjTranspose_one, hP_herm.eq, mul_sub, sub_mul,
        sub_mul, mul_one, one_mul, hP_idem, sub_self, sub_zero, mul_one]
    rw [← hsq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  rw [heq]
  exact isCPTNIMap_krausChannel hproj

end CPTNIMaps

/-! ### Section 3: Trace Norm, Uhlmann Fidelity, and Watrous Block Characterization -/

section QuantumFidelity

section Basic

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]

private lemma isHermitian_sqrt (A : Matrix m m 𝕜) :
    (let _ := Classical.decEq m; CFC.sqrt A).IsHermitian := by
  classical
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian

/-- For any square matrix `A`, the trace norm equals `RCLike.re (CFC.sqrt (Aᴴ * A)).trace`. -/
theorem traceNorm_eq_re_trace_sqrt_conjTranspose_mul_self (A : Matrix m m 𝕜) :
    A.traceNorm = RCLike.re (let _ := Classical.decEq m; CFC.sqrt (Aᴴ * A)).trace := by
  classical
  obtain ⟨P, hP_u, hPA_psd⟩ := exists_unitary_mul_posSemidef A
  have hsq : (P * A) * (P * A) = Aᴴ * A := by
    calc (P * A) * (P * A) = (P * A)ᴴ * (P * A) := by rw [hPA_psd.isHermitian.eq]
      _ = Aᴴ * (Pᴴ * P) * A := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by
          have hP_mul : Pᴴ * P = 1 := Unitary.star_mul_self_of_mem hP_u
          rw [hP_mul, mul_one]
  change A.traceNorm = RCLike.re (CFC.sqrt (Aᴴ * A)).trace
  rw [CFC.sqrt_unique hsq hPA_psd.nonneg, ← hPA_psd.traceNorm_eq_re_trace,
    traceNorm_unitary_mul ⟨P, hP_u⟩ A]

/-- For any square matrix `A`, the trace norm equals `RCLike.re (CFC.sqrt (A * Aᴴ)).trace`. -/
theorem traceNorm_eq_re_trace_sqrt_mul_conjTranspose (A : Matrix m m 𝕜) :
    A.traceNorm = RCLike.re (let _ := Classical.decEq m; CFC.sqrt (A * Aᴴ)).trace := by
  simpa only [traceNorm_conjTranspose, conjTranspose_conjTranspose] using
    traceNorm_eq_re_trace_sqrt_conjTranspose_mul_self Aᴴ

/-- **Uhlmann root fidelity** `F(ρ, σ) = ‖√ρ √σ‖₁` of square matrices `ρ, σ : Matrix m m 𝕜`. -/
def uhlmannRootFidelity (ρ σ : Matrix m m 𝕜) : ℝ :=
  (let _ := Classical.decEq m; CFC.sqrt ρ * CFC.sqrt σ).traceNorm

/-- Definitional expansion of `Matrix.uhlmannRootFidelity`. -/
theorem uhlmannRootFidelity_def (ρ σ : Matrix m m 𝕜) :
    uhlmannRootFidelity ρ σ =
      (let _ := Classical.decEq m; CFC.sqrt ρ * CFC.sqrt σ).traceNorm := by
  rw [uhlmannRootFidelity]

/-- Uhlmann root fidelity is symmetric in its two arguments. -/
theorem uhlmannRootFidelity_comm (ρ σ : Matrix m m 𝕜) :
    uhlmannRootFidelity ρ σ = uhlmannRootFidelity σ ρ := by
  classical
  have hconj : (CFC.sqrt ρ * CFC.sqrt σ)ᴴ = CFC.sqrt σ * CFC.sqrt ρ := by
    rw [conjTranspose_mul, (isHermitian_sqrt ρ).eq, (isHermitian_sqrt σ).eq]
  change (CFC.sqrt ρ * CFC.sqrt σ).traceNorm = (CFC.sqrt σ * CFC.sqrt ρ).traceNorm
  rw [← traceNorm_conjTranspose, hconj]

/-- Uhlmann root fidelity is always nonnegative. -/
theorem uhlmannRootFidelity_nonneg (ρ σ : Matrix m m 𝕜) : 0 ≤ uhlmannRootFidelity ρ σ := by
  classical
  rw [uhlmannRootFidelity_def]
  exact traceNorm_nonneg _

@[simp]
theorem uhlmannRootFidelity_zero_left (σ : Matrix m m 𝕜) : uhlmannRootFidelity 0 σ = 0 := by
  classical
  change (CFC.sqrt (0 : Matrix m m 𝕜) * CFC.sqrt σ).traceNorm = 0
  simp

@[simp]
theorem uhlmannRootFidelity_zero_right (ρ : Matrix m m 𝕜) : uhlmannRootFidelity ρ 0 = 0 := by
  classical
  change (CFC.sqrt ρ * CFC.sqrt (0 : Matrix m m 𝕜)).traceNorm = 0
  simp

/-- Standard Uhlmann trace-square-root formula: when `σ` is positive semidefinite,
`uhlmannRootFidelity ρ σ = RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace`. -/
theorem PosSemidef.uhlmannRootFidelity_eq_re_trace_sqrt {ρ σ : Matrix m m 𝕜} (hσ : σ.PosSemidef) :
    uhlmannRootFidelity ρ σ =
      RCLike.re (let _ := Classical.decEq m; CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace := by
  classical
  change (CFC.sqrt ρ * CFC.sqrt σ).traceNorm =
    RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace
  rw [traceNorm_eq_re_trace_sqrt_mul_conjTranspose]
  have hmul : (CFC.sqrt ρ * CFC.sqrt σ) * (CFC.sqrt ρ * CFC.sqrt σ)ᴴ =
      CFC.sqrt ρ * σ * CFC.sqrt ρ := by
    calc (CFC.sqrt ρ * CFC.sqrt σ) * (CFC.sqrt ρ * CFC.sqrt σ)ᴴ
        = CFC.sqrt ρ * (CFC.sqrt σ * CFC.sqrt σ) * CFC.sqrt ρ := by
          simp only [conjTranspose_mul, (isHermitian_sqrt ρ).eq, (isHermitian_sqrt σ).eq,
            Matrix.mul_assoc]
      _ = CFC.sqrt ρ * σ * CFC.sqrt ρ := by rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  change RCLike.re (CFC.sqrt ((CFC.sqrt ρ * CFC.sqrt σ) * (CFC.sqrt ρ * CFC.sqrt σ)ᴴ)).trace = _
  rw [hmul]

/-- For a positive semidefinite matrix `ρ`, `uhlmannRootFidelity ρ ρ = RCLike.re ρ.trace`. -/
theorem PosSemidef.uhlmannRootFidelity_self {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    uhlmannRootFidelity ρ ρ = RCLike.re ρ.trace := by
  classical
  change (CFC.sqrt ρ * CFC.sqrt ρ).traceNorm = RCLike.re ρ.trace
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, hρ.traceNorm_eq_re_trace]

/-- For a density matrix `ρ`, `uhlmannRootFidelity ρ ρ = 1`. -/
theorem IsDensityMatrix.uhlmannRootFidelity_self {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    uhlmannRootFidelity ρ ρ = 1 := by
  rw [hρ.posSemidef.uhlmannRootFidelity_self, hρ.re_trace]

private lemma PosSemidef.sqrt_conj_of_conjTranspose_mul_self [DecidableEq m]
    [Fintype n] {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    (let _ := Classical.decEq n; CFC.sqrt (W * A * Wᴴ)) = W * CFC.sqrt A * Wᴴ := by
  classical
  change CFC.sqrt (W * A * Wᴴ) = W * CFC.sqrt A * Wᴴ
  refine CFC.sqrt_unique ?_
    ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).mul_mul_conjTranspose_same W).nonneg
  calc (W * CFC.sqrt A * Wᴴ) * (W * CFC.sqrt A * Wᴴ)
      = W * CFC.sqrt A * (Wᴴ * W) * CFC.sqrt A * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * CFC.sqrt A * (1 : Matrix m m 𝕜) * CFC.sqrt A * Wᴴ := by rw [hW]
    _ = W * (CFC.sqrt A * CFC.sqrt A) * Wᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = W * A * Wᴴ := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Uhlmann root fidelity of positive semidefinite matrices is invariant under isometric
conjugation `W * · * Wᴴ` (`Wᴴ * W = 1`). -/
theorem uhlmannRootFidelity_conj_of_conjTranspose_mul_self [DecidableEq m] [Fintype n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannRootFidelity (W * ρ * Wᴴ) (W * σ * Wᴴ) = uhlmannRootFidelity ρ σ := by
  classical
  have hWσ : (W * σ * Wᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same W
  have hsand : (CFC.sqrt ρ * σ * CFC.sqrt ρ).PosSemidef := by
    have h := hσ.conjTranspose_mul_mul_same (CFC.sqrt ρ)
    rwa [(isHermitian_sqrt ρ).eq] at h
  have hmid : CFC.sqrt (W * ρ * Wᴴ) * (W * σ * Wᴴ) * CFC.sqrt (W * ρ * Wᴴ) =
      W * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Wᴴ := by
    rw [show CFC.sqrt (W * ρ * Wᴴ) = W * CFC.sqrt ρ * Wᴴ from
      hρ.sqrt_conj_of_conjTranspose_mul_self hW]
    calc (W * CFC.sqrt ρ * Wᴴ) * (W * σ * Wᴴ) * (W * CFC.sqrt ρ * Wᴴ)
        = W * CFC.sqrt ρ * (Wᴴ * W) * σ * (Wᴴ * W) * CFC.sqrt ρ * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Wᴴ := by
          rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hWσ.uhlmannRootFidelity_eq_re_trace_sqrt, hσ.uhlmannRootFidelity_eq_re_trace_sqrt]
  change RCLike.re (CFC.sqrt (CFC.sqrt (W * ρ * Wᴴ) * (W * σ * Wᴴ) * CFC.sqrt (W * ρ * Wᴴ))).trace =
      RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace
  rw [hmid, show CFC.sqrt (W * (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Wᴴ) =
      W * CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ) * Wᴴ from
      hsand.sqrt_conj_of_conjTranspose_mul_self hW,
    trace_conj_of_conjTranspose_mul_self hW]

end Basic

section BlockAndFrobenius

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma PosSemidef.fromBlocks_zero [Finite m] [Finite n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D).PosSemidef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  let B : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D)
  have hBB : Bᴴ * B = fromBlocks A 0 0 D := by
    simp only [B, fromBlocks_conjTranspose, conjTranspose_zero, (isHermitian_sqrt A).eq,
      (isHermitian_sqrt D).eq, fromBlocks_multiply, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self D hD.nonneg, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← hBB]
  exact posSemidef_conjTranspose_mul_self B

private lemma PosSemidef.sqrt_fromBlocks_zero [Fintype m] [Fintype n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (let _ := Classical.decEq (m ⊕ n);
      CFC.sqrt (fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D)) =
      fromBlocks (let _ := Classical.decEq m; CFC.sqrt A) 0 0
        (let _ := Classical.decEq n; CFC.sqrt D) := by
  classical
  change CFC.sqrt (fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D) =
    fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D)
  refine CFC.sqrt_unique ?_
    ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).fromBlocks_zero
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg D))).nonneg
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self D hD.nonneg]

private lemma trace_fromBlocks_eq [Fintype m] [Fintype n] (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    (C : Matrix n m 𝕜) (D : Matrix n n 𝕜) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma traceNorm_fromBlocks_zero [Fintype m] [Fintype n] (A : Matrix m m 𝕜)
    (D : Matrix n n 𝕜) :
    (fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D).traceNorm =
      A.traceNorm + D.traceNorm := by
  classical
  have hmul : (fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D)ᴴ *
      fromBlocks A 0 0 D = fromBlocks (Aᴴ * A) 0 0 (Dᴴ * D) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [traceNorm_eq_re_trace_sqrt_conjTranspose_mul_self]
  change RCLike.re (CFC.sqrt ((fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D)ᴴ *
      fromBlocks A 0 0 D)).trace = _
  rw [hmul, show CFC.sqrt (fromBlocks (Aᴴ * A) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (Dᴴ * D)) =
      fromBlocks (CFC.sqrt (Aᴴ * A)) 0 0 (CFC.sqrt (Dᴴ * D)) from
      (posSemidef_conjTranspose_mul_self A).sqrt_fromBlocks_zero
        (posSemidef_conjTranspose_mul_self D),
    trace_fromBlocks_eq, map_add, traceNorm_eq_re_trace_sqrt_conjTranspose_mul_self A,
    traceNorm_eq_re_trace_sqrt_conjTranspose_mul_self D]

section WatrousAndConcavity

variable [Fintype m]

/-- **Watrous block-PSD attainment**: for positive semidefinite matrices `ρ, σ : Matrix m m 𝕜`,
there exists `X : Matrix m m 𝕜` such that `fromBlocks ρ X Xᴴ σ` is positive semidefinite and
`RCLike.re X.trace = uhlmannRootFidelity ρ σ`. -/
theorem PosSemidef.exists_fromBlocks_posSemidef_re_trace_eq_uhlmannRootFidelity
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ X : Matrix m m 𝕜, (fromBlocks ρ X Xᴴ σ).PosSemidef ∧
      RCLike.re X.trace = uhlmannRootFidelity ρ σ := by
  classical
  obtain ⟨U, hU, hU_psd⟩ := exists_unitary_mul_posSemidef (CFC.sqrt σ * CFC.sqrt ρ)
  let X : Matrix m m 𝕜 := CFC.sqrt ρ * U * CFC.sqrt σ
  let B : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks (CFC.sqrt ρ) (U * CFC.sqrt σ) 0 0
  have hU_mul : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hBB : Bᴴ * B = fromBlocks ρ X Xᴴ σ := by
    have h22 : (U * CFC.sqrt σ)ᴴ * (U * CFC.sqrt σ) = σ := by
      calc (U * CFC.sqrt σ)ᴴ * (U * CFC.sqrt σ)
          = CFC.sqrt σ * (Uᴴ * U) * CFC.sqrt σ := by
            simp only [conjTranspose_mul, (isHermitian_sqrt σ).eq, Matrix.mul_assoc]
        _ = σ := by rw [hU_mul, mul_one, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
    have h21 : (U * CFC.sqrt σ)ᴴ * CFC.sqrt ρ = Xᴴ := by
      simp only [X, conjTranspose_mul, (isHermitian_sqrt ρ).eq, (isHermitian_sqrt σ).eq,
        Matrix.mul_assoc]
    have h11 : (CFC.sqrt ρ)ᴴ * CFC.sqrt ρ = ρ := by
      rw [(isHermitian_sqrt ρ).eq, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
    have h12 : (CFC.sqrt ρ)ᴴ * (U * CFC.sqrt σ) = X := by
      rw [(isHermitian_sqrt ρ).eq, ← Matrix.mul_assoc]
    simp only [B, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, h11, h12, h21,
      h22, mul_zero, add_zero]
  refine ⟨X, hBB ▸ posSemidef_conjTranspose_mul_self B, ?_⟩
  have htr : X.trace = (U * (CFC.sqrt σ * CFC.sqrt ρ)).trace := by
    dsimp only [X]
    rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  rw [htr, ← hU_psd.traceNorm_eq_re_trace, traceNorm_unitary_mul ⟨U, hU⟩,
    ← uhlmannRootFidelity_def, uhlmannRootFidelity_comm]

/-- **Watrous block-PSD upper bound**: whenever `fromBlocks ρ X Xᴴ σ` is positive semidefinite,
`RCLike.re X.trace ≤ uhlmannRootFidelity ρ σ`. -/
theorem PosSemidef.re_trace_le_uhlmannRootFidelity_of_fromBlocks_posSemidef
    {ρ σ X : Matrix m m 𝕜} (hM : (fromBlocks ρ X Xᴴ σ).PosSemidef) :
    RCLike.re X.trace ≤ uhlmannRootFidelity ρ σ := by
  classical
  let M : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks ρ X Xᴴ σ
  have hρ : ρ.PosSemidef := hM.submatrix Sum.inl
  have hσ : σ.PosSemidef := hM.submatrix Sum.inr
  let C : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := CFC.sqrt M
  have hCC : Cᴴ * C = M := by
    rw [(isHermitian_sqrt M).eq, CFC.sqrt_mul_sqrt_self M hM.nonneg]
  let E₁ : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks 1 0 0 0
  let E₂ : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks 0 0 1 0
  let L₁ : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := C * E₁
  let L₂ : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := C * E₂
  let R₁ : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks (CFC.sqrt ρ) 0 0 0
  let R₂ : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks (CFC.sqrt σ) 0 0 0
  have hL₁_gram : L₁ᴴ * L₁ = fromBlocks ρ 0 0 0 := by
    calc L₁ᴴ * L₁ = E₁ᴴ * (Cᴴ * C) * E₁ := by simp only [L₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = fromBlocks ρ 0 0 0 := by
          rw [hCC]; simp [M, E₁, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hL₂_gram : L₂ᴴ * L₂ = fromBlocks σ 0 0 0 := by
    calc L₂ᴴ * L₂ = E₂ᴴ * (Cᴴ * C) * E₂ := by simp only [L₂, conjTranspose_mul, Matrix.mul_assoc]
      _ = fromBlocks σ 0 0 0 := by
          rw [hCC]; simp [M, E₂, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hL₁₂ : L₁ᴴ * L₂ = fromBlocks X 0 0 0 := by
    calc L₁ᴴ * L₂ = E₁ᴴ * (Cᴴ * C) * E₂ := by
          simp only [L₁, L₂, conjTranspose_mul, Matrix.mul_assoc]
      _ = fromBlocks X 0 0 0 := by
          rw [hCC]; simp [M, E₁, E₂, fromBlocks_conjTranspose, fromBlocks_multiply]
  obtain ⟨U₁, hU₁, hP₁⟩ := exists_unitary_mul_posSemidef L₁
  obtain ⟨U₂, hU₂, hP₂⟩ := exists_unitary_mul_posSemidef L₂
  have hU₁L₁ : U₁ * L₁ = R₁ := by
    have hsq₁ : (U₁ * L₁) * (U₁ * L₁) = fromBlocks ρ 0 0 0 := by
      have hU₁_mul : U₁ᴴ * U₁ = 1 := Unitary.star_mul_self_of_mem hU₁
      calc (U₁ * L₁) * (U₁ * L₁) = (U₁ * L₁)ᴴ * (U₁ * L₁) := by rw [hP₁.isHermitian.eq]
        _ = L₁ᴴ * (U₁ᴴ * U₁) * L₁ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = fromBlocks ρ 0 0 0 := by rw [hU₁_mul, mul_one, hL₁_gram]
    have hsqR₁ : R₁ * R₁ = fromBlocks ρ 0 0 0 := by
      simp [R₁, fromBlocks_multiply, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
    exact (CFC.sqrt_unique hsq₁ hP₁.nonneg).symm.trans
      (CFC.sqrt_unique hsqR₁ ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg ρ)).fromBlocks_zero
        PosSemidef.zero).nonneg)
  have hU₂L₂ : U₂ * L₂ = R₂ := by
    have hsq₂ : (U₂ * L₂) * (U₂ * L₂) = fromBlocks σ 0 0 0 := by
      have hU₂_mul : U₂ᴴ * U₂ = 1 := Unitary.star_mul_self_of_mem hU₂
      calc (U₂ * L₂) * (U₂ * L₂) = (U₂ * L₂)ᴴ * (U₂ * L₂) := by rw [hP₂.isHermitian.eq]
        _ = L₂ᴴ * (U₂ᴴ * U₂) * L₂ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = fromBlocks σ 0 0 0 := by rw [hU₂_mul, mul_one, hL₂_gram]
    have hsqR₂ : R₂ * R₂ = fromBlocks σ 0 0 0 := by
      simp [R₂, fromBlocks_multiply, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
    exact (CFC.sqrt_unique hsq₂ hP₂.nonneg).symm.trans
      (CFC.sqrt_unique hsqR₂ ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg σ)).fromBlocks_zero
        PosSemidef.zero).nonneg)
  have hL₁_eq : L₁ᴴ = R₁ * U₁ := by
    have h1 : L₁ = U₁ᴴ * R₁ := by
      rw [← hU₁L₁, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem hU₁, one_mul]
    have hR₁_herm : R₁ᴴ = R₁ := by simp [R₁, fromBlocks_conjTranspose, (isHermitian_sqrt ρ).eq]
    rw [h1, conjTranspose_mul, conjTranspose_conjTranspose, hR₁_herm]
  have hL₂_eq : L₂ = U₂ᴴ * R₂ := by
    rw [← hU₂L₂, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU₂, one_mul]
  let Q : unitaryGroup (m ⊕ m) 𝕜 := ⟨U₁, hU₁⟩ * star ⟨U₂, hU₂⟩
  have htr : X.trace =
      ((Q : Matrix (m ⊕ m) (m ⊕ m) 𝕜) * fromBlocks (CFC.sqrt σ * CFC.sqrt ρ) 0 0 0).trace := by
    have hblk : fromBlocks X (0 : Matrix m m 𝕜) 0 0 =
        R₁ * (Q : Matrix (m ⊕ m) (m ⊕ m) 𝕜) * R₂ := by
      rw [← hL₁₂, hL₁_eq, hL₂_eq]; simp [Q, star_eq_conjTranspose, Matrix.mul_assoc]
    have hR₂₁ : R₂ * R₁ = fromBlocks (CFC.sqrt σ * CFC.sqrt ρ) 0 0 0 := by
      simp [R₁, R₂, fromBlocks_multiply]
    calc X.trace = (fromBlocks X (0 : Matrix m m 𝕜) 0 0).trace := by simp [trace_fromBlocks_eq]
      _ = (R₁ * (Q : Matrix (m ⊕ m) (m ⊕ m) 𝕜) * R₂).trace := by rw [hblk]
      _ = (R₂ * (R₁ * (Q : Matrix (m ⊕ m) (m ⊕ m) 𝕜))).trace := by rw [trace_mul_comm]
      _ = ((R₂ * R₁) * (Q : Matrix (m ⊕ m) (m ⊕ m) 𝕜)).trace := by rw [Matrix.mul_assoc]
      _ = ((Q : Matrix (m ⊕ m) (m ⊕ m) 𝕜) * (R₂ * R₁)).trace := by rw [trace_mul_comm]
      _ = _ := by rw [hR₂₁]
  calc RCLike.re X.trace
      ≤ (fromBlocks (CFC.sqrt σ * CFC.sqrt ρ) (0 : Matrix m m 𝕜) 0 0).traceNorm := by
        rw [htr]; exact re_trace_unitary_mul_le_traceNorm _ Q.2
    _ = uhlmannRootFidelity ρ σ := by
        rw [traceNorm_fromBlocks_zero, traceNorm_zero, add_zero, ← uhlmannRootFidelity_def,
          uhlmannRootFidelity_comm]

/-- **Joint concavity (superlinearity) of Uhlmann root fidelity**: for positive semidefinite
matrices `ρ₁, ρ₂, σ₁, σ₂` and nonnegative weights `a, b ≥ 0`,
`a * uhlmannRootFidelity ρ₁ σ₁ + b * uhlmannRootFidelity ρ₂ σ₂ ≤
  uhlmannRootFidelity (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂)`. -/
theorem uhlmannRootFidelity_concave {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * uhlmannRootFidelity ρ₁ σ₁ + b * uhlmannRootFidelity ρ₂ σ₂ ≤
      uhlmannRootFidelity (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) := by
  obtain ⟨X₁, hM₁, htr₁⟩ := hρ₁.exists_fromBlocks_posSemidef_re_trace_eq_uhlmannRootFidelity hσ₁
  obtain ⟨X₂, hM₂, htr₂⟩ := hρ₂.exists_fromBlocks_posSemidef_re_trace_eq_uhlmannRootFidelity hσ₂
  have hsum : a • fromBlocks ρ₁ X₁ X₁ᴴ σ₁ + b • fromBlocks ρ₂ X₂ X₂ᴴ σ₂ =
      fromBlocks (a • ρ₁ + b • ρ₂) (a • X₁ + b • X₂) (a • X₁ + b • X₂)ᴴ (a • σ₁ + b • σ₂) := by
    simp [fromBlocks_smul, fromBlocks_add, conjTranspose_add, conjTranspose_smul]
  have hM : (fromBlocks (a • ρ₁ + b • ρ₂) (a • X₁ + b • X₂)
      (a • X₁ + b • X₂)ᴴ (a • σ₁ + b • σ₂)).PosSemidef := by
    rw [← hsum]; exact (hM₁.smul ha).add (hM₂.smul hb)
  have hle := hM.re_trace_le_uhlmannRootFidelity_of_fromBlocks_posSemidef
  rw [trace_add, trace_smul, trace_smul, map_add, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, htr₁, htr₂] at hle
  exact hle

end WatrousAndConcavity

private def finTwoProdEquivSum (α : Type*) : Fin 2 × α ≃ α ⊕ α where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (0, ·) (1, ·)
  left_inv := fun ⟨k, _⟩ ↦ by fin_cases k <;> rfl
  right_inv := fun s ↦ by cases s <;> rfl

private lemma idTensorMap_fin_two_fromBlocks (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (A B C D : Matrix m m 𝕜) :
    (idTensorMap (Fin 2) Φ
        ((fromBlocks A B C D).submatrix (finTwoProdEquivSum m) (finTwoProdEquivSum m))).submatrix
      (finTwoProdEquivSum n).symm (finTwoProdEquivSum n).symm =
      fromBlocks (Φ A) (Φ B) (Φ C) (Φ D) := by
  ext (i | i) (j | j) <;> rfl

variable [Fintype m]

/-- **Data Processing Inequality (monotonicity) for Uhlmann root fidelity**: every quantum channel
`Φ` satisfies `uhlmannRootFidelity ρ σ ≤ uhlmannRootFidelity (Φ ρ) (Φ σ)` on positive semidefinite
matrices `ρ, σ`. -/
theorem IsQuantumChannel.uhlmannRootFidelity_le [Fintype n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsQuantumChannel Φ) {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannRootFidelity ρ σ ≤ uhlmannRootFidelity (Φ ρ) (Φ σ) := by
  obtain ⟨X, hM, htr⟩ := hρ.exists_fromBlocks_posSemidef_re_trace_eq_uhlmannRootFidelity hσ
  have hM_out : (fromBlocks (Φ ρ) (Φ X) (Φ X)ᴴ (Φ σ)).PosSemidef := by
    rw [← hΦ.isStarPreservingMap X, ← idTensorMap_fin_two_fromBlocks Φ ρ X Xᴴ σ]
    exact (hΦ.isCompletelyPositiveMap 2 (hM.submatrix (finTwoProdEquivSum m))).submatrix
      (finTwoProdEquivSum n).symm
  rw [← htr, ← hΦ.isTracePreservingMap X]
  exact hM_out.re_trace_le_uhlmannRootFidelity_of_fromBlocks_posSemidef

private lemma PosSemidef.sqrt_kronecker [Fintype n]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (let _ := Classical.decEq (m × n); CFC.sqrt (A ⊗ₖ B)) =
      (let _ := Classical.decEq m; CFC.sqrt A) ⊗ₖ (let _ := Classical.decEq n; CFC.sqrt B) := by
  classical
  change CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B
  refine CFC.sqrt_unique ?_
    ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).kronecker
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B))).nonneg
  rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]

private lemma traceNorm_kronecker [Fintype n] (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  classical
  obtain ⟨U₁, hU₁, hPA⟩ := exists_unitary_mul_posSemidef A
  obtain ⟨U₂, hU₂, hPB⟩ := exists_unitary_mul_posSemidef B
  have hU₁₂ : U₁ ⊗ₖ U₂ ∈ unitaryGroup (m × n) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU₁,
      Unitary.star_mul_self_of_mem hU₂, one_kronecker_one]
  calc (A ⊗ₖ B).traceNorm
      = ((U₁ ⊗ₖ U₂) * (A ⊗ₖ B)).traceNorm :=
        (traceNorm_unitary_mul ⟨U₁ ⊗ₖ U₂, hU₁₂⟩ (A ⊗ₖ B)).symm
    _ = ((U₁ * A) ⊗ₖ (U₂ * B)).traceNorm := by rw [← mul_kronecker_mul]
    _ = RCLike.re ((U₁ * A) ⊗ₖ (U₂ * B)).trace := (hPA.kronecker hPB).traceNorm_eq_re_trace
    _ = RCLike.re (U₁ * A).trace * RCLike.re (U₂ * B).trace := by
        rw [trace_kronecker, hPA.trace_eq_ofReal_re, hPB.trace_eq_ofReal_re, ← RCLike.ofReal_mul]
        simp only [RCLike.ofReal_re]
    _ = A.traceNorm * B.traceNorm := by
        rw [← hPA.traceNorm_eq_re_trace, ← hPB.traceNorm_eq_re_trace,
          traceNorm_unitary_mul ⟨U₁, hU₁⟩ A, traceNorm_unitary_mul ⟨U₂, hU₂⟩ B]

/-- **Multiplicativity of Uhlmann root fidelity under Kronecker products**: for positive
semidefinite matrices `ρ₁, σ₁ : Matrix m m 𝕜` and `ρ₂, σ₂ : Matrix n n 𝕜`,
`uhlmannRootFidelity (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
  uhlmannRootFidelity ρ₁ σ₁ * uhlmannRootFidelity ρ₂ σ₂`. -/
theorem uhlmannRootFidelity_kronecker [Fintype n] {ρ₁ σ₁ : Matrix m m 𝕜} {ρ₂ σ₂ : Matrix n n 𝕜}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    uhlmannRootFidelity (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      uhlmannRootFidelity ρ₁ σ₁ * uhlmannRootFidelity ρ₂ σ₂ := by
  classical
  change (CFC.sqrt (ρ₁ ⊗ₖ ρ₂) * CFC.sqrt (σ₁ ⊗ₖ σ₂)).traceNorm =
    (CFC.sqrt ρ₁ * CFC.sqrt σ₁).traceNorm * (CFC.sqrt ρ₂ * CFC.sqrt σ₂).traceNorm
  rw [show CFC.sqrt (ρ₁ ⊗ₖ ρ₂) = CFC.sqrt ρ₁ ⊗ₖ CFC.sqrt ρ₂ from hρ₁.sqrt_kronecker hρ₂,
    show CFC.sqrt (σ₁ ⊗ₖ σ₂) = CFC.sqrt σ₁ ⊗ₖ CFC.sqrt σ₂ from hσ₁.sqrt_kronecker hσ₂,
    ← mul_kronecker_mul, traceNorm_kronecker]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_sqrt_sub_mul_unitary [DecidableEq m]
    {ρ η U : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hη : η.IsDensityMatrix)
    (hU : U ∈ unitaryGroup m 𝕜) :
    ‖CFC.sqrt ρ - CFC.sqrt η * U‖ ^ 2 =
      2 * (1 - RCLike.re (U * (CFC.sqrt ρ * CFC.sqrt η)).trace) := by
  have hU_mul : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hsq : ‖CFC.sqrt ρ - CFC.sqrt η * U‖ ^ 2 =
      RCLike.re ((CFC.sqrt ρ - CFC.sqrt η * U)ᴴ * (CFC.sqrt ρ - CFC.sqrt η * U)).trace := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul]
  have h1 : ((CFC.sqrt ρ)ᴴ * CFC.sqrt ρ).trace = 1 := by
    rw [(isHermitian_sqrt ρ).eq, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, hρ.trace]
  have h2 : ((CFC.sqrt η * U)ᴴ * (CFC.sqrt η * U)).trace = 1 := by
    calc ((CFC.sqrt η * U)ᴴ * (CFC.sqrt η * U)).trace
        = (Uᴴ * (CFC.sqrt η * CFC.sqrt η) * U).trace := by
          simp only [conjTranspose_mul, (isHermitian_sqrt η).eq, Matrix.mul_assoc]
      _ = (U * (Uᴴ * (CFC.sqrt η * CFC.sqrt η))).trace := by rw [trace_mul_comm]
      _ = ((U * Uᴴ) * (CFC.sqrt η * CFC.sqrt η)).trace := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul, one_mul, CFC.sqrt_mul_sqrt_self η hη.posSemidef.nonneg, hη.trace]
  have hcross1 : ((CFC.sqrt ρ)ᴴ * (CFC.sqrt η * U)).trace =
      (U * (CFC.sqrt ρ * CFC.sqrt η)).trace := by
    rw [(isHermitian_sqrt ρ).eq, ← Matrix.mul_assoc, trace_mul_comm]
  have hcross2 : ((CFC.sqrt η * U)ᴴ * CFC.sqrt ρ).trace =
      star ((U * (CFC.sqrt ρ * CFC.sqrt η)).trace) := by
    have hρs : (CFC.sqrt ρ).IsHermitian :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg ρ)).isHermitian
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      hρs.eq, Matrix.mul_assoc, trace_mul_comm ((CFC.sqrt η)ᴴ * CFC.sqrt ρ)]
  rw [hsq, conjTranspose_sub, mul_sub, sub_mul, sub_mul, trace_sub, trace_sub, trace_sub, h1, h2,
    hcross1, hcross2]
  simp only [map_sub, RCLike.one_re, RCLike.star_def, RCLike.conj_re]; ring

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_unitary [DecidableEq m] (A : Matrix m m 𝕜)
    {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) : ‖A * U‖ = ‖A‖ := by
  have hU_mul : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hsq : ‖A * U‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
      frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc A, hU_mul, mul_one,
      trace_mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For density matrices `ρ, η : Matrix m m 𝕜`, `uhlmannRootFidelity ρ η ≤ 1`. -/
theorem IsDensityMatrix.uhlmannRootFidelity_le_one {ρ η : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hη : η.IsDensityMatrix) : uhlmannRootFidelity ρ η ≤ 1 := by
  classical
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨U, hU, hU_psd⟩ := exists_unitary_mul_posSemidef (CFC.sqrt ρ * CFC.sqrt η)
  have hsq := frobenius_norm_sq_sqrt_sub_mul_unitary hρ hη hU
  rw [← hU_psd.traceNorm_eq_re_trace, traceNorm_unitary_mul ⟨U, hU⟩,
    ← uhlmannRootFidelity_def] at hsq
  linarith [sq_nonneg ‖CFC.sqrt ρ - CFC.sqrt η * U‖]

/-- For density matrices `ρ, η : Matrix m m 𝕜`, `uhlmannRootFidelity ρ η = 1` if and only if
`ρ = η`. -/
theorem IsDensityMatrix.uhlmannRootFidelity_eq_one_iff {ρ η : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hη : η.IsDensityMatrix) :
    uhlmannRootFidelity ρ η = 1 ↔ ρ = η := by
  classical
  refine ⟨fun hfid ↦ ?_, fun h ↦ h ▸ hρ.uhlmannRootFidelity_self⟩
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨U, hU, hU_psd⟩ := exists_unitary_mul_posSemidef (CFC.sqrt ρ * CFC.sqrt η)
  have hsq := frobenius_norm_sq_sqrt_sub_mul_unitary hρ hη hU
  rw [← hU_psd.traceNorm_eq_re_trace, traceNorm_unitary_mul ⟨U, hU⟩, ← uhlmannRootFidelity_def,
    hfid, sub_self, mul_zero] at hsq
  have hsub : CFC.sqrt ρ = CFC.sqrt η * U :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hU_mul : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  calc ρ = CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ := by
        rw [(isHermitian_sqrt ρ).eq, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
    _ = (CFC.sqrt η * U) * (CFC.sqrt η * U)ᴴ := by rw [hsub]
    _ = CFC.sqrt η * (U * Uᴴ) * CFC.sqrt η := by
        simp only [conjTranspose_mul, (isHermitian_sqrt η).eq, Matrix.mul_assoc]
    _ = η := by rw [hU_mul, mul_one, CFC.sqrt_mul_sqrt_self η hη.posSemidef.nonneg]

private lemma IsDensityMatrix.bures_triangle {ρ η ξ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hη : η.IsDensityMatrix) (hξ : ξ.IsDensityMatrix) :
    √(1 - uhlmannRootFidelity ρ ξ) ≤
      √(1 - uhlmannRootFidelity ρ η) + √(1 - uhlmannRootFidelity η ξ) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨U₁, hU₁, hU₁_psd⟩ := exists_unitary_mul_posSemidef (CFC.sqrt ρ * CFC.sqrt η)
  obtain ⟨U₂, hU₂, hU₂_psd⟩ := exists_unitary_mul_posSemidef (CFC.sqrt η * CFC.sqrt ξ)
  have hn₁ : ‖CFC.sqrt ρ - CFC.sqrt η * U₁‖ = √2 * √(1 - uhlmannRootFidelity ρ η) := by
    have hsq := frobenius_norm_sq_sqrt_sub_mul_unitary hρ hη hU₁
    rw [← hU₁_psd.traceNorm_eq_re_trace, traceNorm_unitary_mul ⟨U₁, hU₁⟩,
      ← uhlmannRootFidelity_def] at hsq
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (by positivity)]
  have hn₂ : ‖CFC.sqrt η * U₁ - CFC.sqrt ξ * (U₂ * U₁)‖ = √2 * √(1 - uhlmannRootFidelity η ξ) := by
    have hmul : CFC.sqrt η * U₁ - CFC.sqrt ξ * (U₂ * U₁) =
        (CFC.sqrt η - CFC.sqrt ξ * U₂) * U₁ := by rw [sub_mul, Matrix.mul_assoc]
    have hsq := frobenius_norm_sq_sqrt_sub_mul_unitary hη hξ hU₂
    rw [← hU₂_psd.traceNorm_eq_re_trace, traceNorm_unitary_mul ⟨U₂, hU₂⟩,
      ← uhlmannRootFidelity_def] at hsq
    rw [hmul, frobenius_norm_mul_unitary _ hU₁, ← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_mul (by positivity)]
  have hU₂₁ : U₂ * U₁ ∈ unitaryGroup m 𝕜 := Submonoid.mul_mem _ hU₂ hU₁
  have hlow : √2 * √(1 - uhlmannRootFidelity ρ ξ) ≤ ‖CFC.sqrt ρ - CFC.sqrt ξ * (U₂ * U₁)‖ := by
    have hsq := frobenius_norm_sq_sqrt_sub_mul_unitary hρ hξ hU₂₁
    have hle : RCLike.re ((U₂ * U₁) * (CFC.sqrt ρ * CFC.sqrt ξ)).trace ≤
        uhlmannRootFidelity ρ ξ := by
      simpa only [uhlmannRootFidelity_def] using re_trace_unitary_mul_le_traceNorm _ hU₂₁
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  have htri : ‖CFC.sqrt ρ - CFC.sqrt ξ * (U₂ * U₁)‖ ≤
      ‖CFC.sqrt ρ - CFC.sqrt η * U₁‖ + ‖CFC.sqrt η * U₁ - CFC.sqrt ξ * (U₂ * U₁)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hmul_le : √2 * √(1 - uhlmannRootFidelity ρ ξ) ≤
      √2 * (√(1 - uhlmannRootFidelity ρ η) + √(1 - uhlmannRootFidelity η ξ)) := by linarith
  exact le_of_mul_le_mul_left hmul_le (Real.sqrt_pos.mpr (by norm_num))

end BlockAndFrobenius

end QuantumFidelity

/-! ### Section 4: Generalized Fidelity and Purified Block Extension -/

section GeneralizedFidelity

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]

/-- **Generalized fidelity** `F_*(τ, σ) = F(τ, σ) + √((1 - re Tr τ)(1 - re Tr σ))` for
sub-normalized quantum states `τ, σ : Matrix m m 𝕜`. -/
def generalizedFidelity (τ σ : Matrix m m 𝕜) : ℝ :=
  uhlmannRootFidelity τ σ + √((1 - RCLike.re τ.trace) * (1 - RCLike.re σ.trace))

/-- Definitional expansion of `Matrix.generalizedFidelity`. -/
theorem generalizedFidelity_def (τ σ : Matrix m m 𝕜) :
    generalizedFidelity τ σ =
      uhlmannRootFidelity τ σ + √((1 - RCLike.re τ.trace) * (1 - RCLike.re σ.trace)) := by
  rw [generalizedFidelity]

/-- Generalized fidelity is symmetric in its two arguments. -/
theorem generalizedFidelity_comm (τ σ : Matrix m m 𝕜) :
    generalizedFidelity τ σ = generalizedFidelity σ τ := by
  rw [generalizedFidelity_def, generalizedFidelity_def, uhlmannRootFidelity_comm, mul_comm]

/-- Generalized fidelity is always nonnegative. -/
theorem generalizedFidelity_nonneg (τ σ : Matrix m m 𝕜) : 0 ≤ generalizedFidelity τ σ := by
  rw [generalizedFidelity_def]
  exact add_nonneg (uhlmannRootFidelity_nonneg τ σ) (Real.sqrt_nonneg _)

/-- Generalized fidelity reduces to `uhlmannRootFidelity` whenever the first argument has unit real
trace. -/
theorem generalizedFidelity_eq_uhlmannRootFidelity_of_re_trace_left {τ σ : Matrix m m 𝕜}
    (hτ : RCLike.re τ.trace = 1) : generalizedFidelity τ σ = uhlmannRootFidelity τ σ := by
  simp [generalizedFidelity_def, hτ]

/-- Generalized fidelity reduces to `uhlmannRootFidelity` whenever the second argument has unit real
trace. -/
theorem generalizedFidelity_eq_uhlmannRootFidelity_of_re_trace_right {τ σ : Matrix m m 𝕜}
    (hσ : RCLike.re σ.trace = 1) : generalizedFidelity τ σ = uhlmannRootFidelity τ σ := by
  simp [generalizedFidelity_def, hσ]

/-- When `τ` is a density matrix, `generalizedFidelity τ σ = uhlmannRootFidelity τ σ`. -/
theorem IsDensityMatrix.generalizedFidelity_eq_uhlmannRootFidelity_left {τ : Matrix m m 𝕜}
    (hτ : τ.IsDensityMatrix) (σ : Matrix m m 𝕜) :
    generalizedFidelity τ σ = uhlmannRootFidelity τ σ :=
  generalizedFidelity_eq_uhlmannRootFidelity_of_re_trace_left hτ.re_trace

/-- When `σ` is a density matrix, `generalizedFidelity τ σ = uhlmannRootFidelity τ σ`. -/
theorem IsDensityMatrix.generalizedFidelity_eq_uhlmannRootFidelity_right (τ : Matrix m m 𝕜)
    {σ : Matrix m m 𝕜} (hσ : σ.IsDensityMatrix) :
    generalizedFidelity τ σ = uhlmannRootFidelity τ σ :=
  generalizedFidelity_eq_uhlmannRootFidelity_of_re_trace_right hσ.re_trace

/-- Classical sink-register completion `τ ⊕ (1 - re Tr τ)` of a sub-normalized state `τ` into a
normalized `(m ⊕ Unit) × (m ⊕ Unit)` block matrix. -/
def purifiedBlock (τ : Matrix m m 𝕜) : Matrix (m ⊕ Unit) (m ⊕ Unit) 𝕜 :=
  fromBlocks τ 0 0 (Matrix.of fun _ _ ↦ ((1 - RCLike.re τ.trace : ℝ) : 𝕜))

/-- Definitional expansion of `Matrix.purifiedBlock`. -/
theorem purifiedBlock_def (τ : Matrix m m 𝕜) :
    purifiedBlock τ =
      fromBlocks τ 0 0 (Matrix.of fun _ _ ↦ ((1 - RCLike.re τ.trace : ℝ) : 𝕜)) := by
  rw [purifiedBlock]

private lemma unit_of_eq_diagonal (c : 𝕜) :
    (Matrix.of fun _ _ : Unit ↦ c) = diagonal fun _ : Unit ↦ c := by ext ⟨⟩ ⟨⟩; rfl

/-- For any sub-normalized state `τ`, `purifiedBlock τ` is a normalized density matrix on
`m ⊕ Unit`. -/
theorem IsSubnormalizedState.isDensityMatrix_purifiedBlock {τ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) : (purifiedBlock τ).IsDensityMatrix := by
  have hD : (Matrix.of fun _ _ : Unit ↦ ((1 - RCLike.re τ.trace : ℝ) : 𝕜)).PosSemidef := by
    rw [unit_of_eq_diagonal]
    exact PosSemidef.diagonal fun _ ↦ RCLike.ofReal_nonneg.mpr hτ.one_sub_re_trace_nonneg
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hτ.posSemidef.fromBlocks_zero hD, ?_⟩
  rw [purifiedBlock_def, trace_fromBlocks_eq, hτ.posSemidef.trace_eq_ofReal_re]
  simp [Matrix.trace]

/-- The purified block embedding `purifiedBlock` is injective. -/
theorem purifiedBlock_inj : Function.Injective (purifiedBlock (𝕜 := 𝕜) (m := m)) := by
  intro τ₁ τ₂ h
  rw [purifiedBlock_def, purifiedBlock_def] at h
  ext i j
  exact congr_fun₂ h (Sum.inl i) (Sum.inl j)

/-- **Block-extension reduction**: for sub-normalized states `τ, σ`, Uhlmann root fidelity on
`purifiedBlock τ` and `purifiedBlock σ` equals `generalizedFidelity τ σ`. -/
theorem IsSubnormalizedState.uhlmannRootFidelity_purifiedBlock {τ σ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) (hσ : σ.IsSubnormalizedState) :
    uhlmannRootFidelity (purifiedBlock τ) (purifiedBlock σ) = generalizedFidelity τ σ := by
  classical
  have hsqrt_unit (a : ℝ) (ha : 0 ≤ a) :
      CFC.sqrt (Matrix.of fun _ _ : Unit ↦ (a : 𝕜)) =
        Matrix.of fun _ _ : Unit ↦ ((√a : ℝ) : 𝕜) := by
    have hS : (Matrix.of fun _ _ : Unit ↦ ((√a : ℝ) : 𝕜)).PosSemidef := by
      rw [unit_of_eq_diagonal]
      exact PosSemidef.diagonal fun _ ↦ RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg a)
    refine CFC.sqrt_unique ?_ hS.nonneg
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt ha]
  let u := 1 - RCLike.re τ.trace
  let v := 1 - RCLike.re σ.trace
  let Dτ : Matrix Unit Unit 𝕜 := Matrix.of fun _ _ ↦ (u : 𝕜)
  let Dσ : Matrix Unit Unit 𝕜 := Matrix.of fun _ _ ↦ (v : 𝕜)
  have hDτ : Dτ.PosSemidef := by
    change (Matrix.of fun _ _ : Unit ↦ (u : 𝕜)).PosSemidef
    rw [unit_of_eq_diagonal]
    exact PosSemidef.diagonal fun _ ↦ RCLike.ofReal_nonneg.mpr hτ.one_sub_re_trace_nonneg
  have hDσ : Dσ.PosSemidef := by
    change (Matrix.of fun _ _ : Unit ↦ (v : 𝕜)).PosSemidef
    rw [unit_of_eq_diagonal]
    exact PosSemidef.diagonal fun _ ↦ RCLike.ofReal_nonneg.mpr hσ.one_sub_re_trace_nonneg
  have hprod : (Matrix.of fun _ _ : Unit ↦ ((√u : ℝ) : 𝕜)) *
      (Matrix.of fun _ _ : Unit ↦ ((√v : ℝ) : 𝕜)) =
        Matrix.of fun _ _ : Unit ↦ ((√(u * v) : ℝ) : 𝕜) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, ← RCLike.ofReal_mul]
    rw [Real.sqrt_mul hτ.one_sub_re_trace_nonneg]
  have hprod_psd : (Matrix.of fun _ _ : Unit ↦ ((√(u * v) : ℝ) : 𝕜)).PosSemidef := by
    rw [unit_of_eq_diagonal]
    exact PosSemidef.diagonal fun _ ↦ RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)
  rw [purifiedBlock_def, purifiedBlock_def]
  change (CFC.sqrt (fromBlocks τ 0 0 Dτ) * CFC.sqrt (fromBlocks σ 0 0 Dσ)).traceNorm = _
  rw [show CFC.sqrt (fromBlocks τ 0 0 Dτ) = fromBlocks (CFC.sqrt τ) 0 0 (CFC.sqrt Dτ) from
      hτ.posSemidef.sqrt_fromBlocks_zero hDτ,
    show CFC.sqrt (fromBlocks σ 0 0 Dσ) = fromBlocks (CFC.sqrt σ) 0 0 (CFC.sqrt Dσ) from
      hσ.posSemidef.sqrt_fromBlocks_zero hDσ,
    hsqrt_unit u hτ.one_sub_re_trace_nonneg, hsqrt_unit v hσ.one_sub_re_trace_nonneg,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hprod, traceNorm_fromBlocks_zero, hprod_psd.traceNorm_eq_re_trace, generalizedFidelity_def]
  change _ = (CFC.sqrt τ * CFC.sqrt σ).traceNorm + √(u * v)
  simp [Matrix.trace, u, v]

/-- For any sub-normalized state `τ`, `generalizedFidelity τ τ = 1`. -/
theorem IsSubnormalizedState.generalizedFidelity_self {τ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) : generalizedFidelity τ τ = 1 := by
  rw [← hτ.uhlmannRootFidelity_purifiedBlock hτ,
    hτ.isDensityMatrix_purifiedBlock.uhlmannRootFidelity_self]

/-- For sub-normalized states `τ, σ`, `generalizedFidelity τ σ ≤ 1`. -/
theorem IsSubnormalizedState.generalizedFidelity_le_one {τ σ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) (hσ : σ.IsSubnormalizedState) :
    generalizedFidelity τ σ ≤ 1 := by
  rw [← hτ.uhlmannRootFidelity_purifiedBlock hσ]
  exact hτ.isDensityMatrix_purifiedBlock.uhlmannRootFidelity_le_one hσ.isDensityMatrix_purifiedBlock

/-- For sub-normalized states `τ, σ`, `generalizedFidelity τ σ = 1` if and only if `τ = σ`. -/
theorem IsSubnormalizedState.generalizedFidelity_eq_one_iff {τ σ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) (hσ : σ.IsSubnormalizedState) :
    generalizedFidelity τ σ = 1 ↔ τ = σ := by
  rw [← hτ.uhlmannRootFidelity_purifiedBlock hσ,
    hτ.isDensityMatrix_purifiedBlock.uhlmannRootFidelity_eq_one_iff
      hσ.isDensityMatrix_purifiedBlock, purifiedBlock_inj.eq_iff]

/-- Generalized fidelity of positive semidefinite matrices is invariant under isometric conjugation
`W * · * Wᴴ` (`Wᴴ * W = 1`). -/
theorem generalizedFidelity_conj_of_conjTranspose_mul_self [DecidableEq m] [Fintype n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) {τ σ : Matrix m m 𝕜}
    (hτ : τ.PosSemidef) (hσ : σ.PosSemidef) :
    generalizedFidelity (W * τ * Wᴴ) (W * σ * Wᴴ) = generalizedFidelity τ σ := by
  classical
  rw [generalizedFidelity_def, generalizedFidelity_def,
    uhlmannRootFidelity_conj_of_conjTranspose_mul_self hW hτ hσ,
    trace_conj_of_conjTranspose_mul_self hW, trace_conj_of_conjTranspose_mul_self hW]

/-- Generalized fidelity of positive semidefinite matrices is invariant under unitary conjugation
`U * · * Uᴴ` (`U ∈ unitaryGroup m 𝕜`). -/
theorem generalizedFidelity_conj_unitary [DecidableEq m] {U : Matrix m m 𝕜}
    (hU : U ∈ unitaryGroup m 𝕜) {τ σ : Matrix m m 𝕜}
    (hτ : τ.PosSemidef) (hσ : σ.PosSemidef) :
    generalizedFidelity (U * τ * Uᴴ) (U * σ * Uᴴ) = generalizedFidelity τ σ :=
  generalizedFidelity_conj_of_conjTranspose_mul_self
    (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU) hτ hσ

/-- **Joint concavity of generalized fidelity** on sub-normalized quantum states: for `0 ≤ q ≤ 1`,
`q * generalizedFidelity τ₁ σ₁ + (1 - q) * generalizedFidelity τ₂ σ₂ ≤
  generalizedFidelity (q • τ₁ + (1 - q) • τ₂) (q • σ₁ + (1 - q) • σ₂)`. -/
theorem IsSubnormalizedState.generalizedFidelity_concave {τ₁ τ₂ σ₁ σ₂ : Matrix m m 𝕜}
    (hτ₁ : τ₁.IsSubnormalizedState) (hτ₂ : τ₂.IsSubnormalizedState)
    (hσ₁ : σ₁.IsSubnormalizedState) (hσ₂ : σ₂.IsSubnormalizedState)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * generalizedFidelity τ₁ σ₁ + (1 - q) * generalizedFidelity τ₂ σ₂ ≤
      generalizedFidelity (q • τ₁ + (1 - q) • τ₂) (q • σ₁ + (1 - q) • σ₂) := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have haff (A₁ A₂ : Matrix m m 𝕜) :
      purifiedBlock (q • A₁ + (1 - q) • A₂) =
        q • purifiedBlock A₁ + (1 - q) • purifiedBlock A₂ := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp [purifiedBlock_def]
    · simp [purifiedBlock_def]
    · simp [purifiedBlock_def]
    · simp only [purifiedBlock_def, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, trace_add, trace_smul, map_add, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul]
      push_cast
      ring
  have hτ_mix : (q • τ₁ + (1 - q) • τ₂).IsSubnormalizedState :=
    convex_setOf_isSubnormalizedState hτ₁ hτ₂ hq0 h1q (add_sub_cancel q 1)
  have hσ_mix : (q • σ₁ + (1 - q) • σ₂).IsSubnormalizedState :=
    convex_setOf_isSubnormalizedState hσ₁ hσ₂ hq0 h1q (add_sub_cancel q 1)
  rw [← hτ₁.uhlmannRootFidelity_purifiedBlock hσ₁, ← hτ₂.uhlmannRootFidelity_purifiedBlock hσ₂,
    ← hτ_mix.uhlmannRootFidelity_purifiedBlock hσ_mix, haff τ₁ τ₂, haff σ₁ σ₂]
  exact uhlmannRootFidelity_concave hτ₁.isDensityMatrix_purifiedBlock.posSemidef
    hτ₂.isDensityMatrix_purifiedBlock.posSemidef hσ₁.isDensityMatrix_purifiedBlock.posSemidef
    hσ₂.isDensityMatrix_purifiedBlock.posSemidef hq0 h1q

private def cptniLift [Fintype n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) ℂ →ₗ[ℂ] Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ where
  toFun M :=
    let A := M.submatrix Sum.inl Sum.inl
    let D := M.submatrix Sum.inr Sum.inr
    fromBlocks (Φ A) 0 0 (D + Matrix.of fun _ _ ↦ A.trace - (Φ A).trace)
  map_add' M₁ M₂ := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · change Φ ((M₁ + M₂).submatrix Sum.inl Sum.inl) i j =
          Φ (M₁.submatrix Sum.inl Sum.inl) i j + Φ (M₂.submatrix Sum.inl Sum.inl) i j
      have hsub : (M₁ + M₂).submatrix Sum.inl Sum.inl =
          M₁.submatrix Sum.inl Sum.inl + M₂.submatrix Sum.inl Sum.inl := rfl
      rw [hsub, map_add, Matrix.add_apply]
    · simp
    · simp
    · simp only [fromBlocks_apply₂₂, Matrix.add_apply, submatrix_apply, Matrix.of_apply]
      have hsub : (M₁ + M₂).submatrix Sum.inl Sum.inl =
          M₁.submatrix Sum.inl Sum.inl + M₂.submatrix Sum.inl Sum.inl := rfl
      rw [hsub, map_add, trace_add, trace_add]; ring
  map_smul' c M := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · change Φ ((c • M).submatrix Sum.inl Sum.inl) i j =
          c * Φ (M.submatrix Sum.inl Sum.inl) i j
      have hsub : (c • M).submatrix Sum.inl Sum.inl = c • M.submatrix Sum.inl Sum.inl := rfl
      rw [hsub, map_smul, Matrix.smul_apply, smul_eq_mul]
    · simp
    · simp
    · simp only [fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, submatrix_apply,
        Matrix.of_apply, RingHom.id_apply, smul_eq_mul]
      have hsub : (c • M).submatrix Sum.inl Sum.inl = c • M.submatrix Sum.inl Sum.inl := rfl
      rw [hsub, map_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma isQuantumChannel_cptniLift [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCPTNIMap Φ) :
    IsQuantumChannel (cptniLift Φ) := by
  classical
  let Δ : Matrix m m ℂ := 1 - adjointMap Φ 1
  have hΔ_trace (A : Matrix m m ℂ) : (Δ * A).trace = A.trace - (Φ A).trace := by
    rw [sub_mul, one_mul, trace_sub, trace_mul_adjointMap_eq, one_mul]
  have hΔ_psd : Δ.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨PosSemidef.one.isHermitian.sub (hΦ.isPositiveMap.adjointMap PosSemidef.one).isHermitian,
      fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ Δ *ᵥ x = (Δ * vecMulVec x (star x)).trace := by
      simp only [dotProduct, Matrix.mulVec, trace, diag_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    let V : Matrix m m ℂ := vecMulVec x (star x)
    have hV : V.PosSemidef := posSemidef_vecMulVec_self_star x
    rw [hquad, hΔ_trace, hV.trace_eq_ofReal_re, (hΦ.isPositiveMap hV).trace_eq_ofReal_re]
    change (0 : ℂ) ≤ ((RCLike.re V.trace : ℝ) : ℂ) - ((RCLike.re (Φ V).trace : ℝ) : ℂ)
    rw [← Complex.ofReal_sub]
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hΦ.isTraceNonIncreasingMap hV))
  refine ⟨fun k X hX ↦ ?_, fun M ↦ ?_⟩
  · let S : Matrix m m ℂ := CFC.sqrt Δ
    let X₁₁ : Matrix (Fin k × m) (Fin k × m) ℂ :=
      X.submatrix (fun p ↦ (p.1, Sum.inl p.2)) (fun p ↦ (p.1, Sum.inl p.2))
    let X₂₂ : Matrix (Fin k) (Fin k) ℂ := X.submatrix (·, Sum.inr ()) (·, Sum.inr ())
    let W : m → Matrix (Fin k) (Fin k × m) ℂ := fun r ↦
      Matrix.of fun a p ↦ if a = p.1 then S r p.2 else 0
    let Y₁₁ : Matrix (Fin k × n) (Fin k × n) ℂ := idTensorMap (Fin k) Φ X₁₁
    let Y₂₂ : Matrix (Fin k) (Fin k) ℂ := X₂₂ + ∑ r : m, W r * X₁₁ * (W r)ᴴ
    have hX₁₁ : X₁₁.PosSemidef := hX.submatrix _
    have hY₁₁ : Y₁₁.PosSemidef := hΦ.isCompletelyPositiveMap k hX₁₁
    have hY₂₂ : Y₂₂.PosSemidef := (hX.submatrix _).add
      (posSemidef_sum _ fun r _ ↦ hX₁₁.mul_mul_conjTranspose_same (W r))
    let e : Fin k × (n ⊕ Unit) ≃ (Fin k × n) ⊕ Fin k :=
      { toFun := fun ⟨a, s⟩ ↦ match s with | Sum.inl i => Sum.inl (a, i) | Sum.inr () => Sum.inr a
        invFun := Sum.elim (fun ⟨a, i⟩ ↦ (a, Sum.inl i)) (fun a ↦ (a, Sum.inr ()))
        left_inv := fun ⟨a, s⟩ ↦ by cases s <;> rfl
        right_inv := fun x ↦ by rcases x with ⟨a, i⟩ | a <;> rfl }
    have hsum_W (a b : Fin k) :
        (∑ r : m, W r * X₁₁ * (W r)ᴴ) a b = (Δ * X₁₁.submatrix (a, ·) (b, ·)).trace := by
      have hterm (r : m) :
          (W r * X₁₁ * (W r)ᴴ) a b = (S * X₁₁.submatrix (a, ·) (b, ·) * S) r r := by
        have hleft (c : Fin k) (q : m) :
            (W r * X₁₁) a (c, q) = ∑ p : m, S r p * X₁₁ (a, p) (c, q) := by
          simp only [W, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
          rw [Finset.sum_eq_single a]
          · simp
          · intro d _ hda; simp [hda.symm]
          · simp
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, hleft, conjTranspose_apply, W,
          Matrix.of_apply, submatrix_apply]
        rw [Finset.sum_eq_single b]
        · have hS_herm : (CFC.sqrt Δ).IsHermitian := isHermitian_sqrt Δ
          simp only [↓reduceIte, Finset.sum_mul, mul_assoc]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [show star (S r c) = S c r from by simpa [S] using hS_herm.apply c r]
        · intro d _ hdb; simp [hdb.symm]
        · simp
      rw [Matrix.sum_apply]; simp_rw [hterm]
      change (S * X₁₁.submatrix (a, ·) (b, ·) * S).trace = _
      rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self Δ hΔ_psd.nonneg]
    have hblk : idTensorMap (Fin k) (cptniLift Φ) X = (fromBlocks Y₁₁ 0 0 Y₂₂).submatrix e e := by
      ext ⟨a, s⟩ ⟨b, t⟩
      cases s with
      | inl i => cases t with | inl j => rfl | inr u => cases u; rfl
      | inr u =>
        cases u
        cases t with
        | inl j => rfl
        | inr v =>
          cases v
          have hlhs : idTensorMap (Fin k) (cptniLift Φ) X (a, Sum.inr ()) (b, Sum.inr ()) =
              X (a, Sum.inr ()) (b, Sum.inr ()) +
                ((X.submatrix (a, ·) (b, ·)).submatrix Sum.inl Sum.inl).trace -
                (Φ ((X.submatrix (a, ·) (b, ·)).submatrix Sum.inl Sum.inl)).trace := by
            simp only [idTensorMap_apply, cptniLift, LinearMap.coe_mk, AddHom.coe_mk,
              fromBlocks_apply₂₂, Matrix.add_apply, Matrix.of_apply, add_sub_assoc]
            rfl
          have hrhs : (fromBlocks Y₁₁ 0 0 Y₂₂).submatrix e e (a, Sum.inr ()) (b, Sum.inr ()) =
              X₂₂ a b + (∑ r : m, W r * X₁₁ * (W r)ᴴ) a b := rfl
          have heq : (X.submatrix (a, ·) (b, ·)).submatrix Sum.inl Sum.inl =
              X₁₁.submatrix (a, ·) (b, ·) := rfl
          rw [hlhs, hrhs, hsum_W a b, hΔ_trace, ← heq]
          dsimp only [X₂₂]
          rw [submatrix_apply]; ring
    rw [hblk]
    exact (hY₁₁.fromBlocks_zero hY₂₂).submatrix e
  · simp only [cptniLift, LinearMap.coe_mk, AddHom.coe_mk, trace_fromBlocks_eq]
    have hM_tr : M.trace = (M.submatrix Sum.inl Sum.inl).trace +
        (M.submatrix Sum.inr Sum.inr).trace := by
      simp [Matrix.trace, Fintype.sum_sum_type]
    rw [hM_tr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.of_apply,
      Fintype.sum_unique]
    ring

/-- **Data Processing Inequality for generalized fidelity**: every CPTNI map `Φ` satisfies
`generalizedFidelity τ σ ≤ generalizedFidelity (Φ τ) (Φ σ)` for sub-normalized states `τ, σ`. -/
theorem IsCPTNIMap.generalizedFidelity_le [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCPTNIMap Φ) {τ σ : Matrix m m ℂ}
    (hτ : τ.IsSubnormalizedState) (hσ : σ.IsSubnormalizedState) :
    generalizedFidelity τ σ ≤ generalizedFidelity (Φ τ) (Φ σ) := by
  have hlift (η : Matrix m m ℂ) (hη : η.IsSubnormalizedState) :
      cptniLift Φ (purifiedBlock η) = purifiedBlock (Φ η) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · rfl
    · rfl
    · rfl
    · have hlhs : cptniLift Φ (purifiedBlock η) (Sum.inr ()) (Sum.inr ()) =
          ((1 - RCLike.re η.trace : ℝ) : ℂ) + (η.trace - (Φ η).trace) := by
        simp only [cptniLift, LinearMap.coe_mk, AddHom.coe_mk, purifiedBlock_def,
          fromBlocks_apply₂₂, Matrix.add_apply, Matrix.of_apply]
        congr 2
      have hrhs : purifiedBlock (Φ η) (Sum.inr ()) (Sum.inr ()) =
          ((1 - RCLike.re (Φ η).trace : ℝ) : ℂ) := rfl
      rw [hlhs, hrhs, hη.posSemidef.trace_eq_ofReal_re,
        (hΦ.isPositiveMap hη.posSemidef).trace_eq_ofReal_re]
      change ((1 - RCLike.re η.trace : ℝ) : ℂ) +
          (((RCLike.re η.trace : ℝ) : ℂ) - ((RCLike.re (Φ η).trace : ℝ) : ℂ)) =
        ((1 - RCLike.re (Φ η).trace : ℝ) : ℂ)
      push_cast; ring
  rw [← hτ.uhlmannRootFidelity_purifiedBlock hσ,
    ← (hΦ.isSubnormalizedState hτ).uhlmannRootFidelity_purifiedBlock (hΦ.isSubnormalizedState hσ),
    ← hlift τ hτ, ← hlift σ hσ]
  exact (isQuantumChannel_cptniLift hΦ).uhlmannRootFidelity_le
    hτ.isDensityMatrix_purifiedBlock.posSemidef hσ.isDensityMatrix_purifiedBlock.posSemidef

/-- Projective post-selection lower bound: for an orthogonal projection `P` (`Pᴴ = P` and
`P * P = P`) and density matrices `ρ, σ`, `uhlmannRootFidelity ρ σ ≤ generalizedFidelity (P * ρ * P)
(P * σ * P)`. -/
theorem uhlmannRootFidelity_le_generalizedFidelity_proj_conj {P ρ σ : Matrix m m ℂ}
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    uhlmannRootFidelity ρ σ ≤ generalizedFidelity (P * ρ * P) (P * σ * P) := by
  have h1 := (isCPTNIMap_unitaryChannel_of_proj hP_herm hP_idem).generalizedFidelity_le
    hρ.isSubnormalizedState hσ.isSubnormalizedState
  simpa only [hρ.generalizedFidelity_eq_uhlmannRootFidelity_left σ, unitaryChannel_apply,
    hP_herm.eq] using h1

private lemma PosSemidef.uhlmannRootFidelity_le_sqrt_re_trace_mul {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannRootFidelity ρ σ ≤ √(RCLike.re ρ.trace * RCLike.re σ.trace) := by
  classical
  have hρ_nn : 0 ≤ RCLike.re ρ.trace := (RCLike.nonneg_iff.mp hρ.trace_nonneg).1
  have hσ_nn : 0 ≤ RCLike.re σ.trace := (RCLike.nonneg_iff.mp hσ.trace_nonneg).1
  rcases hρ_nn.eq_or_lt with h0 | hρ_pos
  · rw [hρ.re_trace_eq_zero_iff.mp h0.symm, uhlmannRootFidelity_zero_left]; exact Real.sqrt_nonneg _
  · rcases hσ_nn.eq_or_lt with h0 | hσ_pos
    · rw [hσ.re_trace_eq_zero_iff.mp h0.symm, uhlmannRootFidelity_zero_right]
      exact Real.sqrt_nonneg _
    · let t := RCLike.re ρ.trace; let s := RCLike.re σ.trace
      let ρ' : Matrix m m 𝕜 := t⁻¹ • ρ; let σ' : Matrix m m 𝕜 := s⁻¹ • σ
      have hρ'_dm : ρ'.IsDensityMatrix := by
        rw [Matrix.isDensityMatrix_iff]
        refine ⟨hρ.smul (inv_nonneg.mpr hρ_pos.le), ?_⟩
        rw [trace_smul, hρ.trace_eq_ofReal_re, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hρ_pos.ne', RCLike.ofReal_one]
      have hσ'_dm : σ'.IsDensityMatrix := by
        rw [Matrix.isDensityMatrix_iff]
        refine ⟨hσ.smul (inv_nonneg.mpr hσ_pos.le), ?_⟩
        rw [trace_smul, hσ.trace_eq_ofReal_re, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hσ_pos.ne', RCLike.ofReal_one]
      have hsqrt_scale (c : ℝ) (hc : 0 ≤ c) (A : Matrix m m 𝕜) (hA : A.PosSemidef) :
          CFC.sqrt (c • A) = √c • CFC.sqrt A := by
        refine CFC.sqrt_unique ?_
          ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).smul (Real.sqrt_nonneg c)).nonneg
        rw [smul_mul_smul_comm, Real.mul_self_sqrt hc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
      have hfid_scale : uhlmannRootFidelity ρ σ = √(t * s) * uhlmannRootFidelity ρ' σ' := by
        have hρ_eq : ρ = t • ρ' := by rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
        have hσ_eq : σ = s • σ' := by rw [smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
        conv_lhs => rw [hρ_eq, hσ_eq]
        change (CFC.sqrt (t • ρ') * CFC.sqrt (s • σ')).traceNorm =
          √(t * s) * (CFC.sqrt ρ' * CFC.sqrt σ').traceNorm
        rw [hsqrt_scale t hρ_pos.le ρ' hρ'_dm.posSemidef,
          hsqrt_scale s hσ_pos.le σ' hσ'_dm.posSemidef, smul_mul_smul_comm,
          ← Real.sqrt_mul hρ_pos.le]
        have hsmul : √(t * s) • (CFC.sqrt ρ' * CFC.sqrt σ') =
            ((√(t * s) : ℝ) : 𝕜) • (CFC.sqrt ρ' * CFC.sqrt σ') := by
          ext i j; simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
        rw [hsmul, traceNorm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hfid_scale]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hρ'_dm.uhlmannRootFidelity_le_one hσ'_dm)

/-- **Super-multiplicativity of generalized fidelity under Kronecker products**: for sub-normalized
states `τ₁, σ₁ : Matrix m m 𝕜` and `τ₂, σ₂ : Matrix n n 𝕜`,
`generalizedFidelity τ₁ σ₁ * generalizedFidelity τ₂ σ₂ ≤ generalizedFidelity (τ₁ ⊗ₖ τ₂) (σ₁ ⊗ₖ σ₂)`.
-/
theorem IsSubnormalizedState.generalizedFidelity_mul_le_kronecker [Fintype n]
    {τ₁ σ₁ : Matrix m m 𝕜} {τ₂ σ₂ : Matrix n n 𝕜}
    (hτ₁ : τ₁.IsSubnormalizedState) (hσ₁ : σ₁.IsSubnormalizedState)
    (hτ₂ : τ₂.IsSubnormalizedState) (hσ₂ : σ₂.IsSubnormalizedState) :
    generalizedFidelity τ₁ σ₁ * generalizedFidelity τ₂ σ₂ ≤
      generalizedFidelity (τ₁ ⊗ₖ τ₂) (σ₁ ⊗ₖ σ₂) := by
  let t₁ := RCLike.re τ₁.trace; let s₁ := RCLike.re σ₁.trace
  let t₂ := RCLike.re τ₂.trace; let s₂ := RCLike.re σ₂.trace
  have ht₁ := hτ₁.re_trace_nonneg; have hs₁ := hσ₁.re_trace_nonneg
  have ht₂ := hτ₂.re_trace_nonneg; have hs₂ := hσ₂.re_trace_nonneg
  have hu₁ := hτ₁.one_sub_re_trace_nonneg; have hv₁ := hσ₁.one_sub_re_trace_nonneg
  have hu₂ := hτ₂.one_sub_re_trace_nonneg; have hv₂ := hσ₂.one_sub_re_trace_nonneg
  have hf₁ := hτ₁.posSemidef.uhlmannRootFidelity_le_sqrt_re_trace_mul hσ₁.posSemidef
  have hf₂ := hτ₂.posSemidef.uhlmannRootFidelity_le_sqrt_re_trace_mul hσ₂.posSemidef
  have htr_τ : RCLike.re (τ₁ ⊗ₖ τ₂).trace = t₁ * t₂ := by
    rw [trace_kronecker, hτ₁.posSemidef.trace_eq_ofReal_re, hτ₂.posSemidef.trace_eq_ofReal_re,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have htr_σ : RCLike.re (σ₁ ⊗ₖ σ₂).trace = s₁ * s₂ := by
    rw [trace_kronecker, hσ₁.posSemidef.trace_eq_ofReal_re, hσ₂.posSemidef.trace_eq_ofReal_re,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  let a₁ := √(t₁ * (1 - t₂)); let a₂ := √((1 - t₁) * t₂); let a₃ := √((1 - t₁) * (1 - t₂))
  let b₁ := √(s₁ * (1 - s₂)); let b₂ := √((1 - s₁) * s₂); let b₃ := √((1 - s₁) * (1 - s₂))
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1 - t₁ * t₂ := by
    rw [Real.sq_sqrt (mul_nonneg ht₁ hu₂), Real.sq_sqrt (mul_nonneg hu₁ ht₂),
      Real.sq_sqrt (mul_nonneg hu₁ hu₂)]; ring
  have hb_sq : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 1 - s₁ * s₂ := by
    rw [Real.sq_sqrt (mul_nonneg hs₁ hv₂), Real.sq_sqrt (mul_nonneg hv₁ hs₂),
      Real.sq_sqrt (mul_nonneg hv₁ hv₂)]; ring
  have hcs : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ ≤ √((1 - t₁ * t₂) * (1 - s₁ * s₂)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← ha_sq, ← hb_sq]
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
      sq_nonneg (a₂ * b₃ - a₃ * b₂)]
  have ht1_eq : √(t₁ * s₁) * √((1 - t₂) * (1 - s₂)) = a₁ * b₁ := by
    dsimp only [a₁, b₁]
    rw [← Real.sqrt_mul (mul_nonneg ht₁ hs₁), ← Real.sqrt_mul (mul_nonneg ht₁ hu₂) (s₁ * (1 - s₂))]
    exact congrArg Real.sqrt (by ring)
  have ht2_eq : √((1 - t₁) * (1 - s₁)) * √(t₂ * s₂) = a₂ * b₂ := by
    dsimp only [a₂, b₂]
    rw [← Real.sqrt_mul (mul_nonneg hu₁ hv₁), ← Real.sqrt_mul (mul_nonneg hu₁ ht₂) ((1 - s₁) * s₂)]
    exact congrArg Real.sqrt (by ring)
  have ht3_eq : √((1 - t₁) * (1 - s₁)) * √((1 - t₂) * (1 - s₂)) = a₃ * b₃ := by
    dsimp only [a₃, b₃]
    rw [← Real.sqrt_mul (mul_nonneg hu₁ hv₁),
      ← Real.sqrt_mul (mul_nonneg hu₁ hu₂) ((1 - s₁) * (1 - s₂))]
    exact congrArg Real.sqrt (by ring)
  rw [generalizedFidelity_def, generalizedFidelity_def, generalizedFidelity_def,
    uhlmannRootFidelity_kronecker hτ₁.posSemidef hσ₁.posSemidef hτ₂.posSemidef hσ₂.posSemidef,
    htr_τ, htr_σ]
  have h1 : uhlmannRootFidelity τ₁ σ₁ * √((1 - t₂) * (1 - s₂)) ≤ a₁ * b₁ := by
    rw [← ht1_eq]; exact mul_le_mul_of_nonneg_right hf₁ (Real.sqrt_nonneg _)
  have h2 : √((1 - t₁) * (1 - s₁)) * uhlmannRootFidelity τ₂ σ₂ ≤ a₂ * b₂ := by
    rw [← ht2_eq]; exact mul_le_mul_of_nonneg_left hf₂ (Real.sqrt_nonneg _)
  have hprod : (uhlmannRootFidelity τ₁ σ₁ + √((1 - t₁) * (1 - s₁))) *
      (uhlmannRootFidelity τ₂ σ₂ + √((1 - t₂) * (1 - s₂))) =
      uhlmannRootFidelity τ₁ σ₁ * uhlmannRootFidelity τ₂ σ₂ +
        uhlmannRootFidelity τ₁ σ₁ * √((1 - t₂) * (1 - s₂)) +
        √((1 - t₁) * (1 - s₁)) * uhlmannRootFidelity τ₂ σ₂ +
        √((1 - t₁) * (1 - s₁)) * √((1 - t₂) * (1 - s₂)) := by ring
  linarith [hprod, ht3_eq]

end GeneralizedFidelity

/-! ### Section 5: Purified Distance and Non-Degenerate `Fin 2` Witness -/

section PurifiedDistAndWitness

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- **Purified distance** `P(τ, σ) = √(1 - F_*(τ, σ))` on sub-normalized quantum states. -/
def purifiedDist (τ σ : Matrix m m 𝕜) : ℝ := √(1 - generalizedFidelity τ σ)

/-- Definitional expansion of `Matrix.purifiedDist`. -/
theorem purifiedDist_def (τ σ : Matrix m m 𝕜) :
    purifiedDist τ σ = √(1 - generalizedFidelity τ σ) := by rw [purifiedDist]

/-- The purified distance is always nonnegative. -/
theorem purifiedDist_nonneg (τ σ : Matrix m m 𝕜) : 0 ≤ purifiedDist τ σ := by
  rw [purifiedDist_def]; exact Real.sqrt_nonneg _

/-- The purified distance is symmetric in its two arguments. -/
theorem purifiedDist_comm (τ σ : Matrix m m 𝕜) : purifiedDist τ σ = purifiedDist σ τ := by
  rw [purifiedDist_def, purifiedDist_def, generalizedFidelity_comm]

/-- For any sub-normalized state `τ`, `purifiedDist τ τ = 0`. -/
theorem IsSubnormalizedState.purifiedDist_self {τ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) : purifiedDist τ τ = 0 := by
  rw [purifiedDist_def, hτ.generalizedFidelity_self, sub_self, Real.sqrt_zero]

/-- For sub-normalized states `τ, σ`, `purifiedDist τ σ ^ 2 = 1 - generalizedFidelity τ σ`. -/
theorem IsSubnormalizedState.purifiedDist_sq {τ σ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) (hσ : σ.IsSubnormalizedState) :
    purifiedDist τ σ ^ 2 = 1 - generalizedFidelity τ σ := by
  rw [purifiedDist_def]; exact Real.sq_sqrt (sub_nonneg.mpr (hτ.generalizedFidelity_le_one hσ))

/-- Faithfulness of purified distance: on sub-normalized states `τ, σ`, `purifiedDist τ σ = 0` if
and only if `τ = σ`. -/
theorem IsSubnormalizedState.purifiedDist_eq_zero_iff {τ σ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) (hσ : σ.IsSubnormalizedState) :
    purifiedDist τ σ = 0 ↔ τ = σ := by
  rw [purifiedDist_def, Real.sqrt_eq_zero (sub_nonneg.mpr (hτ.generalizedFidelity_le_one hσ)),
    sub_eq_zero, eq_comm, hτ.generalizedFidelity_eq_one_iff hσ]

/-- **Triangle inequality for purified distance**: for sub-normalized states `τ, η, ξ`,
`purifiedDist τ ξ ≤ purifiedDist τ η + purifiedDist η ξ`. -/
theorem IsSubnormalizedState.purifiedDist_triangle {τ η ξ : Matrix m m 𝕜}
    (hτ : τ.IsSubnormalizedState) (hη : η.IsSubnormalizedState) (hξ : ξ.IsSubnormalizedState) :
    purifiedDist τ ξ ≤ purifiedDist τ η + purifiedDist η ξ := by
  rw [purifiedDist_def, purifiedDist_def, purifiedDist_def,
    ← hτ.uhlmannRootFidelity_purifiedBlock hξ, ← hτ.uhlmannRootFidelity_purifiedBlock hη,
    ← hη.uhlmannRootFidelity_purifiedBlock hξ]
  exact hτ.isDensityMatrix_purifiedBlock.bures_triangle hη.isDensityMatrix_purifiedBlock
    hξ.isDensityMatrix_purifiedBlock

/-- Concrete non-commuting strictly sub-normalized qubit states `τ, σ : Matrix (Fin 2) (Fin 2) ℂ`
exhibiting `RCLike.re τ.trace < 1`, `0 < generalizedFidelity τ σ < 1`, and `0 < purifiedDist τ σ`.
-/
theorem exists_strict_subnormalized_generalizedFidelity_fin_two :
    ∃ τ σ : Matrix (Fin 2) (Fin 2) ℂ,
      τ * σ ≠ σ * τ ∧ τ.IsSubnormalizedState ∧ σ.IsSubnormalizedState ∧
        RCLike.re τ.trace < 1 ∧ 0 < generalizedFidelity τ σ ∧ generalizedFidelity τ σ < 1 ∧
        0 < purifiedDist τ σ := by
  let τ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 / 2 : ℂ), 0]
  let v : Fin 2 → ℂ := ![(1 / 2 : ℂ), 1 / 2]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec v (star v)
  have hτ_tr : RCLike.re τ.trace = 1 / 2 := by simp [τ, Matrix.trace, Fin.sum_univ_two]
  have hσ_tr : RCLike.re σ.trace = 1 / 2 := by
    dsimp only [σ, v]
    simp only [Matrix.trace, Fin.sum_univ_two, diag_apply, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
    norm_num
  have hdiag : ∀ i : Fin 2, (0 : ℂ) ≤ (![(1 / 2 : ℂ), 0] : Fin 2 → ℂ) i := fun i ↦ by
    fin_cases i
    · dsimp
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
      exact Complex.zero_le_real.mpr (by norm_num)
    · exact le_rfl
  have hτ : τ.IsSubnormalizedState := ⟨PosSemidef.diagonal hdiag, by rw [hτ_tr]; norm_num⟩
  have hσ : σ.IsSubnormalizedState := ⟨posSemidef_vecMulVec_self_star v, by rw [hσ_tr]; norm_num⟩
  have hne_comm : τ * σ ≠ σ * τ := by
    intro h; have h01 := congr_fun₂ h 0 1; dsimp only [τ, σ, v] at h01
    simp only [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMulVec_apply, Pi.star_apply]
      at h01
    norm_num at h01
  have hne : τ ≠ σ := by
    intro h; have h01 := congr_fun₂ h 0 1; dsimp only [τ, σ, v] at h01
    simp only [diagonal_apply, vecMulVec_apply, Pi.star_apply] at h01; norm_num at h01
  have hfid_pos : 0 < generalizedFidelity τ σ := by
    rw [generalizedFidelity_def, hτ_tr, hσ_tr]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (1 - 1 / 2) * (1 - 1 / 2)),
      uhlmannRootFidelity_nonneg τ σ]
  have hfid_lt : generalizedFidelity τ σ < 1 :=
    lt_of_le_of_ne (hτ.generalizedFidelity_le_one hσ)
      (mt (hτ.generalizedFidelity_eq_one_iff hσ).mp hne)
  exact ⟨τ, σ, hne_comm, hτ, hσ, by linarith, hfid_pos, hfid_lt,
    Real.sqrt_pos.mpr (sub_pos.mpr hfid_lt)⟩

end PurifiedDistAndWitness

end Matrix
