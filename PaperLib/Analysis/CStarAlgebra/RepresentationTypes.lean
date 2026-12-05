module

public import PaperLib.Analysis.CStarAlgebra.MatrixCompletelyPositive

import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Representation Type Sets, Tracial Functionals, and Group Positive Definite Functions

This module develops representation type sets in the unital completely positive space
`ucpSpace A k`, tracial functionals and matrix trace representations, and matrix-valued positive
definite functions and characters on discrete groups:

* `CStarAlgebra.matrixPairing_repType_matrixApply`: the adjoint transformation formula
  `ℓ * ⟨Φ^π_{π(a)v}, b⟩_ℓ = k * ⟨Φ^π_v, a* b a⟩_k` under rectangular matrix actions.
* `CStarAlgebra.typicalTuples`, `CStarAlgebra.repType_smul`,
  `CStarAlgebra.continuous_repType`, `CStarAlgebra.uniformContinuousOn_repType_of_isBounded`:
  typical tuple sets, complex scaling equivariance, weak* continuity, and uniform continuity on
  bounded sets.
* `CStarAlgebra.repTypeSet`, `CStarAlgebra.repType_eq_one_iff_orthonormal`,
  `CStarAlgebra.repTypeSet_subset_ucpSpace`, `CStarAlgebra.nonempty_inter_repTypeSet_iff`:
  type sets of orthonormal tuples inside `ucpSpace A k`.
* `CStarAlgebra.IsTracialFunctional`, `CStarAlgebra.IsTracialVector`,
  `CStarAlgebra.normalizedMatrixTraceFunctional`,
  `CStarAlgebra.unnormalizedMatrixTraceFunctional`,
  `CStarAlgebra.gnsStarAlgHom_unnormalizedMatrixTraceFunctional_repEquiv`: tracial functionals
  and the GNS representation of `τ ⊗ Tr_k`.
* `CStarAlgebra.IsMatrixPosDef`, `CStarAlgebra.IsUnitalMatrixPosDef`,
  `CStarAlgebra.IsGroupCharacter`, `CStarAlgebra.subgroupIndicatorMatrix`,
  `CStarAlgebra.regularMatrixPosDef`, `CStarAlgebra.subgroupIndicator`: matrix-valued positive
  definite functions and group characters on discrete groups.

All results are proved under standard Lean axioms.

## Main declarations

* `CStarAlgebra.matrixPairing_repType_matrixApply`: adjoint transformation formula for
  representation types under rectangular matrix actions.
* `CStarAlgebra.typicalTuples`, `CStarAlgebra.repType_smul`,
  `CStarAlgebra.typicalTuples_smul_image`, `CStarAlgebra.continuous_repType`,
  `CStarAlgebra.uniformContinuousOn_repType_of_isBounded`: typical sets, scaling equivariance,
  and weak* continuity and uniform continuity of representation types.
* `CStarAlgebra.repTypeSet`, `CStarAlgebra.repType_eq_one_iff_orthonormal`,
  `CStarAlgebra.repTypeSet_subset_ucpSpace`, `CStarAlgebra.nonempty_inter_repTypeSet_iff`:
  orthonormal `k`-tuple representation type sets in `ucpSpace A k`.
* `CStarAlgebra.IsTracialFunctional`, `CStarAlgebra.IsTracialVector`,
  `CStarAlgebra.normalizedMatrixTraceFunctional`,
  `CStarAlgebra.isTracialFunctional_normalizedMatrixTraceFunctional`,
  `CStarAlgebra.normalizedMatrixTraceFunctional_one`,
  `CStarAlgebra.unnormalizedMatrixTraceFunctional`,
  `CStarAlgebra.gnsStarAlgHom_unnormalizedMatrixTraceFunctional_repEquiv`: tracial functionals
  and matrix trace GNS representations.
* `CStarAlgebra.IsMatrixPosDef`, `CStarAlgebra.IsUnitalMatrixPosDef`,
  `CStarAlgebra.IsGroupCharacter`, `CStarAlgebra.subgroupIndicatorMatrix`,
  `CStarAlgebra.isUnitalMatrixPosDef_subgroupIndicatorMatrix`,
  `CStarAlgebra.isGroupCharacter_subgroupIndicatorMatrix_iff`,
  `CStarAlgebra.regularMatrixPosDef`, `CStarAlgebra.subgroupIndicator`: discrete-group matrix
  positive definite functions and subgroup character criteria.
-/

open scoped ComplexOrder InnerProductSpace Matrix

public section

namespace CStarAlgebra

universe u v

/-! ### Section 1: Adjoint Formula, Typical Sets, Uniform Continuity, and Type Sets -/

section TypicalAndTypeSets

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma natCast_mul_matrixPairing_repType (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (a : CStarMatrix (Fin k) (Fin k) A) :
    (k : ℂ) * matrixPairing k (ofWeakMatrixMap (repType π v)) a = ⟪v, π.matrixRep k a v⟫_ℂ := by
  by_cases hk : k = 0
  · subst hk; simp [PiLp.inner_apply]
  · rw [matrixPairing_repType, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]

/-- Adjoint transformation formula for representation types under rectangular matrix actions. -/
theorem matrixPairing_repType_matrixApply {k ℓ : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (a : Matrix (Fin ℓ) (Fin k) A)
    (b : CStarMatrix (Fin ℓ) (Fin ℓ) A) :
    (ℓ : ℂ) * matrixPairing ℓ (ofWeakMatrixMap (repType π (π.matrixApply a v))) b =
      (k : ℂ) * matrixPairing k (ofWeakMatrixMap (repType π v))
        (CStarMatrix.ofMatrix (aᴴ * CStarMatrix.ofMatrix.symm b * a)) := by
  rw [natCast_mul_matrixPairing_repType, natCast_mul_matrixPairing_repType,
    StarAlgHom.matrixRep_def, StarAlgHom.matrixRep_ofMatrix,
    ← ContinuousLinearMap.adjoint_inner_right, StarAlgHom.matrixApply_adjoint,
    StarAlgHom.matrixApply_mul, StarAlgHom.matrixApply_mul]; rfl

/-- The set of `k`-tuples in `H^{\oplus_2 k}` whose representation type lies in `O`. -/
def typicalTuples {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (O : Set (WeakMatrixMap A k)) :
    Set (PiLp 2 (fun _ : Fin k ↦ H)) := {v | repType π v ∈ O}

theorem typicalTuples_def {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (O : Set (WeakMatrixMap A k)) :
    typicalTuples π O = {v | repType π v ∈ O} := by rfl

@[simp] theorem mem_typicalTuples_iff {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (O : Set (WeakMatrixMap A k)) {v : PiLp 2 (fun _ : Fin k ↦ H)} :
    v ∈ typicalTuples π O ↔ repType π v ∈ O := by rfl

theorem repType_smul {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (c : ℂ)
    (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    repType π (c • v) = (‖c‖ ^ 2 : ℝ) • repType π v := by
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, ofWeakMatrixMap_real_smul]
  have h1 : (CStarMatrix.ofMatrix.symm ((‖c‖ ^ 2 • ofWeakMatrixMap (repType π v)) a)) i j =
      ((‖c‖ ^ 2 : ℝ) : ℂ) *
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (repType π v) a)) i j := by
    change (‖c‖ ^ 2 • ofWeakMatrixMap (repType π v) a) i j = _
    rw [← algebraMap_smul ℂ (‖c‖ ^ 2)]
    exact CStarMatrix.smul_apply ((‖c‖ ^ 2 : ℝ) : ℂ) (ofWeakMatrixMap (repType π v) a) i j
  rw [h1, repType_apply_entry, PiLp.smul_apply, PiLp.smul_apply, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc]
  congr 1; rw [Complex.conj_mul']; norm_cast

theorem smul_mem_typicalTuples_iff {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (O : Set (WeakMatrixMap A k)) (c : ℂ) (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    c • v ∈ typicalTuples π O ↔ (‖c‖ ^ 2 : ℝ) • repType π v ∈ O := by simp [repType_smul]

theorem typicalTuples_smul_image {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (O : Set (WeakMatrixMap A k)) {c : ℂ} (hc : c ≠ 0) :
    typicalTuples π ((fun φ : WeakMatrixMap A k ↦ (‖c‖ ^ 2 : ℝ) • φ) '' O) =
      (fun v : PiLp 2 (fun _ : Fin k ↦ H) ↦ c • v) '' typicalTuples π O := by
  ext v; simp only [mem_typicalTuples_iff, Set.mem_image]
  have hnorm_pos : (0 : ℝ) < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  refine ⟨fun ⟨φ, hφO, hφeq⟩ ↦ ⟨c⁻¹ • v, ?_, by simp [smul_smul, mul_inv_cancel₀ hc]⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨repType π u, hu, h ▸ (repType_smul π c u).symm⟩⟩
  rwa [repType_smul, norm_inv, inv_pow, ← hφeq, smul_smul, inv_mul_cancel₀ hnorm_pos.ne',
    one_smul]

/-- The representation type map `v ↦ repType π v` is continuous into the weak* topology. -/
theorem continuous_repType (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) :
    Continuous (repType (k := k) π) := by
  rw [weakMatrixMap_continuous_iff]; intro a i j
  have hfun : (fun v : PiLp 2 (fun _ : Fin k ↦ H) ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (repType π v) a)) i j) =
      fun v ↦ ⟪v i, π a (v j)⟫_ℂ := by ext v; exact repType_apply_entry π v a i j
  rw [hfun]
  exact (PiLp.continuous_apply 2 _ i).inner ((π a).continuous.comp (PiLp.continuous_apply 2 _ j))

/-- The representation type map `v ↦ repType π v` is uniformly continuous on every bounded subset
of `H^{\oplus_2 k}` with respect to the weak* uniformity on `WeakMatrixMap A k`. -/
theorem uniformContinuousOn_repType_of_isBounded (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ}
    {B : Set (PiLp 2 (fun _ : Fin k ↦ H))} (hB : Bornology.IsBounded B) :
    UniformContinuousOn (repType (k := k) π) B := by
  rw [weakMatrixMap_uniformContinuousOn_iff]; intro a i j
  have hfun : (fun v : PiLp 2 (fun _ : Fin k ↦ H) ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (repType π v) a)) i j) =
      fun v ↦ ⟪v i, π a (v j)⟫_ℂ := by ext v; exact repType_apply_entry π v a i j
  rw [hfun]; rcases hB.exists_pos_norm_le with ⟨R, hRpos, hR⟩
  let K : NNReal := ⟨2 * R * ‖π a‖, by positivity⟩
  refine LipschitzOnWith.uniformContinuousOn (K := K) (lipschitzOnWith_iff_dist_le_mul.mpr ?_)
  intro v hv w hw; rw [dist_eq_norm, dist_eq_norm]
  have hsplit : ⟪v i, π a (v j)⟫_ℂ - ⟪w i, π a (w j)⟫_ℂ =
      ⟪v i - w i, π a (v j)⟫_ℂ + ⟪w i, π a (v j - w j)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have h1 : ‖⟪v i - w i, π a (v j)⟫_ℂ‖ ≤ ‖v - w‖ * (‖π a‖ * R) :=
    (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left ((π a).le_opNorm _)
      (norm_nonneg _)).trans <| by
      have := (PiLp.norm_apply_le v j).trans (hR v hv)
      have : ‖v i - w i‖ ≤ ‖v - w‖ := PiLp.norm_apply_le (v - w) i
      gcongr
  have h2 : ‖⟪w i, π a (v j - w j)⟫_ℂ‖ ≤ R * (‖π a‖ * ‖v - w‖) :=
    (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left ((π a).le_opNorm _)
      (norm_nonneg _)).trans <| by
      have := (PiLp.norm_apply_le w i).trans (hR w hw)
      have : ‖v j - w j‖ ≤ ‖v - w‖ := PiLp.norm_apply_le (v - w) j
      gcongr
  rw [hsplit]
  calc ‖⟪v i - w i, π a (v j)⟫_ℂ + ⟪w i, π a (v j - w j)⟫_ℂ‖
      ≤ ‖v - w‖ * (‖π a‖ * R) + R * (‖π a‖ * ‖v - w‖) :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (K : ℝ) * ‖v - w‖ := by change _ = (2 * R * ‖π a‖) * ‖v - w‖; ring

/-- The `k`-dimensional type set of a representation `π`, consisting of all `repType π v` as `v`
ranges over orthonormal `k`-tuples in `H`. -/
def repTypeSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) : Set (WeakMatrixMap A k) :=
  {φ | ∃ v : PiLp 2 (fun _ : Fin k ↦ H), Orthonormal ℂ v.ofLp ∧ repType π v = φ}

theorem repTypeSet_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) :
    repTypeSet π k =
      {φ | ∃ v : PiLp 2 (fun _ : Fin k ↦ H), Orthonormal ℂ v.ofLp ∧ repType π v = φ} := by rfl

@[simp] theorem mem_repTypeSet_iff (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} {φ : WeakMatrixMap A k} :
    φ ∈ repTypeSet π k ↔
      ∃ v : PiLp 2 (fun _ : Fin k ↦ H), Orthonormal ℂ v.ofLp ∧ repType π v = φ := by rfl

theorem repType_eq_one_iff_orthonormal {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    ofWeakMatrixMap (repType π v) 1 = 1 ↔ Orthonormal ℂ v.ofLp := by
  rw [orthonormal_iff_ite]; constructor
  · intro h1 i j
    have hij := congrArg (fun M : CStarMatrix (Fin k) (Fin k) ℂ ↦
      CStarMatrix.ofMatrix.symm M i j) h1
    rw [repType_apply_entry, map_one, one_apply_eq_self] at hij
    simpa [CStarMatrix.one_apply] using hij
  · intro horth; ext i j
    change (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (repType π v) 1)) i j =
      (1 : CStarMatrix (Fin k) (Fin k) ℂ) i j
    rw [repType_apply_entry, map_one, one_apply_eq_self, CStarMatrix.one_apply]; exact horth i j

theorem repTypeSet_subset_ucpSpace (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) :
    repTypeSet π k ⊆ ucpSpace A k := by
  rintro φ ⟨v, hv, rfl⟩
  exact mem_ucpSpace_iff.mpr
    ⟨repType_mem_cpCone π v, (repType_eq_one_iff_orthonormal π v).mpr hv⟩

theorem nonempty_inter_repTypeSet_iff (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ}
    {O : Set (WeakMatrixMap A k)} (hO : O ⊆ ucpSpace A k) :
    (O ∩ repTypeSet π k).Nonempty ↔ (typicalTuples π O).Nonempty :=
  ⟨fun ⟨_, hφO, v, _, h⟩ ↦ ⟨v, by rwa [mem_typicalTuples_iff, h]⟩,
   fun ⟨v, hvO⟩ ↦ ⟨repType π v, hvO, v,
     (repType_eq_one_iff_orthonormal π v).mp (mem_ucpSpace_iff.mp (hO hvO)).2, rfl⟩⟩

end TypicalAndTypeSets

/-! ### Section 2: Tracial Functionals and Discrete Group Matrix Positive Definite Functions -/

section TracialBasic

/-- A `ℂ`-linear functional `τ : B →ₗ[ℂ] ℂ` is tracial if `τ (a * b) = τ (b * a)` for all
`a, b : B`. -/
def IsTracialFunctional {B : Type*} [Mul B] [AddCommMonoid B] [Module ℂ B]
    (τ : B →ₗ[ℂ] ℂ) : Prop := ∀ a b : B, τ (a * b) = τ (b * a)

theorem isTracialFunctional_def {B : Type*} [Mul B] [AddCommMonoid B] [Module ℂ B]
    (τ : B →ₗ[ℂ] ℂ) : IsTracialFunctional τ = ∀ a b : B, τ (a * b) = τ (b * a) := by rfl

@[simp] theorem isTracialFunctional_iff {B : Type*} [Mul B] [AddCommMonoid B] [Module ℂ B]
    {τ : B →ₗ[ℂ] ℂ} : IsTracialFunctional τ ↔ ∀ a b : B, τ (a * b) = τ (b * a) := by rfl

/-- A vector `ξ : H` is tracial for a representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` if the
associated vector functional `a ↦ ⟪ξ, π a ξ⟫_ℂ` is tracial. -/
def IsTracialVector {A : Type u} [CStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Prop :=
  ∀ a b : A, ⟪ξ, π (a * b) ξ⟫_ℂ = ⟪ξ, π (b * a) ξ⟫_ℂ

theorem isTracialVector_def {A : Type u} [CStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    IsTracialVector π ξ = ∀ a b : A, ⟪ξ, π (a * b) ξ⟫_ℂ = ⟪ξ, π (b * a) ξ⟫_ℂ := by rfl

@[simp] theorem isTracialVector_iff {A : Type u} [CStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H} :
    IsTracialVector π ξ ↔ ∀ a b : A, ⟪ξ, π (a * b) ξ⟫_ℂ = ⟪ξ, π (b * a) ξ⟫_ℂ := by rfl

/-- The normalized matrix trace functional `(tr_k ⊗ τ)([a_{ij}]) = k⁻¹ ∑_i τ(a_{ii})` on
`CStarMatrix (Fin k) (Fin k) B`. -/
noncomputable def normalizedMatrixTraceFunctional {B : Type*} [AddCommMonoid B] [Module ℂ B]
    (k : ℕ) (τ : B →ₗ[ℂ] ℂ) : CStarMatrix (Fin k) (Fin k) B →ₗ[ℂ] ℂ where
  toFun a := ((k : ℂ)⁻¹) * ∑ i : Fin k, τ (a i i)
  map_add' _ _ := by simp only [CStarMatrix.add_apply, map_add, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by
    simp only [CStarMatrix.smul_apply, map_smul, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem normalizedMatrixTraceFunctional_def {B : Type*} [AddCommMonoid B] [Module ℂ B]
    (k : ℕ) (τ : B →ₗ[ℂ] ℂ) :
    (normalizedMatrixTraceFunctional k τ : CStarMatrix (Fin k) (Fin k) B → ℂ) =
      fun a ↦ ((k : ℂ)⁻¹) * ∑ i : Fin k, τ (CStarMatrix.ofMatrix.symm a i i) := by rfl

@[simp] theorem normalizedMatrixTraceFunctional_apply {B : Type*} [AddCommMonoid B] [Module ℂ B]
    (k : ℕ) (τ : B →ₗ[ℂ] ℂ) (a : CStarMatrix (Fin k) (Fin k) B) :
    normalizedMatrixTraceFunctional k τ a =
      ((k : ℂ)⁻¹) * ∑ i : Fin k, τ (CStarMatrix.ofMatrix.symm a i i) := by rfl

theorem isTracialFunctional_normalizedMatrixTraceFunctional {B : Type*} [Semiring B] [Module ℂ B]
    (k : ℕ) {τ : B →ₗ[ℂ] ℂ} (hτ : IsTracialFunctional τ) :
    IsTracialFunctional (normalizedMatrixTraceFunctional k τ) := by
  intro a b; rw [normalizedMatrixTraceFunctional_apply, normalizedMatrixTraceFunctional_apply]
  congr 1
  have hmul : ∀ (x y : CStarMatrix (Fin k) (Fin k) B) (i : Fin k),
      τ (CStarMatrix.ofMatrix.symm (x * y) i i) =
        ∑ j : Fin k, τ (CStarMatrix.ofMatrix.symm x i j * CStarMatrix.ofMatrix.symm y j i) :=
    fun x y i ↦ by change τ ((x * y) i i) = _; rw [CStarMatrix.mul_apply, map_sum]; rfl
  simp_rw [hmul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hτ _ _

theorem normalizedMatrixTraceFunctional_one {B : Type*} [Semiring B] [Module ℂ B]
    {k : ℕ} (hk : 0 < k) {τ : B →ₗ[ℂ] ℂ} (hτ : τ 1 = 1) :
    normalizedMatrixTraceFunctional k τ 1 = 1 := by
  rw [normalizedMatrixTraceFunctional_apply]
  have hdiag : ∀ i : Fin k,
      τ (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin k) (Fin k) B) i i) = 1 := fun i ↦ by
    change τ ((1 : CStarMatrix (Fin k) (Fin k) B) i i) = 1; rw [CStarMatrix.one_apply_eq, hτ]
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [inv_mul_cancel₀ hk0]

end TracialBasic

section UnnormalizedTrace

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma diag_nonneg_of_cstarMatrix_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {k : ℕ} {a : CStarMatrix (Fin k) (Fin k) B} (ha : 0 ≤ a) (i : Fin k) :
    0 ≤ CStarMatrix.ofMatrix.symm a i i := by
  let x : Fin k → B := Pi.single (M := fun _ : Fin k ↦ B) i (1 : B)
  have h0 := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ha) x
  have heq : ∑ r : Fin k, ∑ s : Fin k, star (x r) * a r s * x s = a i i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [x]
      · intro s _ hs; simp [x, Pi.single_eq_of_ne hs]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [x, Pi.single_eq_of_ne hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [heq] at h0

/-- The unnormalized matrix trace positive functional `(τ ⊗ Tr_k)([a_{ij}]) = ∑_i τ(a_{ii})` on
`CStarMatrix (Fin k) (Fin k) A`. -/
noncomputable def unnormalizedMatrixTraceFunctional (k : ℕ) (τ : A →ₚ[ℂ] ℂ) :
    CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun a ↦ ∑ i : Fin k, τ (a i i)
      map_add' := fun _ _ ↦ by simp only [CStarMatrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [CStarMatrix.smul_apply, map_smul, smul_eq_mul, ← Finset.mul_sum,
          RingHom.id_apply] }
  monotone' a b hab := by
    have hsum : 0 ≤ ∑ i : Fin k, τ ((b - a) i i) := Finset.sum_nonneg fun i _ ↦
      τ.map_nonneg (diag_nonneg_of_cstarMatrix_nonneg (sub_nonneg.mpr hab) i)
    have heq : ∑ i : Fin k, τ ((b - a) i i) =
        (∑ i : Fin k, τ (b i i)) - ∑ i : Fin k, τ (a i i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [CStarMatrix.sub_apply, map_sub]
    rw [heq] at hsum; exact sub_nonneg.mp hsum

theorem unnormalizedMatrixTraceFunctional_def (k : ℕ) (τ : A →ₚ[ℂ] ℂ) :
    (unnormalizedMatrixTraceFunctional k τ : CStarMatrix (Fin k) (Fin k) A → ℂ) =
      fun a ↦ ∑ i : Fin k, τ (CStarMatrix.ofMatrix.symm a i i) := by rfl

@[simp] theorem unnormalizedMatrixTraceFunctional_apply (k : ℕ) (τ : A →ₚ[ℂ] ℂ)
    (a : CStarMatrix (Fin k) (Fin k) A) :
    unnormalizedMatrixTraceFunctional k τ a =
      ∑ i : Fin k, τ (CStarMatrix.ofMatrix.symm a i i) := by rfl

/-- The GNS representation of `unnormalizedMatrixTraceFunctional k τ` (`τ ⊗ Tr_k`) is unitarily
equivalent to the `k`-fold multiplicity representation `τ.gnsStarAlgHom.matrixMultRep k`. -/
theorem gnsStarAlgHom_unnormalizedMatrixTraceFunctional_repEquiv (k : ℕ) (τ : A →ₚ[ℂ] ℂ) :
    StarAlgHom.RepEquiv (unnormalizedMatrixTraceFunctional k τ).gnsStarAlgHom
      (τ.gnsStarAlgHom.matrixMultRep k) := by
  let Ω : PiLp 2 (fun _ : Fin k ↦ PiLp 2 (fun _ : Fin k ↦ τ.GNS)) :=
    WithLp.toLp 2 fun r : Fin k ↦ WithLp.toLp 2 fun i : Fin k ↦ if r = i then τ.gnsVector else 0
  have hact : ∀ (a : CStarMatrix (Fin k) (Fin k) A) (r i : Fin k),
      ((τ.gnsStarAlgHom.matrixMultRep k a Ω) r) i = τ.toGNS (a i r) := by
    intro a r i; rw [StarAlgHom.matrixMultRep_apply, Finset.sum_eq_single r]
    · simp only [Ω, ↓reduceIte]; rw [τ.toGNS_apply]
      exact τ.gnsNonUnitalStarAlgHom_apply_gnsVector (a i r)
    · intro j _ hj; simp [Ω, hj.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hinner : ∀ a : CStarMatrix (Fin k) (Fin k) A,
      ⟪Ω, τ.gnsStarAlgHom.matrixMultRep k a Ω⟫_ℂ = unnormalizedMatrixTraceFunctional k τ a := by
    intro a; rw [PiLp.inner_apply, unnormalizedMatrixTraceFunctional_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.inner_apply, Finset.sum_eq_single r]
    · rw [hact a r r, τ.toGNS_apply]; simp [Ω, τ.inner_gnsVector_coe]
    · intro i _ hi; simp [Ω, hi.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hcyc : DenseRange
      (fun a : CStarMatrix (Fin k) (Fin k) A ↦ τ.gnsStarAlgHom.matrixMultRep k a Ω) := by
    let eTo : (Fin k → Fin k → τ.GNS) →
        PiLp 2 (fun _ : Fin k ↦ PiLp 2 (fun _ : Fin k ↦ τ.GNS)) :=
      fun f ↦ WithLp.toLp 2 fun r ↦ WithLp.toLp 2 (f r)
    have heTo_cont : Continuous eTo := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun r ↦ (PiLp.continuous_toLp 2 _).comp (continuous_apply r))
    have heTo_surj : Function.Surjective eTo := fun y ↦ ⟨fun r i ↦ (y r) i, by ext r i; rfl⟩
    let trMap : CStarMatrix (Fin k) (Fin k) A → (Fin k → Fin k → A) := fun a r i ↦ a i r
    have hsurj : Function.Surjective trMap := fun f ↦
      ⟨CStarMatrix.ofMatrix (Matrix.of fun i r ↦ f r i), by ext r i; rfl⟩
    have hcomp : (fun a : CStarMatrix (Fin k) (Fin k) A ↦ τ.gnsStarAlgHom.matrixMultRep k a Ω) =
        eTo ∘ ((fun f : Fin k → Fin k → A ↦ fun r i ↦ τ.toGNS (f r i)) ∘ trMap) := by
      ext a r i; exact hact a r i
    rw [hcomp]
    exact heTo_surj.denseRange.comp
      ((DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ τ.denseRange_toGNS).comp
        hsurj.denseRange
        (continuous_pi fun r ↦ continuous_pi fun i ↦
          τ.toGNS.continuous.comp ((continuous_apply i).comp (continuous_apply r)))) heTo_cont
  rw [StarAlgHom.repEquiv_iff]
  let ω := unnormalizedMatrixTraceFunctional k τ
  exact ⟨ω.gnsEquiv (τ.gnsStarAlgHom.matrixMultRep k).toNonUnitalStarAlgHom Ω hcyc hinner,
    fun a x ↦ ω.gnsEquiv_intertwines_unital (τ.gnsStarAlgHom.matrixMultRep k) Ω hcyc hinner a x⟩

end UnnormalizedTrace

section GroupPosDef

/-- A matrix-valued function `φ : Γ → Matrix (Fin k) (Fin k) ℂ` on a group `Γ` is positive
definite if `∑_{i,j} ∑_{g,h ∈ s} star (c i h) * c j g * φ (h⁻¹ * g) i j ≥ 0` for every finite
subset `s : Finset Γ` and coefficient family `c : Fin k → Γ → ℂ`. -/
def IsMatrixPosDef {Γ : Type*} [Group Γ] (k : ℕ) (φ : Γ → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ (s : Finset Γ) (c : Fin k → Γ → ℂ),
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ s, ∑ h ∈ s, star (c i h) * c j g * φ (h⁻¹ * g) i j

theorem isMatrixPosDef_def {Γ : Type*} [Group Γ] (k : ℕ) (φ : Γ → Matrix (Fin k) (Fin k) ℂ) :
    IsMatrixPosDef k φ = ∀ (s : Finset Γ) (c : Fin k → Γ → ℂ),
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ s, ∑ h ∈ s, star (c i h) * c j g * φ (h⁻¹ * g) i j := by
  rfl

@[simp] theorem isMatrixPosDef_iff {Γ : Type*} [Group Γ] {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} :
    IsMatrixPosDef k φ ↔ ∀ (s : Finset Γ) (c : Fin k → Γ → ℂ),
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ s, ∑ h ∈ s, star (c i h) * c j g * φ (h⁻¹ * g) i j := by
  rfl

/-- A matrix-valued function `φ : Γ → Matrix (Fin k) (Fin k) ℂ` is unital positive definite if it
is positive definite and satisfies `φ 1 = 1`. -/
def IsUnitalMatrixPosDef {Γ : Type*} [Group Γ] (k : ℕ) (φ : Γ → Matrix (Fin k) (Fin k) ℂ) :
    Prop := IsMatrixPosDef k φ ∧ φ 1 = 1

theorem isUnitalMatrixPosDef_def {Γ : Type*} [Group Γ] (k : ℕ)
    (φ : Γ → Matrix (Fin k) (Fin k) ℂ) :
    IsUnitalMatrixPosDef k φ = (IsMatrixPosDef k φ ∧ φ 1 = 1) := by rfl

@[simp] theorem isUnitalMatrixPosDef_iff {Γ : Type*} [Group Γ] {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} :
    IsUnitalMatrixPosDef k φ ↔ IsMatrixPosDef k φ ∧ φ 1 = 1 := by rfl

/-- A function `φ : Γ → α` on a group `Γ` is a group character (conjugation-invariant class
function) if `φ (g⁻¹ * h * g) = φ h` for all `g, h : Γ`. -/
def IsGroupCharacter {Γ : Type*} [Group Γ] {α : Type*} (φ : Γ → α) : Prop :=
  ∀ g h : Γ, φ (g⁻¹ * h * g) = φ h

theorem isGroupCharacter_def {Γ : Type*} [Group Γ] {α : Type*} (φ : Γ → α) :
    IsGroupCharacter φ = ∀ g h : Γ, φ (g⁻¹ * h * g) = φ h := by rfl

@[simp] theorem isGroupCharacter_iff {Γ : Type*} [Group Γ] {α : Type*} {φ : Γ → α} :
    IsGroupCharacter φ ↔ ∀ g h : Γ, φ (g⁻¹ * h * g) = φ h := by rfl

/-- The matrix-valued subgroup indicator function `1_H ⊗ I_k` for a subgroup `H ≤ Γ`. -/
noncomputable def subgroupIndicatorMatrix {Γ : Type*} [Group Γ] (H : Subgroup Γ) (k : ℕ) :
    Γ → Matrix (Fin k) (Fin k) ℂ := by classical exact fun g ↦ if g ∈ H then 1 else 0

theorem subgroupIndicatorMatrix_def {Γ : Type*} [Group Γ] (H : Subgroup Γ) (k : ℕ) :
    subgroupIndicatorMatrix H k = by classical exact fun g ↦ if g ∈ H then 1 else 0 := by rfl

theorem subgroupIndicatorMatrix_apply_of_mem {Γ : Type*} [Group Γ] (H : Subgroup Γ) (k : ℕ)
    {g : Γ} (hg : g ∈ H) : subgroupIndicatorMatrix H k g = 1 := by
  classical simp [subgroupIndicatorMatrix, hg]

theorem subgroupIndicatorMatrix_apply_of_not_mem {Γ : Type*} [Group Γ] (H : Subgroup Γ) (k : ℕ)
    {g : Γ} (hg : g ∉ H) : subgroupIndicatorMatrix H k g = 0 := by
  classical simp [subgroupIndicatorMatrix, hg]

theorem isUnitalMatrixPosDef_subgroupIndicatorMatrix {Γ : Type*} [Group Γ]
    (H : Subgroup Γ) (k : ℕ) : IsUnitalMatrixPosDef k (subgroupIndicatorMatrix H k) := by
  classical
  refine ⟨?_, subgroupIndicatorMatrix_apply_of_mem H k H.one_mem⟩; intro s c
  let q : Γ → Γ ⧸ H := QuotientGroup.mk
  have hq_iff : ∀ g h : Γ, h⁻¹ * g ∈ H ↔ q g = q h := fun g h ↦ by
    simpa [q, eq_comm] using (QuotientGroup.eq (s := H) (a := h) (b := g)).symm
  have hsum : ∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ s, ∑ h ∈ s,
      star (c i h) * c j g * subgroupIndicatorMatrix H k (h⁻¹ * g) i j =
      ∑ i : Fin k, ∑ x ∈ s.image q,
        star (∑ g ∈ s.filter (fun g ↦ q g = x), c i g) *
          (∑ g ∈ s.filter (fun g ↦ q g = x), c i g) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
    · have hinner : ∑ g ∈ s, ∑ h ∈ s,
          star (c i h) * c i g * subgroupIndicatorMatrix H k (h⁻¹ * g) i i =
          ∑ x ∈ s.image q, ∑ g ∈ s.filter (fun g ↦ q g = x),
            ∑ h ∈ s.filter (fun h ↦ q h = x), star (c i h) * c i g := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := s.image q)
          (fun g hg ↦ Finset.mem_image_of_mem q hg)]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
        have hgx : q g = x := (Finset.mem_filter.mp hg).2
        have hterm : ∀ h ∈ s,
            star (c i h) * c i g * subgroupIndicatorMatrix H k (h⁻¹ * g) i i =
              if q h = x then star (c i h) * c i g else 0 := fun h _ ↦ by
          by_cases hmem : h⁻¹ * g ∈ H
          · simp [subgroupIndicatorMatrix, hmem, ((hq_iff g h).mp hmem).symm.trans hgx]
          · have hqh : q h ≠ x := fun heq ↦ hmem ((hq_iff g h).mpr (hgx.trans heq.symm))
            simp [subgroupIndicatorMatrix, hmem, hqh]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      rw [hinner]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [star_sum, Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    · intro j _ hji; refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun h _ ↦ ?_
      by_cases hmem : h⁻¹ * g ∈ H <;> simp [subgroupIndicatorMatrix, hmem, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

theorem isGroupCharacter_subgroupIndicatorMatrix_iff {Γ : Type*} [Group Γ]
    (H : Subgroup Γ) {k : ℕ} (hk : 0 < k) :
    IsGroupCharacter (subgroupIndicatorMatrix H k) ↔ H.Normal := by
  classical constructor
  · intro hchar; refine ⟨fun h hh g ↦ ?_⟩
    have hentry := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M ⟨0, hk⟩ ⟨0, hk⟩) (hchar g⁻¹ h)
    simp only [subgroupIndicatorMatrix, inv_inv, hh, ↓reduceIte, Matrix.one_apply_eq] at hentry
    by_contra hnot; simp [hnot] at hentry
  · intro hN g h
    have hiff : g⁻¹ * h * g ∈ H ↔ h ∈ H :=
      ⟨fun hm ↦ by simpa [mul_assoc] using hN.conj_mem _ hm g,
       fun hm ↦ by simpa [mul_assoc] using hN.conj_mem _ hm g⁻¹⟩
    by_cases hh : h ∈ H
    · simp [subgroupIndicatorMatrix, hh, hiff.mpr hh]
    · simp [subgroupIndicatorMatrix, hh, mt hiff.mp hh]

/-- The regular matrix-valued positive definite function `1_e ⊗ I_k` on a discrete group `Γ`. -/
noncomputable def regularMatrixPosDef (Γ : Type*) [Group Γ] (k : ℕ) :
    Γ → Matrix (Fin k) (Fin k) ℂ := by classical exact fun g ↦ if g = 1 then 1 else 0

theorem regularMatrixPosDef_def (Γ : Type*) [Group Γ] (k : ℕ) :
    regularMatrixPosDef Γ k = by classical exact fun g ↦ if g = 1 then 1 else 0 := by rfl

@[simp] theorem regularMatrixPosDef_apply_one (Γ : Type*) [Group Γ] (k : ℕ) :
    regularMatrixPosDef Γ k 1 = 1 := by classical simp [regularMatrixPosDef]

theorem regularMatrixPosDef_apply_ne_one {Γ : Type*} [Group Γ] (k : ℕ) {g : Γ} (hg : g ≠ 1) :
    regularMatrixPosDef Γ k g = 0 := by classical simp [regularMatrixPosDef, hg]

private lemma regularMatrixPosDef_eq_subgroupIndicatorMatrix_bot (Γ : Type*) [Group Γ] (k : ℕ) :
    regularMatrixPosDef Γ k = subgroupIndicatorMatrix (⊥ : Subgroup Γ) k := by
  classical ext g i j; simp [regularMatrixPosDef, subgroupIndicatorMatrix]

theorem isUnitalMatrixPosDef_regularMatrixPosDef (Γ : Type*) [Group Γ] (k : ℕ) :
    IsUnitalMatrixPosDef k (regularMatrixPosDef Γ k) :=
  regularMatrixPosDef_eq_subgroupIndicatorMatrix_bot Γ k ▸
    isUnitalMatrixPosDef_subgroupIndicatorMatrix ⊥ k

theorem isGroupCharacter_regularMatrixPosDef (Γ : Type*) [Group Γ] (k : ℕ) :
    IsGroupCharacter (regularMatrixPosDef Γ k) := by
  classical intro g h
  have hiff : g⁻¹ * h * g = 1 ↔ h = 1 :=
    ⟨fun heq ↦ by calc h = g * (g⁻¹ * h * g) * g⁻¹ := by group
        _ = 1 := by rw [heq]; group,
     fun hh ↦ by subst hh; group⟩
  by_cases hh : h = 1
  · simp [regularMatrixPosDef, hh]
  · simp [regularMatrixPosDef, hh, mt hiff.mp hh]

/-- The scalar subgroup indicator function `1_H : Γ → ℂ` for a subgroup `H ≤ Γ`. -/
noncomputable def subgroupIndicator {Γ : Type*} [Group Γ] (H : Subgroup Γ) : Γ → ℂ := by
  classical exact fun g ↦ if g ∈ H then 1 else 0

theorem subgroupIndicator_def {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    subgroupIndicator H = by classical exact fun g ↦ if g ∈ H then 1 else 0 := by rfl

theorem subgroupIndicator_apply_of_mem {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    {g : Γ} (hg : g ∈ H) : subgroupIndicator H g = 1 := by classical simp [subgroupIndicator, hg]

theorem subgroupIndicator_apply_of_not_mem {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    {g : Γ} (hg : g ∉ H) : subgroupIndicator H g = 0 := by classical simp [subgroupIndicator, hg]

theorem isGroupCharacter_subgroupIndicator_iff {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    IsGroupCharacter (subgroupIndicator H) ↔ H.Normal := by
  classical constructor
  · intro hchar; refine ⟨fun h hh g ↦ ?_⟩
    have heq := hchar g⁻¹ h
    simp only [subgroupIndicator, inv_inv, hh, ↓reduceIte] at heq
    by_contra hnot; simp [hnot] at heq
  · intro hN g h
    have hiff : g⁻¹ * h * g ∈ H ↔ h ∈ H :=
      ⟨fun hm ↦ by simpa [mul_assoc] using hN.conj_mem _ hm g,
       fun hm ↦ by simpa [mul_assoc] using hN.conj_mem _ hm g⁻¹⟩
    by_cases hh : h ∈ H
    · simp [subgroupIndicator, hh, hiff.mpr hh]
    · simp [subgroupIndicator, hh, mt hiff.mp hh]

end GroupPosDef

end CStarAlgebra
