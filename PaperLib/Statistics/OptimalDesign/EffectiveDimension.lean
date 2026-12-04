module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Regularized $D$-Optimal Approximate Designs and Operator Effective Dimension

This module builds on `PaperLib.Statistics.OptimalDesign.Basic` and
`PaperLib.Analysis.InnerProductSpace.PositivePerturbation` to develop coordinate-free operator
foundations for ridge-regularized experimental design in real inner product spaces:

1. **Feature subspace and embedded feature vectors**:
   `ProbabilityTheory.featureSpan` and `ProbabilityTheory.featureVec`, capturing the
   finite-dimensional linear span of feature vectors over a finite candidate set `A : Finset X`.
2. **Coordinate-free design moment and ridge-regularized moment operators**:
   `ProbabilityTheory.designMomentOp` and `ProbabilityTheory.regDesignMomentOp`, their convexity,
   quadratic-form, subspace-invariance, Loewner lower-bound, strict-positivity, invertibility, and
   strictly positive determinant properties.
3. **Regularized $D$-optimal designs and compactness existence**:
   `ProbabilityTheory.regDOptObjective`, `ProbabilityTheory.IsRegDOptimalDesign`, and
   `ProbabilityTheory.exists_isRegDOptimalDesign_finset` via compactness of the probability simplex
   over any finite nonempty candidate set `A`.
4. **Operator effective dimension and $G$-optimal minimax design value**:
   `ProbabilityTheory.opEffectiveDimension` (with nonnegativity and dimension bound
   `0 ≤ d_eff(M, ρ) ≤ dim E`), `ProbabilityTheory.regDOptimalDesign`,
   `ProbabilityTheory.regDOptimalMomentOp`, `ProbabilityTheory.effectiveDimension`,
   `ProbabilityTheory.gOptimalDesignValue`, and explicit two-dimensional Euclidean witnesses.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Feature Subspace and Embedded Feature Vectors -/

section FeatureSpan

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The linear subspace spanned by the feature vectors `φ x` over a finite candidate set `A`. -/
def featureSpan (φ : X → H) (A : Finset X) : Submodule ℝ H :=
  Submodule.span ℝ (φ '' (A : Set X))

theorem featureSpan_def (φ : X → H) (A : Finset X) :
    featureSpan φ A = Submodule.span ℝ (φ '' (A : Set X)) := rfl

theorem mem_featureSpan_of_mem (φ : X → H) {A : Finset X} {x : X} (hx : x ∈ A) :
    φ x ∈ featureSpan φ A :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem finiteDimensional_featureSpan (φ : X → H) (A : Finset X) :
    FiniteDimensional ℝ (featureSpan φ A) :=
  FiniteDimensional.span_of_finite ℝ (A.finite_toSet.image φ)

/-- A feature vector `φ x.1` for `x : A`, bundled as an element of `featureSpan φ A`. -/
def featureVec (φ : X → H) {A : Finset X} (x : A) : featureSpan φ A :=
  ⟨φ x.1, mem_featureSpan_of_mem φ x.2⟩

theorem featureVec_def (φ : X → H) {A : Finset X} (x : A) :
    featureVec φ x = ⟨φ x.1, mem_featureSpan_of_mem φ x.2⟩ := rfl

@[simp]
theorem featureVec_apply (φ : X → H) {A : Finset X} (x : A) :
    (featureVec φ x : H) = φ x.1 := rfl

end FeatureSpan

/-! ### 2. Coordinate-Free Design Moment Operators -/

section DesignMomentOp

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coordinate-free moment operator `∑_{x ∈ supp(ν)} ν(x) • (φ(x) ⊗ φ(x))` of a discrete
design `ν` with respect to a feature map `φ : X → E`. -/
noncomputable def designMomentOp (φ : X → E) (ν : DiscreteDesign X) : E →L[ℝ] E :=
  ∑ x ∈ ν.support, ν x • InnerProductSpace.rankOne ℝ (φ x) (φ x)

theorem designMomentOp_def (φ : X → E) (ν : DiscreteDesign X) :
    designMomentOp φ ν = ∑ x ∈ ν.support, ν x • InnerProductSpace.rankOne ℝ (φ x) (φ x) := rfl

@[simp]
theorem designMomentOp_apply (φ : X → E) (ν : DiscreteDesign X) (w : E) :
    designMomentOp φ ν w = ∑ x ∈ ν.support, ν x • (⟪φ x, w⟫_ℝ • φ x) := by
  simp [designMomentOp]

theorem designMomentOp_eq_sum_of_support_subset (φ : X → E) (ν : DiscreteDesign X)
    {s : Finset X} (hs : ν.support ⊆ s) :
    designMomentOp φ ν = ∑ x ∈ s, ν x • InnerProductSpace.rankOne ℝ (φ x) (φ x) :=
  Finset.sum_subset hs fun x _ hx ↦ by
    have hx0 : ν x = 0 := by simpa [DiscreteDesign.mem_support_iff] using hx
    simp [hx0]

@[simp]
theorem designMomentOp_dirac (φ : X → E) (x : X) :
    designMomentOp φ (DiscreteDesign.dirac x) = InnerProductSpace.rankOne ℝ (φ x) (φ x) := by
  rw [designMomentOp, DiscreteDesign.dirac_support, Finset.sum_singleton,
    DiscreteDesign.dirac_apply_self, one_smul]

theorem designMomentOp_mix (φ : X → E) (ν₁ ν₂ : DiscreteDesign X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    designMomentOp φ (DiscreteDesign.mix ν₁ ν₂ ht0 ht1) =
      (1 - t) • designMomentOp φ ν₁ + t • designMomentOp φ ν₂ := by
  classical
  let U : Finset X := ν₁.support ∪ ν₂.support
  have hsub : (DiscreteDesign.mix ν₁ ν₂ ht0 ht1).support ⊆ U := fun x hx ↦ by
    rw [DiscreteDesign.mem_support_iff, DiscreteDesign.mix_apply] at hx
    rw [Finset.mem_union, DiscreteDesign.mem_support_iff, DiscreteDesign.mem_support_iff]
    by_contra h; push Not at h; exact hx (by simp [h.1, h.2])
  rw [designMomentOp_eq_sum_of_support_subset φ _ hsub,
    designMomentOp_eq_sum_of_support_subset φ ν₁ Finset.subset_union_left,
    designMomentOp_eq_sum_of_support_subset φ ν₂ Finset.subset_union_right,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [DiscreteDesign.mix_apply, add_smul, smul_smul, smul_smul]

theorem designMomentOp_finsetComb {κ : Type*} (φ : X → E) (s : Finset κ) (w : κ → ℝ)
    (ν : κ → DiscreteDesign X) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    designMomentOp φ (DiscreteDesign.finsetComb s w ν hw0 hw1) =
      ∑ i ∈ s, w i • designMomentOp φ (ν i) := by
  classical
  let U : Finset X := s.biUnion fun i ↦ (ν i).support
  have hsub : (DiscreteDesign.finsetComb s w ν hw0 hw1).support ⊆ U := fun x hx ↦ by
    rw [DiscreteDesign.mem_support_iff, DiscreteDesign.finsetComb_apply] at hx
    by_contra hnot; apply hx
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h0 : ν i x = 0 := by
      simpa [DiscreteDesign.mem_support_iff] using
        (fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩))
    simp [h0]
  rw [designMomentOp_eq_sum_of_support_subset φ _ hsub]
  have hrhs : ∑ i ∈ s, w i • designMomentOp φ (ν i) =
      ∑ i ∈ s, ∑ x ∈ U, (w i * ν i x) • InnerProductSpace.rankOne ℝ (φ x) (φ x) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [designMomentOp_eq_sum_of_support_subset φ (ν i)
        (Finset.subset_biUnion_of_mem (fun j ↦ (ν j).support) hi), Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]
  rw [hrhs, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [DiscreteDesign.finsetComb_apply, Finset.sum_smul]

theorem designMomentOp_empiricalFin {n : ℕ} (hn : 0 < n) (φ : X → E) (x : Fin n → X) :
    designMomentOp φ (DiscreteDesign.empiricalFin hn x) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (φ (x i)) (φ (x i)) := by
  classical
  ext w
  rw [designMomentOp_eq_sum_of_support_subset φ _
    (DiscreteDesign.empiricalFin_support hn x).subset]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
    DiscreteDesign.empiricalFin_apply, Finset.mul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hsingle : ∀ z ∈ Finset.univ.image x,
      (DiscreteDesign.dirac (x i) z • (⟪φ z, w⟫_ℝ • φ z)) =
        if z = x i then ⟪φ (x i), w⟫_ℝ • φ (x i) else 0 := fun z _ ↦ by
    by_cases hzx : z = x i
    · subst hzx; simp
    · simp [hzx, DiscreteDesign.dirac_apply_ne (Ne.symm hzx)]
  rw [Finset.sum_congr rfl hsingle]
  simp

theorem inner_designMomentOp_self (φ : X → E) (ν : DiscreteDesign X) (w : E) :
    ⟪w, designMomentOp φ ν w⟫_ℝ = ∑ x ∈ ν.support, ν x * ⟪φ x, w⟫_ℝ ^ 2 := by
  rw [designMomentOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm w (φ x)]
  ring

theorem isSelfAdjoint_designMomentOp [CompleteSpace E] (φ : X → E) (ν : DiscreteDesign X) :
    IsSelfAdjoint (designMomentOp φ ν) := by
  rw [IsSelfAdjoint, designMomentOp, star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne]

theorem designMomentOp_nonneg (φ : X → E) (ν : DiscreteDesign X) :
    0 ≤ designMomentOp φ ν := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_sum ν.support fun x _ ↦
    (InnerProductSpace.isPositive_rankOne_self (φ x)).smul_of_nonneg (ν.apply_nonneg x)

theorem designMomentOp_apply_mem_featureSpan (φ : X → E) {A : Finset X} {ν : DiscreteDesign X}
    (hsupp : ν.support ⊆ A) (v : E) :
    designMomentOp φ ν v ∈ featureSpan φ A := by
  rw [designMomentOp_apply]
  exact Submodule.sum_mem _ fun x hx ↦
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_featureSpan_of_mem φ (hsupp hx)))

theorem designMomentOp_apply_eq_zero_of_mem_orthogonal (φ : X → E) {A : Finset X}
    {ν : DiscreteDesign X} (hsupp : ν.support ⊆ A) {v : E} (hv : v ∈ (featureSpan φ A)ᗮ) :
    designMomentOp φ ν v = 0 := by
  rw [designMomentOp_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hinner : ⟪φ x, v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (mem_featureSpan_of_mem φ (hsupp hx)) hv
  simp [hinner]

end DesignMomentOp

/-! ### 3. Regularized Moment Operators -/

section RegDesignMomentOp

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ridge-regularized design moment operator `designMomentOp φ ν + ρ • 1`. -/
noncomputable def regDesignMomentOp (φ : X → E) (ρ : ℝ) (ν : DiscreteDesign X) : E →L[ℝ] E :=
  designMomentOp φ ν + ρ • 1

theorem regDesignMomentOp_def (φ : X → E) (ρ : ℝ) (ν : DiscreteDesign X) :
    regDesignMomentOp φ ρ ν = designMomentOp φ ν + ρ • 1 := rfl

@[simp]
theorem regDesignMomentOp_apply (φ : X → E) (ρ : ℝ) (ν : DiscreteDesign X) (w : E) :
    regDesignMomentOp φ ρ ν w = designMomentOp φ ν w + ρ • w := by
  simp [regDesignMomentOp]

theorem isSelfAdjoint_regDesignMomentOp [CompleteSpace E] (φ : X → E) (ρ : ℝ)
    (ν : DiscreteDesign X) :
    IsSelfAdjoint (regDesignMomentOp φ ρ ν) := by
  refine (isSelfAdjoint_designMomentOp φ ν).add ?_
  rw [IsSelfAdjoint, star_smul, star_trivial, star_one]

theorem smul_one_le_regDesignMomentOp (φ : X → E) (ρ : ℝ) (ν : DiscreteDesign X) :
    ρ • (1 : E →L[ℝ] E) ≤ regDesignMomentOp φ ρ ν := by
  simpa [regDesignMomentOp] using
    add_le_add_right (designMomentOp_nonneg φ ν) (ρ • (1 : E →L[ℝ] E))

theorem isStrictlyPositive_regDesignMomentOp [CompleteSpace E] (φ : X → E) {ρ : ℝ}
    (hρ : 0 < ρ) (ν : DiscreteDesign X) :
    IsStrictlyPositive (regDesignMomentOp φ ρ ν) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
    (isSelfAdjoint_regDesignMomentOp φ ρ ν) hρ (smul_one_le_regDesignMomentOp φ ρ ν)

theorem isUnit_regDesignMomentOp [FiniteDimensional ℝ E] (φ : X → E) {ρ : ℝ}
    (hρ : 0 < ρ) (ν : DiscreteDesign X) :
    IsUnit (regDesignMomentOp φ ρ ν) :=
  have := FiniteDimensional.completeSpace ℝ E
  (isStrictlyPositive_regDesignMomentOp φ hρ ν).isUnit

theorem det_regDesignMomentOp_pos [FiniteDimensional ℝ E] (φ : X → E) {ρ : ℝ}
    (hρ : 0 < ρ) (ν : DiscreteDesign X) :
    0 < LinearMap.det (regDesignMomentOp φ ρ ν).toLinearMap := by
  have := FiniteDimensional.completeSpace ℝ E
  set S := regDesignMomentOp φ ρ ν
  have hSsa : IsSelfAdjoint S := isSelfAdjoint_regDesignMomentOp φ ρ ν
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_regDesignMomentOp φ hρ ν
  have heig : ∀ i : Fin (Module.finrank ℝ E),
      0 < hSsa.isSymmetric.eigenvalues rfl i :=
    (ContinuousLinearMap.isStrictlyPositive_iff_forall_pos_eigenvalues hSsa rfl).mp hSsp
  rw [show LinearMap.det S.toLinearMap = (S : E →ₗ[ℝ] E).det from rfl,
    hSsa.isSymmetric.det_eq_prod_eigenvalues rfl]
  exact Finset.prod_pos fun i _ ↦ heig i

end RegDesignMomentOp

/-! ### 4. Regularized $D$-Optimality and Compactness Existence -/

section RegDOptimal

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The log-determinant objective `log det(M(ν) + ρ I)` of a discrete design `ν`. -/
noncomputable def regDOptObjective (φ : X → E) (ρ : ℝ) (ν : DiscreteDesign X) : ℝ :=
  Real.log (LinearMap.det (regDesignMomentOp φ ρ ν).toLinearMap)

theorem regDOptObjective_def (φ : X → E) (ρ : ℝ) (ν : DiscreteDesign X) :
    regDOptObjective φ ρ ν = Real.log (LinearMap.det (regDesignMomentOp φ ρ ν).toLinearMap) := rfl

/-- A discrete design `ν` is regularized $D$-optimal on `S ⊆ X` at level `ρ` if its support
lies in `S` and it maximizes `regDOptObjective φ ρ` among all discrete designs supported in `S`. -/
def IsRegDOptimalDesign (φ : X → E) (S : Set X) (ρ : ℝ) (ν : DiscreteDesign X) : Prop :=
  (∀ x ∈ ν.support, x ∈ S) ∧
    ∀ μ : DiscreteDesign X, (∀ x ∈ μ.support, x ∈ S) →
      regDOptObjective φ ρ μ ≤ regDOptObjective φ ρ ν

theorem isRegDOptimalDesign_def (φ : X → E) (S : Set X) (ρ : ℝ) (ν : DiscreteDesign X) :
    IsRegDOptimalDesign φ S ρ ν ↔
      (∀ x ∈ ν.support, x ∈ S) ∧
        ∀ μ : DiscreteDesign X, (∀ x ∈ μ.support, x ∈ S) →
          regDOptObjective φ ρ μ ≤ regDOptObjective φ ρ ν :=
  Iff.rfl

@[simp]
theorem isRegDOptimalDesign_iff (φ : X → E) (S : Set X) (ρ : ℝ) (ν : DiscreteDesign X) :
    IsRegDOptimalDesign φ S ρ ν ↔
      (∀ x ∈ ν.support, x ∈ S) ∧
        ∀ μ : DiscreteDesign X, (∀ x ∈ μ.support, x ∈ S) →
          regDOptObjective φ ρ μ ≤ regDOptObjective φ ρ ν :=
  Iff.rfl

private noncomputable def finsetWeightDesign {X : Type*} (A : Finset X) (w : A → ℝ)
    (hw0 : ∀ x : A, 0 ≤ w x) (hw1 : ∑ x : A, w x = 1) : DiscreteDesign X :=
  DiscreteDesign.finsetComb Finset.univ w (fun x ↦ DiscreteDesign.dirac x.1)
    (fun x _ ↦ hw0 x) hw1

private lemma finsetWeightDesign_support_subset {X : Type*} (A : Finset X) (w : A → ℝ)
    (hw0 : ∀ x : A, 0 ≤ w x) (hw1 : ∑ x : A, w x = 1) :
    (finsetWeightDesign A w hw0 hw1).support ⊆ A := by
  intro y hy
  rw [DiscreteDesign.mem_support_iff, finsetWeightDesign, DiscreteDesign.finsetComb_apply] at hy
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hdirac : DiscreteDesign.dirac x.1 y ≠ 0 := right_ne_zero_of_mul hx
  have hyx : y = x.1 := by
    by_contra hne
    exact hdirac (DiscreteDesign.dirac_apply_ne (Ne.symm hne))
  exact hyx ▸ x.2

private lemma designMomentOp_finsetWeightDesign (φ : X → E) (A : Finset X) (w : A → ℝ)
    (hw0 : ∀ x : A, 0 ≤ w x) (hw1 : ∑ x : A, w x = 1) :
    designMomentOp φ (finsetWeightDesign A w hw0 hw1) =
      ∑ x : A, w x • InnerProductSpace.rankOne ℝ (φ x.1) (φ x.1) := by
  rw [finsetWeightDesign, designMomentOp_finsetComb]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [designMomentOp_dirac]

private lemma design_eq_finsetWeightDesign {X : Type*} (A : Finset X) (μ : DiscreteDesign X)
    (hμ : ∀ x ∈ μ.support, x ∈ A) :
    ∃ (w : A → ℝ) (hw0 : ∀ x : A, 0 ≤ w x) (hw1 : ∑ x : A, w x = 1),
      μ = finsetWeightDesign A w hw0 hw1 := by
  classical
  let w : A → ℝ := fun x ↦ μ x.1
  have hw0 : ∀ x : A, 0 ≤ w x := fun x ↦ μ.apply_nonneg x.1
  have hw1 : ∑ x : A, w x = 1 := by
    rw [← μ.sum_support_eq_one, Finset.sum_coe_sort A]
    exact (Finset.sum_subset (fun x hx ↦ hμ x hx) fun x _ hx_not ↦ by
      simpa [DiscreteDesign.mem_support_iff] using hx_not).symm
  refine ⟨w, hw0, hw1, DFunLike.ext _ _ fun y ↦ ?_⟩
  rw [finsetWeightDesign, DiscreteDesign.finsetComb_apply]
  by_cases hyA : y ∈ A
  · have hsingle : ∀ x : A, w x * DiscreteDesign.dirac x.1 y =
        if x = ⟨y, hyA⟩ then μ y else 0 := fun x ↦ by
      by_cases hxy : x = ⟨y, hyA⟩
      · subst hxy; simp [w]
      · have hne : x.1 ≠ y := fun h ↦ hxy (Subtype.ext h)
        simp [hxy, DiscreteDesign.dirac_apply_ne hne]
    simp_rw [hsingle]
    simp
  · have hy_supp : y ∉ μ.support := fun hmem ↦ hyA (hμ y hmem)
    have hy0 : μ y = 0 := by simpa [DiscreteDesign.mem_support_iff] using hy_supp
    rw [hy0]
    refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
    have hne : x.1 ≠ y := fun h ↦ hyA (h ▸ x.2)
    simp [DiscreteDesign.dirac_apply_ne hne]

private lemma continuous_finset_sum_pi {ι M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → (ι → ℝ) → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun w : ι → ℝ ↦ ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isCompact_simplex_set {ι : Type*} [Fintype ι] :
    IsCompact {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  let Δ : Set (ι → ℝ) := {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hsub : Δ ⊆ Set.Icc (0 : ι → ℝ) 1 := by
    intro w hw
    refine ⟨fun i ↦ hw.1 i, fun i ↦ ?_⟩
    rw [Pi.one_apply, ← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have hclosed_nonneg : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hclosed_sum : IsClosed {w : ι → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (continuous_finset_sum_pi Finset.univ (fun i w ↦ w i)
      fun i _ ↦ continuous_apply i) continuous_const
  exact IsCompact.of_isClosed_subset isCompact_Icc (hclosed_nonneg.inter hclosed_sum) hsub

/-- Existence of a regularized $D$-optimal discrete design supported on any finite nonempty
candidate set `A` for any regularization parameter `ρ > 0`. -/
theorem exists_isRegDOptimalDesign_finset [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ν : DiscreteDesign X, IsRegDOptimalDesign φ (A : Set X) ρ ν := by
  classical
  let Δ : Set (A → ℝ) := {w : A → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1}
  have hΔ_cpt : IsCompact Δ := isCompact_simplex_set
  obtain ⟨x₀, hx₀⟩ := hA
  let x₀A : A := ⟨x₀, hx₀⟩
  let w₀ : A → ℝ := fun x ↦ if x = x₀A then 1 else 0
  have hw₀_mem : w₀ ∈ Δ := ⟨fun x ↦ by dsimp [w₀]; split_ifs <;> norm_num, by simp [w₀]⟩
  have hΔ_ne : Δ.Nonempty := ⟨w₀, hw₀_mem⟩
  let op : (A → ℝ) → (E →L[ℝ] E) := fun w ↦
    (∑ x : A, w x • InnerProductSpace.rankOne ℝ (φ x.1) (φ x.1)) + ρ • 1
  have hop_cont : Continuous op := by
    refine Continuous.add ?_ continuous_const
    exact continuous_finset_sum_pi Finset.univ
      (fun x (w : A → ℝ) ↦ w x • InnerProductSpace.rankOne ℝ (φ x.1) (φ x.1))
      fun x _ ↦ (continuous_apply x).smul continuous_const
  let detFn : (A → ℝ) → ℝ := fun w ↦ (op w).det
  have hdet_cont : Continuous detFn := ContinuousLinearMap.continuous_det.comp hop_cont
  have hop_eq : ∀ (w : A → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1),
      op w = regDesignMomentOp φ ρ (finsetWeightDesign A w hw0 hw1) := fun w hw0 hw1 ↦ by
    dsimp [op]
    rw [regDesignMomentOp_def, designMomentOp_finsetWeightDesign]
    simp [Finset.univ_eq_attach]
  have hdet_pos : ∀ w ∈ Δ, 0 < detFn w := by
    rintro w ⟨hw0, hw1⟩
    rw [show detFn w = LinearMap.det (op w).toLinearMap from rfl, hop_eq w hw0 hw1]
    exact det_regDesignMomentOp_pos φ hρ _
  let obj : (A → ℝ) → ℝ := fun w ↦ Real.log (detFn w)
  have hobj_cont : ContinuousOn obj Δ :=
    Real.continuousOn_log.comp hdet_cont.continuousOn fun w hw ↦ (hdet_pos w hw).ne'
  obtain ⟨w_star, hw_star_mem, hw_star_max⟩ := hΔ_cpt.exists_isMaxOn hΔ_ne hobj_cont
  let ν_star := finsetWeightDesign A w_star hw_star_mem.1 hw_star_mem.2
  refine ⟨ν_star,
    fun x hx ↦ finsetWeightDesign_support_subset A w_star hw_star_mem.1 hw_star_mem.2 hx,
    fun μ hμ ↦ ?_⟩
  obtain ⟨w_μ, hw_μ0, hw_μ1, hμ_eq⟩ := design_eq_finsetWeightDesign A μ hμ
  have hobj_eq : ∀ (w : A → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1),
      regDOptObjective φ ρ (finsetWeightDesign A w hw0 hw1) = obj w := fun w hw0 hw1 ↦ by
    simp [regDOptObjective_def, obj, detFn, hop_eq w hw0 hw1]
  rw [hμ_eq, hobj_eq w_μ hw_μ0 hw_μ1, hobj_eq w_star hw_star_mem.1 hw_star_mem.2]
  exact hw_star_max ⟨hw_μ0, hw_μ1⟩

end RegDOptimal

/-! ### 5. Operator Effective Dimension, Optimal Design Selection, and $G$-Optimality -/

section EffectiveDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ridge effective dimension `tr(M (M + ρ I)⁻¹)` of a bounded operator `M` on a
finite-dimensional real inner product space at regularization level `ρ`. -/
noncomputable def opEffectiveDimension (M : E →L[ℝ] E) (ρ : ℝ) : ℝ :=
  LinearMap.trace ℝ E (M.toLinearMap ∘ₗ (Ring.inverse (M + ρ • (1 : E →L[ℝ] E))).toLinearMap)

theorem opEffectiveDimension_def (M : E →L[ℝ] E) (ρ : ℝ) :
    opEffectiveDimension M ρ =
      LinearMap.trace ℝ E
        (M.toLinearMap ∘ₗ (Ring.inverse (M + ρ • (1 : E →L[ℝ] E))).toLinearMap) := rfl

@[simp]
theorem opEffectiveDimension_zero (ρ : ℝ) :
    opEffectiveDimension (0 : E →L[ℝ] E) ρ = 0 := by
  simp [opEffectiveDimension]

theorem opEffectiveDimension_nonneg [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hM : 0 ≤ M) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ opEffectiveDimension M ρ := by
  have := FiniteDimensional.completeSpace ℝ E
  set S := M + ρ • (1 : E →L[ℝ] E)
  have hMsa : IsSelfAdjoint M := (ContinuousLinearMap.nonneg_iff_isPositive.mp hM).isSelfAdjoint
  have hSsa : IsSelfAdjoint S := by
    refine hMsa.add ?_
    rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
  have hSle : ρ • (1 : E →L[ℝ] E) ≤ S := by
    simpa [S] using add_le_add_right hM (ρ • (1 : E →L[ℝ] E))
  have hSsp : IsStrictlyPositive S :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hSsa hρ hSle
  have hinv_eq : Ring.inverse S = S.invSqrt ∘L S.invSqrt :=
    (ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hSsp).symm
  have htr_eq : opEffectiveDimension M ρ =
      LinearMap.trace ℝ E (S.invSqrt ∘L M ∘L S.invSqrt).toLinearMap := by
    rw [opEffectiveDimension_def, hinv_eq]
    calc
      LinearMap.trace ℝ E (M.toLinearMap ∘ₗ (S.invSqrt ∘L S.invSqrt).toLinearMap)
          = LinearMap.trace ℝ E ((M.toLinearMap ∘ₗ S.invSqrt.toLinearMap) ∘ₗ
              S.invSqrt.toLinearMap) := by
            simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
      _ = LinearMap.trace ℝ E (S.invSqrt.toLinearMap ∘ₗ
            (M.toLinearMap ∘ₗ S.invSqrt.toLinearMap)) :=
          LinearMap.trace_mul_comm ℝ _ _
      _ = LinearMap.trace ℝ E (S.invSqrt ∘L M ∘L S.invSqrt).toLinearMap := by
          simp only [ContinuousLinearMap.toLinearMap_comp]
  rw [htr_eq]
  have hpos : (S.invSqrt ∘L M ∘L S.invSqrt).IsPositive := by
    have hconj := (ContinuousLinearMap.nonneg_iff_isPositive.mp hM).adjoint_conj S.invSqrt
    rwa [ContinuousLinearMap.adjoint_invSqrt] at hconj
  exact hpos.toLinearMap.trace_nonneg

theorem opEffectiveDimension_le_finrank [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hM : 0 ≤ M) {ρ : ℝ} (hρ : 0 < ρ) :
    opEffectiveDimension M ρ ≤ Module.finrank ℝ E := by
  have := FiniteDimensional.completeSpace ℝ E
  set S := M + ρ • (1 : E →L[ℝ] E)
  have hMsa : IsSelfAdjoint M := (ContinuousLinearMap.nonneg_iff_isPositive.mp hM).isSelfAdjoint
  have hSsa : IsSelfAdjoint S := by
    refine hMsa.add ?_
    rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
  have hSle : ρ • (1 : E →L[ℝ] E) ≤ S := by
    simpa [S] using add_le_add_right hM (ρ • (1 : E →L[ℝ] E))
  have hSsp : IsStrictlyPositive S :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hSsa hρ hSle
  have hinv_eq : Ring.inverse S = S.invSqrt ∘L S.invSqrt :=
    (ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hSsp).symm
  have htr_eq : opEffectiveDimension M ρ =
      LinearMap.trace ℝ E (S.invSqrt ∘L M ∘L S.invSqrt).toLinearMap := by
    rw [opEffectiveDimension_def, hinv_eq]
    calc
      LinearMap.trace ℝ E (M.toLinearMap ∘ₗ (S.invSqrt ∘L S.invSqrt).toLinearMap)
          = LinearMap.trace ℝ E ((M.toLinearMap ∘ₗ S.invSqrt.toLinearMap) ∘ₗ
              S.invSqrt.toLinearMap) := by
            simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
      _ = LinearMap.trace ℝ E (S.invSqrt.toLinearMap ∘ₗ
            (M.toLinearMap ∘ₗ S.invSqrt.toLinearMap)) :=
          LinearMap.trace_mul_comm ℝ _ _
      _ = LinearMap.trace ℝ E (S.invSqrt ∘L M ∘L S.invSqrt).toLinearMap := by
          simp only [ContinuousLinearMap.toLinearMap_comp]
  have hdiff_pos : (1 - S.invSqrt ∘L M ∘L S.invSqrt).IsPositive := by
    have h1 : (1 : E →L[ℝ] E) = S.invSqrt ∘L S ∘L S.invSqrt :=
      (ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hSsp).symm
    have hsub : (1 : E →L[ℝ] E) - S.invSqrt ∘L M ∘L S.invSqrt =
        S.invSqrt ∘L (ρ • (1 : E →L[ℝ] E)) ∘L S.invSqrt := by
      nth_rw 1 [h1]
      simp [S, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
    rw [hsub]
    have hρ1 : (ρ • (1 : E →L[ℝ] E)).IsPositive :=
      ContinuousLinearMap.isPositive_one.smul_of_nonneg hρ.le
    have hconj := hρ1.adjoint_conj S.invSqrt
    rwa [ContinuousLinearMap.adjoint_invSqrt] at hconj
  have hdiff_tr : 0 ≤ (Module.finrank ℝ E : ℝ) - opEffectiveDimension M ρ := by
    rw [htr_eq, ← LinearMap.trace_one ℝ E, ← ContinuousLinearMap.toLinearMap_one,
      ← map_sub, ← ContinuousLinearMap.toLinearMap_sub]
    exact hdiff_pos.toLinearMap.trace_nonneg
  linarith

end EffectiveDimension

section OptimalSelectionAndGOptimal

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A canonical regularized $D$-optimal design on a finite nonempty set `A` at level `ρ > 0`. -/
noncomputable def regDOptimalDesign [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) : DiscreteDesign X :=
  Classical.choose (exists_isRegDOptimalDesign_finset φ A hA hρ)

theorem regDOptimalDesign_def [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    regDOptimalDesign φ A hA hρ =
      Classical.choose (exists_isRegDOptimalDesign_finset φ A hA hρ) := rfl

theorem isRegDOptimalDesign_regDOptimalDesign [FiniteDimensional ℝ E] (φ : X → E)
    (A : Finset X) (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    IsRegDOptimalDesign φ (A : Set X) ρ (regDOptimalDesign φ A hA hρ) :=
  Classical.choose_spec (exists_isRegDOptimalDesign_finset φ A hA hρ)

/-- The moment operator `designMomentOp φ (regDOptimalDesign φ A hA hρ)` of the selected
regularized $D$-optimal design on `A`. -/
noncomputable def regDOptimalMomentOp [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) : E →L[ℝ] E :=
  designMomentOp φ (regDOptimalDesign φ A hA hρ)

theorem regDOptimalMomentOp_def [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    regDOptimalMomentOp φ A hA hρ = designMomentOp φ (regDOptimalDesign φ A hA hρ) := rfl

/-- The ridge effective dimension of a finite nonempty candidate set `A` at level `ρ > 0`,
evaluated at its regularized $D$-optimal design. -/
noncomputable def effectiveDimension [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  opEffectiveDimension (regDOptimalMomentOp φ A hA hρ) ρ

theorem effectiveDimension_def [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    effectiveDimension φ A hA hρ = opEffectiveDimension (regDOptimalMomentOp φ A hA hρ) ρ := rfl

theorem effectiveDimension_nonneg [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ effectiveDimension φ A hA hρ :=
  opEffectiveDimension_nonneg (designMomentOp_nonneg φ _) hρ

theorem effectiveDimension_le_finrank [FiniteDimensional ℝ E] (φ : X → E) (A : Finset X)
    (hA : A.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    effectiveDimension φ A hA hρ ≤ Module.finrank ℝ E :=
  opEffectiveDimension_le_finrank (designMomentOp_nonneg φ _) hρ

/-- The minimax $G$-optimal design value
`inf_{supp(ν) ⊆ V} max_{x ∈ V} ⟪φ x, (M(ν) + ρ I)⁻¹ φ x⟫` on a finite nonempty set `V`. -/
noncomputable def gOptimalDesignValue (φ : X → E) (V : Finset X) (hV : V.Nonempty)
    (ρ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ν : DiscreteDesign X, ν.support ⊆ V ∧
    r = V.sup' hV fun x ↦ ⟪φ x, Ring.inverse (regDesignMomentOp φ ρ ν) (φ x)⟫_ℝ}

theorem gOptimalDesignValue_def (φ : X → E) (V : Finset X) (hV : V.Nonempty) (ρ : ℝ) :
    gOptimalDesignValue φ V hV ρ =
      sInf {r : ℝ | ∃ ν : DiscreteDesign X, ν.support ⊆ V ∧
        r = V.sup' hV fun x ↦
          ⟪φ x, Ring.inverse (regDesignMomentOp φ ρ ν) (φ x)⟫_ℝ} := rfl

private lemma inner_ringInverse_regDesignMomentOp_nonneg [FiniteDimensional ℝ E] (φ : X → E)
    {ρ : ℝ} (hρ : 0 < ρ) (ν : DiscreteDesign X) (v : E) :
    0 ≤ ⟪v, Ring.inverse (regDesignMomentOp φ ρ ν) v⟫_ℝ := by
  have := FiniteDimensional.completeSpace ℝ E
  set S := regDesignMomentOp φ ρ ν
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_regDesignMomentOp φ hρ ν
  have hinv_pos : (Ring.inverse S).IsPositive := by
    rw [← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hSsp]
    have h1 := ContinuousLinearMap.isPositive_adjoint_comp_self S.invSqrt
    rwa [ContinuousLinearMap.adjoint_invSqrt] at h1
  exact hinv_pos.inner_nonneg_right v

theorem gOptimalDesignValue_nonneg [FiniteDimensional ℝ E] (φ : X → E) (V : Finset X)
    (hV : V.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ gOptimalDesignValue φ V hV ρ := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨ν, _, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hV
  exact (inner_ringInverse_regDesignMomentOp_nonneg φ hρ ν (φ x₀)).trans
    (Finset.le_sup' (fun x ↦ ⟪φ x, Ring.inverse (regDesignMomentOp φ ρ ν) (φ x)⟫_ℝ) hx₀)

theorem gOptimalDesignValue_le_sup' [FiniteDimensional ℝ E] (φ : X → E) (V : Finset X)
    (hV : V.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) {ν : DiscreteDesign X} (hν : ν.support ⊆ V) :
    gOptimalDesignValue φ V hV ρ ≤
      V.sup' hV fun x ↦ ⟪φ x, Ring.inverse (regDesignMomentOp φ ρ ν) (φ x)⟫_ℝ := by
  refine csInf_le ?_ ⟨ν, hν, rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨μ, _, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hV
  exact (inner_ringInverse_regDesignMomentOp_nonneg φ hρ μ (φ x₀)).trans
    (Finset.le_sup' (fun x ↦ ⟪φ x, Ring.inverse (regDesignMomentOp φ ρ μ) (φ x)⟫_ℝ) hx₀)

theorem le_gOptimalDesignValue (φ : X → E) (V : Finset X) (hV : V.Nonempty)
    (ρ : ℝ) {c : ℝ}
    (hc : ∀ ν : DiscreteDesign X, ν.support ⊆ V →
      c ≤ V.sup' hV fun x ↦ ⟪φ x, Ring.inverse (regDesignMomentOp φ ρ ν) (φ x)⟫_ℝ) :
    c ≤ gOptimalDesignValue φ V hV ρ := by
  obtain ⟨x₀, hx₀⟩ := hV
  refine le_csInf ⟨_, ⟨DiscreteDesign.dirac x₀, by simp [hx₀], rfl⟩⟩ ?_
  rintro r ⟨ν, hν, rfl⟩
  exact hc ν hν

end OptimalSelectionAndGOptimal

/-! ### 6. Two-Dimensional Euclidean Non-Vacuity and Suboptimality Witnesses -/

section FinTwoWitnesses

private noncomputable def stdBasisFinTwo (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i 1

@[simp]
private lemma stdBasisFinTwo_apply (i j : Fin 2) :
    stdBasisFinTwo i j = if i = j then 1 else 0 := by
  simp [stdBasisFinTwo, eq_comm]

private lemma inner_stdBasisFinTwo (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪stdBasisFinTwo i, w⟫_ℝ = w i := by
  simp [stdBasisFinTwo, EuclideanSpace.inner_single_left]

private lemma rankOne_stdBasisFinTwo (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.rankOne ℝ (stdBasisFinTwo i) (stdBasisFinTwo i) w =
      w i • stdBasisFinTwo i := by
  rw [InnerProductSpace.rankOne_apply, inner_stdBasisFinTwo]

private lemma designMomentOp_stdBasis_diag (ν : DiscreteDesign (Fin 2)) :
    designMomentOp stdBasisFinTwo ν = ContinuousLinearMap.diagFinTwo (ν 0) (ν 1) := by
  ext w j
  have hsub : ν.support ⊆ Finset.univ := Finset.subset_univ _
  rw [designMomentOp_eq_sum_of_support_subset stdBasisFinTwo ν hsub]
  simp only [sum_apply, smul_apply, rankOne_stdBasisFinTwo, ContinuousLinearMap.diagFinTwo_apply]
  fin_cases j <;> simp [Fin.sum_univ_two, smul_eq_mul, mul_comm]

private lemma regDesignMomentOp_stdBasis_diag (ρ : ℝ) (ν : DiscreteDesign (Fin 2)) :
    regDesignMomentOp stdBasisFinTwo ρ ν =
      ContinuousLinearMap.diagFinTwo (ν 0 + ρ) (ν 1 + ρ) := by
  ext w j
  rw [regDesignMomentOp_apply, designMomentOp_stdBasis_diag]
  fin_cases j <;> simp [add_mul]

private lemma det_diagFinTwo (d₀ d₁ : ℝ) :
    LinearMap.det (ContinuousLinearMap.diagFinTwo d₀ d₁).toLinearMap = d₀ * d₁ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (ContinuousLinearMap.diagFinTwo d₀ d₁).toLinearMap =
      Matrix.of ![![d₀, 0], ![0, d₁]] := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    fin_cases i <;> fin_cases j <;> simp [b, EuclideanSpace.inner_single_left]
  rw [hmat, Matrix.det_fin_two]
  simp

private lemma ringInverse_diagFinTwo {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    Ring.inverse (ContinuousLinearMap.diagFinTwo d₀ d₁) =
      ContinuousLinearMap.diagFinTwo d₀⁻¹ d₁⁻¹ := by
  let u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ :=
    ⟨ContinuousLinearMap.diagFinTwo d₀ d₁, ContinuousLinearMap.diagFinTwo d₀⁻¹ d₁⁻¹,
      by ext w j; fin_cases j <;> simp [hd₀, hd₁],
      by ext w j; fin_cases j <;> simp [hd₀, hd₁]⟩
  exact Ring.inverse_unit u

/-- Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` with standard basis
`e i = EuclideanSpace.single i 1` and `ρ = 1`: the uniform empirical design `ν_unif` is
regularized $D$-optimal on `Set.univ`, has operator effective dimension `2 / 3`, and strictly
outperforms `DiscreteDesign.dirac 0` (which is not regularized $D$-optimal). -/
theorem witness_regDOptimal_and_effectiveDimension_finTwo :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let ν_unif : DiscreteDesign (Fin 2) := DiscreteDesign.empiricalFin (by norm_num : 0 < 2) id
    IsRegDOptimalDesign e Set.univ 1 ν_unif ∧
      opEffectiveDimension (designMomentOp e ν_unif) 1 = 2 / 3 ∧
      ¬ IsRegDOptimalDesign e Set.univ 1 (DiscreteDesign.dirac 0) := by
  intro e ν_unif
  have he : e = stdBasisFinTwo := rfl
  rw [he]
  have hν_unif_val : ν_unif 0 = 1 / 2 ∧ ν_unif 1 = 1 / 2 := by
    simp [ν_unif, DiscreteDesign.empiricalFin_apply, Fin.sum_univ_two]
  have hdet_unif :
      LinearMap.det (regDesignMomentOp stdBasisFinTwo 1 ν_unif).toLinearMap = 9 / 4 := by
    rw [regDesignMomentOp_stdBasis_diag, det_diagFinTwo, hν_unif_val.1, hν_unif_val.2]
    norm_num
  have hopt : IsRegDOptimalDesign stdBasisFinTwo Set.univ 1 ν_unif := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, fun μ _ ↦ ?_⟩
    have hsum : μ 0 + μ 1 = 1 := by
      have h1 := μ.sum_support_eq_one
      have h2 : ∑ x : Fin 2, μ x = μ 0 + μ 1 := Fin.sum_univ_two _
      rw [← h2, ← h1]
      exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
        simpa [DiscreteDesign.mem_support_iff] using hx).symm
    have hdet_μ : LinearMap.det (regDesignMomentOp stdBasisFinTwo 1 μ).toLinearMap =
        (μ 0 + 1) * (μ 1 + 1) := by
      rw [regDesignMomentOp_stdBasis_diag, det_diagFinTwo]
    have hpos_μ : 0 < (μ 0 + 1) * (μ 1 + 1) := by
      have h0 := μ.apply_nonneg 0
      have h1 := μ.apply_nonneg 1
      positivity
    have hle_prod : (μ 0 + 1) * (μ 1 + 1) ≤ 9 / 4 := by
      nlinarith [sq_nonneg (μ 0 - μ 1)]
    rw [regDOptObjective_def, regDOptObjective_def, hdet_μ, hdet_unif]
    exact Real.log_le_log hpos_μ hle_prod
  have heff : opEffectiveDimension (designMomentOp stdBasisFinTwo ν_unif) 1 = 2 / 3 := by
    rw [opEffectiveDimension_def, designMomentOp_stdBasis_diag, hν_unif_val.1, hν_unif_val.2]
    have hsum_eq : ContinuousLinearMap.diagFinTwo (1 / 2 : ℝ) (1 / 2) +
        (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ContinuousLinearMap.diagFinTwo (3 / 2) (3 / 2) := by
      ext w j
      fin_cases j <;> simp <;> ring
    rw [hsum_eq, ringInverse_diagFinTwo (by norm_num) (by norm_num)]
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
    simp [b, Fin.sum_univ_two, EuclideanSpace.inner_single_left]
    norm_num
  have hbad : ¬ IsRegDOptimalDesign stdBasisFinTwo Set.univ 1 (DiscreteDesign.dirac 0) := by
    intro hdirac
    have hle := hdirac.2 ν_unif (fun _ _ ↦ Set.mem_univ _)
    have hdet_dirac :
        LinearMap.det (regDesignMomentOp stdBasisFinTwo 1 (DiscreteDesign.dirac 0)).toLinearMap =
          2 := by
      rw [regDesignMomentOp_stdBasis_diag, det_diagFinTwo, DiscreteDesign.dirac_apply_self,
        DiscreteDesign.dirac_apply_ne (by decide)]
      norm_num
    rw [regDOptObjective_def, regDOptObjective_def, hdet_unif, hdet_dirac] at hle
    have hlt : (2 : ℝ) < 9 / 4 := by norm_num
    have hlog_lt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hlt
    linarith
  exact ⟨hopt, heff, hbad⟩

end FinTwoWitnesses

end ProbabilityTheory
