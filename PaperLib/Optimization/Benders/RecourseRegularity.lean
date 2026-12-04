module

public import PaperLib.Optimization.Benders.PolyhedralDual
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix

/-!
# Parametric Inequality-Form LP Recourse Continuity and Lipschitz Regularity

Regularity of the parametric inequality-form linear programming recourse value function
`lpRecourseVal M c b = sInf ((c ⬝ᵥ ·) '' {z | M *ᵥ z ≥ b ∧ z ≥ 0})` and its composition with an
affine right-hand side map `x ↦ b₀ + B *ᵥ x` over `ℝ`, proved under standard Lean axioms:

1. **Feasible right-hand side domain**: `lpRecourseFeasibleRhs M` is a convex subset of `m → ℝ`.
2. **Vertex-supremum representation and convexity**: whenever `ineqDualPolyhedron M c` is
   nonempty, `lpRecourseVal M c b` equals the finite vertex supremum over
   `ineqDualVertices M c` on `lpRecourseFeasibleRhs M`, and `lpRecourseVal M c` is convex on
   `lpRecourseFeasibleRhs M`.
3. **Explicit Lipschitz bounds and continuity**: `dualVertLInfBound M c` and `dualVertL1Bound M c`
   give explicit $\ell_1$ and $\ell_\infty$ Lipschitz estimates on `lpRecourseFeasibleRhs M`,
   yielding `LipschitzOnWith (dualVertL1Bound M c) (lpRecourseVal M c) (lpRecourseFeasibleRhs M)`
   and `ContinuousOn (lpRecourseVal M c) (lpRecourseFeasibleRhs M)`.
4. **Affine composition regularity**: `affineRecourseVal M c a₀ d b₀ B` is convex, explicitly
   $\ell_1$-Lipschitz, and continuous on `affineRecourseFeasibleDom M b₀ B`.
5. **Non-vacuity and boundary discontinuity witness**: explicit `Fin 2` instance demonstrating
   non-constancy, Lipschitz continuity on `lpRecourseFeasibleRhs M`, and discontinuity at the
   feasibility boundary when extended outside the feasible domain by `sInf ∅ = 0`.

## Main declarations

- **Feasible RHS domain**: `lpRecourseFeasibleRhs`, `lpRecourseFeasibleRhs_def`,
  `mem_lpRecourseFeasibleRhs_iff`, `convex_lpRecourseFeasibleRhs`.
- **Vertex-supremum formula & convexity**: `lpRecourseVal_eq_sup'_ineqDualVertices`,
  `convexOn_lpRecourseVal`.
- **Lipschitz bounds & continuity**: `dualVertLInfBound`, `dualVertLInfBound_def`,
  `dualVertLInfBound_apply`, `dualVertL1Bound`, `dualVertL1Bound_def`, `dualVertL1Bound_apply`,
  `abs_lpRecourseVal_sub_le_l1`, `abs_lpRecourseVal_sub_le_sup`,
  `lipschitzOnWith_lpRecourseVal`, `continuousOn_lpRecourseVal`.
- **Affine RHS composition**: `affineRecourseVal`, `affineRecourseVal_def`,
  `affineRecourseVal_apply`, `affineRecourseFeasibleDom`, `affineRecourseFeasibleDom_def`,
  `mem_affineRecourseFeasibleDom_iff`, `convex_affineRecourseFeasibleDom`,
  `abs_affineRecourseVal_sub_le_l1`, `continuousOn_affineRecourseVal`,
  `convexOn_affineRecourseVal`.
- **Non-vacuity & sharpness witness**:
  `exists_nontrivial_lpRecourseVal_lipschitz_and_boundary_discontinuity`.
-/

public section

open scoped Matrix NNReal Topology

namespace Optimization

/-! ### 1. Feasible RHS domain -/

section FeasibleRhsDomain

variable {m n : Type*} [Fintype n]

/-- The feasible right-hand side domain of the inequality-form primal LP `M *ᵥ z ≥ b, z ≥ 0`. -/
def lpRecourseFeasibleRhs (M : Matrix m n ℝ) : Set (m → ℝ) :=
  {b | ∃ z : n → ℝ, LinearProgramming.IsIneqPrimalFeasible M b z}

lemma lpRecourseFeasibleRhs_def (M : Matrix m n ℝ) :
    lpRecourseFeasibleRhs M =
      {b | ∃ z : n → ℝ, LinearProgramming.IsIneqPrimalFeasible M b z} := by rfl

@[simp, grind =] lemma mem_lpRecourseFeasibleRhs_iff {M : Matrix m n ℝ} {b : m → ℝ} :
    b ∈ lpRecourseFeasibleRhs M ↔
      ∃ z : n → ℝ, LinearProgramming.IsIneqPrimalFeasible M b z := Iff.rfl

/-- The feasible right-hand side domain `lpRecourseFeasibleRhs M` is convex over `ℝ`. -/
theorem convex_lpRecourseFeasibleRhs (M : Matrix m n ℝ) :
    Convex ℝ (lpRecourseFeasibleRhs M) := by
  intro b₁ hb₁ b₂ hb₂ s t hs ht hst
  rw [mem_lpRecourseFeasibleRhs_iff] at hb₁ hb₂
  rcases hb₁ with ⟨z₁, hz₁⟩
  rcases hb₂ with ⟨z₂, hz₂⟩
  change s • b₁ + t • b₂ ∈ lpRecourseFeasibleRhs M
  rw [mem_lpRecourseFeasibleRhs_iff]
  refine ⟨s • z₁ + t • z₂, LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hz₁.le_mulVec i) hs)
      (mul_le_mul_of_nonneg_left (hz₂.le_mulVec i) ht)
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hz₁.nonneg j)) (mul_nonneg ht (hz₂.nonneg j))

end FeasibleRhsDomain

/-! ### 2. Vertex-supremum formula and convexity -/

section VertexSupremum

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Whenever `ineqDualPolyhedron M c` is nonempty and `b ∈ lpRecourseFeasibleRhs M`,
`lpRecourseVal M c b` equals the finite maximum of `b ⬝ᵥ v` over `v ∈ ineqDualVertices M c`. -/
theorem lpRecourseVal_eq_sup'_ineqDualVertices {M : Matrix m n ℝ} {c : n → ℝ} {b : m → ℝ}
    (hDual : (ineqDualPolyhedron M c).Nonempty) (hb : b ∈ lpRecourseFeasibleRhs M) :
    lpRecourseVal M c b =
      (ineqDualVertices M c).sup' (ineqDualVertices_nonempty_of_nonempty hDual)
        (fun v ↦ b ⬝ᵥ v) := by
  obtain ⟨v, hv, hvOpt, hEq⟩ :=
    exists_mem_ineqDualVertices_lpRecourseVal_eq hDual (mem_lpRecourseFeasibleRhs_iff.mp hb)
  rw [hEq]
  refine le_antisymm (Finset.le_sup' (fun u ↦ b ⬝ᵥ u) hv) (Finset.sup'_le _ _ fun u hu ↦ ?_)
  exact hvOpt.dotProduct_le (mem_ineqDualPolyhedron_iff.mp
    (ineqDualVertices_subset_ineqDualPolyhedron M c hu))

/-- Whenever `ineqDualPolyhedron M c` is nonempty, `lpRecourseVal M c` is convex on the feasible
right-hand side domain `lpRecourseFeasibleRhs M`. -/
theorem convexOn_lpRecourseVal {M : Matrix m n ℝ} {c : n → ℝ}
    (hDual : (ineqDualPolyhedron M c).Nonempty) :
    ConvexOn ℝ (lpRecourseFeasibleRhs M) (lpRecourseVal M c) := by
  refine ⟨convex_lpRecourseFeasibleRhs M, fun b₁ hb₁ b₂ hb₂ s t hs ht hst ↦ ?_⟩
  have hbComb : s • b₁ + t • b₂ ∈ lpRecourseFeasibleRhs M :=
    convex_lpRecourseFeasibleRhs M hb₁ hb₂ hs ht hst
  rw [lpRecourseVal_eq_sup'_ineqDualVertices hDual hbComb,
    lpRecourseVal_eq_sup'_ineqDualVertices hDual hb₁,
    lpRecourseVal_eq_sup'_ineqDualVertices hDual hb₂]
  refine Finset.sup'_le _ _ fun v hv ↦ ?_
  have h₁ : b₁ ⬝ᵥ v ≤
      (ineqDualVertices M c).sup' (ineqDualVertices_nonempty_of_nonempty hDual)
        (fun u ↦ b₁ ⬝ᵥ u) :=
    Finset.le_sup' (fun u ↦ b₁ ⬝ᵥ u) hv
  have h₂ : b₂ ⬝ᵥ v ≤
      (ineqDualVertices M c).sup' (ineqDualVertices_nonempty_of_nonempty hDual)
        (fun u ↦ b₂ ⬝ᵥ u) :=
    Finset.le_sup' (fun u ↦ b₂ ⬝ᵥ u) hv
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hs) (mul_le_mul_of_nonneg_left h₂ ht)

end VertexSupremum

/-! ### 3. Lipschitz constants and continuity -/

section LipschitzContinuity

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Uniform $\ell_\infty$ bound on the dual vertex-generator pool `ineqDualVertices M c`. -/
noncomputable def dualVertLInfBound (M : Matrix m n ℝ) (c : n → ℝ) : ℝ≥0 :=
  (ineqDualVertices M c).sup fun v ↦ Finset.univ.sup fun i ↦ ‖v i‖₊

lemma dualVertLInfBound_def (M : Matrix m n ℝ) (c : n → ℝ) :
    dualVertLInfBound M c =
      (ineqDualVertices M c).sup fun v ↦ Finset.univ.sup fun i ↦ ‖v i‖₊ := by rfl

lemma dualVertLInfBound_apply (M : Matrix m n ℝ) (c : n → ℝ) :
    dualVertLInfBound M c =
      (ineqDualVertices M c).sup fun v ↦ Finset.univ.sup fun i ↦ ‖v i‖₊ := by rfl

/-- Uniform $\ell_1$ bound on the dual vertex-generator pool `ineqDualVertices M c`. -/
noncomputable def dualVertL1Bound (M : Matrix m n ℝ) (c : n → ℝ) : ℝ≥0 :=
  (ineqDualVertices M c).sup fun v ↦ ∑ i : m, ‖v i‖₊

lemma dualVertL1Bound_def (M : Matrix m n ℝ) (c : n → ℝ) :
    dualVertL1Bound M c = (ineqDualVertices M c).sup fun v ↦ ∑ i : m, ‖v i‖₊ := by rfl

lemma dualVertL1Bound_apply (M : Matrix m n ℝ) (c : n → ℝ) :
    dualVertL1Bound M c = (ineqDualVertices M c).sup fun v ↦ ∑ i : m, ‖v i‖₊ := by rfl

private lemma abs_sup'_sub_sup'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f g : α → ℝ) {C : ℝ} (h : ∀ a ∈ s, |f a - g a| ≤ C) :
    |s.sup' hs f - s.sup' hs g| ≤ C := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hSup : s.sup' hs f ≤ s.sup' hs g + C := Finset.sup'_le _ _ fun a ha ↦ by
      have hga : g a ≤ s.sup' hs g := Finset.le_sup' g ha
      have hfa : f a - g a ≤ C := (le_abs_self _).trans (h a ha)
      linarith
    linarith
  · have hSup : s.sup' hs g ≤ s.sup' hs f + C := Finset.sup'_le _ _ fun a ha ↦ by
      have hfa : f a ≤ s.sup' hs f := Finset.le_sup' f ha
      have hga : g a - f a ≤ C :=
        (le_abs_self _).trans ((abs_sub_comm (g a) (f a)).trans_le (h a ha))
      linarith
    linarith

/-- Explicit $\ell_1$-Lipschitz bound for `lpRecourseVal M c` on `lpRecourseFeasibleRhs M` with
constant `dualVertLInfBound M c`. -/
theorem abs_lpRecourseVal_sub_le_l1 {M : Matrix m n ℝ} {c : n → ℝ}
    (hDual : (ineqDualPolyhedron M c).Nonempty)
    {b₁ b₂ : m → ℝ} (hb₁ : b₁ ∈ lpRecourseFeasibleRhs M) (hb₂ : b₂ ∈ lpRecourseFeasibleRhs M) :
    |lpRecourseVal M c b₁ - lpRecourseVal M c b₂| ≤
      (dualVertLInfBound M c : ℝ) * ∑ i : m, |b₁ i - b₂ i| := by
  rw [lpRecourseVal_eq_sup'_ineqDualVertices hDual hb₁,
    lpRecourseVal_eq_sup'_ineqDualVertices hDual hb₂]
  refine abs_sup'_sub_sup'_le (ineqDualVertices_nonempty_of_nonempty hDual) _ _ fun v hv ↦ ?_
  have hDiff : b₁ ⬝ᵥ v - b₂ ⬝ᵥ v = ∑ i : m, (b₁ i - b₂ i) * v i := by
    rw [← sub_dotProduct]
    rfl
  calc
    |b₁ ⬝ᵥ v - b₂ ⬝ᵥ v| = |∑ i : m, (b₁ i - b₂ i) * v i| := by rw [hDiff]
    _ ≤ ∑ i : m, |(b₁ i - b₂ i) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : m, |b₁ i - b₂ i| * |v i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : m, |b₁ i - b₂ i| * (dualVertLInfBound M c : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hCoord : ‖v i‖₊ ≤ Finset.univ.sup fun j : m ↦ ‖v j‖₊ :=
        Finset.le_sup (f := fun j : m ↦ ‖v j‖₊) (Finset.mem_univ i)
      have hVert : (Finset.univ.sup fun j : m ↦ ‖v j‖₊) ≤ dualVertLInfBound M c := by
        rw [dualVertLInfBound_apply]
        exact Finset.le_sup (f := fun u : m → ℝ ↦ Finset.univ.sup fun j : m ↦ ‖u j‖₊) hv
      simpa [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (hCoord.trans hVert)
    _ = (dualVertLInfBound M c : ℝ) * ∑ i : m, |b₁ i - b₂ i| := by
      rw [← Finset.sum_mul, mul_comm]

/-- Explicit $\ell_\infty$-Lipschitz bound for `lpRecourseVal M c` on `lpRecourseFeasibleRhs M`
with constant `dualVertL1Bound M c`. -/
theorem abs_lpRecourseVal_sub_le_sup {M : Matrix m n ℝ} {c : n → ℝ}
    (hDual : (ineqDualPolyhedron M c).Nonempty)
    {b₁ b₂ : m → ℝ} (hb₁ : b₁ ∈ lpRecourseFeasibleRhs M) (hb₂ : b₂ ∈ lpRecourseFeasibleRhs M) :
    |lpRecourseVal M c b₁ - lpRecourseVal M c b₂| ≤
      (dualVertL1Bound M c : ℝ) * ‖b₁ - b₂‖ := by
  rw [lpRecourseVal_eq_sup'_ineqDualVertices hDual hb₁,
    lpRecourseVal_eq_sup'_ineqDualVertices hDual hb₂]
  refine abs_sup'_sub_sup'_le (ineqDualVertices_nonempty_of_nonempty hDual) _ _ fun v hv ↦ ?_
  have hDiff : b₁ ⬝ᵥ v - b₂ ⬝ᵥ v = ∑ i : m, (b₁ i - b₂ i) * v i := by
    rw [← sub_dotProduct]
    rfl
  calc
    |b₁ ⬝ᵥ v - b₂ ⬝ᵥ v| = |∑ i : m, (b₁ i - b₂ i) * v i| := by rw [hDiff]
    _ ≤ ∑ i : m, |(b₁ i - b₂ i) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : m, |b₁ i - b₂ i| * |v i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : m, ‖b₁ - b₂‖ * |v i| := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (b₁ - b₂) i
    _ = (∑ i : m, |v i|) * ‖b₁ - b₂‖ := by
      rw [← Finset.mul_sum, mul_comm]
    _ ≤ (dualVertL1Bound M c : ℝ) * ‖b₁ - b₂‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hVert : (∑ i : m, ‖v i‖₊) ≤ dualVertL1Bound M c := by
        rw [dualVertL1Bound_apply]
        exact Finset.le_sup (f := fun u : m → ℝ ↦ ∑ i : m, ‖u i‖₊) hv
      simpa [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hVert

/-- Whenever `ineqDualPolyhedron M c` is nonempty, `lpRecourseVal M c` is Lipschitz continuous on
`lpRecourseFeasibleRhs M` with Lipschitz constant `dualVertL1Bound M c`. -/
theorem lipschitzOnWith_lpRecourseVal {M : Matrix m n ℝ} {c : n → ℝ}
    (hDual : (ineqDualPolyhedron M c).Nonempty) :
    LipschitzOnWith (dualVertL1Bound M c) (lpRecourseVal M c) (lpRecourseFeasibleRhs M) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro b₁ hb₁ b₂ hb₂
  simpa [Real.dist_eq, dist_eq_norm] using abs_lpRecourseVal_sub_le_sup hDual hb₁ hb₂

/-- Whenever `ineqDualPolyhedron M c` is nonempty, `lpRecourseVal M c` is continuous on the
feasible right-hand side domain `lpRecourseFeasibleRhs M`. -/
theorem continuousOn_lpRecourseVal {M : Matrix m n ℝ} {c : n → ℝ}
    (hDual : (ineqDualPolyhedron M c).Nonempty) :
    ContinuousOn (lpRecourseVal M c) (lpRecourseFeasibleRhs M) :=
  (lipschitzOnWith_lpRecourseVal hDual).continuousOn

end LipschitzContinuity

/-! ### 4. Affine RHS composition -/

section AffineComposition

section AffineDefs

variable {m n ι : Type*} [Fintype n] [Fintype ι]

/-- Parametric affine-recourse objective `a₀ + d ⬝ᵥ x + lpRecourseVal M c (b₀ + B *ᵥ x)`. -/
noncomputable def affineRecourseVal (M : Matrix m n ℝ) (c : n → ℝ) (a₀ : ℝ) (d : ι → ℝ)
    (b₀ : m → ℝ) (B : Matrix m ι ℝ) (x : ι → ℝ) : ℝ :=
  a₀ + d ⬝ᵥ x + lpRecourseVal M c (b₀ + B *ᵥ x)

lemma affineRecourseVal_def (M : Matrix m n ℝ) (c : n → ℝ) (a₀ : ℝ) (d : ι → ℝ)
    (b₀ : m → ℝ) (B : Matrix m ι ℝ) (x : ι → ℝ) :
    affineRecourseVal M c a₀ d b₀ B x =
      a₀ + d ⬝ᵥ x + lpRecourseVal M c (b₀ + B *ᵥ x) := by rfl

lemma affineRecourseVal_apply (M : Matrix m n ℝ) (c : n → ℝ) (a₀ : ℝ)
    (d : ι → ℝ) (b₀ : m → ℝ) (B : Matrix m ι ℝ) (x : ι → ℝ) :
    affineRecourseVal M c a₀ d b₀ B x =
      a₀ + d ⬝ᵥ x + lpRecourseVal M c (b₀ + B *ᵥ x) := by rfl

/-- First-stage domain `{x | b₀ + B *ᵥ x ∈ lpRecourseFeasibleRhs M}` on which the affine recourse
subproblem is primal feasible. -/
def affineRecourseFeasibleDom (M : Matrix m n ℝ) (b₀ : m → ℝ) (B : Matrix m ι ℝ) : Set (ι → ℝ) :=
  {x | b₀ + B *ᵥ x ∈ lpRecourseFeasibleRhs M}

lemma affineRecourseFeasibleDom_def (M : Matrix m n ℝ) (b₀ : m → ℝ) (B : Matrix m ι ℝ) :
    affineRecourseFeasibleDom M b₀ B = {x | b₀ + B *ᵥ x ∈ lpRecourseFeasibleRhs M} := by rfl

@[simp, grind =] lemma mem_affineRecourseFeasibleDom_iff {M : Matrix m n ℝ} {b₀ : m → ℝ}
    {B : Matrix m ι ℝ} {x : ι → ℝ} :
    x ∈ affineRecourseFeasibleDom M b₀ B ↔ b₀ + B *ᵥ x ∈ lpRecourseFeasibleRhs M := Iff.rfl

private noncomputable def affineRhsMap (b₀ : m → ℝ) (B : Matrix m ι ℝ) :
    (ι → ℝ) →ᵃ[ℝ] (m → ℝ) where
  toFun x := b₀ + B *ᵥ x
  linear := Matrix.mulVecLin B
  map_vadd' v x := by
    simp only [vadd_eq_add, Matrix.mulVecLin_apply, Matrix.mulVec_add]
    abel

/-- The affine-recourse feasible domain `affineRecourseFeasibleDom M b₀ B` is convex. -/
theorem convex_affineRecourseFeasibleDom (M : Matrix m n ℝ) (b₀ : m → ℝ) (B : Matrix m ι ℝ) :
    Convex ℝ (affineRecourseFeasibleDom M b₀ B) :=
  (convex_lpRecourseFeasibleRhs M).affine_preimage (affineRhsMap b₀ B)

end AffineDefs

section AffineRegularity

variable {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]

/-- Explicit $\ell_1$-Lipschitz bound for `affineRecourseVal M c a₀ d b₀ B` on
`affineRecourseFeasibleDom M b₀ B`. -/
theorem abs_affineRecourseVal_sub_le_l1 {M : Matrix m n ℝ} {c : n → ℝ} (a₀ : ℝ) (d : ι → ℝ)
    (b₀ : m → ℝ) (B : Matrix m ι ℝ) (hDual : (ineqDualPolyhedron M c).Nonempty)
    {x₁ x₂ : ι → ℝ} (hx₁ : x₁ ∈ affineRecourseFeasibleDom M b₀ B)
    (hx₂ : x₂ ∈ affineRecourseFeasibleDom M b₀ B) :
    |affineRecourseVal M c a₀ d b₀ B x₁ - affineRecourseVal M c a₀ d b₀ B x₂| ≤
      ((Finset.univ.sup (fun j : ι ↦ ‖d j‖₊) +
        dualVertLInfBound M c * Finset.univ.sup (fun j : ι ↦ ∑ i : m, ‖B i j‖₊) : ℝ≥0) : ℝ) *
        ∑ j : ι, |x₁ j - x₂ j| := by
  let L₁ : ℝ≥0 := Finset.univ.sup fun j : ι ↦ ‖d j‖₊
  let L₂ : ℝ≥0 := Finset.univ.sup fun j : ι ↦ ∑ i : m, ‖B i j‖₊
  have hLin : |d ⬝ᵥ x₁ - d ⬝ᵥ x₂| ≤ (L₁ : ℝ) * ∑ j : ι, |x₁ j - x₂ j| := by
    have hDiff : d ⬝ᵥ x₁ - d ⬝ᵥ x₂ = ∑ j : ι, d j * (x₁ j - x₂ j) := by
      rw [← dotProduct_sub]
      rfl
    calc
      |d ⬝ᵥ x₁ - d ⬝ᵥ x₂| = |∑ j : ι, d j * (x₁ j - x₂ j)| := by rw [hDiff]
      _ ≤ ∑ j : ι, |d j * (x₁ j - x₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |d j| * |x₁ j - x₂ j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : ι, (L₁ : ℝ) * |x₁ j - x₂ j| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa [L₁, coe_nnNorm, Real.norm_eq_abs] using
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : ι ↦ ‖d k‖₊) (Finset.mem_univ j))
      _ = (L₁ : ℝ) * ∑ j : ι, |x₁ j - x₂ j| := (Finset.mul_sum _ _ _).symm
  have hB : ∑ i : m, |(b₀ + B *ᵥ x₁) i - (b₀ + B *ᵥ x₂) i| ≤
      (L₂ : ℝ) * ∑ j : ι, |x₁ j - x₂ j| := by
    have hCoord : ∀ i : m,
        |(b₀ + B *ᵥ x₁) i - (b₀ + B *ᵥ x₂) i| ≤ ∑ j : ι, |B i j| * |x₁ j - x₂ j| := by
      intro i
      have hSub : (b₀ + B *ᵥ x₁) i - (b₀ + B *ᵥ x₂) i = ∑ j : ι, B i j * (x₁ j - x₂ j) := by
        rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, ← Pi.sub_apply,
          ← Matrix.mulVec_sub]
        rfl
      calc
        |(b₀ + B *ᵥ x₁) i - (b₀ + B *ᵥ x₂) i| = |∑ j : ι, B i j * (x₁ j - x₂ j)| := by rw [hSub]
        _ ≤ ∑ j : ι, |B i j * (x₁ j - x₂ j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, |B i j| * |x₁ j - x₂ j| := by simp_rw [abs_mul]
    calc
      ∑ i : m, |(b₀ + B *ᵥ x₁) i - (b₀ + B *ᵥ x₂) i|
          ≤ ∑ i : m, ∑ j : ι, |B i j| * |x₁ j - x₂ j| := Finset.sum_le_sum fun i _ ↦ hCoord i
      _ = ∑ j : ι, (∑ i : m, |B i j|) * |x₁ j - x₂ j| := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ ≤ ∑ j : ι, (L₂ : ℝ) * |x₁ j - x₂ j| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hCol : (∑ i : m, ‖B i j‖₊) ≤ L₂ :=
          Finset.le_sup (f := fun k : ι ↦ ∑ i : m, ‖B i k‖₊) (Finset.mem_univ j)
        simpa [L₂, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hCol
      _ = (L₂ : ℝ) * ∑ j : ι, |x₁ j - x₂ j| := (Finset.mul_sum _ _ _).symm
  have hRec :
      |lpRecourseVal M c (b₀ + B *ᵥ x₁) - lpRecourseVal M c (b₀ + B *ᵥ x₂)| ≤
        ((dualVertLInfBound M c : ℝ) * (L₂ : ℝ)) * ∑ j : ι, |x₁ j - x₂ j| := by
    calc
      |lpRecourseVal M c (b₀ + B *ᵥ x₁) - lpRecourseVal M c (b₀ + B *ᵥ x₂)|
          ≤ (dualVertLInfBound M c : ℝ) * ∑ i : m, |(b₀ + B *ᵥ x₁) i - (b₀ + B *ᵥ x₂) i| :=
        abs_lpRecourseVal_sub_le_l1 hDual
          (mem_affineRecourseFeasibleDom_iff.mp hx₁)
          (mem_affineRecourseFeasibleDom_iff.mp hx₂)
      _ ≤ (dualVertLInfBound M c : ℝ) * ((L₂ : ℝ) * ∑ j : ι, |x₁ j - x₂ j|) :=
        mul_le_mul_of_nonneg_left hB (NNReal.coe_nonneg _)
      _ = ((dualVertLInfBound M c : ℝ) * (L₂ : ℝ)) * ∑ j : ι, |x₁ j - x₂ j| :=
        (mul_assoc _ _ _).symm
  calc
    |affineRecourseVal M c a₀ d b₀ B x₁ - affineRecourseVal M c a₀ d b₀ B x₂|
        = |(d ⬝ᵥ x₁ - d ⬝ᵥ x₂) +
            (lpRecourseVal M c (b₀ + B *ᵥ x₁) - lpRecourseVal M c (b₀ + B *ᵥ x₂))| := by
          simp only [affineRecourseVal_apply]
          ring_nf
    _ ≤ |d ⬝ᵥ x₁ - d ⬝ᵥ x₂| +
          |lpRecourseVal M c (b₀ + B *ᵥ x₁) - lpRecourseVal M c (b₀ + B *ᵥ x₂)| := abs_add_le _ _
    _ ≤ (L₁ : ℝ) * ∑ j : ι, |x₁ j - x₂ j| +
          ((dualVertLInfBound M c : ℝ) * (L₂ : ℝ)) * ∑ j : ι, |x₁ j - x₂ j| :=
        add_le_add hLin hRec
    _ = ((L₁ + dualVertLInfBound M c * L₂ : ℝ≥0) : ℝ) * ∑ j : ι, |x₁ j - x₂ j| := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        ring

/-- Whenever `ineqDualPolyhedron M c` is nonempty, `affineRecourseVal M c a₀ d b₀ B` is
continuous on `affineRecourseFeasibleDom M b₀ B`. -/
theorem continuousOn_affineRecourseVal {M : Matrix m n ℝ} {c : n → ℝ} (a₀ : ℝ) (d : ι → ℝ)
    (b₀ : m → ℝ) (B : Matrix m ι ℝ) (hDual : (ineqDualPolyhedron M c).Nonempty) :
    ContinuousOn (affineRecourseVal M c a₀ d b₀ B) (affineRecourseFeasibleDom M b₀ B) := by
  have hLin : Continuous fun x : ι → ℝ ↦ a₀ + d ⬝ᵥ x :=
    continuous_const.add (continuous_const.dotProduct continuous_id)
  have hRhs : Continuous fun x : ι → ℝ ↦ b₀ + B *ᵥ x :=
    continuous_const.add (continuous_const.matrix_mulVec continuous_id)
  have hMaps : Set.MapsTo (fun x : ι → ℝ ↦ b₀ + B *ᵥ x)
      (affineRecourseFeasibleDom M b₀ B) (lpRecourseFeasibleRhs M) :=
    fun _ hx ↦ mem_affineRecourseFeasibleDom_iff.mp hx
  have hComp : ContinuousOn (fun x ↦ lpRecourseVal M c (b₀ + B *ᵥ x))
      (affineRecourseFeasibleDom M b₀ B) :=
    (continuousOn_lpRecourseVal hDual).comp hRhs.continuousOn hMaps
  exact (hLin.continuousOn.add hComp).congr fun x _ ↦ (affineRecourseVal_apply M c a₀ d b₀ B x).symm

/-- Whenever `ineqDualPolyhedron M c` is nonempty, `affineRecourseVal M c a₀ d b₀ B` is convex
on `affineRecourseFeasibleDom M b₀ B`. -/
theorem convexOn_affineRecourseVal {M : Matrix m n ℝ} {c : n → ℝ} (a₀ : ℝ) (d : ι → ℝ)
    (b₀ : m → ℝ) (B : Matrix m ι ℝ) (hDual : (ineqDualPolyhedron M c).Nonempty) :
    ConvexOn ℝ (affineRecourseFeasibleDom M b₀ B) (affineRecourseVal M c a₀ d b₀ B) := by
  have hAff : ConvexOn ℝ (affineRecourseFeasibleDom M b₀ B) (fun x ↦ a₀ + d ⬝ᵥ x) := by
    refine ⟨convex_affineRecourseFeasibleDom M b₀ B, fun x₁ _ x₂ _ s t _ _ hst ↦ ?_⟩
    simp only [smul_eq_mul, dotProduct_add, dotProduct_smul]
    have hEq : a₀ = (s + t) * a₀ := by rw [hst, one_mul]
    linarith
  have hComp : ConvexOn ℝ (affineRecourseFeasibleDom M b₀ B)
      (fun x ↦ lpRecourseVal M c (b₀ + B *ᵥ x)) :=
    (convexOn_lpRecourseVal hDual).comp_affineMap (affineRhsMap b₀ B)
  exact hAff.add hComp

end AffineRegularity

end AffineComposition

/-! ### 5. Non-vacuity and boundary discontinuity witness -/

section Witness

/-- Concrete `Fin 2` witness demonstrating that `lpRecourseVal M c` can be non-constant and
Lipschitz continuous on `lpRecourseFeasibleRhs M` while failing continuity at a boundary point of
`lpRecourseFeasibleRhs M` when extended outside feasibility by `sInf ∅ = 0`. -/
theorem exists_nontrivial_lpRecourseVal_lipschitz_and_boundary_discontinuity :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (c b₁ b₂ : Fin 2 → ℝ),
      (ineqDualPolyhedron M c).Nonempty ∧
      LipschitzOnWith (dualVertL1Bound M c) (lpRecourseVal M c) (lpRecourseFeasibleRhs M) ∧
      b₁ ∈ lpRecourseFeasibleRhs M ∧
      b₂ ∈ lpRecourseFeasibleRhs M ∧
      lpRecourseVal M c b₁ ≠ lpRecourseVal M c b₂ ∧
      b₁ ∈ frontier (lpRecourseFeasibleRhs M) ∧
      ¬ ContinuousAt (lpRecourseVal M c) b₁ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let b₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let b₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  have hDual : (ineqDualPolyhedron M c).Nonempty :=
    ⟨0, zero_mem_ineqDualPolyhedron_of_nonneg fun _ ↦ zero_le_one⟩
  have hLip : LipschitzOnWith (dualVertL1Bound M c) (lpRecourseVal M c) (lpRecourseFeasibleRhs M) :=
    lipschitzOnWith_lpRecourseVal hDual
  have hb₁Feas : LinearProgramming.IsIneqPrimalFeasible M b₁ b₁ :=
    LinearProgramming.isIneqPrimalFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [M, b₁, Matrix.mulVec, dotProduct],
       fun j ↦ by fin_cases j <;> norm_num [b₁]⟩
  have hb₁Mem : b₁ ∈ lpRecourseFeasibleRhs M := ⟨b₁, hb₁Feas⟩
  have hb₂Feas : LinearProgramming.IsIneqPrimalFeasible M b₂ b₂ :=
    LinearProgramming.isIneqPrimalFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [M, b₂, Matrix.mulVec, dotProduct],
       fun j ↦ by fin_cases j <;> norm_num [b₂]⟩
  have hb₂Mem : b₂ ∈ lpRecourseFeasibleRhs M := ⟨b₂, hb₂Feas⟩
  have hVal₁ : lpRecourseVal M c b₁ = 1 := by
    have hOpt : LinearProgramming.IsIneqPrimalOptimal M b₁ c b₁ := by
      rw [LinearProgramming.isIneqPrimalOptimal_iff]
      refine ⟨hb₁Feas, fun z hz ↦ ?_⟩
      have h0 : 1 ≤ z 0 := by
        simpa [M, b₁, Matrix.mulVec, dotProduct] using hz.le_mulVec 0
      have h1 : 0 ≤ z 1 := hz.nonneg 1
      have hc1 : c ⬝ᵥ b₁ = 1 := by norm_num [c, b₁, dotProduct]
      have hcz : c ⬝ᵥ z = z 0 + z 1 := by simp [c, dotProduct]
      linarith
    rw [lpRecourseVal_apply, ← hOpt.dotProduct_eq_sInf]
    norm_num [c, b₁, dotProduct]
  have hVal₂ : lpRecourseVal M c b₂ = 2 := by
    have hOpt : LinearProgramming.IsIneqPrimalOptimal M b₂ c b₂ := by
      rw [LinearProgramming.isIneqPrimalOptimal_iff]
      refine ⟨hb₂Feas, fun z hz ↦ ?_⟩
      have h0 : 2 ≤ z 0 := by
        simpa [M, b₂, Matrix.mulVec, dotProduct] using hz.le_mulVec 0
      have h1 : 0 ≤ z 1 := hz.nonneg 1
      have hc2 : c ⬝ᵥ b₂ = 2 := by norm_num [c, b₂, dotProduct]
      have hcz : c ⬝ᵥ z = z 0 + z 1 := by simp [c, dotProduct]
      linarith
    rw [lpRecourseVal_apply, ← hOpt.dotProduct_eq_sInf]
    norm_num [c, b₂, dotProduct]
  have hNe : lpRecourseVal M c b₁ ≠ lpRecourseVal M c b₂ := by
    rw [hVal₁, hVal₂]
    norm_num
  let u : ℝ → Fin 2 → ℝ := fun ε i ↦ if i = 0 then 1 else ε
  have huInfeas : ∀ ε : ℝ, 0 < ε → u ε ∉ lpRecourseFeasibleRhs M := by
    intro ε hε ⟨z, hz⟩
    have h1 : ε ≤ -z 1 := by
      simpa [M, u, Matrix.mulVec, dotProduct] using hz.le_mulVec 1
    have h2 : 0 ≤ z 1 := hz.nonneg 1
    linarith
  have huTend : Filter.Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 b₁) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [u, b₁]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, u, b₁]
      exact continuousWithinAt_id
  have hb₁Frontier : b₁ ∈ frontier (lpRecourseFeasibleRhs M) := by
    refine ⟨subset_closure hb₁Mem, fun hInt ↦ ?_⟩
    have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ lpRecourseFeasibleRhs M :=
      huTend.eventually (mem_interior_iff_mem_nhds.mp hInt)
    have hIoi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    rcases (hEv.and hIoi).exists with ⟨ε, hMem, hPos⟩
    exact huInfeas ε hPos hMem
  have hNotCont : ¬ ContinuousAt (lpRecourseVal M c) b₁ := by
    intro hCont
    have hLim₁ : Filter.Tendsto (fun ε ↦ lpRecourseVal M c (u ε)) (𝓝[>] (0 : ℝ))
        (𝓝 (lpRecourseVal M c b₁)) := hCont.tendsto.comp huTend
    have hZeroEv : (fun ε ↦ lpRecourseVal M c (u ε)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hEmpty : {z : Fin 2 → ℝ | LinearProgramming.IsIneqPrimalFeasible M (u ε) z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        exact huInfeas ε hε ⟨z, hz⟩
      rw [lpRecourseVal_apply, hEmpty, Set.image_empty, Real.sInf_empty]
    have hLim₀ : Filter.Tendsto (fun ε ↦ lpRecourseVal M c (u ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' hZeroEv.symm
    have hEq : lpRecourseVal M c b₁ = 0 := tendsto_nhds_unique hLim₁ hLim₀
    linarith
  exact ⟨M, c, b₁, b₂, hDual, hLip, hb₁Mem, hb₂Mem, hNe, hb₁Frontier, hNotCont⟩

end Witness

end Optimization
