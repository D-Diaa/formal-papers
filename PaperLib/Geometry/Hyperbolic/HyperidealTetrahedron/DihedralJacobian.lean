module

public import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.Realization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Connected.PathConnected

/-!
# Hyperideal Tetrahedra: Dihedral-Angle Realizability and Luo's Positive-Definite Jacobian

This module establishes the Bao–Bonahon / Fujii dihedral-angle realizability theorem, the explicit
homeomorphism `angleSpace ≃ₜ lengthSpace`, path-connectedness and contractibility of `lengthSpace`,
and Luo's symmetry and strict positive definiteness of the dihedral-angle Jacobian `∂β/∂ℓ` on
`lengthSpace` under standard Lean axioms.

## Main declarations

* **Dihedral angle space**: `angleSpace`, `isOpen_angleSpace`, `convex_angleSpace`,
  `nonempty_angleSpace`, `isPathConnected_angleSpace`, `dihedralMap_mem_angleSpace`,
  `permLengths_mem_angleSpace`.
* **Angle Gram matrix and realizability**: `angleGramMatrix`, `isSymm_angleGramMatrix`,
  `angleGramMatrix_permLengths`, `cofactor_angleGramMatrix_diag_neg`,
  `cofactor_angleGramMatrix_offDiag_gt_sqrt`, `det_angleGramMatrix_neg`.
* **Inverse map and homeomorphism**: `lengthOfAngles`, `gramMatrix_lengthOfAngles`,
  `lengthOfAngles_mem_lengthSpace`, `dihedralMap_lengthOfAngles`, `lengthOfAngles_dihedralMap`,
  `isOpen_lengthSpace`, `continuousOn_dihedralMap`, `continuousOn_lengthOfAngles`,
  `angleLengthHomeomorph`, `nonempty_angleSpace_homeomorph_lengthSpace`,
  `isPathConnected_lengthSpace`, `contractibleSpace_lengthSpace`.
* **Dihedral Jacobian, symmetry, and strict positive definiteness**: `dihedralJacobian`,
  `contDiffAt_dihedralMap`, `differentiableAt_dihedralMap`, `hasFDerivAt_dihedralMap_apply`,
  `hasDerivAt_dihedralMap_comp`, `continuousOn_dihedralJacobian`, `differentiableAt_lengthOfAngles`,
  `dihedralJacobian_mulVec_ne_zero`, `dihedralJacobian_zero_five`, `dihedralJacobian_zero_one`,
  `isSymm_dihedralJacobian`, `dihedralJacobian_regularLengths_diag`,
  `dihedralJacobian_regularLengths_compl`, `dihedralJacobian_regularLengths_adj`,
  `dihedralJacobian_regularLengths_posDef`, `dihedralJacobian_posDef`.

## References

* X. Bao and F. Bonahon, *Hyperideal polyhedra in hyperbolic 3-space*, Bull. Soc. Math. France
  130 (2002), 457–491.
* M. Fujii, *Hyperbolic 3-manifolds with totally geodesic boundary which are decomposed into
  hyperbolic truncated tetrahedra*, Tokyo J. Math. 13 (1990), 353–373.
* F. Luo, *Continuity of the volume of simplices in classical geometry*, Commun. Contemp. Math. 8
  (2006), 411–431.
* F. Luo, *Rigidity of polyhedral surfaces, III*, Geom. Topol. 15 (2011), 2299–2319.
-/

public section

open Matrix Set Filter TauCeti.Hyperboloid
open scoped Topology ContDiff

namespace HyperidealTetrahedron

/-! ### 1. Dihedral angle space -/

/-- The open convex polytope of admissible six-tuples of dihedral angles of a compactly truncated
hyperideal tetrahedron: each angle lies in `(0, π)` and the three angles incident to each vertex
sum to strictly less than `π`. -/
def angleSpace : Set (Fin 6 → ℝ) :=
  {β | (∀ e, β e ∈ Set.Ioo 0 Real.pi) ∧
    β 0 + β 1 + β 2 < Real.pi ∧ β 0 + β 3 + β 4 < Real.pi ∧
    β 1 + β 3 + β 5 < Real.pi ∧ β 2 + β 4 + β 5 < Real.pi}

theorem angleSpace_def :
    angleSpace = {β : Fin 6 → ℝ | (∀ e, β e ∈ Set.Ioo 0 Real.pi) ∧
      β 0 + β 1 + β 2 < Real.pi ∧ β 0 + β 3 + β 4 < Real.pi ∧
      β 1 + β 3 + β 5 < Real.pi ∧ β 2 + β 4 + β 5 < Real.pi} := by rfl

theorem mem_angleSpace {β : Fin 6 → ℝ} :
    β ∈ angleSpace ↔ (∀ e, β e ∈ Set.Ioo 0 Real.pi) ∧
      β 0 + β 1 + β 2 < Real.pi ∧ β 0 + β 3 + β 4 < Real.pi ∧
      β 1 + β 3 + β 5 < Real.pi ∧ β 2 + β 4 + β 5 < Real.pi := Iff.rfl

/-- `angleSpace` is an open subset of `Fin 6 → ℝ`. -/
theorem isOpen_angleSpace : IsOpen angleSpace := by
  have h1 : IsOpen {β : Fin 6 → ℝ | ∀ e, β e ∈ Set.Ioo 0 Real.pi} := by
    rw [show {β : Fin 6 → ℝ | ∀ e, β e ∈ Set.Ioo 0 Real.pi} =
        ⋂ e : Fin 6, (fun β : Fin 6 → ℝ ↦ β e) ⁻¹' Set.Ioo 0 Real.pi by ext; simp]
    exact isOpen_iInter_of_finite fun e ↦ isOpen_Ioo.preimage (continuous_apply e)
  have hsum (a b c : Fin 6) : IsOpen {β : Fin 6 → ℝ | β a + β b + β c < Real.pi} :=
    isOpen_lt (((continuous_apply a).add (continuous_apply b)).add (continuous_apply c))
      continuous_const
  rw [angleSpace_def]
  exact h1.inter ((hsum 0 1 2).inter ((hsum 0 3 4).inter ((hsum 1 3 5).inter (hsum 2 4 5))))

private lemma convex_comb_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact hy
  · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb,
      show (a + b) * c = c by rw [hab, one_mul]]

/-- `angleSpace` is convex in `Fin 6 → ℝ`. -/
theorem convex_angleSpace : Convex ℝ angleSpace := by
  intro β₁ hβ₁ β₂ hβ₂ a b ha hb hab
  rw [mem_angleSpace] at hβ₁ hβ₂ ⊢
  have htri {i j k : Fin 6} (h1 : β₁ i + β₁ j + β₁ k < Real.pi)
      (h2 : β₂ i + β₂ j + β₂ k < Real.pi) :
      (a • β₁ + b • β₂) i + (a • β₁ + b • β₂) j + (a • β₁ + b • β₂) k < Real.pi := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [convex_comb_lt ha hb hab h1 h2]
  exact ⟨fun e ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlo := convex_comb_lt ha hb hab (neg_lt_zero.mpr (hβ₁.1 e).1)
        (neg_lt_zero.mpr (hβ₂.1 e).1)
      exact ⟨by linarith, convex_comb_lt ha hb hab (hβ₁.1 e).2 (hβ₂.1 e).2⟩,
    htri hβ₁.2.1 hβ₂.2.1, htri hβ₁.2.2.1 hβ₂.2.2.1,
    htri hβ₁.2.2.2.1 hβ₂.2.2.2.1, htri hβ₁.2.2.2.2 hβ₂.2.2.2.2⟩

/-- `angleSpace` is nonempty, witnessed by the constant tuple `fun _ ↦ π / 4`. -/
theorem nonempty_angleSpace : angleSpace.Nonempty :=
  ⟨fun _ ↦ Real.pi / 4, by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- `angleSpace` is path-connected. -/
theorem isPathConnected_angleSpace : IsPathConnected angleSpace :=
  convex_angleSpace.isPathConnected nonempty_angleSpace

/-- The dihedral angle map sends `lengthSpace` into `angleSpace`. -/
theorem dihedralMap_mem_angleSpace {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    dihedralMap ℓ ∈ angleSpace := by
  have hs (i j k h : Fin 4) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ h) (h4 : j ≠ k) (h5 : j ≠ h)
      (h6 : k ≠ h) := dihedralAngle_sum_lt_pi hℓ h1 h2 h3 h4 h5 h6
  refine ⟨fun e ↦ by rw [dihedralMap_apply]; exact dihedralAngle_mem_Ioo hℓ (edgePair_ne e),
    by simpa [edgePair_zero, edgePair_one, edgePair_two] using
      hs 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by simpa [edgePair_zero, edgePair_three, edgePair_four, dihedralAngle_comm ℓ 1 0] using
      hs 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by simpa [edgePair_one, edgePair_three, edgePair_five, dihedralAngle_comm ℓ 2 0,
      dihedralAngle_comm ℓ 2 1] using
      hs 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by simpa [edgePair_two, edgePair_four, edgePair_five, dihedralAngle_comm ℓ 3 0,
      dihedralAngle_comm ℓ 3 1, dihedralAngle_comm ℓ 3 2] using
      hs 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma edgeLen_sum_lt_pi_of_mem_angleSpace {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace)
    {i j k h : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hih : i ≠ h)
    (hjk : j ≠ k) (hjh : j ≠ h) (hkh : k ≠ h) :
    edgeLen β i j + edgeLen β i k + edgeLen β i h < Real.pi := by
  rw [mem_angleSpace] at hβ
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases h <;>
    simp_all [edgeLen_def, edgeOfPair_def] <;> linarith

/-- `angleSpace` is invariant under the `S₄` vertex-permutation action `permLengths`. -/
theorem permLengths_mem_angleSpace (σ : Equiv.Perm (Fin 4)) {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    permLengths σ β ∈ angleSpace := by
  have hs (a b c d : Fin 4) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
      (h6 : c ≠ d) := edgeLen_sum_lt_pi_of_mem_angleSpace hβ (σ.injective.ne h1)
    (σ.injective.ne h2) (σ.injective.ne h3) (σ.injective.ne h4) (σ.injective.ne h5)
    (σ.injective.ne h6)
  refine ⟨fun e ↦ by
      rw [permLengths_apply, edgeLen_of_ne β (σ.injective.ne (edgePair_ne e))]
      exact (mem_angleSpace.mp hβ).1 _,
    by simpa [edgePair_zero, edgePair_one, edgePair_two] using
      hs 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by simpa [edgePair_zero, edgePair_three, edgePair_four, edgeLen_comm β (σ 1) (σ 0)] using
      hs 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by simpa [edgePair_one, edgePair_three, edgePair_five, edgeLen_comm β (σ 2) (σ 0),
      edgeLen_comm β (σ 2) (σ 1)] using
      hs 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by simpa [edgePair_two, edgePair_four, edgePair_five, edgeLen_comm β (σ 3) (σ 0),
      edgeLen_comm β (σ 3) (σ 1), edgeLen_comm β (σ 3) (σ 2)] using
      hs 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ### 2. Angle Gram matrix and Bao–Bonahon / Fujii realizability -/

/-- The `4 × 4` symmetric dihedral-angle Gram matrix of a six-tuple `β : Fin 6 → ℝ`: ones on the
diagonal and `-cos(β_{complEdge e})` at off-diagonal pair `edgePair e`. -/
noncomputable def angleGramMatrix (β : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.unitDiagSymm4 (-Real.cos (β 5)) (-Real.cos (β 4)) (-Real.cos (β 3))
    (-Real.cos (β 2)) (-Real.cos (β 1)) (-Real.cos (β 0))

theorem angleGramMatrix_def (β : Fin 6 → ℝ) :
    angleGramMatrix β =
      Matrix.unitDiagSymm4 (-Real.cos (β 5)) (-Real.cos (β 4)) (-Real.cos (β 3))
        (-Real.cos (β 2)) (-Real.cos (β 1)) (-Real.cos (β 0)) := by
  rfl

@[simp, grind =]
theorem angleGramMatrix_apply_same (β : Fin 6 → ℝ) (i : Fin 4) :
    angleGramMatrix β i i = 1 := by
  rw [angleGramMatrix_def]; fin_cases i <;> simp

/-- `angleGramMatrix β` is symmetric. -/
theorem isSymm_angleGramMatrix (β : Fin 6 → ℝ) : (angleGramMatrix β).IsSymm := by
  rw [angleGramMatrix_def]; exact Matrix.isSymm_unitDiagSymm4 _ _ _ _ _ _

theorem angleGramMatrix_apply_of_ne (β : Fin 6 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    angleGramMatrix β i j = -Real.cos (edgeLen β (finFourCompl i j).1 (finFourCompl i j).2) := by
  suffices ∀ {a b : Fin 4}, a < b →
      angleGramMatrix β a b = -Real.cos (edgeLen β (finFourCompl a b).1 (finFourCompl a b).2) by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact this hlt
    · have hsym : angleGramMatrix β i j = angleGramMatrix β j i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (isSymm_angleGramMatrix β).eq j) i
      rw [hsym, finFourCompl_comm, this hgt]
  intro a b hab; rw [angleGramMatrix_def]
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
    simp [finFourCompl_zero_one, finFourCompl_zero_two, finFourCompl_zero_three,
      finFourCompl_one_two, finFourCompl_one_three, finFourCompl_two_three,
      edgeLen_def, edgeOfPair_def]

/-- `angleGramMatrix` is `S₄`-equivariant under `permLengths`. -/
theorem angleGramMatrix_permLengths (σ : Equiv.Perm (Fin 4)) (β : Fin 6 → ℝ) :
    angleGramMatrix (permLengths σ β) = (angleGramMatrix β).submatrix σ σ := by
  ext i j; rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [angleGramMatrix_apply_of_ne _ hij, angleGramMatrix_apply_of_ne _ (σ.injective.ne hij),
      edgeLen_permLengths]
    rcases finFourCompl_map_perm σ hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, edgeLen_comm]

private lemma cos_gt_sin_mul_sin_sub_cos_mul_cos {a b c : ℝ}
    (ha : a ∈ Set.Ioo 0 Real.pi) (hb : b ∈ Set.Ioo 0 Real.pi) (hc : c ∈ Set.Ioo 0 Real.pi)
    (hsum : a + b + c < Real.pi) :
    Real.sin a * Real.sin b - Real.cos a * Real.cos b < Real.cos c := by
  have h1 : Real.cos (Real.pi - (a + b)) < Real.cos c :=
    Real.strictAntiOn_cos ⟨hc.1.le, hc.2.le⟩ ⟨by linarith [hc.1, hsum], by linarith [ha.1, hb.1]⟩
      (by linarith)
  rw [Real.cos_pi_sub, Real.cos_add] at h1
  linarith

private lemma cofactor_angleGramMatrix_zero_zero_neg {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    (angleGramMatrix β).cofactor 0 0 < 0 := by
  rw [mem_angleSpace] at hβ
  have hcos := cos_gt_sin_mul_sin_sub_cos_mul_cos (hβ.1 0) (hβ.1 1) (hβ.1 2) hβ.2.1
  have hs0 : 0 < Real.sin (β 0) := Real.sin_pos_of_pos_of_lt_pi (hβ.1 0).1 (hβ.1 0).2
  have hs1 : 0 < Real.sin (β 1) := Real.sin_pos_of_pos_of_lt_pi (hβ.1 1).1 (hβ.1 1).2
  rw [angleGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero]
  have hid : 1 - (-Real.cos (β 2)) ^ 2 - (-Real.cos (β 1)) ^ 2 - (-Real.cos (β 0)) ^ 2 +
      2 * -Real.cos (β 2) * -Real.cos (β 1) * -Real.cos (β 0) =
      (Real.sin (β 0) * Real.sin (β 1)) ^ 2 -
        (Real.cos (β 2) + Real.cos (β 0) * Real.cos (β 1)) ^ 2 := by
    rw [mul_pow]; linear_combination
      -(1 - Real.cos (β 1) ^ 2) * Real.sin_sq_add_cos_sq (β 0) -
      Real.sin (β 0) ^ 2 * Real.sin_sq_add_cos_sq (β 1)
  rw [hid]; nlinarith [mul_pos hs0 hs1]

/-- For every `β ∈ angleSpace`, all four diagonal cofactors of `angleGramMatrix β` are negative. -/
theorem cofactor_angleGramMatrix_diag_neg {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) (i : Fin 4) :
    (angleGramMatrix β).cofactor i i < 0 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have h := cofactor_angleGramMatrix_zero_zero_neg (permLengths_mem_angleSpace σ hβ)
  rw [angleGramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self,
    Matrix.submatrix_apply] at h
  simpa [σ] using h

private lemma cofactor_angleGramMatrix_zero_one_gt_sqrt {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    Real.sqrt ((angleGramMatrix β).cofactor 0 0 * (angleGramMatrix β).cofactor 1 1) <
      (angleGramMatrix β).cofactor 0 1 := by
  rw [mem_angleSpace] at hβ
  set c0 := Real.cos (β 0); set s0 := Real.sin (β 0); set c1 := Real.cos (β 1)
  set s1 := Real.sin (β 1); set c2 := Real.cos (β 2); set c3 := Real.cos (β 3)
  set s3 := Real.sin (β 3); set c4 := Real.cos (β 4); set c5 := Real.cos (β 5)
  have hs (k : Fin 6) : 0 < Real.sin (β k) := Real.sin_pos_of_pos_of_lt_pi (hβ.1 k).1 (hβ.1 k).2
  have hsc (k : Fin 6) : Real.sin (β k) ^ 2 = 1 - Real.cos (β k) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (β k)]
  have h2 := cos_gt_sin_mul_sin_sub_cos_mul_cos (hβ.1 0) (hβ.1 1) (hβ.1 2) hβ.2.1
  have h4 := cos_gt_sin_mul_sin_sub_cos_mul_cos (hβ.1 0) (hβ.1 3) (hβ.1 4) hβ.2.2.1
  have h5 := cos_gt_sin_mul_sin_sub_cos_mul_cos (hβ.1 1) (hβ.1 3) (hβ.1 5) hβ.2.2.2.1
  set p := c2 + c0 * c1; set x := s0 * s1; set q := c4 + c0 * c3; set y := s0 * s3
  have hx : 0 < x := mul_pos (hs 0) (hs 1); have hy : 0 < y := mul_pos (hs 0) (hs 3)
  have hp : x < p := by dsimp [p, x]; linarith
  have hq : y < q := by dsimp [q, y]; linarith
  have hC00 : (angleGramMatrix β).cofactor 0 0 = x ^ 2 - p ^ 2 := by
    rw [angleGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_zero]
    dsimp [x, p]; rw [mul_pow, hsc 0, hsc 1]; ring
  have hC11 : (angleGramMatrix β).cofactor 1 1 = y ^ 2 - q ^ 2 := by
    rw [angleGramMatrix_def, Matrix.cofactor_unitDiagSymm4_one_one]
    dsimp [y, q]; rw [mul_pow, hsc 0, hsc 3]; ring
  have hC01_gt : p * q + x * y < (angleGramMatrix β).cofactor 0 1 := by
    rw [angleGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_one]
    have hmul := mul_lt_mul_of_pos_left h5 (sq_pos_of_pos (hs 0))
    have hdiff : -(-c5) + (-c4) * (-c2) + (-c3) * (-c1) - (-c4) * (-c1) * (-c0) -
        (-c3) * (-c2) * (-c0) + (-c5) * (-c0) ^ 2 - (p * q + x * y) =
        s0 ^ 2 * c5 - s0 ^ 2 * (s1 * s3 - c1 * c3) := by
      dsimp [p, q, x, y]; linear_combination (-c5 - c1 * c3) * hsc 0
    linarith
  have hp_pos : 0 < p := lt_trans hx hp; have hq_pos : 0 < q := lt_trans hy hq
  have hpqxy_pos : 0 < p * q + x * y := add_pos (mul_pos hp_pos hq_pos) (mul_pos hx hy)
  have hsq : (p ^ 2 - x ^ 2) * (q ^ 2 - y ^ 2) < (p * q + x * y) ^ 2 := by
    nlinarith [sq_pos_of_pos (add_pos (mul_pos hp_pos hy) (mul_pos hq_pos hx))]
  rw [show (angleGramMatrix β).cofactor 0 0 * (angleGramMatrix β).cofactor 1 1 =
      (p ^ 2 - x ^ 2) * (q ^ 2 - y ^ 2) by rw [hC00, hC11]; ring]
  exact lt_trans ((Real.sqrt_lt' hpqxy_pos).mpr hsq) hC01_gt

private lemma exists_perm_zero_one {i j : Fin 4} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  refine ⟨(Equiv.swap 1 (τ.symm j)).trans τ, ?_, by simp [Equiv.trans_apply]⟩
  have hne : τ.symm j ≠ 0 := fun h0 ↦ hij (by simpa [τ] using (congrArg τ h0).symm)
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm]; simp [τ]

/-- For every `β ∈ angleSpace` and `i ≠ j`, the off-diagonal cofactor
`(angleGramMatrix β).cofactor i j` strictly exceeds `√(C_{ii} C_{jj})`. -/
theorem cofactor_angleGramMatrix_offDiag_gt_sqrt {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace)
    {i j : Fin 4} (hij : i ≠ j) :
    Real.sqrt ((angleGramMatrix β).cofactor i i * (angleGramMatrix β).cofactor j j) <
      (angleGramMatrix β).cofactor i j := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hij
  have h := cofactor_angleGramMatrix_zero_one_gt_sqrt (permLengths_mem_angleSpace σ hβ)
  rw [angleGramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self] at h
  simpa [Matrix.submatrix_apply, hσ0, hσ1] using h

/-- For every `β ∈ angleSpace`, `angleGramMatrix β` has strictly negative determinant. -/
theorem det_angleGramMatrix_neg {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    (angleGramMatrix β).det < 0 := by
  have hjac : (angleGramMatrix β).cofactor 0 0 * (angleGramMatrix β).cofactor 1 1 -
      (angleGramMatrix β).cofactor 0 1 ^ 2 =
      (angleGramMatrix β).det * (1 - (-Real.cos (β 0)) ^ 2) := by
    rw [angleGramMatrix_def]; exact Matrix.jacobi_unitDiagSymm4_zero_one _ _ _ _ _ _
  have hs0 : 0 < Real.sin (β 0) :=
    Real.sin_pos_of_pos_of_lt_pi ((mem_angleSpace.mp hβ).1 0).1 ((mem_angleSpace.mp hβ).1 0).2
  have h1c : 1 - (-Real.cos (β 0)) ^ 2 = Real.sin (β 0) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (β 0)]
  have hlt := cofactor_angleGramMatrix_offDiag_gt_sqrt hβ (by decide : (0 : Fin 4) ≠ 1)
  have hprod_pos : 0 < (angleGramMatrix β).cofactor 0 0 * (angleGramMatrix β).cofactor 1 1 :=
    mul_pos_of_neg_of_neg (cofactor_angleGramMatrix_diag_neg hβ 0)
      (cofactor_angleGramMatrix_diag_neg hβ 1)
  have hsq : (angleGramMatrix β).cofactor 0 0 * (angleGramMatrix β).cofactor 1 1 <
      (angleGramMatrix β).cofactor 0 1 ^ 2 := by
    nlinarith [Real.sq_sqrt hprod_pos.le, Real.sqrt_nonneg
      ((angleGramMatrix β).cofactor 0 0 * (angleGramMatrix β).cofactor 1 1)]
  rw [h1c] at hjac; nlinarith [sq_pos_of_pos hs0]

/-! ### 3. Inverse map `lengthOfAngles` and homeomorphism `angleSpace ≃ₜ lengthSpace` -/

/-- Inverse of `dihedralMap` on `angleSpace`: recovers the six edge lengths of a compactly
truncated hyperideal tetrahedron from the cofactors of `angleGramMatrix β`. -/
noncomputable def lengthOfAngles (β : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun e ↦ Real.arcosh ((angleGramMatrix β).cofactor (edgePair e).1 (edgePair e).2 /
    Real.sqrt ((angleGramMatrix β).cofactor (edgePair e).1 (edgePair e).1 *
      (angleGramMatrix β).cofactor (edgePair e).2 (edgePair e).2))

theorem lengthOfAngles_def (β : Fin 6 → ℝ) :
    lengthOfAngles β = fun e ↦ Real.arcosh
      ((angleGramMatrix β).cofactor (edgePair e).1 (edgePair e).2 /
        Real.sqrt ((angleGramMatrix β).cofactor (edgePair e).1 (edgePair e).1 *
          (angleGramMatrix β).cofactor (edgePair e).2 (edgePair e).2)) := by rfl

@[simp, grind =]
theorem lengthOfAngles_apply (β : Fin 6 → ℝ) (e : Fin 6) :
    lengthOfAngles β e = Real.arcosh
      ((angleGramMatrix β).cofactor (edgePair e).1 (edgePair e).2 /
        Real.sqrt ((angleGramMatrix β).cofactor (edgePair e).1 (edgePair e).1 *
          (angleGramMatrix β).cofactor (edgePair e).2 (edgePair e).2)) := by rfl

private lemma one_lt_angleGramMatrix_cofactor_ratio {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace)
    {i j : Fin 4} (hij : i ≠ j) :
    1 < (angleGramMatrix β).cofactor i j /
      Real.sqrt ((angleGramMatrix β).cofactor i i * (angleGramMatrix β).cofactor j j) :=
  (one_lt_div (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (cofactor_angleGramMatrix_diag_neg hβ i)
    (cofactor_angleGramMatrix_diag_neg hβ j)))).mpr
    (cofactor_angleGramMatrix_offDiag_gt_sqrt hβ hij)

private lemma edgeLen_lengthOfAngles {β : Fin 6 → ℝ} {i j : Fin 4} (hij : i ≠ j) :
    edgeLen (lengthOfAngles β) i j =
      Real.arcosh ((angleGramMatrix β).cofactor i j /
        Real.sqrt ((angleGramMatrix β).cofactor i i * (angleGramMatrix β).cofactor j j)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [edgeLen_of_ne _ hij, lengthOfAngles_apply, edgePair_edgeIndexOfNe hlt]
  · rw [edgeLen_comm, edgeLen_of_ne _ hij.symm, lengthOfAngles_apply,
      edgePair_edgeIndexOfNe hgt, (isSymm_angleGramMatrix β).cofactor_apply i j, mul_comm]

private lemma neg_div_sqrt_self_mul_self {x : ℝ} (hx : x < 0) :
    -x / Real.sqrt (x * x) = 1 := by
  have hpos : 0 < -x := neg_pos.mpr hx
  rw [show x * x = (-x) ^ 2 by ring, Real.sqrt_sq hpos.le, div_self hpos.ne']

private lemma inv_eq_det_inv_smul_cofactor {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N.IsSymm) :
    N⁻¹ = N.det⁻¹ • N.cofactor := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.cofactor_eq_adjugate_of_isSymm hN]

private lemma diag_mul_inv_mul_diag_apply {N : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : N.IsSymm) (hdet : N.det < 0) (hdiag : ∀ i, N.cofactor i i < 0) (i j : Fin 4) :
    (Matrix.diagonal (fun k ↦ 1 / Real.sqrt (N.cofactor k k / N.det)) * N⁻¹ *
      Matrix.diagonal (fun k ↦ 1 / Real.sqrt (N.cofactor k k / N.det))) i j =
    -(N.cofactor i j) / Real.sqrt (N.cofactor i i * N.cofactor j j) := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, inv_eq_det_inv_smul_cofactor hN,
    Matrix.smul_apply, smul_eq_mul]
  have hqi := div_pos_of_neg_of_neg (hdiag i) hdet
  have hqj := div_pos_of_neg_of_neg (hdiag j) hdet
  have hsq : Real.sqrt (N.cofactor i i / N.det) * Real.sqrt (N.cofactor j j / N.det) =
      Real.sqrt (N.cofactor i i * N.cofactor j j) / (-N.det) := by
    rw [← Real.sqrt_mul hqi.le, show (N.cofactor i i / N.det) * (N.cofactor j j / N.det) =
        (N.cofactor i i * N.cofactor j j) / (-N.det) ^ 2 by field_simp [hdet.ne],
      Real.sqrt_div (mul_pos_of_neg_of_neg (hdiag i) (hdiag j)).le,
      Real.sqrt_sq (neg_pos.mpr hdet).le]
  have hne_i : Real.sqrt (N.cofactor i i / N.det) ≠ 0 := (Real.sqrt_pos.mpr hqi).ne'
  have hne_j : Real.sqrt (N.cofactor j j / N.det) ≠ 0 := (Real.sqrt_pos.mpr hqj).ne'
  have hne_p : Real.sqrt (N.cofactor i i * N.cofactor j j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (hdiag i) (hdiag j))).ne'
  rw [show 1 / Real.sqrt (N.cofactor i i / N.det) * (N.det⁻¹ * N.cofactor i j) *
      (1 / Real.sqrt (N.cofactor j j / N.det)) = N.cofactor i j / (N.det *
        (Real.sqrt (N.cofactor i i / N.det) * Real.sqrt (N.cofactor j j / N.det))) by
      field_simp [hdet.ne, hne_i, hne_j], hsq]
  field_simp [hdet.ne, hne_p]

/-- For `β ∈ angleSpace`, the edge-length Gram matrix `gramMatrix (lengthOfAngles β)` is the
diagonal rescaling `D * (angleGramMatrix β)⁻¹ * D`. -/
theorem gramMatrix_lengthOfAngles {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    gramMatrix (lengthOfAngles β) =
      Matrix.diagonal (fun i ↦ 1 / Real.sqrt ((angleGramMatrix β).cofactor i i /
          (angleGramMatrix β).det)) *
        (angleGramMatrix β)⁻¹ *
      Matrix.diagonal (fun i ↦ 1 / Real.sqrt ((angleGramMatrix β).cofactor i i /
          (angleGramMatrix β).det)) := by
  ext i j
  rw [diag_mul_inv_mul_diag_apply (isSymm_angleGramMatrix β) (det_angleGramMatrix_neg hβ)
    (cofactor_angleGramMatrix_diag_neg hβ) i j]
  by_cases hij : i = j
  · subst hij
    rw [gramMatrix_apply_same, neg_div_sqrt_self_mul_self (cofactor_angleGramMatrix_diag_neg hβ i)]
  · rw [gramMatrix_apply_of_ne _ hij, edgeLen_lengthOfAngles hij,
      Real.cosh_arcosh (one_lt_angleGramMatrix_cofactor_ratio hβ hij).le, neg_div]

private lemma angleGramMatrix_dihedralMap {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    angleGramMatrix (dihedralMap ℓ) =
      Matrix.diagonal (fun i ↦ 1 / Real.sqrt ((gramMatrix ℓ).cofactor i i /
          (gramMatrix ℓ).det)) *
        (gramMatrix ℓ)⁻¹ *
      Matrix.diagonal (fun i ↦ 1 / Real.sqrt ((gramMatrix ℓ).cofactor i i /
          (gramMatrix ℓ).det)) := by
  have hdet : (gramMatrix ℓ).det < 0 := by
    have h := (mem_lengthSpace.mp hℓ).2; rw [gramNegDet_def] at h; linarith
  ext i j
  rw [diag_mul_inv_mul_diag_apply (isSymm_gramMatrix ℓ) hdet (cofactor_gramMatrix_diag_neg ℓ) i j]
  by_cases hij : i = j
  · subst hij
    rw [angleGramMatrix_apply_same, neg_div_sqrt_self_mul_self (cofactor_gramMatrix_diag_neg ℓ i)]
  · rw [angleGramMatrix_apply_of_ne _ hij]
    set c := (finFourCompl i j).1; set d := (finFourCompl i j).2
    have hc := finFourCompl_ne_left hij; have hd := finFourCompl_ne_right hij
    have hcd : c ≠ d := finFourCompl_fst_ne_snd hij
    have hedg : edgeLen (dihedralMap ℓ) c d = dihedralAngle ℓ c d := by
      rcases lt_or_gt_of_ne hcd with hlt | hgt
      · rw [edgeLen_of_ne _ hcd, dihedralMap_apply, edgePair_edgeIndexOfNe hlt]
      · rw [edgeLen_comm, edgeLen_of_ne _ hcd.symm, dihedralMap_apply,
          edgePair_edgeIndexOfNe hgt, dihedralAngle_comm]
    rw [hedg, cos_dihedralAngle hℓ hij hc.1.symm hd.1.symm hc.2.symm hd.2.symm hcd, neg_div]

private lemma cofactor_ratio_of_diag_inv_diag {M N : Matrix (Fin 4) (Fin 4) ℝ} {d : Fin 4 → ℝ}
    (hM : M = Matrix.diagonal d * N⁻¹ * Matrix.diagonal d)
    (hN : N.IsSymm) (hNdiag : ∀ i, N i i = 1) (hNdet : N.det < 0) (hd : ∀ i, 0 < d i) :
    M.det < 0 ∧
      ∀ i j, -(M.cofactor i j) / Real.sqrt (M.cofactor i i * M.cofactor j j) = N i j := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have hDdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i
  have hMdet : M.det < 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      show (Matrix.diagonal d).det * N.det⁻¹ * (Matrix.diagonal d).det =
        (Matrix.diagonal d).det ^ 2 * N.det⁻¹ by ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hDdet) (inv_neg''.mpr hNdet)
  have hMsymm : M.IsSymm := by
    rw [hM, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_nonsing_inv, hN.eq, Matrix.mul_assoc]
  have hMinv : M⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) * N * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    have hDmul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [hd_ne]
      · simp [hij]
    apply Matrix.inv_eq_right_inv; rw [hM]
    calc Matrix.diagonal d * N⁻¹ * Matrix.diagonal d *
          (Matrix.diagonal (fun i ↦ (d i)⁻¹) * N * Matrix.diagonal (fun i ↦ (d i)⁻¹))
        = Matrix.diagonal d * (N⁻¹ * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
            N)) * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hDmul, Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNdet.ne),
            Matrix.mul_one, hDmul]
  refine ⟨hMdet, fun i j ↦ ?_⟩
  have hC (a b : Fin 4) : M.cofactor a b = M.det * ((d a)⁻¹ * N a b * (d b)⁻¹) := by
    have h1 := congrFun (congrFun hMinv a) b
    rw [inv_eq_det_inv_smul_cofactor hMsymm, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have h2 := congrArg (M.det * ·) h1
    rwa [← mul_assoc, mul_inv_cancel₀ hMdet.ne, one_mul] at h2
  have hpos_ij : 0 < (-M.det) * (d i)⁻¹ * (d j)⁻¹ :=
    mul_pos (mul_pos (neg_pos.mpr hMdet) (inv_pos.mpr (hd i))) (inv_pos.mpr (hd j))
  have hsq : Real.sqrt (M.cofactor i i * M.cofactor j j) = (-M.det) * (d i)⁻¹ * (d j)⁻¹ := by
    rw [hC i i, hC j j, hNdiag i, hNdiag j,
      show M.det * ((d i)⁻¹ * 1 * (d i)⁻¹) * (M.det * ((d j)⁻¹ * 1 * (d j)⁻¹)) =
        ((-M.det) * (d i)⁻¹ * (d j)⁻¹) ^ 2 by ring, Real.sqrt_sq hpos_ij.le]
  rw [hC i j, hsq]; field_simp [hMdet.ne, hd_ne i, hd_ne j, hpos_ij.ne']

private lemma cofactor_ratio_gramMatrix_lengthOfAngles {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    (gramMatrix (lengthOfAngles β)).det < 0 ∧
      ∀ i j, -((gramMatrix (lengthOfAngles β)).cofactor i j) /
        Real.sqrt ((gramMatrix (lengthOfAngles β)).cofactor i i *
          (gramMatrix (lengthOfAngles β)).cofactor j j) = angleGramMatrix β i j :=
  cofactor_ratio_of_diag_inv_diag (gramMatrix_lengthOfAngles hβ) (isSymm_angleGramMatrix β)
    (angleGramMatrix_apply_same β) (det_angleGramMatrix_neg hβ) fun i ↦
    div_pos one_pos (Real.sqrt_pos.mpr (div_pos_of_neg_of_neg
      (cofactor_angleGramMatrix_diag_neg hβ i) (det_angleGramMatrix_neg hβ)))

/-- `lengthOfAngles` maps `angleSpace` into `lengthSpace`. -/
theorem lengthOfAngles_mem_lengthSpace {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    lengthOfAngles β ∈ lengthSpace := by
  rw [mem_lengthSpace]
  refine ⟨fun e ↦ Real.arcosh_pos (one_lt_angleGramMatrix_cofactor_ratio hβ (edgePair_ne e)), ?_⟩
  have h := (cofactor_ratio_gramMatrix_lengthOfAngles hβ).1; rw [gramNegDet_def]; linarith

/-- `dihedralMap` is a left inverse to `lengthOfAngles` on `angleSpace`. -/
theorem dihedralMap_lengthOfAngles {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    dihedralMap (lengthOfAngles β) = β := by
  have hℓ := lengthOfAngles_mem_lengthSpace hβ
  have hratio := (cofactor_ratio_gramMatrix_lengthOfAngles hβ).2
  funext e; rw [dihedralMap_apply]
  set a := (finFourCompl (edgePair e).1 (edgePair e).2).1
  set b := (finFourCompl (edgePair e).1 (edgePair e).2).2
  have ha := finFourCompl_ne_left (edgePair_ne e); have hb := finFourCompl_ne_right (edgePair_ne e)
  have hab : a ≠ b := finFourCompl_fst_ne_snd (edgePair_ne e)
  have hcos1 : Real.cos (dihedralAngle (lengthOfAngles β) (edgePair e).1 (edgePair e).2) =
      -(angleGramMatrix β a b) := by
    rw [cos_dihedralAngle hℓ hab ha.1 ha.2 hb.1 hb.2 (edgePair_ne e)]
    have hr := hratio a b; rw [neg_div] at hr; linarith
  have hcos2 : -(angleGramMatrix β a b) = Real.cos (β e) := by
    rw [angleGramMatrix_apply_of_ne β hab, neg_neg, finFourCompl_invol (edgePair_ne e),
      min_eq_left (edgePair_lt e).le, max_eq_right (edgePair_lt e).le, edgeLen_edgePair]
  have h1 := dihedralAngle_mem_Ioo hℓ (edgePair_ne e); have h2 := (mem_angleSpace.mp hβ).1 e
  exact Real.injOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ (hcos1.trans hcos2)

/-- `lengthOfAngles` is a left inverse to `dihedralMap` on `lengthSpace`. -/
theorem lengthOfAngles_dihedralMap {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    lengthOfAngles (dihedralMap ℓ) = ℓ := by
  have hdet : (gramMatrix ℓ).det < 0 := by
    have h := (mem_lengthSpace.mp hℓ).2; rw [gramNegDet_def] at h; linarith
  have hratio := (cofactor_ratio_of_diag_inv_diag (angleGramMatrix_dihedralMap hℓ)
    (isSymm_gramMatrix ℓ) (gramMatrix_apply_same ℓ) hdet fun i ↦ div_pos one_pos (Real.sqrt_pos.mpr
      (div_pos_of_neg_of_neg (cofactor_gramMatrix_diag_neg ℓ i) hdet))).2
  funext e; rw [lengthOfAngles_apply]
  have hr := hratio (edgePair e).1 (edgePair e).2
  rw [gramMatrix_apply_of_ne ℓ (edgePair_ne e), edgeLen_edgePair, neg_div] at hr
  rw [show (angleGramMatrix (dihedralMap ℓ)).cofactor (edgePair e).1 (edgePair e).2 /
      Real.sqrt ((angleGramMatrix (dihedralMap ℓ)).cofactor (edgePair e).1 (edgePair e).1 *
        (angleGramMatrix (dihedralMap ℓ)).cofactor (edgePair e).2 (edgePair e).2) =
      Real.cosh (ℓ e) by linarith, Real.arcosh_cosh ((mem_lengthSpace.mp hℓ).1 e).le]

/-! ### 4. Smoothness, openness, homeomorphism, and topological consequences -/

private lemma contDiff_det_of_entries {n : WithTop ℕ∞} {m : Type*} [Fintype m] [DecidableEq m]
    {A : (Fin 6 → ℝ) → Matrix m m ℝ} (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) :
    ContDiff ℝ n (fun x ↦ (A x).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]; fun_prop

private lemma contDiff_cofactor_of_entries {n : WithTop ℕ∞}
    {A : (Fin 6 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) (a b : Fin 4) :
    ContDiff ℝ n (fun x ↦ (A x).cofactor a b) := by
  simp only [Matrix.cofactor_eq_sign_mul_minor_det]
  exact contDiff_const.mul (contDiff_det_of_entries fun i j ↦ hA (a.succAbove i) (b.succAbove j))

private lemma contDiff_gramMatrix_entry {n : WithTop ℕ∞} (i j : Fin 4) :
    ContDiff ℝ n (fun x : Fin 6 → ℝ ↦ gramMatrix x i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using contDiff_const
  · simp only [gramMatrix_apply_of_ne _ hij, edgeLen_of_ne _ hij]
    exact (Real.contDiff_cosh.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) _).contDiff).neg

private lemma contDiff_angleGramMatrix_entry {n : WithTop ℕ∞} (i j : Fin 4) :
    ContDiff ℝ n (fun β : Fin 6 → ℝ ↦ angleGramMatrix β i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using contDiff_const
  · simp only [angleGramMatrix_apply_of_ne _ hij, edgeLen_of_ne _ (finFourCompl_fst_ne_snd hij)]
    exact (Real.contDiff_cos.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) _).contDiff).neg

private lemma contDiff_cofactor_gramMatrix {n : WithTop ℕ∞} (a b : Fin 4) :
    ContDiff ℝ n (fun x : Fin 6 → ℝ ↦ (gramMatrix x).cofactor a b) :=
  contDiff_cofactor_of_entries contDiff_gramMatrix_entry a b

private lemma contDiff_cofactor_angleGramMatrix {n : WithTop ℕ∞} (a b : Fin 4) :
    ContDiff ℝ n (fun β : Fin 6 → ℝ ↦ (angleGramMatrix β).cofactor a b) :=
  contDiff_cofactor_of_entries contDiff_angleGramMatrix_entry a b

/-- `lengthSpace` is an open subset of `Fin 6 → ℝ`. -/
theorem isOpen_lengthSpace : IsOpen lengthSpace := by
  have h1 : IsOpen {ℓ : Fin 6 → ℝ | ∀ e, 0 < ℓ e} := by
    rw [show {ℓ : Fin 6 → ℝ | ∀ e, 0 < ℓ e} =
        ⋂ e : Fin 6, (fun ℓ : Fin 6 → ℝ ↦ ℓ e) ⁻¹' Set.Ioi 0 by ext; simp]
    exact isOpen_iInter_of_finite fun e ↦ isOpen_Ioi.preimage (continuous_apply e)
  have hcont : Continuous gramNegDet := by
    rw [show gramNegDet = fun x ↦ -(gramMatrix x).det by ext x; exact gramNegDet_def x]
    exact (contDiff_det_of_entries (n := 0) contDiff_gramMatrix_entry).continuous.neg
  rw [lengthSpace_def]
  exact h1.inter (isOpen_lt continuous_const hcont)

/-- `dihedralMap` is smooth (`C^∞`) at every point of `lengthSpace`. -/
theorem contDiffAt_dihedralMap {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    ContDiffAt ℝ ∞ dihedralMap ℓ := by
  rw [contDiffAt_pi]; intro e
  set a := (finFourCompl (edgePair e).1 (edgePair e).2).1
  set b := (finFourCompl (edgePair e).1 (edgePair e).2).2
  have ha := finFourCompl_ne_left (edgePair_ne e); have hb := finFourCompl_ne_right (edgePair_ne e)
  have hab : a ≠ b := finFourCompl_fst_ne_snd (edgePair_ne e)
  let g : (Fin 6 → ℝ) → ℝ := fun x ↦ (gramMatrix x).cofactor a b /
    Real.sqrt ((gramMatrix x).cofactor a a * (gramMatrix x).cofactor b b)
  rw [show (fun x ↦ dihedralMap x e) = Real.arccos ∘ g by
    ext x; rw [dihedralMap_apply]
    exact dihedralAngle_of_compl x hab ha.1 ha.2 hb.1 hb.2 (edgePair_ne e)]
  have hprod_pos : 0 < (gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b :=
    mul_pos_of_neg_of_neg (cofactor_gramMatrix_diag_neg ℓ a) (cofactor_gramMatrix_diag_neg ℓ b)
  have hden_pos : 0 < Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b) :=
    Real.sqrt_pos.mpr hprod_pos
  have hg : ContDiffAt ℝ ∞ g ℓ :=
    (contDiff_cofactor_gramMatrix a b).contDiffAt.div
      (((contDiff_cofactor_gramMatrix a a).contDiffAt.mul
        (contDiff_cofactor_gramMatrix b b).contDiffAt).sqrt hprod_pos.ne') hden_pos.ne'
  have hjac := jacobi_gramMatrix_compl ℓ hab ha.1 ha.2 hb.1 hb.2 (edgePair_ne e)
  have hsh : 0 < Real.sinh (edgeLen ℓ (edgePair e).1 (edgePair e).2) := by
    rw [edgeLen_edgePair]; exact Real.sinh_pos_iff.mpr ((mem_lengthSpace.mp hℓ).1 e)
  have hlt : g ℓ ^ 2 < 1 := by
    change ((gramMatrix ℓ).cofactor a b /
      Real.sqrt ((gramMatrix ℓ).cofactor a a * (gramMatrix ℓ).cofactor b b)) ^ 2 < 1
    rw [div_pow, Real.sq_sqrt hprod_pos.le, div_lt_one hprod_pos]
    nlinarith [mul_pos (mem_lengthSpace.mp hℓ).2 (sq_pos_of_pos hsh)]
  exact (Real.contDiffAt_arccos (fun h ↦ by rw [h] at hlt; norm_num at hlt)
    (fun h ↦ by rw [h] at hlt; norm_num at hlt)).comp ℓ hg

/-- `dihedralMap` is differentiable at every point of `lengthSpace`. -/
theorem differentiableAt_dihedralMap {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    DifferentiableAt ℝ dihedralMap ℓ :=
  (contDiffAt_dihedralMap hℓ).differentiableAt (by simp)

/-- `dihedralMap` is continuous on `lengthSpace`. -/
theorem continuousOn_dihedralMap : ContinuousOn dihedralMap lengthSpace := fun _ hℓ ↦
  (differentiableAt_dihedralMap hℓ).continuousAt.continuousWithinAt

private lemma contDiffAt_arcosh_of_one_lt {x : ℝ} (hx : 1 < x) :
    ContDiffAt ℝ ∞ Real.arcosh x := by
  have hev : Real.arcosh =ᶠ[𝓝 x] fun y ↦ Real.log (y + Real.sqrt (y ^ 2 - 1)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [← Real.log_exp (Real.arcosh y), Real.exp_arcosh (le_of_lt hy)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hsq : 0 < x ^ 2 - 1 := by nlinarith
  have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by positivity
  exact (contDiffAt_id.add (((contDiffAt_id.pow 2).sub contDiffAt_const).sqrt hsq.ne')).log hpos.ne'

/-- `lengthOfAngles` is differentiable at every point of `angleSpace`. -/
theorem differentiableAt_lengthOfAngles {β : Fin 6 → ℝ} (hβ : β ∈ angleSpace) :
    DifferentiableAt ℝ lengthOfAngles β := by
  refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
  rw [contDiffAt_pi]; intro e
  set i := (edgePair e).1; set j := (edgePair e).2
  have hprod_pos : 0 < (angleGramMatrix β).cofactor i i * (angleGramMatrix β).cofactor j j :=
    mul_pos_of_neg_of_neg (cofactor_angleGramMatrix_diag_neg hβ i)
      (cofactor_angleGramMatrix_diag_neg hβ j)
  have hden_pos :
      0 < Real.sqrt ((angleGramMatrix β).cofactor i i * (angleGramMatrix β).cofactor j j) :=
    Real.sqrt_pos.mpr hprod_pos
  have hratio : ContDiffAt ℝ ∞ (fun x ↦ (angleGramMatrix x).cofactor i j /
      Real.sqrt ((angleGramMatrix x).cofactor i i * (angleGramMatrix x).cofactor j j)) β :=
    (contDiff_cofactor_angleGramMatrix i j).contDiffAt.div
      (((contDiff_cofactor_angleGramMatrix i i).contDiffAt.mul
        (contDiff_cofactor_angleGramMatrix j j).contDiffAt).sqrt hprod_pos.ne') hden_pos.ne'
  exact (contDiffAt_arcosh_of_one_lt
    (one_lt_angleGramMatrix_cofactor_ratio hβ (edgePair_ne e))).comp β hratio

/-- `lengthOfAngles` is continuous on `angleSpace`. -/
theorem continuousOn_lengthOfAngles : ContinuousOn lengthOfAngles angleSpace := fun _ hβ ↦
  (differentiableAt_lengthOfAngles hβ).continuousAt.continuousWithinAt

/-- Explicit homeomorphism `angleSpace ≃ₜ lengthSpace` given by `lengthOfAngles` and
`dihedralMap`. -/
noncomputable def angleLengthHomeomorph : angleSpace ≃ₜ lengthSpace where
  toFun β := ⟨lengthOfAngles β.1, lengthOfAngles_mem_lengthSpace β.2⟩
  invFun ℓ := ⟨dihedralMap ℓ.1, dihedralMap_mem_angleSpace ℓ.2⟩
  left_inv β := Subtype.ext (dihedralMap_lengthOfAngles β.2)
  right_inv ℓ := Subtype.ext (lengthOfAngles_dihedralMap ℓ.2)
  continuous_toFun :=
    (continuousOn_lengthOfAngles.comp_continuous continuous_subtype_val fun β ↦ β.2).subtype_mk _
  continuous_invFun :=
    (continuousOn_dihedralMap.comp_continuous continuous_subtype_val fun ℓ ↦ ℓ.2).subtype_mk _

@[simp, grind =]
theorem angleLengthHomeomorph_apply (β : angleSpace) :
    (angleLengthHomeomorph β : Fin 6 → ℝ) = lengthOfAngles β := by rfl

@[simp, grind =]
theorem angleLengthHomeomorph_symm_apply (ℓ : lengthSpace) :
    (angleLengthHomeomorph.symm ℓ : Fin 6 → ℝ) = dihedralMap ℓ := by rfl

/-- `angleSpace` and `lengthSpace` are homeomorphic. -/
theorem nonempty_angleSpace_homeomorph_lengthSpace : Nonempty (angleSpace ≃ₜ lengthSpace) :=
  ⟨angleLengthHomeomorph⟩

/-- `lengthSpace` is path-connected. -/
theorem isPathConnected_lengthSpace : IsPathConnected lengthSpace := by
  have himg : lengthOfAngles '' angleSpace = lengthSpace := by
    ext ℓ
    exact ⟨by rintro ⟨β, hβ, rfl⟩; exact lengthOfAngles_mem_lengthSpace hβ,
      fun hℓ ↦ ⟨dihedralMap ℓ, dihedralMap_mem_angleSpace hℓ, lengthOfAngles_dihedralMap hℓ⟩⟩
  rw [← himg]
  exact isPathConnected_angleSpace.image' continuousOn_lengthOfAngles

/-- `lengthSpace` is contractible. -/
theorem contractibleSpace_lengthSpace : ContractibleSpace lengthSpace := by
  have : ContractibleSpace angleSpace := convex_angleSpace.contractibleSpace nonempty_angleSpace
  exact angleLengthHomeomorph.symm.contractibleSpace

/-! ### 5. Dihedral Jacobian, symmetry, invertibility, and strict positive definiteness -/

/-- The `6 × 6` Jacobian matrix `∂β_i / ∂ℓ_j` of `dihedralMap` at `ℓ : Fin 6 → ℝ`. -/
noncomputable def dihedralJacobian (ℓ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j ↦ fderiv ℝ (fun x ↦ dihedralMap x i) ℓ (Pi.single j 1)

theorem dihedralJacobian_def (ℓ : Fin 6 → ℝ) :
    dihedralJacobian ℓ = fun i j ↦ fderiv ℝ (fun x ↦ dihedralMap x i) ℓ (Pi.single j 1) := by rfl

@[simp, grind =]
theorem dihedralJacobian_apply (ℓ : Fin 6 → ℝ) (i j : Fin 6) :
    dihedralJacobian ℓ i j = fderiv ℝ (fun x ↦ dihedralMap x i) ℓ (Pi.single j 1) := by rfl

private lemma fderiv_apply_eq_sum {f : (Fin 6 → ℝ) → ℝ} {ℓ : Fin 6 → ℝ} (v : Fin 6 → ℝ) :
    fderiv ℝ f ℓ v = ∑ j : Fin 6, fderiv ℝ f ℓ (Pi.single j 1) * v j := by
  have hv : v = ∑ j : Fin 6, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Coordinatewise Fréchet derivative of `dihedralMap` at `ℓ ∈ lengthSpace` in terms of
`dihedralJacobian ℓ`. -/
theorem hasFDerivAt_dihedralMap_apply {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) (i : Fin 6) :
    HasFDerivAt (fun x ↦ dihedralMap x i)
      (∑ j : Fin 6, dihedralJacobian ℓ i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j) ℓ := by
  have hd : DifferentiableAt ℝ (fun x ↦ dihedralMap x i) ℓ :=
    (differentiableAt_pi.mp (differentiableAt_dihedralMap hℓ)) i
  have heq : fderiv ℝ (fun x ↦ dihedralMap x i) ℓ =
      ∑ j : Fin 6, dihedralJacobian ℓ i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j := by
    ext v
    rw [fderiv_apply_eq_sum]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dihedralJacobian_apply]
  rw [← heq]
  exact hd.hasFDerivAt

/-- Chain rule along a differentiable curve `ℓ : ℝ → Fin 6 → ℝ` passing through `lengthSpace`. -/
theorem hasDerivAt_dihedralMap_comp {ℓ : ℝ → Fin 6 → ℝ} {ℓ' : Fin 6 → ℝ} {t : ℝ}
    (hmem : ℓ t ∈ lengthSpace) (hℓ : HasDerivAt ℓ ℓ' t) (i : Fin 6) :
    HasDerivAt (fun s ↦ dihedralMap (ℓ s) i) (∑ j : Fin 6, dihedralJacobian (ℓ t) i j * ℓ' j) t :=
  ((hasFDerivAt_dihedralMap_apply hmem i).comp_hasDerivAt t hℓ).congr_deriv (by
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul])

/-- `dihedralJacobian` is continuous on `lengthSpace`. -/
theorem continuousOn_dihedralJacobian : ContinuousOn dihedralJacobian lengthSpace := by
  intro ℓ hℓ
  change ContinuousWithinAt (fun x (i j : Fin 6) ↦ dihedralJacobian x i j) lengthSpace ℓ
  rw [continuousWithinAt_pi]; intro i
  rw [continuousWithinAt_pi]; intro j
  have hfcont : ContinuousAt (fderiv ℝ (fun x ↦ dihedralMap x i)) ℓ :=
    ((contDiffAt_pi.mp (contDiffAt_dihedralMap hℓ)) i).continuousAt_fderiv (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.continuousAt.comp
    hfcont).continuousWithinAt

/-- At every `ℓ ∈ lengthSpace`, the Jacobian `dihedralJacobian ℓ` is nonsingular:
`mulVec v ≠ 0` for all `v ≠ 0`. -/
theorem dihedralJacobian_mulVec_ne_zero {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace)
    {v : Fin 6 → ℝ} (hv : v ≠ 0) :
    (dihedralJacobian ℓ).mulVec v ≠ 0 := by
  have hev : (lengthOfAngles ∘ dihedralMap) =ᶠ[𝓝 ℓ] id :=
    Filter.eventually_of_mem (isOpen_lengthSpace.mem_nhds hℓ)
      fun _ hx ↦ lengthOfAngles_dihedralMap hx
  have hdiff1 := differentiableAt_dihedralMap hℓ
  have hdiff2 := differentiableAt_lengthOfAngles (dihedralMap_mem_angleSpace hℓ)
  have hcomp : ContinuousLinearMap.id ℝ (Fin 6 → ℝ) =
      (fderiv ℝ lengthOfAngles (dihedralMap ℓ)).comp (fderiv ℝ dihedralMap ℓ) := by
    rw [← fderiv_id (𝕜 := ℝ) (x := ℓ), ← hev.fderiv_eq]; exact fderiv_comp ℓ hdiff2 hdiff1
  have hmv : fderiv ℝ dihedralMap ℓ v = (dihedralJacobian ℓ).mulVec v := by
    ext i
    have h1 := congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ ↦ L v)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt.comp
        ℓ hdiff1.hasFDerivAt).fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h1
    change fderiv ℝ (fun x ↦ dihedralMap x i) ℓ v = fderiv ℝ dihedralMap ℓ v i at h1
    rw [← h1, fderiv_apply_eq_sum]; rfl
  intro hzero; apply hv
  simpa [hmv, hzero] using congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦ L v) hcomp

/-! #### `S₄` equivariance of `dihedralJacobian` and explicit partial derivatives -/

private lemma edgeIndexOfNe_congr {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d)
    (h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    edgeIndexOfNe a b hab = edgeIndexOfNe c d hcd := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (edgeIndexOfNe_comm hab).symm

private lemma edgePair_edgeIndexOfNe_unordered {a b : Fin 4} (hab : a ≠ b) :
    ((edgePair (edgeIndexOfNe a b hab)).1 = a ∧ (edgePair (edgeIndexOfNe a b hab)).2 = b) ∨
    ((edgePair (edgeIndexOfNe a b hab)).1 = b ∧ (edgePair (edgeIndexOfNe a b hab)).2 = a) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact Or.inl ⟨congrArg Prod.fst (edgePair_edgeIndexOfNe hlt),
      congrArg Prod.snd (edgePair_edgeIndexOfNe hlt)⟩
  · rw [show edgeIndexOfNe a b hab = edgeIndexOfNe b a hgt.ne from (edgeIndexOfNe_comm hab).symm]
    exact Or.inr ⟨congrArg Prod.fst (edgePair_edgeIndexOfNe hgt),
      congrArg Prod.snd (edgePair_edgeIndexOfNe hgt)⟩

private def edgePermFun (σ : Equiv.Perm (Fin 4)) (e : Fin 6) : Fin 6 :=
  edgeIndexOfNe (σ (edgePair e).1) (σ (edgePair e).2) (σ.injective.ne (edgePair_ne e))

private lemma edgePermFun_left_inv (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    edgePermFun σ.symm (edgePermFun σ e) = e := by
  dsimp [edgePermFun]; conv_rhs => rw [← edgeIndexOfNe_edgePair e]
  apply edgeIndexOfNe_congr
  rcases edgePair_edgeIndexOfNe_unordered (σ.injective.ne (edgePair_ne e)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1, Equiv.symm_apply_apply], by rw [h2, Equiv.symm_apply_apply]⟩
  · exact Or.inr ⟨by rw [h1, Equiv.symm_apply_apply], by rw [h2, Equiv.symm_apply_apply]⟩

private def edgePerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun := edgePermFun σ
  invFun := edgePermFun σ.symm
  left_inv := edgePermFun_left_inv σ
  right_inv := fun e ↦ by simpa using edgePermFun_left_inv σ.symm e

private lemma edgePerm_eq_of_pair (σ : Equiv.Perm (Fin 4)) {e f : Fin 6}
    (h : (σ (edgePair e).1 = (edgePair f).1 ∧ σ (edgePair e).2 = (edgePair f).2) ∨
         (σ (edgePair e).1 = (edgePair f).2 ∧ σ (edgePair e).2 = (edgePair f).1)) :
    edgePerm σ e = f := by
  dsimp [edgePerm, edgePermFun]; rw [← edgeIndexOfNe_edgePair f]; exact edgeIndexOfNe_congr _ _ h

private lemma edgePerm_trans (τ σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    edgePerm (τ.trans σ) e = edgePerm σ (edgePerm τ e) := by
  dsimp [edgePerm, edgePermFun]; apply edgeIndexOfNe_congr
  rcases edgePair_edgeIndexOfNe_unordered (τ.injective.ne (edgePair_ne e)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [Equiv.trans_apply, h1], by rw [Equiv.trans_apply, h2]⟩
  · exact Or.inr ⟨by rw [Equiv.trans_apply, h2], by rw [Equiv.trans_apply, h1]⟩

private lemma permLengths_eq_comp_edgePerm (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) (e : Fin 6) :
    permLengths σ ℓ e = ℓ (edgePerm σ e) := by
  rw [permLengths_apply, edgeLen_of_ne ℓ (σ.injective.ne (edgePair_ne e))]; rfl

private lemma dihedralMap_permLengths (σ : Equiv.Perm (Fin 4)) (ℓ : Fin 6 → ℝ) (e : Fin 6) :
    dihedralMap (permLengths σ ℓ) e = dihedralMap ℓ (edgePerm σ e) := by
  rw [dihedralMap_apply, dihedralAngle_permLengths, dihedralMap_apply]
  change dihedralAngle ℓ (σ (edgePair e).1) (σ (edgePair e).2) =
    dihedralAngle ℓ (edgePair (edgeIndexOfNe _ _ _)).1 (edgePair (edgeIndexOfNe _ _ _)).2
  rcases edgePair_edgeIndexOfNe_unordered (σ.injective.ne (edgePair_ne e)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dihedralAngle_comm]

private lemma dihedralJacobian_permLengths (σ : Equiv.Perm (Fin 4)) {ℓ : Fin 6 → ℝ}
    (hℓ : ℓ ∈ lengthSpace) (i j : Fin 6) :
    dihedralJacobian (permLengths σ ℓ) i j = dihedralJacobian ℓ (edgePerm σ i) (edgePerm σ j) := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun x e ↦ x (edgePerm σ e), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hL_eq : ∀ x, L x = permLengths σ x := fun x ↦
    funext fun e ↦ (permLengths_eq_comp_edgePerm σ x e).symm
  have hfun : (fun x ↦ dihedralMap (L x) i) = fun x ↦ dihedralMap x (edgePerm σ i) :=
    funext fun x ↦ by rw [hL_eq, dihedralMap_permLengths]
  have hd : DifferentiableAt ℝ (fun x ↦ dihedralMap x i) (L ℓ) := by
    rw [hL_eq]
    exact (differentiableAt_pi.mp
      (differentiableAt_dihedralMap (permLengths_mem_lengthSpace σ hℓ))) i
  have hcomp := (hd.hasFDerivAt.comp ℓ L.hasFDerivAt).fderiv
  change fderiv ℝ (fun x ↦ dihedralMap (L x) i) ℓ =
    (fderiv ℝ (fun x ↦ dihedralMap x i) (L ℓ)).comp L at hcomp
  rw [hfun] at hcomp
  have hsingle : L (Pi.single (edgePerm σ j) (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    ext e; change (Pi.single (edgePerm σ j) (1 : ℝ) : Fin 6 → ℝ) (edgePerm σ e) = _
    by_cases h : e = j
    · subst h; simp
    · simp [h, (edgePerm σ).injective.ne h]
  have hval := congrArg (fun M : (Fin 6 → ℝ) →L[ℝ] ℝ ↦ M (Pi.single (edgePerm σ j) 1)) hcomp
  rw [ContinuousLinearMap.comp_apply, hL_eq, hsingle] at hval; exact hval.symm

private lemma hasDerivAt_update_five (ℓ : Fin 6 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update ℓ 5 t) (Pi.single 5 1) (ℓ 5) := by
  rw [show (fun t : ℝ ↦ Function.update ℓ 5 t) = fun t : ℝ ↦ ℓ + (t - ℓ 5) • Pi.single 5 (1 : ℝ) by
    ext t e; by_cases he : e = 5 <;> simp [he, Function.update_of_ne, Pi.single_eq_of_ne]]
  simpa using (((hasDerivAt_id (ℓ 5)).sub_const (ℓ 5)).smul_const
    (Pi.single (5 : Fin 6) (1 : ℝ))).const_add ℓ

private lemma dihedralJacobian_eq_of_hasDerivAt_update_five {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace)
    (i : Fin 6) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ dihedralMap (Function.update ℓ 5 t) i) d (ℓ 5)) :
    dihedralJacobian ℓ i 5 = d :=
  HasDerivAt.unique (by
    simpa [Function.update_eq_self, Pi.single_apply] using hasDerivAt_dihedralMap_comp
      (by simpa using hℓ) (hasDerivAt_update_five ℓ) i) hd

private lemma gramMatrix_update_five (ℓ : Fin 6 → ℝ) (t : ℝ) :
    gramMatrix (Function.update ℓ 5 t) =
      Matrix.unitDiagSymm4 (-Real.cosh (ℓ 0)) (-Real.cosh (ℓ 1)) (-Real.cosh (ℓ 2))
        (-Real.cosh (ℓ 3)) (-Real.cosh (ℓ 4)) (-Real.cosh t) := by
  rw [gramMatrix_def]; simp

private lemma hasDerivAt_arccos_of_sq_sub {f : ℝ → ℝ} {t f' s : ℝ}
    (hf : HasDerivAt f f' t) (hs : 0 < s) (hsq : 1 - f t ^ 2 = s ^ 2) :
    HasDerivAt (fun x ↦ Real.arccos (f x)) (-(f' / s)) t := by
  have hlt : f t ^ 2 < 1 := by nlinarith [sq_pos_of_pos hs]
  refine ((Real.hasDerivAt_arccos (fun h ↦ by rw [h] at hlt; norm_num at hlt)
    (fun h ↦ by rw [h] at hlt; norm_num at hlt)).comp t hf).congr_deriv ?_
  rw [hsq, Real.sqrt_sq hs.le]; field_simp [hs.ne']

/-- Exact partial derivative `∂β_0 / ∂ℓ_5` for the opposite edges `0 = (0, 1)` and `5 = (2, 3)`. -/
theorem dihedralJacobian_zero_five {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    dihedralJacobian ℓ 0 5 = Real.sinh (ℓ 0) * Real.sinh (ℓ 5) / Real.sqrt (gramNegDet ℓ) := by
  apply dihedralJacobian_eq_of_hasDerivAt_update_five hℓ 0
  rw [show (fun t : ℝ ↦ dihedralMap (Function.update ℓ 5 t) 0) =
      fun t ↦ Real.arccos ((gramMatrix (Function.update ℓ 5 t)).cofactor 2 3 /
        Real.sqrt ((gramMatrix ℓ).cofactor 2 2 * (gramMatrix ℓ).cofactor 3 3)) by
    ext t
    rw [dihedralMap_apply, edgePair_zero,
      dihedralAngle_of_compl _ (a := 2) (b := 3) (c := 0) (d := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gramMatrix_update_five, Matrix.cofactor_unitDiagSymm4_two_two,
      Matrix.cofactor_unitDiagSymm4_three_three, gramMatrix_def,
      Matrix.cofactor_unitDiagSymm4_two_two, Matrix.cofactor_unitDiagSymm4_three_three]]
  have hC23 : HasDerivAt (fun t : ℝ ↦ (gramMatrix (Function.update ℓ 5 t)).cofactor 2 3)
      (((-Real.cosh (ℓ 0)) ^ 2 - 1) * (-Real.sinh (ℓ 5))) (ℓ 5) := by
    have h1 := (Matrix.hasDerivAt_cofactor_unitDiagSymm4_two_three_x23
      (x01 := -Real.cosh (ℓ 0)) (x02 := -Real.cosh (ℓ 1)) (x03 := -Real.cosh (ℓ 2))
      (x12 := -Real.cosh (ℓ 3)) (x13 := -Real.cosh (ℓ 4)) (t := -Real.cosh (ℓ 5))).comp
      (ℓ 5) (Real.hasDerivAt_cosh (ℓ 5)).neg
    simpa [gramMatrix_update_five, Function.comp_def] using h1
  set R := Real.sqrt ((gramMatrix ℓ).cofactor 2 2 * (gramMatrix ℓ).cofactor 3 3)
  have hprod_pos : 0 < (gramMatrix ℓ).cofactor 2 2 * (gramMatrix ℓ).cofactor 3 3 :=
    mul_pos_of_neg_of_neg (cofactor_gramMatrix_diag_neg ℓ 2) (cofactor_gramMatrix_diag_neg ℓ 3)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hprod_pos
  have hsh0 : 0 < Real.sinh (ℓ 0) := Real.sinh_pos_iff.mpr ((mem_lengthSpace.mp hℓ).1 0)
  have hD_pos : 0 < gramNegDet ℓ := (mem_lengthSpace.mp hℓ).2
  have hsqrtD_pos : 0 < Real.sqrt (gramNegDet ℓ) := Real.sqrt_pos.mpr hD_pos
  have h1sub : 1 - ((gramMatrix (Function.update ℓ 5 (ℓ 5))).cofactor 2 3 / R) ^ 2 =
      (Real.sqrt (gramNegDet ℓ) * Real.sinh (ℓ 0) / R) ^ 2 := by
    rw [Function.update_eq_self]
    have hjac := jacobi_gramMatrix_compl ℓ (a := 2) (b := 3) (c := 0) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [show edgeLen ℓ 0 1 = ℓ 0 by simpa [edgePair_zero] using edgeLen_edgePair ℓ 0] at hjac
    field_simp [hR_pos.ne']
    nlinarith [hjac, Real.sq_sqrt hprod_pos.le, Real.sq_sqrt hD_pos.le]
  refine (hasDerivAt_arccos_of_sq_sub (hC23.div_const R) (by positivity) h1sub).congr_deriv ?_
  rw [show (-Real.cosh (ℓ 0)) ^ 2 - 1 = Real.sinh (ℓ 0) ^ 2 by
    linarith [Real.cosh_sq_sub_sinh_sq (ℓ 0)]]
  field_simp [hR_pos.ne', hsh0.ne', hsqrtD_pos.ne']

private lemma cofactor_deriv_identity_one_five (x01 x02 x03 x12 x13 x23 : ℝ) :
    let A := Matrix.unitDiagSymm4 x01 x02 x03 x12 x13 x23
    (x12 - x01 * x02) * A.cofactor 1 1 - A.cofactor 1 3 * (x02 * x03 - x23) =
      (x02 ^ 2 - 1) * A.cofactor 1 2 := by
  dsimp only
  rw [Matrix.cofactor_unitDiagSymm4_one_one, Matrix.cofactor_unitDiagSymm4_one_three,
    Matrix.cofactor_unitDiagSymm4_one_two]
  ring

private lemma dihedralJacobian_one_five {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    dihedralJacobian ℓ 1 5 =
      -(Real.sinh (ℓ 1) * Real.sinh (ℓ 5) * (gramMatrix ℓ).cofactor 1 2) /
        (Real.sqrt (gramNegDet ℓ) * -(gramMatrix ℓ).cofactor 1 1) := by
  apply dihedralJacobian_eq_of_hasDerivAt_update_five hℓ 1
  set F : Fin 4 → Fin 4 → ℝ → ℝ := fun a b t ↦ (gramMatrix (Function.update ℓ 5 t)).cofactor a b
  set C11 := (gramMatrix ℓ).cofactor 1 1; set C33 := (gramMatrix ℓ).cofactor 3 3
  set C13 := (gramMatrix ℓ).cofactor 1 3; set C12 := (gramMatrix ℓ).cofactor 1 2
  have hC33_eq (t : ℝ) : F 3 3 t = C33 := by
    dsimp only [F, C33]
    rw [gramMatrix_update_five, gramMatrix_def, Matrix.cofactor_unitDiagSymm4_three_three,
      Matrix.cofactor_unitDiagSymm4_three_three]
  rw [show (fun t : ℝ ↦ dihedralMap (Function.update ℓ 5 t) 1) =
      fun t ↦ Real.arccos (F 1 3 t / Real.sqrt (F 1 1 t * C33)) by
    ext t; rw [dihedralMap_apply, edgePair_one, dihedralAngle_of_compl _ (a := 1) (b := 3)
      (c := 0) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    change Real.arccos (F 1 3 t / Real.sqrt (F 1 1 t * F 3 3 t)) = _; rw [hC33_eq]]
  set x01 := -Real.cosh (ℓ 0); set x02 := -Real.cosh (ℓ 1); set x03 := -Real.cosh (ℓ 2)
  set x12 := -Real.cosh (ℓ 3); set x13 := -Real.cosh (ℓ 4); set x23 := -Real.cosh (ℓ 5)
  have hC11 : HasDerivAt (F 1 1) (2 * (x02 * x03 - x23) * (-Real.sinh (ℓ 5))) (ℓ 5) := by
    simpa [F, gramMatrix_update_five, Function.comp_def] using
      (Matrix.hasDerivAt_cofactor_unitDiagSymm4_one_one_x23 x01 x02 x03 x12 x13 x23).comp
        (ℓ 5) (Real.hasDerivAt_cosh (ℓ 5)).neg
  have hC13 : HasDerivAt (F 1 3) ((x12 - x01 * x02) * (-Real.sinh (ℓ 5))) (ℓ 5) := by
    simpa [F, gramMatrix_update_five, Function.comp_def] using
      (Matrix.hasDerivAt_cofactor_unitDiagSymm4_one_three_x23 x01 x02 x03 x12 x13 x23).comp
        (ℓ 5) (Real.hasDerivAt_cosh (ℓ 5)).neg
  have hF (a b : Fin 4) : F a b (ℓ 5) = (gramMatrix ℓ).cofactor a b := by simp [F]
  have hC11_neg : C11 < 0 := cofactor_gramMatrix_diag_neg ℓ 1
  have hprod_pos : 0 < C11 * C33 :=
    mul_pos_of_neg_of_neg hC11_neg (cofactor_gramMatrix_diag_neg ℓ 3)
  set R := Real.sqrt (C11 * C33); have hR_pos : 0 < R := Real.sqrt_pos.mpr hprod_pos
  have hR2 : R ^ 2 = C11 * C33 := Real.sq_sqrt hprod_pos.le
  have hsh1 : 0 < Real.sinh (ℓ 1) := Real.sinh_pos_iff.mpr ((mem_lengthSpace.mp hℓ).1 1)
  have hD_pos : 0 < gramNegDet ℓ := (mem_lengthSpace.mp hℓ).2
  have hsqrtD_pos : 0 < Real.sqrt (gramNegDet ℓ) := Real.sqrt_pos.mpr hD_pos
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (F 1 1 t * C33))
      ((2 * (x02 * x03 - x23) * (-Real.sinh (ℓ 5)) * C33) / (2 * R)) (ℓ 5) :=
    ((hC11.mul_const C33).sqrt (by rw [hF]; exact hprod_pos.ne')).congr_deriv (by rw [hF])
  have hratio_deriv : HasDerivAt (fun t : ℝ ↦ F 1 3 t / Real.sqrt (F 1 1 t * C33))
      (((x12 - x01 * x02) * (-Real.sinh (ℓ 5)) * R -
        C13 * (2 * (x02 * x03 - x23) * (-Real.sinh (ℓ 5)) * C33 / (2 * R))) / R ^ 2) (ℓ 5) :=
    (hC13.div hsqrt_deriv (by rw [hF]; exact hR_pos.ne')).congr_deriv (by rw [hF, hF])
  have h1sub : 1 - (F 1 3 (ℓ 5) / Real.sqrt (F 1 1 (ℓ 5) * C33)) ^ 2 =
      (Real.sqrt (gramNegDet ℓ) * Real.sinh (ℓ 1) / R) ^ 2 := by
    rw [hF, hF]; change 1 - (C13 / R) ^ 2 = (Real.sqrt (gramNegDet ℓ) * Real.sinh (ℓ 1) / R) ^ 2
    have hjac : C11 * C33 - C13 ^ 2 = gramNegDet ℓ * Real.sinh (ℓ 1) ^ 2 := by
      have h := jacobi_gramMatrix_compl ℓ (a := 1) (b := 3) (c := 0) (d := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rwa [show edgeLen ℓ 0 2 = ℓ 1 by simpa [edgePair_one] using edgeLen_edgePair ℓ 1] at h
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hD_pos.le, hR2, one_sub_div hprod_pos.ne', hjac]
  refine (hasDerivAt_arccos_of_sq_sub hratio_deriv (by positivity) h1sub).congr_deriv ?_
  have hid : (x12 - x01 * x02) * C11 - C13 * (x02 * x03 - x23) = (x02 ^ 2 - 1) * C12 := by
    simpa [C11, C13, C12, gramMatrix_def] using
      cofactor_deriv_identity_one_five x01 x02 x03 x12 x13 x23
  have hcs : x02 ^ 2 - 1 = Real.sinh (ℓ 1) ^ 2 := by
    dsimp [x02]; linarith [Real.cosh_sq_sub_sinh_sq (ℓ 1)]
  have hnegC11 : -C11 ≠ 0 := (neg_pos.mpr hC11_neg).ne'
  have hnum : ((x12 - x01 * x02) * (-Real.sinh (ℓ 5)) * R -
        C13 * (2 * (x02 * x03 - x23) * (-Real.sinh (ℓ 5)) * C33 / (2 * R))) * (-C11) =
      Real.sinh (ℓ 1) ^ 2 * Real.sinh (ℓ 5) * C12 * R := by
    apply mul_right_cancel₀ hR_pos.ne'
    have h1 : ((x12 - x01 * x02) * (-Real.sinh (ℓ 5)) * R -
        C13 * (2 * (x02 * x03 - x23) * (-Real.sinh (ℓ 5)) * C33 / (2 * R))) * R =
        Real.sinh (ℓ 5) * C33 * (-((x12 - x01 * x02) * C11 - C13 * (x02 * x03 - x23))) := by
      field_simp [hR_pos.ne']; rw [hR2]; ring
    calc _ = (((x12 - x01 * x02) * (-Real.sinh (ℓ 5)) * R -
            C13 * (2 * (x02 * x03 - x23) * (-Real.sinh (ℓ 5)) * C33 / (2 * R))) * R) * (-C11) := by
          ring
      _ = Real.sinh (ℓ 5) * (C11 * C33) * ((x02 ^ 2 - 1) * C12) := by rw [h1, hid]; ring
      _ = Real.sinh (ℓ 1) ^ 2 * Real.sinh (ℓ 5) * C12 * R * R := by rw [hcs, ← hR2]; ring
  field_simp [hR_pos.ne', hsh1.ne', hsqrtD_pos.ne', hnegC11, hC11_neg.ne] at hnum ⊢
  nlinarith [hnum]

/-- Exact partial derivative `∂β_0 / ∂ℓ_1` for the adjacent edges `0 = (0, 1)` and `1 = (0, 2)`. -/
theorem dihedralJacobian_zero_one {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    dihedralJacobian ℓ 0 1 =
      -(Real.sinh (ℓ 0) * Real.sinh (ℓ 1) * (gramMatrix ℓ).cofactor 0 3) /
        (Real.sqrt (gramNegDet ℓ) * -(gramMatrix ℓ).cofactor 3 3) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![1, 3, 0, 2] (by decide)
  have h1 : edgePerm σ 1 = 0 :=
    edgePerm_eq_of_pair σ (by right; simp [edgePair_one, edgePair_zero, σ])
  have h5 : edgePerm σ 5 = 1 :=
    edgePerm_eq_of_pair σ (by left; simp [edgePair_five, edgePair_one, σ])
  have hjac := dihedralJacobian_permLengths σ hℓ 1 5
  rw [h1, h5] at hjac
  rw [← hjac, dihedralJacobian_one_five (permLengths_mem_lengthSpace σ hℓ),
    permLengths_eq_comp_edgePerm, permLengths_eq_comp_edgePerm, h1, h5, gramNegDet_permLengths,
    gramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply,
    Matrix.submatrix_apply, show (gramMatrix ℓ).cofactor (σ 1) (σ 2) =
      (gramMatrix ℓ).cofactor 0 3 from (isSymm_gramMatrix ℓ).cofactor_apply 0 3]
  rfl

private lemma exists_perm_four_of_distinct {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d := by
  have hinj : Function.Injective ![a, b, c, d] := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  exact ⟨Equiv.ofBijective ![a, b, c, d] (Finite.injective_iff_bijective.mp hinj),
    rfl, rfl, rfl, rfl⟩

private lemma exists_perm_adj_triple {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = u ∧ σ 2 = v ∧ σ 3 = w := by
  obtain ⟨z, hzu, hzv, hzw⟩ : ∃ z : Fin 4, z ≠ u ∧ z ≠ v ∧ z ≠ w := by
    revert u v w huv huw hvw; decide
  obtain ⟨σ, h0, _, h2, h3⟩ := exists_perm_four_of_distinct hzu.symm huv huw hzv hzw hvw
  exact ⟨σ, h0, h2, h3⟩

private lemma exists_edgePerm_pair (i j : Fin 6) (hij : i ≠ j) :
    (j = complEdge i ∧ ∃ σ : Equiv.Perm (Fin 4), edgePerm σ 0 = i ∧ edgePerm σ 5 = j) ∨
    (j ≠ complEdge i ∧ ∃ σ : Equiv.Perm (Fin 4), edgePerm σ 1 = i ∧ edgePerm σ 5 = j) := by
  by_cases hcomp : j = complEdge i
  · left; refine ⟨hcomp, ?_⟩; subst hcomp
    have hd := edgePair_complEdge_disjoint i
    obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_four_of_distinct
      (edgePair_ne i) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (edgePair_ne (complEdge i))
    exact ⟨σ, edgePerm_eq_of_pair σ (by left; simp [edgePair_zero, h0, h1]),
      edgePerm_eq_of_pair σ (by left; simp [edgePair_five, h2, h3])⟩
  · right; refine ⟨hcomp, ?_⟩
    set a := (edgePair i).1; set b := (edgePair i).2
    set c := (edgePair j).1; set d := (edgePair j).2
    have hab : a ≠ b := edgePair_ne i; have hcd : c ≠ d := edgePair_ne j
    have hnot_eq : ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := fun h ↦ hij <| by
      rw [← edgeIndexOfNe_edgePair i, ← edgeIndexOfNe_edgePair j]; exact edgeIndexOfNe_congr _ _ h
    have hnot_disj : ¬(a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
      rintro ⟨hac, had, hbc, hbd⟩; apply hcomp
      have hc := (mem_finFourCompl_iff hab).mpr ⟨hac.symm, hbc.symm⟩
      have hd := (mem_finFourCompl_iff hab).mpr ⟨had.symm, hbd.symm⟩
      rw [← edgePair_complEdge_eq_finFourCompl i] at hc hd
      rw [← edgeIndexOfNe_edgePair j, ← edgeIndexOfNe_edgePair (complEdge i)]
      apply edgeIndexOfNe_congr
      rcases hc with hc1 | hc2 <;> rcases hd with hd1 | hd2
      · exact absurd (hc1.trans hd1.symm) hcd
      · exact Or.inl ⟨hc1, hd2⟩
      · exact Or.inr ⟨hc2, hd1⟩
      · exact absurd (hc2.trans hd2.symm) hcd
    have hadj {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
        (hi : (u = a ∧ v = b) ∨ (u = b ∧ v = a)) (hj : (v = c ∧ w = d) ∨ (v = d ∧ w = c)) :
        ∃ σ : Equiv.Perm (Fin 4), edgePerm σ 1 = i ∧ edgePerm σ 5 = j := by
      obtain ⟨σ, h0, h2, h3⟩ := exists_perm_adj_triple huv huw hvw
      exact ⟨σ, edgePerm_eq_of_pair σ (by simpa [edgePair_one, h0, h2, a, b] using hi),
        edgePerm_eq_of_pair σ (by simpa [edgePair_five, h2, h3, c, d] using hj)⟩
    by_cases hac : a = c
    · exact hadj hab.symm (fun h ↦ hnot_eq (Or.inl ⟨hac, h⟩)) (hac ▸ hcd)
        (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨hac, rfl⟩)
    · by_cases had : a = d
      · exact hadj hab.symm (fun h ↦ hnot_eq (Or.inr ⟨had, h⟩)) (had ▸ hcd.symm)
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨had, rfl⟩)
      · by_cases hbc : b = c
        · exact hadj hab had (hbc ▸ hcd) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hbc, rfl⟩)
        · have hbd : b = d := by_contra fun h ↦ hnot_disj ⟨hac, had, hbc, h⟩
          exact hadj hab hac (hbd ▸ hcd.symm) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨hbd, rfl⟩)

/-- Luo's symmetry theorem: for every `ℓ ∈ lengthSpace`, the dihedral-angle Jacobian
`dihedralJacobian ℓ` is a symmetric `6 × 6` matrix. -/
theorem isSymm_dihedralJacobian {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace) :
    (dihedralJacobian ℓ).IsSymm := by
  ext i j; change dihedralJacobian ℓ j i = dihedralJacobian ℓ i j
  by_cases hij : i = j
  · subst hij; rfl
  · rcases exists_edgePerm_pair i j hij with ⟨_, σ, hσ0, hσ5⟩ | ⟨_, σ, hσ1, hσ5⟩
    · let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 3, 0, 1] (by decide)
      have hτ0 : edgePerm τ 0 = 5 :=
        edgePerm_eq_of_pair τ (by left; simp [edgePair_zero, edgePair_five, τ])
      have hτ5 : edgePerm τ 5 = 0 :=
        edgePerm_eq_of_pair τ (by left; simp [edgePair_zero, edgePair_five, τ])
      have hij_eq := dihedralJacobian_permLengths σ hℓ 0 5
      have hji_eq := dihedralJacobian_permLengths (τ.trans σ) hℓ 0 5
      simp only [edgePerm_trans, hτ0, hτ5, hσ0, hσ5] at hij_eq hji_eq
      rw [← hij_eq, ← hji_eq, dihedralJacobian_zero_five (permLengths_mem_lengthSpace σ hℓ),
        dihedralJacobian_zero_five (permLengths_mem_lengthSpace (τ.trans σ) hℓ)]
      simp only [gramNegDet_permLengths, permLengths_eq_comp_edgePerm, edgePerm_trans,
        hτ0, hτ5, hσ0, hσ5, mul_comm]
    · let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
      have hτ2 : τ 2 = 2 := by decide
      have hτ1 : edgePerm τ 1 = 5 :=
        edgePerm_eq_of_pair τ (by right; simp [edgePair_one, edgePair_five, τ, hτ2])
      have hτ5 : edgePerm τ 5 = 1 :=
        edgePerm_eq_of_pair τ (by right; simp [edgePair_one, edgePair_five, τ, hτ2])
      have hC (a b : Fin 4) (ha : τ a = a) (hb : τ b = b) :
          (gramMatrix (permLengths (τ.trans σ) ℓ)).cofactor a b =
            (gramMatrix (permLengths σ ℓ)).cofactor a b := by
        rw [permLengths_trans, gramMatrix_permLengths, Matrix.cofactor_submatrix_equiv_self,
          Matrix.submatrix_apply, ha, hb]
      have hij_eq := dihedralJacobian_permLengths σ hℓ 1 5
      have hji_eq := dihedralJacobian_permLengths (τ.trans σ) hℓ 1 5
      simp only [edgePerm_trans, hτ1, hτ5, hσ1, hσ5] at hij_eq hji_eq
      rw [← hij_eq, ← hji_eq, dihedralJacobian_one_five (permLengths_mem_lengthSpace σ hℓ),
        dihedralJacobian_one_five (permLengths_mem_lengthSpace (τ.trans σ) hℓ),
        hC 1 2 (by decide) hτ2, hC 1 1 (by decide) (by decide)]
      simp only [gramNegDet_permLengths, permLengths_eq_comp_edgePerm, edgePerm_trans,
        hτ1, hτ5, hσ1, hσ5]
      ring

/-! #### Explicit evaluation and strict positive definiteness at `regularLengths` -/

private lemma permLengths_regularLengths (σ : Equiv.Perm (Fin 4)) :
    permLengths σ regularLengths = regularLengths := by
  ext e; rw [permLengths_eq_comp_edgePerm, regularLengths_apply, regularLengths_apply]

private lemma sinh_arcosh_two : Real.sinh (Real.arcosh 2) = Real.sqrt 3 := by
  have h1 : Real.cosh (Real.arcosh 2) = 2 := Real.cosh_arcosh (by norm_num)
  have hpos : 0 < Real.sinh (Real.arcosh 2) :=
    Real.sinh_pos_iff.mpr (Real.arcosh_pos (by norm_num))
  have hsq : Real.sinh (Real.arcosh 2) ^ 2 = 3 := by
    have h := Real.cosh_sq_sub_sinh_sq (Real.arcosh 2); rw [h1] at h; linarith
  rw [← Real.sqrt_sq hpos.le, hsq]

private lemma sqrt_135 : Real.sqrt 135 = 3 * Real.sqrt 15 := by
  rw [show (135 : ℝ) = 3 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma gramMatrix_regularLengths :
    gramMatrix regularLengths = Matrix.unitDiagSymm4 (-2) (-2) (-2) (-2) (-2) (-2) := by
  rw [gramMatrix_def]; simp [regularLengths_apply, Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2)]

private lemma dihedralJacobian_regularLengths_five_five :
    dihedralJacobian regularLengths 5 5 = 8 * Real.sqrt 15 / 45 := by
  apply dihedralJacobian_eq_of_hasDerivAt_update_five regularLengths_mem_lengthSpace 5
  set F : Fin 4 → Fin 4 → ℝ → ℝ :=
    fun a b t ↦ (gramMatrix (Function.update regularLengths 5 t)).cofactor a b
  set r := regularLengths 5
  rw [show (fun t : ℝ ↦ dihedralMap (Function.update regularLengths 5 t) 5) =
      fun t ↦ Real.arccos (F 0 1 t / Real.sqrt (F 0 0 t * F 1 1 t)) by
    ext t; rw [dihedralMap_apply, edgePair_five,
      dihedralAngle_of_compl _ (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]]
  have hgm (t : ℝ) : gramMatrix (Function.update regularLengths 5 t) =
      Matrix.unitDiagSymm4 (-2) (-2) (-2) (-2) (-2) (-Real.cosh t) := by
    rw [gramMatrix_update_five]
    simp [regularLengths_apply, Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2)]
  have hval : -Real.cosh r = -2 := by
    rw [show r = Real.arcosh 2 from regularLengths_apply 5, Real.cosh_arcosh (by norm_num)]
  have hsh : Real.sinh r = Real.sqrt 3 := by
    rw [show r = Real.arcosh 2 from regularLengths_apply 5, sinh_arcosh_two]
  have hC00 : HasDerivAt (F 0 0) (12 * (-Real.sqrt 3)) r := by
    simpa [F, hgm, Function.comp_def, hval, hsh] using
      ((Matrix.hasDerivAt_cofactor_unitDiagSymm4_zero_zero_x23 (-2) (-2) (-2) (-2) (-2)
        (-Real.cosh r)).comp r (Real.hasDerivAt_cosh r).neg).congr_deriv (by rw [hval, hsh]; ring)
  have hC11 : HasDerivAt (F 1 1) (12 * (-Real.sqrt 3)) r := by
    simpa [F, hgm, Function.comp_def, hval, hsh] using
      ((Matrix.hasDerivAt_cofactor_unitDiagSymm4_one_one_x23 (-2) (-2) (-2) (-2) (-2)
        (-Real.cosh r)).comp r (Real.hasDerivAt_cosh r).neg).congr_deriv (by rw [hval, hsh]; ring)
  have hC01 : HasDerivAt (F 0 1) 0 r := by
    simpa [F, hgm, Function.comp_def, hval] using
      ((Matrix.hasDerivAt_cofactor_unitDiagSymm4_zero_one_x23 (-2) (-2) (-2) (-2) (-2)
        (-Real.cosh r)).comp r (Real.hasDerivAt_cosh r).neg).congr_deriv (by rw [hval]; ring)
  have h00 : F 0 0 r = -27 := by
    simp only [F, r, Function.update_eq_self, gramMatrix_regularLengths,
      Matrix.cofactor_unitDiagSymm4_zero_zero]; norm_num
  have h11 : F 1 1 r = -27 := by
    simp only [F, r, Function.update_eq_self, gramMatrix_regularLengths,
      Matrix.cofactor_unitDiagSymm4_one_one]; norm_num
  have h01 : F 0 1 r = 18 := by
    simp only [F, r, Function.update_eq_self, gramMatrix_regularLengths,
      Matrix.cofactor_unitDiagSymm4_zero_one]; norm_num
  have hsq27 : Real.sqrt ((-27 : ℝ) * (-27)) = 27 := by
    rw [show (-27 : ℝ) * (-27) = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprod : HasDerivAt (fun t ↦ F 0 0 t * F 1 1 t) (648 * Real.sqrt 3) r :=
    (hC00.mul hC11).congr_deriv (by rw [h00, h11]; ring)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (F 0 0 t * F 1 1 t)) (12 * Real.sqrt 3) r :=
    (hprod.sqrt (by rw [h00, h11]; norm_num)).congr_deriv (by rw [h00, h11, hsq27]; ring)
  have hdiv : HasDerivAt (fun t ↦ F 0 1 t / Real.sqrt (F 0 0 t * F 1 1 t))
      (-(8 * Real.sqrt 3 / 27)) r :=
    (hC01.div hsqrt (by rw [h00, h11, hsq27]; norm_num)).congr_deriv
      (by rw [h00, h11, h01, hsq27]; ring)
  have h1sub : 1 - (F 0 1 r / Real.sqrt (F 0 0 r * F 1 1 r)) ^ 2 = (Real.sqrt 5 / 3) ^ 2 := by
    rw [h00, h11, h01, hsq27, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine (hasDerivAt_arccos_of_sq_sub hdiv (by positivity) h1sub).congr_deriv ?_
  have h35 : Real.sqrt 3 * Real.sqrt 5 = Real.sqrt 15 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5_ne : Real.sqrt 5 ≠ 0 := by positivity
  field_simp [h5_ne]; linear_combination 27 * Real.sqrt 5 * h35 - 27 * Real.sqrt 3 * h5_sq

private lemma ne_complEdge (i : Fin 6) : i ≠ complEdge i := by
  fin_cases i <;> simp [complEdge_zero, complEdge_one, complEdge_two,
    complEdge_three, complEdge_four, complEdge_five]

/-- Diagonal entries of `dihedralJacobian regularLengths` equal `8 √15 / 45`. -/
theorem dihedralJacobian_regularLengths_diag (i : Fin 6) :
    dihedralJacobian regularLengths i i = 8 * Real.sqrt 15 / 45 := by
  rcases exists_edgePerm_pair (complEdge i) i (ne_complEdge i).symm with ⟨_, σ, _, hσ5⟩ | ⟨hc, _⟩
  · have h := dihedralJacobian_permLengths σ regularLengths_mem_lengthSpace 5 5
    rw [permLengths_regularLengths, hσ5] at h; rw [← h, dihedralJacobian_regularLengths_five_five]
  · exact absurd (complEdge_complEdge i).symm hc

/-- Opposite-edge entries of `dihedralJacobian regularLengths` equal `3 √15 / 45`. -/
theorem dihedralJacobian_regularLengths_compl (i : Fin 6) :
    dihedralJacobian regularLengths i (complEdge i) = 3 * Real.sqrt 15 / 45 := by
  rcases exists_edgePerm_pair i (complEdge i) (ne_complEdge i) with ⟨_, σ, hσ0, hσ5⟩ | ⟨hc, _⟩
  · have h := dihedralJacobian_permLengths σ regularLengths_mem_lengthSpace 0 5
    rw [permLengths_regularLengths, hσ0, hσ5] at h
    rw [← h, dihedralJacobian_zero_five regularLengths_mem_lengthSpace, regularLengths_apply,
      regularLengths_apply, sinh_arcosh_two, gramNegDet_regularLengths, sqrt_135,
      Real.mul_self_sqrt (by norm_num)]
    have h15_ne : Real.sqrt 15 ≠ 0 := by positivity
    field_simp [h15_ne]; linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  · exact absurd rfl hc

/-- Adjacent-edge entries of `dihedralJacobian regularLengths` equal `-2 √15 / 45`. -/
theorem dihedralJacobian_regularLengths_adj {i j : Fin 6} (hij : i ≠ j)
    (hcompl : j ≠ complEdge i) :
    dihedralJacobian regularLengths i j = -(2 * Real.sqrt 15 / 45) := by
  rcases exists_edgePerm_pair i j hij with ⟨hc, _⟩ | ⟨_, σ, hσ1, hσ5⟩
  · exact absurd hc hcompl
  · have h := dihedralJacobian_permLengths σ regularLengths_mem_lengthSpace 1 5
    rw [permLengths_regularLengths, hσ1, hσ5] at h
    rw [← h, dihedralJacobian_one_five regularLengths_mem_lengthSpace, regularLengths_apply,
      regularLengths_apply, sinh_arcosh_two, gramNegDet_regularLengths, gramMatrix_regularLengths,
      Matrix.cofactor_unitDiagSymm4_one_two, Matrix.cofactor_unitDiagSymm4_one_one, sqrt_135,
      Real.mul_self_sqrt (by norm_num)]
    have h15_ne : Real.sqrt 15 ≠ 0 := by positivity
    field_simp [h15_ne]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

private lemma reg_quad_eq_zero {d0 d1 d2 s0 s1 s2 : ℝ}
    (h : (5 / 2) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) + (3 / 2) * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) +
      2 * ((s0 - s1) ^ 2 + (s1 - s2) ^ 2 + (s2 - s0) ^ 2) = 0) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ s0 = 0 ∧ s1 = 0 ∧ s2 = 0 := by
  refine ⟨sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_,
    sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_⟩ <;>
    linarith [sq_nonneg d0, sq_nonneg d1, sq_nonneg d2, sq_nonneg s0, sq_nonneg s1,
      sq_nonneg s2, sq_nonneg (s0 - s1), sq_nonneg (s1 - s2), sq_nonneg (s2 - s0)]

/-- The dihedral Jacobian at `regularLengths` is strictly positive definite. -/
theorem dihedralJacobian_regularLengths_posDef {v : Fin 6 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v ((dihedralJacobian regularLengths).mulVec v) := by
  set c := Real.sqrt 15 / 45
  have hE : ∀ i j : Fin 6, dihedralJacobian regularLengths i j =
      if i = j then 8 * c else if j = complEdge i then 3 * c else -(2 * c) := by
    intro i j; split_ifs with h1 h2
    · subst h1; simpa [c, mul_div_assoc] using dihedralJacobian_regularLengths_diag i
    · subst h2; simpa [c, mul_div_assoc] using dihedralJacobian_regularLengths_compl i
    · simpa [c, mul_div_assoc] using dihedralJacobian_regularLengths_adj h1 h2
  set s0 := v 0 + v 5; set s1 := v 1 + v 4; set s2 := v 2 + v 3
  set d0 := v 0 - v 5; set d1 := v 1 - v 4; set d2 := v 2 - v 3
  have hexp : dotProduct v ((dihedralJacobian regularLengths).mulVec v) =
      c * ((5 / 2) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) + (3 / 2) * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) +
        2 * ((s0 - s1) ^ 2 + (s1 - s2) ^ 2 + (s2 - s0) ^ 2)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, hE,
      complEdge_zero, complEdge_one, complEdge_two, complEdge_three, complEdge_four, complEdge_five]
    norm_num [Fin.ext_iff]; dsimp [s0, s1, s2, d0, d1, d2]; ring
  rw [hexp]; refine mul_pos (by positivity) ?_
  have hnn : 0 ≤ (5 / 2) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) + (3 / 2) * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) +
      2 * ((s0 - s1) ^ 2 + (s1 - s2) ^ 2 + (s2 - s0) ^ 2) := by positivity
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso; apply hv
    obtain ⟨hd0, hd1, hd2, hs0, hs1, hs2⟩ := reg_quad_eq_zero hzero.symm
    ext e; fin_cases e <;> dsimp [s0, s1, s2, d0, d1, d2] at * <;> linarith
  · exact hpos

/-! #### Strict positive definiteness everywhere on `lengthSpace` by connectedness -/

private lemma continuous_sum_fin6 {X : Type*} [TopologicalSpace X] {f : Fin 6 → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin 6, f i x) := by
  simp only [Fin.sum_univ_six]; fun_prop

private lemma quad_mulVec_add_smul {A : Matrix (Fin 6) (Fin 6) ℝ} (hA : A.IsSymm)
    (v u : Fin 6 → ℝ) (ε : ℝ) :
    dotProduct (v + ε • u) (A.mulVec (v + ε • u)) =
      dotProduct v (A.mulVec v) + 2 * ε * dotProduct u (A.mulVec v) +
        ε ^ 2 * dotProduct u (A.mulVec u) := by
  have hsym : dotProduct v (A.mulVec u) = dotProduct u (A.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show A i j = A j i by simpa [Matrix.transpose_apply] using congrFun (congrFun hA.eq j) i]
    ring
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hsym]; ring

private lemma mulVec_eq_zero_of_psd_of_quad_eq_zero {A : Matrix (Fin 6) (Fin 6) ℝ} (hA : A.IsSymm)
    (hpsd : ∀ w : Fin 6 → ℝ, 0 ≤ dotProduct w (A.mulVec w)) {v : Fin 6 → ℝ}
    (hv : dotProduct v (A.mulVec v) = 0) : A.mulVec v = 0 := by
  set u := A.mulVec v
  have ha_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun e _ ↦ mul_self_nonneg (u e)
  have hb_nn : 0 ≤ dotProduct u (A.mulVec u) := hpsd u
  have ha_zero : dotProduct u u = 0 := by
    by_contra hne
    have ha_pos : 0 < dotProduct u u := lt_of_le_of_ne ha_nn (Ne.symm hne)
    set ε := -(dotProduct u u) / (dotProduct u (A.mulVec u) + 1)
    have hq := hpsd (v + ε • u); rw [quad_mulVec_add_smul hA v u ε, hv, zero_add] at hq
    have hden_pos : 0 < dotProduct u (A.mulVec u) + 1 := by linarith
    have hneg : 2 * ε * dotProduct u u + ε ^ 2 * dotProduct u (A.mulVec u) < 0 := by
      rw [show 2 * ε * dotProduct u u + ε ^ 2 * dotProduct u (A.mulVec u) =
          -(dotProduct u u) ^ 2 * (dotProduct u (A.mulVec u) + 2) /
            (dotProduct u (A.mulVec u) + 1) ^ 2 by dsimp [ε]; field_simp [hden_pos.ne']; ring]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ha_pos))
        (by linarith)) (sq_pos_of_pos hden_pos)
    linarith
  ext e
  have hle := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (u k)) (Finset.mem_univ e)
  exact mul_self_eq_zero.mp (le_antisymm (hle.trans ha_zero.le) (mul_self_nonneg (u e)))

/-- Luo's strict positive-definiteness theorem: for every `ℓ ∈ lengthSpace`, the symmetric
dihedral-angle Jacobian `dihedralJacobian ℓ` is strictly positive definite. -/
theorem dihedralJacobian_posDef {ℓ : Fin 6 → ℝ} (hℓ : ℓ ∈ lengthSpace)
    {v : Fin 6 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v ((dihedralJacobian ℓ).mulVec v) := by
  obtain ⟨γ, hγ⟩ :=
    isPathConnected_lengthSpace.joinedIn regularLengths regularLengths_mem_lengthSpace ℓ hℓ
  have hJcont : Continuous (fun t : unitInterval ↦ dihedralJacobian (γ t)) :=
    continuousOn_dihedralJacobian.comp_continuous γ.continuous hγ
  let S : Set unitInterval :=
    {t | ∀ w : Fin 6 → ℝ, w ≠ 0 → 0 < dotProduct w ((dihedralJacobian (γ t)).mulVec w)}
  have h0 : (0 : unitInterval) ∈ S := fun w hw ↦ by
    simpa [γ.source] using dihedralJacobian_regularLengths_posDef hw
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
    let K : Set (Fin 6 → ℝ) := {w | ∑ e : Fin 6, w e ^ 2 = 1}
    have hK_le : ∀ w ∈ K, ∀ e : Fin 6, |w e| ≤ 1 := fun w hw e ↦ by
      have hle : w e ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (w k)) (Finset.mem_univ e)).trans_eq hw
      nlinarith [sq_abs (w e), abs_nonneg (w e)]
    have hK_sub : K ⊆ Metric.closedBall (0 : Fin 6 → ℝ) 1 := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun e ↦ by simpa [Real.norm_eq_abs] using hK_le w hw e
    have hK_closed : IsClosed K :=
      isClosed_eq (continuous_sum_fin6 fun e ↦ (continuous_apply e).pow 2) continuous_const
    have hq0_cont : Continuous (fun w : Fin 6 → ℝ ↦
        dotProduct w ((dihedralJacobian (γ t₀)).mulVec w)) :=
      continuous_sum_fin6 fun i ↦ (continuous_apply i).mul
        (continuous_sum_fin6 fun j ↦ continuous_const.mul (continuous_apply j))
    obtain ⟨w₀, hw₀K, hw₀_min⟩ :=
      ((isCompact_closedBall (0 : Fin 6 → ℝ) 1).of_isClosed_subset hK_closed hK_sub).exists_isMinOn
        ⟨Pi.single 0 1, by simp [K, Pi.single_apply]⟩ hq0_cont.continuousOn
    set m := dotProduct w₀ ((dihedralJacobian (γ t₀)).mulVec w₀)
    have hm_pos : 0 < m := ht₀ w₀ fun h ↦ by simp [K, h] at hw₀K
    have hdiff_cont : Continuous (fun t : unitInterval ↦
        ∑ i : Fin 6, ∑ j : Fin 6, |dihedralJacobian (γ t) i j - dihedralJacobian (γ t₀) i j|) :=
      continuous_sum_fin6 fun i ↦ continuous_sum_fin6 fun j ↦
        (((continuous_apply j).comp ((continuous_apply i).comp hJcont)).sub continuous_const).abs
    filter_upwards [(isOpen_lt hdiff_cont (continuous_const (y := m))).mem_nhds
      (by simpa using hm_pos)] with t ht w hw
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hw
    have hsum_pos : 0 < ∑ e : Fin 6, w e ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero he₀)
      (Finset.single_le_sum (fun e _ ↦ sq_nonneg (w e)) (Finset.mem_univ e₀))
    set r := Real.sqrt (∑ e : Fin 6, w e ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    set u := r⁻¹ • w
    have huK : u ∈ K := by
      change ∑ e : Fin 6, (r⁻¹ * w e) ^ 2 = 1
      rw [show ∑ e : Fin 6, (r⁻¹ * w e) ^ 2 = (r ^ 2)⁻¹ * ∑ e : Fin 6, w e ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        Real.sq_sqrt hsum_pos.le, inv_mul_cancel₀ hsum_pos.ne']
    have hdiff_bound : |dotProduct u ((dihedralJacobian (γ t)).mulVec u) -
        dotProduct u ((dihedralJacobian (γ t₀)).mulVec u)| ≤
        ∑ i : Fin 6, ∑ j : Fin 6, |dihedralJacobian (γ t) i j - dihedralJacobian (γ t₀) i j| := by
      rw [show dotProduct u ((dihedralJacobian (γ t)).mulVec u) -
          dotProduct u ((dihedralJacobian (γ t₀)).mulVec u) = ∑ i : Fin 6, ∑ j : Fin 6,
            u i * (dihedralJacobian (γ t) i j - dihedralJacobian (γ t₀) i j) * u j by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [abs_mul, abs_mul]
      simpa using mul_le_mul (mul_le_mul_of_nonneg_right (hK_le u huK i) (abs_nonneg _))
        (hK_le u huK j) (abs_nonneg _) (by positivity)
    have hqu_pos : 0 < dotProduct u ((dihedralJacobian (γ t)).mulVec u) := by
      have hmin : m ≤ dotProduct u ((dihedralJacobian (γ t₀)).mulVec u) := hw₀_min huK
      linarith [(abs_le.mp hdiff_bound).1]
    have hscale : dotProduct w ((dihedralJacobian (γ t)).mulVec w) =
        r ^ 2 * dotProduct u ((dihedralJacobian (γ t)).mulVec u) := by
      have hw_eq : w = r • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      conv_lhs => rw [hw_eq]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hscale]; exact mul_pos (sq_pos_of_pos hr_pos) hqu_pos
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]; intro tn t htn hlim
    have hq_cont (w : Fin 6 → ℝ) :
        Continuous (fun s : unitInterval ↦ dotProduct w ((dihedralJacobian (γ s)).mulVec w)) :=
      continuous_sum_fin6 fun i ↦ continuous_const.mul (continuous_sum_fin6 fun j ↦
        ((continuous_apply j).comp ((continuous_apply i).comp hJcont)).mul continuous_const)
    have hpsd : ∀ w : Fin 6 → ℝ, 0 ≤ dotProduct w ((dihedralJacobian (γ t)).mulVec w) := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; simp
      · exact ge_of_tendsto' ((hq_cont w).continuousAt.tendsto.comp hlim) fun n ↦ (htn n w hw).le
    exact fun w hw ↦ (hpsd w).eq_or_lt.elim (fun hzero ↦
      absurd (mulVec_eq_zero_of_psd_of_quad_eq_zero (isSymm_dihedralJacobian (hγ t)) hpsd
        hzero.symm) (dihedralJacobian_mulVec_ne_zero (hγ t) hw)) id
  have h1 : (1 : unitInterval) ∈ S :=
    (IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0⟩).symm ▸ mem_univ 1
  simpa [γ.target] using h1 v hv

end HyperidealTetrahedron
