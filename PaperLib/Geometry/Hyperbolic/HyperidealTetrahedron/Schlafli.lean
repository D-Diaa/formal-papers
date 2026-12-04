module

public import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.Triangulation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Geometry.Hyperbolic.Simplex.Schlafli
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hyperideal Tetrahedra: Generalized Schläfli Differential Volume Formula and Co-Volume

This module proves the generalized three-dimensional hyperbolic Schläfli differential volume
formula for compactly truncated hyperideal tetrahedra, both along differentiable curves and as a
Fréchet derivative on the open length space `lengthSpace ⊆ (Fin 6 → ℝ)`, together with the exact
differential of the co-volume functional `covolume ℓ = 2 * volume ℓ + ∑ e, ℓ e * dihedralMap ℓ e`.

Given a differentiable path `ℓ : ℝ → Fin 6 → ℝ` passing through `ℓ s₀ ∈ lengthSpace`, we apply
the three-dimensional hyperbolic simplex Schläfli formula (`hasDerivAt_projSimplexVolume_deriv`)
to each of the eleven nondegenerate simplices in the canonical cone triangulation `triSimplex`
and group the resulting `66` edge–dihedral terms across all `32` undirected edges of the
triangulation:
* the `6` main hyperideal edges contribute `ℓ s₀ e * dβ e`;
* the `12` vertex-triangle edges have constant dihedral-angle sum `π / 2` (derivative `0`);
* the `12` boundary diagonal edges have constant dihedral-angle sum `π` (derivative `0`);
* the `2` interior edges have constant dihedral-angle sum `2 * π` (derivative `0`).

Integrating the directional derivative along coordinate-aligned segments in an open ball inside
`lengthSpace` via the mean value theorem upgrades the curve formula to the Fréchet derivative
`hasFDerivAt_volume`, from which `hasFDerivAt_covolume` follows immediately by the product rule.

## Main declarations

* **Smoothness of dihedral angles**: `contDiffAt_dihedralMap_apply`,
  `differentiableAt_dihedralMap_apply`, `continuousOn_fderiv_dihedralMap`.
* **Generalized Schläfli formula (curves and Fréchet derivative)**: `hasDerivAt_volume_deriv`,
  `hasDerivAt_volume`, `deriv_volume`, `hasFDerivAt_volume`, `differentiableAt_volume`,
  `fderiv_volume_apply`.
* **Co-volume functional and exact differential**: `covolume`, `covolume_def`,
  `hasFDerivAt_covolume`, `differentiableAt_covolume`, `fderiv_covolume_apply`,
  `hasDerivAt_covolume`.
* **Regular-tetrahedron instantiations**: `hasDerivAt_volume_regularLengths`,
  `fderiv_covolume_regularLengths`.

## References

* F. Luo and T. Yang, *Volume and rigidity of hyperbolic polyhedral 3-manifolds*, J. Topol. 11
  (2018), 1–29.
* J. Milnor, *The Schläfli differential equality*, in *Collected Papers*, Vol. 1, Publish or
  Perish, 1994, 281–295.
* R. Frigerio and C. Petronio, *Construction and recognition of hyperbolic 3-manifolds with
  geodesic boundary*, Trans. Amer. Math. Soc. 356 (2004), 3243–3282.
-/

public section

open Matrix Set Filter Topology
open scoped ContDiff

namespace HyperidealTetrahedron

/-! ### 1. Smoothness of the Gram matrix, length space, and dihedral angles -/

private lemma contDiff_finset_prod {ι : Type*} {n : WithTop ℕ∞} (s : Finset ι)
    {f : ι → (Fin 6 → ℝ) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_det_of_entries {m : Type*} [Fintype m] [DecidableEq m]
    {n : WithTop ℕ∞} {A : (Fin 6 → ℝ) → Matrix m m ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) :
    ContDiff ℝ n (fun x ↦ (A x).det) := by
  rw [show (fun x ↦ (A x).det) = fun x ↦ ∑ σ : Equiv.Perm m,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : m, A x (σ i) i by
    ext x; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ ↦ hA (σ i) i)

private lemma contDiff_cofactor_of_entries {n : WithTop ℕ∞}
    {A : (Fin 6 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) (a b : Fin 4) :
    ContDiff ℝ n (fun x ↦ (A x).cofactor a b) := by
  rw [show (fun x ↦ (A x).cofactor a b) = fun x ↦ (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) *
      ((A x).submatrix a.succAbove b.succAbove).det by
    ext x; exact Matrix.cofactor_eq_sign_mul_minor_det (A x) a b]
  exact contDiff_const.mul
    (contDiff_det_of_entries fun i j ↦ hA (a.succAbove i) (b.succAbove j))

private lemma contDiff_edgeLen {n : WithTop ℕ∞} (a b : Fin 4) :
    ContDiff ℝ n (fun ℓ : Fin 6 → ℝ ↦ edgeLen ℓ a b) := by
  by_cases hab : a = b
  · subst hab
    simpa [edgeLen_self] using (contDiff_const : ContDiff ℝ n (fun _ : Fin 6 → ℝ ↦ (0 : ℝ)))
  · rw [show (fun ℓ : Fin 6 → ℝ ↦ edgeLen ℓ a b) = fun ℓ ↦ ℓ (edgeIndexOfNe a b hab) by
      ext ℓ; exact edgeLen_of_ne ℓ hab]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) _).contDiff

private lemma contDiff_gramMatrix_entry {n : WithTop ℕ∞} (a b : Fin 4) :
    ContDiff ℝ n (fun ℓ : Fin 6 → ℝ ↦ gramMatrix ℓ a b) := by
  by_cases hab : a = b
  · subst hab
    simpa [gramMatrix_apply_same] using
      (contDiff_const : ContDiff ℝ n (fun _ : Fin 6 → ℝ ↦ (1 : ℝ)))
  · have heq : (fun ℓ : Fin 6 → ℝ ↦ gramMatrix ℓ a b) =
        fun ℓ ↦ -Real.cosh (edgeLen ℓ a b) := by
      ext ℓ; exact gramMatrix_apply_of_ne ℓ hab
    rw [heq]
    exact (Real.contDiff_cosh.comp (contDiff_edgeLen a b)).neg

private lemma contDiff_cofactor_gramMatrix {n : WithTop ℕ∞} (a b : Fin 4) :
    ContDiff ℝ n (fun ℓ : Fin 6 → ℝ ↦ (gramMatrix ℓ).cofactor a b) :=
  contDiff_cofactor_of_entries (fun i j ↦ contDiff_gramMatrix_entry i j) a b

private lemma isOpen_lengthSpace_aux : IsOpen lengthSpace := by
  have h1 : IsOpen {ℓ : Fin 6 → ℝ | ∀ e, 0 < ℓ e} := by
    rw [show {ℓ : Fin 6 → ℝ | ∀ e, 0 < ℓ e} =
        ⋂ e : Fin 6, (fun ℓ : Fin 6 → ℝ ↦ ℓ e) ⁻¹' Set.Ioi 0 by ext; simp]
    exact isOpen_iInter_of_finite fun e ↦ isOpen_Ioi.preimage (continuous_apply e)
  have hcont : Continuous gramNegDet := by
    rw [show gramNegDet = fun x ↦ -(gramMatrix x).det by ext x; exact gramNegDet_def x]
    exact (contDiff_det_of_entries (n := 0) contDiff_gramMatrix_entry).continuous.neg
  rw [lengthSpace_def]
  exact h1.inter (isOpen_lt continuous_const hcont)

/-- Each coordinate `ℓ ↦ dihedralMap ℓ e` is smooth (`C^∞`) at every point of `lengthSpace`. -/
theorem contDiffAt_dihedralMap_apply {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) (e : Fin 6) :
    ContDiffAt ℝ ∞ (fun ℓ ↦ dihedralMap ℓ e) ℓ₀ := by
  set a := (TauCeti.Hyperboloid.finFourCompl (edgePair e).1 (edgePair e).2).1
  set b := (TauCeti.Hyperboloid.finFourCompl (edgePair e).1 (edgePair e).2).2
  have ha := TauCeti.Hyperboloid.finFourCompl_ne_left (edgePair_ne e)
  have hb := TauCeti.Hyperboloid.finFourCompl_ne_right (edgePair_ne e)
  have hab : a ≠ b := TauCeti.Hyperboloid.finFourCompl_fst_ne_snd (edgePair_ne e)
  let g : (Fin 6 → ℝ) → ℝ := fun x ↦ (gramMatrix x).cofactor a b /
    Real.sqrt ((gramMatrix x).cofactor a a * (gramMatrix x).cofactor b b)
  rw [show (fun x ↦ dihedralMap x e) = Real.arccos ∘ g by
    ext x
    rw [dihedralMap_apply]
    exact dihedralAngle_of_compl x hab ha.1 ha.2 hb.1 hb.2 (edgePair_ne e)]
  have hprod_pos : 0 < (gramMatrix ℓ₀).cofactor a a * (gramMatrix ℓ₀).cofactor b b :=
    mul_pos_of_neg_of_neg (cofactor_gramMatrix_diag_neg ℓ₀ a) (cofactor_gramMatrix_diag_neg ℓ₀ b)
  have hden_pos : 0 < Real.sqrt ((gramMatrix ℓ₀).cofactor a a * (gramMatrix ℓ₀).cofactor b b) :=
    Real.sqrt_pos.mpr hprod_pos
  have hg : ContDiffAt ℝ ∞ g ℓ₀ :=
    (contDiff_cofactor_gramMatrix a b).contDiffAt.div
      (((contDiff_cofactor_gramMatrix a a).contDiffAt.mul
        (contDiff_cofactor_gramMatrix b b).contDiffAt).sqrt hprod_pos.ne') hden_pos.ne'
  have hjac := jacobi_gramMatrix_compl ℓ₀ hab ha.1 ha.2 hb.1 hb.2 (edgePair_ne e)
  have hsh : 0 < Real.sinh (edgeLen ℓ₀ (edgePair e).1 (edgePair e).2) := by
    rw [edgeLen_edgePair]; exact Real.sinh_pos_iff.mpr ((mem_lengthSpace.mp hℓ₀).1 e)
  have hlt : g ℓ₀ ^ 2 < 1 := by
    change ((gramMatrix ℓ₀).cofactor a b /
      Real.sqrt ((gramMatrix ℓ₀).cofactor a a * (gramMatrix ℓ₀).cofactor b b)) ^ 2 < 1
    rw [div_pow, Real.sq_sqrt hprod_pos.le, div_lt_one hprod_pos]
    nlinarith [mul_pos (mem_lengthSpace.mp hℓ₀).2 (sq_pos_of_pos hsh)]
  have hnem1 : g ℓ₀ ≠ -1 := fun h ↦ by rw [h] at hlt; norm_num at hlt
  have hne1 : g ℓ₀ ≠ 1 := fun h ↦ by rw [h] at hlt; norm_num at hlt
  exact (Real.contDiffAt_arccos hnem1 hne1).comp ℓ₀ hg

/-- Each coordinate `ℓ ↦ dihedralMap ℓ e` is differentiable at every point of `lengthSpace`. -/
theorem differentiableAt_dihedralMap_apply {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) (e : Fin 6) :
    DifferentiableAt ℝ (fun ℓ ↦ dihedralMap ℓ e) ℓ₀ :=
  (contDiffAt_dihedralMap_apply hℓ₀ e).differentiableAt (by simp)

/-- The Fréchet derivative of each dihedral angle coordinate `ℓ ↦ dihedralMap ℓ e` is continuous
on `lengthSpace`. -/
theorem continuousOn_fderiv_dihedralMap (e : Fin 6) :
    ContinuousOn (fun ℓ ↦ fderiv ℝ (fun x ↦ dihedralMap x e) ℓ) lengthSpace := fun _ hℓ ↦
  ((contDiffAt_dihedralMap_apply hℓ e).continuousAt_fderiv (by simp)).continuousWithinAt

/-! ### 2. Smooth edge-matrix family for the eleven triangulation simplices -/

private def triCorner : Fin 11 → Fin 4 → Fin 4 × Fin 4
  | 0 => ![(0, 1), (1, 0), (1, 2), (1, 3)]
  | 1 => ![(0, 1), (2, 0), (2, 1), (2, 3)]
  | 2 => ![(0, 1), (3, 0), (3, 1), (3, 2)]
  | 3 => ![(0, 1), (1, 2), (2, 1), (2, 3)]
  | 4 => ![(0, 1), (1, 2), (2, 3), (3, 2)]
  | 5 => ![(0, 1), (1, 2), (3, 2), (3, 1)]
  | 6 => ![(0, 1), (1, 2), (3, 1), (1, 3)]
  | 7 => ![(0, 1), (0, 2), (2, 0), (2, 3)]
  | 8 => ![(0, 1), (0, 2), (2, 3), (3, 2)]
  | 9 => ![(0, 1), (0, 2), (3, 2), (3, 0)]
  | 10 => ![(0, 1), (0, 2), (3, 0), (0, 3)]

private lemma triCorner_ne (k : Fin 11) (i : Fin 4) : (triCorner k i).1 ≠ (triCorner k i).2 := by
  fin_cases k <;> fin_cases i <;> decide

private lemma triSimplex_apply_eq_corner {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (k : Fin 11) (i : Fin 4) :
    triSimplex hu k i = hu.corner (triCorner_ne k i) := by
  fin_cases k <;> fin_cases i <;> simp [triSimplex_def, triCorner]

private noncomputable def cornerPairNegDot (ℓ : Fin 6 → ℝ) (a b c d : Fin 4) : ℝ :=
  -((Real.sinh (edgeLen ℓ a b))⁻¹ * (Real.sinh (edgeLen ℓ c d))⁻¹ *
    (Real.cosh (edgeLen ℓ a b) * Real.cosh (edgeLen ℓ c d) * gramMatrix ℓ a c +
     Real.cosh (edgeLen ℓ a b) * gramMatrix ℓ a d +
     Real.cosh (edgeLen ℓ c d) * gramMatrix ℓ b c +
     gramMatrix ℓ b d))

private lemma cornerPairNegDot_comm (ℓ : Fin 6 → ℝ) (a b c d : Fin 4) :
    cornerPairNegDot ℓ a b c d = cornerPairNegDot ℓ c d a b := by
  simp only [cornerPairNegDot, (isSymm_gramMatrix ℓ).apply c a, (isSymm_gramMatrix ℓ).apply d a,
    (isSymm_gramMatrix ℓ).apply c b, (isSymm_gramMatrix ℓ).apply d b]
  ring

private lemma neg_lorentzForm_cornerVec_eq (ℓ : Fin 6 → ℝ)
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (a b c d : Fin 4) :
    -TauCeti.lorentzForm (cornerVec ℓ u a b) (cornerVec ℓ u c d) =
      cornerPairNegDot ℓ a b c d := by
  simp only [cornerVec_def, cornerPairNegDot, map_smul, map_add, smul_apply, add_apply,
    smul_eq_mul, hu.lorentzForm_eq]
  ring

private noncomputable def triEdgeMatrix (ℓ : Fin 6 → ℝ) (k : Fin 11) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ cornerPairNegDot ℓ (triCorner k i).1 (triCorner k i).2
    (triCorner k j).1 (triCorner k j).2

private lemma isSymm_triEdgeMatrix (ℓ : Fin 6 → ℝ) (k : Fin 11) :
    (triEdgeMatrix ℓ k).IsSymm := by
  ext i j
  exact cornerPairNegDot_comm ℓ _ _ _ _

private lemma edgeMatrix_triSimplex_eq {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) :
    TauCeti.Hyperboloid.edgeMatrix (triSimplex hu k) = triEdgeMatrix ℓ k := by
  ext i j
  rw [TauCeti.Hyperboloid.edgeMatrix_eq_neg_lorentzForm, triSimplex_apply_eq_corner,
    triSimplex_apply_eq_corner, hu.coe_corner, hu.coe_corner,
    neg_lorentzForm_cornerVec_eq ℓ hu]
  rfl

private lemma matrixFaceAngle_edgeMatrix_eq_dihedralAngle
    {v : Fin 4 → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hv : TauCeti.Hyperboloid.IsNondegenerateSimplex v) (i j : Fin 4) :
    TauCeti.Hyperboloid.matrixFaceAngle (TauCeti.Hyperboloid.edgeMatrix v) i j =
      TauCeti.Hyperboloid.dihedralAngle v i j := by
  rw [TauCeti.Hyperboloid.matrixFaceAngle_def, TauCeti.Hyperboloid.dihedralAngle_def,
    TauCeti.Hyperboloid.faceGramMatrix_eq_cofactor_div_three hv i j, neg_div]

private lemma contDiffAt_cornerPairNegDot {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace)
    {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d) :
    ContDiffAt ℝ ∞ (fun ℓ ↦ cornerPairNegDot ℓ a b c d) ℓ₀ := by
  have hs : ∀ {x y : Fin 4}, x ≠ y → ContDiffAt ℝ ∞ (fun ℓ ↦ (Real.sinh (edgeLen ℓ x y))⁻¹) ℓ₀ :=
    fun h ↦ ((Real.contDiff_sinh.comp (contDiff_edgeLen (n := ∞) _ _)).contDiffAt).inv
      (Real.sinh_pos_iff.mpr (edgeLen_pos (mem_lengthSpace.mp hℓ₀).1 h)).ne'
  have hc : ∀ x y : Fin 4, ContDiffAt ℝ ∞ (fun ℓ ↦ Real.cosh (edgeLen ℓ x y)) ℓ₀ :=
    fun x y ↦ (Real.contDiff_cosh.comp (contDiff_edgeLen (n := ∞) x y)).contDiffAt
  have hg : ∀ x y : Fin 4, ContDiffAt ℝ ∞ (fun ℓ ↦ gramMatrix ℓ x y) ℓ₀ :=
    fun x y ↦ (contDiff_gramMatrix_entry (n := ∞) x y).contDiffAt
  exact (((hs hab).mul (hs hcd)).mul
    ((((hc a b).mul (hc c d)).mul (hg a c) |>.add ((hc a b).mul (hg a d))).add
      ((hc c d).mul (hg b c)) |>.add (hg b d))).neg

private lemma differentiableAt_triEdgeMatrix_comp {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀)
    (k : Fin 11) (i j : Fin 4) :
    DifferentiableAt ℝ (fun s ↦ triEdgeMatrix (ℓ s) k i j) s₀ := by
  have hℓ_diff : DifferentiableAt ℝ ℓ s₀ :=
    differentiableAt_pi.mpr fun e ↦ (hℓ e).differentiableAt
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ triEdgeMatrix x k i j) (ℓ s₀) :=
    contDiffAt_cornerPairNegDot hℓ₀ (triCorner_ne k i) (triCorner_ne k j)
  exact (hcd.differentiableAt (by simp)).comp s₀ hℓ_diff

private noncomputable def triAngle (ℓ : Fin 6 → ℝ) (k : Fin 11) (i j : Fin 4) : ℝ :=
  TauCeti.Hyperboloid.matrixFaceAngle (triEdgeMatrix ℓ k) i j

private lemma triAngle_eq_dihedralAngle {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (k : Fin 11) (i j : Fin 4) :
    triAngle ℓ k i j = TauCeti.Hyperboloid.dihedralAngle (triSimplex hu k) i j := by
  rw [triAngle, ← edgeMatrix_triSimplex_eq hu k,
    matrixFaceAngle_edgeMatrix_eq_dihedralAngle (isNondegenerateSimplex_triSimplex hu k)]

private lemma triEdgeMatrix_deriv_data {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀) (k : Fin 11) :
    let E : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ triEdgeMatrix (ℓ s) k
    let dE : Matrix (Fin 4) (Fin 4) ℝ := fun r c ↦ deriv (fun s ↦ E s r c) s₀
    dE.IsSymm ∧ (∀ r, E s₀ r r = 1) ∧ (∀ r c, HasDerivAt (fun s ↦ E s r c) (dE r c) s₀) ∧
      (E s₀).det < 0 ∧ (∀ r, 0 < (E s₀).cofactor r r) ∧
      (∀ r c, r ≠ c → 1 < E s₀ r c) := by
  let hu₀ := isAdmissibleRealization_choleskyNormals hℓ₀
  have hnd := isNondegenerateSimplex_triSimplex hu₀ k
  have hEeq := edgeMatrix_triSimplex_eq hu₀ k
  refine ⟨?_, fun r ↦ ?_, fun r c ↦ (differentiableAt_triEdgeMatrix_comp hℓ₀ hℓ k r c).hasDerivAt,
    ?_, fun r ↦ ?_, fun r c hrc ↦ ?_⟩
  · ext r c
    exact congrArg (fun f ↦ deriv f s₀)
      (funext fun s ↦ (isSymm_triEdgeMatrix (ℓ s) k).apply c r).symm
  · change triEdgeMatrix (ℓ s₀) k r r = 1; rw [← hEeq, TauCeti.Hyperboloid.edgeMatrix_diag]
  · change (triEdgeMatrix (ℓ s₀) k).det < 0
    rw [← hEeq]; exact TauCeti.Hyperboloid.det_edgeMatrix_neg_iff.mp hnd
  · change 0 < (triEdgeMatrix (ℓ s₀) k).cofactor r r
    rw [← hEeq]; exact TauCeti.Hyperboloid.cofactor_edgeMatrix_diag_pos_three hnd r
  · change 1 < triEdgeMatrix (ℓ s₀) k r c
    rw [← hEeq]; exact TauCeti.Hyperboloid.one_lt_edgeMatrix_of_ne hnd hrc

private lemma differentiableAt_triAngle_comp {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀)
    (k : Fin 11) {i j : Fin 4} (hij : i ≠ j) :
    DifferentiableAt ℝ (fun s ↦ triAngle (ℓ s) k i j) s₀ := by
  obtain ⟨hdESymm, hDiag, hDeriv, hDet, hCof, hOff⟩ := triEdgeMatrix_deriv_data hℓ₀ hℓ k
  have ha := TauCeti.Hyperboloid.finFourCompl_ne_left hij
  have hb := TauCeti.Hyperboloid.finFourCompl_ne_right hij
  have hab := TauCeti.Hyperboloid.finFourCompl_fst_ne_snd hij
  exact (TauCeti.Hyperboloid.hasDerivAt_matrixFaceAngle (isSymm_triEdgeMatrix (ℓ s₀) k)
    hdESymm hDiag hDeriv hDet hCof hij hab ha.1 ha.2 hb.1 hb.2 (hOff _ _ hab)).differentiableAt

private lemma hasDerivAt_projSimplexVolume_triEdgeMatrix {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ}
    {s₀ : ℝ} (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀)
    (k : Fin 11) :
    HasDerivAt (fun s ↦ TauCeti.Hyperboloid.projSimplexVolume (triEdgeMatrix (ℓ s) k))
      (-(1 / 2 : ℝ) * (
        Real.arcosh (triEdgeMatrix (ℓ s₀) k 2 3) * deriv (fun s ↦ triAngle (ℓ s) k 0 1) s₀ +
        Real.arcosh (triEdgeMatrix (ℓ s₀) k 1 3) * deriv (fun s ↦ triAngle (ℓ s) k 0 2) s₀ +
        Real.arcosh (triEdgeMatrix (ℓ s₀) k 1 2) * deriv (fun s ↦ triAngle (ℓ s) k 0 3) s₀ +
        Real.arcosh (triEdgeMatrix (ℓ s₀) k 0 3) * deriv (fun s ↦ triAngle (ℓ s) k 1 2) s₀ +
        Real.arcosh (triEdgeMatrix (ℓ s₀) k 0 2) * deriv (fun s ↦ triAngle (ℓ s) k 1 3) s₀ +
        Real.arcosh (triEdgeMatrix (ℓ s₀) k 0 1) * deriv (fun s ↦ triAngle (ℓ s) k 2 3) s₀))
      s₀ := by
  obtain ⟨hdESymm, hDiag, hDeriv, hDet, hCof, hOff⟩ := triEdgeMatrix_deriv_data hℓ₀ hℓ k
  exact TauCeti.Hyperboloid.hasDerivAt_projSimplexVolume_deriv
    (isSymm_triEdgeMatrix (ℓ s₀) k) hdESymm hDiag hDeriv hDet hCof hOff

/-! ### 3. Pointwise dihedral-angle sum identities around all 32 edges -/

private def IsPosMul (x y : ℝ × EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ x = c • y

private lemma isPosMul_self (x : ℝ × EuclideanSpace ℝ (Fin 3)) : IsPosMul x x :=
  ⟨1, one_pos, (one_smul ℝ x).symm⟩

private lemma isPosMul_neg {x y : ℝ × EuclideanSpace ℝ (Fin 3)} (h : IsPosMul x y) :
    IsPosMul (-x) (-y) := by
  obtain ⟨c, hc, rfl⟩ := h; exact ⟨c, hc, by rw [smul_neg]⟩

private lemma isSpacelikeUnit_neg {n : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hn : TauCeti.Hyperboloid.IsSpacelikeUnit n) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (-n) := by
  rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff] at hn ⊢
  rw [map_neg, map_neg, neg_apply, neg_neg]; exact hn

private noncomputable def dualLin (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3))
    (a₀ a₁ a₂ a₃ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  a₀ • TauCeti.Hyperboloid.dualFaceVec u 0 + a₁ • TauCeti.Hyperboloid.dualFaceVec u 1 +
  a₂ • TauCeti.Hyperboloid.dualFaceVec u 2 + a₃ • TauCeti.Hyperboloid.dualFaceVec u 3

private lemma dualLin_add (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3))
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    dualLin u a₀ a₁ a₂ a₃ + dualLin u b₀ b₁ b₂ b₃ =
      dualLin u (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  simp only [dualLin, add_smul]; abel

private lemma dualLin_smul (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3))
    (r a₀ a₁ a₂ a₃ : ℝ) :
    r • dualLin u a₀ a₁ a₂ a₃ = dualLin u (r * a₀) (r * a₁) (r * a₂) (r * a₃) := by
  simp only [dualLin, smul_add, smul_smul]

private lemma dualLin_neg (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3))
    (a₀ a₁ a₂ a₃ : ℝ) :
    -dualLin u a₀ a₁ a₂ a₃ = dualLin u (-a₀) (-a₁) (-a₂) (-a₃) := by
  simp only [dualLin, neg_smul]; abel

private lemma dualLin_zero (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    dualLin u 0 0 0 0 = 0 := by
  simp [dualLin]

private lemma lorentzForm_dualLin_normal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (a₀ a₁ a₂ a₃ : ℝ) (b : Fin 4) :
    TauCeti.lorentzForm (dualLin u a₀ a₁ a₂ a₃) (u b) = -(![a₀, a₁, a₂, a₃] b) := by
  simp only [dualLin, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
  fin_cases b <;> simp

private lemma lorentzForm_dualLin_corner {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (a₀ a₁ a₂ a₃ : ℝ) {x y : Fin 4} (hxy : x ≠ y) :
    TauCeti.lorentzForm (dualLin u a₀ a₁ a₂ a₃)
        (hu.corner hxy : ℝ × EuclideanSpace ℝ (Fin 3)) =
      -(Real.sinh (edgeLen ℓ x y))⁻¹ *
        (![a₀, a₁, a₂, a₃] x * Real.cosh (edgeLen ℓ x y) + ![a₀, a₁, a₂, a₃] y) := by
  rw [hu.coe_corner, cornerVec_def, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
    lorentzForm_dualLin_normal hu, lorentzForm_dualLin_normal hu]
  ring

private lemma eq_of_lorentzForm_normals_eq {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {x y : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h : ∀ b : Fin 4, TauCeti.lorentzForm x (u b) = TauCeti.lorentzForm y (u b)) : x = y := by
  have h0 : x - y + TauCeti.Hyperboloid.dualFaceVec u 0 =
      TauCeti.Hyperboloid.dualFaceVec u 0 :=
    TauCeti.Hyperboloid.dualFaceVec_eq_of_lorentzForm hu.linearIndependent fun b ↦ by
      simp [map_add, map_sub, h b,
        TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
  exact sub_eq_zero.mp (add_eq_right.mp h0)

private lemma normal_eq_dualLin {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (a : Fin 4) :
    u a = dualLin u (-gramMatrix ℓ a 0) (-gramMatrix ℓ a 1)
      (-gramMatrix ℓ a 2) (-gramMatrix ℓ a 3) := by
  refine eq_of_lorentzForm_normals_eq hu fun b ↦ ?_
  rw [hu.lorentzForm_eq, lorentzForm_dualLin_normal hu]
  fin_cases b <;> simp

private lemma isPosMul_hexNormal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) (a : Fin 4) :
    IsPosMul (hexNormal u a) (TauCeti.Hyperboloid.dualFaceVec u a) := by
  have hpos : 0 < TauCeti.lorentzForm (TauCeti.Hyperboloid.dualFaceVec u a)
      (TauCeti.Hyperboloid.dualFaceVec u a) := by
    rw [TauCeti.Hyperboloid.lorentzForm_dualFaceVec_self_pos_iff hu.linearIndependent a,
      hu.normalGramMatrix_eq]
    exact cofactor_gramMatrix_diag_neg ℓ a
  exact ⟨(Real.sqrt _)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hpos), hexNormal_def u a⟩

private lemma lorentzForm_hexNormal_corner_neg {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b c : Fin 4} (hab : a ≠ b) (hc : c = a ∨ c = b) :
    TauCeti.lorentzForm (hexNormal u c)
      (hu.corner hab : ℝ × EuclideanSpace ℝ (Fin 3)) < 0 := by
  obtain ⟨r, hr, hreq⟩ := isPosMul_hexNormal hu c
  have hs : 0 < Real.sinh (edgeLen ℓ a b) := Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos hab)
  have hch : 1 ≤ Real.cosh (edgeLen ℓ a b) := Real.one_le_cosh _
  simp only [hreq, hu.coe_corner, cornerVec_def, map_smul, map_add, smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_dualFaceVec_normal hu.linearIndependent]
  rcases hc with rfl | rfl
  · simp only [↓reduceIte, hab, mul_neg_one, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · simp only [hab.symm, ↓reduceIte, mul_zero, zero_add, mul_neg_one]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) (by linarith)

private lemma isPosMul_faceNormal {v : Fin 4 → TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hv : TauCeti.Hyperboloid.IsNondegenerateSimplex v) {i : Fin 4}
    {N : ℝ × EuclideanSpace ℝ (Fin 3)}
    (horth : ∀ j : Fin 4, j ≠ i →
      TauCeti.lorentzForm N (v j : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hneg : TauCeti.lorentzForm N (v i : ℝ × EuclideanSpace ℝ (Fin 3)) < 0) :
    IsPosMul (TauCeti.Hyperboloid.faceNormal v i) N := by
  set c : ℝ := -TauCeti.lorentzForm N (v i : ℝ × EuclideanSpace ℝ (Fin 3))
  have hc : 0 < c := neg_pos.mpr hneg
  have hdual : c⁻¹ • N = TauCeti.Hyperboloid.dualVec v i :=
    TauCeti.Hyperboloid.dualVec_eq_of_lorentzForm hv fun j ↦ by
      rw [map_smul, smul_apply, smul_eq_mul]
      by_cases hji : i = j
      · subst hji
        simp [show TauCeti.lorentzForm N (v i : ℝ × EuclideanSpace ℝ (Fin 3)) = -c by linarith,
          hc.ne']
      · simp [hji, horth j (Ne.symm hji)]
  have hpos := TauCeti.Hyperboloid.lorentzForm_dualVec_self_pos (by decide : 1 ≤ 3) hv i
  refine ⟨(Real.sqrt (TauCeti.lorentzForm (TauCeti.Hyperboloid.dualVec v i)
      (TauCeti.Hyperboloid.dualVec v i)))⁻¹ * c⁻¹,
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)) (inv_pos.mpr hc), ?_⟩
  rw [TauCeti.Hyperboloid.faceNormal_def, ← hdual, smul_smul]

private lemma eq_neg_of_isPosMul_neg {x y N : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : TauCeti.Hyperboloid.IsSpacelikeUnit x) (hy : TauCeti.Hyperboloid.IsSpacelikeUnit y)
    (h1 : IsPosMul x N) (h2 : IsPosMul y (-N)) : y = -x := by
  obtain ⟨c₁, hc₁, rfl⟩ := h1
  obtain ⟨c₂, hc₂, rfl⟩ := h2
  have hratio : c₂ • (-N) = -(c₂ / c₁) • (c₁ • N) := by
    rw [smul_neg, neg_smul, smul_smul, div_mul_cancel₀ _ hc₁.ne']
  have h1' := TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp hx
  have h2' := TauCeti.Hyperboloid.isSpacelikeUnit_iff.mp hy
  have h2'' : (-(c₂ / c₁)) * (-(c₂ / c₁)) * TauCeti.lorentzForm (c₁ • N) (c₁ • N) = 1 := by
    rw [← h2', hratio]; simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [h1', mul_one] at h2''
  have hpos : 0 < c₂ / c₁ := div_pos hc₂ hc₁
  have heq1 : c₂ / c₁ = 1 := by nlinarith
  rw [hratio, heq1, neg_one_smul]

private lemma abs_lorentzForm_lt_one_of_corner {n₁ n₂ : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hn₁ : TauCeti.Hyperboloid.IsSpacelikeUnit n₁)
    (hn₂ : TauCeti.Hyperboloid.IsSpacelikeUnit n₂)
    (p : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)))
    (hp₁ : TauCeti.lorentzForm n₁ (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hp₂ : TauCeti.lorentzForm n₂ (p : ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (q : ℝ × EuclideanSpace ℝ (Fin 3))
    (hq₁ : TauCeti.lorentzForm n₁ q = 0) (hq₂ : TauCeti.lorentzForm n₂ q ≠ 0) :
    |TauCeti.lorentzForm n₁ n₂| < 1 := by
  have hne : n₁ ≠ n₂ := fun h ↦ hq₂ (by rwa [← h])
  have hne_neg : n₁ ≠ -n₂ := fun h ↦ hq₂ (by
    have h0 := hq₁; rw [h, map_neg, neg_apply, neg_eq_zero] at h0; exact h0)
  refine (TauCeti.Hyperboloid.nonempty_inter_hyperboloidGeodesic_iff hn₁ hn₂ hne hne_neg).mp ?_
  refine ⟨p, ?_, ?_⟩ <;>
    rw [TauCeti.Hyperboloid.mem_hyperboloidGeodesic, TauCeti.lorentzForm_comm] <;> assumption

private lemma angle_add_of_isPosMul {u₁ u₂ m U₁ U₂ M : ℝ × EuclideanSpace ℝ (Fin 3)} {c α β : ℝ}
    (hu₁ : TauCeti.Hyperboloid.IsSpacelikeUnit u₁) (hu₂ : TauCeti.Hyperboloid.IsSpacelikeUnit u₂)
    (hm : TauCeti.Hyperboloid.IsSpacelikeUnit m) (habs : |TauCeti.lorentzForm u₁ u₂| < 1)
    (h1 : IsPosMul u₁ U₁) (h2 : IsPosMul u₂ U₂) (h3 : IsPosMul m M)
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (heq : c • M = α • U₁ + β • U₂) :
    Real.arccos (TauCeti.lorentzForm u₁ m) + Real.arccos (TauCeti.lorentzForm m u₂) =
      Real.arccos (TauCeti.lorentzForm u₁ u₂) := by
  obtain ⟨c₁, hc₁, rfl⟩ := h1; obtain ⟨c₂, hc₂, rfl⟩ := h2; obtain ⟨c₃, hc₃, rfl⟩ := h3
  have hm_eq : c₃ • M = (c₃ * α / (c * c₁)) • (c₁ • U₁) + (c₃ * β / (c * c₂)) • (c₂ • U₂) := by
    have hM : M = c⁻¹ • (α • U₁ + β • U₂) := by
      rw [← heq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hM, smul_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> (congr 1; field_simp [hc.ne', hc₁.ne', hc₂.ne'])
  exact arccos_lorentzForm_add hu₁ hu₂ hm habs
    (div_pos (mul_pos hc₃ hα) (mul_pos hc hc₁)) (div_pos (mul_pos hc₃ hβ) (mul_pos hc hc₂)) hm_eq

private lemma angle_neg_add_of_isPosMul {n₁ n₂ m N₁ N₂ M : ℝ × EuclideanSpace ℝ (Fin 3)}
    {c α β : ℝ}
    (hn₁ : TauCeti.Hyperboloid.IsSpacelikeUnit n₁) (hn₂ : TauCeti.Hyperboloid.IsSpacelikeUnit n₂)
    (hm : TauCeti.Hyperboloid.IsSpacelikeUnit m) (habs : |TauCeti.lorentzForm n₁ n₂| < 1)
    (h1 : IsPosMul n₁ N₁) (h2 : IsPosMul n₂ N₂) (h3 : IsPosMul m M)
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (heq : c • M = α • (-N₁) + β • N₂) :
    Real.arccos (-TauCeti.lorentzForm n₁ m) + Real.arccos (-TauCeti.lorentzForm (-m) n₂) =
      Real.arccos (-TauCeti.lorentzForm n₁ n₂) := by
  have habs' : |TauCeti.lorentzForm (-n₁) n₂| < 1 := by
    rw [map_neg, neg_apply, abs_neg]; exact habs
  have h := angle_add_of_isPosMul (isSpacelikeUnit_neg hn₁) hn₂ hm habs' (isPosMul_neg h1)
    h2 h3 hc hα hβ heq
  rw [map_neg, neg_apply, neg_apply] at h
  rw [map_neg, neg_apply, neg_neg]
  exact h

private lemma angle_cycle_three_of_isPosMul {u₁ u₂ u₃ U₁ U₂ U₃ : ℝ × EuclideanSpace ℝ (Fin 3)}
    {α β γ : ℝ}
    (hu₁ : TauCeti.Hyperboloid.IsSpacelikeUnit u₁) (hu₂ : TauCeti.Hyperboloid.IsSpacelikeUnit u₂)
    (hu₃ : TauCeti.Hyperboloid.IsSpacelikeUnit u₃) (habs : |TauCeti.lorentzForm u₁ u₂| < 1)
    (h1 : IsPosMul u₁ U₁) (h2 : IsPosMul u₂ U₂) (h3 : IsPosMul u₃ U₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (heq : α • U₁ + β • U₂ + γ • U₃ = 0) :
    Real.arccos (TauCeti.lorentzForm u₁ u₂) + Real.arccos (TauCeti.lorentzForm u₂ u₃) +
      Real.arccos (TauCeti.lorentzForm u₃ u₁) = 2 * Real.pi := by
  obtain ⟨c₁, hc₁, rfl⟩ := h1; obtain ⟨c₂, hc₂, rfl⟩ := h2; obtain ⟨c₃, hc₃, rfl⟩ := h3
  have hsum : (α / c₁) • (c₁ • U₁) + (β / c₂) • (c₂ • U₂) + (γ / c₃) • (c₃ • U₃) = 0 := by
    rw [smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hc₁.ne',
      div_mul_cancel₀ _ hc₂.ne', div_mul_cancel₀ _ hc₃.ne']; exact heq
  exact arccos_lorentzForm_cycle_three hu₁ hu₂ hu₃ habs
    (div_pos hα hc₁) (div_pos hβ hc₂) (div_pos hγ hc₃) hsum

private lemma angle_pi_of_neg (n m : ℝ × EuclideanSpace ℝ (Fin 3)) :
    Real.arccos (-TauCeti.lorentzForm n m) + Real.arccos (-TauCeti.lorentzForm n (-m)) =
      Real.pi := by
  rw [map_neg, neg_neg, Real.arccos_neg]; ring

private noncomputable def triFN {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) (i : Fin 4) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  TauCeti.Hyperboloid.faceNormal (triSimplex hu k) i

private lemma isSpacelikeUnit_triFN {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) (i : Fin 4) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (triFN hu k i) :=
  TauCeti.Hyperboloid.isSpacelikeUnit_faceNormal (by decide)
    (isNondegenerateSimplex_triSimplex hu k) i

private lemma eq_neg_triFN {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {k₁ k₂ : Fin 11} {i₁ i₂ : Fin 4}
    {N : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h1 : IsPosMul (triFN hu k₁ i₁) N) (h2 : IsPosMul (triFN hu k₂ i₂) (-N)) :
    triFN hu k₂ i₂ = -triFN hu k₁ i₁ :=
  eq_neg_of_isPosMul_neg (isSpacelikeUnit_triFN hu k₁ i₁) (isSpacelikeUnit_triFN hu k₂ i₂) h1 h2

private lemma triAngle_eq_arccos {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) (i j : Fin 4) :
    triAngle ℓ k i j = Real.arccos (-TauCeti.lorentzForm (triFN hu k i) (triFN hu k j)) := by
  rw [triAngle_eq_dihedralAngle hu, TauCeti.Hyperboloid.dihedralAngle_def,
    TauCeti.Hyperboloid.faceGramMatrix_apply, triFN, triFN]

private lemma triAngle_comm {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) (i j : Fin 4) :
    triAngle ℓ k i j = triAngle ℓ k j i := by
  rw [triAngle_eq_arccos hu, triAngle_eq_arccos hu, TauCeti.lorentzForm_comm]

private lemma triFN_u {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) (i a : Fin 4)
    (horth : ∀ j : Fin 4, j ≠ i → (triCorner k j).1 = a := by decide)
    (hneg : (triCorner k i).1 ≠ a := by decide) :
    triFN hu k i = u a := by
  refine (TauCeti.Hyperboloid.faceNormal_eq_of_isSpacelikeUnit_orthogonal (by decide : 1 ≤ 3)
    (isNondegenerateSimplex_triSimplex hu k) (hu.isSpacelikeUnit a) (fun j hj ↦ ?_) ?_).symm
  · rw [triSimplex_apply_eq_corner, hu.coe_corner, TauCeti.lorentzForm_comm, ← horth j hj]
    exact lorentzForm_cornerVec_self_normal hu (triCorner_ne k j)
  · rw [triSimplex_apply_eq_corner, hu.coe_corner, TauCeti.lorentzForm_comm]
    exact lorentzForm_cornerVec_normal_neg hu (triCorner_ne k i) hneg

private lemma triFN_hex {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) (k : Fin 11) (i a : Fin 4)
    (horth : ∀ j : Fin 4, j ≠ i → (triCorner k j).1 ≠ a ∧ (triCorner k j).2 ≠ a := by decide)
    (hneg : a = (triCorner k i).1 ∨ a = (triCorner k i).2 := by decide) :
    triFN hu k i = hexNormal u a := by
  refine (TauCeti.Hyperboloid.faceNormal_eq_of_isSpacelikeUnit_orthogonal (by decide : 1 ≤ 3)
    (isNondegenerateSimplex_triSimplex hu k) (isSpacelikeUnit_hexNormal hu a)
    (fun j hj ↦ ?_) ?_).symm
  · rw [triSimplex_apply_eq_corner, TauCeti.lorentzForm_comm]
    exact TauCeti.Hyperboloid.mem_hyperboloidGeodesic.mp
      (corner_mem_hyperboloidGeodesic_hexNormal hu (triCorner_ne k j) (horth j hj).1 (horth j hj).2)
  · rw [triSimplex_apply_eq_corner]
    exact lorentzForm_hexNormal_corner_neg hu (triCorner_ne k i) hneg

private lemma one_lt_cosh_len {ℓ : Fin 6 → ℝ} (hpos : ∀ e, 0 < ℓ e) (e : Fin 6) :
    1 < Real.cosh (ℓ e) := by
  have hs : 0 < Real.sinh (ℓ e) := Real.sinh_pos_iff.mpr (hpos e)
  nlinarith [Real.cosh_sq_sub_sinh_sq (ℓ e), Real.one_le_cosh (ℓ e)]

private lemma arccos_neg_lorentzForm_hex_hex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b c d : Fin 4} (hab : a ≠ b := by decide) (hac : a ≠ c := by decide)
    (had : a ≠ d := by decide) (hbc : b ≠ c := by decide) (hbd : b ≠ d := by decide)
    (hcd : c ≠ d := by decide) :
    Real.arccos (-TauCeti.lorentzForm (hexNormal u a) (hexNormal u b)) =
      dihedralAngle ℓ c d := by
  rw [lorentzForm_hexNormal_hexNormal hu hab hac had hbc hbd hcd, neg_neg]
  have hmem := dihedralAngle_mem_Ioo hu.mem_lengthSpace hcd
  exact Real.arccos_cos hmem.1.le hmem.2.le

private lemma arccos_neg_lorentzForm_u_hex {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b := by decide) :
    Real.arccos (-TauCeti.lorentzForm (u a) (hexNormal u b)) = Real.pi / 2 := by
  rw [TauCeti.lorentzForm_comm, lorentzForm_hexNormal_normal_of_ne hu hab.symm, neg_zero,
    Real.arccos_zero]

private lemma triAngle_hex_hex {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {k : Fin 11} {i j a b c d : Fin 4}
    (hi : triFN hu k i = hexNormal u a) (hj : triFN hu k j = hexNormal u b)
    (hab : a ≠ b := by decide) (hac : a ≠ c := by decide) (had : a ≠ d := by decide)
    (hbc : b ≠ c := by decide) (hbd : b ≠ d := by decide) (hcd : c ≠ d := by decide) :
    triAngle ℓ k i j = dihedralAngle ℓ c d := by
  rw [triAngle_eq_arccos hu, hi, hj, arccos_neg_lorentzForm_hex_hex hu hab hac had hbc hbd hcd]

private lemma triAngle_u_hex {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {k : Fin 11} {i j a b : Fin 4}
    (hi : triFN hu k i = u a) (hj : triFN hu k j = hexNormal u b) (hab : a ≠ b := by decide) :
    triAngle ℓ k i j = Real.pi / 2 := by
  rw [triAngle_eq_arccos hu, hi, hj, arccos_neg_lorentzForm_u_hex hu hab]

private lemma triAngle_pi_left {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {k₁ k₂ : Fin 11} {i₁ j₁ i₂ j₂ : Fin 4}
    {n v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h1 : triFN hu k₁ i₁ = n) (h2 : triFN hu k₂ i₂ = n)
    (hm : IsPosMul (triFN hu k₁ j₁) v) (hm' : IsPosMul (triFN hu k₂ j₂) (-v)) :
    triAngle ℓ k₁ i₁ j₁ + triAngle ℓ k₂ i₂ j₂ = Real.pi := by
  rw [triAngle_eq_arccos hu, triAngle_eq_arccos hu, h1, h2, eq_neg_triFN hu hm hm', angle_pi_of_neg]

/-! #### Explicit interior face normal vectors `intVec` for the 12 shared interior faces -/

private noncomputable def intVec (ℓ : Fin 6 → ℝ) (u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    Fin 12 → ℝ × EuclideanSpace ℝ (Fin 3)
  | 0 => dualLin u 1 (-Real.cosh (ℓ 0)) (Real.cosh (ℓ 0) * Real.cosh (ℓ 3))
      (Real.cosh (ℓ 0) * Real.cosh (ℓ 4))
  | 1 => dualLin u (Real.cosh (ℓ 3)) (-Real.cosh (ℓ 0) * Real.cosh (ℓ 3)) (Real.cosh (ℓ 0))
      (-Real.cosh (ℓ 0) * Real.cosh (ℓ 5))
  | 2 => dualLin u (-Real.cosh (ℓ 1)) (Real.cosh (ℓ 0) * Real.cosh (ℓ 1)) 1 (-Real.cosh (ℓ 5))
  | 3 => dualLin u (Real.cosh (ℓ 4)) (-Real.cosh (ℓ 0) * Real.cosh (ℓ 4))
      (-Real.cosh (ℓ 0) * Real.cosh (ℓ 5)) (Real.cosh (ℓ 0))
  | 4 => dualLin u (-Real.cosh (ℓ 2)) (Real.cosh (ℓ 0) * Real.cosh (ℓ 2)) (-Real.cosh (ℓ 5)) 1
  | 5 => dualLin u 1 (-Real.cosh (ℓ 0)) (Real.cosh (ℓ 0) * Real.cosh (ℓ 3))
      (-Real.cosh (ℓ 0) * Real.cosh (ℓ 3) * Real.cosh (ℓ 5))
  | 6 => dualLin u (-1) (Real.cosh (ℓ 0)) 0 0
  | 7 => dualLin u (Real.cosh (ℓ 5)) (-Real.cosh (ℓ 0) * Real.cosh (ℓ 5))
      (Real.cosh (ℓ 0) * Real.cosh (ℓ 3) * Real.cosh (ℓ 5)) (-Real.cosh (ℓ 0) * Real.cosh (ℓ 3))
  | 8 => dualLin u (Real.cosh (ℓ 4)) (-Real.cosh (ℓ 0) * Real.cosh (ℓ 4))
      (Real.cosh (ℓ 0) * Real.cosh (ℓ 3) * Real.cosh (ℓ 4)) (Real.cosh (ℓ 0))
  | 9 => dualLin u (-1) (Real.cosh (ℓ 0)) (Real.cosh (ℓ 1)) (-Real.cosh (ℓ 1) * Real.cosh (ℓ 5))
  | 10 => dualLin u (-Real.cosh (ℓ 5)) (Real.cosh (ℓ 0) * Real.cosh (ℓ 5))
      (Real.cosh (ℓ 1) * Real.cosh (ℓ 5)) (-Real.cosh (ℓ 1))
  | 11 => dualLin u (-Real.cosh (ℓ 2)) (Real.cosh (ℓ 0) * Real.cosh (ℓ 2))
      (Real.cosh (ℓ 1) * Real.cosh (ℓ 2)) 1

private lemma isPosMul_dualLin_faceNormal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (k : Fin 11) (i : Fin 4) (a₀ a₁ a₂ a₃ : ℝ)
    (horth : ∀ j : Fin 4, j ≠ i →
      ![a₀, a₁, a₂, a₃] (triCorner k j).1 *
        Real.cosh (edgeLen ℓ (triCorner k j).1 (triCorner k j).2) +
      ![a₀, a₁, a₂, a₃] (triCorner k j).2 = 0)
    (hpos : 0 < ![a₀, a₁, a₂, a₃] (triCorner k i).1 *
        Real.cosh (edgeLen ℓ (triCorner k i).1 (triCorner k i).2) +
      ![a₀, a₁, a₂, a₃] (triCorner k i).2) :
    IsPosMul (triFN hu k i) (dualLin u a₀ a₁ a₂ a₃) := by
  refine isPosMul_faceNormal (isNondegenerateSimplex_triSimplex hu k) (fun j hj ↦ ?_) ?_
  · rw [triSimplex_apply_eq_corner, lorentzForm_dualLin_corner hu, horth j hj, mul_zero]
  · rw [triSimplex_apply_eq_corner, lorentzForm_dualLin_corner hu]
    have hs : 0 < Real.sinh (edgeLen ℓ (triCorner k i).1 (triCorner k i).2) :=
      Real.sinh_pos_iff.mpr (edgeLen_pos hu.pos (triCorner_ne k i))
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hs)) hpos

private lemma isPosMul_neg_dualLin_faceNormal {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (k : Fin 11) (i : Fin 4) (a₀ a₁ a₂ a₃ : ℝ)
    (horth : ∀ j : Fin 4, j ≠ i →
      ![a₀, a₁, a₂, a₃] (triCorner k j).1 *
        Real.cosh (edgeLen ℓ (triCorner k j).1 (triCorner k j).2) +
      ![a₀, a₁, a₂, a₃] (triCorner k j).2 = 0)
    (hneg : ![a₀, a₁, a₂, a₃] (triCorner k i).1 *
        Real.cosh (edgeLen ℓ (triCorner k i).1 (triCorner k i).2) +
      ![a₀, a₁, a₂, a₃] (triCorner k i).2 < 0) :
    IsPosMul (triFN hu k i) (-dualLin u a₀ a₁ a₂ a₃) := by
  have hvec : ∀ x : Fin 4, ![-a₀, -a₁, -a₂, -a₃] x = -(![a₀, a₁, a₂, a₃] x) := fun x ↦ by
    fin_cases x <;> rfl
  rw [dualLin_neg]
  refine isPosMul_dualLin_faceNormal hu k i (-a₀) (-a₁) (-a₂) (-a₃) (fun j hj ↦ ?_) ?_
  · rw [hvec, hvec]; linarith [horth j hj]
  · rw [hvec, hvec]; linarith

private lemma intFace_isPosMul_lo {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    (IsPosMul (triFN hu 6 2) (intVec ℓ u 0) ∧ IsPosMul (triFN hu 0 1) (-intVec ℓ u 0)) ∧
    (IsPosMul (triFN hu 1 1) (intVec ℓ u 1) ∧ IsPosMul (triFN hu 3 1) (-intVec ℓ u 1)) ∧
    (IsPosMul (triFN hu 1 2) (intVec ℓ u 2) ∧ IsPosMul (triFN hu 7 1) (-intVec ℓ u 2)) ∧
    (IsPosMul (triFN hu 2 1) (intVec ℓ u 3) ∧ IsPosMul (triFN hu 5 1) (-intVec ℓ u 3)) ∧
    (IsPosMul (triFN hu 2 2) (intVec ℓ u 4) ∧ IsPosMul (triFN hu 9 1) (-intVec ℓ u 4)) ∧
    (IsPosMul (triFN hu 3 2) (intVec ℓ u 5) ∧ IsPosMul (triFN hu 4 3) (-intVec ℓ u 5)) := by
  have hc0 := one_lt_cosh_len hu.pos 0; have hc1 := one_lt_cosh_len hu.pos 1
  have hc2 := one_lt_cosh_len hu.pos 2; have hc3 := one_lt_cosh_len hu.pos 3
  have hc4 := one_lt_cosh_len hu.pos 4; have hc5 := one_lt_cosh_len hu.pos 5
  have hp03 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 3) := by positivity
  have hp04 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 4) := by positivity
  have hp035 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 3) * Real.cosh (ℓ 5) := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [intVec]
    first
    | (apply isPosMul_dualLin_faceNormal hu
       · intro j hj; fin_cases j <;>
           simp_all [triCorner, edgeLen_def, edgeOfPair_def, mul_comm, mul_assoc]
       · simp [triCorner, edgeLen_def, edgeOfPair_def]; nlinarith)
    | (apply isPosMul_neg_dualLin_faceNormal hu
       · intro j hj; fin_cases j <;>
           simp_all [triCorner, edgeLen_def, edgeOfPair_def, mul_comm, mul_assoc]
       · simp [triCorner, edgeLen_def, edgeOfPair_def]; nlinarith)

private lemma intFace_isPosMul_hi {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    (IsPosMul (triFN hu 4 1) (intVec ℓ u 6) ∧ IsPosMul (triFN hu 8 1) (-intVec ℓ u 6)) ∧
    (IsPosMul (triFN hu 4 2) (intVec ℓ u 7) ∧ IsPosMul (triFN hu 5 3) (-intVec ℓ u 7)) ∧
    (IsPosMul (triFN hu 5 2) (intVec ℓ u 8) ∧ IsPosMul (triFN hu 6 3) (-intVec ℓ u 8)) ∧
    (IsPosMul (triFN hu 7 2) (intVec ℓ u 9) ∧ IsPosMul (triFN hu 8 3) (-intVec ℓ u 9)) ∧
    (IsPosMul (triFN hu 8 2) (intVec ℓ u 10) ∧ IsPosMul (triFN hu 9 3) (-intVec ℓ u 10)) ∧
    (IsPosMul (triFN hu 9 2) (intVec ℓ u 11) ∧ IsPosMul (triFN hu 10 3) (-intVec ℓ u 11)) := by
  have hc0 := one_lt_cosh_len hu.pos 0; have hc1 := one_lt_cosh_len hu.pos 1
  have hc2 := one_lt_cosh_len hu.pos 2; have hc3 := one_lt_cosh_len hu.pos 3
  have hc4 := one_lt_cosh_len hu.pos 4; have hc5 := one_lt_cosh_len hu.pos 5
  have hp03 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 3) := by positivity
  have hp04 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 4) := by positivity
  have hp15 : 0 < Real.cosh (ℓ 1) * Real.cosh (ℓ 5) := by positivity
  have hp034 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 3) * Real.cosh (ℓ 4) := by positivity
  have hp035 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 3) * Real.cosh (ℓ 5) := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [intVec]
    first
    | (apply isPosMul_dualLin_faceNormal hu
       · intro j hj; fin_cases j <;> simp_all [triCorner, edgeLen_def, edgeOfPair_def] <;> ring
       · simp [triCorner, edgeLen_def, edgeOfPair_def]; nlinarith)
    | (apply isPosMul_neg_dualLin_faceNormal hu
       · intro j hj; fin_cases j <;> simp_all [triCorner, edgeLen_def, edgeOfPair_def] <;> ring
       · simp [triCorner, edgeLen_def, edgeOfPair_def]; nlinarith)

private lemma dualLin_congr {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ} (h0 : a₀ = b₀) (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) :
    dualLin u a₀ a₁ a₂ a₃ = dualLin u b₀ b₁ b₂ b₃ := by
  rw [h0, h1, h2, h3]

private lemma isPosMul_hexNormal_dualLin {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u) :
    IsPosMul (hexNormal u 0) (dualLin u 1 0 0 0) ∧
    IsPosMul (hexNormal u 1) (dualLin u 0 1 0 0) ∧
    IsPosMul (hexNormal u 2) (dualLin u 0 0 1 0) ∧
    IsPosMul (hexNormal u 3) (dualLin u 0 0 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa [dualLin] using isPosMul_hexNormal hu _

private lemma lorentzForm_faceNormal_corner01 {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    (k : Fin 11) {i : Fin 4} (hi : i ≠ 0) :
    TauCeti.lorentzForm (triFN hu k i)
      (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [triFN, ← triSimplex_vertex_zero hu k]
  exact TauCeti.Hyperboloid.lorentzForm_faceNormal_vertex_eq_zero
    (isNondegenerateSimplex_triSimplex hu k) hi.symm

private lemma lorentzForm_hexNormal_corner01 {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a : Fin 4} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    TauCeti.lorentzForm (hexNormal u a)
      (hu.corner (by decide : (0 : Fin 4) ≠ 1) : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [TauCeti.lorentzForm_comm]
  exact TauCeti.Hyperboloid.mem_hyperboloidGeodesic.mp
    (corner_mem_hyperboloidGeodesic_hexNormal hu (by decide) ha0.symm ha1.symm)

private lemma abs_lorentzForm_lt_one_dualLin {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {n₁ n₂ : ℝ × EuclideanSpace ℝ (Fin 3)} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (hn₁ : TauCeti.Hyperboloid.IsSpacelikeUnit n₁) (hn₂ : TauCeti.Hyperboloid.IsSpacelikeUnit n₂)
    (hp₁ : TauCeti.lorentzForm n₁ (hu.corner (by decide : (0 : Fin 4) ≠ 1) :
      ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (hp₂ : TauCeti.lorentzForm n₂ (hu.corner (by decide : (0 : Fin 4) ≠ 1) :
      ℝ × EuclideanSpace ℝ (Fin 3)) = 0)
    (h1 : IsPosMul n₁ (dualLin u a₀ a₁ a₂ a₃)) (h2 : IsPosMul n₂ (dualLin u b₀ b₁ b₂ b₃))
    (idx : Fin 4) (hz : ![a₀, a₁, a₂, a₃] idx = 0) (hnz : ![b₀, b₁, b₂, b₃] idx ≠ 0) :
    |TauCeti.lorentzForm n₁ n₂| < 1 := by
  obtain ⟨c₁, _, rfl⟩ := h1; obtain ⟨c₂, hc₂, rfl⟩ := h2
  refine abs_lorentzForm_lt_one_of_corner hn₁ hn₂ (hu.corner (by decide : (0 : Fin 4) ≠ 1))
    hp₁ hp₂ (u idx) ?_ ?_
  · rw [map_smul, smul_apply, smul_eq_mul, lorentzForm_dualLin_normal hu, hz, neg_zero, mul_zero]
  · rw [map_smul, smul_apply, smul_eq_mul, lorentzForm_dualLin_normal hu]
    exact mul_ne_zero hc₂.ne' (neg_ne_zero.mpr hnz)

private lemma abs_lf_hex_fn {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {a : Fin 4} {k : Fin 11} {i : Fin 4}
    {b₀ b₁ b₂ b₃ a₀ a₁ a₂ a₃ : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hi : i ≠ 0)
    (hh : IsPosMul (hexNormal u a) (dualLin u b₀ b₁ b₂ b₃))
    (hm : IsPosMul (triFN hu k i) (dualLin u a₀ a₁ a₂ a₃)) (hb₀ : b₀ = 0) (ha₀ : a₀ ≠ 0) :
    |TauCeti.lorentzForm (hexNormal u a) (triFN hu k i)| < 1 :=
  abs_lorentzForm_lt_one_dualLin hu (isSpacelikeUnit_hexNormal hu a)
    (isSpacelikeUnit_triFN hu k i) (lorentzForm_hexNormal_corner01 hu ha0 ha1)
    (lorentzForm_faceNormal_corner01 hu k hi) hh hm 0 hb₀ ha₀

private lemma abs_lorentzForm_u_hex_lt_one {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    |TauCeti.lorentzForm (u a) (hexNormal u b)| < 1 := by
  rw [TauCeti.lorentzForm_comm, lorentzForm_hexNormal_normal_of_ne hu hab.symm, abs_zero]; norm_num

private lemma triAngle_half_pi_pair {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) {k₁ k₂ : Fin 11} {i₁ j₁ i₂ j₂ a b : Fin 4}
    {U H M : ℝ × EuclideanSpace ℝ (Fin 3)} {c α β : ℝ} (hab : a ≠ b)
    (h1 : triFN hu k₁ i₁ = u a) (h2 : triFN hu k₂ i₂ = hexNormal u b)
    (hU : IsPosMul (u a) U) (hH : IsPosMul (hexNormal u b) H)
    (hm : IsPosMul (triFN hu k₁ j₁) M) (hm' : IsPosMul (triFN hu k₂ j₂) (-M))
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (heq : c • M = α • (-U) + β • H) :
    triAngle ℓ k₁ i₁ j₁ + triAngle ℓ k₂ i₂ j₂ = Real.pi / 2 := by
  rw [triAngle_eq_arccos hu, triAngle_eq_arccos hu, h1, h2, eq_neg_triFN hu hm hm',
    TauCeti.lorentzForm_comm (hexNormal u b),
    angle_neg_add_of_isPosMul (hu.isSpacelikeUnit a) (isSpacelikeUnit_hexNormal hu b)
      (isSpacelikeUnit_triFN hu k₁ j₁) (abs_lorentzForm_u_hex_lt_one hu hab) hU hH hm
      hc hα hβ heq, arccos_neg_lorentzForm_u_hex hu hab]

private lemma triAngle_main_edges {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triAngle ℓ 0 2 3 = dihedralMap ℓ 0 ∧ triAngle ℓ 7 0 3 = dihedralMap ℓ 1 ∧
    triAngle ℓ 10 0 1 = dihedralMap ℓ 2 ∧ triAngle ℓ 3 0 3 = dihedralMap ℓ 3 ∧
    triAngle ℓ 6 0 1 = dihedralMap ℓ 4 ∧
    triAngle ℓ 4 0 1 + triAngle ℓ 8 0 1 = dihedralMap ℓ 5 := by
  have ⟨⟨hm6, hm6'⟩, _⟩ := intFace_isPosMul_hi hu
  have ⟨hh0, hh1, _, _⟩ := isPosMul_hexNormal_dualLin hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dihedralMap_apply, edgePair_zero]
    exact triAngle_hex_hex hu (triFN_hex hu 0 2 2) (triFN_hex hu 0 3 3)
  · rw [dihedralMap_apply, edgePair_one]
    exact triAngle_hex_hex hu (triFN_hex hu 7 0 1) (triFN_hex hu 7 3 3)
  · rw [dihedralMap_apply, edgePair_two]
    exact triAngle_hex_hex hu (triFN_hex hu 10 0 1) (triFN_hex hu 10 1 2)
  · rw [dihedralMap_apply, edgePair_three]
    exact triAngle_hex_hex hu (triFN_hex hu 3 0 0) (triFN_hex hu 3 3 3)
  · rw [dihedralMap_apply, edgePair_four]
    exact triAngle_hex_hex hu (triFN_hex hu 6 0 0) (triFN_hex hu 6 1 2)
  · have habs : |TauCeti.lorentzForm (hexNormal u 0) (hexNormal u 1)| < 1 := by
      rw [lorentzForm_hexNormal_hexNormal hu (c := 2) (d := 3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), abs_neg]
      have hmem := dihedralAngle_mem_Ioo hu.mem_lengthSpace (by decide : (2 : Fin 4) ≠ 3)
      refine abs_lt.mpr ⟨?_, ?_⟩
      · simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hmem.1.le, hmem.2.le⟩
          (Set.right_mem_Icc.mpr Real.pi_pos.le) hmem.2
      · simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨hmem.1.le, hmem.2.le⟩ hmem.1
    rw [triAngle_eq_arccos hu 4 0 1, triAngle_eq_arccos hu 8 0 1, triFN_hex hu 4 0 0,
      triFN_hex hu 8 0 1, eq_neg_triFN hu hm6 hm6', TauCeti.lorentzForm_comm (hexNormal u 1),
      angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 0) (isSpacelikeUnit_hexNormal hu 1)
        (isSpacelikeUnit_triFN hu 4 1) habs hh0 hh1 hm6 one_pos one_pos (Real.cosh_pos _)
        (by
          simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]
          apply dualLin_congr <;> ring),
      arccos_neg_lorentzForm_hex_hex hu (c := 2) (d := 3), dihedralMap_apply, edgePair_five]

private lemma triAngle_vertex_edges {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triAngle ℓ 10 1 2 = Real.pi / 2 ∧ triAngle ℓ 10 0 2 = Real.pi / 2 ∧
    triAngle ℓ 0 0 3 = Real.pi / 2 ∧ triAngle ℓ 0 0 2 = Real.pi / 2 ∧
    triAngle ℓ 1 0 3 = Real.pi / 2 ∧ triAngle ℓ 2 0 3 = Real.pi / 2 ∧
    triAngle ℓ 0 0 1 + triAngle ℓ 6 0 2 = Real.pi / 2 ∧
    triAngle ℓ 1 0 2 + triAngle ℓ 7 0 1 = Real.pi / 2 ∧
    triAngle ℓ 1 0 1 + triAngle ℓ 3 0 1 = Real.pi / 2 ∧
    triAngle ℓ 2 0 2 + triAngle ℓ 9 0 1 = Real.pi / 2 ∧
    triAngle ℓ 2 0 1 + triAngle ℓ 5 0 1 = Real.pi / 2 ∧
    triAngle ℓ 7 2 3 + triAngle ℓ 8 2 3 + triAngle ℓ 9 2 3 + triAngle ℓ 10 2 3 =
      Real.pi / 2 := by
  have hsu := isSpacelikeUnit_triFN hu; have hc := one_lt_cosh_len hu.pos
  have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4; have := hc 5
  have ⟨⟨hm0, hm0'⟩, ⟨hm1, hm1'⟩, ⟨hm2, hm2'⟩, ⟨hm3, hm3'⟩, ⟨hm4, hm4'⟩, _⟩ :=
    intFace_isPosMul_lo hu
  have ⟨_, _, _, ⟨hm9, hm9'⟩, ⟨hm10, hm10'⟩, ⟨hm11, hm11'⟩⟩ := intFace_isPosMul_hi hu
  have ⟨hh0, hh1, _, hh3⟩ := isPosMul_hexNormal_dualLin hu
  have hu0_pm : IsPosMul (u 0)
      (dualLin u (-1) (Real.cosh (ℓ 0)) (Real.cosh (ℓ 1)) (Real.cosh (ℓ 2))) := by
    convert isPosMul_self (u 0) using 1; rw [normal_eq_dualLin hu 0]; simp [gramMatrix_def]
  have hu1_pm : IsPosMul (u 1)
      (dualLin u (Real.cosh (ℓ 0)) (-1) (Real.cosh (ℓ 3)) (Real.cosh (ℓ 4))) := by
    convert isPosMul_self (u 1) using 1; rw [normal_eq_dualLin hu 1]; simp [gramMatrix_def]
  have hu2_pm : IsPosMul (u 2)
      (dualLin u (Real.cosh (ℓ 1)) (Real.cosh (ℓ 3)) (-1) (Real.cosh (ℓ 5))) := by
    convert isPosMul_self (u 2) using 1; rw [normal_eq_dualLin hu 2]; simp [gramMatrix_def]
  have hu3_pm : IsPosMul (u 3)
      (dualLin u (Real.cosh (ℓ 2)) (Real.cosh (ℓ 4)) (Real.cosh (ℓ 5)) (-1)) := by
    convert isPosMul_self (u 3) using 1; rw [normal_eq_dualLin hu 3]; simp [gramMatrix_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [triAngle_comm hu]; exact triAngle_u_hex hu (triFN_u hu 10 2 0) (triFN_hex hu 10 1 2)
  · rw [triAngle_comm hu]; exact triAngle_u_hex hu (triFN_u hu 10 2 0) (triFN_hex hu 10 0 1)
  · exact triAngle_u_hex hu (triFN_u hu 0 0 1) (triFN_hex hu 0 3 3)
  · exact triAngle_u_hex hu (triFN_u hu 0 0 1) (triFN_hex hu 0 2 2)
  · exact triAngle_u_hex hu (triFN_u hu 1 0 2) (triFN_hex hu 1 3 3)
  · exact triAngle_u_hex hu (triFN_u hu 2 0 3) (triFN_hex hu 2 3 2)
  · exact triAngle_half_pi_pair hu (by decide) (triFN_u hu 0 0 1) (triFN_hex hu 6 0 0)
      hu1_pm hh0 hm0' (by simpa using hm0) one_pos (α := Real.cosh (ℓ 0)) (by linarith)
      (β := Real.cosh (ℓ 0) ^ 2 - 1) (by nlinarith)
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
  · exact triAngle_half_pi_pair hu (by decide) (triFN_u hu 1 0 2) (triFN_hex hu 7 0 1)
      hu2_pm hh1 hm2 hm2' one_pos one_pos
      (β := Real.cosh (ℓ 0) * Real.cosh (ℓ 1) + Real.cosh (ℓ 3)) (by nlinarith)
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
  · exact triAngle_half_pi_pair hu (by decide) (triFN_u hu 1 0 2) (triFN_hex hu 3 0 0)
      hu2_pm hh0 hm1 hm1' one_pos (α := Real.cosh (ℓ 0)) (by linarith)
      (β := Real.cosh (ℓ 3) + Real.cosh (ℓ 0) * Real.cosh (ℓ 1)) (by nlinarith)
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
  · exact triAngle_half_pi_pair hu (by decide) (triFN_u hu 2 0 3) (triFN_hex hu 9 0 1)
      hu3_pm hh1 hm4 hm4' one_pos one_pos
      (β := Real.cosh (ℓ 0) * Real.cosh (ℓ 2) + Real.cosh (ℓ 4)) (by nlinarith)
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
  · exact triAngle_half_pi_pair hu (by decide) (triFN_u hu 2 0 3) (triFN_hex hu 5 0 0)
      hu3_pm hh0 hm3 hm3' one_pos (α := Real.cosh (ℓ 0)) (by linarith)
      (β := Real.cosh (ℓ 4) + Real.cosh (ℓ 0) * Real.cosh (ℓ 2)) (by nlinarith)
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
  · have hstep1 := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 3) (hsu 8 2) (hsu 7 2)
      (abs_lf_hex_fn hu (by decide) (by decide) (by decide) hh3 hm10 rfl (by linarith))
      hh3 hm10 hm9 (by linarith : 0 < Real.cosh (ℓ 5))
      (mul_pos (by linarith) (by nlinarith) : 0 < Real.cosh (ℓ 1) * (Real.cosh (ℓ 5) ^ 2 - 1))
      one_pos
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    have hstep2 := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 3) (hsu 9 2) (hsu 8 2)
      (abs_lf_hex_fn hu (by decide) (by decide) (by decide) hh3 hm11 rfl (by linarith))
      hh3 hm11 hm10 (by linarith : 0 < Real.cosh (ℓ 2))
      (by nlinarith : 0 < Real.cosh (ℓ 5) + Real.cosh (ℓ 1) * Real.cosh (ℓ 2))
      (by linarith : 0 < Real.cosh (ℓ 5))
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    have hstep3 := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 3)
      (hu.isSpacelikeUnit 0) (hsu 9 2)
      (by rw [TauCeti.lorentzForm_comm]; exact abs_lorentzForm_u_hex_lt_one hu (by decide))
      hh3 hu0_pm hm11 one_pos (by nlinarith : 0 < Real.cosh (ℓ 2) ^ 2 - 1)
      (by linarith : 0 < Real.cosh (ℓ 2))
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    rw [triAngle_eq_arccos hu 7 2 3, triAngle_eq_arccos hu 8 2 3, triAngle_eq_arccos hu 9 2 3,
      triAngle_eq_arccos hu 10 2 3, triFN_hex hu 7 3 3, triFN_u hu 10 2 0,
      eq_neg_triFN hu hm9 hm9', eq_neg_triFN hu hm10 hm10', eq_neg_triFN hu hm11 hm11',
      TauCeti.lorentzForm_comm _ (hexNormal u 3), TauCeti.lorentzForm_comm (triFN hu 8 2),
      TauCeti.lorentzForm_comm (triFN hu 9 2), TauCeti.lorentzForm_comm (u 0),
      hstep1, hstep2, hstep3, TauCeti.lorentzForm_comm, arccos_neg_lorentzForm_u_hex hu (by decide)]

private lemma triAngle_diag_edges {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triAngle ℓ 1 1 3 + triAngle ℓ 3 1 3 = Real.pi ∧ triAngle ℓ 1 2 3 + triAngle ℓ 7 1 3 = Real.pi ∧
    triAngle ℓ 0 1 2 + triAngle ℓ 6 1 2 = Real.pi ∧ triAngle ℓ 3 0 2 + triAngle ℓ 4 0 3 = Real.pi ∧
    triAngle ℓ 4 0 2 + triAngle ℓ 5 0 3 = Real.pi ∧ triAngle ℓ 5 0 2 + triAngle ℓ 6 0 3 = Real.pi ∧
    triAngle ℓ 7 0 2 + triAngle ℓ 8 0 3 = Real.pi ∧ triAngle ℓ 8 0 2 + triAngle ℓ 9 0 3 = Real.pi ∧
    triAngle ℓ 9 0 2 + triAngle ℓ 10 0 3 = Real.pi ∧
    triAngle ℓ 2 1 3 + triAngle ℓ 5 1 2 + triAngle ℓ 6 1 3 = Real.pi ∧
    triAngle ℓ 2 2 3 + triAngle ℓ 9 1 2 + triAngle ℓ 10 1 3 = Real.pi ∧
    triAngle ℓ 3 2 3 + triAngle ℓ 4 2 3 + triAngle ℓ 5 2 3 +
      triAngle ℓ 6 2 3 + triAngle ℓ 0 1 3 = Real.pi := by
  have hsu := isSpacelikeUnit_triFN hu; have hc := one_lt_cosh_len hu.pos
  have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4; have := hc 5
  have ⟨⟨hm0, hm0'⟩, ⟨hm1, hm1'⟩, ⟨hm2, hm2'⟩, ⟨hm3, hm3'⟩, ⟨hm4, hm4'⟩, ⟨hm5, hm5'⟩⟩ :=
    intFace_isPosMul_lo hu
  have ⟨_, ⟨hm7, hm7'⟩, ⟨hm8, hm8'⟩, ⟨hm9, hm9'⟩, ⟨hm10, hm10'⟩, ⟨hm11, hm11'⟩⟩ :=
    intFace_isPosMul_hi hu
  have ⟨_, _, hh2, hh3⟩ := isPosMul_hexNormal_dualLin hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [triAngle_comm hu 1, triAngle_comm hu 3]
    exact triAngle_pi_left hu (triFN_hex hu 1 3 3) (triFN_hex hu 3 3 3) hm1 hm1'
  · rw [triAngle_comm hu 1, triAngle_comm hu 7]
    exact triAngle_pi_left hu (triFN_hex hu 1 3 3) (triFN_hex hu 7 3 3) hm2 hm2'
  · rw [add_comm, triAngle_comm hu 0]
    exact triAngle_pi_left hu (triFN_hex hu 6 1 2) (triFN_hex hu 0 2 2) hm0 hm0'
  · exact triAngle_pi_left hu (triFN_hex hu 3 0 0) (triFN_hex hu 4 0 0) hm5 hm5'
  · exact triAngle_pi_left hu (triFN_hex hu 4 0 0) (triFN_hex hu 5 0 0) hm7 hm7'
  · exact triAngle_pi_left hu (triFN_hex hu 5 0 0) (triFN_hex hu 6 0 0) hm8 hm8'
  · exact triAngle_pi_left hu (triFN_hex hu 7 0 1) (triFN_hex hu 8 0 1) hm9 hm9'
  · exact triAngle_pi_left hu (triFN_hex hu 8 0 1) (triFN_hex hu 9 0 1) hm10 hm10'
  · exact triAngle_pi_left hu (triFN_hex hu 9 0 1) (triFN_hex hu 10 0 1) hm11 hm11'
  · have h34 : 0 < Real.cosh (ℓ 3) * Real.cosh (ℓ 4) := by positivity
    have hmerge := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 2) (hsu 5 2) (hsu 2 1)
      (abs_lf_hex_fn hu (by decide) (by decide) (by decide) hh2 hm8 rfl (by linarith)) hh2 hm8 hm3
      one_pos
      (by nlinarith : 0 < Real.cosh (ℓ 0) * (Real.cosh (ℓ 5) + Real.cosh (ℓ 3) * Real.cosh (ℓ 4)))
      one_pos
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    rw [triAngle_eq_arccos hu 2 1 3, triAngle_eq_arccos hu 5 1 2, triAngle_eq_arccos hu 6 1 3,
      triFN_hex hu 2 3 2, triFN_hex hu 6 1 2, eq_neg_triFN hu hm3 hm3', eq_neg_triFN hu hm8 hm8',
      TauCeti.lorentzForm_comm _ (hexNormal u 2), hmerge, angle_pi_of_neg]
  · have hmerge := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 2) (hsu 9 2) (hsu 2 2)
      (abs_lf_hex_fn hu (by decide) (by decide) (by decide) hh2 hm11 rfl (by linarith))
      hh2 hm11 hm4 one_pos
      (by nlinarith : 0 < Real.cosh (ℓ 5) + Real.cosh (ℓ 1) * Real.cosh (ℓ 2)) one_pos
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    rw [triAngle_eq_arccos hu 2 2 3, triAngle_eq_arccos hu 9 1 2, triAngle_eq_arccos hu 10 1 3,
      triFN_hex hu 2 3 2, triFN_hex hu 10 1 2, eq_neg_triFN hu hm4 hm4', eq_neg_triFN hu hm11 hm11',
      TauCeti.lorentzForm_comm _ (hexNormal u 2), hmerge, angle_pi_of_neg]
  · have h03 : 0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 3) := by positivity
    have h34 : 0 < Real.cosh (ℓ 3) * Real.cosh (ℓ 4) := by positivity
    have hstep1 := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 3) (hsu 4 2) (hsu 3 2)
      (abs_lf_hex_fn hu (by decide) (by decide) (by decide) hh3 hm7 rfl (by linarith)) hh3 hm7 hm5
      (by linarith : 0 < Real.cosh (ℓ 5)) (mul_pos h03 (by nlinarith) :
        0 < Real.cosh (ℓ 0) * Real.cosh (ℓ 3) * (Real.cosh (ℓ 5) ^ 2 - 1)) one_pos
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    have hstep2 := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 3) (hsu 5 2) (hsu 4 2)
      (abs_lf_hex_fn hu (by decide) (by decide) (by decide) hh3 hm8 rfl (by linarith)) hh3 hm8 hm7
      (by linarith : 0 < Real.cosh (ℓ 4))
      (by nlinarith : 0 < Real.cosh (ℓ 0) * (Real.cosh (ℓ 3) * Real.cosh (ℓ 4) + Real.cosh (ℓ 5)))
      (by linarith : 0 < Real.cosh (ℓ 5))
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    have hstep3 := angle_neg_add_of_isPosMul (isSpacelikeUnit_hexNormal hu 3) (hsu 6 2) (hsu 5 2)
      (abs_lf_hex_fn hu (by decide) (by decide) (by decide) hh3 hm0 rfl one_ne_zero)
      hh3 hm0 hm8 one_pos
      (mul_pos (by linarith) (by nlinarith) : 0 < Real.cosh (ℓ 0) * (Real.cosh (ℓ 4) ^ 2 - 1))
      (by linarith : 0 < Real.cosh (ℓ 4))
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    rw [triAngle_eq_arccos hu 3 2 3, triAngle_eq_arccos hu 4 2 3, triAngle_eq_arccos hu 5 2 3,
      triAngle_eq_arccos hu 6 2 3, triAngle_eq_arccos hu 0 1 3, triFN_hex hu 3 3 3,
      triFN_hex hu 0 3 3, eq_neg_triFN hu hm5 hm5', eq_neg_triFN hu hm7 hm7',
      eq_neg_triFN hu hm8 hm8', eq_neg_triFN hu hm0 hm0',
      TauCeti.lorentzForm_comm _ (hexNormal u 3), TauCeti.lorentzForm_comm (triFN hu 4 2),
      TauCeti.lorentzForm_comm (triFN hu 5 2), TauCeti.lorentzForm_comm (triFN hu 6 2),
      TauCeti.lorentzForm_comm _ (hexNormal u 3), hstep1, hstep2, hstep3, angle_pi_of_neg]

private lemma triAngle_interior_edges {ℓ : Fin 6 → ℝ} {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleRealization ℓ u) :
    triAngle ℓ 1 1 2 + triAngle ℓ 3 1 2 + triAngle ℓ 4 1 3 +
      triAngle ℓ 8 1 3 + triAngle ℓ 7 1 2 = 2 * Real.pi ∧
    triAngle ℓ 2 1 2 + triAngle ℓ 5 1 3 + triAngle ℓ 4 1 2 +
      triAngle ℓ 8 1 2 + triAngle ℓ 9 1 3 = 2 * Real.pi := by
  have hsu := isSpacelikeUnit_triFN hu; have hc := one_lt_cosh_len hu.pos
  have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4; have := hc 5
  have ⟨_, ⟨hm1, hm1'⟩, ⟨hm2, hm2'⟩, ⟨hm3, hm3'⟩, ⟨hm4, hm4'⟩, ⟨hm5, hm5'⟩⟩ :=
    intFace_isPosMul_lo hu
  have ⟨⟨hm6, hm6'⟩, ⟨hm7, hm7'⟩, _, ⟨hm9, hm9'⟩, ⟨hm10, hm10'⟩, _⟩ := intFace_isPosMul_hi hu
  refine ⟨?_, ?_⟩
  · have h16 : |TauCeti.lorentzForm (triFN hu 1 1) (triFN hu 4 1)| < 1 := by
      rw [TauCeti.lorentzForm_comm]
      exact abs_lorentzForm_lt_one_dualLin hu (hsu 4 1) (hsu 1 1)
        (lorentzForm_faceNormal_corner01 hu 4 (by decide))
        (lorentzForm_faceNormal_corner01 hu 1 (by decide)) hm6 hm1 2 rfl (by simp; linarith)
    have h62 : |TauCeti.lorentzForm (triFN hu 4 1) (-triFN hu 1 2)| < 1 :=
      abs_lorentzForm_lt_one_dualLin hu (hsu 4 1) (isSpacelikeUnit_neg (hsu 1 2))
        (lorentzForm_faceNormal_corner01 hu 4 (by decide))
        (by rw [map_neg, neg_apply, lorentzForm_faceNormal_corner01 hu 1 (by decide), neg_zero])
        hm6 (by simpa [intVec, dualLin_neg] using isPosMul_neg hm2) 2 rfl (by simp)
    have hm156 := angle_add_of_isPosMul (hsu 1 1) (hsu 4 1) (hsu 3 2) h16 hm1 hm6 hm5
      one_pos (by linarith : 0 < Real.cosh (ℓ 3)) (by nlinarith : 0 < Real.cosh (ℓ 3) ^ 2 - 1)
      (by simp only [intVec, dualLin_add, dualLin_smul]; apply dualLin_congr <;> ring)
    have hm692 := angle_add_of_isPosMul (hsu 4 1) (isSpacelikeUnit_neg (hsu 1 2))
      (isSpacelikeUnit_neg (hsu 7 2)) h62 hm6 (isPosMul_neg hm2) (isPosMul_neg hm9) one_pos
      (by nlinarith : 0 < Real.cosh (ℓ 1) ^ 2 - 1) (by linarith : 0 < Real.cosh (ℓ 1))
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    have hcyc := angle_cycle_three_of_isPosMul (hsu 1 1) (hsu 4 1) (isSpacelikeUnit_neg (hsu 1 2))
      h16 hm1 hm6 (isPosMul_neg hm2) one_pos
      (by nlinarith : 0 < Real.cosh (ℓ 3) + Real.cosh (ℓ 0) * Real.cosh (ℓ 1))
      (by linarith : 0 < Real.cosh (ℓ 0)) (by
        rw [← dualLin_zero u]; simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]
        apply dualLin_congr <;> ring)
    rw [triAngle_eq_arccos hu 1 1 2, triAngle_eq_arccos hu 3 1 2, triAngle_eq_arccos hu 4 1 3,
      triAngle_eq_arccos hu 8 1 3, triAngle_eq_arccos hu 7 1 2, eq_neg_triFN hu hm1 hm1',
      eq_neg_triFN hu hm2 hm2', eq_neg_triFN hu hm5 hm5', eq_neg_triFN hu hm6 hm6',
      eq_neg_triFN hu hm9 hm9']
    simp only [map_neg, neg_apply, neg_neg, TauCeti.lorentzForm_comm (triFN hu 4 1) (triFN hu 3 2),
      TauCeti.lorentzForm_comm (triFN hu 1 1) (triFN hu 1 2),
      TauCeti.lorentzForm_comm (triFN hu 1 2) (triFN hu 7 2)] at *
    linarith
  · have h36 : |TauCeti.lorentzForm (triFN hu 2 1) (triFN hu 4 1)| < 1 := by
      rw [TauCeti.lorentzForm_comm]
      exact abs_lorentzForm_lt_one_dualLin hu (hsu 4 1) (hsu 2 1)
        (lorentzForm_faceNormal_corner01 hu 4 (by decide))
        (lorentzForm_faceNormal_corner01 hu 2 (by decide)) hm6 hm3 3 rfl (by simp; linarith)
    have h64 : |TauCeti.lorentzForm (triFN hu 4 1) (-triFN hu 2 2)| < 1 :=
      abs_lorentzForm_lt_one_dualLin hu (hsu 4 1) (isSpacelikeUnit_neg (hsu 2 2))
        (lorentzForm_faceNormal_corner01 hu 4 (by decide))
        (by rw [map_neg, neg_apply, lorentzForm_faceNormal_corner01 hu 2 (by decide), neg_zero])
        hm6 (by simpa [intVec, dualLin_neg] using isPosMul_neg hm4) 3 rfl (by simp)
    have hm376 := angle_add_of_isPosMul (hsu 2 1) (hsu 4 1) (isSpacelikeUnit_neg (hsu 4 2)) h36
      hm3 hm6 (isPosMul_neg hm7) one_pos (by linarith : 0 < Real.cosh (ℓ 3))
      (by nlinarith : 0 < Real.cosh (ℓ 3) * Real.cosh (ℓ 4) + Real.cosh (ℓ 5))
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    have hm6104 := angle_add_of_isPosMul (hsu 4 1) (isSpacelikeUnit_neg (hsu 2 2)) (hsu 8 2) h64
      hm6 (isPosMul_neg hm4) hm10 one_pos
      (by nlinarith : 0 < Real.cosh (ℓ 1) * Real.cosh (ℓ 2) + Real.cosh (ℓ 5))
      (by linarith : 0 < Real.cosh (ℓ 1))
      (by simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]; apply dualLin_congr <;> ring)
    have hcyc := angle_cycle_three_of_isPosMul (hsu 2 1) (hsu 4 1) (isSpacelikeUnit_neg (hsu 2 2))
      h36 hm3 hm6 (isPosMul_neg hm4) one_pos
      (by nlinarith : 0 < Real.cosh (ℓ 4) + Real.cosh (ℓ 0) * Real.cosh (ℓ 2))
      (by linarith : 0 < Real.cosh (ℓ 0)) (by
        rw [← dualLin_zero u]; simp only [intVec, dualLin_add, dualLin_smul, dualLin_neg]
        apply dualLin_congr <;> ring)
    rw [triAngle_eq_arccos hu 2 1 2, triAngle_eq_arccos hu 5 1 3, triAngle_eq_arccos hu 4 1 2,
      triAngle_eq_arccos hu 8 1 2, triAngle_eq_arccos hu 9 1 3, eq_neg_triFN hu hm3 hm3',
      eq_neg_triFN hu hm4 hm4', eq_neg_triFN hu hm6 hm6', eq_neg_triFN hu hm7 hm7',
      eq_neg_triFN hu hm10 hm10']
    simp only [map_neg, neg_apply, neg_neg, TauCeti.lorentzForm_comm (triFN hu 4 1) (triFN hu 4 2),
      TauCeti.lorentzForm_comm (triFN hu 2 1) (triFN hu 2 2),
      TauCeti.lorentzForm_comm (triFN hu 2 2) (triFN hu 8 2)] at *
    linarith

/-! ### 4. Generalized Schläfli formula along differentiable curves -/

private lemma arcosh_cornerPairNegDot_swap {ℓ : Fin 6 → ℝ}
    {u : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)} (hu : IsAdmissibleRealization ℓ u)
    {a b : Fin 4} (hab : a ≠ b) :
    Real.arcosh (cornerPairNegDot ℓ a b b a) = edgeLen ℓ a b := by
  rw [← neg_lorentzForm_cornerVec_eq ℓ hu, ← hu.coe_corner hab, ← hu.coe_corner hab.symm,
    ← TauCeti.Hyperboloid.hyperboloidDist_def, hyperboloidDist_corner_swap hu hab]

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    ∑ k : Fin 11, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) = _
  ring

private lemma sum_fin6 (f : Fin 6 → ℝ) : ∑ e : Fin 6, f e = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = _; ring

private lemma hasDerivAt_pi_fin6 {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀) : HasDerivAt ℓ dℓ s₀ := by
  simpa [ContinuousLinearMap.pi_apply] using
    (hasFDerivAt_pi.mpr fun e ↦ (hℓ e).hasFDerivAt).hasDerivAt

private lemma deriv_eq_zero_of_ev_const {f : ℝ → ℝ} {c s₀ : ℝ} (h : ∀ᶠ s in 𝓝 s₀, f s = c) :
    deriv f s₀ = 0 := by rw [Filter.EventuallyEq.deriv_eq h, deriv_const]

/-- **Generalized hyperbolic Schläfli formula along curves (`deriv` form)**: for any differentiable
path `ℓ : ℝ → Fin 6 → ℝ` passing through `ℓ s₀ ∈ lengthSpace`, the derivative of `volume (ℓ s)` at
`s₀` equals `-(1 / 2) * ∑ e : Fin 6, ℓ s₀ e * deriv (fun s ↦ dihedralMap (ℓ s) e) s₀`. -/
theorem hasDerivAt_volume_deriv {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀) :
    HasDerivAt (fun s ↦ volume (ℓ s))
      (-(1 / 2 : ℝ) * ∑ e : Fin 6, ℓ s₀ e * deriv (fun s ↦ dihedralMap (ℓ s) e) s₀) s₀ := by
  have hev : ∀ᶠ s in 𝓝 s₀, ℓ s ∈ lengthSpace :=
    (continuousAt_pi.mpr fun e ↦ (hℓ e).continuousAt).eventually
      (isOpen_lengthSpace_aux.mem_nhds hℓ₀)
  have hvol_ev : (fun s ↦ volume (ℓ s)) =ᶠ[𝓝 s₀]
      fun s ↦ ∑ k : Fin 11, TauCeti.Hyperboloid.projSimplexVolume (triEdgeMatrix (ℓ s) k) := by
    filter_upwards [hev] with s hs
    rw [volume_eq_sum_triSimplex hs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.Hyperboloid.simplexVolume_eq_projSimplexVolume
      (isNondegenerateSimplex_triSimplex (isAdmissibleRealization_choleskyNormals hs) k),
      edgeMatrix_triSimplex_eq]
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 11))) fun k _ ↦
    hasDerivAt_projSimplexVolume_triEdgeMatrix hℓ₀ hℓ k
  refine (hsum.congr_of_eventuallyEq hvol_ev).congr_deriv ?_
  have hd : ∀ (k : Fin 11) (i j : Fin 4), i ≠ j →
      DifferentiableAt ℝ (fun s ↦ triAngle (ℓ s) k i j) s₀ :=
    fun k _ _ hij ↦ differentiableAt_triAngle_comp hℓ₀ hℓ k hij
  let d : Fin 11 → Fin 4 → Fin 4 → ℝ := fun k i j ↦ deriv (fun s ↦ triAngle (ℓ s) k i j) s₀
  let dβ : Fin 6 → ℝ := fun e ↦ deriv (fun s ↦ dihedralMap (ℓ s) e) s₀
  let hR s (hs : ℓ s ∈ lengthSpace) := isAdmissibleRealization_choleskyNormals hs
  have hM s hs := triAngle_main_edges (hR s hs); have hV s hs := triAngle_vertex_edges (hR s hs)
  have hD s hs := triAngle_diag_edges (hR s hs); have hI s hs := triAngle_interior_edges (hR s hs)
  have deq : ∀ {k i j e},
      (∀ s, ℓ s ∈ lengthSpace → triAngle (ℓ s) k i j = dihedralMap (ℓ s) e) → d k i j = dβ e :=
    fun h ↦ Filter.EventuallyEq.deriv_eq (hev.mono h)
  have dz1 : ∀ {k i j c}, (∀ s, ℓ s ∈ lengthSpace → triAngle (ℓ s) k i j = c) → d k i j = 0 :=
    fun h ↦ deriv_eq_zero_of_ev_const (hev.mono h)
  have dz2 : ∀ {k₁ i₁ j₁ k₂ i₂ j₂ c},
      (∀ s, ℓ s ∈ lengthSpace → triAngle (ℓ s) k₁ i₁ j₁ + triAngle (ℓ s) k₂ i₂ j₂ = c) →
      (h1 : i₁ ≠ j₁ := by decide) → (h2 : i₂ ≠ j₂ := by decide) →
      d k₁ i₁ j₁ + d k₂ i₂ j₂ = 0 := fun h h1 h2 ↦ by
    rw [← deriv_add (hd _ _ _ h1) (hd _ _ _ h2)]; exact deriv_eq_zero_of_ev_const (hev.mono h)
  have dz3 : ∀ {k₁ i₁ j₁ k₂ i₂ j₂ k₃ i₃ j₃ c},
      (∀ s, ℓ s ∈ lengthSpace →
        triAngle (ℓ s) k₁ i₁ j₁ + triAngle (ℓ s) k₂ i₂ j₂ + triAngle (ℓ s) k₃ i₃ j₃ = c) →
      (h1 : i₁ ≠ j₁ := by decide) → (h2 : i₂ ≠ j₂ := by decide) → (h3 : i₃ ≠ j₃ := by decide) →
      d k₁ i₁ j₁ + d k₂ i₂ j₂ + d k₃ i₃ j₃ = 0 := fun {k₁ _ _ k₂ _ _ k₃ _ _ _} h h1 h2 h3 ↦ by
    have ha := (hd k₁ _ _ h1).add (hd k₂ _ _ h2)
    rw [← deriv_add (hd k₁ _ _ h1) (hd k₂ _ _ h2), ← deriv_add ha (hd k₃ _ _ h3)]
    exact deriv_eq_zero_of_ev_const (hev.mono h)
  have dz5 : ∀ {k₁ i₁ j₁ k₂ i₂ j₂ k₃ i₃ j₃ k₄ i₄ j₄ k₅ i₅ j₅ c},
      (∀ s, ℓ s ∈ lengthSpace →
        triAngle (ℓ s) k₁ i₁ j₁ + triAngle (ℓ s) k₂ i₂ j₂ + triAngle (ℓ s) k₃ i₃ j₃ +
          triAngle (ℓ s) k₄ i₄ j₄ + triAngle (ℓ s) k₅ i₅ j₅ = c) →
      (h1 : i₁ ≠ j₁ := by decide) → (h2 : i₂ ≠ j₂ := by decide) → (h3 : i₃ ≠ j₃ := by decide) →
      (h4 : i₄ ≠ j₄ := by decide) → (h5 : i₅ ≠ j₅ := by decide) →
      d k₁ i₁ j₁ + d k₂ i₂ j₂ + d k₃ i₃ j₃ + d k₄ i₄ j₄ + d k₅ i₅ j₅ = 0 :=
    fun {k₁ _ _ k₂ _ _ k₃ _ _ k₄ _ _ k₅ _ _ _} h h1 h2 h3 h4 h5 ↦ by
      have ha := (hd k₁ _ _ h1).add (hd k₂ _ _ h2); have hb := ha.add (hd k₃ _ _ h3)
      rw [← deriv_add (hd k₁ _ _ h1) (hd k₂ _ _ h2), ← deriv_add ha (hd k₃ _ _ h3),
        ← deriv_add hb (hd k₄ _ _ h4), ← deriv_add (hb.add (hd k₄ _ _ h4)) (hd k₅ _ _ h5)]
      exact deriv_eq_zero_of_ev_const (hev.mono h)
  have hM0 := deq fun s hs ↦ (hM s hs).1; have hM1 := deq fun s hs ↦ (hM s hs).2.1
  have hM2 := deq fun s hs ↦ (hM s hs).2.2.1; have hM3 := deq fun s hs ↦ (hM s hs).2.2.2.1
  have hM4 := deq fun s hs ↦ (hM s hs).2.2.2.2.1
  have hM5 : d 4 0 1 + d 8 0 1 = dβ 5 := by
    rw [← deriv_add (hd 4 0 1 (by decide)) (hd 8 0 1 (by decide))]
    exact Filter.EventuallyEq.deriv_eq (hev.mono fun s hs ↦ (hM s hs).2.2.2.2.2)
  have hV1 := dz1 fun s hs ↦ (hV s hs).1; have hV2 := dz1 fun s hs ↦ (hV s hs).2.1
  have hV3 := dz1 fun s hs ↦ (hV s hs).2.2.1; have hV4 := dz1 fun s hs ↦ (hV s hs).2.2.2.1
  have hV5 := dz1 fun s hs ↦ (hV s hs).2.2.2.2.1; have hV6 := dz1 fun s hs ↦ (hV s hs).2.2.2.2.2.1
  have hV7 := dz2 fun s hs ↦ (hV s hs).2.2.2.2.2.2.1
  have hV8 := dz2 fun s hs ↦ (hV s hs).2.2.2.2.2.2.2.1
  have hV9 := dz2 fun s hs ↦ (hV s hs).2.2.2.2.2.2.2.2.1
  have hV10 := dz2 fun s hs ↦ (hV s hs).2.2.2.2.2.2.2.2.2.1
  have hV11 := dz2 fun s hs ↦ (hV s hs).2.2.2.2.2.2.2.2.2.2.1
  have hV12 : d 7 2 3 + d 8 2 3 + d 9 2 3 + d 10 2 3 = 0 := by
    have ha := (hd 7 2 3 (by decide)).add (hd 8 2 3 (by decide))
    rw [← deriv_add (hd 7 2 3 (by decide)) (hd 8 2 3 (by decide)),
      ← deriv_add ha (hd 9 2 3 (by decide)),
      ← deriv_add (ha.add (hd 9 2 3 (by decide))) (hd 10 2 3 (by decide))]
    exact deriv_eq_zero_of_ev_const (hev.mono fun s hs ↦ (hV s hs).2.2.2.2.2.2.2.2.2.2.2)
  have hD1 := dz2 fun s hs ↦ (hD s hs).1; have hD2 := dz2 fun s hs ↦ (hD s hs).2.1
  have hD3 := dz2 fun s hs ↦ (hD s hs).2.2.1; have hD4 := dz2 fun s hs ↦ (hD s hs).2.2.2.1
  have hD5 := dz2 fun s hs ↦ (hD s hs).2.2.2.2.1; have hD6 := dz2 fun s hs ↦ (hD s hs).2.2.2.2.2.1
  have hD7 := dz2 fun s hs ↦ (hD s hs).2.2.2.2.2.2.1
  have hD8 := dz2 fun s hs ↦ (hD s hs).2.2.2.2.2.2.2.1
  have hD9 := dz2 fun s hs ↦ (hD s hs).2.2.2.2.2.2.2.2.1
  have hD10 := dz3 fun s hs ↦ (hD s hs).2.2.2.2.2.2.2.2.2.1
  have hD11 := dz3 fun s hs ↦ (hD s hs).2.2.2.2.2.2.2.2.2.2.1
  have hD12 := dz5 fun s hs ↦ (hD s hs).2.2.2.2.2.2.2.2.2.2.2
  have hI1 := dz5 fun s hs ↦ (hI s hs).1; have hI2 := dz5 fun s hs ↦ (hI s hs).2
  have hL := fun a b (h : a ≠ b) ↦
    arcosh_cornerPairNegDot_swap (isAdmissibleRealization_choleskyNormals hℓ₀) h
  have hC1 := cornerPairNegDot_comm (ℓ s₀) 3 2 3 1
  have hC2 := cornerPairNegDot_comm (ℓ s₀) 3 2 3 0
  change ∑ k : Fin 11, (-(1 / 2 : ℝ) * (
    Real.arcosh (triEdgeMatrix (ℓ s₀) k 2 3) * d k 0 1 +
    Real.arcosh (triEdgeMatrix (ℓ s₀) k 1 3) * d k 0 2 +
    Real.arcosh (triEdgeMatrix (ℓ s₀) k 1 2) * d k 0 3 +
    Real.arcosh (triEdgeMatrix (ℓ s₀) k 0 3) * d k 1 2 +
    Real.arcosh (triEdgeMatrix (ℓ s₀) k 0 2) * d k 1 3 +
    Real.arcosh (triEdgeMatrix (ℓ s₀) k 0 1) * d k 2 3)) =
    -(1 / 2 : ℝ) * ∑ e : Fin 6, ℓ s₀ e * dβ e
  rw [← Finset.mul_sum]; congr 1
  rw [sum_fin11, sum_fin6]
  simp only [triEdgeMatrix, triCorner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hL 0 1 (by decide), hL 0 2 (by decide), hL 3 0 (by decide), hL 1 2 (by decide),
    hL 3 1 (by decide), hL 2 3 (by decide), hC1, hC2, hM0, hM1, hM2, hM3, hM4,
    hV1, hV2, hV3, hV4, hV5, hV6]
  simp only [edgeLen_def, edgeOfPair_def]
  let c (a b p q : Fin 4) : ℝ := Real.arcosh (cornerPairNegDot (ℓ s₀) a b p q)
  linear_combination
    ℓ s₀ 5 * hM5 + c 1 2 1 3 * hV7 + c 2 0 2 3 * hV8 + c 2 1 2 3 * hV9 + c 3 0 3 2 * hV10 +
    c 3 1 3 2 * hV11 + c 0 1 0 2 * hV12 + c 0 1 2 1 * hD1 + c 0 1 2 0 * hD2 + c 0 1 1 3 * hD3 +
    c 1 2 2 3 * hD4 + c 1 2 3 2 * hD5 + c 1 2 3 1 * hD6 + c 0 2 2 3 * hD7 + c 0 2 3 2 * hD8 +
    c 0 2 3 0 * hD9 + c 0 1 3 1 * hD10 + c 0 1 3 0 * hD11 + c 0 1 1 2 * hD12 + c 0 1 2 3 * hI1 +
    c 0 1 3 2 * hI2

/-- **Generalized hyperbolic Schläfli formula along curves**: if `ℓ : ℝ → Fin 6 → ℝ` passes through
`ℓ s₀ ∈ lengthSpace` with coordinate derivatives `dℓ` and dihedral-angle derivatives `dβ`, then
`HasDerivAt (fun s ↦ volume (ℓ s)) (-(1 / 2) * ∑ e : Fin 6, ℓ s₀ e * dβ e) s₀`. -/
theorem hasDerivAt_volume {ℓ : ℝ → Fin 6 → ℝ} {dℓ dβ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀)
    (hβ : ∀ e, HasDerivAt (fun s ↦ dihedralMap (ℓ s) e) (dβ e) s₀) :
    HasDerivAt (fun s ↦ volume (ℓ s)) (-(1 / 2 : ℝ) * ∑ e : Fin 6, ℓ s₀ e * dβ e) s₀ := by
  refine (hasDerivAt_volume_deriv hℓ₀ hℓ).congr_deriv ?_
  congr 1; exact Finset.sum_congr rfl fun e _ ↦ by rw [(hβ e).deriv]

/-- Explicit `deriv` formula for `volume` along any differentiable curve in `lengthSpace`. -/
theorem deriv_volume {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀) :
    deriv (fun s ↦ volume (ℓ s)) s₀ =
      -(1 / 2 : ℝ) * ∑ e : Fin 6, ℓ s₀ e * deriv (fun s ↦ dihedralMap (ℓ s) e) s₀ :=
  (hasDerivAt_volume_deriv hℓ₀ hℓ).deriv

/-! ### 5. Fréchet derivative of volume on `lengthSpace` -/

/-- **Generalized hyperbolic Schläfli formula (Fréchet derivative)**: on `lengthSpace`, `volume`
is Fréchet differentiable with derivative
`-(1 / 2) • ∑ e : Fin 6, ℓ₀ e • fderiv ℝ (fun ℓ ↦ dihedralMap ℓ e) ℓ₀`. -/
theorem hasFDerivAt_volume {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) :
    HasFDerivAt volume
      (-(1 / 2 : ℝ) • ∑ e : Fin 6, ℓ₀ e • fderiv ℝ (fun ℓ ↦ dihedralMap ℓ e) ℓ₀) ℓ₀ := by
  let L : (Fin 6 → ℝ) → (Fin 6 → ℝ) →L[ℝ] ℝ :=
    fun x ↦ -(1 / 2 : ℝ) • ∑ e : Fin 6, x e • fderiv ℝ (fun ℓ ↦ dihedralMap ℓ e) x
  have hterm : ∀ e : Fin 6,
      ContinuousAt (fun x ↦ x e • fderiv ℝ (fun ℓ ↦ dihedralMap ℓ e) x) ℓ₀ := fun e ↦
    (continuous_apply e).continuousAt.smul
      ((continuousOn_fderiv_dihedralMap e).continuousAt (isOpen_lengthSpace_aux.mem_nhds hℓ₀))
  have hL_cont : ContinuousAt L ℓ₀ := by
    have hsum :
        ContinuousAt (fun x ↦ ∑ e : Fin 6, x e • fderiv ℝ (fun ℓ ↦ dihedralMap ℓ e) x) ℓ₀ := by
      simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      exact (hterm _).add ((hterm _).add ((hterm _).add ((hterm _).add ((hterm _).add (hterm _)))))
    exact (continuousAt_const (y := -(1 / 2 : ℝ))).smul hsum
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_lengthSpace_aux ℓ₀ hℓ₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hL_cont c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 6 → ℝ) (lt_min hδ_pos hr_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ℓ₀ + t • h ∈ lengthSpace := fun t ht ↦ by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht.2)
      (lt_of_lt_of_le hh (min_le_left _ _))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ volume (ℓ₀ + s • h)) (L (ℓ₀ + t • h) h) t := fun t ht ↦ by
    have hγ : ∀ e : Fin 6, HasDerivAt (fun s : ℝ ↦ (ℓ₀ + s • h) e) (h e) t := fun e ↦ by
      simpa using (hasDerivAt_id t).mul_const (h e) |>.const_add (ℓ₀ e)
    have hγ_pi : HasDerivAt (fun s : ℝ ↦ ℓ₀ + s • h) h t := hasDerivAt_pi_fin6 hγ
    have hβ : ∀ e : Fin 6, HasDerivAt (fun s : ℝ ↦ dihedralMap (ℓ₀ + s • h) e)
        (fderiv ℝ (fun x ↦ dihedralMap x e) (ℓ₀ + t • h) h) t := fun e ↦ by
      have hf := (differentiableAt_dihedralMap_apply (hseg t ht) e).hasFDerivAt
      exact hf.comp_hasDerivAt t hγ_pi
    convert hasDerivAt_volume (hseg t ht) hγ hβ using 1
    simp [L, smul_eq_mul]
  have hcont : ContinuousOn (fun s : ℝ ↦ volume (ℓ₀ + s • h)) (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ volume (ℓ₀ + s • h))
    (fun t ↦ L (ℓ₀ + t • h) h) zero_lt_one hcont (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  have hdiff : volume (ℓ₀ + h) - volume ℓ₀ = L (ℓ₀ + ξ • h) h := by
    rw [sub_zero, div_one, one_smul, zero_smul, add_zero] at hslope; exact hslope.symm
  have hξ_dist : dist (ℓ₀ + ξ • h) ℓ₀ < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) hξ.2.le)
      (lt_of_lt_of_le hh (min_le_right _ _))
  rw [hdiff, show L (ℓ₀ + ξ • h) h - L ℓ₀ h = (L (ℓ₀ + ξ • h) - L ℓ₀) h by rfl]
  calc ‖(L (ℓ₀ + ξ • h) - L ℓ₀) h‖
      ≤ ‖L (ℓ₀ + ξ • h) - L ℓ₀‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
    _ = dist (L (ℓ₀ + ξ • h)) (L ℓ₀) * ‖h‖ := by rw [dist_eq_norm]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (hr hξ_dist).le (norm_nonneg h)

/-- `volume` is Fréchet differentiable at every point of `lengthSpace`. -/
theorem differentiableAt_volume {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) :
    DifferentiableAt ℝ volume ℓ₀ :=
  (hasFDerivAt_volume hℓ₀).differentiableAt

/-- Directional derivative formula for `volume` on `lengthSpace`. -/
theorem fderiv_volume_apply {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) (v : Fin 6 → ℝ) :
    fderiv ℝ volume ℓ₀ v =
      -(1 / 2 : ℝ) * ∑ e : Fin 6, ℓ₀ e * fderiv ℝ (fun ℓ ↦ dihedralMap ℓ e) ℓ₀ v := by
  rw [(hasFDerivAt_volume hℓ₀).fderiv]; simp [smul_eq_mul]

/-! ### 6. Co-volume functional, its exact differential, and regular-tetrahedron instantiations -/

/-- The hyperbolic co-volume functional `2 * volume ℓ + ∑ e, ℓ e * dihedralMap ℓ e` of a compactly
truncated hyperideal tetrahedron (Legendre dual of `2 * volume` in edge-length coordinates). -/
noncomputable def covolume (ℓ : Fin 6 → ℝ) : ℝ :=
  2 * volume ℓ + ∑ e : Fin 6, ℓ e * dihedralMap ℓ e

/-- Definitional expansion of `covolume`. -/
theorem covolume_def (ℓ : Fin 6 → ℝ) :
    covolume ℓ = 2 * volume ℓ + ∑ e : Fin 6, ℓ e * dihedralMap ℓ e := by
  rfl

/-- **Exact differential of the co-volume functional**: on `lengthSpace`, `covolume` has Fréchet
derivative `∑ e : Fin 6, dihedralMap ℓ₀ e • ContinuousLinearMap.proj e`, i.e.
`d(covolume) = ∑ e, β_e dℓ_e`. -/
theorem hasFDerivAt_covolume {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) :
    HasFDerivAt covolume
      (∑ e : Fin 6, dihedralMap ℓ₀ e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) e)
      ℓ₀ := by
  have h1 : HasFDerivAt (fun ℓ ↦ 2 * volume ℓ)
      ((2 : ℝ) • (-(1 / 2 : ℝ) • ∑ e : Fin 6, ℓ₀ e • fderiv ℝ (fun x ↦ dihedralMap x e) ℓ₀)) ℓ₀ :=
    HasFDerivAt.const_mul (hasFDerivAt_volume hℓ₀) (2 : ℝ)
  have h2 : HasFDerivAt (fun ℓ ↦ ∑ e : Fin 6, ℓ e * dihedralMap ℓ e)
      (∑ e : Fin 6, (ℓ₀ e • fderiv ℝ (fun x ↦ dihedralMap x e) ℓ₀ +
        dihedralMap ℓ₀ e • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) e)) ℓ₀ :=
    HasFDerivAt.fun_sum fun e _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) e).hasFDerivAt).mul
        (differentiableAt_dihedralMap_apply hℓ₀ e).hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  ring

/-- `covolume` is Fréchet differentiable at every point of `lengthSpace`. -/
theorem differentiableAt_covolume {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) :
    DifferentiableAt ℝ covolume ℓ₀ :=
  (hasFDerivAt_covolume hℓ₀).differentiableAt

/-- Directional derivative of `covolume` on `lengthSpace`: `d(covolume)_ℓ₀(v) = ∑ e, β_e v_e`. -/
theorem fderiv_covolume_apply {ℓ₀ : Fin 6 → ℝ} (hℓ₀ : ℓ₀ ∈ lengthSpace) (v : Fin 6 → ℝ) :
    fderiv ℝ covolume ℓ₀ v = ∑ e : Fin 6, dihedralMap ℓ₀ e * v e := by
  rw [(hasFDerivAt_covolume hℓ₀).fderiv]; simp [smul_eq_mul]

/-- Exact derivative of `covolume` along any differentiable curve in `lengthSpace`. -/
theorem hasDerivAt_covolume {ℓ : ℝ → Fin 6 → ℝ} {dℓ : Fin 6 → ℝ} {s₀ : ℝ}
    (hℓ₀ : ℓ s₀ ∈ lengthSpace) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀) :
    HasDerivAt (fun s ↦ covolume (ℓ s)) (∑ e : Fin 6, dihedralMap (ℓ s₀) e * dℓ e) s₀ := by
  refine ((hasFDerivAt_covolume hℓ₀).comp_hasDerivAt s₀ (hasDerivAt_pi_fin6 hℓ)).congr_deriv ?_
  simp [smul_eq_mul]

/-- Base-case instantiation of the Schläfli curve formula at `regularLengths`. -/
theorem hasDerivAt_volume_regularLengths {ℓ : ℝ → Fin 6 → ℝ} {dℓ dβ : Fin 6 → ℝ} {s₀ : ℝ}
    (h0 : ℓ s₀ = regularLengths) (hℓ : ∀ e, HasDerivAt (fun s ↦ ℓ s e) (dℓ e) s₀)
    (hβ : ∀ e, HasDerivAt (fun s ↦ dihedralMap (ℓ s) e) (dβ e) s₀) :
    HasDerivAt (fun s ↦ volume (ℓ s))
      (-(1 / 2 : ℝ) * Real.arcosh 2 * ∑ e : Fin 6, dβ e) s₀ := by
  have h := hasDerivAt_volume (h0 ▸ regularLengths_mem_lengthSpace) hℓ hβ
  refine h.congr_deriv ?_
  rw [h0]; simp only [regularLengths_apply, ← Finset.mul_sum]; ring

/-- Base-case instantiation of the co-volume Fréchet derivative at `regularLengths`. -/
theorem fderiv_covolume_regularLengths (v : Fin 6 → ℝ) :
    fderiv ℝ covolume regularLengths v = Real.arccos (2 / 3) * ∑ e : Fin 6, v e := by
  rw [fderiv_covolume_apply regularLengths_mem_lengthSpace]
  simp_rw [dihedralMap_regularLengths]; simp [Finset.mul_sum]

end HyperidealTetrahedron
