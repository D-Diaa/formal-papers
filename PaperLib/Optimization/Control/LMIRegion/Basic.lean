/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# LMI Regions, Extended LMI Regions, and Regional Matrix Stability

Foundational theory of linear matrix inequality (LMI) regions, extended (complex) LMI regions,
their geometric and algebraic invariance properties, and regional $\Omega$-stability of complex
and real square matrices:

1. **Characteristic functions and regions**: `PaperLib.Matrix.lmiCharFun`,
   `PaperLib.Matrix.extLMIRegion`, `PaperLib.Matrix.realLMICharFun`, `PaperLib.Matrix.lmiRegion`,
   complete `_def`/`_apply`/`_iff` APIs, and Hermitian/transpose conjugation laws
   (`PaperLib.Matrix.conjTranspose_map_ofReal`).
2. **Geometric, topological, and algebraic structure**: symmetry w.r.t. the real axis, real
   convexity, openness for finite index types, congruence invariance, block-diagonal intersections,
   affine scaling/rotation and translation laws, and low-dimensional Sylvester criteria.
3. **Regional $\Omega$-stability**: `PaperLib.Matrix.IsComplexOmegaStable` and
   `PaperLib.Matrix.IsOmegaStable`, spectral and right/left eigenvector characterizations,
   similarity invariance, diagonal/empty/intersection criteria, and exact specializations to
   `Matrix.IsHurwitzStable` and `Matrix.IsSchurStable`.
4. **Non-vacuity and sharpness witnesses**: `Fin 2` LMI realization of the open unit disk
   `{z : ℂ | ‖z‖ < 1}` with concrete `2 × 2` real stable and unstable matrices.

## Main definitions

* `PaperLib.Matrix.lmiCharFun`, `PaperLib.Matrix.extLMIRegion`, `PaperLib.Matrix.realLMICharFun`,
  `PaperLib.Matrix.lmiRegion`.
* `PaperLib.Matrix.IsComplexOmegaStable`, `PaperLib.Matrix.IsOmegaStable`.
* `PaperLib.Matrix.unitDiskLMIB`, `PaperLib.Matrix.unitDiskLMIC`.

## Main results

* `PaperLib.Matrix.isHermitian_lmiCharFun`, `PaperLib.Matrix.conjTranspose_map_ofReal`,
  `PaperLib.Matrix.isHermitian_realLMICharFun`, `PaperLib.Matrix.realLMICharFun_conj`.
* `PaperLib.Matrix.star_mem_lmiRegion_iff`, `PaperLib.Matrix.convex_extLMIRegion`,
  `PaperLib.Matrix.convex_lmiRegion`, `PaperLib.Matrix.isOpen_extLMIRegion`,
  `PaperLib.Matrix.isOpen_lmiRegion`, `PaperLib.Matrix.extLMIRegion_conj_eq`,
  `PaperLib.Matrix.lmiRegion_conj_eq`, `PaperLib.Matrix.extLMIRegion_fromBlocks_eq_inter`,
  `PaperLib.Matrix.lmiRegion_fromBlocks_eq_inter`, `PaperLib.Matrix.smul_extLMIRegion_eq`,
  `PaperLib.Matrix.smul_lmiRegion_eq`, `PaperLib.Matrix.translate_extLMIRegion_eq`,
  `PaperLib.Matrix.translate_lmiRegion_eq`, `PaperLib.Matrix.posDef_fin_two_iff_re`,
  `PaperLib.Matrix.neg_posDef_fin_two_iff`, `PaperLib.Matrix.posDef_fin_two_iff_trace_det`,
  `PaperLib.Matrix.neg_posDef_fin_two_iff_trace_det`, `PaperLib.Matrix.neg_posDef_fin_one_iff`.
* `PaperLib.Matrix.isComplexOmegaStable_iff_forall_mem_spectrum`,
  `PaperLib.Matrix.isComplexOmegaStable_iff_forall_eigenvector`,
  `PaperLib.Matrix.isComplexOmegaStable_iff_forall_left_eigenvector`,
  `PaperLib.Matrix.isComplexOmegaStable_conj_of_isUnit`,
  `PaperLib.Matrix.isComplexOmegaStable_diagonal_iff`,
  `PaperLib.Matrix.isComplexOmegaStable_of_isEmpty`,
  `PaperLib.Matrix.isComplexOmegaStable_inter_iff`.
* `PaperLib.Matrix.isOmegaStable_iff_aeval_charpoly`,
  `PaperLib.Matrix.isOmegaStable_iff_forall_eigenvector`,
  `PaperLib.Matrix.isOmegaStable_iff_isHurwitzStable`,
  `PaperLib.Matrix.isOmegaStable_iff_isSchurStable`.
* `PaperLib.Matrix.mem_lmiRegion_unitDisk_iff`, `PaperLib.Matrix.isOmegaStable_half_one_unitDisk`,
  `PaperLib.Matrix.not_isOmegaStable_one_unitDisk`.

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, DOI: 10.1137/1.9781611970777.
* M. Chilali and P. Gahinet, *$H_\infty$ design with pole placement constraints: an LMI approach*,
  IEEE Trans. Automat. Control 41 (1996), 358–367, DOI: 10.1109/9.486637.
* G.-R. Duan and H.-H. Yu, *LMIs in Control Systems*, CRC Press, 2013, DOI: 10.1201/b15060.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI: 10.1017/cbo9780511840371.
-/

public section

open Matrix Polynomial
open scoped ComplexOrder ComplexConjugate Matrix

namespace PaperLib.Matrix

/-! ### Complex and Real LMI Characteristic Functions and Regions -/

section LMIRegionDefs

variable {s m n : Type*}

/-- The **extended (complex) LMI characteristic function**
$f_{B, C}(z) = B + z C + \overline{z} C^{\mathsf{H}}$ associated to complex square matrices
`B C : Matrix s s ℂ`. -/
def lmiCharFun (B C : Matrix s s ℂ) (z : ℂ) : Matrix s s ℂ :=
  B + z • C + star z • Cᴴ

/-- Definitional unfolding of `PaperLib.Matrix.lmiCharFun`. -/
theorem lmiCharFun_def (B C : Matrix s s ℂ) (z : ℂ) :
    lmiCharFun B C z = B + z • C + star z • Cᴴ := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.lmiCharFun`. -/
@[simp, grind =]
theorem lmiCharFun_apply (B C : Matrix s s ℂ) (z : ℂ) (i j : s) :
    lmiCharFun B C z i j = B i j + z * C i j + star z * star (C j i) := by
  simp [lmiCharFun]

/-- If `B` is Hermitian, then `lmiCharFun B C z` is Hermitian for every `z : ℂ`. -/
theorem isHermitian_lmiCharFun {B : Matrix s s ℂ} (hB : B.IsHermitian)
    (C : Matrix s s ℂ) (z : ℂ) : (lmiCharFun B C z).IsHermitian := by
  rw [lmiCharFun_def, add_assoc]
  refine hB.add ?_
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_conjTranspose, star_star, add_comm]

/-- The **extended (complex) LMI region** $\{z \in \mathbb{C} \mid f_{B, C}(z) \prec 0\}$
determined by `B C : Matrix s s ℂ`, encoded as positive definiteness of `-lmiCharFun B C z`. -/
def extLMIRegion (B C : Matrix s s ℂ) : Set ℂ :=
  {z : ℂ | (-lmiCharFun B C z).PosDef}

/-- Definitional unfolding of `PaperLib.Matrix.extLMIRegion`. -/
theorem extLMIRegion_def (B C : Matrix s s ℂ) :
    extLMIRegion B C = {z : ℂ | (-lmiCharFun B C z).PosDef} := by rfl

/-- Membership characterization for `PaperLib.Matrix.extLMIRegion`. -/
@[simp, grind =]
theorem mem_extLMIRegion_iff {B C : Matrix s s ℂ} {z : ℂ} :
    z ∈ extLMIRegion B C ↔ (-lmiCharFun B C z).PosDef := by rfl

/-- Explicit negative-definiteness characterization of membership in
`PaperLib.Matrix.extLMIRegion`. -/
theorem mem_extLMIRegion_iff_posDef_neg {B C : Matrix s s ℂ} {z : ℂ} :
    z ∈ extLMIRegion B C ↔ (-(B + z • C + star z • Cᴴ)).PosDef := by rfl

/-- The conjugate transpose of a real matrix embedded into `ℂ` equals the embedded transpose. -/
theorem conjTranspose_map_ofReal (M : Matrix m n ℝ) :
    (M.map Complex.ofRealHom)ᴴ = Mᵀ.map Complex.ofRealHom := by
  ext i j; simp [conjTranspose_apply]

/-- The **real LMI characteristic function** associated to real square matrices
`B C : Matrix s s ℝ`, defined by embedding `B` and `C` into `Matrix s s ℂ`. -/
def realLMICharFun (B C : Matrix s s ℝ) (z : ℂ) : Matrix s s ℂ :=
  lmiCharFun (B.map Complex.ofRealHom) (C.map Complex.ofRealHom) z

/-- Definitional unfolding of `PaperLib.Matrix.realLMICharFun`. -/
theorem realLMICharFun_def (B C : Matrix s s ℝ) (z : ℂ) :
    realLMICharFun B C z = lmiCharFun (B.map Complex.ofRealHom) (C.map Complex.ofRealHom) z := by
  rfl

/-- Expanded formula for `PaperLib.Matrix.realLMICharFun` using `Cᵀ`. -/
theorem realLMICharFun_eq (B C : Matrix s s ℝ) (z : ℂ) :
    realLMICharFun B C z =
      B.map Complex.ofRealHom + z • C.map Complex.ofRealHom +
        star z • Cᵀ.map Complex.ofRealHom := by
  rw [realLMICharFun_def, lmiCharFun_def, conjTranspose_map_ofReal]

/-- Entrywise evaluation of `PaperLib.Matrix.realLMICharFun`. -/
@[simp, grind =]
theorem realLMICharFun_apply (B C : Matrix s s ℝ) (z : ℂ) (i j : s) :
    realLMICharFun B C z i j = (B i j : ℂ) + z * (C i j : ℂ) + star z * (C j i : ℂ) := by
  simp [realLMICharFun, lmiCharFun_apply]

/-- If `B : Matrix s s ℝ` is symmetric, then `realLMICharFun B C z` is Hermitian for every `z`. -/
theorem isHermitian_realLMICharFun {B : Matrix s s ℝ} (hB : B.IsSymm)
    (C : Matrix s s ℝ) (z : ℂ) : (realLMICharFun B C z).IsHermitian :=
  isHermitian_lmiCharFun (by rw [IsHermitian, conjTranspose_map_ofReal, hB.eq]) _ z

/-- Conjugating the argument of `realLMICharFun` transposes the characteristic matrix whenever `B`
is real symmetric. -/
theorem realLMICharFun_conj {B : Matrix s s ℝ} (hB : B.IsSymm) (C : Matrix s s ℝ) (z : ℂ) :
    realLMICharFun B C (star z) = (realLMICharFun B C z)ᵀ := by
  ext i j; simp [realLMICharFun_apply, hB.apply i j]; ring

/-- The **real LMI region** determined by real square matrices `B C : Matrix s s ℝ`. -/
def lmiRegion (B C : Matrix s s ℝ) : Set ℂ :=
  extLMIRegion (B.map Complex.ofRealHom) (C.map Complex.ofRealHom)

/-- Definitional unfolding of `PaperLib.Matrix.lmiRegion`. -/
theorem lmiRegion_def (B C : Matrix s s ℝ) :
    lmiRegion B C = extLMIRegion (B.map Complex.ofRealHom) (C.map Complex.ofRealHom) := by rfl

/-- Membership characterization for `PaperLib.Matrix.lmiRegion`. -/
@[simp, grind =]
theorem mem_lmiRegion_iff {B C : Matrix s s ℝ} {z : ℂ} :
    z ∈ lmiRegion B C ↔ (-realLMICharFun B C z).PosDef := by rfl

/-- Membership characterization for `PaperLib.Matrix.lmiRegion` via
`PaperLib.Matrix.realLMICharFun`. -/
theorem mem_lmiRegion_iff_realLMICharFun {B C : Matrix s s ℝ} {z : ℂ} :
    z ∈ lmiRegion B C ↔ (-realLMICharFun B C z).PosDef := by rfl

end LMIRegionDefs

/-! ### Geometric, Topological, and Algebraic Properties of LMI Regions -/

section LMIRegionGeometry

variable {s s₁ s₂ : Type*}

/-- Every real LMI region with symmetric `B` is symmetric with respect to the real axis. -/
theorem star_mem_lmiRegion_iff {B : Matrix s s ℝ} (hB : B.IsSymm) (C : Matrix s s ℝ) (z : ℂ) :
    star z ∈ lmiRegion B C ↔ z ∈ lmiRegion B C := by
  rw [mem_lmiRegion_iff, mem_lmiRegion_iff, realLMICharFun_conj hB, ← transpose_neg,
    PosDef.transpose_iff]

/-- Every extended LMI region is a convex subset of `ℂ` over `ℝ`. -/
theorem convex_extLMIRegion (B C : Matrix s s ℂ) : Convex ℝ (extLMIRegion B C) := by
  rw [convex_iff_forall_pos]
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_extLMIRegion_iff] at hz₁ hz₂ ⊢
  have hlin : -lmiCharFun B C (a • z₁ + b • z₂) =
      a • (-lmiCharFun B C z₁) + b • (-lmiCharFun B C z₂) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, lmiCharFun_apply,
      Complex.real_smul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    have habℂ : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination B i j * habℂ
  rw [hlin]
  exact (hz₁.smul ha).add (hz₂.smul hb)

/-- Every real LMI region is a convex subset of `ℂ` over `ℝ`. -/
theorem convex_lmiRegion (B C : Matrix s s ℝ) : Convex ℝ (lmiRegion B C) :=
  convex_extLMIRegion (B.map Complex.ofRealHom) (C.map Complex.ofRealHom)

/-- For a finite index type `s` and Hermitian `B`, the extended LMI region `extLMIRegion B C` is
an open subset of `ℂ`. -/
theorem isOpen_extLMIRegion [Finite s] {B : Matrix s s ℂ} (hB : B.IsHermitian)
    (C : Matrix s s ℂ) : IsOpen (extLMIRegion B C) := by
  let f : ℂ → selfAdjoint (Matrix s s ℂ) := fun z ↦
    ⟨-lmiCharFun B C z, isHermitian_iff_isSelfAdjoint.mp (isHermitian_lmiCharFun hB C z).neg⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_pi fun j ↦ by
        change Continuous fun z : ℂ ↦ -(B i j + z * C i j + star z * star (C j i))
        fun_prop) _
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf_cont

/-- For a finite index type `s` and symmetric `B`, the real LMI region `lmiRegion B C` is an open
subset of `ℂ`. -/
theorem isOpen_lmiRegion [Finite s] {B : Matrix s s ℝ} (hB : B.IsSymm)
    (C : Matrix s s ℝ) : IsOpen (lmiRegion B C) :=
  isOpen_extLMIRegion (by rw [IsHermitian, conjTranspose_map_ofReal, hB.eq]) _

/-- Congruence invariance of extended LMI regions under invertible complex matrices `P`. -/
theorem extLMIRegion_conj_eq [Fintype s] [DecidableEq s] (B C : Matrix s s ℂ)
    {P : Matrix s s ℂ} (hP : IsUnit P) :
    extLMIRegion (Pᴴ * B * P) (Pᴴ * C * P) = extLMIRegion B C := by
  ext z
  rw [mem_extLMIRegion_iff, mem_extLMIRegion_iff]
  have hchar : -lmiCharFun (Pᴴ * B * P) (Pᴴ * C * P) z = star P * (-lmiCharFun B C z) * P := by
    rw [lmiCharFun_def, lmiCharFun_def, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hchar, Matrix.IsUnit.posDef_star_left_conjugate_iff hP]

/-- Congruence invariance of real LMI regions under invertible real matrices `P`. -/
theorem lmiRegion_conj_eq [Fintype s] [DecidableEq s] (B C : Matrix s s ℝ)
    {P : Matrix s s ℝ} (hP : IsUnit P) :
    lmiRegion (Pᵀ * B * P) (Pᵀ * C * P) = lmiRegion B C := by
  have hPℂ : IsUnit (P.map Complex.ofRealHom) := hP.map Complex.ofRealHom.mapMatrix
  have hmap : ∀ M : Matrix s s ℝ, (Pᵀ * M * P).map Complex.ofRealHom =
      (P.map Complex.ofRealHom)ᴴ * M.map Complex.ofRealHom * P.map Complex.ofRealHom := fun M ↦ by
    rw [conjTranspose_map_ofReal]
    exact (map_mul Complex.ofRealHom.mapMatrix _ _).trans <| by
      rw [map_mul Complex.ofRealHom.mapMatrix]; rfl
  rw [lmiRegion_def, lmiRegion_def, hmap B, hmap C, extLMIRegion_conj_eq _ _ hPℂ]

private lemma posDef_fromBlocks_zero_iff {M₁ : Matrix s₁ s₁ ℂ} {M₂ : Matrix s₂ s₂ ℂ} :
    (fromBlocks M₁ 0 0 M₂).PosDef ↔ M₁.PosDef ∧ M₂.PosDef := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · convert h.submatrix Sum.inl_injective using 1; ext i j; simp
    · convert h.submatrix Sum.inr_injective using 1; ext i j; simp
  · rintro ⟨h₁, h₂⟩
    refine ⟨IsHermitian.fromBlocks h₁.isHermitian (by simp) h₂.isHermitian, fun x hx ↦ ?_⟩
    let x₁ : s₁ →₀ ℂ := x.comapDomain Sum.inl Sum.inl_injective.injOn
    let x₂ : s₂ →₀ ℂ := x.comapDomain Sum.inr Sum.inr_injective.injOn
    have hsplit : x = x₁.mapDomain Sum.inl + x₂.mapDomain Sum.inr := by
      ext (i | j) <;> simp [x₁, x₂, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range]
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * fromBlocks M₁ 0 0 M₂ i j * xj) =
          (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * M₁ i j * xj) +
          (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * M₂ i j * xj) := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp only [star_add, add_mul, Finsupp.sum_add])]
      congr 1 <;>
      · rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ ↦ by
          simp only [star_add, add_mul, Finsupp.sum_add])]
        refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp only [mul_add]),
          Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ ↦ by simp only [mul_add]),
          Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ ↦ by simp only [mul_add])]
        simp
    rw [hquad]
    have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h; push Not at h; exact hx (by rw [hsplit, h.1, h.2]; simp)
    rcases hne with hx₁ | hx₂
    · exact add_pos_of_pos_of_nonneg (h₁.2 hx₁) (h₂.posSemidef.2 x₂)
    · exact add_pos_of_nonneg_of_pos (h₁.posSemidef.2 x₁) (h₂.2 hx₂)

/-- The intersection of two extended LMI regions is the extended LMI region of their
block-diagonal matrices. -/
theorem extLMIRegion_fromBlocks_eq_inter (B₁ C₁ : Matrix s₁ s₁ ℂ) (B₂ C₂ : Matrix s₂ s₂ ℂ) :
    extLMIRegion (fromBlocks B₁ 0 0 B₂) (fromBlocks C₁ 0 0 C₂) =
      extLMIRegion B₁ C₁ ∩ extLMIRegion B₂ C₂ := by
  ext z
  rw [mem_extLMIRegion_iff, Set.mem_inter_iff, mem_extLMIRegion_iff, mem_extLMIRegion_iff]
  have hblk : -lmiCharFun (fromBlocks B₁ 0 0 B₂) (fromBlocks C₁ 0 0 C₂) z =
      fromBlocks (-lmiCharFun B₁ C₁ z) 0 0 (-lmiCharFun B₂ C₂ z) := by
    ext (i | i) (j | j) <;> simp [lmiCharFun_apply]
  rw [hblk, posDef_fromBlocks_zero_iff]

/-- The intersection of two real LMI regions is the real LMI region of their block-diagonal
matrices. -/
theorem lmiRegion_fromBlocks_eq_inter (B₁ C₁ : Matrix s₁ s₁ ℝ) (B₂ C₂ : Matrix s₂ s₂ ℝ) :
    lmiRegion (fromBlocks B₁ 0 0 B₂) (fromBlocks C₁ 0 0 C₂) =
      lmiRegion B₁ C₁ ∩ lmiRegion B₂ C₂ := by
  have hmap : ∀ (M₁ : Matrix s₁ s₁ ℝ) (M₂ : Matrix s₂ s₂ ℝ),
      (fromBlocks M₁ 0 0 M₂).map Complex.ofRealHom =
        fromBlocks (M₁.map Complex.ofRealHom) 0 0 (M₂.map Complex.ofRealHom) := fun M₁ M₂ ↦ by
    ext (i | i) (j | j) <;> simp
  rw [lmiRegion_def, lmiRegion_def, lmiRegion_def, hmap B₁ B₂, hmap C₁ C₂,
    extLMIRegion_fromBlocks_eq_inter]

/-- Pointwise scaling/rotation membership law for extended LMI regions. -/
theorem mem_extLMIRegion_inv_smul_iff (B C : Matrix s s ℂ) (α z : ℂ) :
    z ∈ extLMIRegion B (α⁻¹ • C) ↔ α⁻¹ * z ∈ extLMIRegion B C := by
  rw [mem_extLMIRegion_iff, mem_extLMIRegion_iff]
  have hchar : lmiCharFun B (α⁻¹ • C) z = lmiCharFun B C (α⁻¹ * z) := by
    ext i j; simp only [lmiCharFun_apply, Matrix.smul_apply, smul_eq_mul, star_mul']; ring
  rw [hchar]

/-- Scaling and rotating an extended LMI region by a nonzero complex scalar `α` yields the
extended LMI region with `(B, α⁻¹ • C)`. -/
theorem smul_extLMIRegion_eq (B C : Matrix s s ℂ) {α : ℂ} (hα : α ≠ 0) :
    (fun z ↦ α * z) '' extLMIRegion B C = extLMIRegion B (α⁻¹ • C) := by
  ext w
  rw [Set.mem_image, mem_extLMIRegion_inv_smul_iff]
  exact ⟨fun ⟨z, hz, h⟩ ↦ by subst h; simpa [inv_mul_cancel_left₀ hα] using hz,
    fun hw ↦ ⟨α⁻¹ * w, hw, mul_inv_cancel_left₀ hα w⟩⟩

/-- Scaling and rotating a real LMI region by a nonzero complex scalar `α` yields an extended
LMI region. -/
theorem smul_lmiRegion_eq (B C : Matrix s s ℝ) {α : ℂ} (hα : α ≠ 0) :
    (fun z ↦ α * z) '' lmiRegion B C =
      extLMIRegion (B.map Complex.ofRealHom) (α⁻¹ • C.map Complex.ofRealHom) :=
  smul_extLMIRegion_eq (B.map Complex.ofRealHom) (C.map Complex.ofRealHom) hα

/-- Pointwise translation membership law for extended LMI regions. -/
theorem mem_extLMIRegion_translate_iff (B C : Matrix s s ℂ) (α z : ℂ) :
    z ∈ extLMIRegion (B - α • C - star α • Cᴴ) C ↔ z - α ∈ extLMIRegion B C := by
  rw [mem_extLMIRegion_iff, mem_extLMIRegion_iff]
  have hchar : lmiCharFun (B - α • C - star α • Cᴴ) C z = lmiCharFun B C (z - α) := by
    ext i j
    simp only [lmiCharFun_apply, Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply,
      smul_eq_mul, star_sub]
    ring
  rw [hchar]

/-- Translating an extended LMI region by `α : ℂ` yields the extended LMI region with
`(B - α • C - star α • Cᴴ, C)`. -/
theorem translate_extLMIRegion_eq (B C : Matrix s s ℂ) (α : ℂ) :
    (fun z ↦ z + α) '' extLMIRegion B C = extLMIRegion (B - α • C - star α • Cᴴ) C := by
  ext w
  rw [Set.mem_image, mem_extLMIRegion_translate_iff]
  exact ⟨fun ⟨z, hz, h⟩ ↦ by subst h; simpa using hz, fun hw ↦ ⟨w - α, hw, sub_add_cancel w α⟩⟩

/-- Translating a real LMI region by `α : ℂ` yields an extended LMI region. -/
theorem translate_lmiRegion_eq (B C : Matrix s s ℝ) (α : ℂ) :
    (fun z ↦ z + α) '' lmiRegion B C =
      extLMIRegion
        (B.map Complex.ofRealHom - α • C.map Complex.ofRealHom -
          star α • (C.map Complex.ofRealHom)ᴴ)
        (C.map Complex.ofRealHom) :=
  translate_extLMIRegion_eq (B.map Complex.ofRealHom) (C.map Complex.ofRealHom) α

/-! ### Low-Dimensional Hermitian Definiteness Criteria -/

/-- **Sylvester criterion for `2 × 2` complex Hermitian matrices**: a Hermitian matrix
`M : Matrix (Fin 2) (Fin 2) ℂ` is positive definite if and only if `(M 0 0).re > 0` and
`Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re`. -/
theorem posDef_fin_two_iff_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    M.PosDef ↔ 0 < (M 0 0).re ∧ Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re := by
  have hdiag_im : ∀ i : Fin 2, (M i i).im = 0 := fun i ↦ by
    have := congrArg Complex.im (hM.apply i i); simp at this; linarith
  have h00_im := hdiag_im 0
  have h11_im := hdiag_im 1
  have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
  have hquad : ∀ x : Fin 2 → ℂ,
      (star x ⬝ᵥ M *ᵥ x).re =
        (M 0 0).re * Complex.normSq (x 0) + (M 1 1).re * Complex.normSq (x 1) +
          2 * (star (x 0) * M 0 1 * x 1).re := fun x ↦ by
    have hdot : star x ⬝ᵥ M *ᵥ x =
        star (x 0) * M 0 0 * x 0 + star (x 1) * M 1 1 * x 1 +
          (star (x 0) * M 0 1 * x 1 + star (star (x 0) * M 0 1 * x 1)) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, h10, star_mul', star_star]
      ring
    rw [hdot]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, h00_im, h11_im, RCLike.star_def]
    ring
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩
    have h00 : 0 < (M 0 0).re := by
      have h := (Complex.pos_iff.mp (hpos (x := ![1, 0]) (fun h0 ↦ by
        simpa using congrFun h0 0))).1
      rw [hquad] at h; simpa [Complex.normSq_one, Complex.normSq_zero] using h
    have hdet : Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re := by
      let v : Fin 2 → ℂ := ![-(M 0 1), (M 0 0)]
      have hv : v ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re (congrFun h0 1)
        simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
          Complex.zero_re] at this
        linarith
      have h := (Complex.pos_iff.mp (hpos (x := v) hv)).1
      have hv_eval : (star v ⬝ᵥ M *ᵥ v).re =
          (M 0 0).re * ((M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1)) := by
        rw [hquad v]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_apply, h00_im,
          RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.neg_re, Complex.neg_im, map_neg]
        ring
      rw [hv_eval] at h
      linarith [pos_of_mul_pos_right h h00.le]
    exact ⟨h00, hdet⟩
  · rintro ⟨h00, hdet⟩
    refine ⟨hM, fun x hx ↦ Complex.pos_iff.mpr ⟨?_, (hM.im_star_dotProduct_mulVec_self x).symm⟩⟩
    rw [hquad x]
    have hid :
        (M 0 0).re * ((M 0 0).re * Complex.normSq (x 0) + (M 1 1).re * Complex.normSq (x 1) +
            2 * (star (x 0) * M 0 1 * x 1).re) =
          Complex.normSq ((M 0 0) * x 0 + M 0 1 * x 1) +
            ((M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1)) * Complex.normSq (x 1) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, RCLike.star_def, h00_im]
      ring
    refine pos_of_mul_pos_right ?_ h00.le
    rw [hid]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hM00_ne : M 0 0 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      rw [hx1, mul_zero, add_zero, Complex.normSq_zero, mul_zero, add_zero]
      exact Complex.normSq_pos.mpr (mul_ne_zero hM00_ne hx0)
    · have hpos2 : 0 < ((M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1)) *
          Complex.normSq (x 1) :=
        mul_pos (sub_pos.mpr hdet) (Complex.normSq_pos.mpr hx1)
      linarith [Complex.normSq_nonneg ((M 0 0) * x 0 + M 0 1 * x 1)]

/-- Negative-definiteness criterion for `2 × 2` complex Hermitian matrices. -/
theorem neg_posDef_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    (-M).PosDef ↔ (M 0 0).re < 0 ∧ Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re := by
  rw [posDef_fin_two_iff_re hM.neg]
  simp only [Matrix.neg_apply, Complex.neg_re, Complex.normSq_neg, neg_pos, neg_mul_neg]

/-- **Trace–determinant positive-definiteness criterion for `2 × 2` complex Hermitian matrices**:
`M` is positive definite if and only if `(M 0 0).re + (M 1 1).re > 0` and
`Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re`. -/
theorem posDef_fin_two_iff_trace_det {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    M.PosDef ↔
      0 < (M 0 0).re + (M 1 1).re ∧ Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re := by
  rw [posDef_fin_two_iff_re hM]
  refine ⟨fun ⟨h0, hdet⟩ ↦ ⟨?_, hdet⟩, fun ⟨htr, hdet⟩ ↦ ⟨?_, hdet⟩⟩
  · have hprod : 0 < (M 0 0).re * (M 1 1).re := lt_of_le_of_lt (Complex.normSq_nonneg _) hdet
    have h1 : 0 < (M 1 1).re := pos_of_mul_pos_right hprod h0.le
    linarith
  · have hprod : 0 < (M 0 0).re * (M 1 1).re := lt_of_le_of_lt (Complex.normSq_nonneg _) hdet
    by_contra h0
    push Not at h0
    have h1 : (M 1 1).re < 0 := by
      by_contra h1
      push Not at h1
      nlinarith
    linarith [htr]

/-- **Trace–determinant negative-definiteness criterion for `2 × 2` complex Hermitian matrices**:
`(-M).PosDef` holds if and only if `(M 0 0).re + (M 1 1).re < 0` and
`Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re`. -/
theorem neg_posDef_fin_two_iff_trace_det {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    (-M).PosDef ↔
      (M 0 0).re + (M 1 1).re < 0 ∧ Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re := by
  rw [posDef_fin_two_iff_trace_det hM.neg]
  simp only [Matrix.neg_apply, Complex.neg_re, Complex.normSq_neg, neg_mul_neg]
  exact ⟨fun ⟨htr, hdet⟩ ↦ ⟨by linarith [htr], hdet⟩, fun ⟨htr, hdet⟩ ↦ ⟨by linarith [htr], hdet⟩⟩

/-- Negative-definiteness criterion for `1 × 1` complex Hermitian matrices. -/
theorem neg_posDef_fin_one_iff {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.IsHermitian) :
    (-M).PosDef ↔ (M 0 0).re < 0 := by
  have h00_im : (M 0 0).im = 0 := by
    have := congrArg Complex.im (hM.apply 0 0); simp at this; linarith
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩
    have h := (Complex.pos_iff.mp (hpos (x := ![1]) (fun h0 ↦ by
      simpa using congrFun h0 0))).1
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, Matrix.cons_val_zero,
      star_one, one_mul, Matrix.neg_apply, mul_one, Complex.neg_re] at h
    linarith
  · intro hlt
    refine ⟨hM.neg, fun x hx ↦
      Complex.pos_iff.mpr ⟨?_, (hM.neg.im_star_dotProduct_mulVec_self x).symm⟩⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hre : (star x ⬝ᵥ (-M) *ᵥ x).re = -(M 0 0).re * Complex.normSq (x 0) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, Matrix.neg_apply,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply, RCLike.star_def, h00_im]
      ring
    rw [hre]
    exact mul_pos (neg_pos.mpr hlt) (Complex.normSq_pos.mpr hx0)

end LMIRegionGeometry

/-! ### Regional $\Omega$-Stability of Complex and Real Matrices -/

section OmegaStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex square matrix `A : Matrix n n ℂ` is **complex $\Omega$-stable** if every root of its
characteristic polynomial lies in `Ω : Set ℂ`. -/
def IsComplexOmegaStable (Ω : Set ℂ) (A : Matrix n n ℂ) : Prop :=
  ∀ μ : ℂ, A.charpoly.IsRoot μ → μ ∈ Ω

/-- Definitional unfolding of `PaperLib.Matrix.IsComplexOmegaStable`. -/
theorem isComplexOmegaStable_def (Ω : Set ℂ) (A : Matrix n n ℂ) :
    IsComplexOmegaStable Ω A = (∀ μ : ℂ, A.charpoly.IsRoot μ → μ ∈ Ω) := by rfl

/-- Characterization of `PaperLib.Matrix.IsComplexOmegaStable`. -/
@[grind =]
theorem isComplexOmegaStable_iff {Ω : Set ℂ} {A : Matrix n n ℂ} :
    IsComplexOmegaStable Ω A ↔ ∀ μ : ℂ, A.charpoly.IsRoot μ → μ ∈ Ω := by rfl

/-- Spectral characterization of complex $\Omega$-stability: `A` is complex $\Omega$-stable if
and only if `spectrum ℂ A ⊆ Ω`. -/
theorem isComplexOmegaStable_iff_forall_mem_spectrum {Ω : Set ℂ} {A : Matrix n n ℂ} :
    IsComplexOmegaStable Ω A ↔ ∀ μ ∈ spectrum ℂ A, μ ∈ Ω := by
  simp only [isComplexOmegaStable_iff, mem_spectrum_iff_isRoot_charpoly]

/-- Right-eigenvector characterization of complex $\Omega$-stability. -/
theorem isComplexOmegaStable_iff_forall_eigenvector {Ω : Set ℂ} {A : Matrix n n ℂ} :
    IsComplexOmegaStable Ω A ↔
      ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → A *ᵥ v = μ • v → μ ∈ Ω := by
  rw [isComplexOmegaStable_iff_forall_mem_spectrum]
  exact ⟨fun h μ v hv hAv ↦ h μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hAv⟩),
    fun h μ hμ ↦ let ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ; h μ v hv hAv⟩

/-- Left-eigenvector (adjoint eigenvector) characterization of complex $\Omega$-stability:
`A` is complex $\Omega$-stable if and only if every pair `(μ, x)` with `x ≠ 0` and
`Aᴴ *ᵥ x = star μ • x` satisfies `μ ∈ Ω`. -/
theorem isComplexOmegaStable_iff_forall_left_eigenvector {Ω : Set ℂ} {A : Matrix n n ℂ} :
    IsComplexOmegaStable Ω A ↔
      ∀ (μ : ℂ) (x : n → ℂ), x ≠ 0 → Aᴴ *ᵥ x = star μ • x → μ ∈ Ω := by
  rw [isComplexOmegaStable_iff_forall_mem_spectrum]
  have hspec : ∀ μ : ℂ, star μ ∈ spectrum ℂ Aᴴ ↔ μ ∈ spectrum ℂ A := fun μ ↦ by
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
      Polynomial.IsRoot, Polynomial.IsRoot, eval_charpoly, eval_charpoly]
    have hdet : (scalar n (star μ) - Aᴴ).det = star ((scalar n μ - A).det) := by
      rw [← det_conjTranspose, conjTranspose_sub]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij; simp [scalar_apply, conjTranspose_apply]
      · simp [scalar_apply, conjTranspose_apply, hij]
    rw [hdet, star_eq_zero]
  exact ⟨fun h μ x hx hAx ↦
      h μ ((hspec μ).mp (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx, hAx⟩)),
    fun h μ hμ ↦
      let ⟨x, hx, hAx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp ((hspec μ).mpr hμ)
      h μ x hx hAx⟩

/-- Similarity invariance of complex $\Omega$-stability under invertible complex matrices `S`. -/
theorem isComplexOmegaStable_conj_of_isUnit {Ω : Set ℂ} {A S : Matrix n n ℂ} (hS : IsUnit S) :
    IsComplexOmegaStable Ω (S⁻¹ * A * S) ↔ IsComplexOmegaStable Ω A := by
  have hchar : (S⁻¹ * A * S).charpoly = A.charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hS), Matrix.one_mul]
  simp only [isComplexOmegaStable_iff, hchar]

/-- A complex diagonal matrix `diagonal d` is complex $\Omega$-stable if and only if every
diagonal entry lies in `Ω`. -/
theorem isComplexOmegaStable_diagonal_iff {Ω : Set ℂ} {d : n → ℂ} :
    IsComplexOmegaStable Ω (diagonal d) ↔ ∀ i : n, d i ∈ Ω := by
  rw [isComplexOmegaStable_iff]
  simp only [charpoly_diagonal, Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    sub_eq_zero]
  exact ⟨fun h i ↦ h (d i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- Any matrix indexed by an empty type is vacuously complex $\Omega$-stable. -/
theorem isComplexOmegaStable_of_isEmpty [IsEmpty n] (Ω : Set ℂ) (A : Matrix n n ℂ) :
    IsComplexOmegaStable Ω A := by
  intro μ hμ
  have h1 : A.charpoly = 1 := by rw [charpoly, det_isEmpty]
  rw [h1] at hμ
  simp [Polynomial.IsRoot] at hμ

/-- Complex $\Omega$-stability with respect to an intersection `Ω₁ ∩ Ω₂` is equivalent to
simultaneous stability with respect to `Ω₁` and `Ω₂`. -/
theorem isComplexOmegaStable_inter_iff {Ω₁ Ω₂ : Set ℂ} {A : Matrix n n ℂ} :
    IsComplexOmegaStable (Ω₁ ∩ Ω₂) A ↔
      IsComplexOmegaStable Ω₁ A ∧ IsComplexOmegaStable Ω₂ A := by
  simp only [isComplexOmegaStable_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun μ hμ ↦ (h μ hμ).1, fun μ hμ ↦ (h μ hμ).2⟩,
    fun ⟨h₁, h₂⟩ μ hμ ↦ ⟨h₁ μ hμ, h₂ μ hμ⟩⟩

/-- A real square matrix `A : Matrix n n ℝ` is **$\Omega$-stable** if its complexification
`A.map Complex.ofRealHom` is complex $\Omega$-stable. -/
def IsOmegaStable (Ω : Set ℂ) (A : Matrix n n ℝ) : Prop :=
  IsComplexOmegaStable Ω (A.map Complex.ofRealHom)

/-- Definitional unfolding of `PaperLib.Matrix.IsOmegaStable`. -/
theorem isOmegaStable_def (Ω : Set ℂ) (A : Matrix n n ℝ) :
    IsOmegaStable Ω A = IsComplexOmegaStable Ω (A.map Complex.ofRealHom) := by rfl

/-- Characterization of `PaperLib.Matrix.IsOmegaStable`. -/
@[simp, grind =]
theorem isOmegaStable_iff {Ω : Set ℂ} {A : Matrix n n ℝ} :
    IsOmegaStable Ω A ↔ IsComplexOmegaStable Ω (A.map Complex.ofRealHom) := by rfl

/-- Polynomial evaluation characterization of real $\Omega$-stability: `A` is $\Omega$-stable
if and only if every complex root of `A.charpoly` (via `Polynomial.aeval`) belongs to `Ω`. -/
theorem isOmegaStable_iff_aeval_charpoly {Ω : Set ℂ} {A : Matrix n n ℝ} :
    IsOmegaStable Ω A ↔ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z ∈ Ω := by
  rw [isOmegaStable_iff, isComplexOmegaStable_iff]
  refine forall_congr' fun z ↦ ?_
  have haeval : (A.map Complex.ofRealHom).charpoly.IsRoot z ↔
      Polynomial.aeval z A.charpoly = 0 := by
    rw [Polynomial.IsRoot, Matrix.charpoly_map]
    change (A.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 ↔ _
    rw [Polynomial.eval_map_algebraMap]
  rw [haeval]

/-- Complex eigenvector characterization of real $\Omega$-stability. -/
theorem isOmegaStable_iff_forall_eigenvector {Ω : Set ℂ} {A : Matrix n n ℝ} :
    IsOmegaStable Ω A ↔
      ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → (A.map Complex.ofRealHom) *ᵥ v = μ • v → μ ∈ Ω :=
  isComplexOmegaStable_iff_forall_eigenvector

/-- Open left half-plane $\Omega$-stability coincides with Hurwitz stability
(`Matrix.IsHurwitzStable`). -/
theorem isOmegaStable_iff_isHurwitzStable {A : Matrix n n ℝ} :
    IsOmegaStable {z : ℂ | z.re < 0} A ↔ A.IsHurwitzStable := by
  rw [isOmegaStable_iff_aeval_charpoly, isHurwitzStable_iff]; rfl

/-- Open unit disk $\Omega$-stability coincides with Schur stability
(`Matrix.IsSchurStable`). -/
theorem isOmegaStable_iff_isSchurStable {A : Matrix n n ℝ} :
    IsOmegaStable {z : ℂ | ‖z‖ < 1} A ↔ A.IsSchurStable := by
  rw [isOmegaStable_iff, isComplexOmegaStable_iff_forall_mem_spectrum,
    isSchurStable_iff_forall_mem_spectrum_norm_lt_one]; rfl

end OmegaStability

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The real symmetric constant matrix `B = -1` for the `2 × 2` LMI realization of the open unit
disk `{z : ℂ | ‖z‖ < 1}`. -/
@[expose]
def unitDiskLMIB : Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- The real coefficient matrix `C` with unique nonzero entry `C 0 1 = 1` for the `2 × 2` LMI
realization of the open unit disk `{z : ℂ | ‖z‖ < 1}`. -/
@[expose]
def unitDiskLMIC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0

/-- The `2 × 2` real LMI region determined by `unitDiskLMIB` and `unitDiskLMIC` is precisely the
open unit disk `{z : ℂ | ‖z‖ < 1}`. -/
theorem mem_lmiRegion_unitDisk_iff (z : ℂ) :
    z ∈ lmiRegion unitDiskLMIB unitDiskLMIC ↔ ‖z‖ < 1 := by
  have hB_symm : unitDiskLMIB.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unitDiskLMIB]
  rw [mem_lmiRegion_iff, neg_posDef_fin_two_iff (isHermitian_realLMICharFun hB_symm _ z)]
  have h00 : (realLMICharFun unitDiskLMIB unitDiskLMIC z 0 0).re = -1 := by
    simp [unitDiskLMIB, unitDiskLMIC]
  have h11 : (realLMICharFun unitDiskLMIB unitDiskLMIC z 1 1).re = -1 := by
    simp [unitDiskLMIB, unitDiskLMIC]
  have h01 : realLMICharFun unitDiskLMIB unitDiskLMIC z 0 1 = z := by
    simp [unitDiskLMIB, unitDiskLMIC]
  rw [h00, h11, h01, Complex.normSq_eq_norm_sq]
  exact ⟨fun ⟨_, hlt⟩ ↦ by nlinarith [hlt, norm_nonneg z],
    fun hlt ↦ ⟨by norm_num, by nlinarith [hlt, norm_nonneg z]⟩⟩

/-- Positive witness: `(1 / 2) • 1` is `Ω`-stable for `lmiRegion unitDiskLMIB unitDiskLMIC`. -/
theorem isOmegaStable_half_one_unitDisk :
    IsOmegaStable (lmiRegion unitDiskLMIB unitDiskLMIC)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hreg : lmiRegion unitDiskLMIB unitDiskLMIC = {z : ℂ | ‖z‖ < 1} :=
    Set.ext mem_lmiRegion_unitDisk_iff
  rw [hreg, isOmegaStable_iff_isSchurStable]
  exact isSchurStable_smul_one (n := Fin 2) (by norm_num : |(1 / 2 : ℝ)| < 1)

/-- Negative sharpness witness: `1` is not `Ω`-stable for `lmiRegion unitDiskLMIB unitDiskLMIC`. -/
theorem not_isOmegaStable_one_unitDisk :
    ¬ IsOmegaStable (lmiRegion unitDiskLMIB unitDiskLMIC) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have hmem : (1 : ℂ) ∈ lmiRegion unitDiskLMIB unitDiskLMIC := by
    rw [isOmegaStable_iff_forall_eigenvector] at h
    refine h 1 ![1, 0] (fun h0 ↦ by simpa using congrFun h0 0) ?_
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlt := (mem_lmiRegion_unitDisk_iff 1).mp hmem
  norm_num at hlt

end Witnesses

end PaperLib.Matrix
