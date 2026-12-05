module

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.PencilInertia
public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Definite Symmetric Matrix Pencils, Generalized Eigenvalue Monotonicity, and Positive Systems

For finite real symmetric matrices `A, B : Matrix n n ℝ`, this module develops definite pairs,
Crawford numbers, Stewart–Sun simultaneous congruence diagonalization, Sylvester inertia triples
and generalized eigenvalue multiplicities, denominator Loewner antitonicity, multi-factor
Kronecker Loewner dominance, and Kaykobad–Voet positive linear systems.

## Main declarations
- `Matrix.crawfordNumber`, `Matrix.IsDefinitePair`, `Matrix.isDefinitePair_iff_crawfordNumber_pos`,
  `Matrix.iInf_ne_zero_jointQuadNorm_eq_zero`, `Matrix.IsDefinitePair.exists_congruence_diagonal`.
- `Matrix.IsSymm.inertiaTriple`, `Matrix.forall_ker_dotProduct_ne_zero_iff_complex`,
  `Matrix.PosSemidef.isDefinitePair_of_ker`, `Matrix.PosDef.congruence_diagonal_multiplicity`,
  `Matrix.PosSemidef.exists_congruence_diagonal_multiplicity`,
  `Matrix.PosSemidef.congruence_diagonal_multiplicity_of_ker_pos`.
- `Matrix.generalizedEigenvaluesInc`, `Matrix.generalizedEigenvalues`,
  `Matrix.generalizedEigenvaluesInc_le_of_posSemidef_sub`,
  `Matrix.PosSemidef.piKronecker_sub_piKronecker`, `Matrix.PosDef.piKronecker_and_sub_posSemidef`,
  `Matrix.IsPositiveSystem`, `Matrix.isUnit_and_inv_mulVec_bounds_of_isPositiveSystem`.
-/

public section
noncomputable section
open Set
open scoped ComplexOrder Finset InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### 1. Crawford Number and Definite Real Symmetric Matrix Pairs -/
section CrawfordAndDefinitePair
variable {n : Type*} [Fintype n]

private lemma star_dotProduct_map_ofReal_mulVec_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm)
    (z : n → ℂ) : star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z) =
      ((((fun i ↦ (z i).re) ⬝ᵥ (A *ᵥ fun i ↦ (z i).re)) +
        ((fun i ↦ (z i).im) ⬝ᵥ (A *ᵥ fun i ↦ (z i).im)) : ℝ) : ℂ) := by
  let u : n → ℝ := fun i ↦ (z i).re; let v : n → ℝ := fun i ↦ (z i).im
  have hsym : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  apply Complex.ext
  · simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, map_apply, Finset.mul_sum,
      ← mul_assoc, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have him : (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)).im = u ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (A *ᵥ u) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, map_apply, Finset.mul_sum,
        ← mul_assoc, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, u, v, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [him, hsym, sub_self, Complex.ofReal_im]

private lemma complex_quadForm_ne_zero_iff_re {A : Matrix n n ℝ} (hA : A.IsSymm) (z : n → ℂ) :
    star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z) ≠ 0 ↔
      RCLike.re (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)) ≠ 0 := by
  rw [star_dotProduct_map_ofReal_mulVec_of_isSymm hA z, RCLike.re_to_complex, Complex.ofReal_re,
    ne_eq, Complex.ofReal_eq_zero]

private lemma continuous_re_complex_quadForm (A : Matrix n n ℝ) : Continuous fun x :
    EuclideanSpace ℂ n ↦ RCLike.re (star x.ofLp ⬝ᵥ (A.map Complex.ofReal *ᵥ x.ofLp)) :=
  (show Continuous fun v : n → ℂ ↦ RCLike.re (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)) by
    fun_prop).comp (PiLp.continuous_ofLp 2 fun _ : n ↦ ℂ)

private lemma re_complex_quadForm_smul (A : Matrix n n ℝ) (c : ℝ) (x : n → ℂ) :
    RCLike.re (star ((c : ℂ) • x) ⬝ᵥ (A.map Complex.ofReal *ᵥ ((c : ℂ) • x))) =
      c ^ 2 * RCLike.re (star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x)) := by
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← sq]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma exists_mem_sphere_smul {x : n → ℂ} (hx : x ≠ 0) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1, ∃ r : ℝ, 0 < r ∧ x = (r : ℂ) • u.ofLp := by
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  let u : EuclideanSpace ℂ n := (‖y‖ : ℂ)⁻¹ • y
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ hy_pos.ne']
  exact ⟨u, hu, ‖y‖, hy_pos, (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hy_pos.ne') x).symm⟩

private lemma dotProduct_complexify_of_isSymm {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (x : n → ℂ) : star x ⬝ᵥ ((A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) *ᵥ x) =
      (((star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x)).re : ℝ) : ℂ) +
        Complex.I * (((star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x)).re : ℝ) : ℂ) := by
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    star_dotProduct_map_ofReal_mulVec_of_isSymm hA x,
    star_dotProduct_map_ofReal_mulVec_of_isSymm hB x, Complex.ofReal_re, Complex.ofReal_re]

/-- The unit-sphere Crawford number of `A, B : Matrix n n ℝ` (equal to `0` when `n` is empty). -/
def crawfordNumber (A B : Matrix n n ℝ) : ℝ := sInf ((fun x : EuclideanSpace ℂ n ↦
  Real.sqrt ((RCLike.re (star x.ofLp ⬝ᵥ (A.map Complex.ofReal *ᵥ x.ofLp))) ^ 2 +
    (RCLike.re (star x.ofLp ⬝ᵥ (B.map Complex.ofReal *ᵥ x.ofLp))) ^ 2)) '' Metric.sphere 0 1)

/-- Definitional expansion of `Matrix.crawfordNumber`. -/
theorem crawfordNumber_def (A B : Matrix n n ℝ) : crawfordNumber A B = sInf ((fun x :
    EuclideanSpace ℂ n ↦ Real.sqrt ((RCLike.re (star x.ofLp ⬝ᵥ (A.map Complex.ofReal *ᵥ x.ofLp))) ^
      2 + (RCLike.re (star x.ofLp ⬝ᵥ (B.map Complex.ofReal *ᵥ x.ofLp))) ^ 2)) ''
        Metric.sphere 0 1) := by rfl

@[simp] theorem crawfordNumber_of_isEmpty [IsEmpty n] (A B : Matrix n n ℝ) :
    crawfordNumber A B = 0 := by
  rw [crawfordNumber_def, show Metric.sphere (0 : EuclideanSpace ℂ n) 1 = ∅ by
    ext x; simp [Subsingleton.elim x 0]]; simp

/-- The Crawford number of any pair of real matrices is nonnegative. -/
theorem crawfordNumber_nonneg (A B : Matrix n n ℝ) : 0 ≤ crawfordNumber A B := by
  by_cases hn : Nonempty n
  · classical
    obtain ⟨i₀⟩ := hn; refine le_csInf ⟨_, EuclideanSpace.single i₀ (1 : ℂ), by simp, rfl⟩ ?_
    rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _
  · have : IsEmpty n := not_nonempty_iff.mp hn; simp

/-- The Crawford number is symmetric in its two matrix arguments. -/
theorem crawfordNumber_comm (A B : Matrix n n ℝ) : crawfordNumber A B = crawfordNumber B A := by
  simp only [crawfordNumber_def, add_comm]

/-- `(A, B)` is a definite symmetric pair if `A, B` are symmetric with no common complex zero. -/
def IsDefinitePair (A B : Matrix n n ℝ) : Prop := A.IsSymm ∧ B.IsSymm ∧ ∀ x : n → ℂ, x ≠ 0 →
  star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x) ≠ 0 ∨ star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x) ≠ 0

/-- Definitional expansion of `Matrix.IsDefinitePair`. -/
theorem isDefinitePair_def (A B : Matrix n n ℝ) : A.IsDefinitePair B = (A.IsSymm ∧ B.IsSymm ∧
    ∀ x : n → ℂ, x ≠ 0 → star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x) ≠ 0 ∨
      star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x) ≠ 0) := by rfl

@[simp, grind =] theorem isDefinitePair_iff {A B : Matrix n n ℝ} : A.IsDefinitePair B ↔
    A.IsSymm ∧ B.IsSymm ∧ ∀ x : n → ℂ, x ≠ 0 → star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x) ≠ 0 ∨
      star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x) ≠ 0 := by rfl

/-- Symmetry of `Matrix.IsDefinitePair`. -/
theorem IsDefinitePair.symm {A B : Matrix n n ℝ} (h : A.IsDefinitePair B) : B.IsDefinitePair A :=
  ⟨h.2.1, h.1, fun x hx ↦ (h.2.2 x hx).symm⟩

/-- **Crawford positivity characterization** on `[Nonempty n]`. -/
theorem isDefinitePair_iff_crawfordNumber_pos [Nonempty n] {A B : Matrix n n ℝ} :
    A.IsDefinitePair B ↔ A.IsSymm ∧ B.IsSymm ∧ 0 < crawfordNumber A B := by
  classical
  let f : EuclideanSpace ℂ n → ℝ := fun x ↦
    Real.sqrt ((RCLike.re (star x.ofLp ⬝ᵥ (A.map Complex.ofReal *ᵥ x.ofLp))) ^ 2 +
      (RCLike.re (star x.ofLp ⬝ᵥ (B.map Complex.ofReal *ᵥ x.ofLp))) ^ 2)
  have hf : Continuous f := Real.continuous_sqrt.comp <|
    ((continuous_re_complex_quadForm A).pow 2).add ((continuous_re_complex_quadForm B).pow 2)
  have hK : IsCompact (f '' Metric.sphere (0 : EuclideanSpace ℂ n) 1) :=
    (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).image hf
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
  have hs_ne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
    ⟨EuclideanSpace.single i₀ 1, by simp⟩
  refine ⟨fun ⟨hA, hB, hne⟩ ↦ ⟨hA, hB, ?_⟩, fun ⟨hA, hB, hpos⟩ ↦ ⟨hA, hB, fun x hx ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.sInf_mem (hs_ne.image f); rw [crawfordNumber_def, ← hmin]
    have hx₀_ne : x₀.ofLp ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hx₀; simp [WithLp.ofLp_injective 2 h0] at hx₀
    apply Real.sqrt_pos.mpr; rcases hne x₀.ofLp hx₀_ne with hAx | hBx
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero ((complex_quadForm_ne_zero_iff_re hA x₀.ofLp).mp hAx)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero ((complex_quadForm_ne_zero_iff_re hB x₀.ofLp).mp hBx))
  · obtain ⟨u, hu_mem, r, hr_pos, rfl⟩ := exists_mem_sphere_smul hx
    have hsq_pos := Real.sqrt_pos.mp
      (hpos.trans_le (csInf_le hK.bddBelow (Set.mem_image_of_mem f hu_mem)))
    have h_or : RCLike.re (star u.ofLp ⬝ᵥ (A.map Complex.ofReal *ᵥ u.ofLp)) ≠ 0 ∨
        RCLike.re (star u.ofLp ⬝ᵥ (B.map Complex.ofReal *ᵥ u.ofLp)) ≠ 0 := by
      by_contra hboth; push Not at hboth; simp [hboth.1, hboth.2] at hsq_pos
    rw [complex_quadForm_ne_zero_iff_re hA, complex_quadForm_ne_zero_iff_re hB,
      re_complex_quadForm_smul, re_complex_quadForm_smul]
    exact h_or.imp (mul_ne_zero (pow_ne_zero 2 hr_pos.ne')) (mul_ne_zero (pow_ne_zero 2 hr_pos.ne'))

/-- **Scaling sharpness**: the unnormalized nonzero infimum vanishes identically. -/
theorem iInf_ne_zero_jointQuadNorm_eq_zero [Nonempty n] (A B : Matrix n n ℝ) :
    (⨅ x : {x : n → ℂ // x ≠ 0}, Real.sqrt (((star x.1 ⬝ᵥ (A.map Complex.ofReal *ᵥ x.1)).re) ^ 2 +
      ((star x.1 ⬝ᵥ (B.map Complex.ofReal *ᵥ x.1)).re) ^ 2)) = 0 := by
  classical
  let g : {x : n → ℂ // x ≠ 0} → ℝ := fun x ↦
    Real.sqrt (((star x.1 ⬝ᵥ (A.map Complex.ofReal *ᵥ x.1)).re) ^ 2 +
      ((star x.1 ⬝ᵥ (B.map Complex.ofReal *ᵥ x.1)).re) ^ 2)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n); let e : n → ℂ := Pi.single i₀ 1
  have he : e ≠ 0 := fun h ↦ (one_ne_zero (α := ℂ)) (by simpa [e] using congrFun h i₀)
  have hne_sub : Nonempty {x : n → ℂ // x ≠ 0} := ⟨⟨e, he⟩⟩
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf fun _ ↦ Real.sqrt_nonneg _)
  rw [zero_add]; let C : ℝ := g ⟨e, he⟩; have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  let t : ℝ := min 1 (Real.sqrt (ε / (C + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have ht_ne : (t : ℂ) • e ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') he
  have hscale : g ⟨(t : ℂ) • e, ht_ne⟩ = t ^ 2 * C := by
    have hA_sc := re_complex_quadForm_smul A t e; have hB_sc := re_complex_quadForm_smul B t e
    simp only [RCLike.re_to_complex] at hA_sc hB_sc; dsimp only [g, C]
    rw [hA_sc, hB_sc, show (t ^ 2 * (star e ⬝ᵥ (A.map Complex.ofReal *ᵥ e)).re) ^ 2 +
        (t ^ 2 * (star e ⬝ᵥ (B.map Complex.ofReal *ᵥ e)).re) ^ 2 =
        (t ^ 2) ^ 2 * (((star e ⬝ᵥ (A.map Complex.ofReal *ᵥ e)).re) ^ 2 +
          ((star e ⬝ᵥ (B.map Complex.ofReal *ᵥ e)).re) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (t ^ 2)), Real.sqrt_sq (sq_nonneg t)]
  have ht_sq : t ^ 2 ≤ ε / (C + 1) :=
    (pow_le_pow_left₀ ht_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  have hbound : t ^ 2 * C ≤ ε := (mul_le_mul_of_nonneg_right ht_sq hC_nn).trans
    ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
      (div_mul_cancel₀ ε (by positivity)))
  exact (ciInf_le hbdd ⟨(t : ℂ) • e, ht_ne⟩).trans (hscale.trans_le hbound)
end CrawfordAndDefinitePair

/-! ### 2. Numerical Range Separation and Stewart–Sun Simultaneous Congruence -/
section StewartSun
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Characterization of `Matrix.IsDefinitePair` via `(0 : ℂ) ∉ W(A_ℂ + i B_ℂ)`. -/
theorem isDefinitePair_iff_zero_notMem_numericalRange {A B : Matrix n n ℝ} :
    A.IsDefinitePair B ↔ A.IsSymm ∧ B.IsSymm ∧
      (0 : ℂ) ∉ (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).numericalRange := by
  let M : Matrix n n ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
  refine ⟨fun ⟨hA, hB, hdef⟩ ↦ ⟨hA, hB, ?_⟩, fun ⟨hA, hB, h0⟩ ↦ ⟨hA, hB, fun x hx ↦ ?_⟩⟩
  · rw [mem_numericalRange_iff_exists_dotProduct]; rintro ⟨x, hx_norm, hx0⟩
    have hx_ne : x.ofLp ≠ 0 := fun h ↦ by simp [WithLp.ofLp_injective 2 h] at hx_norm
    rw [dotProduct_complexify_of_isSymm hA hB x.ofLp] at hx0
    rcases hdef x.ofLp hx_ne with hAx | hBx
    · exact ((complex_quadForm_ne_zero_iff_re hA x.ofLp).mp hAx)
        (by simpa using congrArg Complex.re hx0)
    · exact ((complex_quadForm_ne_zero_iff_re hB x.ofLp).mp hBx)
        (by simpa using congrArg Complex.im hx0)
  · obtain ⟨u, hu_mem, r, hr_pos, rfl⟩ := exists_mem_sphere_smul hx
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
    have hu_ne : star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≠ 0 := fun hz ↦
      h0 (mem_numericalRange_iff_exists_dotProduct.mpr ⟨u, hu_norm, hz⟩)
    rw [dotProduct_complexify_of_isSymm hA hB u.ofLp] at hu_ne
    have h_or : RCLike.re (star u.ofLp ⬝ᵥ (A.map Complex.ofReal *ᵥ u.ofLp)) ≠ 0 ∨
        RCLike.re (star u.ofLp ⬝ᵥ (B.map Complex.ofReal *ᵥ u.ofLp)) ≠ 0 := by
      by_contra hboth; push Not at hboth
      simp only [RCLike.re_to_complex] at hboth; exact hu_ne (by simp [hboth])
    rw [complex_quadForm_ne_zero_iff_re hA, complex_quadForm_ne_zero_iff_re hB,
      re_complex_quadForm_smul, re_complex_quadForm_smul]
    exact h_or.imp (mul_ne_zero (pow_ne_zero 2 hr_pos.ne'))
      (mul_ne_zero (pow_ne_zero 2 hr_pos.ne'))
end StewartSun

/-- **Positive-definite pencil combination** for `A.IsDefinitePair B`. -/
theorem IsDefinitePair.exists_smul_add_smul_posDef {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hAB : A.IsDefinitePair B) : ∃ c s : ℝ, (c, s) ≠ (0, 0) ∧ (c • A + s • B).PosDef := by
  classical
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · refine ⟨1, 0, by simp, ?_⟩; rw [one_smul, zero_smul, add_zero]
    exact PosDef.of_dotProduct_mulVec_pos hAB.1.isHermitian fun x hx ↦
      (hx (Subsingleton.elim x 0)).elim
  · obtain ⟨hA, hB, h0⟩ := isDefinitePair_iff_zero_notMem_numericalRange.mp hAB
    let M : Matrix n n ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
    obtain ⟨φ, u, hu0, hφM⟩ := geometric_hahn_banach_point_closed
      (convex_numericalRange M) (isCompact_numericalRange M).isClosed h0
    rw [map_zero] at hu0; let c : ℝ := φ 1; let s : ℝ := φ Complex.I
    have hφ_eval : ∀ z : ℂ, φ z = c * z.re + s * z.im := fun z ↦ by
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp [c, s]; ring
    obtain ⟨z₀, hz₀⟩ := (numericalRange_nonempty_iff (A := M)).mpr hNonempty
    have hz₀_pos : 0 < c * z₀.re + s * z₀.im := hu0.trans (hφ_eval z₀ ▸ hφM z₀ hz₀)
    have hcs_ne : (c, s) ≠ (0, 0) := fun hcs ↦ by
      rw [Prod.mk.injEq] at hcs; simp [hcs.1, hcs.2] at hz₀_pos
    refine ⟨c, s, hcs_ne, PosDef.of_dotProduct_mulVec_pos
      ((hA.smul c).add (hB.smul s)).isHermitian fun x hx ↦ ?_⟩
    let xC : n → ℂ := fun i ↦ (x i : ℂ)
    have hxC_ne : xC ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by
      simpa [xC] using congrArg Complex.re (congrFun h0 i)
    obtain ⟨w, hw_mem, r, hr_pos, hxC_eq⟩ := exists_mem_sphere_smul hxC_ne
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_mem
    let z : ℂ := star w.ofLp ⬝ᵥ (M *ᵥ w.ofLp)
    have hz_pos : 0 < c * z.re + s * z.im :=
      hu0.trans (hφ_eval z ▸ hφM z (mem_numericalRange_iff_exists_dotProduct.mpr ⟨w, hw_norm, rfl⟩))
    have hreal_quad : ∀ S : Matrix n n ℝ, S.IsSymm →
        RCLike.re (star xC ⬝ᵥ (S.map Complex.ofReal *ᵥ xC)) = x ⬝ᵥ (S *ᵥ x) := fun S hS ↦ by
      rw [star_dotProduct_map_ofReal_mulVec_of_isSymm hS xC]; simp [xC]
    have hA_sc : x ⬝ᵥ (A *ᵥ x) = r ^ 2 * z.re := by
      rw [← hreal_quad A hA, hxC_eq, re_complex_quadForm_smul]
      simp [z, M, dotProduct_complexify_of_isSymm hA hB]
    have hB_sc : x ⬝ᵥ (B *ᵥ x) = r ^ 2 * z.im := by
      rw [← hreal_quad B hB, hxC_eq, re_complex_quadForm_smul]
      simp [z, M, dotProduct_complexify_of_isSymm hA hB]
    rw [star_trivial, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hA_sc, hB_sc,
      show c * (r ^ 2 * z.re) + s * (r ^ 2 * z.im) = r ^ 2 * (c * z.re + s * z.im) by ring]
    exact mul_pos (sq_pos_of_pos hr_pos) hz_pos
section StewartSunDiag
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **Stewart–Sun simultaneous congruence diagonalization** of a definite symmetric pair. -/
theorem IsDefinitePair.exists_congruence_diagonal {A B : Matrix n n ℝ} (hAB : A.IsDefinitePair B) :
    ∃ (U : Matrix n n ℝ) (α β : n → ℝ), IsUnit U.det ∧
      Uᵀ * A * U = Matrix.diagonal α ∧ Uᵀ * B * U = Matrix.diagonal β ∧ ∀ i, α i ≠ 0 ∨ β i ≠ 0 := by
  obtain ⟨c, s, hcs, hP⟩ := hAB.exists_smul_add_smul_posDef
  let P : Matrix n n ℝ := c • A + s • B; let Q : Matrix n n ℝ := (-s) • A + c • B
  obtain ⟨U, μ, hU, hUP, hUQ⟩ := hP.exists_simultaneous_congruence_diag
    ((hAB.1.smul (-s)).add (hAB.2.1.smul c))
  let r : ℝ := c ^ 2 + s ^ 2
  have hr_pos : 0 < r := by
    by_contra hle; push Not at hle
    exact hcs (Prod.ext (by nlinarith [sq_nonneg c, sq_nonneg s])
      (by nlinarith [sq_nonneg c, sq_nonneg s]))
  have hA_rec : A = r⁻¹ • (c • P - s • Q) := by
    ext i j; simp only [P, Q, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    rw [show c * (c * A i j + s * B i j) - s * (-s * A i j + c * B i j) = r * A i j by
      dsimp [r]; ring, inv_mul_cancel_left₀ hr_pos.ne']
  have hB_rec : B = r⁻¹ • (s • P + c • Q) := by
    ext i j; simp only [P, Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [show s * (c * A i j + s * B i j) + c * (-s * A i j + c * B i j) = r * B i j by
      dsimp [r]; ring, inv_mul_cancel_left₀ hr_pos.ne']
  let α : n → ℝ := fun i ↦ r⁻¹ * (c - s * μ i); let β : n → ℝ := fun i ↦ r⁻¹ * (s + c * μ i)
  refine ⟨U, α, β, (isUnit_iff_isUnit_det U).mp hU, ?_, ?_, fun i ↦ ?_⟩
  · conv_lhs => rw [hA_rec]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hUP, hUQ]
    ext i j; by_cases hij : i = j <;> simp [hij, α]
  · conv_lhs => rw [hB_rec]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hUP, hUQ]
    ext i j; by_cases hij : i = j <;> simp [hij, β]
  · have hlin : c * α i + s * β i = 1 := by
      dsimp only [α, β]
      rw [show c * (r⁻¹ * (c - s * μ i)) + s * (r⁻¹ * (s + c * μ i)) = r⁻¹ * r by
        dsimp [r]; ring, inv_mul_cancel₀ hr_pos.ne']
    by_contra hboth; push Not at hboth; simp [hboth.1, hboth.2] at hlin
end StewartSunDiag

/-! ### 3. Symmetric Inertia Triples and Sylvester Generalized Eigenvalue Multiplicities -/
section InertiaTripleBasic
variable {n : Type*} [Fintype n]
/-- The Sylvester inertia triple `(posInertia, negInertia, nullity)` of a real symmetric matrix. -/
def IsSymm.inertiaTriple {A : Matrix n n ℝ} (hA : A.IsSymm) : ℕ × ℕ × ℕ :=
  (hA.isHermitian.posInertia, hA.isHermitian.negInertia, A.nullity)

/-- Definitional expansion of `Matrix.IsSymm.inertiaTriple`. -/
theorem IsSymm.inertiaTriple_def {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.inertiaTriple = (hA.isHermitian.posInertia, hA.isHermitian.negInertia, A.nullity) := by rfl

/-- `Matrix.IsSymm.inertiaTriple` depends only on the matrix, not on the symmetry proof. -/
theorem IsSymm.inertiaTriple_congr_eq {A B : Matrix n n ℝ} (h : A = B)
    (hA : A.IsSymm) (hB : B.IsSymm) : hA.inertiaTriple = hB.inertiaTriple := by subst h; rfl

/-- The three components of `hA.inertiaTriple` sum to `Fintype.card n`. -/
theorem IsSymm.inertiaTriple_sum {A : Matrix n n ℝ} (hA : A.IsSymm) :
    hA.inertiaTriple.1 + hA.inertiaTriple.2.1 + hA.inertiaTriple.2.2 = Fintype.card n :=
  hA.isHermitian.posInertia_add_negInertia_add_nullity
end InertiaTripleBasic

section InertiaAndGeneralizedMultiplicity
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **Sylvester congruence invariance of `inertiaTriple`** under `Uᵀ * A * U` (`IsUnit U.det`). -/
theorem IsSymm.inertiaTriple_transpose_mul_mul {A U : Matrix n n ℝ} (hU : IsUnit U.det)
    (hA : A.IsSymm) :
    ((isHermitian_transpose_mul_mul U hA.isHermitian).isSymm).inertiaTriple = hA.inertiaTriple := by
  let hUAU := (isHermitian_transpose_mul_mul U hA.isHermitian).isSymm
  have hUT : IsUnit Uᵀ.det := by simpa only [det_transpose] using hU
  have hneg : hUAU.isHermitian.negInertia = hA.isHermitian.negInertia :=
    hA.isHermitian.negInertia_transpose_mul_mul hU
  have hnull : (Uᵀ * A * U).nullity = A.nullity := nullity_congr hUT hU A
  have hsum1 := hUAU.isHermitian.posInertia_add_negInertia_add_nullity
  have hsum2 := hA.isHermitian.posInertia_add_negInertia_add_nullity
  rw [IsSymm.inertiaTriple_def, IsSymm.inertiaTriple_def]
  exact Prod.ext (by omega) (Prod.ext hneg hnull)

/-- Evaluation of `Matrix.IsSymm.inertiaTriple` on `Matrix.diagonal d`. -/
@[simp, grind =] theorem inertiaTriple_diagonal (d : n → ℝ) : (isSymm_diagonal d).inertiaTriple =
    (#{i : n | 0 < d i}, #{i : n | d i < 0}, #{i : n | d i = 0}) :=
  Prod.ext (IsHermitian.posInertia_diagonal (𝕜 := ℝ) (d := d))
    (Prod.ext (IsHermitian.negInertia_diagonal (𝕜 := ℝ) (d := d)) (nullity_diagonal d))
end InertiaAndGeneralizedMultiplicity

section KernelDefiniteness
variable {n : Type*} [Fintype n]
/-- **Real-to-complex kernel definiteness equivalence** for `A : Matrix n n ℝ` and symmetric `B`. -/
theorem forall_ker_dotProduct_ne_zero_iff_complex {A B : Matrix n n ℝ} (hB : B.IsSymm) :
    (∀ x : n → ℝ, x ≠ 0 → A *ᵥ x = 0 → x ⬝ᵥ (B *ᵥ x) ≠ 0) ↔
      (∀ z : n → ℂ, z ≠ 0 → A.map Complex.ofReal *ᵥ z = 0 →
        star z ⬝ᵥ (B.map Complex.ofReal *ᵥ z) ≠ 0) := by
  refine ⟨fun hker z hz hAz ↦ ?_, fun hkerC x hx hAx ↦ ?_⟩
  · let u : n → ℝ := fun i ↦ (z i).re; let v : n → ℝ := fun i ↦ (z i).im
    have hAu : A *ᵥ u = 0 := funext fun i ↦ by
      simpa [mulVec, dotProduct, u, Complex.re_sum] using congrArg Complex.re (congrFun hAz i)
    have hAv : A *ᵥ v = 0 := funext fun i ↦ by
      simpa [mulVec, dotProduct, v, Complex.im_sum] using congrArg Complex.im (congrFun hAz i)
    rw [star_dotProduct_map_ofReal_mulVec_of_isSymm hB z, ne_eq, Complex.ofReal_eq_zero]; intro hsum
    have huv_or : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hz <| funext fun i ↦ Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
    by_cases hu0 : u = 0
    · have hqu0 : u ⬝ᵥ (B *ᵥ u) = 0 := by simp [hu0]
      exact hker v (huv_or.resolve_left (not_not.mpr hu0)) hAv (by linarith)
    · by_cases hv0 : v = 0
      · have hqv0 : v ⬝ᵥ (B *ᵥ v) = 0 := by simp [hv0]
        exact hker u hu0 hAu (by linarith)
      · have hqu_ne : u ⬝ᵥ (B *ᵥ u) ≠ 0 := hker u hu0 hAu
        let w : ℝ → n → ℝ := fun t ↦ (1 - t) • u + t • v
        have hAw : ∀ t : ℝ, A *ᵥ w t = 0 := fun t ↦ by simp [w, mulVec_add, mulVec_smul, hAu, hAv]
        have hw_ne : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0 := fun t ht hw0 ↦ by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact hu0 (by simpa [w] using hw0)
          · rcases eq_or_lt_of_le ht.2 with rfl | ht1
            · exact hv0 (by simpa [w] using hw0)
            · let r : ℝ := -(1 - t) / t
              have hv_eq : v = r • u := funext fun i ↦ by
                have hi := congrFun hw0 i
                simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
                simp only [Pi.smul_apply, smul_eq_mul, r, div_mul_eq_mul_div]
                exact eq_div_of_mul_eq ht0.ne' (by linarith)
              have hqv_eq : v ⬝ᵥ (B *ᵥ v) = r ^ 2 * (u ⬝ᵥ (B *ᵥ u)) := by
                rw [hv_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
                ring
              exact hqu_ne (by nlinarith [sq_nonneg r])
        let q : ℝ → ℝ := fun t ↦ w t ⬝ᵥ (B *ᵥ w t)
        have hq_cont : Continuous q := by
          rw [show q = fun t : ℝ ↦ (1 - t) ^ 2 * (u ⬝ᵥ (B *ᵥ u)) +
              (1 - t) * t * (u ⬝ᵥ (B *ᵥ v) + v ⬝ᵥ (B *ᵥ u)) + t ^ 2 * (v ⬝ᵥ (B *ᵥ v)) from
            funext fun t ↦ by
              simp only [q, w, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
                smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring]
          fun_prop
        have hq0 : q 0 = u ⬝ᵥ (B *ᵥ u) := by simp [q, w]
        have hq1 : q 1 = v ⬝ᵥ (B *ᵥ v) := by simp [q, w]
        rcases lt_or_gt_of_ne hqu_ne with hqu_neg | hqu_pos
        · have hmem : (0 : ℝ) ∈ Icc (q 0) (q 1) := ⟨by linarith, by linarith⟩
          obtain ⟨t₀, ht₀, hqt₀⟩ := intermediate_value_Icc zero_le_one hq_cont.continuousOn hmem
          exact hker (w t₀) (hw_ne t₀ ht₀) (hAw t₀) hqt₀
        · have hmem : (0 : ℝ) ∈ Icc (q 1) (q 0) := ⟨by linarith, by linarith⟩
          obtain ⟨t₀, ht₀, hqt₀⟩ := intermediate_value_Icc' zero_le_one hq_cont.continuousOn hmem
          exact hker (w t₀) (hw_ne t₀ ht₀) (hAw t₀) hqt₀
  · let z : n → ℂ := fun i ↦ (x i : ℂ)
    have hz_ne : z ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by
      simpa [z] using congrArg Complex.re (congrFun h0 i)
    have hAz : A.map Complex.ofReal *ᵥ z = 0 := funext fun i ↦ by
      have hi := congrFun hAx i; simp only [mulVec, dotProduct, Pi.zero_apply] at hi
      simpa [z, mulVec, dotProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using
        congrArg Complex.ofReal hi
    have hBz := hkerC z hz_ne hAz; rw [star_dotProduct_map_ofReal_mulVec_of_isSymm hB z] at hBz
    exact fun hBx0 ↦ hBz (by simp [z, hBx0])

/-- **Semidefinite kernel-definiteness criterion** for `A.PosSemidef` and `B.IsSymm`. -/
theorem PosSemidef.isDefinitePair_of_ker {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.IsSymm)
    (hker : ∀ x : n → ℝ, x ≠ 0 → A *ᵥ x = 0 → x ⬝ᵥ (B *ᵥ x) ≠ 0) : A.IsDefinitePair B := by
  classical
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hkerC := (forall_ker_dotProduct_ne_zero_iff_complex (A := A) hB).mp hker
  refine ⟨hA_symm, hB, fun z hz ↦ ?_⟩
  by_cases hAz_quad : star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z) = 0
  · right; let u : n → ℝ := fun i ↦ (z i).re; let v : n → ℝ := fun i ↦ (z i).im
    rw [star_dotProduct_map_ofReal_mulVec_of_isSymm hA_symm z, Complex.ofReal_eq_zero] at hAz_quad
    have hu_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by simpa using hA.dotProduct_mulVec_nonneg u
    have hv_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.dotProduct_mulVec_nonneg v
    have hpsd_ker : ∀ y : n → ℝ, y ⬝ᵥ (A *ᵥ y) = 0 → A *ᵥ y = 0 := fun y hy ↦ by
      let S : Matrix n n ℝ := CFC.sqrt A
      have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
      have hS_tr : Sᵀ = S := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.isSymm.eq
      have hnorm : (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hS_tr, mulVec_mulVec, hS_sq, dotProduct_comm, hy]
      have hSy : S *ᵥ y = 0 := funext fun i ↦ mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg ((S *ᵥ y) j)).mp hnorm i
          (Finset.mem_univ i)
      rw [← hS_sq, ← mulVec_mulVec, hSy, mulVec_zero]
    have hAu : A *ᵥ u = 0 := hpsd_ker u (by linarith)
    have hAv : A *ᵥ v = 0 := hpsd_ker v (by linarith)
    exact hkerC z hz <| funext fun i ↦ Complex.ext
      (by simpa [mulVec, dotProduct, u, Complex.re_sum] using congrFun hAu i)
      (by simpa [mulVec, dotProduct, v, Complex.im_sum] using congrFun hAv i)
  · exact Or.inl hAz_quad

/-- If `A.PosDef` and `B.IsSymm`, then `(A, B)` is automatically a definite symmetric pair. -/
theorem PosDef.isDefinitePair_right {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm) :
    A.IsDefinitePair B := hA.posSemidef.isDefinitePair_of_ker hB fun _ hx hAx ↦
  (hx (hA.mulVec_injective (hAx.trans (mulVec_zero A).symm))).elim
end KernelDefiniteness

section SylvesterMultiplicity
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma inertia_counts_of_congruence_diagonal {M U : Matrix n n ℝ} {d : n → ℝ}
    (hM : M.IsSymm) (hU : IsUnit U.det) (hUMU : Uᵀ * M * U = Matrix.diagonal d) :
    #{i : n | 0 < d i} = hM.isHermitian.posInertia ∧
      #{i : n | d i < 0} = hM.isHermitian.negInertia ∧ #{i : n | d i = 0} = M.nullity := by
  have htrip := (IsSymm.inertiaTriple_congr_eq hUMU
    ((isHermitian_transpose_mul_mul U hM.isHermitian).isSymm) (isSymm_diagonal d)).symm.trans
      (hM.inertiaTriple_transpose_mul_mul hU)
  rw [inertiaTriple_diagonal, IsSymm.inertiaTriple_def] at htrip
  exact ⟨congrArg Prod.fst htrip, congrArg (Prod.fst ∘ Prod.snd) htrip,
    congrArg (Prod.snd ∘ Prod.snd) htrip⟩

/-- **Sylvester generalized eigenvalue multiplicity theorem** for `A.PosSemidef` and `B.IsSymm`. -/
theorem PosSemidef.exists_congruence_diagonal_multiplicity {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.IsSymm)
    (hker : ∀ x : n → ℝ, x ≠ 0 → A *ᵥ x = 0 → x ⬝ᵥ (B *ᵥ x) ≠ 0) :
    ∃ (U : Matrix n n ℝ) (α β : n → ℝ),
      (IsUnit U.det ∧ Uᵀ * A * U = Matrix.diagonal α ∧ Uᵀ * B * U = Matrix.diagonal β) ∧
      ((∀ i, 0 ≤ α i) ∧ ∀ i, α i ≠ 0 ∨ β i ≠ 0) ∧ #{i : n | β i ≠ 0 ∧ α i / β i = 0} = A.nullity ∧
      (#{i : n | 0 < β i} = hB.isHermitian.posInertia ∧ (∀ i, 0 < β i → 0 ≤ α i / β i) ∧
        hB.isHermitian.posInertia ≤ #{i : n | β i ≠ 0 ∧ 0 ≤ α i / β i}) ∧
      (#{i : n | β i < 0} = hB.isHermitian.negInertia ∧ (∀ i, β i < 0 → α i / β i ≤ 0) ∧
        hB.isHermitian.negInertia ≤ #{i : n | β i ≠ 0 ∧ α i / β i ≤ 0}) ∧
      #{i : n | β i = 0 ∧ 0 < α i} = B.nullity := by
  obtain ⟨U, α, β, hU_det, hUA, hUB, hne⟩ :=
    (hA.isDefinitePair_of_ker hB hker).exists_congruence_diagonal
  have hU : IsUnit U := (isUnit_iff_isUnit_det U).mpr hU_det
  have hα_nn : ∀ i, 0 ≤ α i := (posSemidef_iff_forall_nonneg_of_congruence_diag hU hUA).mp hA
  obtain ⟨-, -, hA_null⟩ := inertia_counts_of_congruence_diagonal hA.isHermitian.isSymm hU_det hUA
  obtain ⟨hB_pos, hB_neg, hB_null⟩ := inertia_counts_of_congruence_diagonal hB hU_det hUB
  have hp_div : ∀ i, 0 < β i → 0 ≤ α i / β i := fun i hβ ↦ div_nonneg (hα_nn i) hβ.le
  have hn_div : ∀ i, β i < 0 → α i / β i ≤ 0 := fun i hβ ↦
    div_nonpos_of_nonneg_of_nonpos (hα_nn i) hβ.le
  refine ⟨U, α, β, ⟨hU_det, hUA, hUB⟩, ⟨hα_nn, hne⟩, ?_, ⟨hB_pos, hp_div, ?_⟩,
    ⟨hB_neg, hn_div, ?_⟩, ?_⟩
  · rw [← hA_null]; refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    exact ⟨fun ⟨hβ, hdiv⟩ ↦ (div_eq_zero_iff.mp hdiv).resolve_right hβ,
      fun hα0 ↦ ⟨(hne i).resolve_left (not_not.mpr hα0), by simp [hα0]⟩⟩
  · rw [← hB_pos]; refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.ne', hp_div i hi.2⟩
  · rw [← hB_neg]; refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.ne, hn_div i hi.2⟩
  · rw [← hB_null]; refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    exact ⟨And.left, fun hβ0 ↦
      ⟨hβ0, lt_of_le_of_ne (hα_nn i) (Ne.symm ((hne i).resolve_right (not_not.mpr hβ0)))⟩⟩

/-- **Exact generalized eigenvalue multiplicities for `A.PosDef`** under `(U, α, β)`. -/
theorem PosDef.congruence_diagonal_multiplicity {A B U : Matrix n n ℝ} {α β : n → ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) (hU : IsUnit U.det) (hUA : Uᵀ * A * U = Matrix.diagonal α)
    (hUB : Uᵀ * B * U = Matrix.diagonal β) : (∀ i, 0 < α i) ∧
      #{i : n | β i ≠ 0 ∧ 0 < α i / β i} = hB.isHermitian.posInertia ∧
      #{i : n | β i ≠ 0 ∧ α i / β i < 0} = hB.isHermitian.negInertia ∧
      #{i : n | β i = 0 ∧ 0 < α i} = B.nullity := by
  have hα_pos : ∀ i, 0 < α i :=
    (posDef_iff_forall_pos_of_congruence_diag ((isUnit_iff_isUnit_det U).mpr hU) hUA).mp hA
  obtain ⟨hB_pos, hB_neg, hB_null⟩ := inertia_counts_of_congruence_diagonal hB hU hUB
  refine ⟨hα_pos, ?_, ?_, ?_⟩
  · rw [← hB_pos]; refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    exact ⟨fun ⟨_, hdiv⟩ ↦ (div_pos_iff_of_pos_left (hα_pos i)).mp hdiv,
      fun hβ ↦ ⟨hβ.ne', div_pos (hα_pos i) hβ⟩⟩
  · rw [← hB_neg]; refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    refine ⟨fun ⟨_, hdiv⟩ ↦ ?_, fun hβ ↦ ⟨hβ.ne, div_neg_of_pos_of_neg (hα_pos i) hβ⟩⟩
    by_contra hge; push Not at hge; linarith [div_nonneg (hα_pos i).le hge]
  · rw [← hB_null]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ ⟨And.left, fun hβ0 ↦ ⟨hβ0, hα_pos i⟩⟩)

/-- Existential congruence diagonalization and exact counts when `A.PosDef` and `B.IsSymm`. -/
theorem PosDef.exists_congruence_diagonal_multiplicity {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) : ∃ (U : Matrix n n ℝ) (α β : n → ℝ),
      IsUnit U.det ∧ Uᵀ * A * U = Matrix.diagonal α ∧ Uᵀ * B * U = Matrix.diagonal β ∧
      (∀ i, 0 < α i) ∧ #{i : n | β i ≠ 0 ∧ 0 < α i / β i} = hB.isHermitian.posInertia ∧
      #{i : n | β i ≠ 0 ∧ α i / β i < 0} = hB.isHermitian.negInertia ∧
      #{i : n | β i = 0 ∧ 0 < α i} = B.nullity := by
  obtain ⟨U, α, β, hU, hUA, hUB, -⟩ := (hA.isDefinitePair_right hB).exists_congruence_diagonal
  obtain ⟨hα, h1, h2, h3⟩ := hA.congruence_diagonal_multiplicity hB hU hUA hUB
  exact ⟨U, α, β, hU, hUA, hUB, hα, h1, h2, h3⟩

/-- **Exact generalized eigenvalue multiplicities in the positive-on-kernel semidefinite case**. -/
theorem PosSemidef.congruence_diagonal_multiplicity_of_ker_pos {A B U : Matrix n n ℝ}
    {α β : n → ℝ} (hA : A.PosSemidef) (hB : B.IsSymm)
    (hker_pos : ∀ x : n → ℝ, x ≠ 0 → A *ᵥ x = 0 → 0 < x ⬝ᵥ (B *ᵥ x)) (hU : IsUnit U.det)
    (hUA : Uᵀ * A * U = Matrix.diagonal α) (hUB : Uᵀ * B * U = Matrix.diagonal β) :
    #{i : n | β i ≠ 0 ∧ α i / β i < 0} = hB.isHermitian.negInertia ∧
      #{i : n | β i ≠ 0 ∧ 0 ≤ α i / β i} = hB.isHermitian.posInertia := by
  have hU_unit : IsUnit U := (isUnit_iff_isUnit_det U).mpr hU
  have hUT_unit : IsUnit Uᵀ := (isUnit_iff_isUnit_det Uᵀ).mpr (by simpa [det_transpose] using hU)
  have hα_nn : ∀ i, 0 ≤ α i := (posSemidef_iff_forall_nonneg_of_congruence_diag hU_unit hUA).mp hA
  have hβ_pos_of_α0 : ∀ i, α i = 0 → 0 < β i := fun i hα0 ↦ by
    let e : n → ℝ := Pi.single i 1; let v : n → ℝ := U *ᵥ e
    have he_ne : e ≠ 0 := fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [e] using congrFun h i)
    have hv_ne : v ≠ 0 := fun hv0 ↦
      he_ne (mulVec_injective_of_isUnit hU_unit (hv0.trans (mulVec_zero U).symm))
    have hUTAv : Uᵀ *ᵥ (A *ᵥ v) = 0 := by
      rw [show Uᵀ *ᵥ (A *ᵥ (U *ᵥ e)) = (Uᵀ * A * U) *ᵥ e by simp [Matrix.mul_assoc, mulVec_mulVec],
        hUA]; simp [e, hα0]
    have hAv : A *ᵥ v = 0 :=
      mulVec_injective_of_isUnit hUT_unit (hUTAv.trans (mulVec_zero Uᵀ).symm)
    have hvBv : v ⬝ᵥ (B *ᵥ v) = β i := by
      calc (U *ᵥ e) ⬝ᵥ (B *ᵥ (U *ᵥ e)) = e ⬝ᵥ ((Uᵀ * B * U) *ᵥ e) := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
              mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = β i := by rw [hUB]; simp [e]
    exact hvBv ▸ hker_pos v hv_ne hAv
  obtain ⟨hB_pos, hB_neg, -⟩ := inertia_counts_of_congruence_diagonal hB hU hUB; refine ⟨?_, ?_⟩
  · rw [← hB_neg]; refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    refine ⟨fun ⟨_, hdiv⟩ ↦ ?_, fun hβ ↦ ⟨hβ.ne, ?_⟩⟩
    · by_contra hge; push Not at hge; linarith [div_nonneg (hα_nn i) hge]
    · have hα_ne : α i ≠ 0 := fun h0 ↦ (hβ.trans (hβ_pos_of_α0 i h0)).false
      exact div_neg_of_pos_of_neg (lt_of_le_of_ne (hα_nn i) (Ne.symm hα_ne)) hβ
  · rw [← hB_pos]; refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    refine ⟨fun ⟨hβ_ne, hdiv⟩ ↦ ?_, fun hβ ↦ ⟨hβ.ne', div_nonneg (hα_nn i) hβ.le⟩⟩
    rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
    · have hα_ne : α i ≠ 0 := fun h0 ↦ (hβ_neg.trans (hβ_pos_of_α0 i h0)).false
      linarith [div_neg_of_pos_of_neg (lt_of_le_of_ne (hα_nn i) (Ne.symm hα_ne)) hβ_neg]
    · exact hβ_pos

/-- Existential congruence diagonalization and exact counts when `0 < x ⬝ᵥ B *ᵥ x` on `ker A \ {0}`.
-/
theorem PosSemidef.exists_congruence_diagonal_multiplicity_of_ker_pos {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.IsSymm)
    (hker_pos : ∀ x : n → ℝ, x ≠ 0 → A *ᵥ x = 0 → 0 < x ⬝ᵥ (B *ᵥ x)) :
    ∃ (U : Matrix n n ℝ) (α β : n → ℝ), IsUnit U.det ∧ Uᵀ * A * U = Matrix.diagonal α ∧
      Uᵀ * B * U = Matrix.diagonal β ∧ #{i : n | β i ≠ 0 ∧ α i / β i = 0} = A.nullity ∧
      #{i : n | β i ≠ 0 ∧ α i / β i < 0} = hB.isHermitian.negInertia ∧
      #{i : n | β i ≠ 0 ∧ 0 ≤ α i / β i} = hB.isHermitian.posInertia ∧
      #{i : n | β i = 0 ∧ 0 < α i} = B.nullity := by
  obtain ⟨U, α, β, ⟨hU, hUA, hUB⟩, -, hnullA, -, -, hnullB⟩ :=
    hA.exists_congruence_diagonal_multiplicity hB (fun x hx hAx ↦ (hker_pos x hx hAx).ne')
  obtain ⟨hneg, hpos⟩ := hA.congruence_diagonal_multiplicity_of_ker_pos hB hker_pos hU hUA hUB
  exact ⟨U, α, β, hU, hUA, hUB, hnullA, hneg, hpos, hnullB⟩
end SylvesterMultiplicity

/-! ### 4. Loewner Antitonicity of Generalized Eigenvalues & Multi-Factor Kronecker Dominance -/
section GeneralizedEigenvalues
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Ascending sorted generalized eigenvalues of `(K, M)`. -/
def generalizedEigenvaluesInc (K M : Matrix n n ℝ) (hK : K.IsHermitian) :
    Fin (Fintype.card n) → ℝ := (isHermitian_pencilNormalized hK M 1).eigenvaluesInc

/-- Definitional expansion of `Matrix.generalizedEigenvaluesInc`. -/
theorem generalizedEigenvaluesInc_def (K M : Matrix n n ℝ) (hK : K.IsHermitian) :
    generalizedEigenvaluesInc K M hK = (isHermitian_pencilNormalized hK M 1).eigenvaluesInc := by
  rfl

/-- Descending sorted generalized eigenvalues of `(K, M)`. -/
def generalizedEigenvalues (K M : Matrix n n ℝ) (hK : K.IsHermitian) : Fin (Fintype.card n) → ℝ :=
  (isHermitian_pencilNormalized hK M 1).eigenvalues₀

/-- Definitional expansion of `Matrix.generalizedEigenvalues`. -/
theorem generalizedEigenvalues_def (K M : Matrix n n ℝ) (hK : K.IsHermitian) :
    generalizedEigenvalues K M hK = (isHermitian_pencilNormalized hK M 1).eigenvalues₀ := by rfl

/-- `Matrix.generalizedEigenvaluesInc K M hK` is monotone (nondecreasing). -/
theorem generalizedEigenvaluesInc_mono (K M : Matrix n n ℝ) (hK : K.IsHermitian) :
    Monotone (generalizedEigenvaluesInc K M hK) :=
  (isHermitian_pencilNormalized hK M 1).eigenvaluesInc_mono

/-- `Matrix.generalizedEigenvalues K M hK` is antitone (nonincreasing). -/
theorem generalizedEigenvalues_antitone (K M : Matrix n n ℝ) (hK : K.IsHermitian) :
    Antitone (generalizedEigenvalues K M hK) :=
  (isHermitian_pencilNormalized hK M 1).eigenvalues₀_antitone

@[simp, grind =] theorem generalizedEigenvaluesInc_rev_eq (K M : Matrix n n ℝ) (hK : K.IsHermitian)
    (k : Fin (Fintype.card n)) : generalizedEigenvaluesInc K M hK k.rev =
      generalizedEigenvalues K M hK k := by
  rw [generalizedEigenvaluesInc_def, generalizedEigenvalues_def,
    IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]

/-- **Congruence invariance of `generalizedEigenvaluesInc`** under `Cᵀ * K * C`, `Cᵀ * M * C`. -/
theorem generalizedEigenvaluesInc_transpose_mul_mul_of_isUnit_det {K M C : Matrix n n ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) (hC : IsUnit C.det) :
    generalizedEigenvaluesInc (Cᵀ * K * C) (Cᵀ * M * C) (isHermitian_transpose_mul_mul C hK) =
      generalizedEigenvaluesInc K M hK := by
  have hinj : Function.Injective (1 : Matrix n n ℝ).mulVec := fun _ _ h ↦ by
    rwa [one_mulVec, one_mulVec] at h
  have hnorm_eq : pencilNormalized (Cᵀ * K * C) (Cᵀ * M * C) 1 =
      pencilNormalized K M ((1 : Matrix n n ℝ) * C) := by
    simp only [pencilNormalized_def, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [generalizedEigenvaluesInc_def, generalizedEigenvaluesInc_def,
    IsHermitian.eigenvaluesInc_congr hnorm_eq _ (isHermitian_pencilNormalized hK M (1 * C))]
  exact eigenvaluesInc_pencilNormalized_mul_of_isUnit_det hK hM hinj hC

/-- **Congruence invariance of `generalizedEigenvalues`** under `Cᵀ * K * C`, `Cᵀ * M * C`. -/
theorem generalizedEigenvalues_transpose_mul_mul_of_isUnit_det {K M C : Matrix n n ℝ}
    (hK : K.IsHermitian) (hM : M.PosDef) (hC : IsUnit C.det) :
    generalizedEigenvalues (Cᵀ * K * C) (Cᵀ * M * C) (isHermitian_transpose_mul_mul C hK) =
      generalizedEigenvalues K M hK := by
  ext k; rw [← generalizedEigenvaluesInc_rev_eq, ← generalizedEigenvaluesInc_rev_eq,
    generalizedEigenvaluesInc_transpose_mul_mul_of_isUnit_det hK hM hC]

private lemma eigenvalues₀_pencilNormalized_eq_sqrt_mul_inv {K N : Matrix n n ℝ}
    (hK : K.PosSemidef) (hN : N.PosDef) (hSNS : (CFC.sqrt K * N⁻¹ * CFC.sqrt K).IsHermitian) :
    (isHermitian_pencilNormalized hK.isHermitian N 1).eigenvalues₀ = hSNS.eigenvalues₀ := by
  let S : Matrix n n ℝ := CFC.sqrt K; let Q : Matrix n n ℝ := CFC.sqrt N; let R := Q⁻¹
  have hQ_det : IsUnit Q.det := hN.posDef_cfcSqrt.2
  have hQ_sq : Q * Q = N := CFC.sqrt_mul_sqrt_self N hN.posSemidef.nonneg
  have hS_sq : S * S = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hN_inv : N⁻¹ = R * R := inv_eq_left_inv <| by
    rw [← hQ_sq, show (R * R) * (Q * Q) = Q⁻¹ * (Q⁻¹ * Q) * Q by simp [R, Matrix.mul_assoc],
      nonsing_inv_mul Q hQ_det, Matrix.mul_one, nonsing_inv_mul Q hQ_det]
  have hpencil : pencilNormalized K N (1 : Matrix n n ℝ) = (R * S) * (S * R) := by
    simp only [pencilNormalized_def, transpose_one, Matrix.one_mul, Matrix.mul_one, ← hS_sq, R, Q,
      Matrix.mul_assoc]
  have hchar : (pencilNormalized K N (1 : Matrix n n ℝ)).charpoly = (S * N⁻¹ * S).charpoly := by
    rw [hpencil, hN_inv, show S * (R * R) * S = (S * R) * (R * S) by simp [Matrix.mul_assoc]]
    exact charpoly_mul_comm (R * S) (S * R)
  exact List.ofFn_injective <| by
    rw [← (isHermitian_pencilNormalized hK.isHermitian N 1).sort_roots_charpoly_eq_eigenvalues₀,
      ← hSNS.sort_roots_charpoly_eq_eigenvalues₀, hchar]

/-- **Denominator Loewner antitonicity (`generalizedEigenvalues`)**. -/
theorem generalizedEigenvalues_le_of_posSemidef_sub {K M M_hat : Matrix n n ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) (hdiff : (M_hat - M).PosSemidef) :
    M_hat.PosDef ∧ ∀ k : Fin (Fintype.card n),
      generalizedEigenvalues K M_hat hK.isHermitian k ≤
        generalizedEigenvalues K M hK.isHermitian k := by
  have hM_hat : M_hat.PosDef := by simpa only [add_sub_cancel] using hM.add_posSemidef hdiff
  refine ⟨hM_hat, fun k ↦ ?_⟩; let S : Matrix n n ℝ := CFC.sqrt K
  have hS_herm : S.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg K)).isHermitian
  have hSMS : (S * M⁻¹ * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS_herm.eq, hM.isHermitian.inv.eq,
      Matrix.mul_assoc]
  have hSMhatS : (S * M_hat⁻¹ * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS_herm.eq, hM_hat.isHermitian.inv.eq,
      Matrix.mul_assoc]
  rw [generalizedEigenvalues_def, generalizedEigenvalues_def,
    eigenvalues₀_pencilNormalized_eq_sqrt_mul_inv hK hM_hat hSMhatS,
    eigenvalues₀_pencilNormalized_eq_sqrt_mul_inv hK hM hSMS]
  have hconj_psd : (S * M⁻¹ * S - S * M_hat⁻¹ * S).PosSemidef := by
    rw [show S * M⁻¹ * S - S * M_hat⁻¹ * S = Sᴴ * (M⁻¹ - M_hat⁻¹) * S by
      rw [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul]]
    exact (Matrix.le_iff.mp (hM.inv_le_inv (Matrix.le_iff.mpr hdiff))).conjTranspose_mul_mul_same S
  refine LinearMap.IsSymmetric.eigenvalue_mono (isSymmetric_toEuclideanLin_iff.mpr hSMhatS)
    (isSymmetric_toEuclideanLin_iff.mpr hSMS) finrank_euclideanSpace (fun x ↦ ?_) k
  have hnn : 0 ≤ ⟪(S * M⁻¹ * S - S * M_hat⁻¹ * S).toEuclideanLin x, x⟫_ℝ := by
    rw [show ⟪(S * M⁻¹ * S - S * M_hat⁻¹ * S).toEuclideanLin x, x⟫_ℝ = star x.ofLp ⬝ᵥ
      ((S * M⁻¹ * S - S * M_hat⁻¹ * S) *ᵥ x.ofLp) by simp [PiLp.inner_apply, toLpLin_apply,
        dotProduct, Matrix.mul_assoc, sub_mulVec]]
    exact hconj_psd.dotProduct_mulVec_nonneg x.ofLp
  rw [map_sub, LinearMap.sub_apply, inner_sub_left] at hnn; simp only [RCLike.re_to_real]; linarith

/-- **Denominator Loewner antitonicity (`generalizedEigenvaluesInc`)**. -/
theorem generalizedEigenvaluesInc_le_of_posSemidef_sub {K M M_hat : Matrix n n ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) (hdiff : (M_hat - M).PosSemidef) :
    M_hat.PosDef ∧ ∀ k : Fin (Fintype.card n),
      generalizedEigenvaluesInc K M_hat hK.isHermitian k ≤
        generalizedEigenvaluesInc K M hK.isHermitian k :=
  let ⟨hM_hat, hle⟩ := generalizedEigenvalues_le_of_posSemidef_sub hK hM hdiff
  ⟨hM_hat, fun k ↦ by simpa only [← generalizedEigenvaluesInc_rev_eq, Fin.rev_rev] using hle k.rev⟩
end GeneralizedEigenvalues
section PiKroneckerLoewner
/-- Transpose of a multi-factor Kronecker product over a commutative monoid. -/
theorem piKronecker_transpose_of_commMonoid {ι R : Type*} {α : ι → Type*} [Fintype ι]
    [CommMonoid R] (M : ∀ r, Matrix (α r) (α r) R) :
    (piKronecker M)ᵀ = piKronecker fun r ↦ (M r)ᵀ := by ext σ τ; simp [piKronecker_apply]

/-- Multi-factor Kronecker product of symmetric matrices is symmetric. -/
theorem IsSymm.piKronecker_of_commMonoid {ι R : Type*} {α : ι → Type*} [Fintype ι] [CommMonoid R]
    {M : ∀ r, Matrix (α r) (α r) R} (hM : ∀ r, (M r).IsSymm) : (Matrix.piKronecker M).IsSymm := by
  rw [IsSymm, piKronecker_transpose_of_commMonoid]; congr 1; funext r; exact (hM r).eq

/-- **Multi-factor Kronecker Loewner dominance**. -/
theorem PosSemidef.piKronecker_sub_piKronecker {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι]
    [RCLike 𝕜] [∀ r, Finite (α r)] {M M_hat : ∀ r, Matrix (α r) (α r) 𝕜}
    (hM : ∀ r, (M r).PosSemidef) (hdiff : ∀ r, (M_hat r - M r).PosSemidef) :
    (Matrix.piKronecker M_hat).PosSemidef ∧
      (Matrix.piKronecker M_hat - Matrix.piKronecker M).PosSemidef := by
  classical
  have hM_hat : ∀ r, (M_hat r).PosSemidef := fun r ↦ by
    simpa only [sub_add_cancel] using (hdiff r).add (hM r)
  refine ⟨PosSemidef.piKronecker hM_hat, ?_⟩
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have hE : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    rw [(congrArg Matrix.piKronecker (funext fun r ↦ hE.elim r)).trans piKronecker_one,
      (congrArg Matrix.piKronecker (funext fun r ↦ hE.elim r)).trans piKronecker_one, sub_self]
    exact PosSemidef.zero
  | succ m ih =>
    obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    rw [← posSemidef_sitePerm_iff r₀, sitePerm_sub, sitePerm_piKronecker, sitePerm_piKronecker]
    let A := Matrix.piKronecker fun j : {j : ι // j ≠ r₀} ↦ M j.1
    let A_hat := Matrix.piKronecker fun j : {j : ι // j ≠ r₀} ↦ M_hat j.1
    have hA_diff : (A_hat - A).PosSemidef := ih (fun j ↦ hM j.1) (fun j ↦ hdiff j.1)
      (fun j ↦ hM_hat j.1) (by rw [Fintype.card_subtype_compl, hn]; simp)
    rw [show A_hat ⊗ₖ M_hat r₀ - A ⊗ₖ M r₀ = (A_hat - A) ⊗ₖ M_hat r₀ + A ⊗ₖ (M_hat r₀ - M r₀) by
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring]
    exact (hA_diff.kronecker (hM_hat r₀)).add
      ((PosSemidef.piKronecker fun j ↦ hM j.1).kronecker (hdiff r₀))

/-- **Multi-factor Kronecker `PosDef` and Loewner dominance**. -/
theorem PosDef.piKronecker_and_sub_posSemidef {ι 𝕜 : Type*} {α : ι → Type*} [Fintype ι]
    [RCLike 𝕜] [∀ r, Finite (α r)] {M M_hat : ∀ r, Matrix (α r) (α r) 𝕜}
    (hM : ∀ r, (M r).PosDef) (hdiff : ∀ r, (M_hat r - M r).PosSemidef) :
    (Matrix.piKronecker M).PosDef ∧ (Matrix.piKronecker M_hat).PosDef ∧
      (Matrix.piKronecker M_hat - Matrix.piKronecker M).PosSemidef :=
  ⟨PosDef.piKronecker hM,
    PosDef.piKronecker fun r ↦ by simpa only [add_sub_cancel] using (hM r).add_posSemidef (hdiff r),
    (PosSemidef.piKronecker_sub_piKronecker (fun r ↦ (hM r).posSemidef) hdiff).2⟩

/-- `Fin d`-indexed real specialization of `Matrix.PosDef.piKronecker_and_sub_posSemidef`. -/
theorem piKronecker_posDef_and_sub_posSemidef_fin {d : ℕ} {ι : Fin d → Type*}
    [∀ r, Finite (ι r)] {M M_hat : ∀ r : Fin d, Matrix (ι r) (ι r) ℝ}
    (hM : ∀ r, (M r).PosDef) (hdiff : ∀ r, (M_hat r - M r).PosSemidef) :
    (Matrix.piKronecker M).PosDef ∧ (Matrix.piKronecker M_hat).PosDef ∧
      (Matrix.piKronecker M_hat - Matrix.piKronecker M).PosSemidef :=
  PosDef.piKronecker_and_sub_posSemidef hM hdiff

/-- **Generalized eigenvalue monotonicity for multi-factor Kronecker mass matrices**. -/
theorem generalizedEigenvaluesInc_piKronecker_le {ι : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ r, Fintype (α r)] [∀ r, DecidableEq (α r)]
    {K : Matrix (∀ r, α r) (∀ r, α r) ℝ} {M M_hat : ∀ r, Matrix (α r) (α r) ℝ}
    (hK : K.PosSemidef) (hM : ∀ r, (M r).PosDef) (hdiff : ∀ r, (M_hat r - M r).PosSemidef)
    (k : Fin (Fintype.card (∀ r, α r))) :
    generalizedEigenvaluesInc K (Matrix.piKronecker M_hat) hK.isHermitian k ≤
      generalizedEigenvaluesInc K (Matrix.piKronecker M) hK.isHermitian k := by
  obtain ⟨hM_pi, -, hdiff_pi⟩ := PosDef.piKronecker_and_sub_posSemidef hM hdiff
  exact (generalizedEigenvaluesInc_le_of_posSemidef_sub hK hM_pi hdiff_pi).2 k
end PiKroneckerLoewner

/-! ### 5. Kaykobad–Voet Positive Linear Systems -/
section PositiveLinearSystem
/-- `(A, b)` is a positive linear system if `0 ≤ A i j`, `0 < A i i`, and `0 < b i`. -/
def IsPositiveSystem {n : Type*} (A : Matrix n n ℝ) (b : n → ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < A i i) ∧ (∀ i, 0 < b i)

/-- Definitional expansion of `Matrix.IsPositiveSystem`. -/
theorem isPositiveSystem_def {n : Type*} (A : Matrix n n ℝ) (b : n → ℝ) :
    A.IsPositiveSystem b = ((∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < A i i) ∧ (∀ i, 0 < b i)) := by rfl

@[simp, grind =] theorem isPositiveSystem_iff {n : Type*} {A : Matrix n n ℝ} {b : n → ℝ} :
    A.IsPositiveSystem b ↔ (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < A i i) ∧ (∀ i, 0 < b i) := by rfl

/-- **Kaykobad–Voet positive linear system theorem**. -/
theorem isUnit_and_inv_mulVec_bounds_of_isPositiveSystem {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {b : n → ℝ} (hpos : A.IsPositiveSystem b)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, (A i j / A j j) * b j < b i) :
    IsUnit A.det ∧ IsUnit A ∧ ∀ i, 0 < (A⁻¹ *ᵥ b) i ∧ (A⁻¹ *ᵥ b) i ≤ b i / A i i := by
  obtain ⟨hA_nn, hA_diag, hb_pos⟩ := hpos; let d : n → ℝ := fun j ↦ b j / A j j
  have hd_pos : ∀ j, 0 < d j := fun j ↦ div_pos (hb_pos j) (hA_diag j)
  let C : Matrix n n ℝ := A * Matrix.diagonal d
  have hC_apply : ∀ i j, C i j = (A i j / A j j) * b j := fun i j ↦ by
    simp [C, mul_diagonal, d]; ring
  have hC_nn : ∀ i j, 0 ≤ C i j := fun i j ↦ by
    rw [hC_apply]; exact mul_nonneg (div_nonneg (hA_nn i j) (hA_diag j).le) (hb_pos j).le
  have hC_diag : ∀ i, C i i = b i := fun i ↦ by rw [hC_apply, div_self (hA_diag i).ne', one_mul]
  have hC_dom : C.IsStrictlyRowDiagDominant := isStrictlyRowDiagDominant_iff.mpr fun i ↦ by
    rw [offDiagRowSum_def, hC_diag i, Real.norm_of_nonneg (hb_pos i).le]
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_of_nonneg (hC_nn i j), hC_apply]).trans_lt (hdom i)
  have hA_det : IsUnit A.det := isUnit_of_mul_isUnit_left
    (det_mul A (Matrix.diagonal d) ▸ (isUnit_iff_isUnit_det C).mp hC_dom.isUnit)
  refine ⟨hA_det, (isUnit_iff_isUnit_det A).mpr hA_det, ?_⟩
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · exact fun i ↦ hEmpty.elim i
  · let x : n → ℝ := A⁻¹ *ᵥ b; let y : n → ℝ := fun j ↦ x j / d j
    have hAx : A *ᵥ x = b := by simp only [x, mulVec_mulVec, mul_nonsing_inv A hA_det, one_mulVec]
    have hx_eq : x = Matrix.diagonal d *ᵥ y := funext fun j ↦ by
      simp [y, mulVec_diagonal, mul_div_cancel₀ _ (hd_pos j).ne']
    have hCy : C *ᵥ y = b := (mulVec_mulVec y A _).symm.trans (hx_eq ▸ hAx)
    have hrow : ∀ i, b i * y i + ∑ j ∈ Finset.univ.erase i, C i j * y j = b i := fun i ↦ by
      have hi : ∑ j : n, C i j * y j = b i := congrFun hCy i
      rwa [← Finset.add_sum_erase Finset.univ (fun j ↦ C i j * y j) (Finset.mem_univ i),
        hC_diag i] at hi
    obtain ⟨i_min, -, hy_min⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
    obtain ⟨i_max, -, hy_max⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
    have hy_max_pos : 0 < y i_max := by
      by_contra hle; push Not at hle
      have hs0 : ∑ j ∈ Finset.univ.erase i_max, C i_max j * y j ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hC_nn i_max j)
          ((hy_max j (Finset.mem_univ j)).trans hle)
      linarith [hb_pos i_max, hrow i_max, mul_nonpos_of_nonneg_of_nonpos (hb_pos i_max).le hle]
    have hy_min_pos : 0 < y i_min := by
      by_contra hle; push Not at hle
      let s_max := ∑ j ∈ Finset.univ.erase i_max, C i_max j
      let s_min := ∑ j ∈ Finset.univ.erase i_min, C i_min j
      have hs_max_lt : s_max < b i_max := by simpa only [s_max, hC_apply] using hdom i_max
      have hs_min_lt : s_min < b i_min := by simpa only [s_min, hC_apply] using hdom i_min
      have hsum_max_ge : s_max * y i_min ≤ ∑ j ∈ Finset.univ.erase i_max, C i_max j * y j := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hy_min j (Finset.mem_univ j)) (hC_nn i_max j)
      have hupper : b i_max * (y i_max + y i_min) ≤ b i_max := by
        linarith [hrow i_max, show b i_max * y i_min ≤ s_max * y i_min by nlinarith]
      have hsum_min_le : ∑ j ∈ Finset.univ.erase i_min, C i_min j * y j ≤ s_min * y i_max := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hy_max j (Finset.mem_univ j)) (hC_nn i_min j)
      have hlower : b i_min < b i_min * (y i_min + y i_max) := by
        linarith [hrow i_min, mul_lt_mul_of_pos_right hs_min_lt hy_max_pos]
      nlinarith [hb_pos i_max, hupper, hb_pos i_min, hlower]
    have hx_pos_all : ∀ j, 0 < x j := fun j ↦ by
      have hj : x j = d j * y j := by simpa [mulVec_diagonal] using congrFun hx_eq j
      rw [hj]; exact mul_pos (hd_pos j) (hy_min_pos.trans_le (hy_min j (Finset.mem_univ j)))
    refine fun i ↦ ⟨hx_pos_all i, (le_div_iff₀' (hA_diag i)).mpr ?_⟩
    have hAx_row : A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j = b i := by
      have hi : ∑ j : n, A i j * x j = b i := congrFun hAx i
      rwa [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)] at hi
    have hoff_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, A i j * x j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA_nn i j) (hx_pos_all j).le
    linarith
end PositiveLinearSystem
/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` -/
section Witnesses
private lemma card_filter_fin_two_zero {P : Fin 2 → Prop} [DecidablePred P] (h0 : P 0)
    (h1 : ¬ P 1) : #{i : Fin 2 | P i} = 1 := by
  rw [show Finset.filter P Finset.univ = {0} by ext i; fin_cases i <;> simp [h0, h1]]; rfl

private lemma card_filter_fin_two_one {P : Fin 2 → Prop} [DecidablePred P] (h0 : ¬ P 0)
    (h1 : P 1) : #{i : Fin 2 | P i} = 1 := by
  rw [show Finset.filter P Finset.univ = {1} by ext i; fin_cases i <;> simp [h0, h1]]; rfl

private lemma card_filter_fin_two_none {P : Fin 2 → Prop} [DecidablePred P] (h0 : ¬ P 0)
    (h1 : ¬ P 1) : #{i : Fin 2 | P i} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; fin_cases i <;> assumption

/-- **Non-vacuity witness on `Fin 2`**: singular PSD `diagonal ![0, 1]` & `diagonal ![1, -1]`. -/
theorem definitePair_psd_indefinite_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let α : Fin 2 → ℝ := ![0, 1]; let β : Fin 2 → ℝ := ![1, -1]
    A.PosSemidef ∧ A.det = 0 ∧ A.nullity = 1 ∧ (isSymm_diagonal β).inertiaTriple = (1, 1, 0) ∧
      (∀ x : Fin 2 → ℝ, x ≠ 0 → A *ᵥ x = 0 → 0 < x ⬝ᵥ (B *ᵥ x)) ∧
      A.IsDefinitePair B ∧ 0 < crawfordNumber A B ∧
      #{i : Fin 2 | β i ≠ 0 ∧ α i / β i = 0} = 1 ∧ #{i : Fin 2 | β i ≠ 0 ∧ α i / β i < 0} = 1 ∧
      #{i : Fin 2 | β i ≠ 0 ∧ 0 ≤ α i / β i} = 1 ∧ #{i : Fin 2 | β i = 0 ∧ 0 < α i} = 0 := by
  intro A B α β
  have hA_psd : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [α]
  have hA_det : A.det = 0 := by simp [A, det_diagonal, Fin.prod_univ_two]
  have hA_null : A.nullity = 1 :=
    (nullity_diagonal α).trans (card_filter_fin_two_zero (by norm_num [α]) (by norm_num [α]))
  have hB_trip : (isSymm_diagonal β).inertiaTriple = (1, 1, 0) := by
    rw [inertiaTriple_diagonal, card_filter_fin_two_zero (by norm_num [β]) (by norm_num [β]),
      card_filter_fin_two_one (by norm_num [β]) (by norm_num [β]),
      card_filter_fin_two_none (by norm_num [β]) (by norm_num [β])]
  have hker : ∀ x : Fin 2 → ℝ, x ≠ 0 → A *ᵥ x = 0 → 0 < x ⬝ᵥ (B *ᵥ x) := fun x hx hAx ↦ by
    have hx1 : x 1 = 0 := by simpa [A, mulVec_diagonal] using congrFun hAx 1
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by fin_cases i <;> assumption
    rw [show x ⬝ᵥ (B *ᵥ x) = (x 0) ^ 2 by
      simp [B, mulVec_diagonal, dotProduct, Fin.sum_univ_two, hx1, sq]]; exact sq_pos_of_ne_zero hx0
  have hAB : A.IsDefinitePair B :=
    hA_psd.isDefinitePair_of_ker (isSymm_diagonal β) fun x hx hAx ↦ (hker x hx hAx).ne'
  exact ⟨hA_psd, hA_det, hA_null, hB_trip, hker, hAB,
    (isDefinitePair_iff_crawfordNumber_pos.mp hAB).2.2,
    card_filter_fin_two_zero (by norm_num [α, β]) (by norm_num [α, β]),
    card_filter_fin_two_one (by norm_num [α, β]) (by norm_num [α, β]),
    card_filter_fin_two_zero (by norm_num [α, β]) (by norm_num [α, β]),
    card_filter_fin_two_none (by norm_num [α, β]) (by norm_num [α, β])⟩

/-- **Sharpness counterexample on `Fin 2`** without `IsDefinitePair` or diagonalization. -/
theorem real_definite_not_isDefinitePair_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    A.IsSymm ∧ B.IsSymm ∧
      (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x)) ^ 2 + (x ⬝ᵥ (B *ᵥ x)) ^ 2) ∧
      ¬ A.IsDefinitePair B ∧ crawfordNumber A B = 0 ∧
      ¬ ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2 → ℝ),
        IsUnit U.det ∧ Uᵀ * A * U = Matrix.diagonal α ∧ Uᵀ * B * U = Matrix.diagonal β := by
  intro A B
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hreal_def : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x)) ^ 2 + (x ⬝ᵥ (B *ᵥ x)) ^ 2 :=
    fun x hx ↦ by
      rw [show (x ⬝ᵥ (A *ᵥ x)) ^ 2 + (x ⬝ᵥ (B *ᵥ x)) ^ 2 = ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 by
        simp [A, B, mulVec, dotProduct, Fin.sum_univ_two]; ring]
      refine sq_pos_of_ne_zero fun h0 ↦ hx <| funext fun i ↦ ?_
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      fin_cases i <;> assumption
  have hnot_def : ¬ A.IsDefinitePair B := by
    rw [isDefinitePair_iff]; rintro ⟨-, -, hdef⟩; let z : Fin 2 → ℂ := ![1, Complex.I]
    have hz_ne : z ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa [z] using congrFun h0 0)
    exact (hdef z hz_ne).elim (fun h ↦ h (by simp [A, z, mulVec, dotProduct, Fin.sum_univ_two]))
      (fun h ↦ h (by simp [B, z, mulVec, dotProduct, Fin.sum_univ_two]))
  have hcraw0 : crawfordNumber A B = 0 := le_antisymm
    (by by_contra hlt; push Not at hlt
        exact hnot_def (isDefinitePair_iff_crawfordNumber_pos.mpr ⟨hA_symm, hB_symm, hlt⟩))
    (crawfordNumber_nonneg A B)
  refine ⟨hA_symm, hB_symm, hreal_def, hnot_def, hcraw0, ?_⟩; rintro ⟨U, α, β, hU_det, hUA, hUB⟩
  have hUT_det : IsUnit Uᵀ.det := by simpa only [det_transpose] using hU_det
  have hB_sq : B * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_det : IsUnit B.det := by rw [show B.det = -1 by simp [B, det_fin_two]]; norm_num
  have hUB_det : IsUnit (Matrix.diagonal β).det := by
    rw [← hUB, det_mul, det_mul]; exact (hUT_det.mul hB_det).mul hU_det
  have hβ_ne : ∀ i, β i ≠ 0 := fun i ↦ by
    rw [det_diagonal, Fin.prod_univ_two, IsUnit.mul_iff, isUnit_iff_ne_zero,
      isUnit_iff_ne_zero] at hUB_det; fin_cases i; exacts [hUB_det.1, hUB_det.2]
  have hdiag_inv : (Matrix.diagonal β)⁻¹ = Matrix.diagonal (fun i ↦ (β i)⁻¹) := inv_eq_left_inv <|
    by rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
       · subst hij; simp [Matrix.one_apply_eq, inv_mul_cancel₀ (hβ_ne i)]
       · simp [hij, Matrix.one_apply_ne hij]
  let D : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.diagonal β)⁻¹ * Matrix.diagonal α
  have hD_diag : D = Matrix.diagonal (fun i ↦ (β i)⁻¹ * α i) := by
    rw [show D = (Matrix.diagonal β)⁻¹ * Matrix.diagonal α from rfl, hdiag_inv,
      diagonal_mul_diagonal]
  have hsim : U⁻¹ * (B * A) * U = D := by
    calc U⁻¹ * (B * A) * U = U⁻¹ * B⁻¹ * ((Uᵀ)⁻¹ * Uᵀ) * A * U := by
            rw [nonsing_inv_mul Uᵀ hUT_det, Matrix.mul_one, inv_eq_left_inv hB_sq]
            simp only [Matrix.mul_assoc]
      _ = (Uᵀ * B * U)⁻¹ * (Uᵀ * A * U) := by
            rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
      _ = D := by rw [hUB, hUA]
  have hBA_sq : (B * A) * (B * A) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hD_sq : D * D = -1 := by
    calc D * D = (U⁻¹ * (B * A) * U) * (U⁻¹ * (B * A) * U) := by rw [hsim]
      _ = U⁻¹ * ((B * A) * (U * U⁻¹) * (B * A)) * U := by simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (-1) * U := by rw [mul_nonsing_inv U hU_det, Matrix.mul_one, hBA_sq]
      _ = -1 := by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, nonsing_inv_mul U hU_det]
  have h00 := congrFun (congrFun hD_sq 0) 0; rw [hD_diag, diagonal_mul_diagonal] at h00
  simp only [diagonal_apply_eq, Matrix.neg_apply, Matrix.one_apply_eq] at h00
  nlinarith [sq_nonneg ((β 0)⁻¹ * α 0)]

/-- **Positive linear system witnesses on `Fin 2`** (`b = ![2, 2]` vs `b' = ![1, 3]`). -/
theorem isPositiveSystem_fin_two_witnesses :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let b : Fin 2 → ℝ := ![2, 2]; let b' : Fin 2 → ℝ := ![1, 3]
    (A.IsPositiveSystem b ∧ (∀ i, ∑ j ∈ Finset.univ.erase i, (A i j / A j j) * b j < b i) ∧
      A⁻¹ *ᵥ b = ![2 / 3, 2 / 3] ∧ ∀ i, 0 < (A⁻¹ *ᵥ b) i ∧ (A⁻¹ *ᵥ b) i ≤ b i / A i i) ∧
    (A.IsPositiveSystem b' ∧ IsUnit A.det ∧
      ¬ (∀ i, ∑ j ∈ Finset.univ.erase i, (A i j / A j j) * b' j < b' i) ∧
      (A⁻¹ *ᵥ b') 0 = -1 / 3 ∧ (A⁻¹ *ᵥ b') 0 < 0 ∧
      (A⁻¹ *ᵥ b') 1 = 5 / 3 ∧ b' 1 / A 1 1 < (A⁻¹ *ᵥ b') 1) := by
  intro A b b'
  have hpos_b : A.IsPositiveSystem b :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A],
      fun i ↦ by fin_cases i <;> norm_num [A], fun i ↦ by fin_cases i <;> norm_num [b]⟩
  have hdom_b : ∀ i, ∑ j ∈ Finset.univ.erase i, (A i j / A j j) * b j < b i := fun i ↦ by
    fin_cases i <;> norm_num [A, b, Finset.univ_fin2]
  obtain ⟨hA_det, -, hbounds_b⟩ := isUnit_and_inv_mulVec_bounds_of_isPositiveSystem hpos_b hdom_b
  have hsol_b : A⁻¹ *ᵥ b = ![2 / 3, 2 / 3] := by
    rw [← show A *ᵥ (![2 / 3, 2 / 3] : Fin 2 → ℝ) = b by
      ext i; fin_cases i <;> norm_num [A, b, mulVec, dotProduct, Fin.sum_univ_two],
      mulVec_mulVec, nonsing_inv_mul A hA_det, one_mulVec]
  have hpos_b' : A.IsPositiveSystem b' :=
    ⟨hpos_b.1, hpos_b.2.1, fun i ↦ by fin_cases i <;> norm_num [b']⟩
  have hnot_dom : ¬ (∀ i, ∑ j ∈ Finset.univ.erase i, (A i j / A j j) * b' j < b' i) := fun h ↦ by
    have h0 := h 0; norm_num [A, b', Finset.univ_fin2] at h0
  have hsol_b' : A⁻¹ *ᵥ b' = ![-1 / 3, 5 / 3] := by
    rw [← show A *ᵥ (![-1 / 3, 5 / 3] : Fin 2 → ℝ) = b' by
      ext i; fin_cases i <;> norm_num [A, b', mulVec, dotProduct, Fin.sum_univ_two],
      mulVec_mulVec, nonsing_inv_mul A hA_det, one_mulVec]
  exact ⟨⟨hpos_b, hdom_b, hsol_b, hbounds_b⟩, ⟨hpos_b', hA_det, hnot_dom,
    by simp [hsol_b'], by norm_num [hsol_b'], by simp [hsol_b'], by norm_num [hsol_b', A, b']⟩⟩
end Witnesses
end Matrix
