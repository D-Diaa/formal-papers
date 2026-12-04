module

public import PaperLib.Probability.RandomMatrix.HolomorphicPerturbation
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Canonical Product-Space Coordinate Model and Truncated Wigner Ensembles

Unified `Fin N × Fin N → ℝ` coordinate representation for both real symmetric (`β = 1`) and
complex Hermitian (`β = 2`) Wigner ensembles, entrywise truncation and recentering with
quantitative moment-perturbation and eigenvalue coupling bounds, product-measure pushforwards,
coordinate update measure preservation, and `IsSubgaussianWignerMatrix` verification for hybrid
and single-entry-zeroed ensembles.

## Main declarations

* `ProbabilityTheory.elemMatrix`, `ProbabilityTheory.matrixOfCoords`,
  `ProbabilityTheory.coordsOfMatrix`: canonical Hermitian coordinate basis on `Fin N × Fin N → ℝ`
  with exact round-trip `matrixOfCoords_coordsOfMatrix` and operator-norm perturbation bound
  `l2_opNorm_matrixOfCoords_sub_le`.
* `ProbabilityTheory.truncRecenter`: entrywise truncation to `[-τ, τ]` and recentering, with
  `hasSubgaussianMGF_truncRecenter`, `integral_abs_pow_truncRecenter_le`,
  `integral_abs_sub_truncRecenter_le`, `abs_integral_sq_truncRecenter_sub_le`,
  `abs_integral_cube_truncRecenter_sub_le`, and `abs_integral_pow_four_truncRecenter_sub_le`.
* `ProbabilityTheory.abs_sub_le_of_euclidPartialDeriv`,
  `ProbabilityTheory.abs_integral_microscopic_sub_trunc_le`: mean-value Lipschitz bound from
  `C^5` partial derivatives and eigenvalue coupling error between `H` and its truncated model.
* `ProbabilityTheory.map_truncCoords_eq_pi_of_indepFun_re_im`,
  `ProbabilityTheory.map_truncCoords_eq_pi`, `ProbabilityTheory.measurePreserving_update_pi`,
  `ProbabilityTheory.isSubgaussianWignerMatrix_matrixOfCoords_pi`: product-measure canonical
  realization, single-coordinate update Fubini transport, and sub-Gaussian Wigner verification.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Unified `Fin N × Fin N` Hermitian coordinate basis -/

section ElementaryCoords

/-- Canonical elementary Hermitian basis indexed by `p : Fin N × Fin N`:
for `p.1 ≤ p.2` this is the real symmetric basis matrix `Matrix.symmElementary p.1 p.2`,
and for `p.2 < p.1` this is the imaginary Hermitian basis matrix
`Matrix.skewHermitianElementary p.2 p.1`. -/
def elemMatrix {N : ℕ} (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if p.1 ≤ p.2 then Matrix.symmElementary p.1 p.2
  else Matrix.skewHermitianElementary p.2 p.1

@[simp, grind =]
theorem elemMatrix_of_le {N : ℕ} {p : Fin N × Fin N} (h : p.1 ≤ p.2) :
    elemMatrix p = Matrix.symmElementary p.1 p.2 := by
  simp [elemMatrix, h]

@[simp, grind =]
theorem elemMatrix_of_gt {N : ℕ} {p : Fin N × Fin N} (h : p.2 < p.1) :
    elemMatrix p = Matrix.skewHermitianElementary p.2 p.1 := by
  simp [elemMatrix, not_le.mpr h]

theorem isHermitian_elemMatrix {N : ℕ} (p : Fin N × Fin N) : (elemMatrix p).IsHermitian := by
  by_cases h : p.1 ≤ p.2
  · rw [elemMatrix_of_le h]; exact Matrix.isHermitian_symmElementary p.1 p.2
  · rw [elemMatrix_of_gt (lt_of_not_ge h)]
    exact Matrix.isHermitian_skewHermitianElementary p.2 p.1

theorem elemMatrix_mem_elementary {N : ℕ} (p : Fin N × Fin N) :
    (∃ a b : Fin N, elemMatrix p = Matrix.symmElementary a b) ∨
      (∃ a b : Fin N, elemMatrix p = Matrix.skewHermitianElementary a b) := by
  by_cases h : p.1 ≤ p.2
  · exact Or.inl ⟨p.1, p.2, elemMatrix_of_le h⟩
  · exact Or.inr ⟨p.2, p.1, elemMatrix_of_gt (lt_of_not_ge h)⟩

section OpNormElem
open scoped Matrix.Norms.L2Operator

theorem l2_opNorm_elemMatrix_le_one {N : ℕ} (p : Fin N × Fin N) : ‖elemMatrix p‖ ≤ 1 := by
  rcases elemMatrix_mem_elementary p with ⟨a, b, h⟩ | ⟨a, b, h⟩
  · rw [h]; exact Matrix.l2_opNorm_symmElementary_le_one a b
  · rw [h]; exact Matrix.l2_opNorm_skewHermitianElementary_le_one a b

end OpNormElem

/-- Reconstruct a Hermitian `N × N` complex matrix from real coordinates `x : Fin N × Fin N → ℝ`. -/
def matrixOfCoords {N : ℕ} (x : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ p : Fin N × Fin N, (x p : ℂ) • elemMatrix p

@[simp]
theorem matrixOfCoords_zero {N : ℕ} :
    matrixOfCoords (0 : Fin N × Fin N → ℝ) = 0 := by
  simp [matrixOfCoords]

private lemma elemMatrix_apply_self {N : ℕ} (p : Fin N × Fin N) (i : Fin N) :
    elemMatrix p i i = if p = (i, i) then 1 else 0 := by
  by_cases hle : p.1 ≤ p.2
  · rw [elemMatrix_of_le hle]
    by_cases heq : p.1 = p.2
    · rw [Matrix.symmElementary_def]
      simp only [heq, ↓reduceIte, Matrix.single_apply]
      by_cases hp : p = (i, i)
      · subst hp; simp
      · have hne : p.2 ≠ i := fun h1 ↦ hp (Prod.ext (heq.trans h1) h1)
        simp [hp, hne]
    · rw [Matrix.symmElementary_of_ne heq, Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply]
      have hne1 : ¬ (p.1 = i ∧ p.2 = i) := fun ⟨h1, h2⟩ ↦ heq (h1.trans h2.symm)
      have hne2 : ¬ (p.2 = i ∧ p.1 = i) := fun ⟨h1, h2⟩ ↦ heq (h2.trans h1.symm)
      have hp : p ≠ (i, i) := fun h ↦ heq (by rw [h])
      simp [hne1, hne2, hp]
  · have hlt : p.2 < p.1 := lt_of_not_ge hle
    rw [elemMatrix_of_gt hlt, Matrix.skewHermitianElementary_of_ne hlt.ne, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    have hne1 : ¬ (p.2 = i ∧ p.1 = i) := fun ⟨h1, h2⟩ ↦ hlt.ne (h1.trans h2.symm)
    have hne2 : ¬ (p.1 = i ∧ p.2 = i) := fun ⟨h1, h2⟩ ↦ hlt.ne (h2.trans h1.symm)
    have hp : p ≠ (i, i) := fun h ↦ hlt.ne (by rw [h])
    simp [hne1, hne2, hp]

private lemma elemMatrix_apply_of_lt {N : ℕ} (p : Fin N × Fin N) {i j : Fin N} (hij : i < j) :
    elemMatrix p i j =
      if p = (i, j) then (1 : ℂ) else if p = (j, i) then Complex.I else 0 := by
  by_cases hle : p.1 ≤ p.2
  · rw [elemMatrix_of_le hle]
    have hne_ji : p ≠ (j, i) := fun h ↦ by rw [h] at hle; exact not_le.mpr hij hle
    by_cases heq : p.1 = p.2
    · rw [Matrix.symmElementary_def]
      simp only [heq, ↓reduceIte, Matrix.single_apply]
      have hne_ij : p ≠ (i, j) := fun h ↦ hij.ne (by rw [h] at heq; exact heq)
      have h1 : ¬ (p.2 = i ∧ p.2 = j) := fun ⟨a, b⟩ ↦ hij.ne (a.symm.trans b)
      simp [hne_ij, hne_ji, h1]
    · rw [Matrix.symmElementary_of_ne heq, Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply]
      have hne2 : ¬ (p.2 = i ∧ p.1 = j) := fun ⟨h2, h1⟩ ↦ by
        rw [h1, h2] at hle; exact not_le.mpr hij hle
      by_cases hp : p = (i, j)
      · subst hp; simp [hne2]
      · have hne1 : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
        simp [hp, hne_ji, hne1, hne2]
  · have hlt : p.2 < p.1 := lt_of_not_ge hle
    have hne_ij : p ≠ (i, j) := fun h ↦ by rw [h] at hlt; exact not_lt.mpr hij.le hlt
    rw [elemMatrix_of_gt hlt, Matrix.skewHermitianElementary_of_ne hlt.ne, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    have hne2 : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ by
      rw [h1, h2] at hlt; exact not_lt.mpr hij.le hlt
    by_cases hp : p = (j, i)
    · subst hp; simp [hne_ij, hne2]
    · have hne1 : ¬ (p.2 = i ∧ p.1 = j) := fun ⟨h2, h1⟩ ↦ hp (Prod.ext h1 h2)
      simp [hp, hne_ij, hne1, hne2]

private lemma elemMatrix_apply_of_gt {N : ℕ} (p : Fin N × Fin N) {i j : Fin N} (hji : j < i) :
    elemMatrix p i j =
      if p = (j, i) then (1 : ℂ) else if p = (i, j) then -Complex.I else 0 := by
  have hh := isHermitian_elemMatrix p
  have hstar : elemMatrix p i j = star (elemMatrix p j i) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hh i) j).symm
  rw [hstar, elemMatrix_apply_of_lt p hji]
  split_ifs <;> simp

theorem matrixOfCoords_apply_self {N : ℕ} (x : Fin N × Fin N → ℝ) (i : Fin N) :
    matrixOfCoords x i i = (x (i, i) : ℂ) := by
  simp only [matrixOfCoords, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    elemMatrix_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem matrixOfCoords_apply_of_lt {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N} (hij : i < j) :
    matrixOfCoords x i j = (x (i, j) : ℂ) + (x (j, i) : ℂ) * Complex.I := by
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij.ne (congr_arg Prod.fst h)
  simp only [matrixOfCoords, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    elemMatrix_apply_of_lt _ hij]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (j, i)⟩)]
  have hrest : ∑ p ∈ (Finset.univ.erase (i, j)).erase (j, i),
      (x p : ℂ) * (if p = (i, j) then (1 : ℂ) else if p = (j, i) then Complex.I else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp1 : p ≠ (j, i) := (Finset.mem_erase.mp hp).1
    have hp2 : p ≠ (i, j) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    simp [hp1, hp2]
  rw [hrest]
  simp only [↓reduceIte, mul_one, hne.symm, add_zero]

theorem matrixOfCoords_apply_of_gt {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N} (hji : j < i) :
    matrixOfCoords x i j = (x (j, i) : ℂ) - (x (i, j) : ℂ) * Complex.I := by
  have hne : (j, i) ≠ (i, j) := fun h ↦ hji.ne (congr_arg Prod.fst h)
  simp only [matrixOfCoords, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    elemMatrix_apply_of_gt _ hji]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j, i)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (i, j)⟩)]
  have hrest : ∑ p ∈ (Finset.univ.erase (j, i)).erase (i, j),
      (x p : ℂ) * (if p = (j, i) then (1 : ℂ) else if p = (i, j) then -Complex.I else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp1 : p ≠ (i, j) := (Finset.mem_erase.mp hp).1
    have hp2 : p ≠ (j, i) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    simp [hp1, hp2]
  rw [hrest]
  simp only [↓reduceIte, mul_one, hne.symm, add_zero, mul_neg, sub_eq_add_neg]

theorem matrixOfCoords_apply_re_of_le {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i ≤ j) : (matrixOfCoords x i j).re = x (i, j) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [matrixOfCoords_apply_self]
  · simp [matrixOfCoords_apply_of_lt x hlt]

theorem matrixOfCoords_apply_im_of_le {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i ≤ j) :
    (matrixOfCoords x i j).im = if i = j then 0 else x (j, i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [matrixOfCoords_apply_self]
  · simp [matrixOfCoords_apply_of_lt x hlt, hlt.ne]

theorem norm_sq_matrixOfCoords_of_lt {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i < j) :
    ‖matrixOfCoords x i j‖ ^ 2 = x (i, j) ^ 2 + x (j, i) ^ 2 := by
  rw [matrixOfCoords_apply_of_lt x hij, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

theorem norm_sq_matrixOfCoords_of_gt {N : ℕ} (x : Fin N × Fin N → ℝ) {i j : Fin N}
    (hji : j < i) :
    ‖matrixOfCoords x i j‖ ^ 2 = x (j, i) ^ 2 + x (i, j) ^ 2 := by
  rw [matrixOfCoords_apply_of_gt x hji, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

theorem isHermitian_matrixOfCoords {N : ℕ} (x : Fin N × Fin N → ℝ) :
    (matrixOfCoords x).IsHermitian := by
  rw [matrixOfCoords, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitian_elemMatrix p).eq]

theorem measurable_matrixOfCoords_apply {N : ℕ} (i j : Fin N) :
    Measurable fun x : Fin N × Fin N → ℝ ↦ matrixOfCoords x i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp_rw [matrixOfCoords_apply_of_lt _ hlt]
    exact (Complex.measurable_ofReal.comp (measurable_pi_apply (i, j))).add
      ((Complex.measurable_ofReal.comp (measurable_pi_apply (j, i))).mul_const _)
  · simp_rw [matrixOfCoords_apply_self]
    exact Complex.measurable_ofReal.comp (measurable_pi_apply (i, i))
  · simp_rw [matrixOfCoords_apply_of_gt _ hgt]
    exact (Complex.measurable_ofReal.comp (measurable_pi_apply (j, i))).sub
      ((Complex.measurable_ofReal.comp (measurable_pi_apply (i, j))).mul_const _)

theorem matrixOfCoords_update_of_eq_zero {N : ℕ} {x : Fin N × Fin N → ℝ} {p : Fin N × Fin N}
    (hx : x p = 0) (t : ℝ) :
    matrixOfCoords (Function.update x p t) = matrixOfCoords x + (t : ℂ) • elemMatrix p := by
  simp only [matrixOfCoords]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hrest : ∑ q ∈ Finset.univ.erase p, ((Function.update x p t q : ℝ) : ℂ) • elemMatrix q =
      ∑ q ∈ Finset.univ.erase p, (x q : ℂ) • elemMatrix q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [Function.update_self, hrest, hx, Complex.ofReal_zero, zero_smul, zero_add, add_comm]

section OpNormDiff
open scoped Matrix.Norms.L2Operator

theorem l2_opNorm_matrixOfCoords_sub_le {N : ℕ} (x y : Fin N × Fin N → ℝ) :
    ‖matrixOfCoords x - matrixOfCoords y‖ ≤ ∑ p : Fin N × Fin N, |x p - y p| := by
  have hsub : matrixOfCoords x - matrixOfCoords y =
      ∑ p : Fin N × Fin N, ((x p - y p : ℝ) : ℂ) • elemMatrix p := by
    simp only [matrixOfCoords, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← sub_smul, Complex.ofReal_sub]
  rw [hsub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (l2_opNorm_elemMatrix_le_one p)

end OpNormDiff

/-- Extract canonical real coordinates `Fin N × Fin N → ℝ` from a complex matrix:
`(A p.1 p.2).re` for `p.1 ≤ p.2` and `(A p.2 p.1).im` for `p.2 < p.1`. -/
def coordsOfMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : ℝ :=
  if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.2 p.1).im

@[simp, grind =]
theorem coordsOfMatrix_of_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {p : Fin N × Fin N}
    (h : p.1 ≤ p.2) : coordsOfMatrix A p = (A p.1 p.2).re := by
  simp [coordsOfMatrix, h]

@[simp, grind =]
theorem coordsOfMatrix_of_gt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {p : Fin N × Fin N}
    (h : p.2 < p.1) : coordsOfMatrix A p = (A p.2 p.1).im := by
  simp [coordsOfMatrix, not_le.mpr h]

theorem matrixOfCoords_coordsOfMatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) : matrixOfCoords (coordsOfMatrix A) = A := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [matrixOfCoords_apply_of_lt _ hlt, coordsOfMatrix_of_le _ hlt.le,
      coordsOfMatrix_of_gt _ hlt, Complex.re_add_im]
  · rw [matrixOfCoords_apply_self, coordsOfMatrix_of_le _ le_rfl]
    have him : (A i i).im = 0 := by
      have hconj : star (A i i) = A i i := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) i
      have h := congr_arg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    exact Complex.ext (by simp) (by simp [him])
  · rw [matrixOfCoords_apply_of_gt _ hgt, coordsOfMatrix_of_le _ hgt.le,
      coordsOfMatrix_of_gt _ hgt]
    have hconj : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) j
    rw [← hconj]
    exact Complex.ext (by simp) (by simp)

theorem coordsOfMatrix_matrixOfCoords {N : ℕ} (x : Fin N × Fin N → ℝ) :
    coordsOfMatrix (matrixOfCoords x) = x := by
  ext p
  rcases p with ⟨i, j⟩
  by_cases h : i ≤ j
  · rw [coordsOfMatrix_of_le _ h, matrixOfCoords_apply_re_of_le x h]
  · have hlt : j < i := lt_of_not_ge h
    rw [coordsOfMatrix_of_gt _ hlt, matrixOfCoords_apply_im_of_le x hlt.le]
    simp [hlt.ne]

theorem measurable_coordsOfMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (p : Fin N × Fin N) : Measurable fun ω ↦ coordsOfMatrix (H ω) p := by
  by_cases h : p.1 ≤ p.2
  · simp_rw [coordsOfMatrix_of_le _ h]
    exact Complex.measurable_re.comp (hH p.1 p.2)
  · simp_rw [coordsOfMatrix_of_gt _ (lt_of_not_ge h)]
    exact Complex.measurable_im.comp (hH p.2 p.1)

end ElementaryCoords

/-! ### Entrywise truncation, recentering, sub-Gaussianity, and moment perturbation -/

section Truncation

/-- Truncate a real random variable `X` to `{ω | |X ω| ≤ τ}` and recenter to zero mean under
`P`. -/
def truncRecenter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (τ : ℝ) : Ω → ℝ :=
  fun ω ↦ Set.indicator {ω' | |X ω'| ≤ τ} X ω -
    ∫ ω', Set.indicator {ω'' | |X ω''| ≤ τ} X ω' ∂P

@[simp]
theorem truncRecenter_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℝ) :
    truncRecenter P (fun _ ↦ (0 : ℝ)) τ = fun _ ↦ 0 := by
  ext ω
  by_cases h : (0 : ℝ) ≤ τ <;> simp [truncRecenter, h]

theorem measurable_truncRecenter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → ℝ}
    (hX : Measurable X) (τ : ℝ) : Measurable (truncRecenter P X τ) :=
  (hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX) measurable_const)).sub_const _

private lemma abs_indicator_le {Ω : Type*} (X : Ω → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ω : Ω) :
    |Set.indicator {ω' | |X ω'| ≤ τ} X ω| ≤ τ := by
  by_cases h : |X ω| ≤ τ
  · simp [Set.indicator, h]
  · simpa [Set.indicator, h] using hτ

private lemma abs_indicator_le_abs {Ω : Type*} (X : Ω → ℝ) (τ : ℝ) (ω : Ω) :
    |Set.indicator {ω' | |X ω'| ≤ τ} X ω| ≤ |X ω| := by
  by_cases h : |X ω| ≤ τ <;> simp [Set.indicator, h]

private lemma integrable_indicator_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (Set.indicator {ω' | |X ω'| ≤ τ} X) P := by
  refine Integrable.of_bound
    (hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX)
      measurable_const)).aestronglyMeasurable τ (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_indicator_le X hτ ω

theorem abs_truncRecenter_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (ω : Ω) :
    |truncRecenter P X τ ω| ≤ 2 * τ := by
  have h1 : |Set.indicator {ω' | |X ω'| ≤ τ} X ω| ≤ τ := abs_indicator_le X hτ ω
  have h2 : |∫ ω', Set.indicator {ω'' | |X ω''| ≤ τ} X ω' ∂P| ≤ τ := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := τ) (.of_forall fun ω' ↦ by
      rw [Real.norm_eq_abs]; exact abs_indicator_le X hτ ω')).trans_eq (by simp)
  dsimp only [truncRecenter]
  have htri := abs_sub (Set.indicator {ω' | |X ω'| ≤ τ} X ω)
    (∫ ω', Set.indicator {ω'' | |X ω''| ≤ τ} X ω' ∂P)
  linarith

theorem integral_truncRecenter_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ ω, truncRecenter P X τ ω ∂P = 0 := by
  simp only [truncRecenter]
  rw [integral_sub (integrable_indicator_trunc hX hτ) (integrable_const _), integral_const]
  simp

theorem hasSubgaussianMGF_truncRecenter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasSubgaussianMGF (truncRecenter P X τ) (NNReal.mk τ hτ ^ 2) P := by
  have hm : AEMeasurable (Set.indicator {ω' | |X ω'| ≤ τ} X) P :=
    (hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX)
      measurable_const)).aemeasurable
  have hb : ∀ᵐ ω ∂P, Set.indicator {ω' | |X ω'| ≤ τ} X ω ∈ Set.Icc (-τ) τ :=
    .of_forall fun ω ↦ abs_le.mp (abs_indicator_le X hτ ω)
  have hsub := hasSubgaussianMGF_of_mem_Icc hm hb
  have hparam : (‖τ - -τ‖₊ / 2) ^ 2 = NNReal.mk τ hτ ^ 2 := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, NNReal.coe_mk,
      sub_neg_eq_add, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ τ + τ)]
    ring
  rwa [hparam] at hsub

theorem integrable_pow_truncRecenter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) :
    Integrable (fun ω ↦ truncRecenter P X τ ω ^ r) P := by
  refine Integrable.of_bound ((measurable_truncRecenter P hX τ).pow_const r).aestronglyMeasurable
    ((2 * τ) ^ r) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncRecenter_le hτ ω) r

theorem integrable_abs_pow_truncRecenter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) :
    Integrable (fun ω ↦ |truncRecenter P X τ ω| ^ r) P := by
  refine Integrable.of_bound
    ((continuous_abs.measurable.comp (measurable_truncRecenter P hX τ)).pow_const
      r).aestronglyMeasurable
    ((2 * τ) ^ r) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncRecenter_le hτ ω) r

private lemma add_pow_le_two_pow_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (a + b) ^ d ≤ 2 ^ d * (a ^ d + b ^ d) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have h2 : (a + b) ^ d ≤ (2 * max a b) ^ d := pow_le_pow_left₀ (by linarith) h1 d
  rw [mul_pow] at h2
  have h3 : max a b ^ d ≤ a ^ d + b ^ d := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha d]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb d]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem integral_abs_pow_truncRecenter_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 ≤ τ)
    {d : ℕ} (hd : 1 ≤ d) (hLp : MemLp X d P) :
    ∫ ω, |truncRecenter P X τ ω| ^ d ∂P ≤
      2 ^ d * ((∫ ω, |X ω| ^ d ∂P) + (∫ ω, |X ω| ∂P) ^ d) := by
  have hX1 : Integrable X P := hLp.integrable (by exact_mod_cast hd)
  have hXd : Integrable (fun ω ↦ |X ω| ^ d) P := by
    simpa [Real.norm_eq_abs] using hLp.integrable_norm_pow (by omega)
  have hm_le : |∫ ω', Set.indicator {ω'' | |X ω''| ≤ τ} X ω' ∂P| ≤ ∫ ω', |X ω'| ∂P := by
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono (integrable_indicator_trunc hX hτ).abs hX1.abs
      fun ω' ↦ abs_indicator_le_abs X τ ω'
  have hpt : ∀ ω, |truncRecenter P X τ ω| ^ d ≤
      2 ^ d * (|X ω| ^ d + (∫ ω', |X ω'| ∂P) ^ d) := fun ω ↦ by
    have htri : |truncRecenter P X τ ω| ≤ |X ω| + ∫ ω', |X ω'| ∂P := by
      dsimp only [truncRecenter]
      have h1 := abs_sub (Set.indicator {ω' | |X ω'| ≤ τ} X ω)
        (∫ ω', Set.indicator {ω'' | |X ω''| ≤ τ} X ω' ∂P)
      linarith [abs_indicator_le_abs X τ ω, hm_le]
    exact (pow_le_pow_left₀ (abs_nonneg _) htri d).trans
      (add_pow_le_two_pow_mul_add (abs_nonneg _)
        (integral_nonneg fun _ ↦ abs_nonneg _) d)
  have hsum_int : Integrable (fun ω ↦ |X ω| ^ d + (∫ ω', |X ω'| ∂P) ^ d) P :=
    hXd.add (integrable_const _)
  refine (integral_mono (integrable_abs_pow_truncRecenter hX hτ d)
    (hsum_int.const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul, integral_add hXd (integrable_const _), integral_const]
  simp [probReal_univ]

private lemma integral_tail_abs_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 < τ)
    {r p₀ : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p₀) (hLp : MemLp X p₀ P) :
    ∫ ω, |X ω - Set.indicator {ω' | |X ω'| ≤ τ} X ω| ^ r ∂P ≤
      (τ ^ (p₀ - r))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P := by
  have hXp : Integrable (fun ω ↦ |X ω| ^ p₀) P := by
    simpa [Real.norm_eq_abs] using hLp.integrable_norm_pow (by omega)
  have hXr : Integrable (fun ω ↦ |X ω| ^ r) P := by
    have hLpr : MemLp X r P := hLp.mono_exponent (by exact_mod_cast hrp)
    simpa [Real.norm_eq_abs] using hLpr.integrable_norm_pow (by omega)
  have hdiff_int : Integrable (fun ω ↦ |X ω - Set.indicator {ω' | |X ω'| ≤ τ} X ω| ^ r) P := by
    refine hXr.mono'
      ((continuous_abs.measurable.comp
        (hX.sub (hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX)
          measurable_const)))).pow_const r).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    by_cases h : |X ω| ≤ τ
    · simp [Set.indicator, h, zero_pow (by omega : r ≠ 0)]
    · simp [Set.indicator, h]
  have hpt : ∀ ω, |X ω - Set.indicator {ω' | |X ω'| ≤ τ} X ω| ^ r ≤
      (τ ^ (p₀ - r))⁻¹ * |X ω| ^ p₀ := fun ω ↦ by
    by_cases h : |X ω| ≤ τ
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, sub_self, abs_zero,
        zero_pow (by omega : r ≠ 0)]
      positivity
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, sub_zero]
      have hgt : τ ≤ |X ω| := le_of_not_ge h
      have hpow : τ ^ (p₀ - r) * |X ω| ^ r ≤ |X ω| ^ p₀ := by
        calc τ ^ (p₀ - r) * |X ω| ^ r
            ≤ |X ω| ^ (p₀ - r) * |X ω| ^ r :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le hgt _) (by positivity)
          _ = |X ω| ^ (p₀ - r + r) := (pow_add _ _ _).symm
          _ = |X ω| ^ p₀ := by rw [Nat.sub_add_cancel hrp]
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hτ _), mul_comm]
      exact hpow
  exact (integral_mono hdiff_int (hXp.const_mul _) hpt).trans_eq (integral_const_mul _ _)

theorem integral_abs_sub_truncRecenter_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hmean : ∫ ω, X ω ∂P = 0)
    {τ : ℝ} (hτ : 0 < τ) {p₀ : ℕ} (hp₀ : 2 ≤ p₀) (hLp : MemLp X p₀ P) :
    ∫ ω, |X ω - truncRecenter P X τ ω| ∂P ≤
      2 * ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) := by
  let Y : Ω → ℝ := Set.indicator {ω' | |X ω'| ≤ τ} X
  have hX1 : Integrable X P := hLp.integrable (by exact_mod_cast (by omega : 1 ≤ p₀))
  have hY1 : Integrable Y P := integrable_indicator_trunc hX hτ.le
  have hm_eq : ∫ ω', Y ω' ∂P = -(∫ ω', (X ω' - Y ω') ∂P) := by
    rw [integral_sub hX1 hY1, hmean, zero_sub, neg_neg]
  have hm_abs : |∫ ω', Y ω' ∂P| ≤ ∫ ω', |X ω' - Y ω'| ∂P := by
    rw [hm_eq, abs_neg]; exact abs_integral_le_integral_abs
  have htail : ∫ ω', |X ω' - Y ω'| ∂P ≤ (τ ^ (p₀ - 1))⁻¹ * ∫ ω', |X ω'| ^ p₀ ∂P := by
    simpa [pow_one] using integral_tail_abs_pow_le hX hτ (r := 1) le_rfl (by omega) hLp
  have hpt : ∀ ω, |X ω - truncRecenter P X τ ω| ≤ |X ω - Y ω| + |∫ ω', Y ω' ∂P| := fun ω ↦ by
    have heq : X ω - truncRecenter P X τ ω = (X ω - Y ω) + ∫ ω', Y ω' ∂P := by
      simp [truncRecenter, Y]; ring
    rw [heq]; exact abs_add_le _ _
  have hXY_abs : Integrable (fun ω ↦ |X ω - Y ω|) P := (hX1.sub hY1).abs
  have hint_l : Integrable (fun ω ↦ |X ω - truncRecenter P X τ ω|) P :=
    (hX1.sub (hY1.sub (integrable_const _))).abs
  have hint_r : Integrable (fun ω ↦ |X ω - Y ω| + |∫ ω', Y ω' ∂P|) P :=
    hXY_abs.add (integrable_const _)
  calc ∫ ω, |X ω - truncRecenter P X τ ω| ∂P
      ≤ ∫ ω, (|X ω - Y ω| + |∫ ω', Y ω' ∂P|) ∂P := integral_mono hint_l hint_r hpt
    _ = (∫ ω, |X ω - Y ω| ∂P) + |∫ ω', Y ω' ∂P| := by
        rw [integral_add hXY_abs (integrable_const _), integral_const]
        simp [probReal_univ]
    _ ≤ 2 * (∫ ω, |X ω - Y ω| ∂P) := by linarith
    _ ≤ 2 * ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) := by linarith

private lemma abs_integral_indicator_pow_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 < τ)
    {r p₀ : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p₀) (hLp : MemLp X p₀ P) :
    |∫ ω, (Set.indicator {ω' | |X ω'| ≤ τ} X ω) ^ r ∂P - ∫ ω, X ω ^ r ∂P| ≤
      (τ ^ (p₀ - r))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P := by
  let Y : Ω → ℝ := Set.indicator {ω' | |X ω'| ≤ τ} X
  have hYpow : Integrable (fun ω ↦ Y ω ^ r) P := by
    refine Integrable.of_bound
      ((hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX)
        measurable_const)).pow_const r).aestronglyMeasurable
      (τ ^ r) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_indicator_le X hτ.le ω) r
  have hXpow : Integrable (fun ω ↦ X ω ^ r) P := by
    have hLr : MemLp X r P := hLp.mono_exponent (by exact_mod_cast hrp)
    have hnorm : Integrable (fun ω ↦ |X ω| ^ r) P := by
      simpa [Real.norm_eq_abs] using hLr.integrable_norm_pow (by omega)
    refine hnorm.mono' (hX.pow_const r).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
  rw [← integral_sub hYpow hXpow]
  refine abs_integral_le_integral_abs.trans ?_
  have heq : (fun ω ↦ |Y ω ^ r - X ω ^ r|) = fun ω ↦ |X ω - Y ω| ^ r := by
    ext ω
    by_cases h : |X ω| ≤ τ
    · simp [Y, h, zero_pow (by omega : r ≠ 0)]
    · simp [Y, h, zero_pow (by omega : r ≠ 0)]
  rw [heq]
  exact integral_tail_abs_pow_le hX hτ hr hrp hLp

private lemma integrable_indicator_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {τ : ℝ} (hτ : 0 ≤ τ) (j : ℕ) :
    Integrable (fun ω ↦ (Set.indicator {ω' | |X ω'| ≤ τ} X ω) ^ j) P := by
  refine Integrable.of_bound
    ((hX.indicator (measurableSet_le (continuous_abs.measurable.comp hX)
      measurable_const)).pow_const j).aestronglyMeasurable
    (τ ^ j) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_indicator_le X hτ ω) j

private lemma abs_integral_indicator_le_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hmean : ∫ ω, X ω ∂P = 0)
    {τ : ℝ} (hτ : 0 < τ) {p₀ : ℕ} (hp₀ : 1 ≤ p₀) (hLp : MemLp X p₀ P) :
    |∫ ω, Set.indicator {ω' | |X ω'| ≤ τ} X ω ∂P| ≤
      (τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P := by
  have h := abs_integral_indicator_pow_sub_le hX hτ (r := 1) le_rfl hp₀ hLp
  simpa [pow_one, hmean] using h

theorem abs_integral_sq_truncRecenter_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hmean : ∫ ω, X ω ∂P = 0)
    {τ : ℝ} (hτ : 0 < τ) {p₀ : ℕ} (hp₀ : 5 ≤ p₀) (hLp : MemLp X p₀ P) :
    |∫ ω, truncRecenter P X τ ω ^ 2 ∂P - ∫ ω, X ω ^ 2 ∂P| ≤
      (τ ^ (p₀ - 2))⁻¹ * (∫ ω, |X ω| ^ p₀ ∂P) +
      ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 2 := by
  let Y : Ω → ℝ := Set.indicator {ω' | |X ω'| ≤ τ} X
  let m₁ : ℝ := ∫ ω', Y ω' ∂P
  have hY1 : Integrable Y P := integrable_indicator_trunc hX hτ.le
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := integrable_indicator_pow hX hτ.le 2
  have hm₁_le := abs_integral_indicator_le_tail hX hmean hτ (by omega) hLp
  have hstepA := abs_integral_indicator_pow_sub_le hX hτ (r := 2) (by omega) (by omega) hLp
  have hexp : ∫ ω, truncRecenter P X τ ω ^ 2 ∂P - ∫ ω, Y ω ^ 2 ∂P = -(m₁ ^ 2) := by
    rw [← integral_sub (integrable_pow_truncRecenter hX hτ.le 2) hY2]
    have hfun : (fun ω ↦ truncRecenter P X τ ω ^ 2 - Y ω ^ 2) =
        fun ω ↦ (-2 * m₁) * Y ω + m₁ ^ 2 := by
      ext ω; simp only [truncRecenter, Y, m₁]; ring
    have ht1 : Integrable (fun ω ↦ (-2 * m₁) * Y ω) P := hY1.const_mul _
    rw [hfun, integral_add ht1 (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (-2 * m₁) * m₁ + m₁ ^ 2 = -(m₁ ^ 2)
    ring
  have hstepB : |∫ ω, truncRecenter P X τ ω ^ 2 ∂P - ∫ ω, Y ω ^ 2 ∂P| ≤
      ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 2 := by
    rw [hexp, abs_neg, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hm₁_le 2
  have htri : |∫ ω, truncRecenter P X τ ω ^ 2 ∂P - ∫ ω, X ω ^ 2 ∂P| ≤
      |∫ ω, truncRecenter P X τ ω ^ 2 ∂P - ∫ ω, Y ω ^ 2 ∂P| +
      |∫ ω, Y ω ^ 2 ∂P - ∫ ω, X ω ^ 2 ∂P| :=
    abs_sub_le _ _ _
  linarith

theorem abs_integral_cube_truncRecenter_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hmean : ∫ ω, X ω ∂P = 0)
    {τ : ℝ} (hτ : 0 < τ) {p₀ : ℕ} (hp₀ : 5 ≤ p₀) (hLp : MemLp X p₀ P) :
    |∫ ω, truncRecenter P X τ ω ^ 3 ∂P - ∫ ω, X ω ^ 3 ∂P| ≤
      (τ ^ (p₀ - 3))⁻¹ * (∫ ω, |X ω| ^ p₀ ∂P) +
      3 * ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) * (∫ ω, |X ω| ^ 2 ∂P) +
      2 * ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 3 := by
  let Y : Ω → ℝ := Set.indicator {ω' | |X ω'| ≤ τ} X
  let m₁ : ℝ := ∫ ω', Y ω' ∂P
  let T₁ : ℝ := (τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P
  have hY1 : Integrable Y P := integrable_indicator_trunc hX hτ.le
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := integrable_indicator_pow hX hτ.le 2
  have hY3 : Integrable (fun ω ↦ Y ω ^ 3) P := integrable_indicator_pow hX hτ.le 3
  have hm₁_le : |m₁| ≤ T₁ := abs_integral_indicator_le_tail hX hmean hτ (by omega) hLp
  have hstepA := abs_integral_indicator_pow_sub_le hX hτ (r := 3) (by omega) (by omega) hLp
  have hX2 : Integrable (fun ω ↦ |X ω| ^ 2) P := by
    have hL2 : MemLp X (2 : ℕ) P := hLp.mono_exponent (by exact_mod_cast (by omega : 2 ≤ p₀))
    simpa [Real.norm_eq_abs] using hL2.integrable_norm_pow (by norm_num)
  have hY2_le : |∫ ω, Y ω ^ 2 ∂P| ≤ ∫ ω, |X ω| ^ 2 ∂P :=
    abs_integral_le_integral_abs.trans (integral_mono hY2.abs hX2 fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_indicator_le_abs X τ ω) 2)
  have hexp : ∫ ω, truncRecenter P X τ ω ^ 3 ∂P - ∫ ω, Y ω ^ 3 ∂P =
      -3 * m₁ * (∫ ω, Y ω ^ 2 ∂P) + 2 * m₁ ^ 3 := by
    rw [← integral_sub (integrable_pow_truncRecenter hX hτ.le 3) hY3]
    have hfun : (fun ω ↦ truncRecenter P X τ ω ^ 3 - Y ω ^ 3) =
        fun ω ↦ ((-3 * m₁) * Y ω ^ 2 + (3 * m₁ ^ 2) * Y ω) + (-(m₁ ^ 3)) := by
      ext ω; simp only [truncRecenter, Y, m₁]; ring
    have ht2 : Integrable (fun ω ↦ (-3 * m₁) * Y ω ^ 2) P := hY2.const_mul _
    have ht1 : Integrable (fun ω ↦ (3 * m₁ ^ 2) * Y ω) P := hY1.const_mul _
    have ht21 : Integrable (fun ω ↦ (-3 * m₁) * Y ω ^ 2 + (3 * m₁ ^ 2) * Y ω) P := ht2.add ht1
    rw [hfun, integral_add ht21 (integrable_const _), integral_add ht2 ht1,
      integral_const_mul, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change -3 * m₁ * (∫ ω, Y ω ^ 2 ∂P) + 3 * m₁ ^ 2 * m₁ + -(m₁ ^ 3) = _
    ring
  have hT₁_nn : 0 ≤ T₁ := (abs_nonneg m₁).trans hm₁_le
  have h1 : |-3 * m₁ * (∫ ω, Y ω ^ 2 ∂P)| ≤ 3 * T₁ * ∫ ω, |X ω| ^ 2 ∂P := by
    rw [abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm₁_le (by norm_num)) hY2_le
      (abs_nonneg _) (by positivity)
  have h2 : |2 * m₁ ^ 3| ≤ 2 * T₁ ^ 3 := by
    rw [abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm₁_le 3) (by norm_num)
  have hstepB : |∫ ω, truncRecenter P X τ ω ^ 3 ∂P - ∫ ω, Y ω ^ 3 ∂P| ≤
      3 * T₁ * (∫ ω, |X ω| ^ 2 ∂P) + 2 * T₁ ^ 3 := by
    rw [hexp]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have htri : |∫ ω, truncRecenter P X τ ω ^ 3 ∂P - ∫ ω, X ω ^ 3 ∂P| ≤
      |∫ ω, truncRecenter P X τ ω ^ 3 ∂P - ∫ ω, Y ω ^ 3 ∂P| +
      |∫ ω, Y ω ^ 3 ∂P - ∫ ω, X ω ^ 3 ∂P| :=
    abs_sub_le _ _ _
  linarith

theorem abs_integral_pow_four_truncRecenter_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hmean : ∫ ω, X ω ∂P = 0)
    {τ : ℝ} (hτ : 0 < τ) {p₀ : ℕ} (hp₀ : 5 ≤ p₀) (hLp : MemLp X p₀ P) :
    |∫ ω, truncRecenter P X τ ω ^ 4 ∂P - ∫ ω, X ω ^ 4 ∂P| ≤
      (τ ^ (p₀ - 4))⁻¹ * (∫ ω, |X ω| ^ p₀ ∂P) +
      4 * ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) * (∫ ω, |X ω| ^ 3 ∂P) +
      6 * ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 2 * (∫ ω, |X ω| ^ 2 ∂P) +
      3 * ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 4 := by
  let Y : Ω → ℝ := Set.indicator {ω' | |X ω'| ≤ τ} X
  let m₁ : ℝ := ∫ ω', Y ω' ∂P
  let T₁ : ℝ := (τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P
  have hY1 : Integrable Y P := integrable_indicator_trunc hX hτ.le
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := integrable_indicator_pow hX hτ.le 2
  have hY3 : Integrable (fun ω ↦ Y ω ^ 3) P := integrable_indicator_pow hX hτ.le 3
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) P := integrable_indicator_pow hX hτ.le 4
  have hm₁_le : |m₁| ≤ T₁ := abs_integral_indicator_le_tail hX hmean hτ (by omega) hLp
  have hT₁_nn : 0 ≤ T₁ := (abs_nonneg m₁).trans hm₁_le
  have hstepA := abs_integral_indicator_pow_sub_le hX hτ (r := 4) (by omega) (by omega) hLp
  have hX2 : Integrable (fun ω ↦ |X ω| ^ 2) P := by
    have hL2 : MemLp X (2 : ℕ) P := hLp.mono_exponent (by exact_mod_cast (by omega : 2 ≤ p₀))
    simpa [Real.norm_eq_abs] using hL2.integrable_norm_pow (by norm_num)
  have hX3 : Integrable (fun ω ↦ |X ω| ^ 3) P := by
    have hL3 : MemLp X (3 : ℕ) P := hLp.mono_exponent (by exact_mod_cast (by omega : 3 ≤ p₀))
    simpa [Real.norm_eq_abs] using hL3.integrable_norm_pow (by norm_num)
  have hY2_le : |∫ ω, Y ω ^ 2 ∂P| ≤ ∫ ω, |X ω| ^ 2 ∂P :=
    abs_integral_le_integral_abs.trans (integral_mono hY2.abs hX2 fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_indicator_le_abs X τ ω) 2)
  have hY3_le : |∫ ω, Y ω ^ 3 ∂P| ≤ ∫ ω, |X ω| ^ 3 ∂P :=
    abs_integral_le_integral_abs.trans (integral_mono hY3.abs hX3 fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_indicator_le_abs X τ ω) 3)
  have hexp : ∫ ω, truncRecenter P X τ ω ^ 4 ∂P - ∫ ω, Y ω ^ 4 ∂P =
      (-4 * m₁ * (∫ ω, Y ω ^ 3 ∂P) + 6 * m₁ ^ 2 * (∫ ω, Y ω ^ 2 ∂P)) - 3 * m₁ ^ 4 := by
    rw [← integral_sub (integrable_pow_truncRecenter hX hτ.le 4) hY4]
    have hfun : (fun ω ↦ truncRecenter P X τ ω ^ 4 - Y ω ^ 4) =
        fun ω ↦ (((-4 * m₁) * Y ω ^ 3 + (6 * m₁ ^ 2) * Y ω ^ 2) + (-4 * m₁ ^ 3) * Y ω) +
          m₁ ^ 4 := by
      ext ω; simp only [truncRecenter, Y, m₁]; ring
    have ht3 : Integrable (fun ω ↦ (-4 * m₁) * Y ω ^ 3) P := hY3.const_mul _
    have ht2 : Integrable (fun ω ↦ (6 * m₁ ^ 2) * Y ω ^ 2) P := hY2.const_mul _
    have ht1 : Integrable (fun ω ↦ (-4 * m₁ ^ 3) * Y ω) P := hY1.const_mul _
    have ht32 : Integrable (fun ω ↦ (-4 * m₁) * Y ω ^ 3 + (6 * m₁ ^ 2) * Y ω ^ 2) P := ht3.add ht2
    have ht321 : Integrable (fun ω ↦ ((-4 * m₁) * Y ω ^ 3 + (6 * m₁ ^ 2) * Y ω ^ 2) +
        (-4 * m₁ ^ 3) * Y ω) P := ht32.add ht1
    rw [hfun, integral_add ht321 (integrable_const _), integral_add ht32 ht1, integral_add ht3 ht2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change -4 * m₁ * (∫ ω, Y ω ^ 3 ∂P) + 6 * m₁ ^ 2 * (∫ ω, Y ω ^ 2 ∂P) +
      -4 * m₁ ^ 3 * m₁ + m₁ ^ 4 = _
    ring
  have h1 : |-4 * m₁ * (∫ ω, Y ω ^ 3 ∂P)| ≤ 4 * T₁ * ∫ ω, |X ω| ^ 3 ∂P := by
    rw [abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm₁_le (by norm_num)) hY3_le
      (abs_nonneg _) (by positivity)
  have h2 : |6 * m₁ ^ 2 * (∫ ω, Y ω ^ 2 ∂P)| ≤ 6 * T₁ ^ 2 * ∫ ω, |X ω| ^ 2 ∂P := by
    rw [abs_mul, abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm₁_le 2) (by norm_num))
      hY2_le (abs_nonneg _) (by positivity)
  have h3 : |3 * m₁ ^ 4| ≤ 3 * T₁ ^ 4 := by
    rw [abs_mul, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm₁_le 4) (by norm_num)
  have hstepB : |∫ ω, truncRecenter P X τ ω ^ 4 ∂P - ∫ ω, Y ω ^ 4 ∂P| ≤
      4 * T₁ * (∫ ω, |X ω| ^ 3 ∂P) + 6 * T₁ ^ 2 * (∫ ω, |X ω| ^ 2 ∂P) + 3 * T₁ ^ 4 := by
    rw [hexp]
    calc |(-4 * m₁ * (∫ ω, Y ω ^ 3 ∂P) + 6 * m₁ ^ 2 * (∫ ω, Y ω ^ 2 ∂P)) - 3 * m₁ ^ 4|
        ≤ |-4 * m₁ * (∫ ω, Y ω ^ 3 ∂P) + 6 * m₁ ^ 2 * (∫ ω, Y ω ^ 2 ∂P)| + |3 * m₁ ^ 4| :=
          abs_sub _ _
      _ ≤ |-4 * m₁ * (∫ ω, Y ω ^ 3 ∂P)| + |6 * m₁ ^ 2 * (∫ ω, Y ω ^ 2 ∂P)| + |3 * m₁ ^ 4| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have htri : |∫ ω, truncRecenter P X τ ω ^ 4 ∂P - ∫ ω, X ω ^ 4 ∂P| ≤
      |∫ ω, truncRecenter P X τ ω ^ 4 ∂P - ∫ ω, Y ω ^ 4 ∂P| +
      |∫ ω, Y ω ^ 4 ∂P - ∫ ω, X ω ^ 4 ∂P| :=
    abs_sub_le _ _ _
  linarith

end Truncation

/-! ### Mean-value Lipschitz bound and truncation eigenvalue coupling -/

section MeanValueCoupling

theorem abs_sub_le_of_euclidPartialDeriv {k : ℕ} {G : EuclideanSpace ℝ (Fin k) → ℝ}
    (hG : ContDiff ℝ 5 G) {B_G : ℝ}
    (hG_bnd : ∀ α : MultiIndex k, α.degree ≤ 1 → ∀ x, |euclidPartialDeriv α G x| ≤ B_G)
    (x y : EuclideanSpace ℝ (Fin k)) :
    |G y - G x| ≤ B_G * ∑ r : Fin k, |y r - x r| := by
  let φ : ℝ → ℝ := fun t ↦ G (x + t • (y - x))
  let L : ℝ := B_G * ∑ r : Fin k, |y r - x r|
  have hφ_deriv (t : ℝ) :
      HasDerivAt φ (fderiv ℝ G (x + t • (y - x)) (y - x)) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hGd : HasFDerivAt G (fderiv ℝ G (x + t • (y - x))) (x + t • (y - x)) :=
      (hG.differentiable (by norm_num) (x + t • (y - x))).hasFDerivAt
    exact hGd.comp_hasDerivAt t hline
  have hdecomp : y - x = ∑ r : Fin k, (y r - x r) • EuclideanSpace.single r (1 : ℝ) := by
    ext r; simp [Pi.single_apply]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ L := fun t _ ↦ by
    rw [(hφ_deriv t).deriv, Real.norm_eq_abs]
    have hlin : fderiv ℝ G (x + t • (y - x)) (y - x) =
        ∑ r : Fin k, (y r - x r) * euclidPartialDeriv (Pi.single r 1) G (x + t • (y - x)) := by
      have h1 : fderiv ℝ G (x + t • (y - x)) (y - x) =
          fderiv ℝ G (x + t • (y - x))
            (∑ r : Fin k, (y r - x r) • EuclideanSpace.single r (1 : ℝ)) := by
        rw [← hdecomp]
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      have h2 := fderiv_euclidPartialDeriv_single (0 : MultiIndex k) r hG
        (by simp [MultiIndex.degree_zero]) (x + t • (y - x))
      simpa [euclidPartialDeriv_zero] using h2
    rw [hlin]
    calc |∑ r : Fin k, (y r - x r) * euclidPartialDeriv (Pi.single r 1) G (x + t • (y - x))|
        ≤ ∑ r : Fin k, |(y r - x r) * euclidPartialDeriv (Pi.single r 1) G (x + t • (y - x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin k, |y r - x r| * B_G := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (hG_bnd (Pi.single r 1) ?_ _) (abs_nonneg _)
          exact (MultiIndex.degree_single r 1).le
      _ = L := by rw [← Finset.sum_mul, mul_comm]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hφ_deriv t).differentiableAt) hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hφ0 : φ 0 = G x := by simp [φ]
  have hφ1 : φ 1 = G y := by simp [φ]
  rw [hφ1, hφ0, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa using hmvt

/-- Coupling bound between `H` and its entrywise truncated-and-recentered canonical matrix
`H_tr ω = matrixOfCoords (fun p ↦ truncRecenter P (coordsOfMatrix (H ·) p) τ ω)` on any
`C^5` bounded-derivative observable of rescaled eigenvalues. -/
theorem abs_integral_microscopic_sub_trunc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N k : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ} (hW : IsStandardWignerMatrix H P c₂)
    {p₀ : ℕ} (hp₀ : 2 ≤ p₀) {M_p₀ : ℝ}
    (hLp : ∀ i j : Fin N, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p₀ P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p₀ ∂P ≤ M_p₀)
    {τ : ℝ} (hτ : 0 < τ) (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : ContDiff ℝ 5 G) {B_G : ℝ} (hBG : 0 ≤ B_G)
    (hG_bnd : ∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ B_G) :
    let X_tr : Ω → (Fin N × Fin N → ℝ) :=
      fun ω p ↦ truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ ω
    |∫ ω, G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * ((hW.isHermitian ω).eigenvalues₀ (idx r) - γ r)) ∂P -
      ∫ ω, G (WithLp.toLp 2 fun r ↦
        (N : ℝ) * ((isHermitian_matrixOfCoords (X_tr ω)).eigenvalues₀ (idx r) - γ r)) ∂P| ≤
      2 * (k : ℝ) * B_G * (N : ℝ) ^ 3 * (τ ^ (p₀ - 1))⁻¹ *
        ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_p₀) := by
  intro X_tr
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hW_aw :=
    (isAsymptoticWignerMatrix_def _ _ _ _ _).mp ((isStandardWignerMatrix_def _ _ _).mp hW).1
  have hmeas_H : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j := hW_aw.2.2.2.2.1
  have hLp2_H : ∀ i j : Fin N, MemLp (fun ω ↦ H ω i j) 2 P := hW_aw.2.2.2.2.2.2.1
  have hmean_H : ∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0 := hW_aw.2.2.2.2.2.2.2.1
  have hmeas_coord (p : Fin N × Fin N) : Measurable fun ω ↦ coordsOfMatrix (H ω) p :=
    measurable_coordsOfMatrix_apply hmeas_H p
  have hmeas_tr : ∀ i j : Fin N, Measurable fun ω ↦ matrixOfCoords (X_tr ω) i j := fun i j ↦
    (measurable_matrixOfCoords_apply i j).comp
      (Measurable.of_eval fun p ↦ measurable_truncRecenter P (hmeas_coord p) τ)
  let tuple : (A : Matrix (Fin N) (Fin N) ℂ) → A.IsHermitian → EuclideanSpace ℝ (Fin k) :=
    fun A hA ↦ WithLp.toLp 2 fun r ↦ (N : ℝ) * (hA.eigenvalues₀ (idx r) - γ r)
  have hcont_tuple : Continuous fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      tuple A.1 A.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ continuous_const.mul ?_)
    exact ((continuous_apply (idx r)).comp
      (Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ))).sub continuous_const
  have hint_G (A : Ω → Matrix (Fin N) (Fin N) ℂ) (hA : ∀ ω, (A ω).IsHermitian)
      (hAm : ∀ i j, Measurable fun ω ↦ A ω i j) :
      Integrable (fun ω ↦ G (tuple (A ω) (hA ω))) P := by
    have hsub : Measurable fun ω ↦
        (⟨A ω, hA ω⟩ : {B : Matrix (Fin N) (Fin N) ℂ // B.IsHermitian}) :=
      (Matrix.measurable_iff.mpr hAm).subtype_mk
    refine Integrable.of_bound
      ((hG.continuous.comp hcont_tuple).measurable.comp hsub).aestronglyMeasurable B_G
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    simpa [euclidPartialDeriv_zero] using hG_bnd 0 (by simp [MultiIndex.degree_zero]) _
  have hint1 := hint_G H hW.isHermitian hmeas_H
  have hint2 := hint_G (fun ω ↦ matrixOfCoords (X_tr ω))
    (fun ω ↦ isHermitian_matrixOfCoords (X_tr ω)) hmeas_tr
  have hpt : ∀ ω, |G (tuple (H ω) (hW.isHermitian ω)) -
      G (tuple (matrixOfCoords (X_tr ω)) (isHermitian_matrixOfCoords (X_tr ω)))| ≤
      (k : ℝ) * B_G * (N : ℝ) * ∑ p : Fin N × Fin N, |coordsOfMatrix (H ω) p - X_tr ω p| := by
    intro ω
    have hlip := abs_sub_le_of_euclidPartialDeriv hG
      (fun α hα x ↦ hG_bnd α (by omega) x)
      (tuple (matrixOfCoords (X_tr ω)) (isHermitian_matrixOfCoords (X_tr ω)))
      (tuple (H ω) (hW.isHermitian ω))
    refine hlip.trans ?_
    have hweyl (r : Fin k) :
        |tuple (H ω) (hW.isHermitian ω) r -
          tuple (matrixOfCoords (X_tr ω)) (isHermitian_matrixOfCoords (X_tr ω)) r| ≤
        (N : ℝ) * ∑ p : Fin N × Fin N, |coordsOfMatrix (H ω) p - X_tr ω p| := by
      have hdiff : tuple (H ω) (hW.isHermitian ω) r -
          tuple (matrixOfCoords (X_tr ω)) (isHermitian_matrixOfCoords (X_tr ω)) r =
          (N : ℝ) * ((hW.isHermitian ω).eigenvalues₀ (idx r) -
            (isHermitian_matrixOfCoords (X_tr ω)).eigenvalues₀ (idx r)) := by
        simp [tuple]; ring
      rw [hdiff, abs_mul, abs_of_pos hN_pos]
      refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
      have hw := (hW.isHermitian ω).abs_eigenvalues₀_sub_le_norm
        (isHermitian_matrixOfCoords (X_tr ω)) (idx r)
      refine hw.trans ?_
      have heq := matrixOfCoords_coordsOfMatrix (hW.isHermitian ω)
      conv_lhs => rw [← heq]
      exact l2_opNorm_matrixOfCoords_sub_le (coordsOfMatrix (H ω)) (X_tr ω)
    calc B_G * ∑ r : Fin k,
            |tuple (H ω) (hW.isHermitian ω) r -
              tuple (matrixOfCoords (X_tr ω)) (isHermitian_matrixOfCoords (X_tr ω)) r|
        ≤ B_G * ∑ _r : Fin k,
            ((N : ℝ) * ∑ p : Fin N × Fin N, |coordsOfMatrix (H ω) p - X_tr ω p|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hweyl r) hBG
      _ = (k : ℝ) * B_G * (N : ℝ) *
            ∑ p : Fin N × Fin N, |coordsOfMatrix (H ω) p - X_tr ω p| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcoord_Lp (p : Fin N × Fin N) :
      MemLp (fun ω ↦ coordsOfMatrix (H ω) p) p₀ P ∧
      ∫ ω, |coordsOfMatrix (H ω) p| ^ p₀ ∂P ≤ (N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_p₀ := by
    let a : Fin N := if p.1 ≤ p.2 then p.1 else p.2
    let b : Fin N := if p.1 ≤ p.2 then p.2 else p.1
    have hle_entry (ω : Ω) : |coordsOfMatrix (H ω) p| ≤ ‖H ω a b‖ := by
      by_cases h : p.1 ≤ p.2
      · simp only [a, b, h, ↓reduceIte, coordsOfMatrix_of_le _ h]
        exact Complex.abs_re_le_norm _
      · have hlt : p.2 < p.1 := lt_of_not_ge h
        simp only [a, b, h, ↓reduceIte, coordsOfMatrix_of_gt _ hlt]
        exact Complex.abs_im_le_norm _
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hLp_ab : MemLp (fun ω ↦ H ω a b) p₀ P := by
      have h1 := ((hLp a b).1).const_mul (((Real.sqrt N : ℝ) : ℂ)⁻¹)
      have heq : (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ * (((Real.sqrt N : ℝ) : ℂ) * H ω a b)) =
          fun ω ↦ H ω a b := by
        ext ω
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'), one_mul]
      simpa [heq] using h1
    have hLp_coord : MemLp (fun ω ↦ coordsOfMatrix (H ω) p) p₀ P :=
      hLp_ab.norm.mono' (hmeas_coord p).aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hle_entry ω)
    have hpow_eq : (Real.sqrt N) ^ p₀ = (N : ℝ) ^ ((p₀ : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hnorm_sc (ω : Ω) : ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ p₀ =
        (N : ℝ) ^ ((p₀ : ℝ) / 2) * ‖H ω a b‖ ^ p₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos, mul_pow, hpow_eq]
    have hint_norm : Integrable (fun ω ↦ ‖H ω a b‖ ^ p₀) P :=
      hLp_ab.integrable_norm_pow (by omega)
    have hint_coord : Integrable (fun ω ↦ |coordsOfMatrix (H ω) p| ^ p₀) P := by
      simpa [Real.norm_eq_abs] using hLp_coord.integrable_norm_pow (by omega)
    have hint_le : ∫ ω, |coordsOfMatrix (H ω) p| ^ p₀ ∂P ≤ ∫ ω, ‖H ω a b‖ ^ p₀ ∂P :=
      integral_mono hint_coord hint_norm fun ω ↦
        pow_le_pow_left₀ (abs_nonneg _) (hle_entry ω) p₀
    have hsc_le : (N : ℝ) ^ ((p₀ : ℝ) / 2) * ∫ ω, ‖H ω a b‖ ^ p₀ ∂P ≤ M_p₀ := by
      rw [← integral_const_mul]
      simpa only [hnorm_sc] using (hLp a b).2
    refine ⟨hLp_coord, hint_le.trans ?_⟩
    have hpos_rpow : (0 : ℝ) < (N : ℝ) ^ ((p₀ : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
    rw [show -(p₀ : ℝ) / 2 = -((p₀ : ℝ) / 2) by ring, Real.rpow_neg hN_pos.le, inv_mul_eq_div,
      le_div_iff₀ hpos_rpow, mul_comm]
    exact hsc_le
  have hcoord_mean (p : Fin N × Fin N) : ∫ ω, coordsOfMatrix (H ω) p ∂P = 0 := by
    by_cases h : p.1 ≤ p.2
    · simp_rw [coordsOfMatrix_of_le _ h]
      have h1 := Complex.reCLM.integral_comp_comm ((hLp2_H p.1 p.2).integrable one_le_two)
      simpa [hmean_H p.1 p.2] using h1
    · have hlt : p.2 < p.1 := lt_of_not_ge h
      simp_rw [coordsOfMatrix_of_gt _ hlt]
      have h1 := Complex.imCLM.integral_comp_comm ((hLp2_H p.2 p.1).integrable one_le_two)
      simpa [hmean_H p.2 p.1] using h1
  have hcoord_int (p : Fin N × Fin N) :
      Integrable (fun ω ↦ |coordsOfMatrix (H ω) p - X_tr ω p|) P := by
    have h1 : Integrable (fun ω ↦ coordsOfMatrix (H ω) p) P :=
      (hcoord_Lp p).1.integrable (by exact_mod_cast (by omega : 1 ≤ p₀))
    have h2 : Integrable (fun ω ↦ X_tr ω p) P := by
      simpa [pow_one] using integrable_pow_truncRecenter (P := P) (hmeas_coord p) hτ.le 1
    exact (h1.sub h2).abs
  rw [← integral_sub hint1 hint2]
  refine abs_integral_le_integral_abs.trans ?_
  have hint_rhs : Integrable (fun ω ↦ (k : ℝ) * B_G * (N : ℝ) *
      ∑ p : Fin N × Fin N, |coordsOfMatrix (H ω) p - X_tr ω p|) P :=
    (integrable_finsetSum _ fun p _ ↦ hcoord_int p).const_mul _
  refine (integral_mono (hint1.sub hint2).abs hint_rhs hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hcoord_int p]
  have hsum_le : ∑ p : Fin N × Fin N, ∫ ω, |coordsOfMatrix (H ω) p - X_tr ω p| ∂P ≤
      (N : ℝ) ^ 2 * (2 * ((τ ^ (p₀ - 1))⁻¹ * ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_p₀))) := by
    calc ∑ p : Fin N × Fin N, ∫ ω, |coordsOfMatrix (H ω) p - X_tr ω p| ∂P
        ≤ ∑ _p : Fin N × Fin N,
            (2 * ((τ ^ (p₀ - 1))⁻¹ * ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_p₀))) := by
          refine Finset.sum_le_sum fun p _ ↦
            (integral_abs_sub_truncRecenter_le (hmeas_coord p) (hcoord_mean p) hτ hp₀
              (hcoord_Lp p).1).trans ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hcoord_Lp p).2 (by positivity)) (by norm_num)
      _ = (N : ℝ) ^ 2 * (2 * ((τ ^ (p₀ - 1))⁻¹ * ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_p₀))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, sq]
  calc (k : ℝ) * B_G * (N : ℝ) *
          ∑ p : Fin N × Fin N, ∫ ω, |coordsOfMatrix (H ω) p - X_tr ω p| ∂P
      ≤ (k : ℝ) * B_G * (N : ℝ) *
          ((N : ℝ) ^ 2 * (2 * ((τ ^ (p₀ - 1))⁻¹ * ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_p₀)))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * (k : ℝ) * B_G * (N : ℝ) ^ 3 * (τ ^ (p₀ - 1))⁻¹ *
          ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_p₀) := by ring

end MeanValueCoupling

/-! ### Product-measure canonical realization and `IsSubgaussianWignerMatrix` transfer -/

section PiMeasureModel

/-- Pushforward of the truncated-and-recentered canonical coordinates of any standard Wigner matrix
with independent off-diagonal real and imaginary parts equals the product of its coordinate
marginals. -/
theorem map_truncCoords_eq_pi_of_indepFun_re_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ}
    (hW : IsStandardWignerMatrix H P c₂)
    (hre_im : ∀ i j : Fin N, i < j →
      IndepFun (fun ω ↦ (H ω i j).re) (fun ω ↦ (H ω i j).im) P) (τ : ℝ) :
    P.map (fun ω (p : Fin N × Fin N) ↦
        truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ ω) =
      Measure.pi (fun p : Fin N × Fin N ↦
        P.map (truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ)) := by
  have hW_aw :=
    (isAsymptoticWignerMatrix_def _ _ _ _ _).mp ((isStandardWignerMatrix_def _ _ _).mp hW).1
  have hmeas_H : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j := hW_aw.2.2.2.2.1
  have hindep_upper :
      iIndepFun (fun q : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H ω q.1.1 q.1.2) P :=
    hW_aw.2.2.2.2.2.1
  have hre_im_upper : ∀ q : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
      IndepFun (fun ω ↦ (H ω q.1.1 q.1.2).re) (fun ω ↦ (H ω q.1.1 q.1.2).im) P := by
    intro ⟨⟨i, j⟩, hij⟩
    dsimp only at hij ⊢
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have him0 : (fun ω ↦ (H ω i i).im) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        have hconj : star (H ω i i) = H ω i i := by
          simpa [Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (hW.isHermitian ω) i) i
        have h := congr_arg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      rw [him0]
      exact indepFun_const_right _ 0
    · exact hre_im i j hlt
  have hsum_ind := iIndepFun_re_im_sum hindep_upper hre_im_upper
  let ι : Fin N × Fin N →
      {ij : Fin N × Fin N // ij.1 ≤ ij.2} ⊕ {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
    fun p ↦ if h : p.1 ≤ p.2 then Sum.inl ⟨p, h⟩ else Sum.inr ⟨(p.2, p.1), le_of_not_ge h⟩
  have hι_inj : Function.Injective ι := by
    intro p q hpq
    dsimp only [ι] at hpq
    by_cases hp : p.1 ≤ p.2 <;> by_cases hq : q.1 ≤ q.2 <;>
      simp only [hp, hq, ↓reduceDIte] at hpq
    · exact congr_arg Subtype.val (Sum.inl.inj hpq)
    · exact False.elim (Sum.inl_ne_inr hpq)
    · exact False.elim (Sum.inr_ne_inl hpq)
    · have hswap := congr_arg Subtype.val (Sum.inr.inj hpq)
      exact Prod.ext (congr_arg Prod.snd hswap) (congr_arg Prod.fst hswap)
  have hcoord_ind : iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ coordsOfMatrix (H ω) p) P := by
    have hpre := hsum_ind.precomp hι_inj
    have heq : (fun p : Fin N × Fin N ↦
        (Sum.elim
          (fun q : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ (H ω q.1.1 q.1.2).re)
          (fun q : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ (H ω q.1.1 q.1.2).im))
          (ι p)) =
        fun p : Fin N × Fin N ↦ fun ω ↦ coordsOfMatrix (H ω) p := by
      ext p ω
      dsimp only [ι]
      split_ifs with h
      · simp [coordsOfMatrix_of_le _ h]
      · simp [coordsOfMatrix_of_gt _ (lt_of_not_ge h)]
    rwa [heq] at hpre
  let φ (p : Fin N × Fin N) (t : ℝ) : ℝ :=
    (if |t| ≤ τ then t else 0) -
      ∫ ω', Set.indicator {ω'' | |coordsOfMatrix (H ω'') p| ≤ τ}
        (fun ω'' ↦ coordsOfMatrix (H ω'') p) ω' ∂P
  have hφ_meas (p : Fin N × Fin N) : Measurable (φ p) := by
    refine (Measurable.ite ?_ measurable_id measurable_const).sub_const _
    exact measurableSet_le continuous_abs.measurable measurable_const
  have htr_ind : iIndepFun (fun p : Fin N × Fin N ↦
      truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ) P := by
    have hcomp := hcoord_ind.comp φ hφ_meas
    have heq : (fun p : Fin N × Fin N ↦ φ p ∘ fun ω ↦ coordsOfMatrix (H ω) p) =
        fun p : Fin N × Fin N ↦ truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ := by
      ext p ω
      simp [φ, truncRecenter, Set.indicator]
    rwa [heq] at hcomp
  exact htr_ind.map_fun_eq_pi_map fun p ↦
    (measurable_truncRecenter P (measurable_coordsOfMatrix_apply hmeas_H p) τ).aemeasurable

/-- Pushforward of the truncated-and-recentered canonical coordinates of a standard Wigner matrix
(in either symmetry class `β = 1` or `β = 2`) equals the product of its coordinate marginals. -/
theorem map_truncCoords_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ}
    (hW : IsStandardWignerMatrix H P c₂)
    (hsym : IsRealSymmetricEnsemble H ∨ IsComplexHermitianEnsemble H P) (τ : ℝ) :
    P.map (fun ω (p : Fin N × Fin N) ↦
        truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ ω) =
      Measure.pi (fun p : Fin N × Fin N ↦
        P.map (truncRecenter P (fun ω' ↦ coordsOfMatrix (H ω') p) τ)) := by
  refine map_truncCoords_eq_pi_of_indepFun_re_im hW (fun i j hlt ↦ ?_) τ
  rcases hsym with hreal | hcplx
  · have him0 : (fun ω ↦ (H ω i j).im) = fun _ ↦ (0 : ℝ) :=
      funext fun ω ↦ (isRealSymmetricEnsemble_def _).mp hreal ω i j
    rw [him0]
    exact indepFun_const_right _ 0
  · exact ((isComplexHermitianEnsemble_def _ _).mp hcplx i j hlt).1

/-- Updating coordinate `p` by an independent draw from `ν` transports `(Measure.pi μ₀).prod ν`
exactly onto `Measure.pi (Function.update μ₀ p ν)`. -/
theorem measurePreserving_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₀ : ι → Measure ℝ) [∀ q, IsProbabilityMeasure (μ₀ q)]
    (p : ι) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ ↦ Function.update z.1 p z.2)
      ((Measure.pi μ₀).prod ν) (Measure.pi (Function.update μ₀ p ν)) := by
  let f : (ι → ℝ) × ℝ → (ι → ℝ) := fun z ↦ Function.update z.1 p z.2
  have hf_meas : Measurable f := by
    refine Measurable.of_eval fun q ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simpa [f] using measurable_snd
    · simp only [f, Function.update_of_ne hqp]
      exact (measurable_pi_apply q).comp measurable_fst
  have hspan (q : ι) :
      (Function.update μ₀ p ν q).FiniteSpanningSetsIn {s : Set ℝ | MeasurableSet s} :=
    { set := fun _ ↦ Set.univ
      set_mem := fun _ ↦ Set.mem_ofPred_eq.mpr MeasurableSet.univ
      finite := fun _ ↦ by
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [Function.update_of_ne hqp]
      spanning := by simp [Set.iUnion_const] }
  refine ⟨hf_meas, (Measure.pi_eq_generateFrom (fun _ ↦ MeasurableSpace.generateFrom_measurableSet)
    (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) hspan fun s hs ↦ ?_).symm⟩
  have hpre : f ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s p Set.univ)) ×ˢ s p := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, f]
    constructor
    · intro h
      refine ⟨fun q ↦ ?_, by simpa using h p⟩
      by_cases hqp : q = p
      · subst hqp; simp
      · simpa [Function.update_of_ne hqp] using h q
    · rintro ⟨hx, ht⟩ q
      by_cases hqp : q = p
      · subst hqp; simpa using ht
      · simpa [Function.update_of_ne hqp] using hx q
  rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hq),
    Function.update_of_ne (Finset.ne_of_mem_erase hq)]

/-- Under `Measure.pi μ`, if `μ p = Measure.dirac 0`, then `x p = 0` almost surely. -/
theorem ae_eval_eq_zero_of_dirac_zero {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)] {p : ι}
    (hp : μ p = Measure.dirac 0) :
    ∀ᵐ x ∂(Measure.pi μ), x p = 0 := by
  have hmp := MeasureTheory.measurePreserving_eval μ p
  have hzero : (Measure.pi μ) {x | x p ≠ 0} = 0 := by
    have hpre : {x : ι → ℝ | x p ≠ 0} = (fun x : ι → ℝ ↦ x p) ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton 0).compl,
      hmp.map_eq, hp, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
    simp
  exact (ae_iff.mpr (by simpa using hzero))

/-- Upper-triangular complex entries of `matrixOfCoords` are jointly independent under any product
measure `Measure.pi μ` on `Fin N × Fin N → ℝ`. -/
theorem iIndepFun_matrixOfCoords_upper {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] :
    iIndepFun (fun q : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun x : Fin N × Fin N → ℝ ↦ matrixOfCoords x q.1.1 q.1.2) (Measure.pi μ) := by
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let pairCoord : (Fin N × Fin N → ℝ) → (U → ℝ × ℝ) :=
    fun x q ↦ (x q.1, if q.1.1 = q.1.2 then 0 else x (q.1.2, q.1.1))
  let ν : U → Measure (ℝ × ℝ) :=
    fun q ↦ (μ q.1).prod (if q.1.1 = q.1.2 then Measure.dirac 0 else μ (q.1.2, q.1.1))
  have hν_prob (q : U) : IsProbabilityMeasure (ν q) := by
    dsimp only [ν]
    split_ifs <;> infer_instance
  have hpair_meas_q (q : U) : Measurable (fun x : Fin N × Fin N → ℝ ↦ pairCoord x q) := by
    refine (measurable_pi_apply q.1).prodMk ?_
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply (q.1.2, q.1.1)
  have hpair_meas : Measurable pairCoord := Measurable.of_eval hpair_meas_q
  let C : Set (Set (ℝ × ℝ)) :=
    Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}
  have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    generateFrom_prod
  have hC_pi : IsPiSystem C := isPiSystem_prod
  have hC_span (q : U) : (ν q).FiniteSpanningSetsIn C :=
    { set := fun _ ↦ Set.univ ×ˢ Set.univ
      set_mem := fun _ ↦ ⟨Set.univ, Set.mem_ofPred_eq.mpr MeasurableSet.univ,
        Set.univ, Set.mem_ofPred_eq.mpr MeasurableSet.univ, rfl⟩
      finite := fun _ ↦ by
        have := hν_prob q
        simp
      spanning := by simp [Set.iUnion_const] }
  have hmap_eq : Measure.pi ν = (Measure.pi μ).map pairCoord := by
    refine Measure.pi_eq_generateFrom (fun _ ↦ hC_gen) (fun _ ↦ hC_pi) hC_span fun s hs ↦ ?_
    have hAB : ∀ q : U, ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ s q = A ×ˢ B :=
      fun q ↦ by
        rcases hs q with ⟨A, hA, B, hB, hEq⟩
        exact ⟨A, B, hA, hB, hEq.symm⟩
    choose A B hA hB hs_eq using hAB
    let R : Fin N × Fin N → Set ℝ := fun p ↦
      if h : p.1 ≤ p.2 then
        if p.1 = p.2 then {y : ℝ | y ∈ A ⟨p, h⟩ ∧ (0 : ℝ) ∈ B ⟨p, h⟩}
        else A ⟨p, h⟩
      else B ⟨(p.2, p.1), le_of_not_ge h⟩
    have hpre : pairCoord ⁻¹' (Set.univ.pi s) = Set.univ.pi R := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hx p
        dsimp only [R]
        by_cases hle : p.1 ≤ p.2
        · simp only [hle, ↓reduceDIte]
          by_cases heq : p.1 = p.2
          · simp only [heq, ↓reduceIte, Set.mem_ofPred_eq]
            have hxp := hx ⟨p, hle⟩
            rw [hs_eq ⟨p, hle⟩] at hxp
            simpa only [pairCoord, heq, ↓reduceIte, Set.mem_prod] using hxp
          · simp only [heq, ↓reduceIte]
            have hxp := hx ⟨p, hle⟩
            rw [hs_eq ⟨p, hle⟩] at hxp
            exact hxp.1
        · simp only [hle, ↓reduceDIte]
          have hlt : p.2 < p.1 := lt_of_not_ge hle
          have hxp := hx ⟨(p.2, p.1), hlt.le⟩
          rw [hs_eq ⟨(p.2, p.1), hlt.le⟩] at hxp
          simp only [pairCoord, hlt.ne, ↓reduceIte, Set.mem_prod] at hxp
          exact hxp.2
      · intro hx ⟨⟨i, j⟩, hij⟩
        rw [hs_eq ⟨(i, j), hij⟩]
        simp only [pairCoord, Set.mem_prod]
        by_cases heq : i = j
        · subst heq
          have h1 : x (i, i) ∈ R (i, i) := hx (i, i)
          simp only [R, le_refl, ↓reduceDIte, ↓reduceIte] at h1
          exact ⟨h1.1, by simpa using h1.2⟩
        · have hlt : i < j := lt_of_le_of_ne hij heq
          have h1 := hx (i, j)
          dsimp only [R] at h1
          simp only [hij, ↓reduceDIte, heq, ↓reduceIte] at h1
          have h2 := hx (j, i)
          dsimp only [R] at h2
          simp only [not_le.mpr hlt, ↓reduceDIte] at h2
          exact ⟨h1, by simpa [heq] using h2⟩
    have hs_meas (q : U) : MeasurableSet (s q) := by
      rw [hs_eq q]; exact (hA q).prod (hB q)
    rw [Measure.map_apply hpair_meas (MeasurableSet.univ_pi hs_meas), hpre, Measure.pi_pi]
    have hsplit_prod :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin N × Fin N))
        (fun p : Fin N × Fin N ↦ p.1 ≤ p.2) (fun p ↦ μ p (R p))).symm
    rw [hsplit_prod]
    have hupper : ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2), μ p (R p) =
        ∏ q : U, (μ q.1 (A q) * if q.1.1 = q.1.2 then Measure.dirac (0 : ℝ) (B q) else 1) := by
      refine Finset.prod_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
        (fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
        fun p hp ↦ ?_
      have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
      dsimp only [R]
      simp only [hle, ↓reduceDIte]
      by_cases heq : p.1 = p.2
      · simp only [heq, ↓reduceIte, Measure.dirac_apply' _ (hB _)]
        by_cases h0 : (0 : ℝ) ∈ B ⟨p, hle⟩
        · have hset : {y : ℝ | y ∈ A ⟨p, hle⟩ ∧ (0 : ℝ) ∈ B ⟨p, hle⟩} = A ⟨p, hle⟩ := by
            ext y; simp [h0]
          rw [hset]; simp [h0]
        · have hset : {y : ℝ | y ∈ A ⟨p, hle⟩ ∧ (0 : ℝ) ∈ B ⟨p, hle⟩} = ∅ := by
            ext y; simp [h0]
          rw [hset]; simp [h0]
      · simp [heq]
    have hlower : ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 ≤ p.2), μ p (R p) =
        ∏ q : U, (if q.1.1 = q.1.2 then (1 : ℝ≥0∞) else μ (q.1.2, q.1.1) (B q)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset U)
        (fun q : U ↦ q.1.1 = q.1.2)]
      have hdiag1 : ∏ q ∈ Finset.univ.filter (fun q : U ↦ q.1.1 = q.1.2),
          (if q.1.1 = q.1.2 then (1 : ℝ≥0∞) else μ (q.1.2, q.1.1) (B q)) = 1 :=
        Finset.prod_eq_one fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
      rw [hdiag1, one_mul]
      refine Finset.prod_bij
        (fun p hp ↦ ⟨(p.2, p.1), le_of_not_ge (Finset.mem_filter.mp hp).2⟩)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (lt_of_not_ge (Finset.mem_filter.mp hp).2).ne⟩)
        (fun p₁ _ p₂ _ h ↦ by
          have h1 := congr_arg Subtype.val h
          exact Prod.ext (congr_arg Prod.snd h1) (congr_arg Prod.fst h1))
        (fun q hq ↦ ⟨(q.1.2, q.1.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_le.mpr (lt_of_le_of_ne q.2 (Finset.mem_filter.mp hq).2)⟩,
          Subtype.ext (Prod.ext rfl rfl)⟩)
        fun p hp ↦ ?_
      have hnot : ¬ p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
      have hlt : p.2 < p.1 := lt_of_not_ge hnot
      dsimp only [R]
      simp [hnot, hlt.ne]
    rw [hupper, hlower, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [hs_eq q]
    dsimp only [ν]
    rw [Measure.prod_prod]
    by_cases heq : q.1.1 = q.1.2 <;> simp [heq]
  have hmarg (q : U) : (Measure.pi μ).map (fun x ↦ pairCoord x q) = ν q := by
    have hev : (fun x ↦ pairCoord x q) = (fun y : U → ℝ × ℝ ↦ y q) ∘ pairCoord := rfl
    rw [hev, ← Measure.map_map (measurable_pi_apply q) hpair_meas, ← hmap_eq]
    exact (MeasureTheory.measurePreserving_eval ν q).map_eq
  have hind_pair : iIndepFun (fun q : U ↦ fun x ↦ pairCoord x q) (Measure.pi μ) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun q ↦ (hpair_meas_q q).aemeasurable]
    simp_rw [hmarg]
    exact hmap_eq.symm
  let toComplex : ℝ × ℝ → ℂ := fun ab ↦ (ab.1 : ℂ) + (ab.2 : ℂ) * Complex.I
  have htoC_meas : Measurable toComplex :=
    (Complex.measurable_ofReal.comp measurable_fst).add
      ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
  have hcomp := hind_pair.comp (fun _ ↦ toComplex) (fun _ ↦ htoC_meas)
  have heq : (fun q : U ↦ toComplex ∘ fun x ↦ pairCoord x q) =
      fun q : U ↦ fun x ↦ matrixOfCoords x q.1.1 q.1.2 := by
    ext ⟨⟨i, j⟩, hij⟩ x
    dsimp only [Function.comp_def, toComplex, pairCoord] at hij ⊢
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [matrixOfCoords_apply_self]
    · simp [matrixOfCoords_apply_of_lt x hlt, hlt.ne]
  rwa [heq] at hcomp

/-- Off-diagonal second moment of `matrixOfCoords` under `Measure.pi μ` splits into the sum of
its two coordinate second moments. -/
theorem integral_norm_sq_matrixOfCoords_pi_of_ne {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] {i j : Fin N} (hij : i ≠ j)
    (h1 : Integrable (fun t : ℝ ↦ t ^ 2) (μ (i, j)))
    (h2 : Integrable (fun t : ℝ ↦ t ^ 2) (μ (j, i))) :
    ∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi μ) =
      (∫ t, t ^ 2 ∂(μ (i, j))) + (∫ t, t ^ 2 ∂(μ (j, i))) := by
  have heq : (fun x : Fin N × Fin N → ℝ ↦ ‖matrixOfCoords x i j‖ ^ 2) =
      fun x ↦ x (i, j) ^ 2 + x (j, i) ^ 2 := by
    ext x
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact norm_sq_matrixOfCoords_of_lt x hlt
    · rw [norm_sq_matrixOfCoords_of_gt x hgt, add_comm]
  rw [heq]
  have hint (p : Fin N × Fin N) (hp : Integrable (fun t : ℝ ↦ t ^ 2) (μ p)) :
      Integrable (fun x : Fin N × Fin N → ℝ ↦ x p ^ 2) (Measure.pi μ) :=
    (MeasureTheory.measurePreserving_eval μ p).integrable_comp_of_integrable hp
  have heval (p : Fin N × Fin N) :
      ∫ x, x p ^ 2 ∂(Measure.pi μ) = ∫ t, t ^ 2 ∂(μ p) := by
    have hmp := MeasureTheory.measurePreserving_eval μ p
    have hm : Measurable (Function.eval p : (Fin N × Fin N → ℝ) → ℝ) := measurable_pi_apply p
    rw [← hmp.map_eq,
      integral_map hm.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  rw [integral_add (hint (i, j) h1) (hint (j, i) h2), heval (i, j), heval (j, i)]

/-- `matrixOfCoords` under any product probability measure `Measure.pi μ` with `K`-sub-Gaussian
coordinates and controlled off-diagonal row-variance defect satisfies `IsSubgaussianWignerMatrix`.
Covers both endpoint ensembles, all hybrid Lindeberg ensembles, and one-entry-zeroed ensembles. -/
theorem isSubgaussianWignerMatrix_matrixOfCoords_pi {N : ℕ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] {K : ℝ≥0} {c_v : ℝ}
    (hsub : ∀ p : Fin N × Fin N, HasSubgaussianMGF (id : ℝ → ℝ) K (μ p))
    (hrow : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.erase i,
        |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi μ) - (N : ℝ)⁻¹| ≤ c_v / N) :
    IsSubgaussianWignerMatrix (matrixOfCoords (N := N)) (Measure.pi μ) K c_v := by
  refine (isSubgaussianWignerMatrix_def _ _ _ _).mpr
    ⟨isHermitian_matrixOfCoords, measurable_matrixOfCoords_apply,
      iIndepFun_matrixOfCoords_upper μ, ?_, ?_, ?_, hrow⟩
  · intro i j hij
    have hre : (fun x : Fin N × Fin N → ℝ ↦ (matrixOfCoords x i j).re) = fun x ↦ x (i, j) :=
      funext fun x ↦ matrixOfCoords_apply_re_of_le x hij.le
    have him : (fun x : Fin N × Fin N → ℝ ↦ (matrixOfCoords x i j).im) = fun x ↦ x (j, i) :=
      funext fun x ↦ by rw [matrixOfCoords_apply_im_of_le x hij.le]; simp [hij.ne]
    rw [hre, him]
    have hpi : iIndepFun (fun (p : Fin N × Fin N) (x : Fin N × Fin N → ℝ) ↦ x p) (Measure.pi μ) :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    exact hpi.indepFun (show (i, j) ≠ (j, i) from fun h ↦ hij.ne (congr_arg Prod.fst h))
  · intro i j hij
    have hre : (fun x : Fin N × Fin N → ℝ ↦ (matrixOfCoords x i j).re) = fun x ↦ x (i, j) :=
      funext fun x ↦ matrixOfCoords_apply_re_of_le x hij
    rw [hre]
    have hmp := MeasureTheory.measurePreserving_eval μ (i, j)
    refine ⟨fun t ↦ hmp.integrable_comp_of_integrable ((hsub (i, j)).integrable_exp_mul t),
      fun t ↦ ?_⟩
    have hmgf : mgf (fun x : Fin N × Fin N → ℝ ↦ x (i, j)) (Measure.pi μ) t =
        mgf (id : ℝ → ℝ) (μ (i, j)) t := by
      simp only [mgf, id_eq]
      have hm : Measurable (Function.eval (i, j) : (Fin N × Fin N → ℝ) → ℝ) :=
        measurable_pi_apply (i, j)
      have hcont : Continuous fun y : ℝ ↦ Real.exp (t * y) := by fun_prop
      rw [← hmp.map_eq, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    rw [hmgf]
    exact (hsub (i, j)).mgf_le t
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have him0 : (fun x : Fin N × Fin N → ℝ ↦ (matrixOfCoords x i i).im) = fun _ ↦ (0 : ℝ) :=
        funext fun x ↦ by simp [matrixOfCoords_apply_self]
      rw [him0]
      refine ⟨fun _ ↦ integrable_const _, fun t ↦ ?_⟩
      simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul,
        Real.one_le_exp_iff]
      positivity
    · have him : (fun x : Fin N × Fin N → ℝ ↦ (matrixOfCoords x i j).im) = fun x ↦ x (j, i) :=
        funext fun x ↦ by rw [matrixOfCoords_apply_im_of_le x hlt.le]; simp [hlt.ne]
      rw [him]
      have hmp := MeasureTheory.measurePreserving_eval μ (j, i)
      refine ⟨fun t ↦ hmp.integrable_comp_of_integrable ((hsub (j, i)).integrable_exp_mul t),
        fun t ↦ ?_⟩
      have hmgf : mgf (fun x : Fin N × Fin N → ℝ ↦ x (j, i)) (Measure.pi μ) t =
          mgf (id : ℝ → ℝ) (μ (j, i)) t := by
        simp only [mgf, id_eq]
        have hm : Measurable (Function.eval (j, i) : (Fin N × Fin N → ℝ) → ℝ) :=
          measurable_pi_apply (j, i)
        have hcont : Continuous fun y : ℝ ↦ Real.exp (t * y) := by fun_prop
        rw [← hmp.map_eq, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
      rw [hmgf]
      exact (hsub (j, i)).mgf_le t

/-- Transfer `HasSubgaussianMGF` of `X` under `P` to `HasSubgaussianMGF id` under `P.map X`. -/
theorem hasSubgaussianMGF_id_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {K : ℝ≥0}
    (hsub : HasSubgaussianMGF X K P) :
    HasSubgaussianMGF (id : ℝ → ℝ) K (P.map X) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hcont : Continuous fun y : ℝ ↦ Real.exp (t * y) := by fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable hX.aemeasurable).mpr
      (hsub.integrable_exp_mul t)
  · have hmgf : mgf (id : ℝ → ℝ) (P.map X) t = mgf X P t := by
      simp only [mgf, id_eq]
      have hcont : Continuous fun y : ℝ ↦ Real.exp (t * y) := by fun_prop
      exact integral_map hX.aemeasurable hcont.aestronglyMeasurable
    rw [hmgf]
    exact hsub.mgf_le t

/-- `Measure.dirac 0` has `HasSubgaussianMGF id K` for every `K : ℝ≥0`. -/
theorem hasSubgaussianMGF_id_dirac_zero (K : ℝ≥0) :
    HasSubgaussianMGF (id : ℝ → ℝ) K (Measure.dirac (0 : ℝ)) := by
  refine ⟨fun t ↦ integrable_dirac (by simp), fun t ↦ ?_⟩
  simp only [mgf, id_eq, integral_dirac, mul_zero, Real.exp_zero, Real.one_le_exp_iff]
  positivity

end PiMeasureModel

end ProbabilityTheory
