module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.MehtaNorm
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Orthogonally Invariant Ensembles and Ordered Eigenvalue Density

Theory under standard Lean axioms of the `N × N` Cheng--Schwartzman Gaussian Orthogonally
Invariant ensemble `GOI(c)`: sharp parameter necessity `0 ≤ 1 + N * c` and traceless boundary
`1 + N * c = 0`, uniqueness of matrix law and orthogonal conjugation invariance, canonical
mean-mode deformation from `stdGoeMatrixReal N` (`GOI(0)`), and the exact joint Lebesgue density
`goiOrderedDensity N c` of `orderedEigenvalues` (`λ_0 ≤ … ≤ λ_{N-1}`) across `0 < 1 + N * c`
(`c > -1 / N`).

## Main declarations

* `orderedEigenvalues`, `orderedEigenvalues_def`, `monotone_orderedEigenvalues`,
  `continuous_orderedEigenvalues`, `measurable_orderedEigenvalues`,
  `orderedEigenvalues_conj_orthogonal`, `sum_orderedEigenvalues_eq_trace`,
  `prod_orderedEigenvalues_eq_det`, `abs_prod_orderedEigenvalues_eq_abs_det`,
  `prod_abs_orderedEigenvalues_eq_abs_det`, `orderedEigenvalues_add_smul_one`,
  `orderedEigenvalues_smul_of_nonneg`, `orderedEigenvalues_neg_iff_negDef`,
  `orderedEigenvalues_lt_zero_iff_last_lt_zero`, `neg_posDef_iff_orderedEigenvalues_last_lt_zero`.
* `IsGoiMatrix`, `isGoiMatrix_def`, `isGoiMatrix_iff`, `IsGoiMatrix.integral_trace_sq_eq`,
  `IsGoiMatrix.one_add_mul_nonneg`, `IsGoiMatrix.ae_trace_eq_zero_of_one_add_mul_eq_zero`,
  `IsGoiMatrix.map_eq`, `IsGoiMatrix.of_map_eq`, `IsGoiMatrix.conj_orthogonal`,
  `IsGoiMatrix.add_smul_trace_one`, `stdGoeMatrixReal`, `canonicalGoiMatrix`,
  `isGoiMatrix_stdGoeMatrixReal`, `isGoiMatrix_canonicalGoiMatrix`.
* `meanModeMap`, `det_meanModeMap`, `goiOrderedDensity`, `goiExpectation`,
  `map_orderedEigenvalues_eq_withDensity_of_isGoiMatrix`, `integrable_goiOrderedDensity`,
  `integral_goiOrderedDensity_eq_one`, `integrable_orderedEigenvalues_iff_of_isGoiMatrix`,
  `integral_orderedEigenvalues_eq_goiExpectation`.
* `goiOrderedDensity_one`, `goiOrderedDensity_two`, `goiOrderedDensity_two_zero_neg_one_one`,
  `goiOrderedDensity_two_zero_one_neg_one`, `exists_isGoiMatrix_two`,
  `not_isGoiMatrix_two_zero_matrix`, `not_isGoiMatrix_two_neg_one`.
-/

public section
noncomputable section

open Complex MeasureTheory Matrix Polynomial ProbabilityTheory Set TauCeti.Probability Unitary
  WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Increasingly ordered eigenvalues of real symmetric matrices -/

/-- Symmetric part `2⁻¹ • (A + Aᵀ)` of an `N × N` real matrix `A`. -/
private def symmPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ)⁻¹ • (A + Aᵀ)

/-- Definitional expansion of `symmPart`. -/
private lemma symmPart_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    symmPart A = (2 : ℝ)⁻¹ • (A + Aᵀ) := by rfl

/-- Entrywise evaluation of `symmPart`. -/
private lemma symmPart_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    symmPart A i j = (2 : ℝ)⁻¹ * (A i j + A j i) := by
  simp [symmPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]

/-- `symmPart A` is always Hermitian (symmetric over `ℝ`). -/
private lemma isHermitian_symmPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (symmPart A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  simp only [Matrix.transpose_apply, symmPart_apply]; ring

private lemma symmPart_eq_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    symmPart A = A := by
  ext i j; rw [symmPart_apply, show A j i = A i j from congr_fun (congr_fun hA i) j]; ring

private lemma continuous_symmPart (N : ℕ) : Continuous (symmPart (N := N)) :=
  continuous_matrix fun i j ↦ by simp only [symmPart_apply]; fun_prop

private lemma eigenvalues₀_eq_of_charpoly_eq_real {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ :=
  List.ofFn_inj.mp (by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp])

private lemma eigenvalues₀_of_spectral_map {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hdiag : B = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal fun j ↦ φ (hA.eigenvalues j))) :
    hB.eigenvalues₀ = fun k ↦ φ (hA.eigenvalues₀ k) := by
  have hcp : B.charpoly = ∏ j : Fin N, (X - C (φ (hA.eigenvalues j))) := by
    rw [hdiag, conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.one_mul, Matrix.charpoly_diagonal]
  have hroots : B.charpoly.roots =
      Multiset.map (fun k ↦ φ (hA.eigenvalues₀ k)) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod (fun j : Fin N ↦ X - C (φ (hA.eigenvalues j))) Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    have hev : (fun j : Fin N ↦ φ (hA.eigenvalues j)) =
        (fun k ↦ φ (hA.eigenvalues₀ k)) ∘ e.symm := funext fun j ↦ by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [hev, ← Multiset.map_map]
    exact congrArg _ (congrArg Finset.val (Finset.map_univ_equiv e.symm))
  refine List.ofFn_inj.mp ?_
  rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map]
  have hre : RCLike.re ∘ (fun k ↦ φ (hA.eigenvalues₀ k)) = fun k ↦ φ (hA.eigenvalues₀ k) := rfl
  rw [hre]
  simp_rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact (hφ.comp_antitone hA.eigenvalues₀_antitone).sortedGE_ofFn

private lemma eigenvalues₀_map_ofReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hAC : (A.map Complex.ofReal).IsHermitian) :
    hAC.eigenvalues₀ = hA.eigenvalues₀ := by
  refine List.ofFn_inj.mp ?_
  rw [← hAC.sort_roots_charpoly_eq_eigenvalues₀, ← hA.sort_roots_charpoly_eq_eigenvalues₀]
  have hmap : A.map Complex.ofReal = A.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  have hcp : (A.map Complex.ofReal).charpoly =
      ∏ i : Fin N, (X - C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [hmap, Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hrootsC : (A.map Complex.ofReal).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ hA.eigenvalues) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod (fun i : Fin N ↦ X - C ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp
  rw [hrootsC, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Multiset.map_map]; rfl

/-- Increasingly ordered eigenvalue vector `λ_0 ≤ λ_1 ≤ … ≤ λ_{N-1}` of `2⁻¹ • (A + Aᵀ)`; when
`A.IsSymm`, these are the eigenvalues of `A` counted with multiplicity in nondecreasing order. -/
def orderedEigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  fun i ↦ (isHermitian_symmPart A).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i.rev)

/-- Definitional expansion of `ProbabilityTheory.orderedEigenvalues`. -/
theorem orderedEigenvalues_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    orderedEigenvalues A i =
      (Matrix.isHermitian_iff_isSymm.mpr (by
        ext a b
        simp [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
        ring : ((2 : ℝ)⁻¹ • (A + Aᵀ)).IsSymm)).eigenvalues₀
        (finCongr (Fintype.card_fin N).symm i.rev) := by rfl

private lemma orderedEigenvalues_eq_symmPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    orderedEigenvalues A i =
      (isHermitian_symmPart A).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i.rev) := rfl

/-- For symmetric `A`, `orderedEigenvalues A` reverses Mathlib's nonincreasing `eigenvalues₀`. -/
theorem orderedEigenvalues_eq_eigenvalues₀_rev {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (i : Fin N) :
    orderedEigenvalues A i =
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        (finCongr (Fintype.card_fin N).symm i.rev) := by
  rw [orderedEigenvalues_eq_symmPart,
    eigenvalues₀_eq_of_charpoly_eq_real _ _ (congrArg Matrix.charpoly (symmPart_eq_self hA))]

/-- `orderedEigenvalues` is invariant under matrix transpose. -/
@[simp, grind =] theorem orderedEigenvalues_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    orderedEigenvalues Aᵀ = orderedEigenvalues A := by
  have hsym : symmPart Aᵀ = symmPart A := by
    ext i j; simp only [symmPart_apply, transpose_apply]; ring
  funext i; rw [orderedEigenvalues_eq_symmPart, orderedEigenvalues_eq_symmPart,
    eigenvalues₀_eq_of_charpoly_eq_real _ _ (congrArg Matrix.charpoly hsym)]

/-- `orderedEigenvalues A` is nondecreasing (`Monotone`) for every real `N × N` matrix `A`. -/
theorem monotone_orderedEigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Monotone (orderedEigenvalues A) := fun _ _ hij ↦
  (isHermitian_symmPart A).eigenvalues₀_antitone (by simpa using Fin.rev_le_rev.mpr hij)

/-- `orderedEigenvalues` is globally continuous on `Matrix (Fin N) (Fin N) ℝ`. -/
@[fun_prop] theorem continuous_orderedEigenvalues (N : ℕ) :
    Continuous (orderedEigenvalues (N := N)) :=
  continuous_pi fun i ↦ (continuous_apply (finCongr (Fintype.card_fin N).symm i.rev)).comp
    (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (continuous_symmPart N) isHermitian_symmPart))

/-- `orderedEigenvalues` is Borel measurable on `Matrix (Fin N) (Fin N) ℝ`. -/
@[fun_prop] theorem measurable_orderedEigenvalues (N : ℕ) :
    Measurable (orderedEigenvalues (N := N)) := (continuous_orderedEigenvalues N).measurable

/-- Orthogonal conjugation preserves `orderedEigenvalues` for every `N × N` real matrix `A`. -/
@[simp] theorem orderedEigenvalues_conj_orthogonal {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    orderedEigenvalues
        ((O : Matrix (Fin N) (Fin N) ℝ) * A * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) =
      orderedEigenvalues A := by
  have hO : (O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp O.2
  have hsym : symmPart ((O : Matrix (Fin N) (Fin N) ℝ) * A * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) =
      (O : Matrix (Fin N) (Fin N) ℝ) * symmPart A * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    simp only [symmPart_def, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_add, ← Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcp : (symmPart ((O : Matrix (Fin N) (Fin N) ℝ) * A *
      (O : Matrix (Fin N) (Fin N) ℝ)ᵀ)).charpoly = (symmPart A).charpoly := by
    rw [hsym, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hO, Matrix.one_mul]
  funext i; rw [orderedEigenvalues_eq_symmPart, orderedEigenvalues_eq_symmPart,
    eigenvalues₀_eq_of_charpoly_eq_real _ _ hcp]

private def eigenReindexEquiv (N : ℕ) : Fin N ≃ Fin N :=
  (Fin.revPerm.trans (finCongr (Fintype.card_fin N).symm)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))

private lemma orderedEigenvalues_eq_eigenvalues_comp {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (i : Fin N) :
    orderedEigenvalues A i =
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues (eigenReindexEquiv N i) := by
  rw [orderedEigenvalues_eq_eigenvalues₀_rev hA i]
  exact ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues_apply_equivOfCardEq _).symm

/-- For symmetric `A`, the sum of `orderedEigenvalues A` equals `A.trace`. -/
theorem sum_orderedEigenvalues_eq_trace {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin N, orderedEigenvalues A i = A.trace := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  simp_rw [orderedEigenvalues_eq_eigenvalues_comp hA]
  rw [(eigenReindexEquiv N).sum_comp hH.eigenvalues]
  simpa using hH.trace_eq_sum_eigenvalues.symm

/-- For symmetric `A`, the product of `orderedEigenvalues A` equals `A.det`. -/
theorem prod_orderedEigenvalues_eq_det {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    ∏ i : Fin N, orderedEigenvalues A i = A.det := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  simp_rw [orderedEigenvalues_eq_eigenvalues_comp hA]
  rw [(eigenReindexEquiv N).prod_comp hH.eigenvalues]
  simpa using hH.det_eq_prod_eigenvalues.symm

/-- For symmetric `A`, `|∏ i, orderedEigenvalues A i| = |A.det|`. -/
theorem abs_prod_orderedEigenvalues_eq_abs_det {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) : |∏ i : Fin N, orderedEigenvalues A i| = |A.det| := by
  rw [prod_orderedEigenvalues_eq_det hA]

/-- For symmetric `A`, `∏ i, |orderedEigenvalues A i| = |A.det|`. -/
theorem prod_abs_orderedEigenvalues_eq_abs_det {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) : ∏ i : Fin N, |orderedEigenvalues A i| = |A.det| := by
  rw [← Finset.abs_prod, abs_prod_orderedEigenvalues_eq_abs_det hA]

/-- Shifting a symmetric matrix `A` by `t • 1` shifts every ordered eigenvalue by `t`. -/
theorem orderedEigenvalues_add_smul_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (t : ℝ) (i : Fin N) :
    orderedEigenvalues (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) i = orderedEigenvalues A i + t := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hAt : (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm := hA.add (Matrix.isSymm_one.smul t)
  rw [orderedEigenvalues_eq_eigenvalues₀_rev hAt i, orderedEigenvalues_eq_eigenvalues₀_rev hA i]
  have hspec : A = conjStarAlgAut ℝ _ hH.eigenvectorUnitary (diagonal hH.eigenvalues) :=
    hH.spectral_theorem
  have hdiag : A + t • (1 : Matrix (Fin N) (Fin N) ℝ) =
      conjStarAlgAut ℝ _ hH.eigenvectorUnitary (diagonal fun j ↦ hH.eigenvalues j + t) := by
    have hd : (diagonal fun j ↦ hH.eigenvalues j + t) =
        diagonal hH.eigenvalues + t • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hd, map_add, map_smul, map_one, ← hspec]
  exact congr_fun (eigenvalues₀_of_spectral_map hH (Matrix.isHermitian_iff_isSymm.mpr hAt)
    (fun x ↦ x + t) (fun _ _ h ↦ add_le_add_left h t) hdiag) _

/-- Subtracting `t • 1` from symmetric `A` subtracts `t` from every ordered eigenvalue. -/
theorem orderedEigenvalues_sub_smul_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (t : ℝ) (i : Fin N) :
    orderedEigenvalues (A - t • (1 : Matrix (Fin N) (Fin N) ℝ)) i = orderedEigenvalues A i - t := by
  rw [sub_eq_add_neg, ← neg_smul, orderedEigenvalues_add_smul_one hA (-t) i, sub_eq_add_neg]

/-- Scaling a symmetric matrix `A` by `r ≥ 0` scales every ordered eigenvalue by `r`. -/
theorem orderedEigenvalues_smul_of_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hA : A.IsSymm) (i : Fin N) :
    orderedEigenvalues (r • A) i = r * orderedEigenvalues A i := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hrA : (r • A).IsSymm := hA.smul r
  rw [orderedEigenvalues_eq_eigenvalues₀_rev hrA i, orderedEigenvalues_eq_eigenvalues₀_rev hA i]
  have hspec : A = conjStarAlgAut ℝ _ hH.eigenvectorUnitary (diagonal hH.eigenvalues) :=
    hH.spectral_theorem
  have hdiag : r • A =
      conjStarAlgAut ℝ _ hH.eigenvectorUnitary (diagonal fun j ↦ r * hH.eigenvalues j) := by
    have hd : (diagonal fun j ↦ r * hH.eigenvalues j) = r • diagonal hH.eigenvalues := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hd, map_smul, ← hspec]
  exact congr_fun (eigenvalues₀_of_spectral_map hH (Matrix.isHermitian_iff_isSymm.mpr hrA)
    (fun x ↦ r * x) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hr) hdiag) _

/-- At `A = 0`, every ordered eigenvalue vanishes. -/
@[simp, grind =] theorem orderedEigenvalues_zero {N : ℕ} (i : Fin N) :
    orderedEigenvalues (0 : Matrix (Fin N) (Fin N) ℝ) i = 0 := by
  simpa using orderedEigenvalues_smul_of_nonneg le_rfl (Matrix.isSymm_zero (n := Fin N) (α := ℝ)) i

/-- At `A = 1`, every ordered eigenvalue equals `1`. -/
@[simp, grind =] theorem orderedEigenvalues_one {N : ℕ} (i : Fin N) :
    orderedEigenvalues (1 : Matrix (Fin N) (Fin N) ℝ) i = 1 := by
  simpa using orderedEigenvalues_add_smul_one (Matrix.isSymm_zero (n := Fin N) (α := ℝ)) 1 i

/-- For symmetric `A`, all ordered eigenvalues are strictly negative iff `-A` is positive
definite. -/
theorem orderedEigenvalues_neg_iff_negDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (∀ i : Fin N, orderedEigenvalues A i < 0) ↔ (-A).PosDef := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hspec : A = conjStarAlgAut ℝ _ hH.eigenvectorUnitary (diagonal hH.eigenvalues) :=
    hH.spectral_theorem
  have hneg : -A =
      conjStarAlgAut ℝ _ hH.eigenvectorUnitary (diagonal fun j ↦ -hH.eigenvalues j) := by
    have hd : (diagonal fun j ↦ -hH.eigenvalues j) = -diagonal hH.eigenvalues := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hd, map_neg, ← hspec]
  rw [hneg, conjStarAlgAut_apply, IsUnit.posDef_star_right_conjugate_iff isUnit_coe,
    posDef_diagonal_iff]
  simp only [neg_pos]
  simp_rw [orderedEigenvalues_eq_eigenvalues_comp hA]
  exact ⟨fun h j ↦ by simpa using h ((eigenReindexEquiv N).symm j), fun h i ↦ h _⟩

/-- For `1 ≤ N`, all `orderedEigenvalues A` are `< 0` iff `orderedEigenvalues A ⟨N - 1, _⟩ < 0`. -/
theorem orderedEigenvalues_lt_zero_iff_last_lt_zero {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (∀ i : Fin N, orderedEigenvalues A i < 0) ↔
      orderedEigenvalues A ⟨N - 1, by omega⟩ < 0 :=
  ⟨fun h ↦ h ⟨N - 1, by omega⟩, fun h i ↦
    (monotone_orderedEigenvalues A (Fin.mk_le_mk.mpr (by omega))).trans_lt h⟩

/-- For `1 ≤ N` and symmetric `A`, `-A` is positive definite iff
`orderedEigenvalues A ⟨N - 1, _⟩ < 0`. -/
theorem neg_posDef_iff_orderedEigenvalues_last_lt_zero {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (-A).PosDef ↔ orderedEigenvalues A ⟨N - 1, by omega⟩ < 0 := by
  rw [← orderedEigenvalues_neg_iff_negDef hA, orderedEigenvalues_lt_zero_iff_last_lt_zero hN A]

/-! ### Section 2: `GOI(c)` matrix ensemble, parameter sharpness, uniqueness, and canonical model -/

/-- `N × N` Gaussian Orthogonally Invariant matrix predicate `GOI(c)` under `P`: jointly Gaussian,
pathwise symmetric, entrywise centered, with covariance
`𝔼[M_{ij} M_{kl}] = (δ_{ik} δ_{jl} + δ_{il} δ_{jk}) / 2 + c * δ_{ij} δ_{kl}`. -/
def IsGoiMatrix {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (c : ℝ)
    (M : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  HasGaussianLaw M P ∧ (∀ ω, (M ω).IsSymm) ∧ (∀ i j : Fin N, ∫ ω, M ω i j ∂P = 0) ∧
    ∀ i j k l : Fin N,
      ∫ ω, M ω i j * M ω k l ∂P =
        ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0)) / 2 +
          c * (if i = j ∧ k = l then (1 : ℝ) else 0)

/-- Definitional unfolding of `ProbabilityTheory.IsGoiMatrix`. -/
theorem isGoiMatrix_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (c : ℝ)
    (M : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    IsGoiMatrix c M P =
      (HasGaussianLaw M P ∧ (∀ ω, (M ω).IsSymm) ∧ (∀ i j : Fin N, ∫ ω, M ω i j ∂P = 0) ∧
        ∀ i j k l : Fin N, ∫ ω, M ω i j * M ω k l ∂P =
          ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0)) / 2 +
            c * (if i = j ∧ k = l then (1 : ℝ) else 0)) := by rfl

/-- Logical equivalence characterization of `ProbabilityTheory.IsGoiMatrix`. -/
@[simp, grind =] theorem isGoiMatrix_iff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (c : ℝ)
    (M : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    IsGoiMatrix c M P ↔
      HasGaussianLaw M P ∧ (∀ ω, (M ω).IsSymm) ∧ (∀ i j : Fin N, ∫ ω, M ω i j ∂P = 0) ∧
        ∀ i j k l : Fin N, ∫ ω, M ω i j * M ω k l ∂P =
          ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0)) / 2 +
            c * (if i = j ∧ k = l then (1 : ℝ) else 0) := by rfl

private def matrixToEuclidean (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin N × Fin N) where
  toLinearEquiv :=
    { toFun := fun A ↦ toLp 2 (fun p : Fin N × Fin N ↦ A p.1 p.2)
      invFun := fun x ↦ Matrix.of fun i j ↦ ofLp x (i, j)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
  continuous_invFun := continuous_matrix fun i j ↦
    (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

private def matrixEntryCLM (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (i, j)).comp (matrixToEuclidean N).toContinuousLinearMap

private def matrixTraceCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  ∑ i : Fin N, matrixEntryCLM N i i

private lemma matrixTraceCLM_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixTraceCLM N A = A.trace := by
  simp [matrixTraceCLM, Matrix.trace, matrixEntryCLM, matrixToEuclidean]

namespace IsGoiMatrix
section Accessors
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {c : ℝ}
  {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}

/-- Extract `HasGaussianLaw M P` from `IsGoiMatrix c M P`. -/
theorem hasGaussianLaw (h : IsGoiMatrix c M P) : HasGaussianLaw M P := h.1

/-- Extract pathwise symmetry `(M ω).IsSymm` from `IsGoiMatrix c M P`. -/
theorem isSymm (h : IsGoiMatrix c M P) (ω : Ω) : (M ω).IsSymm := h.2.1 ω

/-- Extract entrywise zero expectation from `IsGoiMatrix c M P`. -/
theorem integral_eq_zero (h : IsGoiMatrix c M P) (i j : Fin N) : ∫ ω, M ω i j ∂P = 0 := h.2.2.1 i j

/-- Extract the entrywise second-moment formula from `IsGoiMatrix c M P`. -/
theorem integral_mul_eq (h : IsGoiMatrix c M P) (i j k l : Fin N) :
    ∫ ω, M ω i j * M ω k l ∂P =
      ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0)) / 2 +
        c * (if i = j ∧ k = l then (1 : ℝ) else 0) := h.2.2.2 i j k l

/-- Any measure `P` supporting a `GOI(c)` matrix is a probability measure. -/
theorem isProbabilityMeasure (h : IsGoiMatrix c M P) : IsProbabilityMeasure P :=
  h.hasGaussianLaw.isProbabilityMeasure

/-- Every matrix entry `M · i j` has a real Gaussian law under `P`. -/
theorem hasGaussianLaw_entry (h : IsGoiMatrix c M P) (i j : Fin N) :
    HasGaussianLaw (fun ω ↦ M ω i j) P :=
  h.hasGaussianLaw.map_of_measurable (matrixEntryCLM N i j)
    (matrixEntryCLM N i j).continuous.measurable

/-- Every matrix entry `M · i j` belongs to `L^2(P)`. -/
theorem memLp_entry (h : IsGoiMatrix c M P) (i j : Fin N) : MemLp (fun ω ↦ M ω i j) 2 P :=
  (h.hasGaussianLaw_entry i j).memLp_two

/-- Every matrix entry `M · i j` is `P`-integrable. -/
theorem integrable_entry (h : IsGoiMatrix c M P) (i j : Fin N) : Integrable (fun ω ↦ M ω i j) P :=
  (h.hasGaussianLaw_entry i j).integrable

/-- Every product of two entries `M · i j * M · k l` is `P`-integrable. -/
theorem integrable_entry_mul (h : IsGoiMatrix c M P) (i j k l : Fin N) :
    Integrable (fun ω ↦ M ω i j * M ω k l) P :=
  (h.memLp_entry i j).integrable_mul (h.memLp_entry k l)

/-- The matrix trace `ω ↦ (M ω).trace` has a real Gaussian law under `P`. -/
theorem hasGaussianLaw_trace (h : IsGoiMatrix c M P) : HasGaussianLaw (fun ω ↦ (M ω).trace) P := by
  simpa only [Function.comp_def, matrixTraceCLM_apply] using
    h.hasGaussianLaw.map_of_measurable (matrixTraceCLM N) (matrixTraceCLM N).continuous.measurable

/-- The matrix trace `ω ↦ (M ω).trace` belongs to `L^2(P)`. -/
theorem memLp_trace (h : IsGoiMatrix c M P) : MemLp (fun ω ↦ (M ω).trace) 2 P :=
  h.hasGaussianLaw_trace.memLp_two

/-- The trace of a `GOI(c)` matrix has expectation `0`. -/
theorem integral_trace_eq_zero (h : IsGoiMatrix c M P) : ∫ ω, (M ω).trace ∂P = 0 := by
  simp_rw [Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ h.integrable_entry i i]
  simp [h.integral_eq_zero]

/-- **Trace second moment of `GOI(c)`**: `𝔼[(tr M)^2] = N * (1 + N * c)`. -/
theorem integral_trace_sq_eq (h : IsGoiMatrix c M P) :
    ∫ ω, ((M ω).trace) ^ 2 ∂P = (N : ℝ) * (1 + (N : ℝ) * c) := by
  have hexp : (fun ω ↦ ((M ω).trace) ^ 2) =
      fun ω ↦ ∑ i : Fin N, ∑ k : Fin N, M ω i i * M ω k k := by
    funext ω; simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ h.integrable_entry_mul i i k k]
  have hrow (i : Fin N) : ∫ ω, (∑ k : Fin N, M ω i i * M ω k k) ∂P = 1 + (N : ℝ) * c := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ h.integrable_entry_mul i i k k]
    have hterm (k : Fin N) : ∫ ω, M ω i i * M ω k k ∂P = (if i = k then (1 : ℝ) else 0) + c := by
      rw [h.integral_mul_eq i i k k]; by_cases hik : i = k <;> simp [hik]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Sharp parameter necessity**: if `1 ≤ N` and `IsGoiMatrix c M P`, then `0 ≤ 1 + N * c`. -/
theorem one_add_mul_nonneg (hN : 1 ≤ N) (h : IsGoiMatrix c M P) : 0 ≤ 1 + (N : ℝ) * c := by
  have hnn : 0 ≤ ∫ ω, ((M ω).trace) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [h.integral_trace_sq_eq] at hnn
  exact nonneg_of_mul_nonneg_right hnn (Nat.cast_pos.mpr hN)

/-- Equivalent form of `one_add_mul_nonneg`: for `1 ≤ N`, `IsGoiMatrix c M P` implies `-N⁻¹ ≤ c`. -/
theorem neg_inv_le (hN : 1 ≤ N) (h : IsGoiMatrix c M P) : -(N : ℝ)⁻¹ ≤ c := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmul := mul_nonneg (inv_nonneg.mpr hNpos.le) (h.one_add_mul_nonneg hN)
  have hsimp : (N : ℝ)⁻¹ * (1 + (N : ℝ) * c) = (N : ℝ)⁻¹ + c := by field_simp [hNpos.ne']
  rw [hsimp] at hmul; linarith

/-- **Boundary degeneracy at `1 + N * c = 0`**: any `GOI(c)` matrix with `1 + N * c = 0` is
`P`-almost surely traceless. -/
theorem ae_trace_eq_zero_of_one_add_mul_eq_zero (h : IsGoiMatrix c M P)
    (hc : 1 + (N : ℝ) * c = 0) : ∀ᵐ ω ∂P, (M ω).trace = 0 := by
  have hint0 : ∫ ω, ((M ω).trace) ^ 2 ∂P = 0 := by rw [h.integral_trace_sq_eq, hc, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    h.memLp_trace.integrable_sq).mp hint0
  filter_upwards [hae] with ω hω using sq_eq_zero_iff.mp hω
end Accessors
end IsGoiMatrix

/-- If `1 ≤ N` and `1 + N * c < 0`, no random matrix on any measurable space satisfies `GOI(c)`. -/
theorem not_isGoiMatrix_of_one_add_mul_lt_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {c : ℝ}
    (hN : 1 ≤ N) (hc : 1 + (N : ℝ) * c < 0) (M : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    ¬ IsGoiMatrix c M P := fun h ↦ (not_le_of_gt hc) (h.one_add_mul_nonneg hN)

/-- If `1 ≤ N` and `c < -N⁻¹`, no random matrix on any measurable space satisfies `GOI(c)`. -/
theorem not_isGoiMatrix_of_lt_neg_inv {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {c : ℝ}
    (hN : 1 ≤ N) (hc : c < -(N : ℝ)⁻¹) (M : Ω → Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) :
    ¬ IsGoiMatrix c M P := fun h ↦ (not_le_of_gt hc) (h.neg_inv_le hN)

private lemma charFun_map_matrixToEuclidean_of_isGoiMatrix {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {c : ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (h : IsGoiMatrix c M P) (t : EuclideanSpace ℝ (Fin N × Fin N)) :
    charFun (P.map (matrixToEuclidean N ∘ M)) t =
      Complex.exp (-((∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
        ofLp t p * ofLp t q *
          (((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℝ) else 0) +
            (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℝ) else 0)) / 2 +
            c * (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0)) : ℝ) : ℂ) / 2) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let e := matrixToEuclidean N
  have hY : HasGaussianLaw (e ∘ M) P :=
    h.hasGaussianLaw.map_of_measurable e.toContinuousLinearMap e.continuous.measurable
  rw [hY.charFun_map_eq t]
  have hinner (ω : Ω) : ⟪t, (e ∘ M) ω⟫ = ∑ p : Fin N × Fin N, ofLp t p * M ω p.1 p.2 := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hmean : ∫ ω, ⟪t, (e ∘ M) ω⟫ ∂P = 0 := by
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ fun p _ ↦
      (h.integrable_entry p.1 p.2).const_mul (ofLp t p)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_const_mul, h.integral_eq_zero p.1 p.2, mul_zero]
  have hmem : MemLp (fun ω ↦ ⟪t, (e ∘ M) ω⟫) 2 P := by
    simp_rw [hinner]
    exact memLp_finsetSum Finset.univ fun p _ ↦ (h.memLp_entry p.1 p.2).const_mul (ofLp t p)
  have hvar : Var[fun ω ↦ ⟪t, (e ∘ M) ω⟫; P] =
      ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N, ofLp t p * ofLp t q *
        (((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℝ) else 0) +
          (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℝ) else 0)) / 2 +
          c * (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0)) := by
    rw [variance_eq_integral hmem.aemeasurable, hmean]; simp only [sub_zero]
    have hsq : (fun ω ↦ ⟪t, (e ∘ M) ω⟫ ^ 2) = fun ω ↦ ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
        (ofLp t p * ofLp t q) * (M ω p.1 p.2 * M ω q.1 q.2) := by
      funext ω; rw [hinner ω, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsq, integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦
        (h.integrable_entry_mul p.1 p.2 q.1 q.2).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun q _ ↦
      (h.integrable_entry_mul p.1 p.2 q.1 q.2).const_mul _]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul, h.integral_mul_eq p.1 p.2 q.1 q.2]
  rw [hmean, hvar]; simp [neg_div]

namespace IsGoiMatrix

/-- **Uniqueness of the `GOI(c)` matrix distribution**: any two `GOI(c)` random matrices (possibly
on different measurable spaces) have identical pushforward laws on `Matrix (Fin N) (Fin N) ℝ`. -/
theorem map_eq {N : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {c : ℝ}
    {M₁ : Ω₁ → Matrix (Fin N) (Fin N) ℝ} {P₁ : Measure Ω₁}
    {M₂ : Ω₂ → Matrix (Fin N) (Fin N) ℝ} {P₂ : Measure Ω₂}
    (h₁ : IsGoiMatrix c M₁ P₁) (h₂ : IsGoiMatrix c M₂ P₂) :
    P₁.map M₁ = P₂.map M₂ := by
  have _ : IsProbabilityMeasure P₁ := h₁.isProbabilityMeasure
  have _ : IsProbabilityMeasure P₂ := h₂.isProbabilityMeasure
  let e := matrixToEuclidean N
  have heuc_eq : P₁.map (e ∘ M₁) = P₂.map (e ∘ M₂) := by
    have _ := (h₁.hasGaussianLaw.map_of_measurable e.toContinuousLinearMap
      e.continuous.measurable).isGaussian_map
    have _ := (h₂.hasGaussianLaw.map_of_measurable e.toContinuousLinearMap
      e.continuous.measurable).isGaussian_map
    apply Measure.ext_of_charFun; ext t
    rw [charFun_map_matrixToEuclidean_of_isGoiMatrix h₁ t,
      charFun_map_matrixToEuclidean_of_isGoiMatrix h₂ t]
  have hback1 : (P₁.map (e ∘ M₁)).map e.symm = P₁.map M₁ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.symm.continuous.measurable.aemeasurable
      (e.continuous.measurable.aemeasurable.comp_aemeasurable h₁.hasGaussianLaw.aemeasurable)]
    congr 1
  have hback2 : (P₂.map (e ∘ M₂)).map e.symm = P₂.map M₂ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.symm.continuous.measurable.aemeasurable
      (e.continuous.measurable.aemeasurable.comp_aemeasurable h₂.hasGaussianLaw.aemeasurable)]
    congr 1
  rw [← hback1, heuc_eq, hback2]

/-- Transfer `IsGoiMatrix c` to any pathwise symmetric random matrix sharing the pushforward law of
a `GOI(c)` matrix. -/
theorem of_map_eq {N : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {c : ℝ}
    {M₁ : Ω₁ → Matrix (Fin N) (Fin N) ℝ} {P₁ : Measure Ω₁}
    {M₂ : Ω₂ → Matrix (Fin N) (Fin N) ℝ} {P₂ : Measure Ω₂}
    (h₁ : IsGoiMatrix c M₁ P₁) (h₂_ae : AEMeasurable M₂ P₂)
    (h₂_symm : ∀ ω, (M₂ ω).IsSymm) (hmap : P₂.map M₂ = P₁.map M₁) :
    IsGoiMatrix c M₂ P₂ := by
  refine ⟨⟨h₂_ae, by rw [hmap]; exact h₁.hasGaussianLaw.isGaussian_map⟩, h₂_symm,
    fun i j ↦ ?_, fun i j k l ↦ ?_⟩
  · have hm : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A i j) := Matrix.measurable_apply
    rw [← integral_map h₂_ae hm.aestronglyMeasurable, hmap,
      integral_map h₁.hasGaussianLaw.aemeasurable hm.aestronglyMeasurable]
    exact h₁.integral_eq_zero i j
  · have hm : Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ A i j * A k l) :=
      Matrix.measurable_apply.mul Matrix.measurable_apply
    rw [← integral_map h₂_ae hm.aestronglyMeasurable, hmap,
      integral_map h₁.hasGaussianLaw.aemeasurable hm.aestronglyMeasurable]
    exact h₁.integral_mul_eq i j k l

/-- **Mean-mode deformation from `GOI(0)` to `GOI(c)`**: if `G` satisfies `IsGoiMatrix 0 G P` and
`0 ≤ 1 + N * c`, shifting `G` by `((√(1 + N * c) - 1) * N⁻¹ * tr(G)) • 1` yields `GOI(c)`. -/
theorem add_smul_trace_one {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {c : ℝ}
    {G : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (hG : IsGoiMatrix 0 G P) (hc : 0 ≤ 1 + (N : ℝ) * c) :
    IsGoiMatrix c (fun ω ↦ G ω +
      ((Real.sqrt (1 + (N : ℝ) * c) - 1) * (N : ℝ)⁻¹ * (G ω).trace) •
        (1 : Matrix (Fin N) (Fin N) ℝ)) P := by
  by_cases hN0 : N = 0
  · subst hN0
    have heq : (fun ω ↦ G ω +
        ((Real.sqrt (1 + ((0 : ℕ) : ℝ) * c) - 1) * ((0 : ℕ) : ℝ)⁻¹ * (G ω).trace) •
          (1 : Matrix (Fin 0) (Fin 0) ℝ)) = G := by funext ω; simp
    rw [heq]; exact ⟨hG.hasGaussianLaw, hG.isSymm, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    set α : ℝ := Real.sqrt (1 + (N : ℝ) * c)
    set β : ℝ := (α - 1) * (N : ℝ)⁻¹
    let defCLM : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
      ContinuousLinearMap.id ℝ _ + (β • matrixTraceCLM N).smulRight (1 : Matrix (Fin N) (Fin N) ℝ)
    have hfun : (fun ω ↦ G ω + (β * (G ω).trace) • (1 : Matrix (Fin N) (Fin N) ℝ)) =
        defCLM ∘ G := funext fun ω ↦ by simp [defCLM, matrixTraceCLM_apply]
    have hM_gauss : HasGaussianLaw
        (fun ω ↦ G ω + (β * (G ω).trace) • (1 : Matrix (Fin N) (Fin N) ℝ)) P := by
      rw [hfun]
      exact hG.hasGaussianLaw.map_of_measurable defCLM defCLM.continuous.measurable
    refine ⟨hM_gauss, fun ω ↦ (hG.isSymm ω).add (Matrix.isSymm_one.smul _), ?_, ?_⟩
    · intro i j
      have hentry : (fun ω ↦ (G ω + (β * (G ω).trace) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j) =
          fun ω ↦ G ω i j + (β * (1 : Matrix (Fin N) (Fin N) ℝ) i j) * (G ω).trace := by
        funext ω; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hentry, integral_add (hG.integrable_entry i j)
        (hG.hasGaussianLaw_trace.integrable.const_mul _),
        hG.integral_eq_zero i j, integral_const_mul, hG.integral_trace_eq_zero, mul_zero, add_zero]
    · intro i j k l
      have hG_tr (a b : Fin N) : ∫ ω, G ω a b * (G ω).trace ∂P = if a = b then 1 else 0 := by
        have hexp : (fun ω ↦ G ω a b * (G ω).trace) = fun ω ↦ ∑ r : Fin N, G ω a b * G ω r r := by
          funext ω; simp [Matrix.trace, Finset.mul_sum]
        rw [hexp, integral_finsetSum Finset.univ fun r _ ↦ hG.integrable_entry_mul a b r r]
        by_cases hab : a = b
        · subst hab
          have ht (r : Fin N) : ∫ ω, G ω a a * G ω r r ∂P = if a = r then 1 else 0 := by
            rw [hG.integral_mul_eq a a r r]; by_cases har : a = r <;> simp [har]
          simp_rw [ht]; simp
        · have ht (r : Fin N) : ∫ ω, G ω a b * G ω r r ∂P = 0 := by
            rw [hG.integral_mul_eq a b r r]
            have hnr : ¬ (a = r ∧ b = r) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
            simp [hnr]
          simp_rw [ht]; simp [hab]
      have htr_sq : ∫ ω, ((G ω).trace) ^ 2 ∂P = (N : ℝ) := by simpa using hG.integral_trace_sq_eq
      set δij : ℝ := if i = j then 1 else 0; set δkl : ℝ := if k = l then 1 else 0
      have hone_ij : (1 : Matrix (Fin N) (Fin N) ℝ) i j = δij := by simp [Matrix.one_apply, δij]
      have hone_kl : (1 : Matrix (Fin N) (Fin N) ℝ) k l = δkl := by simp [Matrix.one_apply, δkl]
      let f1 : Ω → ℝ := fun ω ↦ G ω i j * G ω k l
      let f2 : Ω → ℝ := fun ω ↦ (β * δkl) * (G ω i j * (G ω).trace)
      let f3 : Ω → ℝ := fun ω ↦ (β * δij) * (G ω k l * (G ω).trace)
      let f4 : Ω → ℝ := fun ω ↦ (β ^ 2 * δij * δkl) * ((G ω).trace) ^ 2
      have hexp : (fun ω ↦ (G ω + (β * (G ω).trace) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j *
          (G ω + (β * (G ω).trace) • (1 : Matrix (Fin N) (Fin N) ℝ)) k l) =
          (f1 + f2) + (f3 + f4) := by
        funext ω; simp only [f1, f2, f3, f4, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, hone_ij, hone_kl]; ring
      have hi1 : Integrable f1 P := hG.integrable_entry_mul i j k l
      have hi2 : Integrable f2 P :=
        ((hG.memLp_entry i j).integrable_mul hG.memLp_trace).const_mul (β * δkl)
      have hi3 : Integrable f3 P :=
        ((hG.memLp_entry k l).integrable_mul hG.memLp_trace).const_mul (β * δij)
      have hi4 : Integrable f4 P := hG.memLp_trace.integrable_sq.const_mul (β ^ 2 * δij * δkl)
      have hadd := (integral_add (hi1.add hi2) (hi3.add hi4)).trans
        (congrArg₂ (· + ·) (integral_add hi1 hi2) (integral_add hi3 hi4))
      rw [hexp]; refine hadd.trans ?_
      dsimp only [f1, f2, f3, f4]
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        hG.integral_mul_eq i j k l, hG_tr i j, hG_tr k l, htr_sq]
      have hβ_quad : 2 * β + (N : ℝ) * β ^ 2 = c := by
        have hNβ : (N : ℝ) * β = α - 1 := by simp only [β]; field_simp [hNpos.ne']
        have hcalc : (N : ℝ) * (2 * β + (N : ℝ) * β ^ 2) = α ^ 2 - 1 := by
          linear_combination (2 + (N : ℝ) * β + α - 1) * hNβ
        rw [Real.sq_sqrt hc] at hcalc
        exact mul_left_cancel₀ hNpos.ne' (by linarith)
      have hδ_mul : δij * δkl = if i = j ∧ k = l then (1 : ℝ) else 0 := by
        simp only [δij, δkl]; by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
      linear_combination (δij * δkl) * hβ_quad + c * hδ_mul

end IsGoiMatrix

/-- Canonical `N × N` standard real symmetric GOE (`GOI(0)`) matrix
`(√2)⁻¹ • unscaledGoeMatrixReal N g`. -/
def stdGoeMatrixReal (N : ℕ) (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Real.sqrt 2)⁻¹ • unscaledGoeMatrixReal N g

/-- Definitional expansion of `ProbabilityTheory.stdGoeMatrixReal`. -/
theorem stdGoeMatrixReal_def (N : ℕ) (g : Fin N × Fin N → ℝ) :
    stdGoeMatrixReal N g = (Real.sqrt 2)⁻¹ • unscaledGoeMatrixReal N g := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.stdGoeMatrixReal`. -/
@[simp, grind =] theorem stdGoeMatrixReal_apply (N : ℕ) (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    stdGoeMatrixReal N g i j =
      if i = j then g (i, i)
      else if i < j then (Real.sqrt 2)⁻¹ * g (i, j)
      else (Real.sqrt 2)⁻¹ * g (j, i) := by
  rw [stdGoeMatrixReal_def, Matrix.smul_apply, unscaledGoeMatrixReal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  · by_cases hlt : i < j <;> simp [hij, hlt]

/-- Every sample of `stdGoeMatrixReal N` is symmetric. -/
theorem isSymm_stdGoeMatrixReal (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (stdGoeMatrixReal N g).IsSymm := (isHermitian_unscaledGoeMatrixReal N g).isSymm.smul _

private lemma min_max_eq_iff_fin {N : ℕ} (i j k l : Fin N) :
    (min i j, max i j) = (min k l, max k l) ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  simp only [Prod.mk.injEq, Fin.ext_iff]
  change min i.val j.val = min k.val l.val ∧ max i.val j.val = max k.val l.val ↔ _
  omega

/-- `stdGoeMatrixReal N` satisfies `IsGoiMatrix 0` under `gaussianMatrixMeasure N` for all `N`. -/
theorem isGoiMatrix_stdGoeMatrixReal (N : ℕ) :
    IsGoiMatrix 0 (stdGoeMatrixReal N) (gaussianMatrixMeasure N) := by
  have hlaw_euc : HasLaw (toLp 2 : (Fin N × Fin N → ℝ) → EuclideanSpace ℝ (Fin N × Fin N))
      (stdGaussian (EuclideanSpace ℝ (Fin N × Fin N))) (gaussianMatrixMeasure N) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable,
      by rw [gaussianMatrixMeasure_def, map_pi_eq_stdGaussian]⟩
  let goeCLM : EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun x ↦ stdGoeMatrixReal N (ofLp x)
      map_add' := fun x y ↦ by
        ext i j; simp only [stdGoeMatrixReal_apply, Matrix.add_apply, ofLp_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r x ↦ by
        ext i j; simp only [stdGoeMatrixReal_apply, Matrix.smul_apply, ofLp_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      cont := continuous_matrix fun i j ↦ by
        simp only [stdGoeMatrixReal_apply]; split_ifs
        · exact (continuous_apply (i, i)).comp (PiLp.continuous_ofLp 2 _)
        · exact continuous_const.mul ((continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _))
        · exact continuous_const.mul ((continuous_apply (j, i)).comp (PiLp.continuous_ofLp 2 _)) }
  have hcoord_zero (p : Fin N × Fin N) : ∫ g, g p ∂gaussianMatrixMeasure N = 0 := by
    rw [(hasLaw_eval_gaussianMatrixMeasure N p).integral_eq, integral_id_gaussianReal]
  have hcoord_mul (p q : Fin N × Fin N) :
      ∫ g, g p * g q ∂gaussianMatrixMeasure N = if p = q then 1 else 0 := by
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, ← sq]
      exact ((hasLaw_eval_gaussianMatrixMeasure N p).integral_comp (f := fun x : ℝ ↦ x ^ 2)
        (measurable_id.pow_const 2).aestronglyMeasurable).trans
          (by rw [integral_sq_gaussianReal]; simp)
    · rw [ite_eq_right hpq]
      have hind := (iIndepFun_eval_gaussianMatrixMeasure N).indepFun hpq
      simpa only [Pi.mul_apply, hcoord_zero p, zero_mul] using hind.integral_mul_eq_mul_integral
        (measurable_pi_apply p).aestronglyMeasurable (measurable_pi_apply q).aestronglyMeasurable
  have hentry_rep (i j : Fin N) (g : Fin N × Fin N → ℝ) :
      stdGoeMatrixReal N g i j =
        (if i = j then 1 else (Real.sqrt 2)⁻¹) * g (min i j, max i j) := by
    rw [stdGoeMatrixReal_apply]; rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, hlt.ne, min_eq_left hlt.le, max_eq_right hlt.le]
    · simp
    · simp [hgt.ne', hgt.not_gt, min_eq_right hgt.le, max_eq_left hgt.le]
  refine ⟨hlaw_euc.hasGaussianLaw.map_of_measurable goeCLM goeCLM.continuous.measurable,
    isSymm_stdGoeMatrixReal N, fun i j ↦ ?_, fun i j k l ↦ ?_⟩
  · simp_rw [hentry_rep i j]; rw [integral_const_mul, hcoord_zero, mul_zero]
  · have hmul_rep : (fun g ↦ stdGoeMatrixReal N g i j * stdGoeMatrixReal N g k l) =
        fun g ↦ ((if i = j then 1 else (Real.sqrt 2)⁻¹) *
          (if k = l then 1 else (Real.sqrt 2)⁻¹)) *
          (g (min i j, max i j) * g (min k l, max k l)) := by
      funext g; rw [hentry_rep i j g, hentry_rep k l g]; ring
    rw [hmul_rep, integral_const_mul, hcoord_mul]
    have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
    by_cases hmm : (min i j, max i j) = (min k l, max k l)
    · rw [ite_eq_left hmm]; have hor := (min_max_eq_iff_fin i j k l).mp hmm
      rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne k l with rfl | hkl
      · rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · exfalso; rcases hor with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact hkl (by simp [h])
      · exfalso; rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hij (h1.trans h2.symm)
      · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hij, hs2]
        · simp [hij, hij.symm, hs2]
    · rw [ite_eq_right hmm]
      have h1 : ¬ (i = k ∧ j = l) := fun h ↦ hmm ((min_max_eq_iff_fin i j k l).mpr (.inl h))
      have h2 : ¬ (i = l ∧ j = k) := fun h ↦ hmm ((min_max_eq_iff_fin i j k l).mpr (.inr h))
      simp [h1, h2]

/-- Canonical `N × N` `GOI(c)` random matrix on `Fin N × Fin N → ℝ` obtained from
`stdGoeMatrixReal N` by `G + ((√(1 + N * c) - 1) * N⁻¹ * tr(G)) • 1`. -/
def canonicalGoiMatrix (N : ℕ) (c : ℝ) (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  stdGoeMatrixReal N g +
    ((Real.sqrt (1 + (N : ℝ) * c) - 1) * (N : ℝ)⁻¹ * (stdGoeMatrixReal N g).trace) •
      (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional expansion of `ProbabilityTheory.canonicalGoiMatrix`. -/
theorem canonicalGoiMatrix_def (N : ℕ) (c : ℝ) (g : Fin N × Fin N → ℝ) :
    canonicalGoiMatrix N c g = stdGoeMatrixReal N g +
      ((Real.sqrt (1 + (N : ℝ) * c) - 1) * (N : ℝ)⁻¹ * (stdGoeMatrixReal N g).trace) •
        (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.canonicalGoiMatrix`. -/
@[simp, grind =] theorem canonicalGoiMatrix_apply (N : ℕ) (c : ℝ) (g : Fin N × Fin N → ℝ)
    (i j : Fin N) : canonicalGoiMatrix N c g i j = stdGoeMatrixReal N g i j +
      if i = j then (Real.sqrt (1 + (N : ℝ) * c) - 1) * (N : ℝ)⁻¹ * (stdGoeMatrixReal N g).trace
      else 0 := by
  rw [canonicalGoiMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

/-- At `c = 0`, `canonicalGoiMatrix N 0` coincides identically with `stdGoeMatrixReal N`. -/
@[simp, grind =] theorem canonicalGoiMatrix_zero_param (N : ℕ) (g : Fin N × Fin N → ℝ) :
    canonicalGoiMatrix N 0 g = stdGoeMatrixReal N g := by simp [canonicalGoiMatrix_def]

/-- Every sample of `canonicalGoiMatrix N c` is symmetric. -/
theorem isSymm_canonicalGoiMatrix (N : ℕ) (c : ℝ) (g : Fin N × Fin N → ℝ) :
    (canonicalGoiMatrix N c g).IsSymm :=
  (isSymm_stdGoeMatrixReal N g).add (Matrix.isSymm_one.smul _)

/-- **Canonical `GOI(c)` realization** for all `N : ℕ` and `0 ≤ 1 + N * c`. -/
theorem isGoiMatrix_canonicalGoiMatrix (N : ℕ) {c : ℝ} (hc : 0 ≤ 1 + (N : ℝ) * c) :
    IsGoiMatrix c (canonicalGoiMatrix N c) (gaussianMatrixMeasure N) :=
  (isGoiMatrix_stdGoeMatrixReal N).add_smul_trace_one hc

namespace IsGoiMatrix

/-- Orthogonal conjugation preserves the matrix distribution of any `GOI(c)` random matrix. -/
theorem map_conj_orthogonal_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {c : ℝ}
    {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (h : IsGoiMatrix c M P) (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    P.map (fun ω ↦ (O : Matrix (Fin N) (Fin N) ℝ) * M ω * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) =
      P.map M := by
  by_cases hN0 : N = 0
  · subst hN0; congr 1; funext ω; exact Subsingleton.elim _ _
  · have hc : 0 ≤ 1 + (N : ℝ) * c := h.one_add_mul_nonneg (Nat.one_le_iff_ne_zero.mpr hN0)
    let U : Matrix (Fin N) (Fin N) ℝ := O
    have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp O.2
    have hUU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp O.2
    set β : ℝ := (Real.sqrt (1 + (N : ℝ) * c) - 1) * (N : ℝ)⁻¹
    let conjMap : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ := fun A ↦ U * A * Uᵀ
    have hconj_meas : Measurable conjMap := (continuous_matrix fun i j ↦ by
      simp only [conjMap, Matrix.mul_apply, transpose_apply]; fun_prop).measurable
    let defMap : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
      fun A ↦ (Real.sqrt 2)⁻¹ • A + (β * ((Real.sqrt 2)⁻¹ • A).trace) • 1
    have hdef_meas : Measurable defMap := (continuous_matrix fun i j ↦ by
      simp only [defMap, Matrix.add_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.one_apply, smul_eq_mul]; fun_prop).measurable
    have hcomm (A : Matrix (Fin N) (Fin N) ℝ) : conjMap (defMap A) = defMap (conjMap A) := by
      have htr : ((Real.sqrt 2)⁻¹ • (U * A * Uᵀ)).trace = ((Real.sqrt 2)⁻¹ • A).trace := by
        rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          hUU', Matrix.one_mul]
      simp only [conjMap, defMap, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hUU, htr]
    have hun_meas : Measurable (unscaledGoeMatrixReal N) :=
      (continuous_unscaledGoeMatrixReal N).measurable
    have hlhs : P.map (conjMap ∘ M) =
        (gaussianMatrixMeasure N).map (conjMap ∘ defMap ∘ unscaledGoeMatrixReal N) := by
      rw [← AEMeasurable.map_map_of_aemeasurable hconj_meas.aemeasurable
          h.hasGaussianLaw.aemeasurable, h.map_eq (isGoiMatrix_canonicalGoiMatrix N hc),
        show canonicalGoiMatrix N c = defMap ∘ unscaledGoeMatrixReal N from rfl,
        Measure.map_map hconj_meas (hdef_meas.comp hun_meas)]
    have hrhs : P.map M = ((gaussianMatrixMeasure N).map (unscaledGoeMatrixReal N)).map defMap := by
      rw [h.map_eq (isGoiMatrix_canonicalGoiMatrix N hc),
        show canonicalGoiMatrix N c = defMap ∘ unscaledGoeMatrixReal N from rfl,
        Measure.map_map hdef_meas hun_meas]
    change P.map (conjMap ∘ M) = P.map M
    rw [hlhs, hrhs, show conjMap ∘ defMap ∘ unscaledGoeMatrixReal N =
        defMap ∘ (conjMap ∘ unscaledGoeMatrixReal N) from funext fun g ↦ hcomm _,
      ← Measure.map_map hdef_meas (hconj_meas.comp hun_meas)]
    exact congrArg (fun μ ↦ μ.map defMap) (map_unscaledGoeMatrixReal_conj_orthogonal O)

/-- **Orthogonal conjugation invariance of `GOI(c)`**: conjugating any `GOI(c)` matrix `M` by
`O ∈ O(N)` preserves `IsGoiMatrix c`. -/
theorem conj_orthogonal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {c : ℝ}
    {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (h : IsGoiMatrix c M P) (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    IsGoiMatrix c
      (fun ω ↦ (O : Matrix (Fin N) (Fin N) ℝ) * M ω * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) P := by
  let conjMap : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun A ↦ (O : Matrix (Fin N) (Fin N) ℝ) * A * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ
  have hconj_meas : Measurable conjMap := (continuous_matrix fun i j ↦ by
    simp only [conjMap, Matrix.mul_apply, transpose_apply]; fun_prop).measurable
  refine h.of_map_eq (hconj_meas.aemeasurable.comp_aemeasurable h.hasGaussianLaw.aemeasurable)
    (fun ω ↦ ?_) (h.map_conj_orthogonal_eq O)
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (h.isSymm ω).eq,
    Matrix.mul_assoc]

end IsGoiMatrix

/-! ### Section 3: Mean-mode isomorphism, `goiOrderedDensity`, and ordered eigenvalue theorem -/

/-- Mean-mode continuous linear endomorphism `Φ_r x i = x i + (r - 1) * N⁻¹ * ∑ j, x j`. -/
def meanModeMap (N : ℕ) (r : ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin N → ℝ) +
    (((r - 1) * (N : ℝ)⁻¹) • ∑ j : Fin N, ContinuousLinearMap.proj (R := ℝ) j).smulRight
      (fun _ : Fin N ↦ (1 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.meanModeMap`. -/
theorem meanModeMap_def (N : ℕ) (r : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    meanModeMap N r x i = x i + (r - 1) * (N : ℝ)⁻¹ * ∑ j : Fin N, x j := by simp [meanModeMap]

/-- Coordinatewise evaluation of `ProbabilityTheory.meanModeMap`. -/
@[simp, grind =] theorem meanModeMap_apply (N : ℕ) (r : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    meanModeMap N r x i = x i + (r - 1) * (N : ℝ)⁻¹ * ∑ j : Fin N, x j := meanModeMap_def N r x i

/-- At `r = 1`, `meanModeMap N 1` is the identity map on `Fin N → ℝ`. -/
@[simp] theorem meanModeMap_one (N : ℕ) (x : Fin N → ℝ) : meanModeMap N 1 x = x := by ext i; simp

/-- For `1 ≤ N`, summing `meanModeMap N r x` multiplies `∑ i, x i` by `r`. -/
theorem sum_meanModeMap {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (x : Fin N → ℝ) :
    ∑ i : Fin N, meanModeMap N r x i = r * ∑ i : Fin N, x i := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [meanModeMap_apply]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]; ring

/-- Multiplicative composition law for `meanModeMap`: `Φ_r (Φ_s x) = Φ_{r * s} x` for `1 ≤ N`. -/
theorem meanModeMap_comp {N : ℕ} (hN : 1 ≤ N) (r s : ℝ) (x : Fin N → ℝ) :
    meanModeMap N r (meanModeMap N s x) = meanModeMap N (r * s) x := by
  ext i; rw [meanModeMap_apply, sum_meanModeMap hN s x, meanModeMap_apply, meanModeMap_apply]; ring

/-- Pairwise differences are preserved identically by `meanModeMap N r`. -/
theorem meanModeMap_sub_meanModeMap (N : ℕ) (r : ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    meanModeMap N r x i - meanModeMap N r x j = x i - x j := by simp only [meanModeMap_apply]; ring

/-- `meanModeMap N r` preserves strict monotonicity for every `r : ℝ`. -/
@[simp] theorem strictMono_meanModeMap_iff {N : ℕ} (r : ℝ) (x : Fin N → ℝ) :
    StrictMono (meanModeMap N r x) ↔ StrictMono x :=
  ⟨fun h _ _ hij ↦ by have := h hij; simp only [meanModeMap_apply] at this; linarith,
    fun h _ _ hij ↦ by have := h hij; simp only [meanModeMap_apply]; linarith⟩

/-- `meanModeMap N r` preserves monotonicity (`Monotone`) for every `r : ℝ`. -/
@[simp] theorem monotone_meanModeMap_iff {N : ℕ} (r : ℝ) (x : Fin N → ℝ) :
    Monotone (meanModeMap N r x) ↔ Monotone x :=
  ⟨fun h _ _ hij ↦ by have := h hij; simp only [meanModeMap_apply] at this; linarith,
    fun h _ _ hij ↦ by have := h hij; simp only [meanModeMap_apply]; linarith⟩

/-- For `1 ≤ N`, the linear determinant of `meanModeMap N r` equals `r`. -/
theorem det_meanModeMap {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    LinearMap.det (meanModeMap N r).toLinearMap = r := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let b := Pi.basisFun ℝ (Fin N)
  rw [← LinearMap.det_toMatrix b]
  let u : Fin N → ℝ := fun _ ↦ (r - 1) * (N : ℝ)⁻¹
  let v : Fin N → ℝ := fun _ ↦ 1
  have hmat : LinearMap.toMatrix b b (meanModeMap N r).toLinearMap =
      (1 : Matrix (Fin N) (Fin N) ℝ) +
        Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v := by
    ext i j; rw [LinearMap.toMatrix_apply]
    simp only [b, u, v, Pi.basisFun_apply, Pi.basisFun_repr, ContinuousLinearMap.coe_coe,
      meanModeMap_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.replicateCol_apply, Matrix.replicateRow_apply, mul_one,
      Pi.single_apply]
    rw [Fintype.sum_ite_eq' j]
    by_cases hij : i = j <;> simp [hij]
  refine (congrArg Matrix.det hmat).trans
    ((Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) u v).trans ?_)
  simp only [u, v, dotProduct, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hNne]; ring

/-- Pathwise spectral identity for `canonicalGoiMatrix N c`:
`orderedEigenvalues (canonicalGoiMatrix N c g) = Φ_{√(1 + N * c)} (orderedEigenvalues G)`. -/
theorem orderedEigenvalues_canonicalGoiMatrix (N : ℕ) (c : ℝ) (g : Fin N × Fin N → ℝ) :
    orderedEigenvalues (canonicalGoiMatrix N c g) =
      meanModeMap N (Real.sqrt (1 + (N : ℝ) * c)) (orderedEigenvalues (stdGoeMatrixReal N g)) := by
  ext i
  rw [canonicalGoiMatrix_def, orderedEigenvalues_add_smul_one (isSymm_stdGoeMatrixReal N g),
    meanModeMap_apply, sum_orderedEigenvalues_eq_trace (isSymm_stdGoeMatrixReal N g)]

/-- Ordered joint eigenvalue density `f_{N, c}` of an `N × N` nondegenerate `GOI(c)` matrix on the
nondecreasing Weyl chamber `{x : Fin N → ℝ | Monotone x}`. -/
def goiOrderedDensity (N : ℕ) (c : ℝ) (lam : Fin N → ℝ) : ℝ :=
  Set.indicator {x : Fin N → ℝ | Monotone x}
    (fun x ↦ (goeMehtaConst N * Real.sqrt (1 + (N : ℝ) * c))⁻¹ *
      Real.exp (-(∑ i : Fin N, x i ^ 2) / 2 +
        c / (2 * (1 + (N : ℝ) * c)) * (∑ i : Fin N, x i) ^ 2) *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j|) lam

/-- Definitional expansion of `ProbabilityTheory.goiOrderedDensity`. -/
theorem goiOrderedDensity_def (N : ℕ) (c : ℝ) (lam : Fin N → ℝ) :
    goiOrderedDensity N c lam = Set.indicator {x : Fin N → ℝ | Monotone x}
      (fun x ↦ (goeMehtaConst N * Real.sqrt (1 + (N : ℝ) * c))⁻¹ *
        Real.exp (-(∑ i : Fin N, x i ^ 2) / 2 +
          c / (2 * (1 + (N : ℝ) * c)) * (∑ i : Fin N, x i) ^ 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j|) lam := by rfl

/-- Evaluation of `goiOrderedDensity N c lam` inside `{lam | Monotone lam}`. -/
theorem goiOrderedDensity_of_monotone {N : ℕ} {c : ℝ} {lam : Fin N → ℝ} (hlam : Monotone lam) :
    goiOrderedDensity N c lam = (goeMehtaConst N * Real.sqrt (1 + (N : ℝ) * c))⁻¹ *
      Real.exp (-(∑ i : Fin N, lam i ^ 2) / 2 +
        c / (2 * (1 + (N : ℝ) * c)) * (∑ i : Fin N, lam i) ^ 2) *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |lam i - lam j| := Set.indicator_of_mem hlam _

/-- Outside `{lam | Monotone lam}`, `goiOrderedDensity N c lam` vanishes. -/
@[simp, grind =] theorem goiOrderedDensity_of_not_monotone {N : ℕ} {c : ℝ} {lam : Fin N → ℝ}
    (hlam : ¬ Monotone lam) : goiOrderedDensity N c lam = 0 := Set.indicator_of_notMem hlam _

/-- Replacing `{x | Monotone x}` by `{x | StrictMono x}` in `goiOrderedDensity N c` holds
pointwise everywhere because the Vandermonde factor vanishes on repeated coordinates. -/
theorem goiOrderedDensity_eq_indicator_strictMono (N : ℕ) (c : ℝ) (lam : Fin N → ℝ) :
    goiOrderedDensity N c lam = Set.indicator {x : Fin N → ℝ | StrictMono x}
      (fun x ↦ (goeMehtaConst N * Real.sqrt (1 + (N : ℝ) * c))⁻¹ *
        Real.exp (-(∑ i : Fin N, x i ^ 2) / 2 +
          c / (2 * (1 + (N : ℝ) * c)) * (∑ i : Fin N, x i) ^ 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j|) lam := by
  by_cases hsm : StrictMono lam
  · rw [goiOrderedDensity_of_monotone hsm.monotone, Set.indicator_of_mem hsm]
  · rw [Set.indicator_of_notMem hsm]
    by_cases hm : Monotone lam
    · rw [goiOrderedDensity_of_monotone hm]
      simp only [StrictMono, not_forall, not_lt] at hsm
      rcases hsm with ⟨i, j, hij, hji⟩
      have hprod0 : (∏ i' : Fin N, ∏ j' ∈ Finset.Ioi i', |lam i' - lam j'|) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij)
          (by simp [le_antisymm (hm hij.le) hji]))
      rw [hprod0, mul_zero]
    · exact goiOrderedDensity_of_not_monotone hm

/-- `goiOrderedDensity N c lam` is nonnegative for every `N`, `c`, and `lam`. -/
theorem goiOrderedDensity_nonneg (N : ℕ) (c : ℝ) (lam : Fin N → ℝ) :
    0 ≤ goiOrderedDensity N c lam := by
  by_cases hm : Monotone lam
  · rw [goiOrderedDensity_of_monotone hm]
    exact mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (mul_nonneg (goeMehtaConst_pos N).le (Real.sqrt_nonneg _)))
      (Real.exp_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  · simp [hm]

/-- For `0 < 1 + N * c`, `goiOrderedDensity N c lam` is strictly positive iff `StrictMono lam`. -/
theorem goiOrderedDensity_pos_iff {N : ℕ} {c : ℝ} (hc : 0 < 1 + (N : ℝ) * c) (lam : Fin N → ℝ) :
    0 < goiOrderedDensity N c lam ↔ StrictMono lam := by
  rw [goiOrderedDensity_eq_indicator_strictMono]
  by_cases hsm : StrictMono lam
  · rw [Set.indicator_of_mem hsm]
    refine iff_of_true (mul_pos (mul_pos ?_ (Real.exp_pos _)) ?_) hsm
    · exact inv_pos.mpr (mul_pos (goeMehtaConst_pos N) (Real.sqrt_pos.mpr hc))
    · exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
        abs_pos.mpr (sub_ne_zero.mpr (hsm (Finset.mem_Ioi.mp hj)).ne)
  · rw [Set.indicator_of_notMem hsm]; exact iff_of_false (lt_irrefl 0) hsm

private lemma measurableSet_monotone_fin (N : ℕ) :
    MeasurableSet {x : Fin N → ℝ | Monotone x} := by
  have hEq : {x : Fin N → ℝ | Monotone x} =
      ⋂ i : Fin N, ⋂ j : Fin N, if i ≤ j then {x | x i ≤ x j} else Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ by split_ifs with hij; exacts [h hij, Set.mem_univ _],
      fun h i j hij ↦ by simpa [hij] using h i j⟩
  rw [hEq]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs; exacts [measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j), .univ]

/-- `goiOrderedDensity N c` is Borel measurable on `Fin N → ℝ`. -/
@[fun_prop] theorem measurable_goiOrderedDensity (N : ℕ) (c : ℝ) :
    Measurable (goiOrderedDensity N c) := by
  refine Measurable.indicator ?_ (measurableSet_monotone_fin N)
  have hsq : Measurable (fun x : Fin N → ℝ ↦ ∑ i : Fin N, x i ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have hlin : Measurable (fun x : Fin N → ℝ ↦ (∑ i : Fin N, x i) ^ 2) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).pow_const 2
  have hvdm : Measurable (fun x : Fin N → ℝ ↦ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j|) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      Finset.measurable_prod (Finset.Ioi i) fun j _ ↦
        continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  exact (measurable_const.mul (Real.continuous_exp.measurable.comp
    ((hsq.neg.div_const 2).add (measurable_const.mul hlin)))).mul hvdm

/-- Expectation functional `𝔼_{GOI(c)}^N[g] = ∫ lam, g lam * goiOrderedDensity N c lam ∂volume`. -/
def goiExpectation (N : ℕ) (c : ℝ) (g : (Fin N → ℝ) → ℝ) : ℝ :=
  ∫ lam : Fin N → ℝ, g lam * goiOrderedDensity N c lam ∂volume

/-- Definitional expansion of `ProbabilityTheory.goiExpectation`. -/
theorem goiExpectation_def (N : ℕ) (c : ℝ) (g : (Fin N → ℝ) → ℝ) :
    goiExpectation N c g = ∫ lam : Fin N → ℝ, g lam * goiOrderedDensity N c lam ∂volume := by rfl

/-- At `g = 0`, `goiExpectation N c` evaluates to `0`. -/
@[simp, grind =] theorem goiExpectation_zero (N : ℕ) (c : ℝ) :
    goiExpectation N c (fun _ ↦ 0) = 0 := by simp [goiExpectation_def]

private lemma tmVdmProd_rev_eq_prod_abs_of_strictMono {N : ℕ} {y : Fin N → ℝ} (hy : StrictMono y) :
    tmVdmProd (fun i ↦ y i.rev) = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y i - y j| := by
  have hanti : StrictAnti (fun i : Fin N ↦ y i.rev) := fun _ _ hij ↦ hy (Fin.rev_lt_rev.mpr hij)
  have hpos : 0 < tmVdmProd (fun i : Fin N ↦ y i.rev) := vandermondeProd_pos_of_strictAnti hanti
  have habs : tmVdmProd (fun i : Fin N ↦ y i.rev) = |tmVdmProd y| := by
    have h : Real.sqrt ((tmVdmProd fun i ↦ y i.rev) ^ 2) = Real.sqrt ((tmVdmProd y) ^ 2) :=
      congrArg Real.sqrt (vandermondeProd_comp_perm_sq Fin.revPerm y)
    rwa [Real.sqrt_sq hpos.le, Real.sqrt_sq_eq_abs] at h
  rw [habs, vandermondeProd_eq_prod_Ioi, Finset.abs_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.abs_prod _ _

/-- Base `GOI(0)` case: `orderedEigenvalues (stdGoeMatrixReal N g)` has density
`goiOrderedDensity N 0` for all `N ≥ 1`. -/
theorem map_orderedEigenvalues_stdGoeMatrixReal_eq_withDensity (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g ↦ orderedEigenvalues (stdGoeMatrixReal N g)) =
      volume.withDensity (fun lam ↦ ENNReal.ofReal (goiOrderedDensity N 0 lam)) := by
  let decEv : (Fin N × Fin N → ℝ) → (Fin N → ℝ) := fun g i ↦
    (Real.sqrt 2)⁻¹ * (isHermitian_unscaledGoeMatrix N g).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm i)
  let revE : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) Fin.revPerm
  have hrev_apply (x : Fin N → ℝ) (i : Fin N) : revE x i = x i.rev := by
    change Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) Fin.revPerm x i = x i.rev
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ ℝ) Fin.revPerm x i.rev
  have hcomp : (fun g ↦ orderedEigenvalues (stdGoeMatrixReal N g)) = revE ∘ decEv := by
    funext g i
    rw [Function.comp_apply, hrev_apply, stdGoeMatrixReal_def,
      orderedEigenvalues_smul_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))
        (isHermitian_unscaledGoeMatrixReal N g).isSymm i,
      orderedEigenvalues_eq_eigenvalues₀_rev (isHermitian_unscaledGoeMatrixReal N g).isSymm i]
    dsimp only [decEv]; congr 1
    have hC := isHermitian_unscaledGoeMatrix N g
    have hR := isHermitian_unscaledGoeMatrixReal N g
    have h1 : hC.eigenvalues₀ = (hR.map Complex.ofReal (fun _ ↦ by simp)).eigenvalues₀ :=
      eigenvalues₀_eq_of_charpoly_eq hC _
        (congrArg Matrix.charpoly (unscaledGoeMatrix_eq_map_real N g))
    exact (congr_fun (h1.trans (eigenvalues₀_map_ofReal hR _)) _).symm
  have hdec_meas : Measurable decEv :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul
      (((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
        (Continuous.subtype_mk (continuous_unscaledGoeMatrix N)
          (isHermitian_unscaledGoeMatrix N)))).measurable)
  rw [hcomp, ← Measure.map_map revE.measurable hdec_meas,
    map_rescaled_eigenvalues₀_unscaledGoeMatrix_eq_withDensity N hN]
  have hmp : MeasurePreserving revE volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) Fin.revPerm
  ext s hs
  rw [Measure.map_apply revE.measurable hs, withDensity_apply _ (revE.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (revE.measurable hs), ← lintegral_indicator hs]
  symm; rw [← hmp.lintegral_comp_emb revE.measurableEmbedding]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxs : revE x ∈ s
  · have hxpre : x ∈ revE ⁻¹' s := hxs
    rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxpre,
      goiOrderedDensity_eq_indicator_strictMono]
    have hanti_iff : StrictMono (revE x) ↔ StrictAnti x := by
      simp_rw [StrictMono, StrictAnti, hrev_apply]
      exact ⟨fun h _ _ hij ↦ by simpa using h (Fin.rev_lt_rev.mpr hij),
        fun h _ _ hij ↦ h (Fin.rev_lt_rev.mpr hij)⟩
    by_cases hx : StrictAnti x
    · have hsm : StrictMono (revE x) := hanti_iff.mpr hx
      rw [Set.indicator_of_mem hsm, Set.indicator_of_mem hx]; congr 1
      rw [goeRescaledOrderedDensity_eq_div_goeMehtaConst N hN x, goeRescaledWeight_def]
      have hsum : ∑ i : Fin N, (revE x i) ^ 2 = ∑ i : Fin N, x i ^ 2 := by
        simp_rw [hrev_apply]; exact Equiv.sum_comp Fin.revPerm (fun i : Fin N ↦ x i ^ 2)
      have hvdm : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |revE x i - revE x j| = tmVdmProd x := by
        rw [← tmVdmProd_rev_eq_prod_abs_of_strictMono hsm]
        congr 1; ext i; simp [hrev_apply]
      rw [hsum, hvdm]; simp only [mul_zero, add_zero, zero_mul, Real.sqrt_one, mul_one, zero_div]
      rw [show -(∑ i : Fin N, x i ^ 2) / 2 = -(2⁻¹ * ∑ i : Fin N, x i ^ 2) by ring,
        div_eq_inv_mul, mul_assoc]
    · simp [hx, mt hanti_iff.mp hx]
  · have hxpre : x ∉ revE ⁻¹' s := hxs
    rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxpre]

/-- Pushforward ordered eigenvalue law of `canonicalGoiMatrix N c` (`1 ≤ N`, `0 < 1 + N * c`). -/
theorem map_orderedEigenvalues_canonicalGoiMatrix_eq_withDensity (N : ℕ) (hN : 1 ≤ N)
    {c : ℝ} (hc : 0 < 1 + (N : ℝ) * c) :
    (gaussianMatrixMeasure N).map (fun g ↦ orderedEigenvalues (canonicalGoiMatrix N c g)) =
      volume.withDensity (fun lam ↦ ENNReal.ofReal (goiOrderedDensity N c lam)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set α : ℝ := Real.sqrt (1 + (N : ℝ) * c)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hc
  have hα_sq : α ^ 2 = 1 + (N : ℝ) * c := Real.sq_sqrt hc.le
  let Φ := meanModeMap N α; let Ψ := meanModeMap N α⁻¹
  have hΦΨ (lam : Fin N → ℝ) : Φ (Ψ lam) = lam := by
    rw [meanModeMap_comp hN α α⁻¹ lam, mul_inv_cancel₀ hα_pos.ne', meanModeMap_one]
  have hΨΦ (x : Fin N → ℝ) : Ψ (Φ x) = x := by
    rw [meanModeMap_comp hN α⁻¹ α x, inv_mul_cancel₀ hα_pos.ne', meanModeMap_one]
  have hpre_eq (s : Set (Fin N → ℝ)) : Φ ⁻¹' s = Ψ '' s := by
    ext x; refine ⟨fun hx ↦ ⟨Φ x, hx, hΨΦ x⟩, ?_⟩
    rintro ⟨lam, hlam, rfl⟩; change Φ (Ψ lam) ∈ s; rwa [hΦΨ lam]
  have hpath : (fun g ↦ orderedEigenvalues (canonicalGoiMatrix N c g)) =
      Φ ∘ (fun g ↦ orderedEigenvalues (stdGoeMatrixReal N g)) :=
    funext (orderedEigenvalues_canonicalGoiMatrix N c)
  have hmeas0 : Measurable (fun g ↦ orderedEigenvalues (stdGoeMatrixReal N g)) :=
    (measurable_orderedEigenvalues N).comp
      (((continuous_const (y := (Real.sqrt 2)⁻¹)).smul
        (continuous_unscaledGoeMatrixReal N)).measurable)
  rw [hpath, ← Measure.map_map Φ.continuous.measurable hmeas0,
    map_orderedEigenvalues_stdGoeMatrixReal_eq_withDensity N hN]
  have hΨ_det : Ψ.det = α⁻¹ := det_meanModeMap hN α⁻¹
  ext s hs
  rw [Measure.map_apply Φ.continuous.measurable hs,
    withDensity_apply _ (Φ.continuous.measurable hs), withDensity_apply _ hs, hpre_eq s,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun lam _ ↦ Ψ.hasFDerivAt.hasFDerivWithinAt) (Function.LeftInverse.injective hΦΨ).injOn]
  refine setLIntegral_congr_fun hs fun lam _ ↦ ?_
  rw [hΨ_det, abs_of_pos (inv_pos.mpr hα_pos), ← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le)]
  congr 1
  by_cases hm : Monotone lam
  · rw [goiOrderedDensity_of_monotone ((monotone_meanModeMap_iff α⁻¹ lam).mpr hm),
      goiOrderedDensity_of_monotone hm]
    simp only [mul_zero, add_zero, zero_mul, Real.sqrt_one, mul_one, zero_div]
    have hvdm : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |Ψ lam i - Ψ lam j|) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |lam i - lam j| :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
        congrArg abs (meanModeMap_sub_meanModeMap ..)
    have hquad : -(∑ i : Fin N, (Ψ lam i) ^ 2) / 2 = -(∑ i : Fin N, lam i ^ 2) / 2 +
        c / (2 * (1 + (N : ℝ) * c)) * (∑ i : Fin N, lam i) ^ 2 := by
      set S : ℝ := ∑ j : Fin N, lam j; set γ : ℝ := (α⁻¹ - 1) * (N : ℝ)⁻¹
      have hterm (i : Fin N) :
          (Ψ lam i) ^ 2 = (lam i ^ 2 + 2 * γ * S * lam i) + γ ^ 2 * S ^ 2 := by
        dsimp only [Ψ]; rw [meanModeMap_apply]; dsimp only [S, γ]; ring
      have hsum_sq : ∑ i : Fin N, (Ψ lam i) ^ 2 =
          (∑ i : Fin N, lam i ^ 2) + (2 * γ + (N : ℝ) * γ ^ 2) * S ^ 2 := by
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [S]; ring
      have hγ_quad : 2 * γ + (N : ℝ) * γ ^ 2 = -c / (1 + (N : ℝ) * c) := by
        have hNγ : (N : ℝ) * γ = α⁻¹ - 1 := by simp only [γ]; field_simp [hNne]
        have h1 : (N : ℝ) * (2 * γ + (N : ℝ) * γ ^ 2) = (α ^ 2)⁻¹ - 1 := by
          calc (N : ℝ) * (2 * γ + (N : ℝ) * γ ^ 2)
              = 2 * ((N : ℝ) * γ) + ((N : ℝ) * γ) ^ 2 := by ring
            _ = 2 * (α⁻¹ - 1) + (α⁻¹ - 1) ^ 2 := by rw [hNγ]
            _ = (α ^ 2)⁻¹ - 1 := by rw [← inv_pow]; ring
        rw [hα_sq, show (1 + (N : ℝ) * c)⁻¹ - 1 = -(N : ℝ) * c / (1 + (N : ℝ) * c) by
          field_simp [hc.ne']; ring] at h1
        exact mul_left_cancel₀ hNne (by rw [h1]; field_simp [hc.ne'])
      rw [hsum_sq, hγ_quad]; field_simp [hc.ne']; ring
    rw [hvdm, hquad, mul_inv]; ring
  · rw [goiOrderedDensity_of_not_monotone (mt (monotone_meanModeMap_iff α⁻¹ lam).mp hm),
      goiOrderedDensity_of_not_monotone hm, mul_zero]

/-- **Main Theorem (Ordered Eigenvalue Density of `GOI(c)`)**: for `1 ≤ N`, `0 < 1 + N * c`, and
any `GOI(c)` matrix `M`, `orderedEigenvalues (M ω)` has Lebesgue density `goiOrderedDensity N c`. -/
theorem map_orderedEigenvalues_eq_withDensity_of_isGoiMatrix {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {c : ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (hN : 1 ≤ N) (hc : 0 < 1 + (N : ℝ) * c) (hM : IsGoiMatrix c M P) :
    P.map (fun ω ↦ orderedEigenvalues (M ω)) =
      volume.withDensity (fun lam ↦ ENNReal.ofReal (goiOrderedDensity N c lam)) := by
  change P.map (orderedEigenvalues ∘ M) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_orderedEigenvalues N).aemeasurable
      hM.hasGaussianLaw.aemeasurable,
    hM.map_eq (isGoiMatrix_canonicalGoiMatrix N hc.le),
    AEMeasurable.map_map_of_aemeasurable (measurable_orderedEigenvalues N).aemeasurable
      (isGoiMatrix_canonicalGoiMatrix N hc.le).hasGaussianLaw.aemeasurable]
  exact map_orderedEigenvalues_canonicalGoiMatrix_eq_withDensity N hN hc

private lemma one_add_mul_pos_of_neg_inv_lt {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : -(N : ℝ)⁻¹ < c) :
    0 < 1 + (N : ℝ) * c := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmul : 0 < (N : ℝ) * ((N : ℝ)⁻¹ + c) := mul_pos hNpos (by linarith)
  have hsimp : (N : ℝ) * ((N : ℝ)⁻¹ + c) = 1 + (N : ℝ) * c := by field_simp [hNpos.ne']
  rwa [hsimp] at hmul

/-- Convenience wrapper for `map_orderedEigenvalues_eq_withDensity_of_isGoiMatrix` under
`-(N : ℝ)⁻¹ < c`. -/
theorem map_orderedEigenvalues_eq_withDensity_of_neg_inv_lt {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {c : ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (hN : 1 ≤ N) (hc : -(N : ℝ)⁻¹ < c) (hM : IsGoiMatrix c M P) :
    P.map (fun ω ↦ orderedEigenvalues (M ω)) =
      volume.withDensity (fun lam ↦ ENNReal.ofReal (goiOrderedDensity N c lam)) :=
  map_orderedEigenvalues_eq_withDensity_of_isGoiMatrix hN (one_add_mul_pos_of_neg_inv_lt hN hc) hM

private lemma lintegral_goiOrderedDensity_eq_one (N : ℕ) (hN : 1 ≤ N) {c : ℝ}
    (hc : 0 < 1 + (N : ℝ) * c) :
    ∫⁻ lam, ENNReal.ofReal (goiOrderedDensity N c lam) ∂volume = 1 := by
  have hae : AEMeasurable (fun g ↦ orderedEigenvalues (canonicalGoiMatrix N c g))
      (gaussianMatrixMeasure N) :=
    (measurable_orderedEigenvalues N).aemeasurable.comp_aemeasurable
      (isGoiMatrix_canonicalGoiMatrix N hc.le).hasGaussianLaw.aemeasurable
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← map_orderedEigenvalues_canonicalGoiMatrix_eq_withDensity N hN hc,
    Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- `goiOrderedDensity N c` is Lebesgue integrable on `Fin N → ℝ` when `1 ≤ N`, `0 < 1 + N * c`. -/
theorem integrable_goiOrderedDensity (N : ℕ) (hN : 1 ≤ N) {c : ℝ} (hc : 0 < 1 + (N : ℝ) * c) :
    Integrable (goiOrderedDensity N c) volume := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_goiOrderedDensity N c).aestronglyMeasurable
    (.of_forall (goiOrderedDensity_nonneg N c))).mp ?_
  rw [lintegral_goiOrderedDensity_eq_one N hN hc]; exact ENNReal.one_ne_top

/-- **Unit mass normalization**: `∫ lam, goiOrderedDensity N c lam = 1` (`1 ≤ N`). -/
theorem integral_goiOrderedDensity_eq_one (N : ℕ) (hN : 1 ≤ N) {c : ℝ}
    (hc : 0 < 1 + (N : ℝ) * c) :
    ∫ lam : Fin N → ℝ, goiOrderedDensity N c lam ∂volume = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (goiOrderedDensity_nonneg N c))
      (measurable_goiOrderedDensity N c).aestronglyMeasurable,
    lintegral_goiOrderedDensity_eq_one N hN hc, ENNReal.toReal_one]

/-- Expectation of constant `a` under `goiExpectation N c` equals `a` (`1 ≤ N`, `0 < 1 + N * c`). -/
theorem goiExpectation_const (N : ℕ) (hN : 1 ≤ N) {c : ℝ} (hc : 0 < 1 + (N : ℝ) * c) (a : ℝ) :
    goiExpectation N c (fun _ ↦ a) = a := by
  rw [goiExpectation_def, integral_const_mul, integral_goiOrderedDensity_eq_one N hN hc, mul_one]

/-- Integrability equivalence for spectral observables of `GOI(c)` matrices. -/
theorem integrable_orderedEigenvalues_iff_of_isGoiMatrix {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {c : ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (hN : 1 ≤ N) (hc : 0 < 1 + (N : ℝ) * c) (hM : IsGoiMatrix c M P)
    {g : (Fin N → ℝ) → ℝ} (hg : Measurable g) :
    Integrable (fun ω ↦ g (orderedEigenvalues (M ω))) P ↔
      Integrable (fun lam ↦ g lam * goiOrderedDensity N c lam) volume := by
  have hev_ae : AEMeasurable (fun ω ↦ orderedEigenvalues (M ω)) P :=
    (measurable_orderedEigenvalues N).aemeasurable.comp_aemeasurable
      hM.hasGaussianLaw.aemeasurable
  let fNN : (Fin N → ℝ) → ℝ≥0 := fun lam ↦ Real.toNNReal (goiOrderedDensity N c lam)
  have hfNN_meas : Measurable fNN := (measurable_goiOrderedDensity N c).real_toNNReal
  have hwd : volume.withDensity (fun lam ↦ ENNReal.ofReal (goiOrderedDensity N c lam)) =
      volume.withDensity (fun lam ↦ (fNN lam : ℝ≥0∞)) := rfl
  change Integrable (g ∘ fun ω ↦ orderedEigenvalues (M ω)) P ↔ _
  rw [← integrable_map_measure hg.aestronglyMeasurable hev_ae,
    map_orderedEigenvalues_eq_withDensity_of_isGoiMatrix hN hc hM, hwd,
    integrable_withDensity_iff_integrable_smul hfNN_meas]
  refine integrable_congr (.of_forall fun lam ↦ ?_)
  dsimp only [fNN]
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (goiOrderedDensity_nonneg N c lam),
    mul_comm]

/-- **Expectation transfer for `GOI(c)` ordered eigenvalues** (`1 ≤ N`, `0 < 1 + N * c`). -/
theorem integral_orderedEigenvalues_eq_goiExpectation {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {c : ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (hN : 1 ≤ N) (hc : 0 < 1 + (N : ℝ) * c) (hM : IsGoiMatrix c M P)
    {g : (Fin N → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, g (orderedEigenvalues (M ω)) ∂P = goiExpectation N c g := by
  have hev_ae : AEMeasurable (fun ω ↦ orderedEigenvalues (M ω)) P :=
    (measurable_orderedEigenvalues N).aemeasurable.comp_aemeasurable
      hM.hasGaussianLaw.aemeasurable
  rw [← integral_map hev_ae hg.aestronglyMeasurable,
    map_orderedEigenvalues_eq_withDensity_of_isGoiMatrix hN hc hM,
    integral_withDensity_eq_integral_toReal_smul (f := fun lam ↦
        ENNReal.ofReal (goiOrderedDensity N c lam))
      (ENNReal.measurable_ofReal.comp (measurable_goiOrderedDensity N c))
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    goiExpectation_def]
  refine integral_congr_ae (.of_forall fun lam ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (goiOrderedDensity_nonneg N c lam), mul_comm]

/-- Convenience wrapper for `integral_orderedEigenvalues_eq_goiExpectation` under
`-(N : ℝ)⁻¹ < c`. -/
theorem integral_orderedEigenvalues_eq_goiExpectation_of_neg_inv_lt {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {c : ℝ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω}
    (hN : 1 ≤ N) (hc : -(N : ℝ)⁻¹ < c) (hM : IsGoiMatrix c M P)
    {g : (Fin N → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, g (orderedEigenvalues (M ω)) ∂P = goiExpectation N c g :=
  integral_orderedEigenvalues_eq_goiExpectation hN (one_add_mul_pos_of_neg_inv_lt hN hc) hM hg

/-! ### Section 4: Low-dimensional closed forms and non-vacuity witnesses -/

/-- Closed-form `N = 1` `GOI(c)` eigenvalue density for `0 < 1 + c`: centered normal density with
variance `1 + c`. -/
theorem goiOrderedDensity_one {c : ℝ} (hc : 0 < 1 + c) (lam : Fin 1 → ℝ) :
    goiOrderedDensity 1 c lam =
      (Real.sqrt (2 * Real.pi * (1 + c)))⁻¹ * Real.exp (-lam 0 ^ 2 / (2 * (1 + c))) := by
  rw [goiOrderedDensity_of_monotone (Subsingleton.monotone lam), goeMehtaConst_one]
  have hprod : (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, |lam i - lam j|) = 1 := by
    rw [Fin.prod_univ_one]
    have h0 : Finset.Ioi (0 : Fin 1) = ∅ := by decide
    rw [h0, Finset.prod_empty]
  simp only [hprod, mul_one, Nat.cast_one, one_mul, Fin.sum_univ_one]
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1; congr 1
  field_simp [hc.ne']; ring

/-- Closed-form `N = 2` `GOI(c)` ordered eigenvalue density for all `c : ℝ`. -/
theorem goiOrderedDensity_two (c : ℝ) (lam : Fin 2 → ℝ) :
    goiOrderedDensity 2 c lam =
      if lam 0 ≤ lam 1 then
        (2 * Real.sqrt (Real.pi * (1 + 2 * c)))⁻¹ *
          Real.exp (-(lam 0 ^ 2 + lam 1 ^ 2) / 2 +
            c / (2 * (1 + 2 * c)) * (lam 0 + lam 1) ^ 2) *
          (lam 1 - lam 0)
      else 0 := by
  have hm_iff : Monotone lam ↔ lam 0 ≤ lam 1 :=
    ⟨fun h ↦ h (show (0 : Fin 2) ≤ 1 by decide),
      fun h i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  by_cases h01 : lam 0 ≤ lam 1
  · rw [ite_eq_left h01, goiOrderedDensity_of_monotone (hm_iff.mpr h01), goeMehtaConst_two]
    have hprod : (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, |lam i - lam j|) = lam 1 - lam 0 := by
      rw [Fin.prod_univ_two]
      have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h01)]
    rw [hprod, Nat.cast_two, Fin.sum_univ_two, Fin.sum_univ_two, mul_assoc 2,
      ← Real.sqrt_mul Real.pi_pos.le]
  · rw [ite_eq_right h01, goiOrderedDensity_of_not_monotone (mt hm_iff.mp h01)]

/-- Positive witness inside the `N = 2` increasing Weyl chamber: `goiOrderedDensity 2 0 ![-1, 1]`
equals `exp (-1) / √π > 0`. -/
theorem goiOrderedDensity_two_zero_neg_one_one :
    StrictMono (![-1, 1] : Fin 2 → ℝ) ∧
      goiOrderedDensity 2 0 ![-1, 1] = Real.exp (-1) / Real.sqrt Real.pi ∧
      0 < goiOrderedDensity 2 0 ![-1, 1] := by
  have hsm : StrictMono (![-1, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hval : goiOrderedDensity 2 0 ![-1, 1] = Real.exp (-1) / Real.sqrt Real.pi := by
    rw [goiOrderedDensity_two 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (-1 : ℝ) ≤ 1 by norm_num,
      ↓reduceIte, mul_zero, add_zero, mul_one, zero_div, zero_mul]
    rw [show -((-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2 = -1 by norm_num]; ring
  exact ⟨hsm, hval, hval ▸ div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)⟩

/-- Negative witness outside the `N = 2` increasing Weyl chamber: `goiOrderedDensity 2 0 ![1, -1]`
vanishes. -/
theorem goiOrderedDensity_two_zero_one_neg_one :
    ¬ Monotone (![1, -1] : Fin 2 → ℝ) ∧ goiOrderedDensity 2 0 ![1, -1] = 0 := by
  have hnm : ¬ Monotone (![1, -1] : Fin 2 → ℝ) := fun h ↦ by
    have h01 := h (show (0 : Fin 2) ≤ 1 by decide); norm_num at h01
  exact ⟨hnm, goiOrderedDensity_of_not_monotone hnm⟩

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: `canonicalGoiMatrix 2 (1 / 2)` satisfies
`IsGoiMatrix (1 / 2)` under `gaussianMatrixMeasure 2`. -/
theorem exists_isGoiMatrix_two :
    ∃ M : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      IsGoiMatrix (1 / 2) M (gaussianMatrixMeasure 2) :=
  ⟨canonicalGoiMatrix 2 (1 / 2), isGoiMatrix_canonicalGoiMatrix 2 (by norm_num)⟩

/-- Non-tautology witness on `Matrix (Fin 2) (Fin 2) ℝ`: the zero `2 × 2` matrix fails
`IsGoiMatrix c` for every `c : ℝ`. -/
theorem not_isGoiMatrix_two_zero_matrix (c : ℝ) :
    ¬ IsGoiMatrix c (fun _ : Fin 2 × Fin 2 → ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (gaussianMatrixMeasure 2) := by
  intro h; have h01 := h.integral_mul_eq 0 1 0 1
  simp only [Matrix.zero_apply, mul_zero, integral_zero, and_self, ↓reduceIte,
    show ¬ ((0 : Fin 2) = 1) by decide, false_and, add_zero, mul_zero] at h01
  norm_num at h01

/-- Sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: no random matrix on any measurable space
satisfies `IsGoiMatrix (-1)`. -/
theorem not_isGoiMatrix_two_neg_one {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Matrix (Fin 2) (Fin 2) ℝ) (P : Measure Ω) : ¬ IsGoiMatrix (-1) M P :=
  not_isGoiMatrix_of_one_add_mul_lt_zero (by omega) (by norm_num) M P

end ProbabilityTheory
