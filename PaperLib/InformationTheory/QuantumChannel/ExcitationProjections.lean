module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multipartite Excitation Projections, Number Operators, and Rank-One Outer Products

For finite multipartite Hilbert spaces `EuclideanSpace ℂ (ι → β)` equipped with single-site
reference states `φ : ι → EuclideanSpace ℂ β`, this module develops the orthogonal projection
calculus for local reference and excitation subspaces, the excitation number operator, excitation
amplitudes and diagonal observables, sector decompositions, the falling-factorial combinatorial
identity, and the trace norm of rank-one outer products.

## Main declarations

- **Single-site projections**: `QuantumInformation.siteRefProj`,
  `QuantumInformation.siteExcProj`, their `_def`/`_apply` unfolding API, Hermiticity,
  idempotence and orthogonality for unit reference vectors, and pairwise commutation.
- **Subset projections**: `QuantumInformation.subsetExcProj`, `QuantumInformation.subsetRefProj`,
  their `_def`/`_apply` unfolding API, empty/singleton/insert/union laws, idempotence,
  Hermiticity, and pairwise commutation.
- **Excitation number operator, amplitudes, and sector decomposition**:
  `QuantumInformation.excitationNumberOp`, `QuantumInformation.excitationAmplitude`,
  `QuantumInformation.excitationDiagObs`, subset antitonicity,
  `QuantumInformation.expectation_excitationNumberOp_eq_sum`,
  `QuantumInformation.sectorComponent`, completeness
  `QuantumInformation.sum_sectorComponent_eq`, and the falling-factorial identity
  `QuantumInformation.descFactorialOp_excitationNumberOp`.
- **Rank-one outer products**: `QuantumInformation.rankOneOuter` and
  `QuantumInformation.traceNorm_rankOneOuter`.
- **Two-qubit witnesses**: `QuantumInformation.exists_twoQubit_excitation_witnesses`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix InnerProductSpace

namespace QuantumInformation

/-! ### 1. Single-Site and Multi-Site Orthogonal Projections -/

section SiteProjections

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Single-site reference projection `p_i = |φ_i⟩⟨φ_i|` lifted to `ι → β`. -/
@[expose] def siteRefProj (φ : ι → EuclideanSpace ℂ β) (i : ι) : Matrix (ι → β) (ι → β) ℂ :=
  Matrix.subsystemLift i (Matrix.pureStateDensity (φ i))

/-- Definitional expansion of `QuantumInformation.siteRefProj`. -/
theorem siteRefProj_def (φ : ι → EuclideanSpace ℂ β) (i : ι) :
    siteRefProj φ i = Matrix.subsystemLift i (Matrix.pureStateDensity (φ i)) := by rfl

/-- Entrywise evaluation of `QuantumInformation.siteRefProj`. -/
@[simp, grind =]
theorem siteRefProj_apply (φ : ι → EuclideanSpace ℂ β) (i : ι) (σ τ : ι → β) :
    siteRefProj φ i σ τ =
      if ∀ j, j ≠ i → σ j = τ j then φ i (σ i) * star (φ i (τ i)) else 0 := by
  simp [siteRefProj_def]

/-- Single-site excitation projection `q_i = 1 - p_i` lifted to `ι → β`. -/
@[expose] def siteExcProj (φ : ι → EuclideanSpace ℂ β) (i : ι) : Matrix (ι → β) (ι → β) ℂ :=
  1 - siteRefProj φ i

/-- Definitional expansion of `QuantumInformation.siteExcProj`. -/
theorem siteExcProj_def (φ : ι → EuclideanSpace ℂ β) (i : ι) :
    siteExcProj φ i = 1 - siteRefProj φ i := by rfl

/-- Entrywise evaluation of `QuantumInformation.siteExcProj`. -/
@[simp, grind =]
theorem siteExcProj_apply (φ : ι → EuclideanSpace ℂ β) (i : ι) (σ τ : ι → β) :
    siteExcProj φ i σ τ =
      (1 : Matrix (ι → β) (ι → β) ℂ) σ τ -
        if ∀ j, j ≠ i → σ j = τ j then φ i (σ i) * star (φ i (τ i)) else 0 := by
  simp [siteExcProj_def]

private lemma siteExcProj_eq_subsystemLift (φ : ι → EuclideanSpace ℂ β) (i : ι) :
    siteExcProj φ i = Matrix.subsystemLift i (1 - Matrix.pureStateDensity (φ i)) := by
  rw [siteExcProj_def, siteRefProj_def, Matrix.subsystemLift_sub, Matrix.subsystemLift_one]

/-- Every single-site reference projection `siteRefProj φ i` is Hermitian. -/
theorem siteRefProj_isHermitian (φ : ι → EuclideanSpace ℂ β) (i : ι) :
    (siteRefProj φ i).IsHermitian :=
  (Matrix.pureStateDensity_isHermitian (φ i)).subsystemLift i

/-- Every single-site excitation projection `siteExcProj φ i` is Hermitian. -/
theorem siteExcProj_isHermitian (φ : ι → EuclideanSpace ℂ β) (i : ι) :
    (siteExcProj φ i).IsHermitian :=
  Matrix.isHermitian_one.sub (siteRefProj_isHermitian φ i)

private lemma subsystemLift_eq_piKronecker (i : ι) (A : Matrix β β ℂ) :
    Matrix.subsystemLift i A =
      Matrix.piKronecker (Function.update (fun _ : ι ↦ (1 : Matrix β β ℂ)) i A) := by
  ext σ τ
  rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'),
      Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
        (f := fun j ↦ Function.update (fun _ : ι ↦ (1 : Matrix β β ℂ)) i A j (σ j) (τ j))
        (fun j _ hij ↦ by simp [hij, h j hij])]
    simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    push Not at h
    obtain ⟨j, hij, hne⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij, hne])).symm

section MulOps

variable [Fintype β]

/-- When `φ` is a family of unit vectors, `siteRefProj φ i` is idempotent. -/
theorem siteRefProj_mul_self (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1) (i : ι) :
    siteRefProj φ i * siteRefProj φ i = siteRefProj φ i := by
  rw [siteRefProj_def, ← Matrix.subsystemLift_mul,
    Matrix.pureStateDensity_mul_self_of_norm_eq_one (hφ i)]

/-- When `φ` is a family of unit vectors, `siteExcProj φ i` is idempotent. -/
theorem siteExcProj_mul_self (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1) (i : ι) :
    siteExcProj φ i * siteExcProj φ i = siteExcProj φ i := by
  rw [siteExcProj_def, one_sub_mul, mul_one_sub, siteRefProj_mul_self φ hφ i]; abel

/-- When `φ` is a family of unit vectors, `p_i * q_i = 0`. -/
theorem siteRefProj_mul_siteExcProj (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (i : ι) : siteRefProj φ i * siteExcProj φ i = 0 := by
  rw [siteExcProj_def, mul_one_sub, siteRefProj_mul_self φ hφ i, sub_self]

/-- When `φ` is a family of unit vectors, `q_i * p_i = 0`. -/
theorem siteExcProj_mul_siteRefProj (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (i : ι) : siteExcProj φ i * siteRefProj φ i = 0 := by
  rw [siteExcProj_def, one_sub_mul, siteRefProj_mul_self φ hφ i, sub_self]

/-- Single-site reference projections at any two sites commute. -/
theorem commute_siteRefProj (φ : ι → EuclideanSpace ℂ β) (i j : ι) :
    Commute (siteRefProj φ i) (siteRefProj φ j) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  · exact Matrix.commute_subsystemLift_of_ne hij _ _

/-- Single-site excitation projections at any two sites commute. -/
theorem commute_siteExcProj (φ : ι → EuclideanSpace ℂ β) (i j : ι) :
    Commute (siteExcProj φ i) (siteExcProj φ j) := by
  rw [siteExcProj_def, siteExcProj_def]
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (commute_siteRefProj φ i j))

/-- Single-site reference and excitation projections commute across all pairs of sites. -/
theorem commute_siteRefProj_siteExcProj (φ : ι → EuclideanSpace ℂ β) (i j : ι) :
    Commute (siteRefProj φ i) (siteExcProj φ j) := by
  rw [siteExcProj_def]
  exact (Commute.one_right _).sub_right (commute_siteRefProj φ i j)

/-- Multi-site excitation projection `q_T = ∏_{i ∈ T} q_i` on a subset `T : Finset ι`. -/
@[expose] def subsetExcProj (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) : Matrix (ι → β) (ι →
  β) ℂ :=
  T.noncommProd (siteExcProj φ) fun {i} _ {j} _ _ ↦ commute_siteExcProj φ i j

/-- Definitional expansion of `QuantumInformation.subsetExcProj`. -/
theorem subsetExcProj_def (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) :
    subsetExcProj φ T =
      T.noncommProd (siteExcProj φ) fun {i} _ {j} _ _ ↦ commute_siteExcProj φ i j := by rfl

/-- Multi-site reference projection `p_T = ∏_{i ∈ T} p_i` on a subset `T : Finset ι`. -/
@[expose] def subsetRefProj (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) : Matrix (ι → β) (ι →
  β) ℂ :=
  T.noncommProd (siteRefProj φ) fun {i} _ {j} _ _ ↦ commute_siteRefProj φ i j

/-- Definitional expansion of `QuantumInformation.subsetRefProj`. -/
theorem subsetRefProj_def (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) :
    subsetRefProj φ T =
      T.noncommProd (siteRefProj φ) fun {i} _ {j} _ _ ↦ commute_siteRefProj φ i j := by rfl

/-- The multi-site excitation projection on `∅` is `1`. -/
@[simp]
theorem subsetExcProj_empty (φ : ι → EuclideanSpace ℂ β) : subsetExcProj φ ∅ = 1 :=
  Finset.noncommProd_empty (siteExcProj φ) _

/-- The multi-site excitation projection on `{i}` is `siteExcProj φ i`. -/
@[simp]
theorem subsetExcProj_singleton (φ : ι → EuclideanSpace ℂ β) (i : ι) :
    subsetExcProj φ {i} = siteExcProj φ i := by simp [subsetExcProj_def]

/-- Inserting `i ∉ T` multiplies `subsetExcProj φ T` on the left by `siteExcProj φ i`. -/
theorem subsetExcProj_insert (φ : ι → EuclideanSpace ℂ β) {i : ι} {T : Finset ι}
    (hi : i ∉ T) : subsetExcProj φ (insert i T) = siteExcProj φ i * subsetExcProj φ T :=
  Finset.noncommProd_insert_of_notMem T i (siteExcProj φ) _ hi

/-- The multi-site reference projection on `∅` is `1`. -/
@[simp]
theorem subsetRefProj_empty (φ : ι → EuclideanSpace ℂ β) : subsetRefProj φ ∅ = 1 :=
  Finset.noncommProd_empty (siteRefProj φ) _

/-- The multi-site reference projection on `{i}` is `siteRefProj φ i`. -/
@[simp]
theorem subsetRefProj_singleton (φ : ι → EuclideanSpace ℂ β) (i : ι) :
    subsetRefProj φ {i} = siteRefProj φ i := by simp [subsetRefProj_def]

/-- Inserting `i ∉ T` multiplies `subsetRefProj φ T` on the left by `siteRefProj φ i`. -/
theorem subsetRefProj_insert (φ : ι → EuclideanSpace ℂ β) {i : ι} {T : Finset ι}
    (hi : i ∉ T) : subsetRefProj φ (insert i T) = siteRefProj φ i * subsetRefProj φ T :=
  Finset.noncommProd_insert_of_notMem T i (siteRefProj φ) _ hi

private lemma subsetExcProj_eq_piKronecker (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) :
    subsetExcProj φ T =
      Matrix.piKronecker (fun i ↦ if i ∈ T then 1 - Matrix.pureStateDensity (φ i) else 1) := by
  induction T using Finset.induction_on with
  | empty => simp [Matrix.piKronecker_one]
  | insert i T hi ih =>
    rw [subsetExcProj_insert φ hi, ih, siteExcProj_eq_subsystemLift, subsystemLift_eq_piKronecker,
      Matrix.piKronecker_mul]
    congr 1; ext j a b
    rcases eq_or_ne j i with rfl | hij
    · simp [hi]
    · simp [hij]

private lemma subsetRefProj_eq_piKronecker (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) :
    subsetRefProj φ T =
      Matrix.piKronecker (fun i ↦ if i ∈ T then Matrix.pureStateDensity (φ i) else 1) := by
  induction T using Finset.induction_on with
  | empty => simp [Matrix.piKronecker_one]
  | insert i T hi ih =>
    rw [subsetRefProj_insert φ hi, ih, siteRefProj_def, subsystemLift_eq_piKronecker,
      Matrix.piKronecker_mul]
    congr 1; ext j a b
    rcases eq_or_ne j i with rfl | hij
    · simp [hi]
    · simp [hij]

/-- Entrywise evaluation of `QuantumInformation.subsetExcProj`. -/
@[simp, grind =]
theorem subsetExcProj_apply (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) (σ τ : ι → β) :
    subsetExcProj φ T σ τ =
      ∏ i : ι, if i ∈ T then
        (1 : Matrix β β ℂ) (σ i) (τ i) - φ i (σ i) * star (φ i (τ i))
      else (1 : Matrix β β ℂ) (σ i) (τ i) := by
  rw [subsetExcProj_eq_piKronecker, Matrix.piKronecker_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- Entrywise evaluation of `QuantumInformation.subsetRefProj`. -/
@[simp, grind =]
theorem subsetRefProj_apply (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) (σ τ : ι → β) :
    subsetRefProj φ T σ τ =
      ∏ i : ι, if i ∈ T then φ i (σ i) * star (φ i (τ i))
      else (1 : Matrix β β ℂ) (σ i) (τ i) := by
  rw [subsetRefProj_eq_piKronecker, Matrix.piKronecker_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- For unit reference vectors, `subsetExcProj` sends unions to products. -/
theorem subsetExcProj_union (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (T₁ T₂ : Finset ι) :
    subsetExcProj φ (T₁ ∪ T₂) = subsetExcProj φ T₁ * subsetExcProj φ T₂ := by
  rw [subsetExcProj_eq_piKronecker, subsetExcProj_eq_piKronecker, subsetExcProj_eq_piKronecker,
    Matrix.piKronecker_mul]
  congr 1; ext i a b
  have hidem : (1 - Matrix.pureStateDensity (φ i)) * (1 - Matrix.pureStateDensity (φ i)) =
      1 - Matrix.pureStateDensity (φ i) := by
    rw [one_sub_mul, mul_one_sub, Matrix.pureStateDensity_mul_self_of_norm_eq_one (hφ i)]; abel
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2, hidem]

/-- For unit reference vectors, `subsetExcProj φ T` is idempotent. -/
theorem subsetExcProj_mul_self (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (T : Finset ι) : subsetExcProj φ T * subsetExcProj φ T = subsetExcProj φ T := by
  rw [← subsetExcProj_union φ hφ T T, Finset.union_idempotent]

/-- Every multi-site excitation projection `subsetExcProj φ T` is Hermitian. -/
theorem subsetExcProj_isHermitian (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) :
    (subsetExcProj φ T).IsHermitian := by
  rw [subsetExcProj_eq_piKronecker]
  refine Matrix.IsHermitian.piKronecker fun i ↦ ?_
  split_ifs
  · exact Matrix.isHermitian_one.sub (Matrix.pureStateDensity_isHermitian (φ i))
  · exact Matrix.isHermitian_one

/-- Multi-site excitation projections for any two subsets commute. -/
theorem commute_subsetExcProj (φ : ι → EuclideanSpace ℂ β) (T₁ T₂ : Finset ι) :
    Commute (subsetExcProj φ T₁) (subsetExcProj φ T₂) := by
  rw [Commute, SemiconjBy, subsetExcProj_eq_piKronecker, subsetExcProj_eq_piKronecker,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; ext i a b
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2]

/-- For unit reference vectors, `subsetRefProj` sends unions to products. -/
theorem subsetRefProj_union (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (T₁ T₂ : Finset ι) :
    subsetRefProj φ (T₁ ∪ T₂) = subsetRefProj φ T₁ * subsetRefProj φ T₂ := by
  rw [subsetRefProj_eq_piKronecker, subsetRefProj_eq_piKronecker, subsetRefProj_eq_piKronecker,
    Matrix.piKronecker_mul]
  congr 1; ext i a b
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;>
    simp [h1, h2, Matrix.pureStateDensity_mul_self_of_norm_eq_one (hφ i)]

/-- For unit reference vectors, `subsetRefProj φ T` is idempotent. -/
theorem subsetRefProj_mul_self (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (T : Finset ι) : subsetRefProj φ T * subsetRefProj φ T = subsetRefProj φ T := by
  rw [← subsetRefProj_union φ hφ T T, Finset.union_idempotent]

/-- Every multi-site reference projection `subsetRefProj φ T` is Hermitian. -/
theorem subsetRefProj_isHermitian (φ : ι → EuclideanSpace ℂ β) (T : Finset ι) :
    (subsetRefProj φ T).IsHermitian := by
  rw [subsetRefProj_eq_piKronecker]
  refine Matrix.IsHermitian.piKronecker fun i ↦ ?_
  split_ifs
  · exact Matrix.pureStateDensity_isHermitian (φ i)
  · exact Matrix.isHermitian_one

/-- Multi-site reference projections for any two subsets commute. -/
theorem commute_subsetRefProj (φ : ι → EuclideanSpace ℂ β) (T₁ T₂ : Finset ι) :
    Commute (subsetRefProj φ T₁) (subsetRefProj φ T₂) := by
  rw [Commute, SemiconjBy, subsetRefProj_eq_piKronecker, subsetRefProj_eq_piKronecker,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; ext i a b
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2]

/-- Multi-site excitation and reference projections commute for any two subsets. -/
theorem commute_subsetExcProj_subsetRefProj (φ : ι → EuclideanSpace ℂ β) (T S : Finset ι) :
    Commute (subsetExcProj φ T) (subsetRefProj φ S) := by
  rw [Commute, SemiconjBy, subsetExcProj_eq_piKronecker, subsetRefProj_eq_piKronecker,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; ext i a b
  by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ S <;> simp [h1, h2, one_sub_mul, mul_one_sub]

/-- When `φ` is a family of unit vectors and `T` and `S` overlap, `q_T * p_S = 0`. -/
theorem subsetExcProj_mul_subsetRefProj_eq_zero (φ : ι → EuclideanSpace ℂ β)
    (hφ : ∀ i, ‖φ i‖ = 1) {T S : Finset ι} (hTS : ¬ Disjoint T S) :
    subsetExcProj φ T * subsetRefProj φ S = 0 := by
  obtain ⟨i, hiT, hiS⟩ := Finset.not_disjoint_iff.mp hTS
  rw [subsetExcProj_eq_piKronecker, subsetRefProj_eq_piKronecker, Matrix.piKronecker_mul]
  ext σ τ
  rw [Matrix.piKronecker_apply, Matrix.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have horth : (1 - Matrix.pureStateDensity (φ i)) * Matrix.pureStateDensity (φ i) = 0 := by
    rw [one_sub_mul, Matrix.pureStateDensity_mul_self_of_norm_eq_one (hφ i), sub_self]
  simp [hiT, hiS, horth]

end MulOps

end SiteProjections

/-! ### 2. Excitation Number Operator, Amplitudes, Sector Decomposition, and Falling Factorials -/

section ExcitationObservables

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Total excitation number operator `N = ∑ i, q_i` on `ι → β`. -/
@[expose] def excitationNumberOp (φ : ι → EuclideanSpace ℂ β) : Matrix (ι → β) (ι → β) ℂ :=
  ∑ i : ι, siteExcProj φ i

/-- Definitional expansion of `QuantumInformation.excitationNumberOp`. -/
theorem excitationNumberOp_def (φ : ι → EuclideanSpace ℂ β) :
    excitationNumberOp φ = ∑ i : ι, siteExcProj φ i := by rfl

/-- Entrywise evaluation of `QuantumInformation.excitationNumberOp`. -/
@[simp, grind =]
theorem excitationNumberOp_apply (φ : ι → EuclideanSpace ℂ β) (σ τ : ι → β) :
    excitationNumberOp φ σ τ =
      (Fintype.card ι : ℂ) * (1 : Matrix (ι → β) (ι → β) ℂ) σ τ -
        ∑ i : ι, if ∀ j, j ≠ i → σ j = τ j then φ i (σ i) * star (φ i (τ i)) else 0 := by
  rw [excitationNumberOp_def, Matrix.sum_apply]; simp

/-- The total excitation number operator `excitationNumberOp φ` is Hermitian. -/
theorem excitationNumberOp_isHermitian (φ : ι → EuclideanSpace ℂ β) :
    (excitationNumberOp φ).IsHermitian := by
  rw [excitationNumberOp_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (siteExcProj_isHermitian φ i).eq

section EuclideanOps

variable [Fintype β]

/-- Subset excitation amplitude `ε_T(Ψ) = ‖q_T Ψ‖`. -/
@[expose] def excitationAmplitude (φ : ι → EuclideanSpace ℂ β) (T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) : ℝ :=
  ‖(subsetExcProj φ T).toEuclideanLin Ψ‖

/-- Definitional expansion of `QuantumInformation.excitationAmplitude`. -/
theorem excitationAmplitude_def (φ : ι → EuclideanSpace ℂ β) (T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationAmplitude φ T Ψ = ‖(subsetExcProj φ T).toEuclideanLin Ψ‖ := by rfl

/-- Simp-normal expansion of `QuantumInformation.excitationAmplitude`. -/
@[grind =]
theorem excitationAmplitude_apply (φ : ι → EuclideanSpace ℂ β) (T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationAmplitude φ T Ψ = ‖(subsetExcProj φ T).toEuclideanLin Ψ‖ := by rfl

/-- Diagonal excitation observable `n_T(Ψ) = Re ⟪Ψ, q_T Ψ⟫`. -/
@[expose] def excitationDiagObs (φ : ι → EuclideanSpace ℂ β) (T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) : ℝ :=
  RCLike.re ⟪Ψ, (subsetExcProj φ T).toEuclideanLin Ψ⟫_ℂ

/-- Definitional expansion of `QuantumInformation.excitationDiagObs`. -/
theorem excitationDiagObs_def (φ : ι → EuclideanSpace ℂ β) (T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationDiagObs φ T Ψ = RCLike.re ⟪Ψ, (subsetExcProj φ T).toEuclideanLin Ψ⟫_ℂ := by rfl

/-- Simp-normal expansion of `QuantumInformation.excitationDiagObs`. -/
@[simp, grind =]
theorem excitationDiagObs_apply (φ : ι → EuclideanSpace ℂ β) (T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationDiagObs φ T Ψ = RCLike.re ⟪Ψ, (subsetExcProj φ T).toEuclideanLin Ψ⟫_ℂ := by rfl

private lemma inner_toEuclideanLin_self_of_proj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P)
    (Ψ : EuclideanSpace ℂ κ) :
    ⟪Ψ, P.toEuclideanLin Ψ⟫_ℂ = ⟪P.toEuclideanLin Ψ, P.toEuclideanLin Ψ⟫_ℂ := by
  have hmul : (Pᴴ * P).toEuclideanLin = Pᴴ.toEuclideanLin ∘ₗ P.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 Pᴴ P
  calc ⟪Ψ, P.toEuclideanLin Ψ⟫_ℂ
      = ⟪Ψ, (Pᴴ * P).toEuclideanLin Ψ⟫_ℂ := by rw [hHerm.eq, hIdem]
    _ = ⟪Ψ, P.toEuclideanLin.adjoint (P.toEuclideanLin Ψ)⟫_ℂ := by
        rw [hmul, LinearMap.comp_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = ⟪P.toEuclideanLin Ψ, P.toEuclideanLin Ψ⟫_ℂ :=
        LinearMap.adjoint_inner_right P.toEuclideanLin Ψ (P.toEuclideanLin Ψ)

private lemma norm_toEuclideanLin_le_of_proj {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℂ} (hHerm : P.IsHermitian) (hIdem : P * P = P)
    (Ψ : EuclideanSpace ℂ κ) :
    ‖P.toEuclideanLin Ψ‖ ≤ ‖Ψ‖ := by
  have hQ_herm : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hHerm
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [one_sub_mul, mul_one_sub, hIdem]; abel
  have hP_sq : ‖P.toEuclideanLin Ψ‖ ^ 2 = RCLike.re ⟪Ψ, P.toEuclideanLin Ψ⟫_ℂ := by
    rw [inner_toEuclideanLin_self_of_proj hHerm hIdem Ψ, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hone : (1 : Matrix κ κ ℂ).toEuclideanLin = LinearMap.id := Matrix.toLpLin_one 2
  have hQ_sq : ‖(1 - P).toEuclideanLin Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 - ‖P.toEuclideanLin Ψ‖ ^ 2 := by
    rw [(RCLike.ofReal_re (K := ℂ) (‖(1 - P).toEuclideanLin Ψ‖ ^ 2)).symm, RCLike.ofReal_pow,
      ← inner_self_eq_norm_sq_to_K, ← inner_toEuclideanLin_self_of_proj hQ_herm hQ_idem Ψ,
      map_sub, hone, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right,
      inner_self_eq_norm_sq_to_K, map_sub, ← RCLike.ofReal_pow, RCLike.ofReal_re, ← hP_sq]
  have hle : ‖P.toEuclideanLin Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    linarith [sq_nonneg ‖(1 - P).toEuclideanLin Ψ‖]
  nlinarith [norm_nonneg (P.toEuclideanLin Ψ), norm_nonneg Ψ]

/-- Excitation amplitudes are nonnegative. -/
theorem excitationAmplitude_nonneg (φ : ι → EuclideanSpace ℂ β) (T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) : 0 ≤ excitationAmplitude φ T Ψ := norm_nonneg _

/-- The empty-subset excitation amplitude equals `‖Ψ‖`. -/
@[simp]
theorem excitationAmplitude_empty (φ : ι → EuclideanSpace ℂ β)
    (Ψ : EuclideanSpace ℂ (ι → β)) : excitationAmplitude φ ∅ Ψ = ‖Ψ‖ := by
  simp [excitationAmplitude_apply]

/-- For unit reference vectors, every subset excitation amplitude is bounded above by `‖Ψ‖`. -/
theorem excitationAmplitude_le_norm (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (T : Finset ι) (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationAmplitude φ T Ψ ≤ ‖Ψ‖ :=
  norm_toEuclideanLin_le_of_proj (subsetExcProj_isHermitian φ T)
    (subsetExcProj_mul_self φ hφ T) Ψ

/-- For unit reference vectors, the diagonal observable `n_T(Ψ)` equals `ε_T(Ψ)^2`. -/
theorem excitationDiagObs_eq_sq_excitationAmplitude (φ : ι → EuclideanSpace ℂ β)
    (hφ : ∀ i, ‖φ i‖ = 1) (T : Finset ι) (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationDiagObs φ T Ψ = excitationAmplitude φ T Ψ ^ 2 := by
  rw [excitationDiagObs_def, excitationAmplitude_def,
    inner_toEuclideanLin_self_of_proj (subsetExcProj_isHermitian φ T)
      (subsetExcProj_mul_self φ hφ T) Ψ,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Subset excitation amplitudes are antitone: if `T ⊆ T'` and `φ` consists of unit vectors,
then `ε_{T'}(Ψ) ≤ ε_T(Ψ)`. -/
theorem excitationAmplitude_anti (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    {T T' : Finset ι} (hT : T ⊆ T') (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationAmplitude φ T' Ψ ≤ excitationAmplitude φ T Ψ := by
  have hprod : subsetExcProj φ T' = subsetExcProj φ T' * subsetExcProj φ T := by
    rw [(commute_subsetExcProj φ T' T).eq, ← subsetExcProj_union φ hφ T T',
      Finset.union_eq_right.mpr hT]
  have hmul : (subsetExcProj φ T' * subsetExcProj φ T).toEuclideanLin =
      (subsetExcProj φ T').toEuclideanLin ∘ₗ (subsetExcProj φ T).toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  rw [excitationAmplitude_def, excitationAmplitude_def, hprod, hmul, LinearMap.comp_apply]
  exact norm_toEuclideanLin_le_of_proj (subsetExcProj_isHermitian φ T')
    (subsetExcProj_mul_self φ hφ T') _

/-- Diagonal excitation observables are antitone: if `T ⊆ T'` and `φ` consists of unit
vectors, then `n_{T'}(Ψ) ≤ n_T(Ψ)`. -/
theorem excitationDiagObs_anti (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    {T T' : Finset ι} (hT : T ⊆ T') (Ψ : EuclideanSpace ℂ (ι → β)) :
    excitationDiagObs φ T' Ψ ≤ excitationDiagObs φ T Ψ := by
  rw [excitationDiagObs_eq_sq_excitationAmplitude φ hφ T' Ψ,
    excitationDiagObs_eq_sq_excitationAmplitude φ hφ T Ψ]
  exact sq_le_sq' (by linarith [excitationAmplitude_nonneg φ T' Ψ,
    excitationAmplitude_nonneg φ T Ψ]) (excitationAmplitude_anti φ hφ hT Ψ)

/-- Expectation value of the excitation number operator: `Re ⟪Ψ, N Ψ⟫ = ∑ i, ε_{i}(Ψ)^2`. -/
theorem expectation_excitationNumberOp_eq_sum (φ : ι → EuclideanSpace ℂ β)
    (hφ : ∀ i, ‖φ i‖ = 1) (Ψ : EuclideanSpace ℂ (ι → β)) :
    RCLike.re ⟪Ψ, (excitationNumberOp φ).toEuclideanLin Ψ⟫_ℂ =
      ∑ i : ι, excitationAmplitude φ {i} Ψ ^ 2 := by
  rw [excitationNumberOp_def, map_sum, LinearMap.sum_apply, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← subsetExcProj_singleton φ i, ← excitationDiagObs_def,
    excitationDiagObs_eq_sq_excitationAmplitude φ hφ {i} Ψ]

/-- Sector component `(q_T p_{S \ T}) Ψ` of `Ψ` on subsystem `S` and excited subset `T`. -/
@[expose] def sectorComponent (φ : ι → EuclideanSpace ℂ β) (S T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) : EuclideanSpace ℂ (ι → β) :=
  (subsetExcProj φ T * subsetRefProj φ (S \ T)).toEuclideanLin Ψ

/-- Definitional expansion of `QuantumInformation.sectorComponent`. -/
theorem sectorComponent_def (φ : ι → EuclideanSpace ℂ β) (S T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) :
    sectorComponent φ S T Ψ =
      (subsetExcProj φ T * subsetRefProj φ (S \ T)).toEuclideanLin Ψ := by rfl

/-- Entrywise evaluation of `QuantumInformation.sectorComponent`. -/
@[simp, grind =]
theorem sectorComponent_apply (φ : ι → EuclideanSpace ℂ β) (S T : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) (σ : ι → β) :
    sectorComponent φ S T Ψ σ =
      ∑ τ : ι → β, (subsetExcProj φ T * subsetRefProj φ (S \ T)) σ τ * Ψ τ := by
  rw [sectorComponent_def]; rfl

private lemma sum_subsetExcProj_mul_subsetRefProj (φ : ι → EuclideanSpace ℂ β) (S : Finset ι) :
    ∑ T ∈ S.powerset, subsetExcProj φ T * subsetRefProj φ (S \ T) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : (∑ T ∈ S.powerset, subsetExcProj φ T * subsetRefProj φ (insert i S \ T)) =
          siteRefProj φ i * ∑ T ∈ S.powerset, subsetExcProj φ T * subsetRefProj φ (S \ T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hiT : i ∉ T := fun h ↦ hi (Finset.mem_powerset.mp hT h)
        rw [Finset.insert_sdiff_of_notMem _ hiT,
          subsetRefProj_insert φ (Finset.notMem_sdiff_of_notMem_left hi),
          ← Matrix.mul_assoc, ← subsetRefProj_singleton φ i,
          (commute_subsetExcProj_subsetRefProj φ T {i}).eq, subsetRefProj_singleton,
          Matrix.mul_assoc]
      have h2 : (∑ T ∈ S.powerset.image (insert i),
            subsetExcProj φ T * subsetRefProj φ (insert i S \ T)) =
          siteExcProj φ i * ∑ T ∈ S.powerset, subsetExcProj φ T * subsetRefProj φ (S \ T) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hsdiff : insert i S \ insert i T = S \ T := by
            ext x; by_cases hx : x = i <;> simp [hx, hi]
          rw [hsdiff, subsetExcProj_insert φ (fun h ↦ hi (Finset.mem_powerset.mp hT h)),
            Matrix.mul_assoc]
        · intro T₁ hT₁ T₂ hT₂ heq
          rw [← Finset.erase_insert (fun h ↦ hi (Finset.mem_powerset.mp hT₁ h)), heq,
            Finset.erase_insert (fun h ↦ hi (Finset.mem_powerset.mp hT₂ h))]
      rw [h1, h2, ih, Matrix.mul_one, Matrix.mul_one, siteExcProj_def, add_sub_cancel]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
      exact hi (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i T'))

/-- Completeness of the sector decomposition:
`∑ T ∈ S.powerset, sectorComponent φ S T Ψ = Ψ`. -/
theorem sum_sectorComponent_eq (φ : ι → EuclideanSpace ℂ β) (S : Finset ι)
    (Ψ : EuclideanSpace ℂ (ι → β)) :
    ∑ T ∈ S.powerset, sectorComponent φ S T Ψ = Ψ := by
  have hone : (1 : Matrix (ι → β) (ι → β) ℂ).toEuclideanLin = LinearMap.id :=
    Matrix.toLpLin_one 2
  simp only [sectorComponent_def, ← LinearMap.sum_apply, ← map_sum,
    sum_subsetExcProj_mul_subsetRefProj, hone, LinearMap.id_apply]

/-- Orthogonality of distinct sector components when `φ` is a family of unit vectors. -/
theorem inner_sectorComponent_eq_zero (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    {S T₁ T₂ : Finset ι} (hT₁ : T₁ ∈ S.powerset) (hT₂ : T₂ ∈ S.powerset) (hne : T₁ ≠ T₂)
    (Ψ : EuclideanSpace ℂ (ι → β)) :
    ⟪sectorComponent φ S T₁ Ψ, sectorComponent φ S T₂ Ψ⟫_ℂ = 0 := by
  have hinter : ¬ Disjoint T₁ (S \ T₂) ∨ ¬ Disjoint T₂ (S \ T₁) := by
    by_contra h; push Not at h
    refine hne (Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_))
    · by_contra hx2
      exact Finset.disjoint_left.mp h.1 hx
        (Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hT₁ hx, hx2⟩)
    · by_contra hx1
      exact Finset.disjoint_left.mp h.2 hx
        (Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hT₂ hx, hx1⟩)
  have hprod0 : (subsetExcProj φ T₁ * subsetRefProj φ (S \ T₁))ᴴ *
      (subsetExcProj φ T₂ * subsetRefProj φ (S \ T₂)) = 0 := by
    rw [Matrix.conjTranspose_mul, (subsetRefProj_isHermitian φ (S \ T₁)).eq,
      (subsetExcProj_isHermitian φ T₁).eq]
    rcases hinter with h | h
    · calc subsetRefProj φ (S \ T₁) * subsetExcProj φ T₁ *
            (subsetExcProj φ T₂ * subsetRefProj φ (S \ T₂))
          = subsetRefProj φ (S \ T₁) *
              ((subsetExcProj φ T₁ * subsetRefProj φ (S \ T₂)) * subsetExcProj φ T₂) := by
            rw [(commute_subsetExcProj_subsetRefProj φ T₂ (S \ T₂)).eq]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [subsetExcProj_mul_subsetRefProj_eq_zero φ hφ h, Matrix.zero_mul,
            Matrix.mul_zero]
    · calc subsetRefProj φ (S \ T₁) * subsetExcProj φ T₁ *
            (subsetExcProj φ T₂ * subsetRefProj φ (S \ T₂))
          = subsetExcProj φ T₁ *
              ((subsetExcProj φ T₂ * subsetRefProj φ (S \ T₁)) * subsetRefProj φ (S \ T₂)) := by
            rw [(commute_subsetExcProj_subsetRefProj φ T₁ (S \ T₁)).symm.eq]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (subsetRefProj φ (S \ T₁)),
              (commute_subsetExcProj_subsetRefProj φ T₂ (S \ T₁)).symm.eq, Matrix.mul_assoc]
        _ = 0 := by rw [subsetExcProj_mul_subsetRefProj_eq_zero φ hφ h, Matrix.zero_mul,
            Matrix.mul_zero]
  have hmul : ((subsetExcProj φ T₁ * subsetRefProj φ (S \ T₁))ᴴ *
      (subsetExcProj φ T₂ * subsetRefProj φ (S \ T₂))).toEuclideanLin =
      (subsetExcProj φ T₁ * subsetRefProj φ (S \ T₁))ᴴ.toEuclideanLin ∘ₗ
        (subsetExcProj φ T₂ * subsetRefProj φ (S \ T₂)).toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  rw [sectorComponent_def, sectorComponent_def,
    ← LinearMap.adjoint_inner_right
      ((subsetExcProj φ T₁ * subsetRefProj φ (S \ T₁)).toEuclideanLin),
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
    ← hmul, hprod0, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- Parseval identity across excitation sectors for unit reference vectors:
`∑ T ∈ S.powerset, ‖sectorComponent φ S T Ψ‖ ^ 2 = ‖Ψ‖ ^ 2`. -/
theorem sum_norm_sq_sectorComponent_eq (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (S : Finset ι) (Ψ : EuclideanSpace ℂ (ι → β)) :
    ∑ T ∈ S.powerset, ‖sectorComponent φ S T Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  have hinner : ⟪∑ T ∈ S.powerset, sectorComponent φ S T Ψ,
      ∑ T ∈ S.powerset, sectorComponent φ S T Ψ⟫_ℂ =
      ∑ T ∈ S.powerset, ⟪sectorComponent φ S T Ψ, sectorComponent φ S T Ψ⟫_ℂ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single T₁]
    · exact fun T₂ hT₂ hne ↦ inner_sectorComponent_eq_zero φ hφ hT₂ hT₁ hne Ψ
    · exact fun hnot ↦ absurd hT₁ hnot
  rw [sum_sectorComponent_eq] at hinner
  have hre := congrArg RCLike.re hinner
  simp only [inner_self_eq_norm_sq_to_K, map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
  exact hre.symm

/-- Falling factorial operator `A^{(m)} = A (A - 1) ⋯ (A - m + 1)`. -/
@[expose] def descFactorialOp {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (m : ℕ) :
    Matrix κ κ ℂ :=
  Nat.rec 1 (fun k acc ↦ acc * (A - (k : ℂ) • 1)) m

/-- Definitional expansion of `QuantumInformation.descFactorialOp`. -/
theorem descFactorialOp_def {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (m : ℕ) :
    descFactorialOp A m = Nat.rec 1 (fun k acc ↦ acc * (A - (k : ℂ) • 1)) m := by rfl

/-- Zero-th falling factorial operator equals `1`. -/
@[simp, grind =]
theorem descFactorialOp_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) :
    descFactorialOp A 0 = 1 := by rfl

/-- Recursive step of `QuantumInformation.descFactorialOp`. -/
@[simp, grind =]
theorem descFactorialOp_succ {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (m : ℕ) :
    descFactorialOp A (m + 1) = descFactorialOp A m * (A - (m : ℂ) • 1) := by rfl

private lemma subsetExcProj_mul_siteExcProj_of_mem (φ : ι → EuclideanSpace ℂ β)
    (hφ : ∀ i, ‖φ i‖ = 1) {T : Finset ι} {j : ι} (hj : j ∈ T) :
    subsetExcProj φ T * siteExcProj φ j = subsetExcProj φ T := by
  rw [← Finset.insert_erase hj, subsetExcProj_insert φ (Finset.notMem_erase j T),
    Matrix.mul_assoc, ← subsetExcProj_singleton φ j,
    (commute_subsetExcProj φ (T.erase j) {j}).eq]
  simp only [subsetExcProj_singleton, ← Matrix.mul_assoc, siteExcProj_mul_self φ hφ j]

private lemma sum_powersetCard_insert_eq {M : Type*} [AddCommMonoid M]
    (f : Finset ι → M) (m : ℕ) :
    ∑ T ∈ Finset.univ.powersetCard m, ∑ j ∈ Finset.univ \ T, f (insert j T) =
      (m + 1) • ∑ S ∈ Finset.univ.powersetCard (m + 1), f S := by
  let P := (Finset.univ.powersetCard m).sigma (fun T : Finset ι ↦ Finset.univ \ T)
  let Q := (Finset.univ.powersetCard (m + 1)).sigma (fun S : Finset ι ↦ S)
  have hbij : ∑ x ∈ P, f (insert x.2 x.1) = ∑ y ∈ Q, f y.1 := by
    refine Finset.sum_bij' (fun x _ ↦ ⟨insert x.2 x.1, x.2⟩) (fun y _ ↦ ⟨y.1.erase y.2, y.2⟩)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hx.2.2, hx.1.2]⟩, Finset.mem_insert_self x.2 x.1⟩
    · rw [Finset.mem_sigma, Finset.mem_powersetCard] at hy
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_erase_of_mem hy.2, hy.1.2, Nat.add_sub_cancel]⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.2, Finset.notMem_erase y.2 y.1⟩⟩
    · rw [Finset.mem_sigma, Finset.mem_sdiff] at hx
      exact Sigma.ext (Finset.erase_insert hx.2.2) (heq_of_eq rfl)
    · rw [Finset.mem_sigma] at hy
      exact Sigma.ext (Finset.insert_erase hy.2) (heq_of_eq rfl)
  rw [Finset.sum_sigma, Finset.sum_sigma] at hbij
  rw [hbij, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  dsimp only
  rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2]

/-- **Combinatorial falling-factorial identity**: for unit reference vectors, the `m`-th falling
factorial of `excitationNumberOp φ` equals `m!` times the sum of all `m`-site excitation
projections `subsetExcProj φ T` (`|T| = m`). -/
theorem descFactorialOp_excitationNumberOp (φ : ι → EuclideanSpace ℂ β) (hφ : ∀ i, ‖φ i‖ = 1)
    (m : ℕ) :
    descFactorialOp (excitationNumberOp φ) m =
      (Nat.factorial m : ℂ) • ∑ T ∈ Finset.univ.powersetCard m, subsetExcProj φ T := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descFactorialOp_succ, ih, smul_mul_assoc, Nat.factorial_succ, Nat.cast_mul,
      mul_comm ((m + 1 : ℕ) : ℂ) (Nat.factorial m : ℂ), mul_smul]
    congr 1
    rw [excitationNumberOp_def, Finset.sum_mul]
    have hterm : ∀ T ∈ Finset.univ.powersetCard m,
        subsetExcProj φ T * ((∑ j : ι, siteExcProj φ j) - (m : ℂ) • 1) =
          ∑ j ∈ Finset.univ \ T, subsetExcProj φ (insert j T) := by
      intro T hT
      rw [mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.mul_one]
      have hsplit : (∑ j : ι, subsetExcProj φ T * siteExcProj φ j) =
          (∑ j ∈ T, subsetExcProj φ T * siteExcProj φ j) +
            ∑ j ∈ Finset.univ \ T, subsetExcProj φ T * siteExcProj φ j := by
        rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
      have hmem : (∑ j ∈ T, subsetExcProj φ T * siteExcProj φ j) = (m : ℂ) • subsetExcProj φ T := by
        rw [Finset.sum_congr rfl fun j hj ↦ subsetExcProj_mul_siteExcProj_of_mem φ hφ hj,
          Finset.sum_const, (Finset.mem_powersetCard.mp hT).2,
          ← Nat.cast_smul_eq_nsmul ℂ m (subsetExcProj φ T)]
      have hnmem : (∑ j ∈ Finset.univ \ T, subsetExcProj φ T * siteExcProj φ j) =
          ∑ j ∈ Finset.univ \ T, subsetExcProj φ (insert j T) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← subsetExcProj_singleton φ j, (commute_subsetExcProj φ T {j}).eq,
          subsetExcProj_singleton, ← subsetExcProj_insert φ (Finset.mem_sdiff.mp hj).2]
      rw [hsplit, hmem, hnmem, add_sub_cancel_left]
    rw [Finset.sum_congr rfl hterm, sum_powersetCard_insert_eq (subsetExcProj φ) m,
      ← Nat.cast_smul_eq_nsmul ℂ (m + 1) _]

end EuclideanOps

end ExcitationObservables

/-! ### 3. Rank-One Outer Product and Exact Trace Norm -/

section RankOne

/-- Rank-one outer-product matrix `|u⟩⟨v|` with entries `u a * star (v b)`. -/
@[expose] def rankOneOuter {κ : Type*} (u v : EuclideanSpace ℂ κ) : Matrix κ κ ℂ :=
  Matrix.of fun a b ↦ u a * star (v b)

/-- Definitional expansion of `QuantumInformation.rankOneOuter`. -/
theorem rankOneOuter_def {κ : Type*} (u v : EuclideanSpace ℂ κ) :
    rankOneOuter u v = Matrix.of fun a b ↦ u a * star (v b) := by rfl

/-- Entrywise evaluation of `QuantumInformation.rankOneOuter`. -/
@[simp, grind =]
theorem rankOneOuter_apply {κ : Type*} (u v : EuclideanSpace ℂ κ) (a b : κ) :
    rankOneOuter u v a b = u a * star (v b) := by rfl

/-- On equal vectors, `rankOneOuter u u` coincides with `Matrix.pureStateDensity u`. -/
theorem rankOneOuter_self {κ : Type*} (u : EuclideanSpace ℂ κ) :
    rankOneOuter u u = Matrix.pureStateDensity u := by rfl

/-- Left zero vanishing for `QuantumInformation.rankOneOuter`. -/
@[simp]
theorem rankOneOuter_zero_left {κ : Type*} (v : EuclideanSpace ℂ κ) :
    rankOneOuter (0 : EuclideanSpace ℂ κ) v = 0 := by ext a b; simp

/-- Right zero vanishing for `QuantumInformation.rankOneOuter`. -/
@[simp]
theorem rankOneOuter_zero_right {κ : Type*} (u : EuclideanSpace ℂ κ) :
    rankOneOuter u (0 : EuclideanSpace ℂ κ) = 0 := by ext a b; simp

private lemma toEuclideanLin_rankOneOuter_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u v x : EuclideanSpace ℂ κ) :
    (rankOneOuter u v).toEuclideanLin x = ⟪v, x⟫_ℂ • u := by
  refine PiLp.ext fun a ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneOuter_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul,
    RCLike.star_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma orthonormal_fin_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : E} (hw : ‖w‖ = 1) : Orthonormal ℂ (fun _ : Fin 1 ↦ w) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [Subsingleton.elim i j, inner_self_eq_norm_sq_to_K, hw]

/-- **Exact trace norm of a rank-one outer product**: `‖|u⟩⟨v|‖₁ = ‖u‖ * ‖v‖`. -/
theorem traceNorm_rankOneOuter {κ : Type*} [Fintype κ] (u v : EuclideanSpace ℂ κ) :
    (rankOneOuter u v).traceNorm = ‖u‖ * ‖v‖ := by
  classical
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  obtain ⟨k₀, _⟩ : ∃ k₀ : κ, u k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (PiLp.ext h)
  have hnonempty : Nonempty κ := ⟨k₀⟩
  have hcard : 1 ≤ Module.finrank ℂ (EuclideanSpace ℂ κ) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  set T : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ := (rankOneOuter u v).toEuclideanLin
  have hrange : LinearMap.range T ≤ Submodule.span ℂ {u} := by
    rintro y ⟨x, rfl⟩
    rw [show T x = ⟪v, x⟫_ℂ • u from toEuclideanLin_rankOneOuter_apply u v x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hrank : Module.finrank ℂ (LinearMap.range T) ≤ 1 :=
    (Submodule.finrank_mono hrange).trans (finrank_span_singleton hu).le
  rw [Matrix.traceNorm_eq_nuclear, ← LinearMap.kyFanSum_eq_nuclear T hrank]
  refine le_antisymm ?_ ?_
  · obtain ⟨u₁, v₁, hu₁, hv₁, huv₁⟩ :=
      LinearMap.exists_orthonormal_sum_inner_eq_kyFanSum T (k := 1) hcard hcard
    have hnorm := congrArg norm huv₁
    rw [Fin.sum_univ_one,
      show T (v₁ 0) = ⟪v, v₁ 0⟫_ℂ • u from toEuclideanLin_rankOneOuter_apply u v (v₁ 0),
      inner_smul_right, RCLike.norm_of_nonneg (T.kyFanSum_nonneg 1), norm_mul] at hnorm
    have h1 : ‖⟪v, v₁ 0⟫_ℂ‖ ≤ ‖v‖ := by
      simpa [hv₁.norm_eq_one 0] using norm_inner_le_norm v (v₁ 0)
    have h2 : ‖⟪u₁ 0, u⟫_ℂ‖ ≤ ‖u‖ := by
      simpa [hu₁.norm_eq_one 0] using norm_inner_le_norm (u₁ 0) u
    calc T.kyFanSum 1 = ‖⟪v, v₁ 0⟫_ℂ‖ * ‖⟪u₁ 0, u⟫_ℂ‖ := hnorm.symm
      _ ≤ ‖v‖ * ‖u‖ := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ = ‖u‖ * ‖v‖ := mul_comm ‖v‖ ‖u‖
  · have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u₀ : EuclideanSpace ℂ κ := (‖u‖⁻¹ : ℂ) • u
    let v₀ : EuclideanSpace ℂ κ := (‖v‖⁻¹ : ℂ) • v
    have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, norm_smul, hu_norm]
    have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, norm_smul, hv_norm]
    have hkf := LinearMap.norm_sum_inner_le_kyFanSum T
      (orthonormal_fin_one hu₀_norm) (orthonormal_fin_one hv₀_norm)
    simp only [Fintype.card_fin, Fin.sum_univ_one] at hkf
    have heval : ‖⟪u₀, T v₀⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
      rw [show T v₀ = ⟪v, v₀⟫_ℂ • u from toEuclideanLin_rankOneOuter_apply u v v₀,
        inner_smul_right]
      simp only [u₀, v₀, inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K,
        Complex.coe_algebraMap, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_norm, sq]
      field_simp [hu_norm, hv_norm]
    linarith

end RankOne

/-! ### 4. Two-Qubit Positive and Negative Excitation Witnesses -/

section Witnesses

private lemma toEuclideanLin_single_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (s σ : κ) :
    (A.toEuclideanLin (EuclideanSpace.single s (1 : ℂ))) σ = A σ s := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Concrete two-qubit (`ι = Fin 2`, `β = Fin 2`) witness pair demonstrating:
1. a normalized product reference state `Ψ₀ = |00⟩` with vanishing single-site excitation
   amplitude `excitationAmplitude φ {0} Ψ₀ = 0` and vanishing expected excitation number, and
2. an orthogonal normalized doubly-excited state `Ψ₁ = |11⟩` with maximal two-site excitation
   amplitude `excitationAmplitude φ {0, 1} Ψ₁ = 1` and expected excitation number `2`. -/
theorem exists_twoQubit_excitation_witnesses :
    ∃ (φ : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (Ψ₀ Ψ₁ : EuclideanSpace ℂ (Fin 2 → Fin 2)),
      (∀ i, ‖φ i‖ = 1) ∧ ‖Ψ₀‖ = 1 ∧ ‖Ψ₁‖ = 1 ∧ ⟪Ψ₀, Ψ₁⟫_ℂ = 0 ∧
      excitationAmplitude φ {0} Ψ₀ = 0 ∧
      RCLike.re ⟪Ψ₀, (excitationNumberOp φ).toEuclideanLin Ψ₀⟫_ℂ = 0 ∧
      excitationAmplitude φ {0, 1} Ψ₁ = 1 ∧
      RCLike.re ⟪Ψ₁, (excitationNumberOp φ).toEuclideanLin Ψ₁⟫_ℂ = 2 := by
  let φ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℂ)
  let s₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let s₁ : Fin 2 → Fin 2 := fun _ ↦ 1
  let Ψ₀ : EuclideanSpace ℂ (Fin 2 → Fin 2) := EuclideanSpace.single s₀ (1 : ℂ)
  let Ψ₁ : EuclideanSpace ℂ (Fin 2 → Fin 2) := EuclideanSpace.single s₁ (1 : ℂ)
  have hφ : ∀ i, ‖φ i‖ = 1 := fun i ↦ by simp [φ]
  have hΨ₀_norm : ‖Ψ₀‖ = 1 := by simp [Ψ₀]
  have hΨ₁_norm : ‖Ψ₁‖ = 1 := by simp [Ψ₁]
  have hs_ne : s₀ ≠ s₁ := fun h ↦ absurd (congrFun h 0) (by decide)
  have h_orth : ⟪Ψ₀, Ψ₁⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [Ψ₁, hs_ne.symm]
  have hone : (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ).toEuclideanLin = LinearMap.id :=
    Matrix.toLpLin_one 2
  have h_ref_Ψ₀ : ∀ i : Fin 2, (siteRefProj φ i).toEuclideanLin Ψ₀ = Ψ₀ := by
    intro i
    refine PiLp.ext fun σ ↦ ?_
    change ((siteRefProj φ i).toEuclideanLin Ψ₀) σ = Ψ₀ σ
    rw [toEuclideanLin_single_one]
    change siteRefProj φ i σ s₀ = (EuclideanSpace.single s₀ (1 : ℂ)) σ
    rw [siteRefProj_apply, PiLp.single_apply]
    by_cases h : σ = s₀
    · subst h; simp [φ, s₀]
    · obtain ⟨j, hj⟩ : ∃ j : Fin 2, σ j ≠ 0 := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases eq_or_ne j i with rfl | hij
      · simp [φ, s₀, hj, h]
      · have hnot : ¬ ∀ k, k ≠ i → σ k = 0 := fun hk ↦ hj (hk j hij)
        simp [s₀, hnot, h]
  have h_exc_Ψ₀ : ∀ i : Fin 2, (siteExcProj φ i).toEuclideanLin Ψ₀ = 0 := fun i ↦ by
    rw [siteExcProj_def, map_sub, hone, LinearMap.sub_apply, LinearMap.id_apply,
      h_ref_Ψ₀ i, sub_self]
  have h_amp_Ψ₀ : excitationAmplitude φ {0} Ψ₀ = 0 := by
    rw [excitationAmplitude_def, subsetExcProj_singleton, h_exc_Ψ₀ 0, norm_zero]
  have h_num_Ψ₀ : RCLike.re ⟪Ψ₀, (excitationNumberOp φ).toEuclideanLin Ψ₀⟫_ℂ = 0 := by
    rw [expectation_excitationNumberOp_eq_sum φ hφ Ψ₀]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [excitationAmplitude_def, subsetExcProj_singleton, h_exc_Ψ₀ i, norm_zero, sq, mul_zero]
  have h_ref_Ψ₁ : ∀ i : Fin 2, (siteRefProj φ i).toEuclideanLin Ψ₁ = 0 := by
    intro i
    refine PiLp.ext fun σ ↦ ?_
    change ((siteRefProj φ i).toEuclideanLin Ψ₁) σ = 0
    rw [toEuclideanLin_single_one, siteRefProj_apply]
    simp [φ, s₁, PiLp.single_apply]
  have h_exc_Ψ₁ : ∀ i : Fin 2, (siteExcProj φ i).toEuclideanLin Ψ₁ = Ψ₁ := fun i ↦ by
    rw [siteExcProj_def, map_sub, hone, LinearMap.sub_apply, LinearMap.id_apply,
      h_ref_Ψ₁ i, sub_zero]
  have h_amp_Ψ₁ : excitationAmplitude φ {0, 1} Ψ₁ = 1 := by
    have h01 : ({0, 1} : Finset (Fin 2)) = insert 0 {1} := rfl
    have hmul : (siteExcProj φ 0 * siteExcProj φ 1).toEuclideanLin =
        (siteExcProj φ 0).toEuclideanLin ∘ₗ (siteExcProj φ 1).toEuclideanLin :=
      Matrix.toLpLin_mul 2 2 2 _ _
    rw [excitationAmplitude_def, h01, subsetExcProj_insert φ (by decide),
      subsetExcProj_singleton, hmul, LinearMap.comp_apply, h_exc_Ψ₁ 1, h_exc_Ψ₁ 0, hΨ₁_norm]
  have h_num_Ψ₁ : RCLike.re ⟪Ψ₁, (excitationNumberOp φ).toEuclideanLin Ψ₁⟫_ℂ = 2 := by
    rw [expectation_excitationNumberOp_eq_sum φ hφ Ψ₁, Fin.sum_univ_two]
    have h0 : excitationAmplitude φ {0} Ψ₁ = 1 := by
      rw [excitationAmplitude_def, subsetExcProj_singleton, h_exc_Ψ₁ 0, hΨ₁_norm]
    have h1 : excitationAmplitude φ {1} Ψ₁ = 1 := by
      rw [excitationAmplitude_def, subsetExcProj_singleton, h_exc_Ψ₁ 1, hΨ₁_norm]
    rw [h0, h1]
    norm_num
  exact ⟨φ, Ψ₀, Ψ₁, hφ, hΨ₀_norm, hΨ₁_norm, h_orth, h_amp_Ψ₀, h_num_Ψ₀, h_amp_Ψ₁, h_num_Ψ₁⟩

end Witnesses

end QuantumInformation

end
