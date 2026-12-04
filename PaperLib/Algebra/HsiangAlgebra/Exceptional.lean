module

public import PaperLib.Algebra.HsiangAlgebra.Defs
public import PaperLib.Algebra.HsiangAlgebra.Basic
public import PaperLib.Algebra.HsiangAlgebra.HiddenJordan
public import PaperLib.Algebra.HsiangAlgebra.Polar
public import PaperLib.Algebra.HsiangAlgebra.RankThreeJordan
public import PaperLib.Algebra.HsiangAlgebra.KillingForm
public import PaperLib.Algebra.HsiangAlgebra.PolarSimplicity

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Classification of Killing-Metrized and Exceptional Hsiang Algebras

Master synthesis theorems combining `Polar`, `RankThreeJordan`, `KillingForm`, and
`PolarSimplicity` for finite-dimensional normalized radial Hsiang algebras ($\theta = 4/3$,
`HsiangAlgebra` namespace):

1. **Killing-metrizability characterization**:
   - `HsiangAlgebra.killingBilinForm_eq_smul_of_isExceptional`: every exceptional normalized radial
     Hsiang algebra has Killing form proportional to `B` with positive scalar `killingLambda c`.
   - `HsiangAlgebra.isKillingMetrized_of_isExceptional`: every exceptional normalized radial Hsiang
     algebra is Killing-metrized.
   - `HsiangAlgebra.isKillingMetrized_iff_exceptional_or_mutant`: a finite-dimensional normalized
     radial Hsiang algebra with nonzero multiplication is Killing-metrized if and only if it is
     exceptional or a mutant polar algebra.
2. **Idempotent invariance, Hurwitz dimension, and divisibility by 3**:
   - `HsiangAlgebra.peirceDims_eq_of_isExceptional`: Peirce dimensions `(n₁, n₂)` of an exceptional
     normalized radial Hsiang algebra are independent of the choice of nonzero idempotent.
   - `HsiangAlgebra.peirceDimNegHalf_mem_of_isExceptional`: in an exceptional normalized radial
     Hsiang algebra, `n₂ ∈ {0, 5, 8, 14, 26}`.
   - `HsiangAlgebra.exists_hurwitzDim_of_isKillingMetrized`: in a Killing-metrized normalized radial
     Hsiang algebra with `n₂ > 0` (i.e. not of eikonal/Cartan type), there exists
     `d ∈ {0, 1, 2, 4, 8}` such that `HasHurwitzDim A d` (i.e. `n₂ = 3 d + 2` for every nonzero
     idempotent) and `dim A = 3 * (2 * d + 1 + n₁)`.
3. **Exceptional Peirce dimension classification and dimension bound `dim A ≤ 72`**:
   - `HsiangAlgebra.peirceDims_mem_exceptionalPeirceTable_of_isExceptional`: every exceptional
     normalized radial Hsiang algebra has `(dim A, n₁, n₂) ∈ exceptionalPeirceTable` and
     `dim A ≤ 72`.
   - `HsiangAlgebra.finrank_le_seventyTwo_of_isKillingMetrized`: every Killing-metrized normalized
     radial Hsiang algebra with nonzero multiplication satisfies `dim A ≤ 72`.

## Main declarations

- `HsiangAlgebra.killingBilinForm_eq_smul_of_isExceptional`
- `HsiangAlgebra.isKillingMetrized_of_isExceptional`
- `HsiangAlgebra.isKillingMetrized_iff_exceptional_or_mutant`
- `HsiangAlgebra.peirceDims_eq_of_isExceptional`
- `HsiangAlgebra.peirceDimNegHalf_mem_of_isExceptional`
- `HsiangAlgebra.finrank_eq_three_mul_of_hasHurwitzDimAt`
- `HsiangAlgebra.exists_hurwitzDim_of_isKillingMetrized`
- `HsiangAlgebra.peirceDims_mem_exceptionalPeirceTable_of_isExceptional`
- `HsiangAlgebra.finrank_le_seventyTwo_of_isExceptional`
- `HsiangAlgebra.finrank_le_seventyTwo_of_isKillingMetrized`

## Source correspondence

- Literature: Nadirashvili--Tkachev--Vlăduţ, *Nonlinear Elliptic Equations and Nonassociative
  Algebras* (AMS, 2014), Ch. 6 (Proposition 6.11.1, Theorem 6.11.2).
-/

public section

namespace HsiangAlgebra

section ExceptionalSynthesis

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [FiniteDimensional ℝ A]

/-- Every nonzero idempotent `c` of a finite-dimensional exceptional normalized radial Hsiang
algebra yields a simple hidden Euclidean Jordan algebra `HiddenJordanAlg h hc hcc`. -/
private lemma simple_hiddenJordan_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) :
    ∀ (c : A) (hc : c ≠ 0) (hcc : c * c = c),
      peirceDimNegHalf c = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h.1 hc hcc) :=
  fun _ hc hcc ↦ Or.inr ((isSimple_hiddenJordan_iff_isExceptional h.1 hc hcc).mpr h)

/-- Existence of a nonzero idempotent in any finite-dimensional exceptional normalized radial
Hsiang algebra. -/
private lemma exists_idempotent_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) :
    ∃ c : A, c ≠ 0 ∧ c * c = c := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h.1)
  exact exists_ne_zero_idempotent_of_mul_ne_zero hB hI h.2.1

/-- **Killing proportionality for exceptional Hsiang algebras**: in a finite-dimensional
exceptional normalized radial Hsiang algebra `(A, B)` with nonzero idempotent `c`, the Killing
bilinear form equals `killingLambda c • B`. -/
theorem killingBilinForm_eq_smul_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    ∀ x y : A, killingBilinForm A x y = killingLambda c * B x y :=
  killingBilinForm_eq_smul_of_simple_hiddenJordan h.1 hc hcc
    (simple_hiddenJordan_of_isExceptional h)

/-- **Exceptional Hsiang algebras are Killing-metrized**: every finite-dimensional exceptional
normalized radial Hsiang algebra satisfies `IsKillingMetrized A`. -/
theorem isKillingMetrized_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) : IsKillingMetrized A := by
  obtain ⟨c, hc, hcc⟩ := exists_idempotent_of_isExceptional h
  exact isKillingMetrized_of_simple_hiddenJordan h.1 hc hcc
    (simple_hiddenJordan_of_isExceptional h)

/-- **Killing-metrizability characterization**: a finite-dimensional normalized radial Hsiang
algebra `(A, B)` with nonzero multiplication is Killing-metrized if and only if it is either
exceptional or a mutant polar algebra. -/
theorem isKillingMetrized_iff_exceptional_or_mutant {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) (hmul : ∃ x y : A, x * y ≠ 0) :
    IsKillingMetrized A ↔ IsExceptionalHsiangAlg B ∨ IsMutantPolarAlg B := by
  constructor
  · intro hK
    by_cases hP : IsAlgebraIsoToPolar A
    · right
      have hPB : IsPolarAlg B := h.isPolarAlg_iff_isAlgebraIsoToPolar.mpr hP
      exact hPB.isKillingMetrized_iff_mutant.mp hK
    · left
      exact ⟨h, hmul, hP⟩
  · rintro (hExc | hMut)
    · exact isKillingMetrized_of_isExceptional hExc
    · exact hMut.isKillingMetrized

/-- **Idempotent invariance of Peirce dimensions**: in a finite-dimensional exceptional normalized
radial Hsiang algebra, every two nonzero idempotents have the same Peirce dimensions `(n₁, n₂)`. -/
theorem peirceDims_eq_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) {c c' : A}
    (hc : c ≠ 0) (hcc : c * c = c) (hc' : c' ≠ 0) (hc'c' : c' * c' = c') :
    peirceDimNegOne c' = peirceDimNegOne c ∧ peirceDimNegHalf c' = peirceDimNegHalf c :=
  peirceDims_eq_of_simple_hiddenJordan h.1 hc hcc (simple_hiddenJordan_of_isExceptional h) hc' hc'c'

/-- **Hurwitz restriction on `n₂` for exceptional Hsiang algebras**: in a finite-dimensional
exceptional normalized radial Hsiang algebra with nonzero idempotent `c`, either `n₂(c) = 0` or
`n₂(c) = 3 * d + 2` for some `d ∈ {1, 2, 4, 8}`, i.e. `n₂(c) ∈ {0, 5, 8, 14, 26}`. -/
theorem peirceDimNegHalf_mem_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    peirceDimNegHalf c = 0 ∨ peirceDimNegHalf c ∈ ({5, 8, 14, 26} : Set ℕ) := by
  by_cases hn2 : peirceDimNegHalf c = 0
  · exact Or.inl hn2
  · right
    have hS : CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h.1 hc hcc) :=
      (isSimple_hiddenJordan_iff_isExceptional h.1 hc hcc).mpr h
    obtain ⟨d, hd, hEq⟩ := peirceDimNegHalf_eq_of_simple_hiddenJordan (Nat.pos_of_ne_zero hn2) hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl <;> omega

/-- Dimension divisibility by 3: whenever `HasHurwitzDimAt c d` holds in an exact radial Hsiang
algebra, `dim A = 3 * (2 * d + 1 + n₁(c))`. -/
theorem finrank_eq_three_mul_of_hasHurwitzDimAt {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) {d : ℕ}
    (hd : HasHurwitzDimAt c d) :
    Module.finrank ℝ A = 3 * (2 * d + 1 + peirceDimNegOne c) := by
  have h1 := finrank_add_one_eq_peirceDims h hc hcc
  have h2 : peirceDimNegHalf c = 3 * d + 2 := hd
  omega

/-- **Hurwitz dimension of Killing-metrized Hsiang algebras**: in a finite-dimensional
Killing-metrized normalized radial Hsiang algebra `(A, B)` with nonzero multiplication having a
nonzero idempotent with `n₂ > 0` (i.e. distinct from Cartan/eikonal type), there exists a
Hurwitz dimension `d ∈ {0, 1, 2, 4, 8}` such that `HasHurwitzDim A d` holds (so
`peirceDimNegHalf c = 3 * d + 2` and `dim A = 3 * (2 * d + 1 + n₁(c))` for every nonzero
idempotent `c`). Moreover `d = 0` holds iff `(A, B)` is a mutant polar algebra. -/
theorem exists_hurwitzDim_of_isKillingMetrized {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) (hmul : ∃ x y : A, x * y ≠ 0) (hK : IsKillingMetrized A)
    (hpos : ∃ c : A, c ≠ 0 ∧ c * c = c ∧ 0 < peirceDimNegHalf c) :
    ∃ d ∈ ({0, 1, 2, 4, 8} : Set ℕ), HasHurwitzDim A d ∧
      (∀ c : A, c ≠ 0 → c * c = c → Module.finrank ℝ A = 3 * (2 * d + 1 + peirceDimNegOne c)) ∧
      (d = 0 ↔ IsMutantPolarAlg B) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  rcases (isKillingMetrized_iff_exceptional_or_mutant h hmul).mp hK with hExc | hMut
  · obtain ⟨c₀, hc₀, hc₀c₀, hn2_pos⟩ := hpos
    have hS : CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc₀ hc₀c₀) :=
      (isSimple_hiddenJordan_iff_isExceptional h hc₀ hc₀c₀).mpr hExc
    obtain ⟨d, hd, hEq⟩ := peirceDimNegHalf_eq_of_simple_hiddenJordan hn2_pos hS
    have hd_mem : d ∈ ({0, 1, 2, 4, 8} : Set ℕ) := Set.mem_insert_of_mem 0 hd
    have hH : HasHurwitzDim A d := fun c' hc' hc'c' ↦ by
      rw [(peirceDims_eq_of_isExceptional hExc hc₀ hc₀c₀ hc' hc'c').2, hEq]
    have hd_ne0 : d ≠ 0 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    have hnotMut : ¬ IsMutantPolarAlg B := fun hM ↦
      hExc.2.2 (h.isPolarAlg_iff_isAlgebraIsoToPolar.mp hM.isPolarAlg)
    exact ⟨d, hd_mem, hH,
      fun c' hc' hc'c' ↦ finrank_eq_three_mul_of_hasHurwitzDimAt hEx hc' hc'c' (hH c' hc' hc'c'),
      ⟨fun h0 ↦ (hd_ne0 h0).elim, fun hM ↦ (hnotMut hM).elim⟩⟩
  · obtain ⟨hB, hI, A₀, A₁, hPD, hdim⟩ := (isMutantPolarAlg_def B).mp hMut
    have hH : HasHurwitzDim A 0 := fun c' hc' hc'c' ↦ by
      have hp := (hPD.peirceDims hB hI hc' hc'c').2
      omega
    exact ⟨0, Set.mem_insert 0 _, hH,
      fun c' hc' hc'c' ↦ finrank_eq_three_mul_of_hasHurwitzDimAt hEx hc' hc'c' (hH c' hc' hc'c'),
      ⟨fun _ ↦ hMut, fun _ ↦ rfl⟩⟩

/-- **Peirce dimension classification for exceptional Hsiang algebras**: in a finite-dimensional
exceptional normalized radial Hsiang algebra `(A, B)` with nonzero idempotent `c`, the triple
`(dim A, n₁(c), n₂(c))` belongs to the 24-entry Radon--Hurwitz exceptional Peirce dimension table
`exceptionalPeirceTable` (Nadirashvili--Tkachev--Vlăduţ, 2014), and in particular `dim A ≤ 72`. -/
theorem peirceDims_mem_exceptionalPeirceTable_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    (Module.finrank ℝ A, peirceDimNegOne c, peirceDimNegHalf c) ∈ exceptionalPeirceTable ∧
      Module.finrank ℝ A ≤ 72 := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h.1
  have hdim := finrank_add_one_eq_peirceDims hEx hc hcc
  have hhalf := peirceDimHalf_add_two hEx hc hcc
  exact mem_exceptionalPeirceTable_of_radonHurwitz hdim (by omega)
    (peirceDimNegHalf_mem_of_isExceptional h hc hcc)
    (fun hn1 hsum ↦ peirce_radonHurwitz_bound h.1 hc hcc hn1 hsum)

/-- **Dimension bound for exceptional Hsiang algebras**: every finite-dimensional exceptional
normalized radial Hsiang algebra has dimension at most `72`. -/
theorem finrank_le_seventyTwo_of_isExceptional {B : LinearMap.BilinForm ℝ A}
    (h : IsExceptionalHsiangAlg B) : Module.finrank ℝ A ≤ 72 := by
  obtain ⟨c, hc, hcc⟩ := exists_idempotent_of_isExceptional h
  exact (peirceDims_mem_exceptionalPeirceTable_of_isExceptional h hc hcc).2

/-- **Dimension bound for Killing-metrized Hsiang algebras**: every finite-dimensional
Killing-metrized normalized radial Hsiang algebra with nonzero multiplication has dimension at
most `72` (mutants have dimension in `{3, 6, 12, 24}`, and exceptional algebras have Peirce
dimensions in `exceptionalPeirceTable`). -/
theorem finrank_le_seventyTwo_of_isKillingMetrized {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) (hmul : ∃ x y : A, x * y ≠ 0) (hK : IsKillingMetrized A) :
    Module.finrank ℝ A ≤ 72 := by
  rcases (isKillingMetrized_iff_exceptional_or_mutant h hmul).mp hK with hExc | hMut
  · exact finrank_le_seventyTwo_of_isExceptional hExc
  · have hmem := hMut.finrank_total_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h3 | h6 | h12 | h24 <;> omega

end ExceptionalSynthesis

end HsiangAlgebra
