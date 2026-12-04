module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.LogDiscrepancy
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.NegativityLemma

/-!
# Relative and Global Fujita–Zariski Decompositions, Extremality, and Fixed-Part Absorption

On a smooth projective surface, a pseudoeffective $\mathbb{R}$-divisor $D$ splits canonically as
$D = P + N$ into a nef positive part $P$ and an effective negative part $N$ whose support has a
negative-definite intersection matrix orthogonal to $P$. Through Kollár–Mori's negativity lemma,
$(P, N)$ satisfies Fujita's extremality property: $N$ is the unique minimal effective divisor whose
subtraction from $D$ leaves a nef divisor, and $P$ is the unique maximal nef minorant of $D$ up to
effectivity.

This module defines relative and global $A$-nefness and Fujita–Zariski decompositions with respect
to an off-diagonally nonnegative bilinear intersection form `A.finsuppBilin` on `ι →₀ R`, proves
Fujita's extremality, uniqueness, effective sandwich, scaling, orthogonality, and Pythagorean
self-intersection theorems over arbitrary strictly ordered commutative rings, and establishes
fixed-part ceiling absorption and floor–ceiling duality on `RealWeilDivisor` and `WeilDivisor`.

## Main declarations

- `Matrix.IsBilinNefOn`, `Matrix.isBilinNefOn_iff_forall_nonneg_supported`, `Matrix.IsBilinNef`,
  `Matrix.isBilinNef_iff_forall_nonneg`, `Matrix.IsRelZariskiDecomp`, `Matrix.IsZariskiDecomp`,
  `Matrix.isRelZariskiDecomp_univ_iff`: relative and global $A$-nefness and Zariski decompositions.
- `Matrix.IsRelZariskiDecomp.le_and_le_of_add`, `Matrix.IsZariskiDecomp.le_and_le_of_add`,
  `Matrix.IsRelZariskiDecomp.unique`, `Matrix.IsZariskiDecomp.unique`,
  `Matrix.IsRelZariskiDecomp.nonneg_and_le_of_nonneg`,
  `Matrix.IsZariskiDecomp.nonneg_and_le_of_nonneg`, `Matrix.isRelZariskiDecomp_zero_right_iff`,
  `Matrix.isZariskiDecomp_zero_right_iff`, `Matrix.IsRelZariskiDecomp.smul`,
  `Matrix.IsZariskiDecomp.smul`: Fujita's extremality, uniqueness, effective sandwich, and scaling.
- `Matrix.IsRelZariskiDecomp.finsuppBilin_eq_zero`, `Matrix.IsZariskiDecomp.finsuppBilin_eq_zero`,
  `Matrix.IsRelZariskiDecomp.finsuppBilin_self_eq`, `Matrix.IsZariskiDecomp.finsuppBilin_self_eq`,
  `Matrix.IsRelZariskiDecomp.finsuppBilin_self_le`, `Matrix.IsZariskiDecomp.finsuppBilin_self_le`,
  `Matrix.IsRelZariskiDecomp.finsuppBilin_self_eq_iff`,
  `Matrix.IsZariskiDecomp.finsuppBilin_self_eq_iff`: orthogonality and Pythagorean self-intersection
  splitting.
- `TauCeti.AlgebraicGeometry.roundUp_smul_le_of_isBilinNef_sub`,
  `TauCeti.AlgebraicGeometry.roundUp_smul_le_of_finsuppBilin_eq`,
  `TauCeti.AlgebraicGeometry.floor_smul_eq_sub_roundUp`,
  `TauCeti.AlgebraicGeometry.sub_roundUp_nonneg_and_le_floor`: fixed-part ceiling absorption and
  floor–ceiling Zariski duality on `RealWeilDivisor` and `WeilDivisor`.
-/

@[expose] public section

namespace Matrix

/-! ### Part 1: `A`-Nefness and Relative and Global Zariski Decompositions -/

section PartialOrderDefs
variable {ι R : Type*} [CommRing R] [PartialOrder R]

/-- A finitely supported divisor `P : ι →₀ R` is *`A`-nef on `S : Set ι`* if
`0 ≤ A.finsuppBilin P (Finsupp.single i 1)` for every `i ∈ S`. -/
def IsBilinNefOn (A : Matrix ι ι R) (S : Set ι) (P : ι →₀ R) : Prop :=
  ∀ ⦃i⦄, i ∈ S → 0 ≤ A.finsuppBilin P (Finsupp.single i 1)

/-- Definitional unfolding of `Matrix.IsBilinNefOn`. -/
theorem isBilinNefOn_def (A : Matrix ι ι R) (S : Set ι) (P : ι →₀ R) :
    A.IsBilinNefOn S P = (∀ ⦃i⦄, i ∈ S → 0 ≤ A.finsuppBilin P (Finsupp.single i 1)) := rfl

/-- Characterization of `Matrix.IsBilinNefOn` by nonnegativity on basis elements in `S`. -/
@[grind =] theorem isBilinNefOn_iff {A : Matrix ι ι R} {S : Set ι} {P : ι →₀ R} :
    A.IsBilinNefOn S P ↔ ∀ ⦃i⦄, i ∈ S → 0 ≤ A.finsuppBilin P (Finsupp.single i 1) := Iff.rfl

/-- Applying `Matrix.IsBilinNefOn` at an index `i ∈ S`. -/
theorem IsBilinNefOn.apply {A : Matrix ι ι R} {S : Set ι} {P : ι →₀ R}
    (h : A.IsBilinNefOn S P) {i : ι} (hi : i ∈ S) :
    0 ≤ A.finsuppBilin P (Finsupp.single i 1) := h hi

/-- Every divisor is vacuously `A`-nef on the empty set `∅`. -/
@[simp] theorem isBilinNefOn_empty (A : Matrix ι ι R) (P : ι →₀ R) : A.IsBilinNefOn ∅ P :=
  fun _ hi ↦ False.elim hi

/-- The zero divisor `0` is `A`-nef on any subset `S : Set ι`. -/
@[simp] theorem isBilinNefOn_zero (A : Matrix ι ι R) (S : Set ι) : A.IsBilinNefOn S 0 :=
  fun _ _ ↦ by simp only [map_zero, LinearMap.zero_apply, le_refl]

/-- Anti-monotonicity of `Matrix.IsBilinNefOn` in the subset `S`. -/
theorem IsBilinNefOn.mono {A : Matrix ι ι R} {S₁ S₂ : Set ι} {P : ι →₀ R}
    (hsub : S₁ ⊆ S₂) (h : A.IsBilinNefOn S₂ P) : A.IsBilinNefOn S₁ P :=
  fun _ hi ↦ h (hsub hi)

/-- A finitely supported divisor `P : ι →₀ R` is *`A`-nef* if it is `A`-nef on `Set.univ`, i.e.
`0 ≤ A.finsuppBilin P (Finsupp.single i 1)` for every `i : ι`. -/
def IsBilinNef (A : Matrix ι ι R) (P : ι →₀ R) : Prop := A.IsBilinNefOn Set.univ P

/-- Definitional unfolding of `Matrix.IsBilinNef`. -/
theorem isBilinNef_def (A : Matrix ι ι R) (P : ι →₀ R) :
    A.IsBilinNef P = A.IsBilinNefOn Set.univ P := rfl

/-- Characterization of `Matrix.IsBilinNef` by nonnegativity on all standard basis elements. -/
@[grind =] theorem isBilinNef_iff {A : Matrix ι ι R} {P : ι →₀ R} :
    A.IsBilinNef P ↔ ∀ i : ι, 0 ≤ A.finsuppBilin P (Finsupp.single i 1) :=
  ⟨fun h i ↦ h (Set.mem_univ i), fun h i _ ↦ h i⟩

/-- Relative `A`-nefness on `Set.univ` is equivalent to global `A`-nefness. -/
@[simp, grind =] theorem isBilinNefOn_univ_iff {A : Matrix ι ι R} {P : ι →₀ R} :
    A.IsBilinNefOn Set.univ P ↔ A.IsBilinNef P := Iff.rfl

/-- Applying `Matrix.IsBilinNef` at an index `i : ι`. -/
theorem IsBilinNef.apply {A : Matrix ι ι R} {P : ι →₀ R} (h : A.IsBilinNef P) (i : ι) :
    0 ≤ A.finsuppBilin P (Finsupp.single i 1) := h (Set.mem_univ i)

/-- Every globally `A`-nef divisor is `A`-nef on any subset `S : Set ι`. -/
theorem IsBilinNef.isBilinNefOn {A : Matrix ι ι R} {P : ι →₀ R}
    (h : A.IsBilinNef P) (S : Set ι) : A.IsBilinNefOn S P := h.mono (Set.subset_univ S)

/-- The zero divisor `0` is globally `A`-nef. -/
@[simp] theorem isBilinNef_zero (A : Matrix ι ι R) : A.IsBilinNef 0 :=
  isBilinNefOn_zero A Set.univ

/-- A *Zariski decomposition of `D` relative to `S : Set ι`* with respect to `A` is a pair `(P, N)`
such that `D = P + N`, `P` is `A`-nef on `S`, `0 ≤ N`, `(N.support : Set ι) ⊆ S`, `A` is negative
definite on `N.support`, and `A.finsuppBilin P (Finsupp.single i 1) = 0` for every
`i ∈ N.support`. -/
def IsRelZariskiDecomp (A : Matrix ι ι R) (S : Set ι) (D P N : ι →₀ R) : Prop :=
  D = P + N ∧ A.IsBilinNefOn S P ∧ 0 ≤ N ∧ (N.support : Set ι) ⊆ S ∧
    A.IsNegDefOn (N.support : Set ι) ∧
    ∀ ⦃i⦄, i ∈ N.support → A.finsuppBilin P (Finsupp.single i 1) = 0

/-- Definitional unfolding of `Matrix.IsRelZariskiDecomp`. -/
theorem isRelZariskiDecomp_def (A : Matrix ι ι R) (S : Set ι) (D P N : ι →₀ R) :
    A.IsRelZariskiDecomp S D P N =
      (D = P + N ∧ A.IsBilinNefOn S P ∧ 0 ≤ N ∧ (N.support : Set ι) ⊆ S ∧
        A.IsNegDefOn (N.support : Set ι) ∧
        ∀ ⦃i⦄, i ∈ N.support → A.finsuppBilin P (Finsupp.single i 1) = 0) := rfl

/-- Conjunctive characterization of `Matrix.IsRelZariskiDecomp`. -/
@[grind =] theorem isRelZariskiDecomp_iff {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R} :
    A.IsRelZariskiDecomp S D P N ↔
      D = P + N ∧ A.IsBilinNefOn S P ∧ 0 ≤ N ∧ (N.support : Set ι) ⊆ S ∧
        A.IsNegDefOn (N.support : Set ι) ∧
        ∀ ⦃i⦄, i ∈ N.support → A.finsuppBilin P (Finsupp.single i 1) = 0 := Iff.rfl

/-- Additive splitting `D = P + N` extracted from `Matrix.IsRelZariskiDecomp`. -/
theorem IsRelZariskiDecomp.eq_add {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (h : A.IsRelZariskiDecomp S D P N) : D = P + N := h.1

/-- Relative `A`-nefness of `P` on `S` extracted from `Matrix.IsRelZariskiDecomp`. -/
theorem IsRelZariskiDecomp.isBilinNefOn {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (h : A.IsRelZariskiDecomp S D P N) : A.IsBilinNefOn S P := h.2.1

/-- Effectivity `0 ≤ N` of the negative part extracted from `Matrix.IsRelZariskiDecomp`. -/
theorem IsRelZariskiDecomp.nonneg {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (h : A.IsRelZariskiDecomp S D P N) : 0 ≤ N := h.2.2.1

/-- Support containment `(N.support : Set ι) ⊆ S` extracted from `Matrix.IsRelZariskiDecomp`. -/
theorem IsRelZariskiDecomp.support_subset {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (h : A.IsRelZariskiDecomp S D P N) : (N.support : Set ι) ⊆ S := h.2.2.2.1

/-- Negative definiteness of `A` on `N.support` extracted from `Matrix.IsRelZariskiDecomp`. -/
theorem IsRelZariskiDecomp.isNegDefOn {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (h : A.IsRelZariskiDecomp S D P N) : A.IsNegDefOn (N.support : Set ι) := h.2.2.2.2.1

/-- Componentwise orthogonality `⟨P, e_i⟩_A = 0` for `i ∈ N.support` extracted from
`Matrix.IsRelZariskiDecomp`. -/
theorem IsRelZariskiDecomp.finsuppBilin_single_eq_zero {A : Matrix ι ι R} {S : Set ι}
    {D P N : ι →₀ R} (h : A.IsRelZariskiDecomp S D P N) {i : ι} (hi : i ∈ N.support) :
    A.finsuppBilin P (Finsupp.single i 1) = 0 := h.2.2.2.2.2 hi

/-- Identity `D - N = P` for a relative Zariski decomposition. -/
theorem IsRelZariskiDecomp.sub_eq_left {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (h : A.IsRelZariskiDecomp S D P N) : D - N = P := sub_eq_of_eq_add h.eq_add

/-- Identity `D - P = N` for a relative Zariski decomposition. -/
theorem IsRelZariskiDecomp.sub_eq_right {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (h : A.IsRelZariskiDecomp S D P N) : D - P = N := sub_eq_of_eq_add' h.eq_add

/-- Restriction of `Matrix.IsRelZariskiDecomp` from `S₂` to `S₁ ⊆ S₂` when `N` is supported in
`S₁`. -/
theorem IsRelZariskiDecomp.mono {A : Matrix ι ι R} {S₁ S₂ : Set ι} {D P N : ι →₀ R}
    (hsub : S₁ ⊆ S₂) (hsupp : (N.support : Set ι) ⊆ S₁) (h : A.IsRelZariskiDecomp S₂ D P N) :
    A.IsRelZariskiDecomp S₁ D P N :=
  ⟨h.eq_add, h.isBilinNefOn.mono hsub, h.nonneg, hsupp, h.isNegDefOn,
    fun _ hi ↦ h.finsuppBilin_single_eq_zero hi⟩

/-- A global *Zariski decomposition of `D`* with respect to `A` is a pair `(P, N)` such that
`D = P + N`, `P` is globally `A`-nef, `0 ≤ N`, `A` is negative definite on `N.support`, and
`A.finsuppBilin P (Finsupp.single i 1) = 0` for every `i ∈ N.support`. -/
def IsZariskiDecomp (A : Matrix ι ι R) (D P N : ι →₀ R) : Prop :=
  D = P + N ∧ A.IsBilinNef P ∧ 0 ≤ N ∧ A.IsNegDefOn (N.support : Set ι) ∧
    ∀ ⦃i⦄, i ∈ N.support → A.finsuppBilin P (Finsupp.single i 1) = 0

/-- Definitional unfolding of `Matrix.IsZariskiDecomp`. -/
theorem isZariskiDecomp_def (A : Matrix ι ι R) (D P N : ι →₀ R) :
    A.IsZariskiDecomp D P N =
      (D = P + N ∧ A.IsBilinNef P ∧ 0 ≤ N ∧ A.IsNegDefOn (N.support : Set ι) ∧
        ∀ ⦃i⦄, i ∈ N.support → A.finsuppBilin P (Finsupp.single i 1) = 0) := rfl

/-- Conjunctive characterization of `Matrix.IsZariskiDecomp`. -/
@[grind =] theorem isZariskiDecomp_iff {A : Matrix ι ι R} {D P N : ι →₀ R} :
    A.IsZariskiDecomp D P N ↔
      D = P + N ∧ A.IsBilinNef P ∧ 0 ≤ N ∧ A.IsNegDefOn (N.support : Set ι) ∧
        ∀ ⦃i⦄, i ∈ N.support → A.finsuppBilin P (Finsupp.single i 1) = 0 := Iff.rfl

/-- A Zariski decomposition relative to `Set.univ` is equivalent to a global Zariski
decomposition. -/
@[simp, grind =] theorem isRelZariskiDecomp_univ_iff {A : Matrix ι ι R} {D P N : ι →₀ R} :
    A.IsRelZariskiDecomp Set.univ D P N ↔ A.IsZariskiDecomp D P N := by
  simp only [isRelZariskiDecomp_iff, isZariskiDecomp_iff, isBilinNef_iff, isBilinNefOn_iff,
    Set.mem_univ, Set.subset_univ, forall_const, true_and]

/-- Additive splitting `D = P + N` extracted from `Matrix.IsZariskiDecomp`. -/
theorem IsZariskiDecomp.eq_add {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) : D = P + N := h.1

/-- Global `A`-nefness of `P` extracted from `Matrix.IsZariskiDecomp`. -/
theorem IsZariskiDecomp.isBilinNef {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) : A.IsBilinNef P := h.2.1

/-- Effectivity `0 ≤ N` of the negative part extracted from `Matrix.IsZariskiDecomp`. -/
theorem IsZariskiDecomp.nonneg {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) : 0 ≤ N := h.2.2.1

/-- Negative definiteness of `A` on `N.support` extracted from `Matrix.IsZariskiDecomp`. -/
theorem IsZariskiDecomp.isNegDefOn {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) : A.IsNegDefOn (N.support : Set ι) := h.2.2.2.1

/-- Componentwise orthogonality `⟨P, e_i⟩_A = 0` for `i ∈ N.support` extracted from
`Matrix.IsZariskiDecomp`. -/
theorem IsZariskiDecomp.finsuppBilin_single_eq_zero {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) {i : ι} (hi : i ∈ N.support) :
    A.finsuppBilin P (Finsupp.single i 1) = 0 := h.2.2.2.2 hi

/-- Identity `D - N = P` for a global Zariski decomposition. -/
theorem IsZariskiDecomp.sub_eq_left {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) : D - N = P := sub_eq_of_eq_add h.eq_add

/-- Identity `D - P = N` for a global Zariski decomposition. -/
theorem IsZariskiDecomp.sub_eq_right {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) : D - P = N := sub_eq_of_eq_add' h.eq_add

/-- Viewing a global Zariski decomposition as a Zariski decomposition relative to `Set.univ`. -/
theorem IsZariskiDecomp.isRelZariskiDecomp_univ {A : Matrix ι ι R} {D P N : ι →₀ R}
    (h : A.IsZariskiDecomp D P N) : A.IsRelZariskiDecomp Set.univ D P N :=
  isRelZariskiDecomp_univ_iff.mpr h

/-- Promoting a relative Zariski decomposition on `S` whose positive part `P` is globally `A`-nef to
a global Zariski decomposition. -/
theorem IsRelZariskiDecomp.isZariskiDecomp_of_isBilinNef {A : Matrix ι ι R} {S : Set ι}
    {D P N : ι →₀ R} (h : A.IsRelZariskiDecomp S D P N) (hP : A.IsBilinNef P) :
    A.IsZariskiDecomp D P N :=
  ⟨h.eq_add, hP, h.nonneg, h.isNegDefOn, fun _ hi ↦ h.finsuppBilin_single_eq_zero hi⟩

end PartialOrderDefs

section OrderedClosure
variable {ι R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- Closure of `Matrix.IsBilinNefOn` under addition. -/
theorem IsBilinNefOn.add {A : Matrix ι ι R} {S : Set ι} {P₁ P₂ : ι →₀ R}
    (h₁ : A.IsBilinNefOn S P₁) (h₂ : A.IsBilinNefOn S P₂) : A.IsBilinNefOn S (P₁ + P₂) :=
  fun _ hi ↦ by rw [map_add, LinearMap.add_apply]; exact add_nonneg (h₁ hi) (h₂ hi)

/-- Closure of `Matrix.IsBilinNefOn` under nonnegative scalar multiplication. -/
theorem IsBilinNefOn.smul {A : Matrix ι ι R} {S : Set ι} {P : ι →₀ R} {c : R}
    (hc : 0 ≤ c) (h : A.IsBilinNefOn S P) : A.IsBilinNefOn S (c • P) :=
  fun _ hi ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg hc (h hi)

/-- Pairing a divisor `P` that is `A`-nef on `S` with any effective divisor `0 ≤ E` supported in
`S` is nonnegative. -/
theorem IsBilinNefOn.finsuppBilin_nonneg_of_supported {A : Matrix ι ι R} {S : Set ι} {P E : ι →₀ R}
    (h : A.IsBilinNefOn S P) (hE : 0 ≤ E) (hsupp : (E.support : Set ι) ⊆ S) :
    0 ≤ A.finsuppBilin P E := by
  rw [finsuppBilin_eq_sum_single_right]
  exact Finsupp.sum_nonneg fun i hi ↦ mul_nonneg (hE i) (h (hsupp hi))

/-- Characterization of `Matrix.IsBilinNefOn`: `P` is `A`-nef on `S` if and only if
`0 ≤ A.finsuppBilin P E` for every effective divisor `0 ≤ E` supported inside `S`. -/
theorem isBilinNefOn_iff_forall_nonneg_supported {A : Matrix ι ι R} {S : Set ι} {P : ι →₀ R} :
    A.IsBilinNefOn S P ↔
      ∀ E : ι →₀ R, 0 ≤ E → (E.support : Set ι) ⊆ S → 0 ≤ A.finsuppBilin P E := by
  refine ⟨fun h E hE hsupp ↦ h.finsuppBilin_nonneg_of_supported hE hsupp, fun h i hi ↦ ?_⟩
  refine h (Finsupp.single i 1) (Finsupp.single_nonneg.mpr zero_le_one) ?_
  exact Set.Subset.trans (mod_cast Finsupp.support_single_subset) (Set.singleton_subset_iff.mpr hi)

/-- Closure of `Matrix.IsBilinNef` under addition. -/
theorem IsBilinNef.add {A : Matrix ι ι R} {P₁ P₂ : ι →₀ R}
    (h₁ : A.IsBilinNef P₁) (h₂ : A.IsBilinNef P₂) : A.IsBilinNef (P₁ + P₂) :=
  IsBilinNefOn.add h₁ h₂

/-- Closure of `Matrix.IsBilinNef` under nonnegative scalar multiplication. -/
theorem IsBilinNef.smul {A : Matrix ι ι R} {P : ι →₀ R} {c : R}
    (hc : 0 ≤ c) (h : A.IsBilinNef P) : A.IsBilinNef (c • P) :=
  IsBilinNefOn.smul hc h

/-- Pairing a globally `A`-nef divisor `P` with any effective divisor `0 ≤ E` is nonnegative. -/
theorem IsBilinNef.finsuppBilin_nonneg {A : Matrix ι ι R} {P E : ι →₀ R}
    (h : A.IsBilinNef P) (hE : 0 ≤ E) : 0 ≤ A.finsuppBilin P E :=
  IsBilinNefOn.finsuppBilin_nonneg_of_supported h hE (Set.subset_univ _)

/-- Characterization of `Matrix.IsBilinNef`: `P` is `A`-nef if and only if `0 ≤ A.finsuppBilin P E`
for every effective divisor `0 ≤ E`. -/
theorem isBilinNef_iff_forall_nonneg {A : Matrix ι ι R} {P : ι →₀ R} :
    A.IsBilinNef P ↔ ∀ E : ι →₀ R, 0 ≤ E → 0 ≤ A.finsuppBilin P E := by
  rw [isBilinNef_def, isBilinNefOn_iff_forall_nonneg_supported]
  exact ⟨fun h E hE ↦ h E hE (Set.subset_univ _), fun h E hE _ ↦ h E hE⟩

end OrderedClosure

/-! ### Part 2: Fujita's Extremality, Uniqueness, Scaling, and Self-Intersection -/

section OrthogonalityAndSelfIntersection
variable {ι R : Type*} [CommRing R] [PartialOrder R]

/-- `(D, 0)` is a Zariski decomposition of `D` relative to `S` if and only if `D` is `A`-nef on
`S`. -/
@[simp, grind =] theorem isRelZariskiDecomp_zero_right_iff
    {A : Matrix ι ι R} {S : Set ι} {D : ι →₀ R} :
    A.IsRelZariskiDecomp S D D 0 ↔ A.IsBilinNefOn S D := by
  simp only [isRelZariskiDecomp_iff, add_zero, le_refl, Finsupp.support_zero, Finset.coe_empty,
    Set.empty_subset, isNegDefOn_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    and_true, true_and]

/-- `(D, 0)` is a global Zariski decomposition of `D` if and only if `D` is `A`-nef. -/
@[simp, grind =] theorem isZariskiDecomp_zero_right_iff {A : Matrix ι ι R} {D : ι →₀ R} :
    A.IsZariskiDecomp D D 0 ↔ A.IsBilinNef D := by
  rw [← isRelZariskiDecomp_univ_iff, isRelZariskiDecomp_zero_right_iff, isBilinNefOn_univ_iff]

/-- `(0, 0)` is a Zariski decomposition of `0` relative to any `S : Set ι`. -/
theorem isRelZariskiDecomp_zero (A : Matrix ι ι R) (S : Set ι) : A.IsRelZariskiDecomp S 0 0 0 :=
  isRelZariskiDecomp_zero_right_iff.mpr (isBilinNefOn_zero A S)

/-- `(0, 0)` is a global Zariski decomposition of `0`. -/
theorem isZariskiDecomp_zero (A : Matrix ι ι R) : A.IsZariskiDecomp 0 0 0 :=
  isZariskiDecomp_zero_right_iff.mpr (isBilinNef_zero A)

/-- Orthogonality `⟨P, N⟩_A = 0` between the positive and negative parts of a relative Zariski
decomposition. -/
theorem IsRelZariskiDecomp.finsuppBilin_eq_zero {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (hZ : A.IsRelZariskiDecomp S D P N) : A.finsuppBilin P N = 0 := by
  rw [finsuppBilin_eq_sum_single_right, Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hZ.finsuppBilin_single_eq_zero hi, mul_zero]

/-- Orthogonality `⟨P, N⟩_A = 0` between the positive and negative parts of a global Zariski
decomposition. -/
theorem IsZariskiDecomp.finsuppBilin_eq_zero {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hZ : A.IsZariskiDecomp D P N) : A.finsuppBilin P N = 0 :=
  hZ.isRelZariskiDecomp_univ.finsuppBilin_eq_zero

/-- Reversed orthogonality `⟨N, P⟩_A = 0` for a relative Zariski decomposition when `A` is
symmetric. -/
theorem IsRelZariskiDecomp.finsuppBilin_comm_eq_zero {A : Matrix ι ι R} {S : Set ι}
    {D P N : ι →₀ R} (hSymm : A.IsSymm) (hZ : A.IsRelZariskiDecomp S D P N) :
    A.finsuppBilin N P = 0 := by
  rw [A.finsuppBilin_comm hSymm N P, hZ.finsuppBilin_eq_zero]

/-- Reversed orthogonality `⟨N, P⟩_A = 0` for a global Zariski decomposition when `A` is
symmetric. -/
theorem IsZariskiDecomp.finsuppBilin_comm_eq_zero {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hSymm : A.IsSymm) (hZ : A.IsZariskiDecomp D P N) : A.finsuppBilin N P = 0 :=
  hZ.isRelZariskiDecomp_univ.finsuppBilin_comm_eq_zero hSymm

/-- Pythagorean self-intersection splitting `⟨D, D⟩_A = ⟨P, P⟩_A + ⟨N, N⟩_A` for a relative Zariski
decomposition with respect to a symmetric matrix `A`. -/
theorem IsRelZariskiDecomp.finsuppBilin_self_eq {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (hSymm : A.IsSymm) (hZ : A.IsRelZariskiDecomp S D P N) :
    A.finsuppBilin D D = A.finsuppBilin P P + A.finsuppBilin N N := by
  conv_lhs => rw [hZ.eq_add]
  simp only [map_add, LinearMap.add_apply, hZ.finsuppBilin_eq_zero,
    hZ.finsuppBilin_comm_eq_zero hSymm, add_zero, zero_add]

/-- Pythagorean self-intersection splitting `⟨D, D⟩_A = ⟨P, P⟩_A + ⟨N, N⟩_A` for a global Zariski
decomposition with respect to a symmetric matrix `A`. -/
theorem IsZariskiDecomp.finsuppBilin_self_eq {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hSymm : A.IsSymm) (hZ : A.IsZariskiDecomp D P N) :
    A.finsuppBilin D D = A.finsuppBilin P P + A.finsuppBilin N N :=
  hZ.isRelZariskiDecomp_univ.finsuppBilin_self_eq hSymm

/-- For a relative Zariski decomposition with respect to a symmetric matrix `A`, the
self-intersection equality `⟨D, D⟩_A = ⟨P, P⟩_A` holds if and only if `N = 0`. -/
theorem IsRelZariskiDecomp.finsuppBilin_self_eq_iff {A : Matrix ι ι R} {S : Set ι}
    {D P N : ι →₀ R} (hSymm : A.IsSymm) (hZ : A.IsRelZariskiDecomp S D P N) :
    A.finsuppBilin D D = A.finsuppBilin P P ↔ N = 0 := by
  rw [hZ.finsuppBilin_self_eq hSymm, add_eq_left,
    hZ.isNegDefOn.finsuppBilin_self_eq_zero_iff Set.Subset.rfl]

/-- For a global Zariski decomposition with respect to a symmetric matrix `A`, the
self-intersection equality `⟨D, D⟩_A = ⟨P, P⟩_A` holds if and only if `N = 0`. -/
theorem IsZariskiDecomp.finsuppBilin_self_eq_iff {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hSymm : A.IsSymm) (hZ : A.IsZariskiDecomp D P N) :
    A.finsuppBilin D D = A.finsuppBilin P P ↔ N = 0 :=
  hZ.isRelZariskiDecomp_univ.finsuppBilin_self_eq_iff hSymm

end OrthogonalityAndSelfIntersection

section SelfIntersectionBound
variable {ι R : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- Self-intersection inequality `⟨D, D⟩_A ≤ ⟨P, P⟩_A` for a relative Zariski decomposition with
respect to a symmetric matrix `A`. -/
theorem IsRelZariskiDecomp.finsuppBilin_self_le {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (hSymm : A.IsSymm) (hZ : A.IsRelZariskiDecomp S D P N) :
    A.finsuppBilin D D ≤ A.finsuppBilin P P := by
  rw [hZ.finsuppBilin_self_eq hSymm]
  exact add_le_of_nonpos_right (hZ.isNegDefOn.finsuppBilin_self_nonpos Set.Subset.rfl)

/-- Self-intersection inequality `⟨D, D⟩_A ≤ ⟨P, P⟩_A` for a global Zariski decomposition with
respect to a symmetric matrix `A`. -/
theorem IsZariskiDecomp.finsuppBilin_self_le {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hSymm : A.IsSymm) (hZ : A.IsZariskiDecomp D P N) :
    A.finsuppBilin D D ≤ A.finsuppBilin P P :=
  hZ.isRelZariskiDecomp_univ.finsuppBilin_self_le hSymm

end SelfIntersectionBound

section FujitaExtremality
variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Fujita's Extremality Theorem (relative form)**: over any strictly ordered commutative ring
`R`, if `A` is off-diagonally nonnegative, `(P, N)` is a Zariski decomposition of `D` relative to
`S`, and `D = P' + N'` with `P'` `A`-nef on `S` and `0 ≤ N'`, then `N ≤ N'` and `P' ≤ P`. -/
theorem IsRelZariskiDecomp.le_and_le_of_add {A : Matrix ι ι R} {S : Set ι}
    {D P N P' N' : ι →₀ R} (hZ : A.IsRelZariskiDecomp S D P N) (hOff : A.IsOffDiagNonneg)
    (hD' : D = P' + N') (hP' : A.IsBilinNefOn S P') (hN' : 0 ≤ N') :
    N ≤ N' ∧ P' ≤ P := by
  have hdiff : N' - N = P - P' := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm N' P', ← hD', hZ.eq_add]
  have hnonneg : 0 ≤ N' - N := by
    refine hZ.isNegDefOn.nonneg_of_forall_mem_nonpos hOff (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.notMem_support_iff.mp hj, sub_zero]
      exact hN' j
    · rw [hdiff, map_sub, LinearMap.sub_apply, hZ.finsuppBilin_single_eq_zero hi, zero_sub,
        neg_nonpos]
      exact hP'.apply (hZ.support_subset hi)
  refine ⟨fun k ↦ sub_nonneg.mp (hnonneg k), fun k ↦ ?_⟩
  have hk : 0 ≤ (P - P') k := hdiff ▸ hnonneg k
  exact sub_nonneg.mp hk

/-- **Fujita's Extremality Theorem (global form)**: over any strictly ordered commutative ring `R`,
if `A` is off-diagonally nonnegative, `(P, N)` is a Zariski decomposition of `D`, and `D = P' + N'`
with `P'` `A`-nef and `0 ≤ N'`, then `N ≤ N'` and `P' ≤ P`. -/
theorem IsZariskiDecomp.le_and_le_of_add {A : Matrix ι ι R} {D P N P' N' : ι →₀ R}
    (hZ : A.IsZariskiDecomp D P N) (hOff : A.IsOffDiagNonneg)
    (hD' : D = P' + N') (hP' : A.IsBilinNef P') (hN' : 0 ≤ N') :
    N ≤ N' ∧ P' ≤ P :=
  hZ.isRelZariskiDecomp_univ.le_and_le_of_add hOff hD' hP' hN'

/-- **Uniqueness of relative Zariski decompositions**: any two Zariski decompositions `(P₁, N₁)` and
`(P₂, N₂)` of `D` relative to the same subset `S` coincide. -/
theorem IsRelZariskiDecomp.unique {A : Matrix ι ι R} {S : Set ι} {D P₁ N₁ P₂ N₂ : ι →₀ R}
    (h₁ : A.IsRelZariskiDecomp S D P₁ N₁) (h₂ : A.IsRelZariskiDecomp S D P₂ N₂)
    (hOff : A.IsOffDiagNonneg) :
    P₁ = P₂ ∧ N₁ = N₂ :=
  ⟨le_antisymm (h₂.le_and_le_of_add hOff h₁.eq_add h₁.isBilinNefOn h₁.nonneg).2
      (h₁.le_and_le_of_add hOff h₂.eq_add h₂.isBilinNefOn h₂.nonneg).2,
    le_antisymm (h₁.le_and_le_of_add hOff h₂.eq_add h₂.isBilinNefOn h₂.nonneg).1
      (h₂.le_and_le_of_add hOff h₁.eq_add h₁.isBilinNefOn h₁.nonneg).1⟩

/-- **Uniqueness of global Zariski decompositions**: any two Zariski decompositions `(P₁, N₁)` and
`(P₂, N₂)` of `D` with respect to an off-diagonally nonnegative matrix `A` coincide. -/
theorem IsZariskiDecomp.unique {A : Matrix ι ι R} {D P₁ N₁ P₂ N₂ : ι →₀ R}
    (h₁ : A.IsZariskiDecomp D P₁ N₁) (h₂ : A.IsZariskiDecomp D P₂ N₂)
    (hOff : A.IsOffDiagNonneg) :
    P₁ = P₂ ∧ N₁ = N₂ :=
  h₁.isRelZariskiDecomp_univ.unique h₂.isRelZariskiDecomp_univ hOff

/-- **Effective sandwich (relative form)**: if `0 ≤ D` and `(P, N)` is a Zariski decomposition of
`D` relative to `S` under `A.IsOffDiagNonneg`, then `0 ≤ P`, `P ≤ D`, `0 ≤ N`, and `N ≤ D`. -/
theorem IsRelZariskiDecomp.nonneg_and_le_of_nonneg {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (hZ : A.IsRelZariskiDecomp S D P N) (hOff : A.IsOffDiagNonneg) (hD : 0 ≤ D) :
    0 ≤ P ∧ P ≤ D ∧ 0 ≤ N ∧ N ≤ D := by
  obtain ⟨hND, h0P⟩ := hZ.le_and_le_of_add hOff (zero_add D).symm (isBilinNefOn_zero A S) hD
  refine ⟨h0P, fun k ↦ ?_, hZ.nonneg, hND⟩
  have hk : D k = P k + N k := DFunLike.congr_fun hZ.eq_add k
  have hNk : 0 ≤ N k := hZ.nonneg k
  linarith

/-- Support containment `P.support ⊆ D.support` and `N.support ⊆ D.support` for a relative Zariski
decomposition of an effective divisor `0 ≤ D`. -/
theorem IsRelZariskiDecomp.support_subset_of_nonneg {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (hZ : A.IsRelZariskiDecomp S D P N) (hOff : A.IsOffDiagNonneg) (hD : 0 ≤ D) :
    P.support ⊆ D.support ∧ N.support ⊆ D.support := by
  obtain ⟨h0P, hPD, h0N, hND⟩ := hZ.nonneg_and_le_of_nonneg hOff hD
  exact ⟨fun i hi ↦ Finsupp.mem_support_iff.mpr fun hDi ↦
      Finsupp.mem_support_iff.mp hi (le_antisymm (hDi ▸ hPD i) (h0P i)),
    fun i hi ↦ Finsupp.mem_support_iff.mpr fun hDi ↦
      Finsupp.mem_support_iff.mp hi (le_antisymm (hDi ▸ hND i) (h0N i))⟩

/-- **Effective sandwich (global form)**: if `0 ≤ D` and `(P, N)` is a Zariski decomposition of `D`
under `A.IsOffDiagNonneg`, then `0 ≤ P`, `P ≤ D`, `0 ≤ N`, and `N ≤ D`. -/
theorem IsZariskiDecomp.nonneg_and_le_of_nonneg {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hZ : A.IsZariskiDecomp D P N) (hOff : A.IsOffDiagNonneg) (hD : 0 ≤ D) :
    0 ≤ P ∧ P ≤ D ∧ 0 ≤ N ∧ N ≤ D :=
  hZ.isRelZariskiDecomp_univ.nonneg_and_le_of_nonneg hOff hD

/-- Support containment `P.support ⊆ D.support` and `N.support ⊆ D.support` for a global Zariski
decomposition of an effective divisor `0 ≤ D`. -/
theorem IsZariskiDecomp.support_subset_of_nonneg {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hZ : A.IsZariskiDecomp D P N) (hOff : A.IsOffDiagNonneg) (hD : 0 ≤ D) :
    P.support ⊆ D.support ∧ N.support ⊆ D.support :=
  hZ.isRelZariskiDecomp_univ.support_subset_of_nonneg hOff hD

/-- Given a relative Zariski decomposition `(P, N)` of `D` on `S`, `D` itself is `A`-nef on `S` if
and only if `N = 0`. -/
theorem IsRelZariskiDecomp.isBilinNefOn_iff_eq_zero {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (hZ : A.IsRelZariskiDecomp S D P N) (hOff : A.IsOffDiagNonneg) :
    A.IsBilinNefOn S D ↔ N = 0 :=
  ⟨fun hD ↦ (hZ.unique (isRelZariskiDecomp_zero_right_iff.mpr hD) hOff).2,
    fun hN ↦ by rw [hZ.eq_add, hN, add_zero]; exact hZ.isBilinNefOn⟩

/-- Given a global Zariski decomposition `(P, N)` of `D`, `D` itself is `A`-nef if and only if
`N = 0`. -/
theorem IsZariskiDecomp.isBilinNef_iff_eq_zero {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hZ : A.IsZariskiDecomp D P N) (hOff : A.IsOffDiagNonneg) :
    A.IsBilinNef D ↔ N = 0 :=
  hZ.isRelZariskiDecomp_univ.isBilinNefOn_iff_eq_zero hOff

/-- **Nonnegative scaling (relative form)**: if `(P, N)` is a Zariski decomposition of `D` relative
to `S` and `0 ≤ c`, then `(c • P, c • N)` is a Zariski decomposition of `c • D` relative to `S`. -/
theorem IsRelZariskiDecomp.smul {A : Matrix ι ι R} {S : Set ι} {D P N : ι →₀ R}
    (hZ : A.IsRelZariskiDecomp S D P N) {c : R} (hc : 0 ≤ c) :
    A.IsRelZariskiDecomp S (c • D) (c • P) (c • N) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul]; exact isRelZariskiDecomp_zero A S
  · have hsupp : (c • N).support = N.support := Finsupp.support_smul_eq hc_pos.ne'
    refine ⟨by rw [hZ.eq_add, smul_add], hZ.isBilinNefOn.smul hc,
      fun k ↦ mul_nonneg hc (hZ.nonneg k), hsupp ▸ hZ.support_subset, hsupp ▸ hZ.isNegDefOn,
      fun i hi ↦ ?_⟩
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hZ.finsuppBilin_single_eq_zero (hsupp ▸ hi), mul_zero]

/-- **Nonnegative scaling (global form)**: if `(P, N)` is a Zariski decomposition of `D` and
`0 ≤ c`, then `(c • P, c • N)` is a Zariski decomposition of `c • D`. -/
theorem IsZariskiDecomp.smul {A : Matrix ι ι R} {D P N : ι →₀ R}
    (hZ : A.IsZariskiDecomp D P N) {c : R} (hc : 0 ≤ c) :
    A.IsZariskiDecomp (c • D) (c • P) (c • N) :=
  isRelZariskiDecomp_univ_iff.mp (hZ.isRelZariskiDecomp_univ.smul hc)

end FujitaExtremality

end Matrix

/-! ### Part 3: Fixed-Part Absorption and Floor–Ceiling Duality -/

namespace TauCeti.AlgebraicGeometry

section ZariskiRounding
variable {ι : Type*}

/-- **Fixed-part ceiling absorption**: for an $\mathbb{R}$-Weil divisor `D : RealWeilDivisor ι` with
Zariski decomposition `(P, N)` relative to an off-diagonally nonnegative real matrix `A`, any
`m : ℕ`, and any effective integral Weil divisor `0 ≤ G` such that
`(m : ℝ) • D - G.toRealWeilDivisor` is `A`-nef, the rounded-up multiple `((m : ℝ) • N).roundUp`
satisfies `((m : ℝ) • N).roundUp ≤ G`. -/
theorem roundUp_smul_le_of_isBilinNef_sub {A : Matrix ι ι ℝ} (hOff : A.IsOffDiagNonneg)
    {D P N : RealWeilDivisor ι} (hZ : A.IsZariskiDecomp D P N) (m : ℕ)
    {G : WeilDivisor ι} (hG : 0 ≤ G)
    (hNef : A.IsBilinNef ((m : ℝ) • D - WeilDivisor.toRealWeilDivisor G)) :
    RealWeilDivisor.roundUp ((m : ℝ) • N) ≤ G := by
  have hG_real : 0 ≤ WeilDivisor.toRealWeilDivisor G := fun i ↦ by
    change (0 : ℝ) ≤ WeilDivisor.toRealWeilDivisor G i
    rw [WeilDivisor.toRealWeilDivisor_apply]; exact Int.cast_nonneg_iff.mpr (hG i)
  have hle : (m : ℝ) • N ≤ WeilDivisor.toRealWeilDivisor G :=
    ((hZ.smul (Nat.cast_nonneg m)).le_and_le_of_add hOff (sub_add_cancel _ _).symm hNef hG_real).1
  intro i
  rw [RealWeilDivisor.roundUp_apply]
  exact Int.ceil_le.mpr (WeilDivisor.toRealWeilDivisor_apply G i ▸ hle i)

/-- Specialization of `roundUp_smul_le_of_isBilinNef_sub` to any effective integral Weil divisor `G`
having the same `A`-intersections as `(m : ℝ) • D` (for instance a member `G ∈ |m D|`). -/
theorem roundUp_smul_le_of_finsuppBilin_eq {A : Matrix ι ι ℝ} (hOff : A.IsOffDiagNonneg)
    {D P N : RealWeilDivisor ι} (hZ : A.IsZariskiDecomp D P N) (m : ℕ)
    {G : WeilDivisor ι} (hG : 0 ≤ G)
    (hEq : ∀ i : ι, A.finsuppBilin (WeilDivisor.toRealWeilDivisor G) (Finsupp.single i 1) =
      (m : ℝ) * A.finsuppBilin D (Finsupp.single i 1)) :
    RealWeilDivisor.roundUp ((m : ℝ) • N) ≤ G := by
  refine roundUp_smul_le_of_isBilinNef_sub hOff hZ m hG (Matrix.isBilinNef_iff.mpr fun i ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hEq i, sub_self]

/-- **Floor–ceiling Zariski duality**: whenever `(m : ℝ) • D = B.toRealWeilDivisor` for an integral
Weil divisor `B : WeilDivisor ι` and `(P, N)` is a Zariski decomposition of `D`, the floor of the
scaled positive part satisfies `((m : ℝ) • P).floor = B - ((m : ℝ) • N).roundUp`. -/
theorem floor_smul_eq_sub_roundUp {A : Matrix ι ι ℝ} {D P N : RealWeilDivisor ι}
    (hZ : A.IsZariskiDecomp D P N) (m : ℕ) {B : WeilDivisor ι}
    (hB : (m : ℝ) • D = WeilDivisor.toRealWeilDivisor B) :
    RealWeilDivisor.floor ((m : ℝ) • P) = B - RealWeilDivisor.roundUp ((m : ℝ) • N) := by
  have hmP : (m : ℝ) • P = -((m : ℝ) • N) + WeilDivisor.toRealWeilDivisor B := by
    rw [← hZ.sub_eq_left, smul_sub, hB, sub_eq_neg_add]
  rw [hmP, RealWeilDivisor.floor_add_toRealWeilDivisor, RealWeilDivisor.floor_neg, neg_add_eq_sub]

/-- **Residual movable decomposition under integral multiple**: when
`(m : ℝ) • D = B.toRealWeilDivisor` and `0 ≤ G` has `B.toRealWeilDivisor - G.toRealWeilDivisor`
`A`-nef, the residual integral divisor `M = G - ((m : ℝ) • N).roundUp` is effective, decomposes `G`
as `M + ((m : ℝ) • N).roundUp`, and satisfies `M ≤ ((m : ℝ) • P).floor` whenever `G ≤ B`. -/
theorem sub_roundUp_nonneg_and_le_floor {A : Matrix ι ι ℝ} (hOff : A.IsOffDiagNonneg)
    {D P N : RealWeilDivisor ι} (hZ : A.IsZariskiDecomp D P N) (m : ℕ)
    {B G : WeilDivisor ι} (hB : (m : ℝ) • D = WeilDivisor.toRealWeilDivisor B) (hG : 0 ≤ G)
    (hNef : A.IsBilinNef (WeilDivisor.toRealWeilDivisor B - WeilDivisor.toRealWeilDivisor G)) :
    0 ≤ G - RealWeilDivisor.roundUp ((m : ℝ) • N) ∧
      G = (G - RealWeilDivisor.roundUp ((m : ℝ) • N)) + RealWeilDivisor.roundUp ((m : ℝ) • N) ∧
      (G ≤ B →
        G - RealWeilDivisor.roundUp ((m : ℝ) • N) ≤ RealWeilDivisor.floor ((m : ℝ) • P)) := by
  have hle : RealWeilDivisor.roundUp ((m : ℝ) • N) ≤ G :=
    roundUp_smul_le_of_isBilinNef_sub hOff hZ m hG (hB.symm ▸ hNef)
  refine ⟨fun i ↦ sub_nonneg.mpr (hle i), (sub_add_cancel _ _).symm, fun hGB ↦ ?_⟩
  rw [floor_smul_eq_sub_roundUp hZ m hB]
  exact fun i ↦ sub_le_sub_right (hGB i) _

end ZariskiRounding

end TauCeti.AlgebraicGeometry
