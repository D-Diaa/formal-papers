module

public import PaperLib.Algebra.OreExtension.Factorization
public import PaperLib.Algebra.OreExtension.PseudoLinear
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Wedderburn Polynomials, `P`-Independence, and Skew Vandermonde Matrices

This module develops the root-theoretic and matrix-theoretic characterization of Wedderburn
polynomials over division rings `D` in Ore extensions `D[X; σ, δ]` (`TauCeti.OreExtension σ δ`),
following Lam–Leroy (1988, 2004) and Lam–Leroy–Ozturk (2008):

1. **Vanishing sets, vanishing left ideals, skew algebraic sets, and minimal polynomials
   (`vanishingSet`, `vanishingIdeal`, `IsSkewAlgebraicSet`, `minPolyOfSet`,
   `isWedderburn_iff_minPolyOfSet_vanishingSet`)**: right-root loci of Ore polynomials, left
   ideals of polynomials vanishing on a subset, skew algebraic subsets over a division ring, their
   unique monic generators `minPolyOfSet σ δ s`, and identification of Wedderburn polynomials with
   minimal polynomials of their own vanishing sets.
2. **`P`-dependence, `P`-independence, degree bounds, and linear factorization (`IsPDependentOn`,
   `IsPIndependent`, `natDegree_minPolyOfSet_finset_le`, `isPIndependent_finset_iff_natDegree_eq`,
   `injective_and_isPIndependent_iff_natDegree_eq`, `exists_list_linear_factors_minPolyOfSet`)**:
   skew-algebraic dependence and independence in the sense of Lam–Leroy, the exchange property via
   Jacobson's degree identity, exact degree characterization for finite sets and tuples, and
   complete splitting of `minPolyOfSet` into linear factors with conjugate roots.
3. **`(σ, δ)`-Vandermonde matrices (`skewVandermonde`, `vecMul_skewVandermonde_eq_skewEval`,
   `companionMatrix_mul_skewVandermonde_iff`, `isUnit_skewVandermonde_iff`)**: generalized
   Vandermonde matrices built from Lam–Leroy `(σ, δ)`-powers, their row-evaluation identity, the
   companion-matrix intertwiner equivalence over arbitrary rings, and the invertibility criterion
   over division rings via `P`-independence.
4. **Lam–Leroy 6-way characterization of Wedderburn polynomials (`wedderburn_basis_properties`,
   `isWedderburn_tfae`)**: equivalence among `IsWedderburn f`, realization as `minPolyOfSet` of an
   injective `P`-independent tuple of length `f.natDegree`, companion-matrix intertwining by an
   invertible `(σ, δ)`-Vandermonde matrix, `(σ, δ)`-diagonalizability of `companionMatrix f`,
   decomposition of `Ideal.span {f}` as a finite intersection of linear left ideals, and
   isomorphism of `OreExtension σ δ ⧸ Ideal.span {f}` with a finite product of linear quotients.
5. **Concrete witnesses (`wedderburn_vandermonde_ratFuncSqTwist_witnesses`,
   `wedderburn_vandermonde_rat_witnesses`)**: explicit twisted and untwisted witnesses of
   `P`-independent pairs, invertible `(σ, δ)`-Vandermonde matrices, `(σ, δ)`-diagonalizable
   companion matrices, and Wedderburn vs. non-Wedderburn quadratic Ore polynomials.
-/

public section

noncomputable section

namespace TauCeti.OreExtension

open scoped Matrix

/-! ### 1. Vanishing sets, vanishing ideals, skew algebraic sets, and minimal polynomials -/

section VanishingRing

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- The right vanishing set `{a : R | skewEval a g = 0}` of an Ore polynomial `g`. -/
@[expose] def vanishingSet (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (g : OreExtension σ δ) :
    Set R :=
  {a : R | skewEval a g = 0}

/-- Defining formula for `vanishingSet`. -/
theorem vanishingSet_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (g : OreExtension σ δ) :
    vanishingSet σ δ g = {a : R | skewEval a g = 0} :=
  rfl

@[simp, grind =]
theorem mem_vanishingSet_iff {a : R} {g : OreExtension σ δ} :
    a ∈ vanishingSet σ δ g ↔ skewEval a g = 0 :=
  Iff.rfl

@[simp]
theorem vanishingSet_zero : vanishingSet (σ := σ) (δ := δ) 0 = Set.univ := by ext a; simp

@[simp]
theorem vanishingSet_one [Nontrivial R] : vanishingSet (σ := σ) (δ := δ) 1 = ∅ := by ext a; simp

@[simp]
theorem vanishingSet_X_sub_C (a : R) :
    vanishingSet (σ := σ) (δ := δ) (X - C a) = {a} := by
  ext b; simp [sub_eq_zero]

/-- Right roots of `h` remain right roots of any left multiple `g * h`. -/
theorem vanishingSet_subset_vanishingSet_mul_left (g h : OreExtension σ δ) :
    vanishingSet σ δ h ⊆ vanishingSet σ δ (g * h) :=
  fun _ ha ↦ skewEval_mul_eq_zero_of_eq_zero g ha

/-- The vanishing left ideal of a subset `s ⊆ R`, defined as the intersection of `Ideal.span
{X - C a}` over all `a ∈ s`. -/
@[expose] def vanishingIdeal (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (s : Set R) :
    Ideal (OreExtension σ δ) :=
  ⨅ a ∈ s, Ideal.span ({X - C a} : Set (OreExtension σ δ))

/-- Defining formula for `vanishingIdeal`. -/
theorem vanishingIdeal_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (s : Set R) :
    vanishingIdeal σ δ s = ⨅ a ∈ s, Ideal.span ({X - C a} : Set (OreExtension σ δ)) :=
  rfl

@[simp, grind =]
theorem mem_vanishingIdeal_iff {s : Set R} {g : OreExtension σ δ} :
    g ∈ vanishingIdeal σ δ s ↔ ∀ a ∈ s, skewEval a g = 0 := by
  simp only [vanishingIdeal_def, Submodule.mem_iInf, ← skewEval_eq_zero_iff_mem_span]

@[simp]
theorem vanishingIdeal_empty : vanishingIdeal (σ := σ) (δ := δ) ∅ = ⊤ := by
  simp [vanishingIdeal_def]

@[simp]
theorem vanishingIdeal_singleton (a : R) :
    vanishingIdeal (σ := σ) (δ := δ) {a} = Ideal.span ({X - C a} : Set (OreExtension σ δ)) := by
  simp [vanishingIdeal_def]

/-- Inserting an element `a` into `s` intersects `vanishingIdeal σ δ s` with
`Ideal.span {X - C a}`. -/
theorem vanishingIdeal_insert (a : R) (s : Set R) :
    vanishingIdeal σ δ (insert a s) =
      Ideal.span ({X - C a} : Set (OreExtension σ δ)) ⊓ vanishingIdeal σ δ s := by
  ext g; simp

/-- Union of sets corresponds to intersection of vanishing left ideals. -/
theorem vanishingIdeal_union (s t : Set R) :
    vanishingIdeal σ δ (s ∪ t) = vanishingIdeal σ δ s ⊓ vanishingIdeal σ δ t := by
  ext g; simp [or_imp, forall_and]

/-- Larger subsets have smaller vanishing left ideals. -/
theorem vanishingIdeal_antitone {s t : Set R} (hst : s ⊆ t) :
    vanishingIdeal σ δ t ≤ vanishingIdeal σ δ s :=
  fun _ hg ↦ mem_vanishingIdeal_iff.mpr fun a ha ↦ mem_vanishingIdeal_iff.mp hg a (hst ha)

/-- Every Ore polynomial lies in the vanishing ideal of its own vanishing set. -/
theorem mem_vanishingIdeal_vanishingSet (g : OreExtension σ δ) :
    g ∈ vanishingIdeal σ δ (vanishingSet σ δ g) :=
  mem_vanishingIdeal_iff.mpr fun _ ha ↦ ha

/-- The principal left ideal `Ideal.span {g}` is contained in the vanishing ideal of
`vanishingSet σ δ g`. -/
theorem span_singleton_le_vanishingIdeal_vanishingSet (g : OreExtension σ δ) :
    Ideal.span ({g} : Set (OreExtension σ δ)) ≤ vanishingIdeal σ δ (vanishingSet σ δ g) :=
  (Ideal.span_singleton_le_iff_mem _).mpr (mem_vanishingIdeal_vanishingSet g)

end VanishingRing

section VanishingDivisionRing

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private theorem monic_eq_of_rightDvd_of_natDegree_eq {p q : OreExtension σ δ}
    (hp : p.Monic) (hq : q.Monic) (hdvd : RightDvd q p) (hdeg : p.natDegree = q.natDegree) :
    p = q := by
  obtain ⟨c, hc⟩ := hdvd
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul (hc ▸ hp.ne_zero)
  have hc_deg : c.natDegree = 0 := by
    have hmul := hq.natDegree_mul hc_ne; rw [← hc, hdeg] at hmul; omega
  have hcC := eq_C_coeff_zero_of_natDegree_eq_zero hc_deg
  have hc0 : coeff c 0 = 1 := by
    have hlc := hq.leadingCoeff_mul c
    rw [← hc, monic_iff.mp hp, hcC, leadingCoeff_C] at hlc; exact hlc.symm
  rw [hc, hcC, hc0, C_one (σ := σ) (δ := δ), one_mul]

/-- A subset `s ⊆ D` is *`(σ, δ)`-algebraic* if its vanishing left ideal in `OreExtension σ δ` is
nonzero. -/
@[expose] def IsSkewAlgebraicSet (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (s : Set D) : Prop :=
  vanishingIdeal σ δ s ≠ ⊥

/-- Defining formula for `IsSkewAlgebraicSet`. -/
theorem isSkewAlgebraicSet_def {s : Set D} :
    IsSkewAlgebraicSet σ δ s ↔ vanishingIdeal σ δ s ≠ ⊥ :=
  Iff.rfl

/-- `s ⊆ D` is `(σ, δ)`-algebraic if and only if some nonzero Ore polynomial vanishes at every
element of `s`. -/
theorem isSkewAlgebraicSet_iff_exists_ne_zero {s : Set D} :
    IsSkewAlgebraicSet σ δ s ↔
      ∃ g : OreExtension σ δ, g ≠ 0 ∧ ∀ a ∈ s, skewEval a g = 0 := by
  rw [isSkewAlgebraicSet_def, Submodule.ne_bot_iff]
  simp only [mem_vanishingIdeal_iff]
  exact ⟨fun ⟨g, hg, hne⟩ ↦ ⟨g, hne, hg⟩, fun ⟨g, hne, hg⟩ ↦ ⟨g, hg, hne⟩⟩

/-- The vanishing set of any nonzero Ore polynomial is `(σ, δ)`-algebraic. -/
theorem isSkewAlgebraicSet_vanishingSet_of_ne_zero {g : OreExtension σ δ} (hg : g ≠ 0) :
    IsSkewAlgebraicSet σ δ (vanishingSet σ δ g) :=
  isSkewAlgebraicSet_iff_exists_ne_zero.mpr ⟨g, hg, fun _ ha ↦ ha⟩

/-- Every subset of a `(σ, δ)`-algebraic set is `(σ, δ)`-algebraic. -/
theorem IsSkewAlgebraicSet.subset {s t : Set D} (ht : IsSkewAlgebraicSet σ δ t) (hst : s ⊆ t) :
    IsSkewAlgebraicSet σ δ s := fun hbot ↦
  ht (le_bot_iff.mp (hbot ▸ vanishingIdeal_antitone hst))

/-- Over a division ring `D`, every finite subset `s ⊆ D` is `(σ, δ)`-algebraic. -/
theorem _root_.Set.Finite.isSkewAlgebraicSet {s : Set D} (hs : s.Finite) :
    IsSkewAlgebraicSet σ δ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [isSkewAlgebraicSet_def, vanishingIdeal_empty]
    have _ : Nontrivial (OreExtension σ δ) := C_injective.nontrivial
    exact top_ne_bot
  | @insert a s _ _ ih =>
    obtain ⟨g, hg_monic, hg_span⟩ := exists_monic_span_singleton_of_ne_bot ih
    rw [isSkewAlgebraicSet_def, vanishingIdeal_insert, hg_span]
    exact span_singleton_inf_ne_bot (monic_X_sub_C a).ne_zero hg_monic.ne_zero

/-- The union of two `(σ, δ)`-algebraic subsets of `D` is `(σ, δ)`-algebraic. -/
theorem IsSkewAlgebraicSet.union {s t : Set D}
    (hs : IsSkewAlgebraicSet σ δ s) (ht : IsSkewAlgebraicSet σ δ t) :
    IsSkewAlgebraicSet σ δ (s ∪ t) := by
  obtain ⟨gs, hgs, hspan_s⟩ := exists_monic_span_singleton_of_ne_bot hs
  obtain ⟨gt, hgt, hspan_t⟩ := exists_monic_span_singleton_of_ne_bot ht
  rw [isSkewAlgebraicSet_def, vanishingIdeal_union, hspan_s, hspan_t]
  exact span_singleton_inf_ne_bot hgs.ne_zero hgt.ne_zero

/-- The unique monic generator `minPolyOfSet σ δ s` of `vanishingIdeal σ δ s` when `s` is
`(σ, δ)`-algebraic, and `0` otherwise. -/
@[expose] def minPolyOfSet (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (s : Set D) :
    OreExtension σ δ := by
  classical exact if h : IsSkewAlgebraicSet σ δ s then
    (exists_monic_span_singleton_of_ne_bot h).choose else 0

/-- Defining formula for `minPolyOfSet`. -/
theorem minPolyOfSet_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (s : Set D) :
    minPolyOfSet σ δ s = by
      classical exact if h : IsSkewAlgebraicSet σ δ s then
        (exists_monic_span_singleton_of_ne_bot h).choose else 0 :=
  rfl

/-- `minPolyOfSet σ δ s` is monic whenever `s` is `(σ, δ)`-algebraic. -/
theorem monic_minPolyOfSet {s : Set D} (hs : IsSkewAlgebraicSet σ δ s) :
    (minPolyOfSet σ δ s).Monic := by
  classical
  rw [minPolyOfSet_def]; split_ifs
  exact (exists_monic_span_singleton_of_ne_bot hs).choose_spec.1

/-- `minPolyOfSet σ δ s` is nonzero whenever `s` is `(σ, δ)`-algebraic. -/
theorem minPolyOfSet_ne_zero {s : Set D} (hs : IsSkewAlgebraicSet σ δ s) :
    minPolyOfSet σ δ s ≠ 0 :=
  (monic_minPolyOfSet hs).ne_zero

/-- `Ideal.span {minPolyOfSet σ δ s} = vanishingIdeal σ δ s` for every `(σ, δ)`-algebraic set
`s`. -/
theorem span_minPolyOfSet {s : Set D} (hs : IsSkewAlgebraicSet σ δ s) :
    Ideal.span ({minPolyOfSet σ δ s} : Set (OreExtension σ δ)) = vanishingIdeal σ δ s := by
  classical
  rw [minPolyOfSet_def]; split_ifs
  exact (exists_monic_span_singleton_of_ne_bot hs).choose_spec.2.symm

@[simp, grind =]
theorem minPolyOfSet_eq_zero_iff {s : Set D} :
    minPolyOfSet σ δ s = 0 ↔ ¬ IsSkewAlgebraicSet σ δ s := by
  classical
  rw [minPolyOfSet_def]
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 (exists_monic_span_singleton_of_ne_bot h).choose_spec.1.ne_zero,
      fun nh ↦ absurd h nh⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- When `s` is `(σ, δ)`-algebraic, `g ∈ vanishingIdeal σ δ s` holds if and only if
`minPolyOfSet σ δ s` right-divides `g`. -/
theorem mem_vanishingIdeal_iff_rightDvd_minPolyOfSet {s : Set D} (hs : IsSkewAlgebraicSet σ δ s)
    {g : OreExtension σ δ} :
    g ∈ vanishingIdeal σ δ s ↔ RightDvd (minPolyOfSet σ δ s) g := by
  rw [← span_minPolyOfSet hs, rightDvd_iff_mem_span]

/-- `minPolyOfSet σ δ s` vanishes at every point `a ∈ s`. -/
theorem skewEval_minPolyOfSet_eq_zero {s : Set D} (hs : IsSkewAlgebraicSet σ δ s)
    {a : D} (ha : a ∈ s) :
    skewEval a (minPolyOfSet σ δ s) = 0 := by
  have hmem : minPolyOfSet σ δ s ∈ vanishingIdeal σ δ s := by
    rw [← span_minPolyOfSet hs]; exact Ideal.mem_span_singleton_self _
  exact mem_vanishingIdeal_iff.mp hmem a ha

/-- Any Ore polynomial vanishing on `s` is right-divisible by `minPolyOfSet σ δ s`. -/
theorem rightDvd_minPolyOfSet_of_forall_skewEval_eq_zero {s : Set D}
    (hs : IsSkewAlgebraicSet σ δ s) {g : OreExtension σ δ} (hg : ∀ a ∈ s, skewEval a g = 0) :
    RightDvd (minPolyOfSet σ δ s) g :=
  (mem_vanishingIdeal_iff_rightDvd_minPolyOfSet hs).mp (mem_vanishingIdeal_iff.mpr hg)

/-- Any monic Ore polynomial generating `vanishingIdeal σ δ s` coincides with
`minPolyOfSet σ δ s`. -/
theorem eq_minPolyOfSet_of_monic_of_span_eq {s : Set D} {f : OreExtension σ δ}
    (hf : f.Monic) (hspan : Ideal.span ({f} : Set (OreExtension σ δ)) = vanishingIdeal σ δ s) :
    f = minPolyOfSet σ δ s := by
  have hs : IsSkewAlgebraicSet σ δ s := fun hbot ↦ by
    have hfmem : f ∈ (⊥ : Ideal (OreExtension σ δ)) := by
      rw [← hbot, ← hspan]; exact Ideal.mem_span_singleton_self f
    exact hf.ne_zero ((Submodule.mem_bot _).mp hfmem)
  exact eq_of_monic_span_singleton_eq hf (monic_minPolyOfSet hs)
    (hspan.trans (span_minPolyOfSet hs).symm)

@[simp]
theorem minPolyOfSet_empty : minPolyOfSet (σ := σ) (δ := δ) ∅ = 1 :=
  (eq_minPolyOfSet_of_monic_of_span_eq monic_one (by simp)).symm

@[simp]
theorem minPolyOfSet_singleton (a : D) :
    minPolyOfSet (σ := σ) (δ := δ) {a} = X - C a :=
  (eq_minPolyOfSet_of_monic_of_span_eq (monic_X_sub_C a) (by simp)).symm

/-- Recursive formula for `minPolyOfSet σ δ (insert a s)` via least common left multiples. -/
theorem minPolyOfSet_insert {s : Set D} (hs : IsSkewAlgebraicSet σ δ s) (a : D) :
    minPolyOfSet σ δ (insert a s) = lclm (X - C a) (minPolyOfSet σ δ s) := by
  have h1 : (lclm (X (σ := σ) (δ := δ) - C a) (minPolyOfSet σ δ s)).Monic :=
    monic_lclm (monic_X_sub_C a).ne_zero (minPolyOfSet_ne_zero hs)
  have h2 :
      Ideal.span ({lclm (X - C a) (minPolyOfSet σ δ s)} : Set (OreExtension σ δ)) =
        vanishingIdeal σ δ (insert a s) := by
    rw [← (isLclm_lclm (X - C a) (minPolyOfSet σ δ s)), span_minPolyOfSet hs,
      vanishingIdeal_insert]
  exact (eq_minPolyOfSet_of_monic_of_span_eq h1 h2).symm

/-- A monic Ore polynomial `f` over a division ring `D` is Wedderburn if and only if it equals the
minimal polynomial of its own right vanishing set `vanishingSet σ δ f`. -/
theorem isWedderburn_iff_minPolyOfSet_vanishingSet {f : OreExtension σ δ} (hf : f.Monic) :
    IsWedderburn f ↔ minPolyOfSet σ δ (vanishingSet σ δ f) = f := by
  have hs : IsSkewAlgebraicSet σ δ (vanishingSet σ δ f) :=
    isSkewAlgebraicSet_vanishingSet_of_ne_zero hf.ne_zero
  rw [isWedderburn_def]
  refine ⟨fun ⟨_, hspan⟩ ↦ ?_, fun hmin ↦ ⟨hf, ?_⟩⟩
  · have hspan' :
        Ideal.span ({f} : Set (OreExtension σ δ)) = vanishingIdeal σ δ (vanishingSet σ δ f) := by
      ext g; rw [hspan, mem_vanishingIdeal_iff]; simp
    exact (eq_minPolyOfSet_of_monic_of_span_eq hf hspan').symm
  · calc
      Ideal.span ({f} : Set (OreExtension σ δ))
        = Ideal.span ({minPolyOfSet σ δ (vanishingSet σ δ f)} : Set (OreExtension σ δ)) :=
          congrArg (fun p ↦ Ideal.span ({p} : Set (OreExtension σ δ))) hmin.symm
      _ = vanishingIdeal σ δ (vanishingSet σ δ f) := span_minPolyOfSet hs

end VanishingDivisionRing

/-! ### 2. `P`-dependence, `P`-independence, degree bounds, and linear factorization -/

section PIndependence

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- An element `a : D` is *`P`-dependent* on a subset `s ⊆ D` (with respect to `(σ, δ)`) if every
Ore polynomial vanishing on `s` also vanishes at `a`. -/
@[expose] def IsPDependentOn (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a : D) (s : Set D) : Prop :=
  ∀ g ∈ vanishingIdeal σ δ s, skewEval a g = 0

/-- Defining formula for `IsPDependentOn`. -/
theorem isPDependentOn_def {a : D} {s : Set D} :
    IsPDependentOn σ δ a s ↔ ∀ g ∈ vanishingIdeal σ δ s, skewEval a g = 0 :=
  Iff.rfl

/-- For a `(σ, δ)`-algebraic set `s`, `a` is `P`-dependent on `s` if and only if `a` is a right
root of `minPolyOfSet σ δ s`. -/
theorem isPDependentOn_iff_skewEval_minPolyOfSet_eq_zero {a : D} {s : Set D}
    (hs : IsSkewAlgebraicSet σ δ s) :
    IsPDependentOn σ δ a s ↔ skewEval a (minPolyOfSet σ δ s) = 0 := by
  refine ⟨fun h ↦ h (minPolyOfSet σ δ s) ?_, fun h0 g hg ↦ ?_⟩
  · rw [← span_minPolyOfSet hs]; exact Ideal.mem_span_singleton_self _
  · obtain ⟨q, rfl⟩ := (mem_vanishingIdeal_iff_rightDvd_minPolyOfSet hs).mp hg
    exact skewEval_mul_eq_zero_of_eq_zero q h0

/-- Every element of `s` is `P`-dependent on `s`. -/
theorem isPDependentOn_of_mem {a : D} {s : Set D} (ha : a ∈ s) :
    IsPDependentOn σ δ a s :=
  fun _ hg ↦ mem_vanishingIdeal_iff.mp hg a ha

/-- No element of `D` is `P`-dependent on the empty set. -/
theorem not_isPDependentOn_empty (a : D) :
    ¬ IsPDependentOn (σ := σ) (δ := δ) a ∅ := fun h ↦
  (one_ne_zero : (1 : D) ≠ 0) (by simpa using h 1 (by simp))

/-- Inserting a `P`-dependent element does not change `minPolyOfSet`. -/
theorem minPolyOfSet_insert_of_isPDependentOn {s : Set D} (hs : IsSkewAlgebraicSet σ δ s)
    {a : D} (ha : IsPDependentOn σ δ a s) :
    minPolyOfSet σ δ (insert a s) = minPolyOfSet σ δ s := by
  have hle : vanishingIdeal σ δ s ≤ Ideal.span ({X - C a} : Set (OreExtension σ δ)) :=
    fun g hg ↦ (skewEval_eq_zero_iff_mem_span a g).mp (ha g hg)
  have hspan :
      Ideal.span ({minPolyOfSet σ δ s} : Set (OreExtension σ δ)) =
        vanishingIdeal σ δ (insert a s) := by
    rw [span_minPolyOfSet hs, vanishingIdeal_insert, inf_of_le_right hle]
  exact (eq_minPolyOfSet_of_monic_of_span_eq (monic_minPolyOfSet hs) hspan).symm

/-- Inserting an element that is not `P`-dependent increases the degree of `minPolyOfSet` by `1`.
-/
theorem natDegree_minPolyOfSet_insert_of_not_isPDependentOn {s : Set D}
    (hs : IsSkewAlgebraicSet σ δ s) {a : D} (ha : ¬ IsPDependentOn σ δ a s) :
    (minPolyOfSet σ δ (insert a s)).natDegree = (minPolyOfSet σ δ s).natDegree + 1 := by
  let l : OreExtension σ δ := X - C a
  let m : OreExtension σ δ := minPolyOfSet σ δ s
  let d : OreExtension σ δ := rgcd l m
  have hl_monic : l.Monic := monic_X_sub_C a
  have hm_ne : m ≠ 0 := minPolyOfSet_ne_zero hs
  have hd_monic : d.Monic := monic_rgcd (Or.inl hl_monic.ne_zero)
  have hdl : RightDvd d l := (isRightGcd_rgcd l m).rightDvd_left
  have hdm : RightDvd d m := (isRightGcd_rgcd l m).rightDvd_right
  have hd_le : d.natDegree ≤ 1 := by
    have hldeg : l.natDegree = 1 := natDegree_X_sub_C a
    exact hldeg ▸ hdl.natDegree_le hl_monic.ne_zero
  have hd_zero : d.natDegree = 0 := by
    by_contra hne
    have hld_eq : l = d :=
      monic_eq_of_rightDvd_of_natDegree_eq hl_monic hd_monic hdl (by rw [natDegree_X_sub_C]; omega)
    rw [← hld_eq] at hdm
    exact ha ((isPDependentOn_iff_skewEval_minPolyOfSet_eq_zero hs).mpr
      ((rightDvd_X_sub_C_iff).mp hdm))
  have hjac := natDegree_add_natDegree_eq_lclm_add_rgcd hl_monic.ne_zero hm_ne
    (isRightGcd_rgcd l m) (isLclm_lclm l m)
  rw [minPolyOfSet_insert hs a]
  change (lclm l m).natDegree = m.natDegree + 1
  rw [natDegree_X_sub_C, hd_zero] at hjac; omega

/-- Inserting any element increases the degree of `minPolyOfSet` by at most `1`. -/
theorem natDegree_minPolyOfSet_insert_le {s : Set D} (hs : IsSkewAlgebraicSet σ δ s) (a : D) :
    (minPolyOfSet σ δ (insert a s)).natDegree ≤ (minPolyOfSet σ δ s).natDegree + 1 := by
  by_cases ha : IsPDependentOn σ δ a s
  · rw [minPolyOfSet_insert_of_isPDependentOn hs ha]; omega
  · rw [natDegree_minPolyOfSet_insert_of_not_isPDependentOn hs ha]

/-- A subset `s ⊆ D` is *`P`-independent* (with respect to `(σ, δ)`) if `s` is `(σ, δ)`-algebraic
and no element `b ∈ s` is `P`-dependent on `s \ {b}`. -/
@[expose] def IsPIndependent (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (s : Set D) : Prop :=
  IsSkewAlgebraicSet σ δ s ∧ ∀ b ∈ s, ¬ IsPDependentOn σ δ b (s \ {b})

/-- Defining formula for `IsPIndependent`. -/
theorem isPIndependent_def {s : Set D} :
    IsPIndependent σ δ s ↔
      IsSkewAlgebraicSet σ δ s ∧ ∀ b ∈ s, ¬ IsPDependentOn σ δ b (s \ {b}) :=
  Iff.rfl

/-- The empty set is `P`-independent. -/
theorem isPIndependent_empty : IsPIndependent (σ := σ) (δ := δ) ∅ :=
  ⟨Set.Finite.isSkewAlgebraicSet Set.finite_empty, fun _ h ↦ False.elim h⟩

/-- Every singleton `{a}` is `P`-independent. -/
theorem isPIndependent_singleton (a : D) : IsPIndependent (σ := σ) (δ := δ) {a} := by
  refine ⟨Set.Finite.isSkewAlgebraicSet (Set.finite_singleton a), fun b hb ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hb with rfl
  simpa using not_isPDependentOn_empty (σ := σ) (δ := δ) b

/-- Every subset of a `P`-independent set is `P`-independent. -/
theorem IsPIndependent.subset {s t : Set D} (ht : IsPIndependent σ δ t) (hst : s ⊆ t) :
    IsPIndependent σ δ s := by
  refine ⟨ht.1.subset hst, fun b hb hdep ↦ ht.2 b (hst hb) fun g hg ↦ hdep g ?_⟩
  exact vanishingIdeal_antitone (Set.sdiff_subset_sdiff_left hst) hg

/-- **Lam–Leroy Exchange Characterization**: for a `(σ, δ)`-algebraic set `s` and `a ∉ s`,
`insert a s` is `P`-independent if and only if `s` is `P`-independent and `a` is not `P`-dependent
on `s`. -/
theorem isPIndependent_insert_iff {s : Set D} (hs : IsSkewAlgebraicSet σ δ s)
    {a : D} (ha : a ∉ s) :
    IsPIndependent σ δ (insert a s) ↔ IsPIndependent σ δ s ∧ ¬ IsPDependentOn σ δ a s := by
  refine ⟨fun h ↦ ⟨h.subset (Set.subset_insert a s), ?_⟩, fun ⟨hs_ind, ha_not⟩ ↦ ?_⟩
  · have hdiff : insert a s \ {a} = s := Set.insert_sdiff_self_of_notMem ha
    have h1 := h.2 a (Set.mem_insert a s); rwa [hdiff] at h1
  · have hins_alg : IsSkewAlgebraicSet σ δ (insert a s) :=
      ((Set.Finite.isSkewAlgebraicSet (Set.finite_singleton a)).union hs).subset (by simp)
    refine ⟨hins_alg, fun b hb ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hb with rfl | hbs
    · rwa [Set.insert_sdiff_self_of_notMem ha]
    · have hdiff : insert a s \ {b} = insert a (s \ {b}) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hxa, hxb⟩ ↦ hxa.elim Or.inl fun hxs ↦ Or.inr ⟨hxs, hxb⟩,
          fun h ↦ h.elim (fun hxa ↦ ⟨Or.inl hxa, fun hxb ↦ ha (hxa ▸ hxb ▸ hbs)⟩)
            fun ⟨hxs, hxb⟩ ↦ ⟨Or.inr hxs, hxb⟩⟩
      rw [hdiff]; intro hdep_b
      let s' : Set D := s \ {b}
      have hs'_alg : IsSkewAlgebraicSet σ δ s' := hs.subset Set.sdiff_subset
      have hs_eq : insert b s' = s := by
        dsimp only [s']; rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hbs]
      have hdeg_s :
          (minPolyOfSet σ δ s).natDegree = (minPolyOfSet σ δ s').natDegree + 1 := by
        rw [← hs_eq]
        exact natDegree_minPolyOfSet_insert_of_not_isPDependentOn hs'_alg (hs_ind.2 b hbs)
      have hdeg_as :
          (minPolyOfSet σ δ (insert a s)).natDegree =
            (minPolyOfSet σ δ s').natDegree + 2 := by
        rw [natDegree_minPolyOfSet_insert_of_not_isPDependentOn hs ha_not, hdeg_s]
      have hins_eq : insert b (insert a s') = insert a s := by rw [Set.insert_comm, hs_eq]
      have hins_a_alg : IsSkewAlgebraicSet σ δ (insert a s') :=
        hins_alg.subset (by rw [← hdiff]; exact Set.sdiff_subset)
      have hdeg_le :
          (minPolyOfSet σ δ (insert a s)).natDegree ≤
            (minPolyOfSet σ δ s').natDegree + 1 := by
        rw [← hins_eq, minPolyOfSet_insert_of_isPDependentOn hins_a_alg hdep_b]
        exact natDegree_minPolyOfSet_insert_le hs'_alg a
      omega

/-- For every finite subset `s : Finset D`, `(minPolyOfSet σ δ (s : Set D)).natDegree ≤ s.card`. -/
theorem natDegree_minPolyOfSet_finset_le (s : Finset D) :
    (minPolyOfSet σ δ (s : Set D)).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Finset.card_insert_of_notMem ha]
    exact (natDegree_minPolyOfSet_insert_le (Set.Finite.isSkewAlgebraicSet s.finite_toSet) a).trans
      (Nat.add_le_add_right ih 1)

/-- A finite subset `s : Finset D` is `P`-independent if and only if
`(minPolyOfSet σ δ (s : Set D)).natDegree = s.card`. -/
theorem isPIndependent_finset_iff_natDegree_eq (s : Finset D) :
    IsPIndependent σ δ (s : Set D) ↔ (minPolyOfSet σ δ (s : Set D)).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPIndependent_empty]
  | @insert a s ha ih =>
    have hs_alg : IsSkewAlgebraicSet σ δ (s : Set D) :=
      Set.Finite.isSkewAlgebraicSet s.finite_toSet
    rw [Finset.coe_insert, Finset.card_insert_of_notMem ha,
      isPIndependent_insert_iff hs_alg ha, ih]
    by_cases hdep : IsPDependentOn σ δ a (s : Set D)
    · rw [minPolyOfSet_insert_of_isPDependentOn hs_alg hdep]
      have hle := natDegree_minPolyOfSet_finset_le (σ := σ) (δ := δ) s
      exact ⟨fun h ↦ absurd hdep h.2, fun h ↦ by omega⟩
    · rw [natDegree_minPolyOfSet_insert_of_not_isPDependentOn hs_alg hdep]
      exact ⟨fun h ↦ by rw [h.1], fun h ↦ ⟨by omega, hdep⟩⟩

/-- A tuple `a : Fin n → D` is injective with `P`-independent range if and only if
`(minPolyOfSet σ δ (Set.range a)).natDegree = n`. -/
theorem injective_and_isPIndependent_iff_natDegree_eq {n : ℕ} (a : Fin n → D) :
    Function.Injective a ∧ IsPIndependent σ δ (Set.range a) ↔
      (minPolyOfSet σ δ (Set.range a)).natDegree = n := by
  classical
  let s : Finset D := Finset.univ.image a
  have hs_range : (s : Set D) = Set.range a := by simp [s]
  rw [← hs_range, isPIndependent_finset_iff_natDegree_eq s]
  have hcard_le : s.card ≤ n := by
    simpa [s] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := a))
  have hinj_iff : Function.Injective a ↔ s.card = n := by
    simpa [s, Set.injOn_univ] using
      (Finset.card_image_iff (s := (Finset.univ : Finset (Fin n))) (f := a)).symm
  rw [hinj_iff]
  have hdeg_le := natDegree_minPolyOfSet_finset_le (σ := σ) (δ := δ) s
  omega

/-- **Linear Factorization of Minimal Polynomials**: for every finite subset `s : Finset D`,
`minPolyOfSet σ δ (s : Set D)` factors as a product of `(minPolyOfSet σ δ (s : Set D)).natDegree`
monic linear polynomials `X - C b`, each with `b` in the `(σ, δ)`-conjugacy class of some
element of `s`. -/
theorem exists_list_linear_factors_minPolyOfSet (s : Finset D) :
    ∃ L : List D,
      L.length = (minPolyOfSet σ δ (s : Set D)).natDegree ∧
      (∀ b ∈ L, ∃ a ∈ s, b ∈ skewConjClass σ δ a) ∧
      minPolyOfSet σ δ (s : Set D) = (L.map fun b ↦ X - C b).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, fun _ h ↦ absurd h (List.not_mem_nil), by simp⟩
  | @insert a s ha ih =>
    obtain ⟨L, hlen, hmem, hprod⟩ := ih
    have hs_alg : IsSkewAlgebraicSet σ δ (s : Set D) :=
      Set.Finite.isSkewAlgebraicSet s.finite_toSet
    rw [Finset.coe_insert]
    by_cases hdep : IsPDependentOn σ δ a (s : Set D)
    · rw [minPolyOfSet_insert_of_isPDependentOn hs_alg hdep]
      refine ⟨L, hlen, fun b hb ↦ ?_, hprod⟩
      obtain ⟨a', ha', hcls⟩ := hmem b hb
      exact ⟨a', Finset.mem_insert_of_mem ha', hcls⟩
    · let m : OreExtension σ δ := minPolyOfSet σ δ (s : Set D)
      have hm_monic : m.Monic := monic_minPolyOfSet hs_alg
      have hne : skewEval a m ≠ 0 :=
        fun h0 ↦ hdep ((isPDependentOn_iff_skewEval_minPolyOfSet_eq_zero hs_alg).mpr h0)
      let u : Dˣ := Units.mk0 (skewEval a m) hne
      let b : D := skewConj σ δ u a
      let p : OreExtension σ δ := (X - C b) * m
      have hp_monic : p.Monic := (monic_X_sub_C b).mul hm_monic
      have hpa : skewEval a p = 0 := by
        have hu : IsUnit (skewEval a m) := u.isUnit
        have hu_eq : hu.unit = u := Units.ext rfl
        change skewEval a ((X - C b) * m) = 0
        rw [skewEval_mul_unit hu, hu_eq, skewConjRing_eq_skewConj]
        change skewEval b (X - C b) * (u : D) = 0; simp
      have hp_span :
          Ideal.span ({p} : Set (OreExtension σ δ)) =
            vanishingIdeal σ δ (insert a (s : Set D)) := by
        have hle :
            Ideal.span ({p} : Set (OreExtension σ δ)) ≤
              vanishingIdeal σ δ (insert a (s : Set D)) := by
          rw [vanishingIdeal_insert, ← span_minPolyOfSet hs_alg]
          exact le_inf ((Ideal.span_singleton_le_iff_mem _).mpr
            ((skewEval_eq_zero_iff_mem_span a p).mp hpa))
            ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨X - C b, rfl⟩))
        have hins_alg : IsSkewAlgebraicSet σ δ (insert a (s : Set D)) := by
          rw [← Finset.coe_insert]; exact Set.Finite.isSkewAlgebraicSet (insert a s).finite_toSet
        have hdeg_eq :
            p.natDegree = (minPolyOfSet σ δ (insert a (s : Set D))).natDegree := by
          rw [natDegree_minPolyOfSet_insert_of_not_isPDependentOn hs_alg hdep,
            hm_monic.natDegree_mul (monic_X_sub_C b).ne_zero, natDegree_X_sub_C]
          dsimp only [m]; omega
        have hdvd : RightDvd (minPolyOfSet σ δ (insert a (s : Set D))) p :=
          rightDvd_iff_mem_span.mpr
            (span_minPolyOfSet hins_alg ▸ hle (Ideal.mem_span_singleton_self p))
        have hp_eq :=
          monic_eq_of_rightDvd_of_natDegree_eq hp_monic (monic_minPolyOfSet hins_alg) hdvd hdeg_eq
        rw [hp_eq, span_minPolyOfSet hins_alg]
      have hmin_eq : minPolyOfSet σ δ (insert a (s : Set D)) = p :=
        (eq_minPolyOfSet_of_monic_of_span_eq hp_monic hp_span).symm
      refine ⟨b :: L, ?_, fun c hc ↦ ?_, ?_⟩
      · rw [List.length_cons, hlen, natDegree_minPolyOfSet_insert_of_not_isPDependentOn hs_alg hdep]
      · rcases List.mem_cons.mp hc with rfl | hcL
        · exact ⟨a, Finset.mem_insert_self a s, ⟨u, rfl⟩⟩
        · obtain ⟨a', ha', hcls⟩ := hmem c hcL
          exact ⟨a', Finset.mem_insert_of_mem ha', hcls⟩
      · rw [hmin_eq, List.map_cons, List.prod_cons, ← hprod]

end PIndependence

/-! ### 3. `(σ, δ)`-Vandermonde matrices -/

section SkewVandermondeRing

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- The `n × n` `(σ, δ)`-Vandermonde matrix associated to a tuple `a : Fin n → R`, with `(i, j)`
entry `normPower σ δ (a j) (i : ℕ)`. -/
@[expose] def skewVandermonde (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ normPower σ δ (a j) (i : ℕ)

/-- Defining formula for `skewVandermonde`. -/
theorem skewVandermonde_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) {n : ℕ} (a : Fin n → R) :
    skewVandermonde σ δ a = Matrix.of fun (i j : Fin n) ↦ normPower σ δ (a j) (i : ℕ) :=
  rfl

@[simp, grind =]
theorem skewVandermonde_apply {n : ℕ} (a : Fin n → R) (i j : Fin n) :
    skewVandermonde σ δ a i j = normPower σ δ (a j) (i : ℕ) :=
  rfl

@[simp]
theorem skewVandermonde_row_zero {n : ℕ} (a : Fin n → R) (h0 : 0 < n) (j : Fin n) :
    skewVandermonde σ δ a ⟨0, h0⟩ j = 1 :=
  normPower_zero σ δ (a j)

/-- Row recurrence for `skewVandermonde`: row `i + 1` is obtained from row `i` via `pointPLT`. -/
theorem skewVandermonde_row_succ {n : ℕ} (a : Fin n → R) {i : ℕ} (hi : i + 1 < n) (j : Fin n) :
    skewVandermonde σ δ a ⟨i + 1, hi⟩ j =
      σ (skewVandermonde σ δ a ⟨i, by omega⟩ j) * a j +
        δ (skewVandermonde σ δ a ⟨i, by omega⟩ j) :=
  normPower_succ σ δ (a j) i

/-- Entrywise formula for left row-vector multiplication `v ᵥ* skewVandermonde σ δ a`. -/
theorem vecMul_skewVandermonde_apply {n : ℕ} (a : Fin n → R) (v : Fin n → R) (j : Fin n) :
    (v ᵥ* skewVandermonde σ δ a) j = ∑ i : Fin n, v i * normPower σ δ (a j) (i : ℕ) :=
  rfl

/-- Left row-vector multiplication by `skewVandermonde σ δ a` evaluates the polynomial
`∑ i : Fin n, monomial (i : ℕ) (v i)` at each `a j`. -/
theorem vecMul_skewVandermonde_eq_skewEval {n : ℕ} (a : Fin n → R) (v : Fin n → R) (j : Fin n) :
    (v ᵥ* skewVandermonde σ δ a) j =
      skewEval (a j) (∑ i : Fin n, monomial (σ := σ) (δ := δ) (i : ℕ) (v i)) := by
  rw [vecMul_skewVandermonde_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (skewEval_monomial _ _ _).symm

/-- Over a ring `R`, any Ore polynomial `g` with `g = 0 ∨ g.natDegree < n` evaluates at `a j` via
its coefficient row vector multiplied on the right by `skewVandermonde σ δ a`. -/
theorem skewEval_eq_vecMul_skewVandermonde {n : ℕ} (a : Fin n → R) {g : OreExtension σ δ}
    (hg : g = 0 ∨ g.natDegree < n) (j : Fin n) :
    skewEval (a j) g = ((fun i : Fin n ↦ coeff g (i : ℕ)) ᵥ* skewVandermonde σ δ a) j := by
  rw [vecMul_skewVandermonde_eq_skewEval]
  congr 1; ext m; rw [finsetSum_coeff]
  by_cases hm : m < n
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro i _ him; rw [coeff_monomial]; simp [show (i : ℕ) ≠ m from fun h ↦ him (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_zero]
    · rcases hg with rfl | hlt
      · simp
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hm))
    · intro i _; rw [coeff_monomial]; simp [show (i : ℕ) ≠ m by omega]

private theorem skewEval_monic_eq_add_normPower {f : OreExtension σ δ} (hf : f.Monic) (x : R) :
    skewEval x f =
      (∑ k : Fin f.natDegree, coeff f (k : ℕ) * normPower σ δ x (k : ℕ)) +
        normPower σ δ x f.natDegree := by
  have hpoly :
      f = (∑ k : Fin f.natDegree, monomial (σ := σ) (δ := δ) (k : ℕ) (coeff f (k : ℕ))) +
        X ^ f.natDegree := by
    ext m; rw [coeff_add, finsetSum_coeff, X_pow_eq_monomial, coeff_monomial]
    by_cases hm : m < f.natDegree
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [hm.ne']
      · intro i _ him; rw [coeff_monomial]; simp [show (i : ℕ) ≠ m from fun h ↦ him (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · by_cases hmeq : m = f.natDegree
        · subst hmeq; simp [← leadingCoeff_def, monic_iff.mp hf]
        · have hmgt : f.natDegree < m := by omega
          simp [hmgt.ne, coeff_eq_zero_of_natDegree_lt hmgt]
      · intro i _; rw [coeff_monomial]; simp [show (i : ℕ) ≠ m by omega]
  conv_lhs => rw [hpoly, map_add, map_sum, skewEval_X_pow]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ skewEval_monomial x (k : ℕ) (coeff f (k : ℕ))

/-- **Companion–Vandermonde Intertwining Theorem**: for a monic Ore polynomial `f` over an
arbitrary ring `R` and `a : Fin f.natDegree → R`, `companionMatrix f` intertwines
`skewVandermonde σ δ a` with `Matrix.diagonal a` if and only if every `a j` is a right root of
`f`. -/
theorem companionMatrix_mul_skewVandermonde_iff {f : OreExtension σ δ} (hf : f.Monic)
    (a : Fin f.natDegree → R) :
    companionMatrix f * skewVandermonde σ δ a =
        σ.mapMatrix (skewVandermonde σ δ a) * Matrix.diagonal a +
          δ.mapMatrix (skewVandermonde σ δ a) ↔
      ∀ j : Fin f.natDegree, skewEval (a j) f = 0 := by
  refine ⟨fun hall j ↦ ?_, fun hroots ↦ ?_⟩
  · have hj_pos : 0 < f.natDegree := Fin.pos j
    let last : Fin f.natDegree := ⟨f.natDegree - 1, by omega⟩
    have hlast : last.1 + 1 = f.natDegree := by simp [last]; omega
    have h0 := congrFun (congrFun hall last) j
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply] at h0
    conv_rhs at h0 =>
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.diagonal_apply_ne _ hkj])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
    simp only [companionMatrix_apply_last hlast, neg_mul, Finset.sum_neg_distrib,
      AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
      TauCeti.SigmaDerivation.mapMatrix_apply, skewVandermonde_apply, ← normPower_succ,
      hlast] at h0
    rw [skewEval_monic_eq_add_normPower hf (a j), ← h0, add_neg_cancel]
  · ext i j
    by_cases hi : i.1 + 1 < f.natDegree
    · rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply]
      conv_lhs =>
        rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩
          (fun k _ hki ↦ by
            have hne : i.1 + 1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
            simp [companionMatrix_apply_lt hi, hne])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      conv_rhs =>
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.diagonal_apply_ne _ hkj])
          (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      simp [companionMatrix_apply_lt hi, skewVandermonde_apply, normPower_succ]
    · have hlast : i.1 + 1 = f.natDegree := by omega
      rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply]
      conv_rhs =>
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.diagonal_apply_ne _ hkj])
          (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      simp only [companionMatrix_apply_last hlast, neg_mul, Finset.sum_neg_distrib,
        AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
        TauCeti.SigmaDerivation.mapMatrix_apply, skewVandermonde_apply, ← normPower_succ,
        hlast]
      have hroot := hroots j
      rw [skewEval_monic_eq_add_normPower hf (a j)] at hroot
      exact neg_eq_of_add_eq_zero_right hroot

end SkewVandermondeRing

section SkewVandermondeCommRing

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]

/-- When `R` is commutative and `(σ, δ) = (AlgHom.id k R, 0)`, `skewVandermonde` equals the
transpose of Mathlib's `Matrix.vandermonde`. -/
theorem skewVandermonde_id_zero_eq_transpose_vandermonde {n : ℕ} (a : Fin n → R) :
    skewVandermonde (AlgHom.id k R) (0 : SigmaDerivation (AlgHom.id k R)) a =
      (Matrix.vandermonde a)ᵀ := by
  ext i j
  simp [skewVandermonde_apply, normPower_id_zero, Matrix.vandermonde_apply]

end SkewVandermondeCommRing

section SkewVandermondeDivisionRing

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private theorem matrix_isUnit_iff_forall_vecMul_eq_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) D) :
    IsUnit M ↔ ∀ v : Fin n → D, v ᵥ* M = 0 → v = 0 := by
  let E : (Fin n → D) →ₗ[D] (Fin n → D) :=
    { toFun := fun v ↦ v ᵥ* M
      map_add' := fun u v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum] }
  refine ⟨fun hu v hv ↦ ?_, fun hker ↦ ?_⟩
  · obtain ⟨U, rfl⟩ := hu
    calc
      v = v ᵥ* (1 : Matrix (Fin n) (Fin n) D) := (Matrix.vecMul_one v).symm
      _ = (v ᵥ* (U : Matrix (Fin n) (Fin n) D)) ᵥ* (↑U⁻¹ : Matrix (Fin n) (Fin n) D) := by
        rw [Matrix.vecMul_vecMul, Units.mul_inv]
      _ = 0 := by rw [hv, Matrix.zero_vecMul]
  · have hinj : Function.Injective E := (injective_iff_map_eq_zero E).mpr hker
    let e : (Fin n → D) ≃ₗ[D] (Fin n → D) :=
      LinearEquiv.ofBijective E ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let N : Matrix (Fin n) (Fin n) D := Matrix.of fun i ↦ e.symm (Pi.single i 1)
    have hvecN : ∀ v : Fin n → D, v ᵥ* N = e.symm v := fun v ↦ by
      have hv_sum : v = ∑ i : Fin n, v i • Pi.single i (1 : D) := by ext j; simp [Pi.single_apply]
      have hvec_sum : v ᵥ* N = ∑ i : Fin n, v i • N i := by
        ext j; simp [Matrix.vecMul, dotProduct, N]
      rw [hvec_sum]; conv_rhs => rw [hv_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul e.symm (v i) (Pi.single i 1)).symm
    have hNM : N * M = 1 := Matrix.ext_of_single_vecMul fun i ↦ by
      rw [← Matrix.vecMul_vecMul, hvecN, Matrix.vecMul_one]; exact e.apply_symm_apply _
    have hMN : M * N = 1 := Matrix.ext_of_single_vecMul fun i ↦ by
      rw [← Matrix.vecMul_vecMul, hvecN, Matrix.vecMul_one]; exact e.symm_apply_apply _
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-- Over a division ring `D`, `skewVandermonde σ δ a` is invertible if and only if its rows are
left `D`-linearly independent (`v ᵥ* skewVandermonde σ δ a = 0 → v = 0`). -/
theorem isUnit_skewVandermonde_iff_forall_vecMul_eq_zero {n : ℕ} (a : Fin n → D) :
    IsUnit (skewVandermonde σ δ a) ↔
      ∀ v : Fin n → D, v ᵥ* skewVandermonde σ δ a = 0 → v = 0 :=
  matrix_isUnit_iff_forall_vecMul_eq_zero (skewVandermonde σ δ a)

/-- Over a division ring `D`, `skewVandermonde σ δ a` is invertible if and only if
`(minPolyOfSet σ δ (Set.range a)).natDegree = n`. -/
theorem isUnit_skewVandermonde_iff_natDegree_minPolyOfSet_eq {n : ℕ} (a : Fin n → D) :
    IsUnit (skewVandermonde σ δ a) ↔ (minPolyOfSet σ δ (Set.range a)).natDegree = n := by
  classical
  have hs_alg : IsSkewAlgebraicSet σ δ (Set.range a) :=
    Set.Finite.isSkewAlgebraicSet (Set.finite_range a)
  have hdeg_le : (minPolyOfSet σ δ (Set.range a)).natDegree ≤ n := by
    let s : Finset D := Finset.univ.image a
    have hs_range : (s : Set D) = Set.range a := by simp [s]
    rw [← hs_range]
    exact (natDegree_minPolyOfSet_finset_le s).trans
      (by simpa [s] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := a)))
  rw [isUnit_skewVandermonde_iff_forall_vecMul_eq_zero]
  refine ⟨fun hker ↦ ?_, fun hdeg v hv ↦ ?_⟩
  · by_contra hne
    have hlt : (minPolyOfSet σ δ (Set.range a)).natDegree < n := by omega
    let m : OreExtension σ δ := minPolyOfSet σ δ (Set.range a)
    let v : Fin n → D := fun i ↦ coeff m (i : ℕ)
    have hv0 : v ᵥ* skewVandermonde σ δ a = 0 := by
      ext j
      rw [Pi.zero_apply, ← skewEval_eq_vecMul_skewVandermonde a (Or.inr hlt) j]
      exact skewEval_minPolyOfSet_eq_zero hs_alg (Set.mem_range_self j)
    have hv_zero := hker v hv0
    have hm_zero : m = 0 := by
      ext k; rw [coeff_zero]
      by_cases hk : k < n
      · simpa [v] using congrFun hv_zero ⟨k, hk⟩
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hk))
    exact minPolyOfSet_ne_zero hs_alg hm_zero
  · let p : OreExtension σ δ := ∑ i : Fin n, monomial (σ := σ) (δ := δ) (i : ℕ) (v i)
    have hp_van : p ∈ vanishingIdeal σ δ (Set.range a) := by
      rw [mem_vanishingIdeal_iff]; rintro _ ⟨j, rfl⟩
      rw [← vecMul_skewVandermonde_eq_skewEval]; exact congrFun hv j
    obtain ⟨q, hq⟩ := (mem_vanishingIdeal_iff_rightDvd_minPolyOfSet hs_alg).mp hp_van
    have hp_lt : p.natDegree < n ∨ p = 0 := by
      by_cases hp0 : p = 0
      · exact Or.inr hp0
      · left
        have hn_pos : 0 < n := by
          by_contra hn0; have hn_eq : n = 0 := by omega
          subst hn_eq; simp [p] at hp0
        refine lt_of_le_of_lt (natDegree_le_iff.mpr fun k hk ↦ ?_) (Nat.sub_lt hn_pos Nat.one_pos)
        rw [finsetSum_coeff]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [coeff_monomial]; simp [show (i : ℕ) ≠ k by omega]
    have hp_zero : p = 0 := by
      rcases hp_lt with hlt | hp0
      · by_contra hp_ne
        have hq_dvd : RightDvd (minPolyOfSet σ δ (Set.range a)) p := ⟨q, hq⟩
        have hle := hq_dvd.natDegree_le hp_ne; omega
      · exact hp0
    ext i
    have hcoeff := congrArg (fun g ↦ coeff g (i : ℕ)) hp_zero
    rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      rw [coeff_monomial]; simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hji (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- **Invertibility Criterion for `(σ, δ)`-Vandermonde Matrices**: over a division ring `D`,
`skewVandermonde σ δ a` is invertible if and only if `a : Fin n → D` is injective and has
`P`-independent range. -/
theorem isUnit_skewVandermonde_iff {n : ℕ} (a : Fin n → D) :
    IsUnit (skewVandermonde σ δ a) ↔
      Function.Injective a ∧ IsPIndependent σ δ (Set.range a) :=
  (isUnit_skewVandermonde_iff_natDegree_minPolyOfSet_eq a).trans
    (injective_and_isPIndependent_iff_natDegree_eq a).symm

/-- Any enumeration `e : Fin s.card ≃ s` of a finite `P`-independent subset `s : Finset D` yields
an invertible `(σ, δ)`-Vandermonde matrix. -/
theorem isUnit_skewVandermonde_equiv_of_isPIndependent {s : Finset D}
    (hs : IsPIndependent σ δ (s : Set D)) (e : Fin s.card ≃ s) :
    IsUnit (skewVandermonde σ δ fun i ↦ (e i : D)) := by
  rw [isUnit_skewVandermonde_iff]
  refine ⟨fun i j hij ↦ e.injective (Subtype.ext hij), ?_⟩
  have hrange : Set.range (fun i : Fin s.card ↦ (e i : D)) = (s : Set D) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rwa [hrange]

end SkewVandermondeDivisionRing

/-! ### 4. Lam–Leroy 6-way characterization of Wedderburn polynomials -/

section WedderburnTFAE

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private theorem quotient_linearEquiv_pi_of_span_eq {f : OreExtension σ δ} (hf : f.Monic)
    {a : Fin f.natDegree → D}
    (hspan :
      Ideal.span ({f} : Set (OreExtension σ δ)) =
        ⨅ i : Fin f.natDegree, Ideal.span ({X - C (a i)} : Set (OreExtension σ δ))) :
    Nonempty
      ((OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) ≃ₗ[OreExtension σ δ]
        ∀ i : Fin f.natDegree,
          OreExtension σ δ ⧸ Ideal.span ({X - C (a i)} : Set (OreExtension σ δ))) := by
  let S := OreExtension σ δ
  let If : Ideal S := Ideal.span ({f} : Set S)
  let Ii : Fin f.natDegree → Ideal S := fun i ↦ Ideal.span ({X - C (a i)} : Set S)
  let Φ : (S ⧸ If) →ₗ[S] (∀ i : Fin f.natDegree, S ⧸ Ii i) :=
    LinearMap.pi fun i ↦ Submodule.mapQ If (Ii i) LinearMap.id (by
      intro x hx; dsimp only [If, Ii] at hx ⊢; rw [hspan] at hx
      exact (Submodule.mem_iInf _).mp hx i)
  have hinjΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).mpr fun z hz ↦ ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (p := If) z
    rw [Submodule.Quotient.mk_eq_zero]; dsimp only [If]; rw [hspan]
    refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
    have hi := congrFun hz i
    change Submodule.Quotient.mk (p := Ii i) g = 0 at hi
    exact (Submodule.Quotient.mk_eq_zero (Ii i)).mp hi
  have _ : FiniteDimensional D (S ⧸ If) := finite_quotient_span_singleton hf.ne_zero
  have _ : ∀ i : Fin f.natDegree, FiniteDimensional D (S ⧸ Ii i) :=
    fun i ↦ finite_quotient_span_singleton (monic_X_sub_C (a i)).ne_zero
  have hfinrank :
      Module.finrank D (S ⧸ If) = Module.finrank D (∀ i : Fin f.natDegree, S ⧸ Ii i) := by
    rw [finrank_quotient_span_singleton hf.ne_zero, Module.finrank_pi_fintype]
    have h1 : ∀ i : Fin f.natDegree, Module.finrank D (S ⧸ Ii i) = 1 := fun i ↦ by
      have hmon : (X (σ := σ) (δ := δ) - C (a i)).Monic := monic_X_sub_C (a i)
      dsimp only [Ii]
      rw [finrank_quotient_span_singleton hmon.ne_zero, natDegree_X_sub_C (k := k)]
    simp [h1]
  have hbijΦ : Function.Bijective Φ :=
    ⟨hinjΦ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Φ.restrictScalars D) hfinrank).mp hinjΦ⟩
  exact ⟨LinearEquiv.ofBijective Φ hbijΦ⟩

/-- **Wedderburn Root-Basis Properties**: if `f` is monic and equals `minPolyOfSet σ δ
(Set.range a)` for an injective `P`-independent tuple `a : Fin f.natDegree → D`, then for that
same tuple `a`:
1. `skewVandermonde σ δ a` is invertible;
2. `companionMatrix f * skewVandermonde σ δ a = σ.mapMatrix (skewVandermonde σ δ a) *
   Matrix.diagonal a + δ.mapMatrix (skewVandermonde σ δ a)`;
3. `Ideal.span {f} = ⨅ i : Fin f.natDegree, Ideal.span {X - C (a i)}`;
4. the quotient `OreExtension σ δ ⧸ Ideal.span {f}` is left `OreExtension σ δ`-linearly
   isomorphic to `∀ i : Fin f.natDegree, OreExtension σ δ ⧸ Ideal.span {X - C (a i)}`. -/
theorem wedderburn_basis_properties {f : OreExtension σ δ} (hf : f.Monic)
    {a : Fin f.natDegree → D} (hinj : Function.Injective a)
    (hind : IsPIndependent σ δ (Set.range a))
    (hmin : f = minPolyOfSet σ δ (Set.range a)) :
    IsUnit (skewVandermonde σ δ a) ∧
      companionMatrix f * skewVandermonde σ δ a =
        σ.mapMatrix (skewVandermonde σ δ a) * Matrix.diagonal a +
          δ.mapMatrix (skewVandermonde σ δ a) ∧
      Ideal.span ({f} : Set (OreExtension σ δ)) =
        ⨅ i : Fin f.natDegree, Ideal.span ({X - C (a i)} : Set (OreExtension σ δ)) ∧
      Nonempty
        ((OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) ≃ₗ[OreExtension σ δ]
          ∀ i : Fin f.natDegree,
            OreExtension σ δ ⧸ Ideal.span ({X - C (a i)} : Set (OreExtension σ δ))) := by
  have hs_alg : IsSkewAlgebraicSet σ δ (Set.range a) := hind.1
  have hunit : IsUnit (skewVandermonde σ δ a) :=
    (isUnit_skewVandermonde_iff a).mpr ⟨hinj, hind⟩
  have hinter :
      companionMatrix f * skewVandermonde σ δ a =
        σ.mapMatrix (skewVandermonde σ δ a) * Matrix.diagonal a +
          δ.mapMatrix (skewVandermonde σ δ a) := by
    refine (companionMatrix_mul_skewVandermonde_iff hf a).mpr fun j ↦ ?_
    rw [hmin]; exact skewEval_minPolyOfSet_eq_zero hs_alg (Set.mem_range_self j)
  have hspan :
      Ideal.span ({f} : Set (OreExtension σ δ)) =
        ⨅ i : Fin f.natDegree, Ideal.span ({X - C (a i)} : Set (OreExtension σ δ)) := by
    have hspan_min :
        Ideal.span ({minPolyOfSet σ δ (Set.range a)} : Set (OreExtension σ δ)) =
          ⨅ i : Fin f.natDegree, Ideal.span ({X - C (a i)} : Set (OreExtension σ δ)) := by
      rw [span_minPolyOfSet hs_alg]; ext g; simp [mem_vanishingIdeal_iff]
    exact (congrArg (fun p ↦ Ideal.span ({p} : Set (OreExtension σ δ))) hmin).trans hspan_min
  exact ⟨hunit, hinter, hspan, quotient_linearEquiv_pi_of_span_eq hf hspan⟩

private theorem exists_wedderburn_basis_of_isWedderburn {f : OreExtension σ δ}
    (hf : f.Monic) (hw : IsWedderburn f) :
    ∃ a : Fin f.natDegree → D,
      Function.Injective a ∧ IsPIndependent σ δ (Set.range a) ∧
        f = minPolyOfSet σ δ (Set.range a) := by
  have hmin_vf : minPolyOfSet σ δ (vanishingSet σ δ f) = f :=
    (isWedderburn_iff_minPolyOfSet_vanishingSet hf).mp hw
  have hstep :
      ∀ (m : ℕ), m ≤ f.natDegree →
        ∃ b : Fin m → D,
          Set.range b ⊆ vanishingSet σ δ f ∧
          Function.Injective b ∧ IsPIndependent σ δ (Set.range b) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun _ ⟨i, _⟩ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      have h0 : Set.range (Fin.elim0 : Fin 0 → D) = ∅ := by ext x; simp
      rw [h0]; exact isPIndependent_empty
    | succ m ih =>
      intro hm
      obtain ⟨b, hb_sub, hb_inj, hb_ind⟩ := ih (by omega)
      let s : Set D := Set.range b
      have hs_alg : IsSkewAlgebraicSet σ δ s := hb_ind.1
      have hdeg_b : (minPolyOfSet σ δ s).natDegree = m :=
        (injective_and_isPIndependent_iff_natDegree_eq b).mp ⟨hb_inj, hb_ind⟩
      have hex : ∃ d ∈ vanishingSet σ δ f, ¬ IsPDependentOn σ δ d s := by
        by_contra hall; push Not at hall
        have hm_mem : minPolyOfSet σ δ s ∈ vanishingIdeal σ δ (vanishingSet σ δ f) :=
          mem_vanishingIdeal_iff.mpr fun d hd ↦
            (isPDependentOn_iff_skewEval_minPolyOfSet_eq_zero hs_alg).mp (hall d hd)
        have hvf_alg : IsSkewAlgebraicSet σ δ (vanishingSet σ δ f) :=
          isSkewAlgebraicSet_vanishingSet_of_ne_zero hf.ne_zero
        have hdvd : RightDvd f (minPolyOfSet σ δ s) := by
          rw [← hmin_vf]; exact (mem_vanishingIdeal_iff_rightDvd_minPolyOfSet hvf_alg).mp hm_mem
        have hle := hdvd.natDegree_le (minPolyOfSet_ne_zero hs_alg); omega
      obtain ⟨d, hd_mem, hd_not⟩ := hex
      let b' : Fin (m + 1) → D := Fin.snoc b d
      have hrange' : Set.range b' = insert d s := by
        ext x; simp only [b', s, Set.mem_range, Set.mem_insert_iff]
        refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
        · revert hy
          refine Fin.lastCases (fun hy ↦ Or.inl ?_) (fun k hy ↦ Or.inr ⟨k, ?_⟩) y
          · simpa using hy.symm
          · simpa using hy
        · rcases hx with rfl | ⟨k, rfl⟩
          · exact ⟨Fin.last m, by simp⟩
          · exact ⟨k.castSucc, by simp⟩
      have hsub' : Set.range b' ⊆ vanishingSet σ δ f := by
        rw [hrange']; exact Set.insert_subset hd_mem hb_sub
      have hdeg' : (minPolyOfSet σ δ (Set.range b')).natDegree = m + 1 := by
        rw [hrange', natDegree_minPolyOfSet_insert_of_not_isPDependentOn hs_alg hd_not, hdeg_b]
      obtain ⟨hb'_inj, hb'_ind⟩ := (injective_and_isPIndependent_iff_natDegree_eq b').mpr hdeg'
      exact ⟨b', hsub', hb'_inj, hb'_ind⟩
  obtain ⟨a, ha_sub, ha_inj, ha_ind⟩ := hstep f.natDegree le_rfl
  have ha_alg : IsSkewAlgebraicSet σ δ (Set.range a) := ha_ind.1
  have hdeg_a : (minPolyOfSet σ δ (Set.range a)).natDegree = f.natDegree :=
    (injective_and_isPIndependent_iff_natDegree_eq a).mp ⟨ha_inj, ha_ind⟩
  have hdvd : RightDvd (minPolyOfSet σ δ (Set.range a)) f :=
    rightDvd_minPolyOfSet_of_forall_skewEval_eq_zero ha_alg fun x hx ↦ ha_sub hx
  exact ⟨a, ha_inj, ha_ind,
    monic_eq_of_rightDvd_of_natDegree_eq hf (monic_minPolyOfSet ha_alg) hdvd hdeg_a.symm⟩

private theorem exists_skewVandermonde_of_isMatrixSkewDiag {f : OreExtension σ δ}
    (hf : f.Monic) (hdiag : IsMatrixSkewDiag σ δ (companionMatrix f)) :
    ∃ a : Fin f.natDegree → D,
      IsUnit (skewVandermonde σ δ a) ∧
        companionMatrix f * skewVandermonde σ δ a =
          σ.mapMatrix (skewVandermonde σ δ a) * Matrix.diagonal a +
            δ.mapMatrix (skewVandermonde σ δ a) := by
  obtain ⟨d, P, hsim⟩ := hdiag
  let Q : (Matrix (Fin f.natDegree) (Fin f.natDegree) D)ˣ := P⁻¹
  have heq :
      companionMatrix f * (Q : Matrix (Fin f.natDegree) (Fin f.natDegree) D) =
        σ.mapMatrix (Q : Matrix (Fin f.natDegree) (Fin f.natDegree) D) * Matrix.diagonal d +
          δ.mapMatrix (Q : Matrix (Fin f.natDegree) (Fin f.natDegree) D) :=
    (isMatrixSkewSimilar_iff_mul_eq (Matrix.diagonal d) (companionMatrix f) Q).mp hsim.symm
  let n : ℕ := f.natDegree
  have hcol :
      ∀ (m : ℕ) (hm : m < n) (j : Fin n),
        (Q : Matrix (Fin n) (Fin n) D) ⟨m, hm⟩ j =
          (pointPLT σ δ (d j))^[m] ((Q : Matrix (Fin n) (Fin n) D) ⟨0, by omega⟩ j) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro hm j
      have hlt_row : (⟨m, by omega⟩ : Fin f.natDegree).1 + 1 < f.natDegree := hm
      have h1 := congrFun (congrFun heq ⟨m, by omega⟩) j
      rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply] at h1
      conv_lhs at h1 =>
        rw [Finset.sum_eq_single ⟨m + 1, hm⟩
          (fun k _ hki ↦ by
            have hne : m + 1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
            simp [companionMatrix_apply_lt hlt_row, hne])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      conv_rhs at h1 =>
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.diagonal_apply_ne _ hkj])
          (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      simp only [companionMatrix_apply_lt hlt_row, ↓reduceIte, one_mul,
        AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
        TauCeti.SigmaDerivation.mapMatrix_apply] at h1
      rw [h1, Function.iterate_succ_apply', pointPLT_apply, ih (by omega) j]
  have hQ0_ne : ∀ j : Fin n, (Q : Matrix (Fin n) (Fin n) D) ⟨0, Fin.pos j⟩ j ≠ 0 := by
    intro j h0
    have hall_zero : ∀ i : Fin n, (Q : Matrix (Fin n) (Fin n) D) i j = 0 := fun i ↦ by
      rw [show i = ⟨i.1, i.2⟩ from rfl, hcol i.1 i.2 j, h0]
      induction i.1 with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, PseudoLinearMap.map_zero]
    have hinv := congrFun (congrFun (Units.inv_mul Q) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hinv; simp [hall_zero] at hinv
  let u : Fin n → Dˣ := fun j ↦
    Units.mk0 ((Q : Matrix (Fin n) (Fin n) D) ⟨0, Fin.pos j⟩ j) (hQ0_ne j)
  let a : Fin n → D := fun j ↦ skewConj σ δ (u j) (d j)
  have hQ_entry :
      ∀ (m : ℕ) (hm : m < n) (j : Fin n),
        (Q : Matrix (Fin n) (Fin n) D) ⟨m, hm⟩ j = normPower σ δ (a j) m * (u j : D) := by
    intro m hm j; rw [hcol m hm j]
    have hev := evalPLT_pointPLT_unit (d j) (u j) ((X : OreExtension σ δ) ^ m)
    rwa [evalPLT_X_pow, skewEval_X_pow, skewConjRing_eq_skewConj] at hev
  let U : (Matrix (Fin n) (Fin n) D)ˣ :=
    { val := Matrix.diagonal (fun j ↦ (u j : D))
      inv := Matrix.diagonal (fun j ↦ (↑(u j)⁻¹ : D))
      val_inv := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply_ne hij]
      inv_val := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply_ne hij] }
  have hQ_fac :
      (Q : Matrix (Fin n) (Fin n) D) =
        skewVandermonde σ δ a * (U : Matrix (Fin n) (Fin n) D) := by
    ext i j
    rw [Matrix.mul_apply,
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [U, Matrix.diagonal_apply_ne _ hkj])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
    simp only [U, skewVandermonde_apply, Matrix.diagonal_apply_eq]
    exact hQ_entry i.1 i.2 j
  have hunitV : IsUnit (skewVandermonde σ δ a) := by
    have hV_eq :
        skewVandermonde σ δ a =
          ((Q * U⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ) : Matrix (Fin n) (Fin n) D) := by
      change skewVandermonde σ δ a =
        (Q : Matrix (Fin n) (Fin n) D) * (↑U⁻¹ : Matrix (Fin n) (Fin n) D)
      rw [hQ_fac, mul_assoc]
      change skewVandermonde σ δ a =
        skewVandermonde σ δ a * ((U : Matrix (Fin n) (Fin n) D) * (↑U⁻¹ : Matrix (Fin n) (Fin n) D))
      rw [Units.mul_inv, mul_one]
    rw [hV_eq]; exact Units.isUnit _
  have hroots : ∀ j : Fin n, skewEval (a j) f = 0 := by
    intro j
    have hn_pos : 0 < n := Fin.pos j
    let last : Fin n := ⟨n - 1, by omega⟩
    have hlast : last.1 + 1 = f.natDegree := by simp [last, n]; omega
    have h1 := congrFun (congrFun heq last) j
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply] at h1
    conv_rhs at h1 =>
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Matrix.diagonal_apply_ne _ hkj])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
    simp only [companionMatrix_apply_last hlast, neg_mul, Finset.sum_neg_distrib,
      AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
      TauCeti.SigmaDerivation.mapMatrix_apply] at h1
    have hLHS :
        -(∑ k : Fin n, coeff f (k : ℕ) * (Q : Matrix (Fin n) (Fin n) D) k j) =
          -(∑ k : Fin n, coeff f (k : ℕ) * normPower σ δ (a j) (k : ℕ)) * (u j : D) := by
      rw [neg_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hQ_entry k.1 k.2 j, mul_assoc]
    have hRHS :
        σ ((Q : Matrix (Fin n) (Fin n) D) last j) * d j +
            δ ((Q : Matrix (Fin n) (Fin n) D) last j) =
          normPower σ δ (a j) f.natDegree * (u j : D) := by
      have hstep :
          σ ((Q : Matrix (Fin n) (Fin n) D) last j) * d j +
              δ ((Q : Matrix (Fin n) (Fin n) D) last j) =
            (pointPLT σ δ (d j))^[f.natDegree] (u j : D) := by
        rw [hcol last.1 last.2 j, ← pointPLT_apply,
          ← Function.iterate_succ_apply' (pointPLT σ δ (d j)), Nat.succ_eq_add_one, hlast]
        rfl
      rw [hstep]
      have hev := evalPLT_pointPLT_unit (d j) (u j) ((X : OreExtension σ δ) ^ f.natDegree)
      rwa [evalPLT_X_pow, skewEval_X_pow, skewConjRing_eq_skewConj] at hev
    rw [hLHS, hRHS] at h1
    have hcancel := mul_right_cancel₀ (u j).ne_zero h1
    rw [skewEval_monic_eq_add_normPower hf (a j), ← hcancel, add_neg_cancel]
  exact ⟨a, hunitV, (companionMatrix_mul_skewVandermonde_iff hf a).mpr hroots⟩

/-- **Lam–Leroy 6-Way Characterization of Wedderburn Polynomials**: for any monic Ore polynomial
`f` over a division ring `D`, the following six conditions are equivalent:
1. `IsWedderburn f`;
2. `f = minPolyOfSet σ δ (Set.range a)` for an injective `P`-independent tuple
   `a : Fin f.natDegree → D`;
3. there exists `a : Fin f.natDegree → D` such that `skewVandermonde σ δ a` is invertible and
   `companionMatrix f * skewVandermonde σ δ a = σ.mapMatrix (skewVandermonde σ δ a) *
   Matrix.diagonal a + δ.mapMatrix (skewVandermonde σ δ a)`;
4. `companionMatrix f` is `(σ, δ)`-diagonalizable (`IsMatrixSkewDiag σ δ (companionMatrix f)`);
5. `Ideal.span {f} = ⨅ i : Fin f.natDegree, Ideal.span {X - C (a i)}` for some
   `a : Fin f.natDegree → D`;
6. `OreExtension σ δ ⧸ Ideal.span {f}` is left `OreExtension σ δ`-linearly isomorphic to
   `∀ i : Fin f.natDegree, OreExtension σ δ ⧸ Ideal.span {X - C (a i)}` for some
   `a : Fin f.natDegree → D`. -/
theorem isWedderburn_tfae {f : OreExtension σ δ} (hf : f.Monic) :
    List.TFAE
      [ IsWedderburn f,
        ∃ a : Fin f.natDegree → D,
          Function.Injective a ∧ IsPIndependent σ δ (Set.range a) ∧
            f = minPolyOfSet σ δ (Set.range a),
        ∃ a : Fin f.natDegree → D,
          IsUnit (skewVandermonde σ δ a) ∧
            companionMatrix f * skewVandermonde σ δ a =
              σ.mapMatrix (skewVandermonde σ δ a) * Matrix.diagonal a +
                δ.mapMatrix (skewVandermonde σ δ a),
        IsMatrixSkewDiag σ δ (companionMatrix f),
        ∃ a : Fin f.natDegree → D,
          Ideal.span ({f} : Set (OreExtension σ δ)) =
            ⨅ i : Fin f.natDegree, Ideal.span ({X - C (a i)} : Set (OreExtension σ δ)),
        ∃ a : Fin f.natDegree → D,
          Nonempty
            ((OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) ≃ₗ[OreExtension σ δ]
              ∀ i : Fin f.natDegree,
                OreExtension σ δ ⧸ Ideal.span ({X - C (a i)} : Set (OreExtension σ δ))) ] := by
  tfae_have 1 → 2 := exists_wedderburn_basis_of_isWedderburn hf
  tfae_have 2 → 3 := fun ⟨a, hinj, hind, hmin⟩ ↦
    let ⟨hunit, hinter, _, _⟩ := wedderburn_basis_properties hf hinj hind hmin
    ⟨a, hunit, hinter⟩
  tfae_have 3 → 4 := fun ⟨a, hunit, hinter⟩ ↦ by
    obtain ⟨V, hV⟩ := hunit
    have heq :
        companionMatrix f * (V : Matrix (Fin f.natDegree) (Fin f.natDegree) D) =
          σ.mapMatrix (V : Matrix (Fin f.natDegree) (Fin f.natDegree) D) * Matrix.diagonal a +
            δ.mapMatrix (V : Matrix (Fin f.natDegree) (Fin f.natDegree) D) := by
      simpa [hV] using hinter
    exact ⟨a, V⁻¹, ((isMatrixSkewSimilar_iff_mul_eq (Matrix.diagonal a)
      (companionMatrix f) V).mpr heq).symm⟩
  tfae_have 4 → 3 := exists_skewVandermonde_of_isMatrixSkewDiag hf
  tfae_have 3 → 5 := fun ⟨a, hunit, hinter⟩ ↦ by
    have hroots := (companionMatrix_mul_skewVandermonde_iff hf a).mp hinter
    refine ⟨a, le_antisymm ?_ ?_⟩
    · refine le_iInf fun i ↦ (Ideal.span_singleton_le_iff_mem _).mpr ?_
      exact (skewEval_eq_zero_iff_mem_span (a i) f).mp (hroots i)
    · intro g hg
      have hg_roots : ∀ i : Fin f.natDegree, skewEval (a i) g = 0 := fun i ↦
        (skewEval_eq_zero_iff_mem_span (a i) g).mpr ((Submodule.mem_iInf _).mp hg i)
      let r : OreExtension σ δ := modByUnit g hf.isUnit_leadingCoeff
      let q : OreExtension σ δ := divByUnit g hf.isUnit_leadingCoeff
      have hdiv : q * f + r = g := divByUnit_mul_add_modByUnit g hf.isUnit_leadingCoeff
      have hr_roots : ∀ i : Fin f.natDegree, skewEval (a i) r = 0 := fun i ↦ by
        have hev := congrArg (skewEval (a i)) hdiv
        rwa [map_add (skewEval (a i)), skewEval_mul_eq_zero_of_eq_zero q (hroots i), zero_add,
          hg_roots i] at hev
      have hv0 : (fun k : Fin f.natDegree ↦ coeff r (k : ℕ)) ᵥ* skewVandermonde σ δ a = 0 := by
        ext j
        rw [Pi.zero_apply, ← skewEval_eq_vecMul_skewVandermonde a
          (modByUnit_eq_zero_or_natDegree_lt g hf.isUnit_leadingCoeff) j]
        exact hr_roots j
      have hcoeff0 := (isUnit_skewVandermonde_iff_forall_vecMul_eq_zero a).mp hunit _ hv0
      have hr0 : r = 0 := by
        rcases modByUnit_eq_zero_or_natDegree_lt g hf.isUnit_leadingCoeff with h0 | hlt
        · exact h0
        · ext m; rw [coeff_zero]
          by_cases hm : m < f.natDegree
          · simpa using congrFun hcoeff0 ⟨m, hm⟩
          · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hm))
      rw [hr0, add_zero] at hdiv
      exact Ideal.mem_span_singleton'.mpr ⟨q, hdiv⟩
  tfae_have 5 → 6 := fun ⟨a, hspan⟩ ↦ ⟨a, quotient_linearEquiv_pi_of_span_eq hf hspan⟩
  tfae_have 6 → 5 := fun ⟨a, ⟨e⟩⟩ ↦ by
    let S := OreExtension σ δ
    let If : Ideal S := Ideal.span ({f} : Set S)
    let Ii : Fin f.natDegree → Ideal S := fun i ↦ Ideal.span ({X - C (a i)} : Set S)
    let x : ∀ i : Fin f.natDegree, S ⧸ Ii i := e (Submodule.Quotient.mk (p := If) 1)
    have hx_ne : ∀ i : Fin f.natDegree, x i ≠ 0 := by
      intro i hxi0
      obtain ⟨z, hz⟩ := e.surjective (Pi.single i (Submodule.Quotient.mk (p := Ii i) 1))
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (p := If) z
      have hg1 : Submodule.Quotient.mk (p := If) g = g • Submodule.Quotient.mk (p := If) 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      have hzi : (e (Submodule.Quotient.mk (p := If) g)) i = 0 := by
        rw [hg1, map_smul, Pi.smul_apply]; change g • x i = 0; rw [hxi0, smul_zero]
      have hsingle := congrFun hz i
      rw [hzi, Pi.single_eq_same] at hsingle
      have h1mem : (1 : S) ∈ Ii i := (Submodule.Quotient.mk_eq_zero (Ii i)).mp hsingle.symm
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1mem
      have hdeg := natDegree_mul σ.toRingHom.injective
        (left_ne_zero_of_mul (hq.symm ▸ one_ne_zero)) (monic_X_sub_C (a i)).ne_zero
      rw [hq, natDegree_one, natDegree_X_sub_C] at hdeg; omega
    let u : Fin f.natDegree → S := fun i ↦
      (Submodule.Quotient.mk_surjective (p := Ii i) (x i)).choose
    have hu_spec : ∀ i : Fin f.natDegree, Submodule.Quotient.mk (p := Ii i) (u i) = x i :=
      fun i ↦ (Submodule.Quotient.mk_surjective (p := Ii i) (x i)).choose_spec
    have hc_ne : ∀ i : Fin f.natDegree, skewEval (a i) (u i) ≠ 0 := by
      intro i hc0; apply hx_ne i
      rw [← hu_spec i, Submodule.Quotient.mk_eq_zero]
      exact (skewEval_eq_zero_iff_mem_span (a i) (u i)).mp hc0
    let v : Fin f.natDegree → Dˣ := fun i ↦ Units.mk0 (skewEval (a i) (u i)) (hc_ne i)
    let b : Fin f.natDegree → D := fun i ↦ skewConj σ δ (v i) (a i)
    refine ⟨b, ?_⟩
    ext g
    rw [Submodule.mem_iInf, ← Submodule.Quotient.mk_eq_zero If]
    have hg1 : Submodule.Quotient.mk (p := If) g = g • Submodule.Quotient.mk (p := If) 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hg1, ← e.map_eq_zero_iff, map_smul, funext_iff]
    refine forall_congr' fun i ↦ ?_
    change g • x i = 0 ↔ g ∈ Ideal.span ({X - C (b i)} : Set S)
    rw [← hu_spec i, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
      ← skewEval_eq_zero_iff_mem_span, ← skewEval_eq_zero_iff_mem_span]
    have huv : IsUnit (skewEval (a i) (u i)) := (v i).isUnit
    have huv_eq : huv.unit = v i := Units.ext rfl
    rw [skewEval_mul_unit huv, huv_eq, skewConjRing_eq_skewConj]
    change skewEval (b i) g * (v i : D) = 0 ↔ skewEval (b i) g = 0
    exact mul_eq_zero_iff_right (v i).ne_zero
  tfae_have 5 → 1 := fun ⟨a, hspan⟩ ↦ by
    refine ⟨hf, le_antisymm ?_ ?_⟩
    · refine le_iInf₂ fun d hd ↦ (Ideal.span_singleton_le_iff_mem _).mpr ?_
      exact (skewEval_eq_zero_iff_mem_span d f).mp hd
    · rw [hspan]
      refine le_iInf fun i ↦ iInf₂_le (a i) ?_
      have hfmem : f ∈ ⨅ j : Fin f.natDegree, Ideal.span ({X - C (a j)} : Set _) := by
        rw [← hspan]; exact Ideal.mem_span_singleton_self f
      exact (skewEval_eq_zero_iff_mem_span (a i) f).mpr ((Submodule.mem_iInf _).mp hfmem i)
  tfae_finish

end WedderburnTFAE

/-! ### 5. Concrete noncommutative and commutative witnesses -/

section Witnesses

/-- Noncommutative twisted witness in `OreExtension ratFuncSqTwist 0` over
`K := FractionRing (Polynomial ℚ)` (`t ↦ t ^ 2`):
1. `a = ![0, t]` is injective with `P`-independent range `{0, t}`;
2. `skewVandermonde ratFuncSqTwist 0 a` is invertible;
3. `f = (X - C (t ^ 2)) * (X - C 0)` is a Wedderburn polynomial with `f = minPolyOfSet _ _ {0, t}`
   and `(ratFuncSqTwist, 0)`-diagonalizable companion matrix;
4. `X ^ 2` is monic of degree `2` with vanishing set `{0}`, hence not a Wedderburn polynomial. -/
theorem wedderburn_vandermonde_ratFuncSqTwist_witnesses :
    let K := FractionRing (Polynomial ℚ)
    let t : K := algebraMap (Polynomial ℚ) K Polynomial.X
    let a : Fin 2 → K := ![0, t]
    let f : OreExtension ratFuncSqTwist 0 := (X - C (t ^ 2)) * (X - C 0)
    Function.Injective a ∧
      IsPIndependent ratFuncSqTwist 0 (Set.range a) ∧
      IsUnit (skewVandermonde ratFuncSqTwist 0 a) ∧
      f = minPolyOfSet ratFuncSqTwist 0 (Set.range a) ∧
      IsWedderburn f ∧
      IsMatrixSkewDiag ratFuncSqTwist 0 (companionMatrix f) ∧
      ¬ IsWedderburn ((X : OreExtension ratFuncSqTwist 0) ^ 2) := by
  intro K t a f
  have ht_ne : t ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero
    (IsFractionRing.injective (Polynomial ℚ) K (h0.trans (map_zero _).symm))
  have hinj : Function.Injective a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a, ht_ne.symm]
  have hrange : Set.range a = ({0, t} : Set K) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm),
      fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
  have hind : IsPIndependent ratFuncSqTwist 0 (Set.range a) := by
    rw [hrange, Set.pair_comm (0 : K) t, isPIndependent_insert_iff
      (Set.Finite.isSkewAlgebraicSet (Set.finite_singleton (0 : K))) (by simp [ht_ne]),
      isPDependentOn_iff_skewEval_minPolyOfSet_eq_zero
        (Set.Finite.isSkewAlgebraicSet (Set.finite_singleton (0 : K)))]
    exact ⟨isPIndependent_singleton 0, by simp [ht_ne]⟩
  have hunitV : IsUnit (skewVandermonde ratFuncSqTwist 0 a) :=
    (isUnit_skewVandermonde_iff a).mpr ⟨hinj, hind⟩
  have hf_monic : f.Monic := (monic_X_sub_C (t ^ 2)).mul (monic_X_sub_C 0)
  have hf_deg : f.natDegree = 2 := by
    rw [(monic_X_sub_C (0 : K)).natDegree_mul (monic_X_sub_C (t ^ 2)).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hσt : ratFuncSqTwist t = t ^ 2 := by
    change ratFuncSqTwist (algebraMap (Polynomial ℚ) K Polynomial.X) = _
    rw [ratFuncSqTwist_algebraMap, Polynomial.X_comp, map_pow]
  have hf_van : ∀ x ∈ Set.range a, skewEval x f = 0 := by
    rw [hrange]; rintro x (rfl | rfl)
    · change skewEval (0 : K) ((X - C (t ^ 2)) * (X - C 0)) = 0
      rw [skewEval_mul, dite_eq_left (by simp)]
    · have ht0 : skewEval (σ := ratFuncSqTwist) (δ := 0) t (X - C 0) ≠ 0 := by
        simpa using ht_ne
      let u : Kˣ := Units.mk0 (skewEval (σ := ratFuncSqTwist) (δ := 0) t (X - C 0)) ht0
      have hu_val : (u : K) = t := by simp [u]
      have hconj : skewConj ratFuncSqTwist 0 u t = t ^ 2 := by
        rw [skewConj_def]
        simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, zero_mul, add_zero, hu_val,
          hσt]
        rw [← hu_val, mul_assoc ((u : K) ^ 2), Units.mul_inv, mul_one]
      change skewEval t ((X - C (t ^ 2)) * (X - C 0)) = 0
      rw [skewEval_mul, dite_eq_right ht0, hconj]; simp
  have hmin : f = minPolyOfSet ratFuncSqTwist 0 (Set.range a) :=
    monic_eq_of_rightDvd_of_natDegree_eq hf_monic (monic_minPolyOfSet hind.1)
      (rightDvd_minPolyOfSet_of_forall_skewEval_eq_zero hind.1 hf_van)
      (hf_deg.trans ((injective_and_isPIndependent_iff_natDegree_eq a).mp ⟨hinj, hind⟩).symm)
  let a' : Fin f.natDegree → K := fun i ↦ a ⟨i.1, by omega⟩
  have hrange' : Set.range a' = Set.range a := by
    ext x; simp only [a', Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩⟩
  have hex_basis :
      ∃ b : Fin f.natDegree → K,
        Function.Injective b ∧ IsPIndependent ratFuncSqTwist 0 (Set.range b) ∧
          f = minPolyOfSet ratFuncSqTwist 0 (Set.range b) := by
    refine ⟨a', ?_, ?_, ?_⟩
    · intro i j hij; exact Fin.ext (Fin.mk.inj (hinj hij))
    · rwa [hrange']
    · rwa [hrange']
  have hw : IsWedderburn f := ((isWedderburn_tfae hf_monic).out 2 1).mp hex_basis
  have hdiag : IsMatrixSkewDiag ratFuncSqTwist 0 (companionMatrix f) :=
    ((isWedderburn_tfae hf_monic).out 1 4).mp hw
  have hnot_X2 : ¬ IsWedderburn ((X : OreExtension ratFuncSqTwist 0) ^ 2) := by
    have hX2_monic : ((X : OreExtension ratFuncSqTwist 0) ^ 2).Monic := by
      rw [sq]; exact monic_X.mul monic_X
    rw [isWedderburn_iff_minPolyOfSet_vanishingSet hX2_monic]
    have hvan : vanishingSet ratFuncSqTwist 0 ((X : OreExtension ratFuncSqTwist 0) ^ 2) = {0} := by
      ext d
      rw [mem_vanishingSet_iff, skewEval_X_pow, normPower_succ, normPower_one,
        Set.mem_singleton_iff]
      simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, mul_eq_zero]
      exact ⟨fun h ↦ h.elim (fun hσ ↦ ratFuncSqTwist.toRingHom.injective
        (hσ.trans (map_zero _).symm)) id, fun h ↦ Or.inr h⟩
    rw [hvan, minPolyOfSet_singleton]
    intro h0; have hdeg := congrArg natDegree h0
    rw [natDegree_X_sub_C, natDegree_X_pow] at hdeg; omega
  exact ⟨hinj, hind, hunitV, hmin, hw, hdiag, hnot_X2⟩

/-- Commutative witness in `OreExtension (AlgHom.id ℚ ℚ) 0` over `ℚ`: `a = ![0, 1]` is
injective and `P`-independent, `skewVandermonde (AlgHom.id ℚ ℚ) 0 a` is invertible, and
`companionMatrix ((X - C 0) * (X - C 1))` is `(id, 0)`-diagonalizable. -/
theorem wedderburn_vandermonde_rat_witnesses :
    let σ := AlgHom.id ℚ ℚ
    let a : Fin 2 → ℚ := ![0, 1]
    let f : OreExtension σ 0 := (X - C 0) * (X - C 1)
    Function.Injective a ∧
      IsPIndependent σ 0 (Set.range a) ∧
      IsUnit (skewVandermonde σ 0 a) ∧
      IsWedderburn f ∧
      IsMatrixSkewDiag σ 0 (companionMatrix f) := by
  intro σ a f
  have hinj : Function.Injective a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a]
  have hrange : Set.range a = ({0, 1} : Set ℚ) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm),
      fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
  have hind : IsPIndependent σ 0 (Set.range a) := by
    rw [hrange, Set.pair_comm (0 : ℚ) 1, isPIndependent_insert_iff
      (Set.Finite.isSkewAlgebraicSet (Set.finite_singleton (0 : ℚ))) (by simp),
      isPDependentOn_iff_skewEval_minPolyOfSet_eq_zero
        (Set.Finite.isSkewAlgebraicSet (Set.finite_singleton (0 : ℚ)))]
    exact ⟨isPIndependent_singleton 0, by simp⟩
  have hunitV : IsUnit (skewVandermonde σ 0 a) :=
    (isUnit_skewVandermonde_iff a).mpr ⟨hinj, hind⟩
  have hf_monic : f.Monic := (monic_X_sub_C 0).mul (monic_X_sub_C 1)
  have hw : IsWedderburn f := (isWedderburn_X_sub_C_mul_X_sub_C_iff 0 1).mpr ⟨-1, by norm_num⟩
  have hdiag : IsMatrixSkewDiag σ 0 (companionMatrix f) :=
    ((isWedderburn_tfae hf_monic).out 1 4).mp hw
  exact ⟨hinj, hind, hunitV, hw, hdiag⟩

end Witnesses

end TauCeti.OreExtension
